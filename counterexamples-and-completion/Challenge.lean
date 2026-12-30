module

public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true

open scoped BigOperators

/-- For a natural number $d$, this is the space $\mathbb{R}^d$ of functions from $\{0, \dots, d-1\}$ to
$\mathbb{R}$. For $d = 0$ it is a single point. -/
abbrev HBPoint (d : ℕ) := Fin d → ℝ

/-- For a natural number $d$, this is the set $\mathbb{N}^d$ of multi-indices with $d$ natural-number
entries, zero allowed. -/
abbrev HBMultiIndex (d : ℕ) := Fin d → ℕ

/-- This is the set of finitely supported functions from $\mathbb{N}^d$ to $\mathbb{R}$, that is, real
polynomials in $d$ variables given by their coefficients. The same type is used both for ordinary
polynomials and for the symbols of constant-coefficient differential operators. -/
abbrev HBPoly (d : ℕ) := HBMultiIndex d →₀ ℝ

/-- For a map $f$ from a type to itself, a natural number $n$ and an element $a$, this is $f$ applied
$n$ times to $a$. For $n = 0$ it is $a$. -/
def HBIterate {A : Type} (f : A → A) : ℕ → A → A
  | 0, a => a
  | n + 1, a => f (HBIterate f n a)

/-- This is the order $|\beta| = \sum_j \beta_j$ of a multi-index $\beta \in \mathbb{N}^d$, a natural
number. -/
def HBOrder {d : ℕ} (β : HBMultiIndex d) : ℕ :=
  ∑ j : Fin d, β j

/-- This says that every multi-index $\beta$ with nonzero coefficient in the polynomial $p$ satisfies
$|\beta| \le k$, that is, $p$ has total degree at most $k$. The zero polynomial satisfies it for
every $k$. -/
def HBDegreeLE {d : ℕ} (k : ℕ) (p : HBPoly d) : Prop :=
  ∀ β, p β ≠ 0 → HBOrder β ≤ k

/-- This is the monomial $\xi^\beta$ with coefficient $1$, for a multi-index $\beta$. -/
noncomputable def HBMonomial {d : ℕ} (β : HBMultiIndex d) : HBPoly d := by
  classical
  exact Finsupp.single β (1 : ℝ)

/-- This is the value $p(x) = \sum_\beta p_\beta \prod_j x_j^{\beta_j}$ of the polynomial $p$ at the
point $x \in \mathbb{R}^d$. By convention $0^0 = 1$. -/
noncomputable def HBEval {d : ℕ} (p : HBPoly d) (x : HBPoint d) : ℝ :=
  p.sum (fun β a => a * ∏ j : Fin d, x j ^ β j)

/-- For a coordinate $j$ and a function $g : \mathbb{R}^d \to \mathbb{R}$, this is the function sending
$x$ to the derivative at $t = 0$ of $t \mapsto g(x + t e_j)$, that is, the partial derivative of $g$
in direction $j$. Where that derivative does not exist, its value is $0$ by Lean's convention. -/
noncomputable def HBPartial {d : ℕ} (j : Fin d) (g : HBPoint d → ℝ) : HBPoint d → ℝ :=
  fun x => deriv (fun t : ℝ => g (fun l => x l + if l = j then t else 0)) 0

/-- This is the iterated partial derivative $\partial^\beta g$ of a function $g : \mathbb{R}^d \to
\mathbb{R}$, computed by differentiating $\beta_0$ times in coordinate $0$ first, then $\beta_1$
times in coordinate $1$, and so on. At each step a derivative that does not exist is given the value
$0$. -/
noncomputable def HBMultiDerivative {d : ℕ} (β : HBMultiIndex d) (g : HBPoint d → ℝ) : HBPoint d → ℝ :=
  (List.ofFn (fun j : Fin d => j)).foldl
    (fun h j => HBIterate (HBPartial j) (β j) h) g

/-- For a polynomial $q$, a function $g : \mathbb{R}^d \to \mathbb{R}$ and a point $x$, this is
$(q(D)g)(x) = \sum_\beta q_\beta \, \partial^\beta g(x)$, the constant-coefficient differential
operator with symbol $q$ applied to $g$ at $x$. Derivatives that do not exist count as $0$. -/
noncomputable def HBPair {d : ℕ} (q : HBPoly d) (g : HBPoint d → ℝ) (x : HBPoint d) : ℝ :=
  q.sum (fun β a => a * HBMultiDerivative β g x)

/-- This is the formal second partial derivative in the variable $\xi_j$ of the single term $a
\xi^\beta$. It equals $a \beta_j (\beta_j - 1) \xi^{\beta - 2 e_j}$ if $\beta_j \ge 2$ and $0$
otherwise, so the natural-number subtractions never truncate where they are used. -/
noncomputable def HBSecondSymbolPartial {d : ℕ} (j : Fin d) (β : HBMultiIndex d) (a : ℝ) : HBPoly d := by
  classical
  exact if 2 ≤ β j then
    Finsupp.single (fun l : Fin d => if l = j then β l - 2 else β l)
      (a * (β j : ℝ) * ((β j - 1 : ℕ) : ℝ))
    else 0

/-- This is the formal Laplacian $\Delta q = \sum_j \partial^2 q / \partial \xi_j^2$ of a polynomial
$q$, computed on coefficients by summing the second partial derivatives of all its terms. -/
noncomputable def HBLaplacian {d : ℕ} (q : HBPoly d) : HBPoly d := by
  classical
  exact ∑ β ∈ q.support, ∑ j : Fin d, HBSecondSymbolPartial j β (q β)

/-- This is a bundle of data: natural numbers $d$, $m$, $K$ and $\alpha$; a natural number $n_i$ for
each of the $K$ indices; a set $\Omega \subseteq \mathbb{R}^d$; nodes $x_i \in \mathbb{R}^d$;
polynomials $q_{i,s}$ for $s$ ranging over $n_i$ indices; and functions $\rho_i : \mathbb{R}^d \to
\mathbb{R}$. The bundle itself imposes no conditions on these data. -/
structure HBSetting where
  d : ℕ
  m : ℕ
  K : ℕ
  n : Fin K → ℕ
  Ω : Set (HBPoint d)
  nodes : Fin K → HBPoint d
  symbols : (i : Fin K) → Fin (n i) → HBPoly d
  alpha : ℕ
  rho : Fin K → HBPoint d → ℝ

/-- For given data, this is the set of families of real numbers $y_{i,s}$, one for each node index $i$
and each of the $n_i$ polynomials attached to it. -/
abbrev HBValues (S : HBSetting) := (i : Fin S.K) → Fin (S.n i) → ℝ

/-- This is the number $(q_{i,s}(D)p)(x_i)$, obtained by applying the differential operator with symbol
$q_{i,s}$ to the polynomial function $p$ and evaluating at the node $x_i$. -/
noncomputable def HBObservation (S : HBSetting) (i : Fin S.K) (s : Fin (S.n i)) (p : HBPoly S.d) : ℝ :=
  HBPair (S.symbols i s) (HBEval p) (S.nodes i)

/-- This is the linear combination $\sum_s c_s q_{i,s}$ of the polynomials attached to node $i$, with
real coefficients $c_s$. -/
noncomputable def HBCombine (S : HBSetting) (i : Fin S.K) (c : Fin (S.n i) → ℝ) : HBPoly S.d :=
  ∑ s : Fin (S.n i), c s • S.symbols i s

/-- This says that the polynomial $q$ is a real linear combination $\sum_s c_s q_{i,s}$ of the
polynomials attached to node $i$, that is, $q$ lies in their linear span. -/
def HBMember (S : HBSetting) (i : Fin S.K) (q : HBPoly S.d) : Prop :=
  ∃ c : Fin (S.n i) → ℝ, HBCombine S i c = q

/-- This is the conjunction of the following conditions on the data: $d \ge 1$; $\Omega$ is open and
contains all nodes; the nodes are pairwise distinct; all $q_{i,s}$ have total degree at most $m$;
$\alpha$ is positive and even; each $\rho_i$ is of class $C^r$ on $\Omega$ for every natural $r$ and
strictly positive there; and for each $i$ the family $(q_{i,s})_s$ is linearly independent. It also
requires that the only polynomial $p$ of total degree at most $m$ with $(q_{i,s}(D)p)(x_i) = 0$ for
all $i, s$ is $p = 0$. -/
def HBAssumptions (S : HBSetting) : Prop :=
  1 ≤ S.d ∧
  IsOpen S.Ω ∧
  (∀ i, S.nodes i ∈ S.Ω) ∧
  Function.Injective S.nodes ∧
  (∀ i s, HBDegreeLE S.m (S.symbols i s)) ∧
  0 < S.alpha ∧ S.alpha % 2 = 0 ∧
  (∀ i, (∀ r : ℕ, ContDiffOn ℝ r (S.rho i) S.Ω) ∧
    (∀ x ∈ S.Ω, 0 < S.rho i x)) ∧
  (∀ i, LinearIndependent ℝ (S.symbols i)) ∧
  (∀ p : HBPoly S.d, HBDegreeLE S.m p →
    (∀ i s, HBObservation S i s p = 0) → p = 0)

/-- This is the weight $w_i(x) = \rho_i(x) / \left( \sum_j (x_j - (x_i)_j)^2 \right)^{\alpha/2}$ of node
$x_i$ at the point $x$, where the exponent $\alpha/2$ is a natural-number quotient rounded down if
$\alpha$ is odd. At $x = x_i$ with $\alpha \ge 2$ the denominator is $0$ and Lean's convention $a/0
= 0$ makes the weight $0$. -/
noncomputable def HBWeight (S : HBSetting) (i : Fin S.K) (x : HBPoint S.d) : ℝ :=
  S.rho i x / ((∑ j : Fin S.d, (x j - S.nodes i j) ^ 2) ^ (S.alpha / 2))

/-- This is the weighted least-squares objective $\sum_i w_i(x) \sum_s \left( (q_{i,s}(D)p)(x_i) -
y_{i,s} \right)^2$ for a point $x$ and a polynomial $p$, where $w_i(x)$ is the weight of node $i$ at
$x$. -/
noncomputable def HBObjective (S : HBSetting) (y : HBValues S) (x : HBPoint S.d) (p : HBPoly S.d) : ℝ :=
  ∑ i : Fin S.K, HBWeight S i x *
    (∑ s : Fin (S.n i), (HBObservation S i s p - y i s) ^ 2)

/-- For given data, values $y$ and a function $u : \mathbb{R}^d \to \mathbb{R}$, this says that $u$ is
of class $C^r$ on $\Omega$ for every natural $r$, and that for each $x \in \Omega$ different from
all nodes there is a polynomial $p$ of total degree at most $m$ which minimises the weighted
least-squares objective at $x$ among all polynomials of total degree at most $m$ and satisfies $u(x)
= p(x)$. It imposes no minimisation condition at the nodes and does not require the minimiser to be
unique. -/
def HBIsSWIMLS (S : HBSetting) (y : HBValues S) (u : HBPoint S.d → ℝ) : Prop :=
  (∀ r : ℕ, ContDiffOn ℝ r u S.Ω) ∧
  (∀ x ∈ S.Ω, (∀ j : Fin S.K, x ≠ S.nodes j) →
    ∃ p : HBPoly S.d, HBDegreeLE S.m p ∧
      (∀ v : HBPoly S.d, HBDegreeLE S.m v →
        HBObjective S y x p ≤ HBObjective S y x v) ∧
      u x = HBEval p x)

/-- For values $y$, a function $u$, a node index $i$ and a polynomial $q$, this says that $q$ lies in
the span of the $q_{i,s}$ and that, for every choice of real coefficients with $\sum_s c_s q_{i,s} =
q$, one has $(q(D)u)(x_i) = \sum_s c_s y_{i,s}$. -/
def HBReproduced (S : HBSetting) (y : HBValues S) (u : HBPoint S.d → ℝ) (i : Fin S.K) (q : HBPoly S.d) : Prop :=
  HBMember S i q ∧
  (∀ c : Fin (S.n i) → ℝ, HBCombine S i c = q →
    HBPair q u (S.nodes i) = ∑ s : Fin (S.n i), c s * y i s)

/-- This sends a real number $x$ to the point of $\mathbb{R}^1$ whose only coordinate is $x$. -/
def HBPointOne (x : ℝ) : HBPoint 1 :=
  fun _ => x

/-- This sends two real numbers $a, b$ to the point $(a, b) \in \mathbb{R}^2$. -/
def HBPointTwo (a b : ℝ) : HBPoint 2 :=
  fun j => if j.val = 0 then a else b

/-- This is the data with $d = 1$, $m = 1$, $\Omega = \mathbb{R}^1$, exponent $\alpha = 2$, all
functions $\rho_i$ equal to $1$, and four nodes $0, 2, 1, 3$ in this order, each carrying one
polynomial. The polynomial is the constant $1$ at the nodes $0$ and $2$, which stands for
evaluation, and $\xi$ at the nodes $1$ and $3$, which stands for the first derivative. -/
noncomputable def HBExampleOne : HBSetting where
  d := 1
  m := 1
  K := 4
  n := fun _ => 1
  Ω := Set.univ
  nodes := fun i => HBPointOne (if i.val = 0 then 0 else if i.val = 1 then 2 else if i.val = 2 then 1 else 3)
  symbols := fun i _ => HBMonomial (fun _ => if i.val < 2 then 0 else 1)
  alpha := 2
  rho := fun _ _ => 1

/-- These are the prescribed values for the one-dimensional example: $0$ for the evaluations at the
nodes $0$ and $2$, and $1$ for the first derivatives at the nodes $1$ and $3$. -/
def HBExampleOneValues : HBValues HBExampleOne :=
  fun i _ => if i.val < 2 then 0 else 1

/-- This is the data with $d = 2$, $m = 1$, $\Omega = \mathbb{R}^2$, exponent $\alpha = 2$, all
functions $\rho_i$ equal to $1$, and four nodes $(0,0)$, $(2,0)$, $(0,2)$, $(1,1)$. Each of the
first three nodes carries the constant polynomial $1$, which stands for evaluation, and the node
$(1,1)$ carries the two polynomials $\xi_0$ and $\xi_1$, which stand for the two first partial
derivatives. -/
noncomputable def HBExampleTwo : HBSetting where
  d := 2
  m := 1
  K := 4
  n := fun i => if i.val = 3 then 2 else 1
  Ω := Set.univ
  nodes := fun i => if i.val = 0 then HBPointTwo 0 0 else if i.val = 1 then HBPointTwo 2 0 else if i.val = 2 then HBPointTwo 0 2 else HBPointTwo 1 1
  symbols := fun i s => HBMonomial (fun j => if i.val = 3 ∧ j.val = s.val then 1 else 0)
  alpha := 2
  rho := fun _ _ => 1

/-- These are the prescribed values for the two-dimensional example: $0$ for the evaluations at $(0,0)$,
$(2,0)$ and $(0,2)$, and $1$ for each of the two partial derivatives at $(1,1)$. -/
def HBExampleTwoValues : HBValues HBExampleTwo :=
  fun i _ => if i.val = 3 then 1 else 0

/-- This is the formal first partial derivative $\partial q / \partial \xi_j$ of a polynomial $q$,
computed on coefficients by replacing each term $q_\beta \xi^\beta$ with $\beta_j q_\beta \xi^{\beta
- e_j}$ if $\beta_j > 0$ and with $0$ otherwise. The natural-number subtraction never truncates
where it is used. -/
noncomputable def HBSymbolPartial {d : ℕ} (j : Fin d) (q : HBPoly d) : HBPoly d := by
  classical
  exact ∑ β ∈ q.support,
    if 0 < β j then
      Finsupp.single (fun l : Fin d => if l = j then β l - 1 else β l)
        (q β * (β j : ℝ))
    else 0

/-- This says that a linear subspace $W$ of polynomials is closed under formal first partial
derivatives: for every $q \in W$ and every coordinate $j$, the polynomial $\partial q / \partial
\xi_j$ is in $W$. -/
def HBDInvariant {d : ℕ} (W : Submodule ℝ (HBPoly d)) : Prop :=
  ∀ (q : HBPoly d), q ∈ W → ∀ j : Fin d, HBSymbolPartial j q ∈ W

/-- This says that the polynomial $q$ belongs to every linear subspace of polynomials that contains all
$q_{i,s}$ attached to node $i$ and is closed under all formal first partial derivatives.
Equivalently, $q$ lies in the smallest such subspace. -/
def HBDClosureMember (S : HBSetting) (i : Fin S.K) (q : HBPoly S.d) : Prop :=
  ∀ W : Submodule ℝ (HBPoly S.d),
    HBDInvariant W → (∀ s : Fin (S.n i), S.symbols i s ∈ W) → q ∈ W

/-- Given data, natural numbers $r_j$ and extra polynomials $e_{j,1}, \dots, e_{j,r_j}$ for each node,
this is the same data with the extra polynomials listed after the original ones at each node, so
that node $j$ carries $n_j + r_j$ polynomials. All other components are unchanged. -/
def HBAppendSetting (S : HBSetting) (r : Fin S.K → ℕ)
    (extra : (j : Fin S.K) → Fin (r j) → HBPoly S.d) : HBSetting where
  d := S.d
  m := S.m
  K := S.K
  n := fun j => S.n j + r j
  Ω := S.Ω
  nodes := S.nodes
  symbols := fun j s => Fin.addCases (S.symbols j) (extra j) s
  alpha := S.alpha
  rho := S.rho

/-- This is the family of values for the enlarged data that assigns the original $y_{j,s}$ to the
original polynomials and the new numbers $v_{j,s}$ to the appended ones. -/
def HBAppendValues (S : HBSetting) (r : Fin S.K → ℕ)
    (extra : (j : Fin S.K) → Fin (r j) → HBPoly S.d)
    (y : HBValues S) (v : (j : Fin S.K) → Fin (r j) → ℝ) :
    HBValues (HBAppendSetting S r extra) :=
  fun j s => Fin.addCases (y j) (v j) s

/-- This says that polynomials are appended only at node $i$, meaning $r_j = 0$ for $j \ne i$; that the
original and appended polynomials at node $i$ together are linearly independent; and that a
polynomial lies in their span exactly when it lies in every linear subspace that contains the
original polynomials at $i$ and is closed under formal first partial derivatives. -/
def HBCompletionBasis (S : HBSetting) (i : Fin S.K) (r : Fin S.K → ℕ)
    (extra : (j : Fin S.K) → Fin (r j) → HBPoly S.d) : Prop :=
  (∀ j : Fin S.K, j ≠ i → r j = 0) ∧
  LinearIndependent ℝ ((HBAppendSetting S r extra).symbols i) ∧
  (∀ q : HBPoly S.d,
    HBMember (HBAppendSetting S r extra) i q ↔ HBDClosureMember S i q)

def part1 : Prop :=
  (∃ u : HBPoint 1 → ℝ, HBIsSWIMLS HBExampleOne HBExampleOneValues u) ∧
    (∀ u : HBPoint 1 → ℝ, HBIsSWIMLS HBExampleOne HBExampleOneValues u →
      let U : ℝ → ℝ := fun x => u (HBPointOne x)
      (∀ x : ℝ, (2 * x^4 - 14 * x^3 + 37 * x^2 - 42 * x + 19) ≠ 0 ∧
        U x = x * (x - 1) * (x - 2) * (x^2 - 4 * x + 5) /
          (2 * x^4 - 14 * x^3 + 37 * x^2 - 42 * x + 19)) ∧
      U 0 = 0 ∧ U 2 = 0 ∧ deriv U 1 = -1 ∧ deriv U 3 = (31 : ℝ) / 25)

def part2 : Prop :=
  (∃ u : HBPoint 2 → ℝ, HBIsSWIMLS HBExampleTwo HBExampleTwoValues u) ∧
    (∀ u : HBPoint 2 → ℝ, HBIsSWIMLS HBExampleTwo HBExampleTwoValues u →
      (∀ z : HBPoint 2,
        let a := z 0 + z 1
        let b := (z 0)^2 + (z 1)^2
        let c := z 0 * z 1
        (35 * b^2 - 120 * a * b + 240 * b + 208 * c - 240 * a + 144) ≠ 0 ∧
        u z = (15 * a * b^2 - 68 * b^2 - 64 * b * c + 128 * a * b + 16 * a * c - 128 * b - 96 * c + 48 * a) /
          (35 * b^2 - 120 * a * b + 240 * b + 208 * c - 240 * a + 144)) ∧
      u (HBPointTwo 0 0) = 0 ∧
      u (HBPointTwo 2 0) = 0 ∧
      u (HBPointTwo 0 2) = 0 ∧
      (∀ j : Fin 2, HBPartial j u (HBPointTwo 1 1) = (5 : ℝ) / 9))

def part3 : Prop :=
  ∀ (S : HBSetting) (i : Fin S.K) (y : HBValues S)
      (r : Fin S.K → ℕ)
      (extra : (j : Fin S.K) → Fin (r j) → HBPoly S.d),
    HBAssumptions S → HBCompletionBasis S i r extra →
      HBAssumptions (HBAppendSetting S r extra) ∧
      (∀ v : (j : Fin S.K) → Fin (r j) → ℝ,
        (∃ u : HBPoint S.d → ℝ,
          HBIsSWIMLS (HBAppendSetting S r extra) (HBAppendValues S r extra y v) u) ∧
        (∀ u : HBPoint S.d → ℝ,
          HBIsSWIMLS (HBAppendSetting S r extra) (HBAppendValues S r extra y v) u →
          ∀ q : HBPoly S.d, HBMember S i q →
            (HBIterate HBLaplacian (S.alpha / 2) q = 0 ∨
              (∀ β : HBMultiIndex S.d, q β ≠ 0 → HBOrder β < S.alpha)) →
            HBReproduced S y u i q))


end
public section


theorem proposition_5_1_one_dimensional_counterexample : _root_.part1 :=
  by sorry

theorem proposition_5_2_two_dimensional_counterexample : _root_.part2 :=
  by sorry

theorem proposition_5_3_completion_of_differential_data : _root_.part3 :=
  by sorry
