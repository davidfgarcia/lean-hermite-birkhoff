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

def HBHalfOrder {d : ℕ} (β : HBMultiIndex d) : ℕ :=
  ∑ j : Fin d, β j / 2

lemma hb_half_le_order {d : ℕ} (β : HBMultiIndex d) :
    2 * HBHalfOrder β ≤ HBOrder β := by
  unfold HBHalfOrder HBOrder
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by omega

lemma hb_half_sub_two {d : ℕ} (β : HBMultiIndex d) (j : Fin d)
    (h : 2 ≤ β j) :
    HBHalfOrder (fun l => if l = j then β l - 2 else β l) + 1 = HBHalfOrder β := by
  classical
  unfold HBHalfOrder
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have he : (∑ l ∈ Finset.univ.erase j, (if l = j then β l - 2 else β l) / 2) =
      ∑ l ∈ Finset.univ.erase j, β l / 2 := by
    apply Finset.sum_congr rfl
    intro l hl
    simp [Finset.ne_of_mem_erase hl]
  rw [he]
  simp only [ite_true]
  omega

lemma hb_laplacian_half {d r : ℕ} (q : HBPoly d)
    (h : ∀ β, q β ≠ 0 → HBHalfOrder β < r + 1) :
    ∀ β, HBLaplacian q β ≠ 0 → HBHalfOrder β < r := by
  classical
  intro γ hg
  by_contra! hn
  apply hg
  unfold HBLaplacian
  simp only [Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro β hb
  apply Finset.sum_eq_zero
  intro j hj
  unfold HBSecondSymbolPartial
  split_ifs with ht
  · by_cases he : (fun l : Fin d => if l = j then β l - 2 else β l) = γ
    · have hh := hb_half_sub_two β j ht
      rw [he] at hh
      have := h β (Finsupp.mem_support_iff.mp hb)
      omega
    · simp [he]
  · rfl

lemma hb_laplacian_iterate_half {d : ℕ} (r : ℕ) (q : HBPoly d)
    (h : ∀ β, q β ≠ 0 → HBHalfOrder β < r) :
    HBIterate HBLaplacian r q = 0 := by
  induction r generalizing q with
  | zero =>
    ext β
    by_contra hn
    have := h β (by simpa [HBIterate] using hn)
    omega
  | succ r ih =>
    have he (q : HBPoly d) : HBIterate HBLaplacian (r + 1) q =
        HBIterate HBLaplacian r (HBLaplacian q) := by
      clear h ih
      induction r with
      | zero => rfl
      | succ r hr => exact congrArg HBLaplacian hr
    rw [he]
    exact ih _ (hb_laplacian_half q h)

lemma hb_partial_fderiv {d : ℕ} (g : HBPoint d → ℝ) (j : Fin d)
    (x : HBPoint d) (hg : DifferentiableAt ℝ g x) :
    HBPartial j g x = fderiv ℝ g x (fun l => if l = j then 1 else 0) := by
  let e : HBPoint d := fun l => if l = j then 1 else 0
  have he (t : ℝ) : (fun l => x l + if l = j then t else 0) = x + t • e := by
    ext l
    by_cases h : l = j <;> simp [e, h]
  unfold HBPartial
  simp_rw [he]
  have hl : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    have h := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const e)
    rw [one_smul, zero_add] at h
    exact h
  have hg' : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • e) := by
    simpa using hg.hasFDerivAt
  exact (hg'.comp_hasDerivAt 0 hl).deriv

lemma hb_partial_smooth {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    {g : HBPoint d → ℝ} (hg : ∀ n : ℕ, ContDiffOn ℝ n g U) (j : Fin d) :
    ∀ n : ℕ, ContDiffOn ℝ n (HBPartial j g) U := by
  intro n
  let e : HBPoint d := fun l => if l = j then 1 else 0
  have h1 : ContDiffOn ℝ n (fun x => fderiv ℝ g x e) U := by
    intro x hx
    have hs := (hg (n + 1)).contDiffAt (hU.mem_nhds hx)
    have hs' := hs.fderiv_right (m := n) (by exact_mod_cast Nat.le_refl (n+1))
    exact (hs'.clm_apply contDiffAt_const).contDiffWithinAt
  refine h1.congr ?_
  intro x hx
  exact hb_partial_fderiv g j x ((hg 1).differentiableOn (by norm_num) x hx
    |>.differentiableAt (hU.mem_nhds hx))

lemma hb_partial_congr {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    {g h : HBPoint d → ℝ} (he : Set.EqOn g h U) (j : Fin d) :
    Set.EqOn (HBPartial j g) (HBPartial j h) U := by
  intro x hx
  unfold HBPartial
  apply Filter.EventuallyEq.deriv_eq
  have hc : Continuous (fun t : ℝ => fun l : Fin d => x l + if l = j then t else 0) := by
    apply continuous_pi
    intro l
    split_ifs <;> fun_prop
  have hm : ∀ᶠ t : ℝ in nhds 0, (fun l : Fin d => x l + if l = j then t else 0) ∈ U := by
    apply hc.continuousAt.preimage_mem_nhds
    · simpa using hU.mem_nhds hx
  filter_upwards [hm] with t ht
  exact he ht

lemma hb_iterate_congr {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    {g h : HBPoint d → ℝ} (he : Set.EqOn g h U) (j : Fin d) (r : ℕ) :
    Set.EqOn (HBIterate (HBPartial j) r g) (HBIterate (HBPartial j) r h) U := by
  induction r with
  | zero => exact he
  | succ r ih => exact hb_partial_congr hU ih j

lemma hb_smooth_differentiable {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    {g : HBPoint d → ℝ} (hg : ∀ n : ℕ, ContDiffOn ℝ n g U)
    {x : HBPoint d} (hx : x ∈ U) : DifferentiableAt ℝ g x :=
  ((hg 1).differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)

lemma hb_iterate_smooth {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    {g : HBPoint d → ℝ} (hg : ∀ n : ℕ, ContDiffOn ℝ n g U) (j : Fin d) (r : ℕ) :
    ∀ n : ℕ, ContDiffOn ℝ n (HBIterate (HBPartial j) r g) U := by
  induction r with
  | zero => exact hg
  | succ r ih => exact hb_partial_smooth hU ih j

lemma hb_partial_sum {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    {ι : Type} (s : Finset ι) (g : ι → HBPoint d → ℝ)
    (hg : ∀ a ∈ s, ∀ n : ℕ, ContDiffOn ℝ n (g a) U) (j : Fin d) :
    Set.EqOn (HBPartial j (fun x => ∑ a ∈ s, g a x))
      (fun x => ∑ a ∈ s, HBPartial j (g a) x) U := by
  intro x hx
  have hd : ∀ a ∈ s, DifferentiableAt ℝ (g a) x := fun a ha =>
    hb_smooth_differentiable hU (hg a ha) hx
  rw [hb_partial_fderiv _ _ _ (DifferentiableAt.fun_sum hd), fderiv_fun_sum hd]
  rw [sum_apply]
  exact Finset.sum_congr rfl fun a ha => (hb_partial_fderiv _ _ _ (hd a ha)).symm

lemma hb_iterate_sum {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    {ι : Type} (s : Finset ι) (g : ι → HBPoint d → ℝ)
    (hg : ∀ a ∈ s, ∀ n : ℕ, ContDiffOn ℝ n (g a) U) (j : Fin d) (r : ℕ) :
    Set.EqOn (HBIterate (HBPartial j) r (fun x => ∑ a ∈ s, g a x))
      (fun x => ∑ a ∈ s, HBIterate (HBPartial j) r (g a) x) U := by
  induction r with
  | zero => exact fun _ _ => rfl
  | succ r ih =>
    exact (hb_partial_congr hU ih j).trans
      (hb_partial_sum hU s _ (fun a ha => hb_iterate_smooth hU (hg a ha) j r) j)

lemma hb_multi_sum {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    {ι : Type} (s : Finset ι) (g : ι → HBPoint d → ℝ)
    (hg : ∀ a ∈ s, ∀ n : ℕ, ContDiffOn ℝ n (g a) U) (β : HBMultiIndex d) :
    Set.EqOn (HBMultiDerivative β (fun x => ∑ a ∈ s, g a x))
      (fun x => ∑ a ∈ s, HBMultiDerivative β (g a) x) U := by
  unfold HBMultiDerivative
  generalize List.ofFn (fun j : Fin d => j) = l
  induction l generalizing g with
  | nil => exact fun _ _ => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    have he := hb_iterate_sum hU s g hg j (β j)
    have hs := fun a ha => hb_iterate_smooth hU (hg a ha) j (β j)
    refine Set.EqOn.trans ?_ (ih _ hs)
    clear ih hs hg
    generalize HBIterate (HBPartial j) (β j) (fun x => ∑ a ∈ s, g a x) = f at *
    generalize (fun x => ∑ a ∈ s, HBIterate (HBPartial j) (β j) (g a) x) = h at *
    induction l generalizing f h with
    | nil => exact he
    | cons a l ih => exact ih _ _ (hb_iterate_congr hU he a (β a))

lemma hb_partial_const_mul {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (g : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U) (a : ℝ) (j : Fin d) :
    Set.EqOn (HBPartial j (fun x => a * g x)) (fun x => a * HBPartial j g x) U := by
  intro x hx
  have hd := hb_smooth_differentiable hU hg hx
  rw [hb_partial_fderiv _ _ _ (hd.const_mul a), fderiv_const_mul hd]
  change ((a • fderiv ℝ g x) _) = a * HBPartial j g x
  rw [hb_partial_fderiv _ _ _ hd]
  rfl

lemma hb_iterate_const_mul {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (g : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U) (a : ℝ) (j : Fin d) (r : ℕ) :
    Set.EqOn (HBIterate (HBPartial j) r (fun x => a * g x))
      (fun x => a * HBIterate (HBPartial j) r g x) U := by
  induction r with
  | zero => exact fun _ _ => rfl
  | succ r ih =>
    exact (hb_partial_congr hU ih j).trans
      (hb_partial_const_mul hU _ (hb_iterate_smooth hU hg j r) a j)

lemma hb_fold_congr {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (l : List (Fin d)) (β : HBMultiIndex d) {g h : HBPoint d → ℝ}
    (he : Set.EqOn g h U) :
    Set.EqOn (l.foldl (fun f j => HBIterate (HBPartial j) (β j) f) g)
      (l.foldl (fun f j => HBIterate (HBPartial j) (β j) f) h) U := by
  induction l generalizing g h with
  | nil => exact he
  | cons j l ih => exact ih (hb_iterate_congr hU he j (β j))

lemma hb_multi_const_mul {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (g : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U) (a : ℝ)
    (β : HBMultiIndex d) :
    Set.EqOn (HBMultiDerivative β (fun x => a * g x))
      (fun x => a * HBMultiDerivative β g x) U := by
  unfold HBMultiDerivative
  generalize List.ofFn (fun j : Fin d => j) = l
  induction l generalizing g with
  | nil => exact fun _ _ => rfl
  | cons j l ih =>
    exact (hb_fold_congr hU l β (hb_iterate_const_mul hU g hg a j (β j))).trans
      (ih _ (hb_iterate_smooth hU hg j (β j)))

noncomputable def hb_pair_linear {d : ℕ} (g : HBPoint d → ℝ) (z : HBPoint d) :
    HBPoly d →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun β => HBMultiDerivative β g z)

lemma hb_pair_linear_apply {d : ℕ} (q : HBPoly d) (g : HBPoint d → ℝ) (z : HBPoint d) :
    hb_pair_linear g z q = HBPair q g z := by
  simp [hb_pair_linear, Finsupp.linearCombination_apply, HBPair, smul_eq_mul]

lemma hb_pair_combine (S : HBSetting) (i : Fin S.K) (c : Fin (S.n i) → ℝ)
    (g : HBPoint S.d → ℝ) (z : HBPoint S.d) :
    HBPair (HBCombine S i c) g z = ∑ s, c s * HBPair (S.symbols i s) g z := by
  simp only [← hb_pair_linear_apply, HBCombine, map_sum, map_smul, smul_eq_mul]

lemma hb_pair_monomial {d : ℕ} (β : HBMultiIndex d) (g : HBPoint d → ℝ) (z : HBPoint d) :
    HBPair (HBMonomial β) g z = HBMultiDerivative β g z := by
  rw [← hb_pair_linear_apply]
  simp [HBMonomial, hb_pair_linear, Finsupp.linearCombination_single]

lemma hb_multi_eval {d : ℕ} (p : HBPoly d) (β : HBMultiIndex d) (z : HBPoint d) :
    HBMultiDerivative β (HBEval p) z =
      p.sum (fun γ a => a * HBMultiDerivative β (fun x => ∏ j, x j ^ γ j) z) := by
  unfold HBEval Finsupp.sum
  have hg (γ : HBMultiIndex d) (n : ℕ) :
      ContDiff ℝ n (fun x : HBPoint d => ∏ j, x j ^ γ j) := by
    apply contDiff_prod
    intro j _
    exact (contDiff_apply ℝ (fun _ : Fin d => ℝ) j).pow _
  rw [hb_multi_sum (U := Set.univ) isOpen_univ p.support _
    (fun γ _ n => (contDiff_const.mul (hg γ n)).contDiffOn) β (Set.mem_univ z)]
  apply Finset.sum_congr rfl
  intro γ _
  exact hb_multi_const_mul (U := Set.univ) isOpen_univ _ (fun n => (hg γ n).contDiffOn)
    (p γ) β (Set.mem_univ z)

lemma hb_eval_linear_combination {d : ℕ} (p : HBPoly d) (x : HBPoint d) :
    Finsupp.linearCombination ℝ (fun β : HBMultiIndex d => ∏ j : Fin d, x j ^ β j) p =
      HBEval p x := by
  simp [Finsupp.linearCombination_apply, HBEval, smul_eq_mul]

lemma hb_observation_linear_aux {d : ℕ} (q : HBPoly d) (z : HBPoint d) (p : HBPoly d) :
    Finsupp.linearCombination ℝ (fun γ : HBMultiIndex d =>
      HBPair q (fun x => ∏ j : Fin d, x j ^ γ j) z) p = HBPair q (HBEval p) z := by
  classical
  simp only [Finsupp.linearCombination_apply, smul_eq_mul, HBPair, hb_multi_eval, Finsupp.sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro β _
  apply Finset.sum_congr rfl
  intro γ _
  ring

noncomputable def hb_observation_linear (S : HBSetting) (i : Fin S.K) (s : Fin (S.n i)) :
    HBPoly S.d →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun γ => HBPair (S.symbols i s)
    (fun x => ∏ j, x j ^ γ j) (S.nodes i))

lemma hb_observation_linear_apply (S : HBSetting) (i : Fin S.K) (s : Fin (S.n i))
    (p : HBPoly S.d) : hb_observation_linear S i s p = HBObservation S i s p :=
  hb_observation_linear_aux _ _ _

lemma hb_partial_separable {d : ℕ} (f : Fin d → ℝ → ℝ) (j : Fin d) :
    HBPartial j (fun x => ∏ l, f l (x l)) =
      fun x => ∏ l, (if l = j then deriv (f l) else f l) (x l) := by
  classical
  funext x
  unfold HBPartial
  have he (t : ℝ) : (∏ l : Fin d, f l (x l + if l = j then t else 0)) =
      (∏ l ∈ Finset.univ.erase j, f l (x l)) * f j (x j + t) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    congr 1
    · apply Finset.prod_congr rfl
      intro l hl
      simp [Finset.ne_of_mem_erase hl]
    · simp
  simp_rw [he]
  rw [deriv_const_mul_field, deriv_comp_const_add, add_zero]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  congr 1
  · apply Finset.prod_congr rfl
    intro l hl
    simp [Finset.ne_of_mem_erase hl]
  · simp

lemma hb_iterate_separable {d : ℕ} (f : Fin d → ℝ → ℝ) (j : Fin d) (n : ℕ) :
    HBIterate (HBPartial j) n (fun x => ∏ l, f l (x l)) =
      fun x => ∏ l, (if l = j then iteratedDeriv n (f l) else f l) (x l) := by
  classical
  induction n with
  | zero => simp [HBIterate, iteratedDeriv_zero]
  | succ n ih =>
    rw [HBIterate, ih, hb_partial_separable]
    funext x
    apply Finset.prod_congr rfl
    intro l _
    by_cases h : l = j <;> simp [h, iteratedDeriv_succ]

lemma hb_fold_separable {d : ℕ} (f : Fin d → ℝ → ℝ) (β : HBMultiIndex d)
    (l : List (Fin d)) (hl : l.Nodup) :
    l.foldl (fun g j => HBIterate (HBPartial j) (β j) g) (fun x => ∏ j, f j (x j)) =
      fun x => ∏ j, (if j ∈ l then iteratedDeriv (β j) (f j) else f j) (x j) := by
  classical
  induction l generalizing f with
  | nil => simp
  | cons j l ih =>
    rw [List.foldl_cons, hb_iterate_separable, ih _ (List.nodup_cons.mp hl).2]
    funext x
    apply Finset.prod_congr rfl
    intro a _
    by_cases ha : a = j
    · subst a
      simp [(List.nodup_cons.mp hl).1]
    · simp [ha]

lemma hb_multi_separable {d : ℕ} (β : HBMultiIndex d) (f : Fin d → ℝ → ℝ) :
    HBMultiDerivative β (fun x => ∏ j, f j (x j)) =
      fun x => ∏ j, iteratedDeriv (β j) (f j) (x j) := by
  classical
  unfold HBMultiDerivative
  rw [hb_fold_separable _ _ _ (List.nodup_ofFn_ofInjective (fun _ _ h => h))]
  simp

lemma hb_multi_centered_monomial {d : ℕ} (β γ : HBMultiIndex d) (z : HBPoint d) :
    HBMultiDerivative β (fun x => ∏ j, (x j - z j) ^ γ j) z =
      if β = γ then ∏ j, ((β j).factorial : ℝ) else (0 : ℝ) := by
  classical
  rw [hb_multi_separable β (fun j t => (t - z j) ^ γ j)]
  have hh (j : Fin d) :
      iteratedDeriv (β j) (fun t : ℝ => (t - z j) ^ γ j) (z j) =
        if β j = γ j then ((β j).factorial : ℝ) else 0 := by
    rw [iteratedDeriv_comp_sub_const (β j) (fun t : ℝ => t ^ γ j) (z j)]
    simp only [sub_self, iteratedDeriv_fun_pow_zero]
    split_ifs <;> simp_all
  simp_rw [hh]
  by_cases h : β = γ
  · subst γ
    simp
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ : ∃ j, β j ≠ γ j := by
      by_contra! ha
      exact h (funext ha)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma hb_pair_centered_monomial {d : ℕ} (q : HBPoly d) (γ : HBMultiIndex d) (z : HBPoint d) :
    HBPair q (fun x => ∏ j, (x j - z j) ^ γ j) z =
      q γ * ∏ j, ((γ j).factorial : ℝ) := by
  classical
  unfold HBPair Finsupp.sum
  simp_rw [hb_multi_centered_monomial]
  rw [Finset.sum_eq_single γ]
  · simp
  · intro b hb hn
    simp [hn]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

lemma hb_factorial_ne_zero {d : ℕ} (γ : HBMultiIndex d) :
    (∏ j, ((γ j).factorial : ℝ)) ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun j _ => by positivity

abbrev HBDegreeIndex (d m : ℕ) := {β : HBMultiIndex d // HBOrder β ≤ m}

lemma hb_order_coord {d : ℕ} (β : HBMultiIndex d) (j : Fin d) : β j ≤ HBOrder β :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

instance hb_degree_index_finite (d m : ℕ) : Finite (HBDegreeIndex d m) := by
  let f : HBDegreeIndex d m → (Fin d → Fin (m + 1)) := fun β j =>
    ⟨β.val j, Nat.lt_succ_of_le ((hb_order_coord β.val j).trans β.property)⟩
  exact Finite.of_injective f (fun β γ h => Subtype.ext (funext fun j =>
    congrArg Fin.val (congrFun h j)))

noncomputable instance hb_degree_index_fintype (d m : ℕ) : Fintype (HBDegreeIndex d m) :=
  Fintype.ofFinite _

noncomputable def hb_coeff_poly {d m : ℕ} (c : HBDegreeIndex d m → ℝ) : HBPoly d :=
  ∑ β, Finsupp.single β.val (c β)

lemma hb_coeff_poly_apply {d m : ℕ} (c : HBDegreeIndex d m → ℝ) (γ : HBMultiIndex d) :
    hb_coeff_poly c γ = if h : HBOrder γ ≤ m then c ⟨γ,h⟩ else 0 := by
  classical
  unfold hb_coeff_poly
  rw [Finset.sum_apply']
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨γ,h⟩ : HBDegreeIndex d m)]
    · simp
    · intro β _ hn
      have he : β.val ≠ γ := fun he => hn (Subtype.ext he)
      simp [he]
    · simp
  · apply Finset.sum_eq_zero
    intro β _
    have he : β.val ≠ γ := fun he => h (he ▸ β.property)
    simp [he]

lemma hb_coeff_poly_degree {d m : ℕ} (c : HBDegreeIndex d m → ℝ) :
    HBDegreeLE m (hb_coeff_poly c) := by
  intro β hβ
  by_contra! h
  apply hβ
  simp [hb_coeff_poly_apply, show ¬ HBOrder β ≤ m by omega]

lemma hb_coeff_poly_of_degree {d m : ℕ} (p : HBPoly d) (hp : HBDegreeLE m p) :
    hb_coeff_poly (fun β : HBDegreeIndex d m => p β.val) = p := by
  ext β
  simp only [hb_coeff_poly_apply]
  split_ifs with h
  · rfl
  · by_contra hn
    exact h (hp β (by simpa using Ne.symm hn))

lemma hb_eval_coeff_poly {d m : ℕ} (c : HBDegreeIndex d m → ℝ) (x : HBPoint d) :
    HBEval (hb_coeff_poly c) x = ∑ β : HBDegreeIndex d m, c β * ∏ j, x j ^ β.val j := by
  rw [← hb_eval_linear_combination, hb_coeff_poly, map_sum]
  simp [Finsupp.linearCombination_single, smul_eq_mul]

lemma hb_observation_coeff_poly (S : HBSetting) (i : Fin S.K) (s : Fin (S.n i))
    (c : HBDegreeIndex S.d S.m → ℝ) :
    HBObservation S i s (hb_coeff_poly c) =
      ∑ β : HBDegreeIndex S.d S.m, HBObservation S i s (HBMonomial β.val) * c β := by
  simp only [← hb_observation_linear_apply, hb_coeff_poly, map_sum, HBMonomial,
    hb_observation_linear, Finsupp.linearCombination_single, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro β _
  ring

noncomputable def hb_from_mv {d : ℕ} :
    MvPolynomial (Fin d) ℝ ≃ₗ[ℝ] HBPoly d :=
  (AddMonoidAlgebra.coeffLinearEquiv ℝ).trans
    (Finsupp.domLCongr (Finsupp.equivFunOnFinite : (Fin d →₀ ℕ) ≃ HBMultiIndex d))

lemma hb_from_mv_single {d : ℕ} (β : Fin d →₀ ℕ) (a : ℝ) :
    hb_from_mv (MvPolynomial.monomial β a) = Finsupp.single (fun j => β j) a := by
  simp only [hb_from_mv, LinearEquiv.trans_apply, AddMonoidAlgebra.coeffLinearEquiv_apply]
  change (Finsupp.domLCongr _ : _ ≃ₗ[ℝ] _) (Finsupp.single β a) = _
  exact Finsupp.domLCongr_single Finsupp.equivFunOnFinite β a

lemma hb_from_mv_eval {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (x : HBPoint d) :
    HBEval (hb_from_mv p) x = MvPolynomial.eval x p := by
  rw [← hb_eval_linear_combination]
  induction p using MvPolynomial.induction_on' with
  | monomial β a =>
    rw [hb_from_mv_single, Finsupp.linearCombination_single, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), smul_eq_mul]
  | add p q hp hq =>
    rw [map_add, map_add, MvPolynomial.eval_add, hp, hq]

lemma hb_from_mv_degree {d m : ℕ} (p : MvPolynomial (Fin d) ℝ)
    (h : p.totalDegree ≤ m) : HBDegreeLE m (hb_from_mv p) := by
  intro β hβ
  let b : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm β
  have he : hb_from_mv p β = p.coeff b := by
    simp [hb_from_mv, Finsupp.domLCongr_apply, Finsupp.domCongr_apply, b,
      Finsupp.equivMapDomain_apply]
  rw [he] at hβ
  have hm := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hβ)
  have hh : HBOrder β = b.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rfl
  rw [hh]
  exact hm.trans h

noncomputable def hb_centered_poly {d : ℕ} (z : HBPoint d) (γ : HBMultiIndex d) : HBPoly d :=
  hb_from_mv (∏ j, (MvPolynomial.X j - MvPolynomial.C (z j)) ^ γ j)

lemma hb_centered_poly_eval {d : ℕ} (z : HBPoint d) (γ : HBMultiIndex d) :
    HBEval (hb_centered_poly z γ) = fun x => ∏ j, (x j - z j) ^ γ j := by
  funext x
  rw [hb_centered_poly, hb_from_mv_eval]
  simp

lemma hb_centered_poly_degree {d : ℕ} (z : HBPoint d) (γ : HBMultiIndex d) :
    HBDegreeLE (HBOrder γ) (hb_centered_poly z γ) := by
  apply hb_from_mv_degree
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  unfold HBOrder
  apply Finset.sum_le_sum
  intro j _
  apply (MvPolynomial.totalDegree_pow _ _).trans
  have h := MvPolynomial.totalDegree_sub_C_le (MvPolynomial.X j) (z j)
  rw [MvPolynomial.totalDegree_X] at h
  simpa using Nat.mul_le_mul_left (γ j) h

lemma hb_combine_degree (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K)
    (c : Fin (S.n i) → ℝ) : HBDegreeLE S.m (HBCombine S i c) := by
  intro β hβ
  by_contra! h
  apply hβ
  unfold HBCombine
  rw [Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro s _
  have hs : S.symbols i s β = 0 := by
    by_contra hn
    exact (not_le_of_gt h) (ha.2.2.2.2.1 i s β hn)
  simp [hs]

lemma hb_node_independent (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K)
    (c : Fin (S.n i) → ℝ)
    (hc : ∀ p : HBPoly S.d, HBDegreeLE S.m p →
      ∑ s, c s * HBObservation S i s p = 0) : c = 0 := by
  have hq : HBCombine S i c = 0 := by
    ext β
    by_contra hn
    have hd := hb_combine_degree S ha i c β (by simpa using hn)
    have hp : HBDegreeLE S.m (hb_centered_poly (S.nodes i) β) :=
      fun γ hg => (hb_centered_poly_degree _ _ γ hg).trans hd
    have he := hc _ hp
    simp only [HBObservation] at he
    rw [← hb_pair_combine S i c] at he
    simp only [hb_centered_poly_eval,
      hb_pair_centered_monomial] at he
    exact hn (by simpa using (mul_eq_zero.mp he).resolve_right (hb_factorial_ne_zero β))
  funext s
  exact (Fintype.linearIndependent_iff.mp (ha.2.2.2.2.2.2.2.2.1 i) c hq s)

abbrev HBRow (S : HBSetting) := (j : Fin S.K) × Fin (S.n j)

noncomputable def hb_obs_matrix (S : HBSetting) :
    Matrix (HBRow S) (HBDegreeIndex S.d S.m) ℝ :=
  fun o β => HBObservation S o.1 o.2 (HBMonomial β.val)

lemma hb_obs_matrix_apply (S : HBSetting) (c : HBDegreeIndex S.d S.m → ℝ)
    (o : HBRow S) :
    (hb_obs_matrix S).mulVec c o = HBObservation S o.1 o.2 (hb_coeff_poly c) := by
  rw [hb_observation_coeff_poly]
  rfl

lemma hb_obs_matrix_ker (S : HBSetting) (ha : HBAssumptions S)
    (c : HBDegreeIndex S.d S.m → ℝ) (hc : (hb_obs_matrix S).mulVec c = 0) : c = 0 := by
  have hp := ha.2.2.2.2.2.2.2.2.2 (hb_coeff_poly c) (hb_coeff_poly_degree c)
    (fun j s => by rw [← hb_obs_matrix_apply S c ⟨j,s⟩, hc]; rfl)
  funext β
  have he := congrArg (fun p : HBPoly S.d => p β.val) hp
  simpa [hb_coeff_poly_apply, β.property] using he

lemma hb_obs_matrix_node_ker (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K)
    (a : HBRow S → ℝ) (hs : ∀ o, o.1 ≠ i → a o = 0)
    (h : (hb_obs_matrix S).transpose.mulVec a = 0) : a = 0 := by
  classical
  have h0 (p : HBPoly S.d) (hp : HBDegreeLE S.m p) :
      ∑ s, a ⟨i,s⟩ * HBObservation S i s p = 0 := by
    let c : HBDegreeIndex S.d S.m → ℝ := fun β => p β.val
    have he : ∑ o : HBRow S, a o * (hb_obs_matrix S).mulVec c o = 0 := by
      change dotProduct a ((hb_obs_matrix S).mulVec c) = 0
      rw [← Matrix.dotProduct_transpose_mulVec, h, dotProduct_zero]
    have hcp : hb_coeff_poly c = p := hb_coeff_poly_of_degree p hp
    simp_rw [hb_obs_matrix_apply, hcp] at he
    rw [Fintype.sum_sigma, Finset.sum_eq_single i] at he
    · exact he
    · intro j _ hj
      exact Finset.sum_eq_zero fun s _ => by simp [hs ⟨j,s⟩ hj]
    · simp
  have h1 := hb_node_independent S ha i (fun s => a ⟨i,s⟩) h0
  funext o
  rcases o with ⟨j,s⟩
  by_cases e : j = i
  · subst j
    exact congrFun h1 s
  · exact hs ⟨j,s⟩ e

noncomputable def hb_t (S : HBSetting) (j : Fin S.K) (x : HBPoint S.d) : ℝ :=
  (∑ l : Fin S.d, (x l - S.nodes j l)^2)^(S.alpha / 2)

noncomputable def hb_inv_weight (S : HBSetting) (x : HBPoint S.d) (o : HBRow S) : ℝ :=
  hb_t S o.1 x / S.rho o.1 x

lemma hb_t_pos (S : HBSetting) (j : Fin S.K) (x : HBPoint S.d)
    (h : x ≠ S.nodes j) : 0 < hb_t S j x := by
  unfold hb_t
  apply pow_pos
  apply lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro he
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun l (_ : l ∈ Finset.univ) =>
    sq_nonneg (x l - S.nodes j l))).mp he.symm
  apply h
  funext l
  have hh := h0 l (Finset.mem_univ l)
  nlinarith

lemma hb_inv_weight_nonneg (S : HBSetting) (ha : HBAssumptions S)
    {x : HBPoint S.d} (hx : x ∈ S.Ω) (o : HBRow S) : 0 ≤ hb_inv_weight S x o := by
  unfold hb_inv_weight hb_t
  exact div_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
    (le_of_lt ((ha.2.2.2.2.2.2.2.1 o.1).2 x hx))

lemma hb_inv_weight_pos (S : HBSetting) (ha : HBAssumptions S) {x : HBPoint S.d}
    (hx : x ∈ S.Ω) (o : HBRow S) (h : x ≠ S.nodes o.1) : 0 < hb_inv_weight S x o :=
  div_pos (hb_t_pos S o.1 x h) ((ha.2.2.2.2.2.2.2.1 o.1).2 x hx)

lemma hb_inv_weight_smooth (S : HBSetting) (ha : HBAssumptions S) (o : HBRow S) (n : ℕ) :
    ContDiffOn ℝ n (fun x => hb_inv_weight S x o) S.Ω := by
  unfold hb_inv_weight hb_t
  apply ContDiffOn.div
  · apply ContDiffOn.pow
    apply ContDiffOn.sum
    intro j _
    exact (((contDiff_apply ℝ (fun _ : Fin S.d => ℝ) j).sub contDiff_const).pow 2).contDiffOn
  · exact (ha.2.2.2.2.2.2.2.1 o.1).1 n
  · intro x hx
    exact ((ha.2.2.2.2.2.2.2.1 o.1).2 x hx).ne'

abbrev HBSystemIndex (S : HBSetting) := HBRow S ⊕ HBDegreeIndex S.d S.m

noncomputable def hb_system (S : HBSetting) (x : HBPoint S.d) :
    Matrix (HBSystemIndex S) (HBSystemIndex S) ℝ := by
  classical
  exact Matrix.fromBlocks (Matrix.diagonal (hb_inv_weight S x)) (hb_obs_matrix S)
    (hb_obs_matrix S).transpose 0

lemma hb_system_mulVec (S : HBSetting) (x : HBPoint S.d) (v : HBSystemIndex S → ℝ) :
    (hb_system S x).mulVec v =
      Sum.elim (fun o => hb_inv_weight S x o * v (Sum.inl o) +
        (hb_obs_matrix S).mulVec (fun β => v (Sum.inr β)) o)
      ((hb_obs_matrix S).transpose.mulVec (fun o => v (Sum.inl o))) := by
  classical
  unfold hb_system
  rw [Matrix.fromBlocks_mulVec]
  funext j
  cases j <;> simp [Matrix.mulVec_diagonal] <;> rfl

lemma hb_system_ker (S : HBSetting) (ha : HBAssumptions S) {x : HBPoint S.d} (hx : x ∈ S.Ω)
    (v : HBSystemIndex S → ℝ) (hv : (hb_system S x).mulVec v = 0) : v = 0 := by
  classical
  let a : HBRow S → ℝ := fun o => v (Sum.inl o)
  let c : HBDegreeIndex S.d S.m → ℝ := fun β => v (Sum.inr β)
  rw [hb_system_mulVec] at hv
  have h1 (o : HBRow S) : hb_inv_weight S x o * a o + (hb_obs_matrix S).mulVec c o = 0 :=
    congrFun hv (Sum.inl o)
  have h2 : (hb_obs_matrix S).transpose.mulVec a = 0 := funext fun β => congrFun hv (Sum.inr β)
  have hdot : dotProduct a ((hb_obs_matrix S).mulVec c) = 0 := by
    rw [← Matrix.dotProduct_transpose_mulVec, h2, dotProduct_zero]
  have hsum : ∑ o : HBRow S, hb_inv_weight S x o * (a o)^2 = 0 := by
    have he (o : HBRow S) : hb_inv_weight S x o * (a o)^2 =
        -(a o * (hb_obs_matrix S).mulVec c o) := by
      calc
        _ = a o * (hb_inv_weight S x o * a o) := by ring
        _ = _ := by rw [eq_neg_of_add_eq_zero_left (h1 o)]; ring
    simp_rw [he]
    rw [Finset.sum_neg_distrib, ← dotProduct, hdot, neg_zero]
  have hn (o : HBRow S) (ho : x ≠ S.nodes o.1) : a o = 0 := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun o _ =>
      mul_nonneg (hb_inv_weight_nonneg S ha hx o) (sq_nonneg _))).mp hsum o (Finset.mem_univ o)
    have hpos := hb_inv_weight_pos S ha hx o ho
    exact (sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left hpos.ne'))
  have ha0 : a = 0 := by
    by_cases he : ∃ i, x = S.nodes i
    · obtain ⟨i,hi⟩ := he
      apply hb_obs_matrix_node_ker S ha i a _ h2
      intro o ho
      apply hn o
      intro hh
      exact ho (ha.2.2.2.1 (hh.symm.trans hi))
    · funext o
      exact hn o (fun h => he ⟨o.1,h⟩)
  have hc0 : c = 0 := by
    apply hb_obs_matrix_ker S ha
    funext o
    simpa [ha0] using h1 o
  funext o
  cases o with
  | inl o => exact congrFun ha0 o
  | inr β => exact congrFun hc0 β

lemma hb_system_det_ne_zero (S : HBSetting) (ha : HBAssumptions S)
    {x : HBPoint S.d} (hx : x ∈ S.Ω) : (hb_system S x).det ≠ 0 := by
  classical
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  apply sub_eq_zero.mp
  apply hb_system_ker S ha hx
  rw [Matrix.mulVec_sub, h, sub_self]

lemma hb_system_smooth (S : HBSetting) (ha : HBAssumptions S) (r s : HBSystemIndex S)
    (n : ℕ) : ContDiffOn ℝ n (fun x => hb_system S x r s) S.Ω := by
  classical
  cases r <;> cases s
  · unfold hb_system
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
    split_ifs
    · exact hb_inv_weight_smooth S ha _ n
    · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const

lemma hb_det_smooth {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (HBPoint d)} (A : HBPoint d → Matrix ι ι ℝ) (n : ℕ)
    (hA : ∀ r s, ContDiffOn ℝ n (fun x => A x r s) U) :
    ContDiffOn ℝ n (fun x => (A x).det) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  apply contDiffOn_const.mul
  exact contDiffOn_prod (fun j _ => hA (σ j) j)

noncomputable def hb_system_rhs (S : HBSetting) (y : HBValues S) :
    HBSystemIndex S → ℝ := Sum.elim (fun o => y o.1 o.2) 0

noncomputable def hb_solution (S : HBSetting) (y : HBValues S) (x : HBPoint S.d) :
    HBSystemIndex S → ℝ := by
  classical
  exact ((hb_system S x).det)⁻¹ • (hb_system S x).cramer (hb_system_rhs S y)

lemma hb_solution_eq (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S)
    {x : HBPoint S.d} (hx : x ∈ S.Ω) :
    (hb_system S x).mulVec (hb_solution S y x) = hb_system_rhs S y := by
  classical
  rw [hb_solution, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul,
    inv_mul_cancel₀ (hb_system_det_ne_zero S ha hx), one_smul]

lemma hb_solution_smooth (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S)
    (r : HBSystemIndex S) (n : ℕ) : ContDiffOn ℝ n (fun x => hb_solution S y x r) S.Ω := by
  classical
  have h1 : ContDiffOn ℝ n (fun x => (hb_system S x).det⁻¹) S.Ω :=
    (hb_det_smooth _ n (fun r s => hb_system_smooth S ha r s n)).inv
      (fun _ hx => hb_system_det_ne_zero S ha hx)
  have h2 : ContDiffOn ℝ n (fun x => ((hb_system S x).updateCol r (hb_system_rhs S y)).det) S.Ω := by
    apply hb_det_smooth
    intro a b
    by_cases h : b = r
    · subst b
      simpa [Matrix.updateCol_apply] using
        (contDiffOn_const : ContDiffOn ℝ n (fun _ : HBPoint S.d => hb_system_rhs S y a) S.Ω)
    · simpa [Matrix.updateCol_apply, h] using hb_system_smooth S ha a b n
  simpa only [hb_solution, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] using h1.mul h2

noncomputable def hb_fit (S : HBSetting) (y : HBValues S) (x : HBPoint S.d) : HBPoly S.d :=
  hb_coeff_poly (fun β => hb_solution S y x (Sum.inr β))

noncomputable def hb_approximant (S : HBSetting) (y : HBValues S) (x : HBPoint S.d) : ℝ :=
  HBEval (hb_fit S y x) x

lemma hb_fit_degree (S : HBSetting) (y : HBValues S) (x : HBPoint S.d) :
    HBDegreeLE S.m (hb_fit S y x) := hb_coeff_poly_degree _

lemma hb_fit_residual (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S)
    {x : HBPoint S.d} (hx : x ∈ S.Ω) (o : HBRow S) :
    HBObservation S o.1 o.2 (hb_fit S y x) - y o.1 o.2 =
      -(hb_inv_weight S x o * hb_solution S y x (Sum.inl o)) := by
  have h := hb_solution_eq S ha y hx
  rw [hb_system_mulVec] at h
  have he := congrFun h (Sum.inl o)
  change hb_inv_weight S x o * hb_solution S y x (Sum.inl o) +
      (hb_obs_matrix S).mulVec (fun β => hb_solution S y x (Sum.inr β)) o = y o.1 o.2 at he
  rw [hb_obs_matrix_apply, ← hb_fit] at he
  linarith

lemma hb_weight_mul_inv (S : HBSetting) (ha : HBAssumptions S) {x : HBPoint S.d}
    (hx : x ∈ S.Ω) (o : HBRow S) (hn : x ≠ S.nodes o.1) :
    HBWeight S o.1 x * hb_inv_weight S x o = 1 := by
  unfold HBWeight hb_inv_weight hb_t
  have ht := (hb_t_pos S o.1 x hn).ne'
  have hr := ((ha.2.2.2.2.2.2.2.1 o.1).2 x hx).ne'
  unfold hb_t at ht
  field_simp

lemma hb_weight_pos (S : HBSetting) (ha : HBAssumptions S) {x : HBPoint S.d}
    (hx : x ∈ S.Ω) (j : Fin S.K) (hn : x ≠ S.nodes j) :
    0 < HBWeight S j x :=
  div_pos ((ha.2.2.2.2.2.2.2.1 j).2 x hx) (hb_t_pos S j x hn)

lemma hb_objective_sum_rows (S : HBSetting) (y : HBValues S) (x : HBPoint S.d)
    (p : HBPoly S.d) :
    HBObjective S y x p = ∑ o : HBRow S,
      HBWeight S o.1 x * (HBObservation S o.1 o.2 p - y o.1 o.2)^2 := by
  unfold HBObjective
  simp_rw [Fintype.sum_sigma, Finset.mul_sum]

lemma hb_fit_objective_gap (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S)
    {x : HBPoint S.d} (hx : x ∈ S.Ω) (hn : ∀ j, x ≠ S.nodes j)
    (p : HBPoly S.d) (hp : HBDegreeLE S.m p) :
    HBObjective S y x p = HBObjective S y x (hb_fit S y x) +
      ∑ o : HBRow S, HBWeight S o.1 x *
        (HBObservation S o.1 o.2 p - HBObservation S o.1 o.2 (hb_fit S y x))^2 := by
  classical
  let a : HBRow S → ℝ := fun o => hb_solution S y x (Sum.inl o)
  let c : HBDegreeIndex S.d S.m → ℝ := fun β => p β.val - hb_solution S y x (Sum.inr β)
  have h1 : (hb_obs_matrix S).transpose.mulVec a = 0 := by
    have h := hb_solution_eq S ha y hx
    rw [hb_system_mulVec] at h
    exact funext fun β => congrFun h (Sum.inr β)
  have hc (o : HBRow S) : (hb_obs_matrix S).mulVec c o =
      HBObservation S o.1 o.2 p - HBObservation S o.1 o.2 (hb_fit S y x) := by
    change (hb_obs_matrix S).mulVec ((fun β => p β.val) -
      (fun β => hb_solution S y x (Sum.inr β))) o = _
    rw [Matrix.mulVec_sub]
    change (hb_obs_matrix S).mulVec (fun β => p β.val) o -
      (hb_obs_matrix S).mulVec (fun β => hb_solution S y x (Sum.inr β)) o = _
    rw [hb_obs_matrix_apply, hb_obs_matrix_apply, hb_coeff_poly_of_degree p hp, hb_fit]
  have hdot : dotProduct a ((hb_obs_matrix S).mulVec c) = 0 := by
    rw [← Matrix.dotProduct_transpose_mulVec, h1, dotProduct_zero]
  have he (o : HBRow S) :
      HBWeight S o.1 x * (HBObservation S o.1 o.2 p - y o.1 o.2)^2 =
        HBWeight S o.1 x * (HBObservation S o.1 o.2 (hb_fit S y x) - y o.1 o.2)^2 +
        HBWeight S o.1 x * ((hb_obs_matrix S).mulVec c o)^2 -
        2 * (a o * (hb_obs_matrix S).mulVec c o) := by
    rw [hc]
    have hr := hb_fit_residual S ha y hx o
    have hw := hb_weight_mul_inv S ha hx o (hn o.1)
    have hh : HBWeight S o.1 x *
        (HBObservation S o.1 o.2 (hb_fit S y x) - y o.1 o.2) = - a o := by
      rw [hr, mul_neg, ← mul_assoc, hw, one_mul]
    nlinarith only [hh, congrArg (fun z : ℝ =>
      z * (2 * (HBObservation S o.1 o.2 p - HBObservation S o.1 o.2 (hb_fit S y x)))) hh]
  simp_rw [hb_objective_sum_rows, he, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← hc]
  change _ + _ - 2 * dotProduct a ((hb_obs_matrix S).mulVec c) = _
  rw [hdot, mul_zero, sub_zero]

lemma hb_fit_minimizes (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S)
    {x : HBPoint S.d} (hx : x ∈ S.Ω) (hn : ∀ j, x ≠ S.nodes j)
    (p : HBPoly S.d) (hp : HBDegreeLE S.m p) :
    HBObjective S y x (hb_fit S y x) ≤ HBObjective S y x p := by
  rw [hb_fit_objective_gap S ha y hx hn p hp]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun o _ =>
    mul_nonneg (hb_weight_pos S ha hx o.1 (hn o.1)).le (sq_nonneg _))

lemma hb_fit_unique (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S)
    {x : HBPoint S.d} (hx : x ∈ S.Ω) (hn : ∀ j, x ≠ S.nodes j)
    (p : HBPoly S.d) (hp : HBDegreeLE S.m p)
    (hmin : HBObjective S y x p ≤ HBObjective S y x (hb_fit S y x)) :
    p = hb_fit S y x := by
  have h := hb_fit_objective_gap S ha y hx hn p hp
  rw [h] at hmin
  have hsum : ∑ o : HBRow S, HBWeight S o.1 x *
        (HBObservation S o.1 o.2 p - HBObservation S o.1 o.2 (hb_fit S y x))^2 = 0 := by
    apply le_antisymm (by linarith)
    exact Finset.sum_nonneg fun o _ => mul_nonneg (hb_weight_pos S ha hx o.1 (hn o.1)).le (sq_nonneg _)
  have ho (o : HBRow S) : HBObservation S o.1 o.2 p =
      HBObservation S o.1 o.2 (hb_fit S y x) := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun o _ =>
      mul_nonneg (hb_weight_pos S ha hx o.1 (hn o.1)).le (sq_nonneg _))).mp hsum o (Finset.mem_univ o)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left
      (hb_weight_pos S ha hx o.1 (hn o.1)).ne'))
  apply sub_eq_zero.mp
  apply ha.2.2.2.2.2.2.2.2.2
  · intro β hβ
    by_contra! hh
    apply hβ
    have hp0 : p β = 0 := Classical.byContradiction (fun h => (not_le_of_gt hh) (hp β h))
    have hf0 : hb_fit S y x β = 0 := Classical.byContradiction
      (fun h => (not_le_of_gt hh) (hb_fit_degree S y x β h))
    simp [hp0, hf0]
  · intro j s
    rw [← hb_observation_linear_apply, map_sub, hb_observation_linear_apply,
      hb_observation_linear_apply, ho ⟨j,s⟩, sub_self]

lemma hb_approximant_smooth (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S)
    (n : ℕ) : ContDiffOn ℝ n (hb_approximant S y) S.Ω := by
  unfold hb_approximant hb_fit
  simp_rw [hb_eval_coeff_poly]
  apply ContDiffOn.sum
  intro β _
  apply (hb_solution_smooth S ha y (Sum.inr β) n).mul
  apply contDiffOn_prod
  intro j _
  exact ((contDiff_apply ℝ (fun _ : Fin S.d => ℝ) j).pow _).contDiffOn

lemma hb_approximant_spec (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S) :
    HBIsSWIMLS S y (hb_approximant S y) := by
  refine ⟨hb_approximant_smooth S ha y, ?_⟩
  intro x hx hn
  exact ⟨hb_fit S y x, hb_fit_degree S y x, hb_fit_minimizes S ha y hx hn, rfl⟩

lemma hb_approximant_eq (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S)
    (u : HBPoint S.d → ℝ) (hu : HBIsSWIMLS S y u) :
    Set.EqOn u (hb_approximant S y) S.Ω := by
  classical
  let j : Fin S.d := ⟨0, by have := ha.1; omega⟩
  let : Nontrivial (HBPoint S.d) := Pi.nontrivial_at j
  let X : Set (HBPoint S.d) := ⋂ i : Fin S.K, ({S.nodes i} : Set (HBPoint S.d))ᶜ
  have hd : Dense X := dense_iInter_of_isOpen (fun _ => isOpen_compl_singleton)
    (fun i => dense_compl_singleton (S.nodes i))
  have he : Set.EqOn u (hb_approximant S y) (X ∩ S.Ω) := by
    intro x hx
    have hn : ∀ j, x ≠ S.nodes j := by simpa [X] using hx.1
    obtain ⟨p, hp, hmin, hu⟩ := hu.2 x hx.2 hn
    rw [hu, hb_approximant, hb_fit_unique S ha y hx.2 hn p hp
      (hmin _ (hb_fit_degree S y x))]
  exact he.of_subset_closure (hu.1 0).continuousOn
    (hb_approximant_smooth S ha y 0).continuousOn Set.inter_subset_right
    (by simpa [Set.inter_comm] using hd.open_subset_closure_inter ha.2.1)

lemma hb_pair_sum {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    {ι : Type} (s : Finset ι) (g : ι → HBPoint d → ℝ)
    (hg : ∀ a ∈ s, ∀ n : ℕ, ContDiffOn ℝ n (g a) U)
    (q : HBPoly d) {z : HBPoint d} (hz : z ∈ U) :
    HBPair q (fun x => ∑ a ∈ s, g a x) z = ∑ a ∈ s, HBPair q (g a) z := by
  unfold HBPair Finsupp.sum
  simp_rw [hb_multi_sum hU s g hg _ hz, Finset.mul_sum]
  exact Finset.sum_comm

noncomputable def hb_centered_coeff_map {d m : ℕ} (z : HBPoint d) :
    (HBDegreeIndex d m → ℝ) →ₗ[ℝ] (HBDegreeIndex d m → ℝ) where
  toFun c β := (∑ γ : HBDegreeIndex d m, c γ • hb_centered_poly z γ.val) β.val
  map_add' c c' := by
    funext β
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext β
    simp [mul_smul, Finset.mul_sum]

lemma hb_centered_sum_degree {d m : ℕ} (z : HBPoint d) (c : HBDegreeIndex d m → ℝ) :
    HBDegreeLE m (∑ γ : HBDegreeIndex d m, c γ • hb_centered_poly z γ.val) := by
  intro β hβ
  by_contra! hn
  apply hβ
  rw [Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro γ _
  have h0 : hb_centered_poly z γ.val β = 0 := by
    by_contra h
    exact (not_le_of_gt hn) ((hb_centered_poly_degree z γ.val β h).trans γ.property)
  simp [h0]

lemma hb_centered_sum_eval {d m : ℕ} (z : HBPoint d) (c : HBDegreeIndex d m → ℝ)
    (x : HBPoint d) :
    HBEval (∑ γ : HBDegreeIndex d m, c γ • hb_centered_poly z γ.val) x =
      ∑ γ : HBDegreeIndex d m, c γ * ∏ j, (x j - z j)^γ.val j := by
  simp only [← hb_eval_linear_combination, map_sum, map_smul, smul_eq_mul]
  simp only [hb_eval_linear_combination, hb_centered_poly_eval]

lemma hb_centered_sum_derivative {d m : ℕ} (z : HBPoint d) (c : HBDegreeIndex d m → ℝ)
    (β : HBDegreeIndex d m) :
    HBMultiDerivative β.val (HBEval (∑ γ : HBDegreeIndex d m, c γ • hb_centered_poly z γ.val)) z =
      c β * ∏ j, ((β.val j).factorial : ℝ) := by
  classical
  have he : HBEval (∑ γ : HBDegreeIndex d m, c γ • hb_centered_poly z γ.val) =
      fun x => ∑ γ : HBDegreeIndex d m, c γ * ∏ j, (x j - z j)^γ.val j :=
    funext (hb_centered_sum_eval z c)
  rw [he, hb_multi_sum (U := Set.univ) isOpen_univ Finset.univ _
    (fun γ _ n => (contDiff_const.mul (contDiff_prod fun j _ =>
      ((contDiff_apply ℝ (fun _ : Fin d => ℝ) j).sub contDiff_const).pow _)).contDiffOn)
    β.val (Set.mem_univ z)]
  change (∑ γ : HBDegreeIndex d m, HBMultiDerivative β.val (fun x => c γ * ∏ j, (x j - z j)^γ.val j) z) = _
  rw [Finset.sum_eq_single β]
  · rw [hb_multi_const_mul (U := Set.univ) isOpen_univ _
      (fun n => (contDiff_prod fun j _ =>
        ((contDiff_apply ℝ (fun _ : Fin d => ℝ) j).sub contDiff_const).pow _).contDiffOn)
      _ β.val (Set.mem_univ z)]
    simp only [hb_multi_centered_monomial]
    simp
  · intro γ _ hγ
    rw [hb_multi_const_mul (U := Set.univ) isOpen_univ _
      (fun n => (contDiff_prod fun j _ =>
        ((contDiff_apply ℝ (fun _ : Fin d => ℝ) j).sub contDiff_const).pow _).contDiffOn)
      _ β.val (Set.mem_univ z)]
    simp only [hb_multi_centered_monomial]
    have h : β.val ≠ γ.val := fun h => hγ (Subtype.ext h.symm)
    simp [h]
  · simp

lemma hb_centered_sum_repr {d m : ℕ} (z : HBPoint d) (p : HBPoly d) (hp : HBDegreeLE m p) :
    ∃ c : HBDegreeIndex d m → ℝ, p = ∑ γ : HBDegreeIndex d m, c γ • hb_centered_poly z γ.val := by
  let T := hb_centered_coeff_map (m := m) z
  have hker : ∀ c, T c = 0 → c = 0 := by
    intro c hc
    have he : (∑ γ : HBDegreeIndex d m, c γ • hb_centered_poly z γ.val) = 0 := by
      ext β
      by_cases h : HBOrder β ≤ m
      · exact congrFun hc ⟨β,h⟩
      · by_contra hn
        exact h (hb_centered_sum_degree z c β (by simpa using hn))
    funext β
    have h := hb_centered_sum_derivative z c β
    rw [he] at h
    have hz : HBEval (0 : HBPoly d) = 0 := by funext x; simp [HBEval]
    rw [hz] at h
    have h0 : HBMultiDerivative β.val (0 : HBPoint d → ℝ) = 0 := by
      unfold HBMultiDerivative
      generalize List.ofFn (fun j : Fin d => j) = l
      induction l with
      | nil => rfl
      | cons j l ih =>
        have he (n : ℕ) : HBIterate (HBPartial j) n (0 : HBPoint d → ℝ) = 0 := by
          induction n with
          | zero => rfl
          | succ n hn =>
            rw [HBIterate, hn]
            funext x
            simp [HBPartial]
        simpa only [List.foldl_cons, he] using ih
    rw [h0] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (hb_factorial_ne_zero β.val)
  have hinj : Function.Injective T := by
    intro c c' h
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, h, sub_self]
  obtain ⟨c,hc⟩ := LinearMap.injective_iff_surjective.mp hinj (fun β => p β.val)
  refine ⟨c, ?_⟩
  ext β
  by_cases h : HBOrder β ≤ m
  · exact (congrFun hc ⟨β,h⟩).symm
  · have h1 : p β = 0 := by by_contra hn; exact h (hp β hn)
    have h2 : (∑ γ : HBDegreeIndex d m, c γ • hb_centered_poly z γ.val) β = 0 := by
      by_contra hn
      exact h (hb_centered_sum_degree z c β hn)
    rw [h1, h2]

noncomputable def hb_centered_coeff {d m : ℕ} (z : HBPoint d) (p : HBPoly d)
    (β : HBDegreeIndex d m) : ℝ :=
  HBMultiDerivative β.val (HBEval p) z / ∏ j, ((β.val j).factorial : ℝ)

lemma hb_centered_expand {d m : ℕ} (z : HBPoint d) (p : HBPoly d) (hp : HBDegreeLE m p)
    (x : HBPoint d) :
    HBEval p x = ∑ β : HBDegreeIndex d m, hb_centered_coeff z p β *
      ∏ j, (x j - z j)^β.val j := by
  obtain ⟨c,hc⟩ := hb_centered_sum_repr z p hp
  have he (β : HBDegreeIndex d m) : hb_centered_coeff z p β = c β := by
    rw [hb_centered_coeff, hc, hb_centered_sum_derivative]
    exact mul_div_cancel_right₀ _ (hb_factorial_ne_zero β.val)
  simp_rw [he]
  rw [hc, hb_centered_sum_eval]

noncomputable def hb_line {d : ℕ} (x : HBPoint d) (j : Fin d) (t : ℝ) : HBPoint d :=
  fun l => x l + if l = j then t else 0

lemma hb_line_zero {d : ℕ} (x : HBPoint d) (j : Fin d) : hb_line x j 0 = x := by
  funext l
  by_cases h : l = j <;> simp [hb_line, h]

lemma hb_line_add {d : ℕ} (x : HBPoint d) (j : Fin d) (s t : ℝ) :
    hb_line (hb_line x j s) j t = hb_line x j (s+t) := by
  funext l
  by_cases h : l = j <;> simp [hb_line, h, add_assoc]

lemma hb_line_smooth {d : ℕ} (x : HBPoint d) (j : Fin d) (n : ℕ) :
    ContDiff ℝ n (hb_line x j) := by
  apply contDiff_pi.mpr
  intro l
  by_cases h : l = j
  · simpa [hb_line, h] using (contDiff_const.add contDiff_id :
      ContDiff ℝ n (fun t : ℝ => x l + t))
  · simp [hb_line, h]
    exact contDiff_const

lemma hb_iterate_line {d : ℕ} (g : HBPoint d → ℝ) (x : HBPoint d) (j : Fin d) (n : ℕ) (t : ℝ) :
    HBIterate (HBPartial j) n g (hb_line x j t) =
      iteratedDeriv n (fun s => g (hb_line x j s)) t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [HBIterate, iteratedDeriv_succ, HBPartial]
    change deriv (fun s => HBIterate (HBPartial j) n g (hb_line (hb_line x j t) j s)) 0 = _
    simp_rw [hb_line_add, ih]
    rw [deriv_comp_const_add, add_zero]

lemma hb_iterate_line_zero {d : ℕ} (g : HBPoint d → ℝ) (x : HBPoint d) (j : Fin d) (n : ℕ) :
    HBIterate (HBPartial j) n g x =
      iteratedDeriv n (fun s => g (hb_line x j s)) 0 := by
  simpa only [hb_line_zero] using hb_iterate_line g x j n 0

lemma hb_iterate_coord_other {d : ℕ} (g : HBPoint d → ℝ) (z : HBPoint d)
    (j l : Fin d) (hjl : l ≠ j) (n : ℕ) :
    HBIterate (HBPartial j) n (fun x => (x l - z l) * g x) =
      fun x => (x l - z l) * HBIterate (HBPartial j) n g x := by
  funext x
  rw [hb_iterate_line_zero, hb_iterate_line_zero g]
  simp only [hb_line, hjl, ite_false, add_zero]
  exact iteratedDeriv_const_smul_field (x l - z l)
    (fun t : ℝ => g (fun l => x l + if l = j then t else 0))

lemma hb_iterate_coord_same {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (g : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U)
    (z : HBPoint d) (j : Fin d) (n : ℕ) :
    Set.EqOn (HBIterate (HBPartial j) n (fun x => (x j - z j) * g x))
      (fun x => (x j - z j) * HBIterate (HBPartial j) n g x +
        (n : ℝ) * HBIterate (HBPartial j) (n-1) g x) U := by
  intro x hx
  rw [hb_iterate_line_zero]
  have hl (t : ℝ) : hb_line x j t j = x j + t := by simp [hb_line]
  simp_rw [hl]
  change iteratedDeriv n (fun t => (x j + t - z j) * g (hb_line x j t)) 0 = _
  let f : ℝ → ℝ := fun t => g (hb_line x j t)
  have hf : ContDiffAt ℝ n f 0 := by
    apply ContDiffAt.comp 0
    · rw [hb_line_zero]
      exact (hg n).contDiffAt (hU.mem_nhds hx)
    · exact (hb_line_smooth x j n).contDiffAt
  have hcoord : ContDiffAt ℝ n (fun t : ℝ => x j + t - z j) 0 := by fun_prop
  rw [iteratedDeriv_fun_mul hcoord hf]
  have he (k : ℕ) : iteratedDeriv k (fun t : ℝ => x j + t - z j) 0 =
      if k = 0 then x j - z j else if k = 1 then 1 else 0 := by
    have h : (fun t : ℝ => x j + t - z j) = fun t => t + (x j - z j) := by
      funext t
      ring
    rw [h]
    have hs := congrFun (iteratedDeriv_comp_add_const k (fun t : ℝ => t) (x j - z j)) 0
    simpa [iteratedDeriv_fun_id] using hs
  simp_rw [he]
  change (∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) *
      (if k = 0 then x j - z j else if k = 1 then 1 else 0) *
      iteratedDeriv (n-k) f 0) =
    (x j - z j) * HBIterate (HBPartial j) n g x +
      (n : ℝ) * HBIterate (HBPartial j) (n-1) g x
  rw [hb_iterate_line_zero g, hb_iterate_line_zero g]
  cases n with
  | zero => simp [f]
  | succ n =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp [f, add_comm]

noncomputable abbrev HBWord {d : ℕ} (l : List (Fin d)) (β : HBMultiIndex d) (g : HBPoint d → ℝ) :=
  l.foldl (fun f j => HBIterate (HBPartial j) (β j) f) g

lemma hb_iterate_add {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (g h : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U)
    (hh : ∀ n : ℕ, ContDiffOn ℝ n h U) (j : Fin d) (r : ℕ) :
    Set.EqOn (HBIterate (HBPartial j) r (fun x => g x + h x))
      (fun x => HBIterate (HBPartial j) r g x + HBIterate (HBPartial j) r h x) U := by
  let f : Bool → HBPoint d → ℝ := fun b => if b then g else h
  have hf (b : Bool) (_ : b ∈ Finset.univ) (n : ℕ) : ContDiffOn ℝ n (f b) U := by
    cases b <;> simp [f, hg, hh]
  simpa [f, Fintype.sum_bool, add_comm] using
    hb_iterate_sum hU Finset.univ f hf j r

lemma hb_word_add {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (l : List (Fin d)) (β : HBMultiIndex d)
    (g h : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U)
    (hh : ∀ n : ℕ, ContDiffOn ℝ n h U) :
    Set.EqOn (HBWord l β (fun x => g x + h x))
      (fun x => HBWord l β g x + HBWord l β h x) U := by
  induction l generalizing g h with
  | nil => exact fun _ _ => rfl
  | cons j l ih =>
    exact (hb_fold_congr hU l β (hb_iterate_add hU g h hg hh j (β j))).trans
      (ih _ _ (hb_iterate_smooth hU hg j (β j)) (hb_iterate_smooth hU hh j (β j)))

lemma hb_word_const_mul {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (l : List (Fin d)) (β : HBMultiIndex d)
    (g : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U) (a : ℝ) :
    Set.EqOn (HBWord l β (fun x => a * g x))
      (fun x => a * HBWord l β g x) U := by
  induction l generalizing g with
  | nil => exact fun _ _ => rfl
  | cons j l ih =>
    exact (hb_fold_congr hU l β (hb_iterate_const_mul hU g hg a j (β j))).trans
      (ih _ (hb_iterate_smooth hU hg j (β j)))

lemma hb_word_beta_congr {d : ℕ} (l : List (Fin d)) (β γ : HBMultiIndex d)
    (h : ∀ j ∈ l, β j = γ j) (g : HBPoint d → ℝ) :
    HBWord l β g = HBWord l γ g := by
  induction l generalizing g with
  | nil => rfl
  | cons j l ih =>
    simp only [HBWord, List.foldl_cons]
    rw [h j (by simp)]
    exact ih (fun a ha => h a (by simp [ha])) _

lemma hb_word_coord_notMem {d : ℕ} (l : List (Fin d)) (β : HBMultiIndex d)
    (g : HBPoint d → ℝ) (z : HBPoint d) (j : Fin d) (h : j ∉ l) :
    HBWord l β (fun x => (x j - z j) * g x) =
      fun x => (x j - z j) * HBWord l β g x := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih =>
    simp only [HBWord, List.foldl_cons]
    rw [hb_iterate_coord_other g z a j (by intro e; apply h; simp [e])]
    exact ih _ (fun he => h (by simp [he]))

def hb_lower {d : ℕ} (β : HBMultiIndex d) (j : Fin d) : HBMultiIndex d :=
  fun l => if l = j then β l - 1 else β l

lemma hb_word_coord {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (l : List (Fin d)) (hl : l.Nodup) (β : HBMultiIndex d)
    (g : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U) (z : HBPoint d) (j : Fin d)
    (hj : j ∈ l) :
    Set.EqOn (HBWord l β (fun x => (x j - z j) * g x))
      (fun x => (x j - z j) * HBWord l β g x +
        (β j : ℝ) * HBWord l (hb_lower β j) g x) U := by
  classical
  induction l generalizing g with
  | nil => simp at hj
  | cons a l ih =>
    have hnodup := List.nodup_cons.mp hl
    by_cases he : a = j
    · subst a
      have h1 := hb_iterate_coord_same hU g hg z j (β j)
      let f := HBIterate (HBPartial j) (β j) g
      let f' := HBIterate (HBPartial j) (β j - 1) g
      have hf := hb_iterate_smooth hU hg j (β j)
      have hf' := hb_iterate_smooth hU hg j (β j - 1)
      have hcoord (n : ℕ) : ContDiffOn ℝ n (fun x : HBPoint d => x j - z j) U :=
        ((contDiff_apply ℝ (fun _ : Fin d => ℝ) j).sub contDiff_const).contDiffOn
      have h2 := hb_word_add hU l β (fun x => (x j - z j) * f x)
        (fun x => (β j : ℝ) * f' x) (fun n => (hcoord n).mul (hf n))
        (fun n => contDiffOn_const.mul (hf' n))
      have h3 := hb_word_const_mul hU l β f' hf' (β j : ℝ)
      have h4 := hb_word_coord_notMem l β f z j hnodup.1
      have h5 := hb_word_beta_congr l β (hb_lower β j)
        (fun b hb => by simp [hb_lower, show b ≠ j from fun h => hnodup.1 (h ▸ hb)]) f'
      intro x hx
      change HBWord l β (HBIterate (HBPartial j) (β j) (fun x => (x j - z j) * g x)) x =
        (x j - z j) * HBWord l β f x +
          (β j : ℝ) * HBWord l (hb_lower β j) (HBIterate (HBPartial j) (hb_lower β j j) g) x
      simp only [hb_lower, ite_true]
      have h1' : Set.EqOn (HBWord l β (HBIterate (HBPartial j) (β j) (fun x => (x j - z j) * g x)))
          (HBWord l β (fun x => (x j - z j) * f x + (β j : ℝ) * f' x)) U :=
        hb_fold_congr hU l β h1
      rw [h1' hx, h2 hx]
      simp only [h4, h3 hx, h5]
      rfl
    · have hh : j ∈ l := by simpa [Ne.symm he] using hj
      have h1 := hb_iterate_coord_other g z a j (Ne.symm he) (β a)
      have h2 := ih hnodup.2 _ (hb_iterate_smooth hU hg a (β a)) hh
      intro x hx
      change HBWord l β (HBIterate (HBPartial a) (β a) (fun x => (x j - z j) * g x)) x =
        (x j - z j) * HBWord l β (HBIterate (HBPartial a) (β a) g) x +
          (β j : ℝ) * HBWord l (hb_lower β j) (HBIterate (HBPartial a) (hb_lower β j a) g) x
      rw [h1, h2 hx]
      simp [hb_lower, he]

lemma hb_multi_coord {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (β : HBMultiIndex d) (g : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U)
    (z : HBPoint d) (hz : z ∈ U) (j : Fin d) :
    HBMultiDerivative β (fun x => (x j - z j) * g x) z =
      (β j : ℝ) * HBMultiDerivative (hb_lower β j) g z := by
  have h := hb_word_coord hU (List.ofFn (fun j : Fin d => j))
    (List.nodup_ofFn_ofInjective fun _ _ h => h) β g hg z j (by simp)
  have he := h hz
  simpa [HBMultiDerivative] using he

noncomputable def hb_symbol_partial {d : ℕ} (j : Fin d) : HBPoly d →ₗ[ℝ] HBPoly d :=
  Finsupp.linearCombination ℝ (fun β => Finsupp.single (hb_lower β j) (β j : ℝ))

lemma hb_symbol_partial_single {d : ℕ} (j : Fin d) (β : HBMultiIndex d) (a : ℝ) :
    hb_symbol_partial j (Finsupp.single β a) = Finsupp.single (hb_lower β j) (a * (β j : ℝ)) := by
  simp [hb_symbol_partial, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

lemma hb_pair_coord {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (q : HBPoly d) (g : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U)
    (z : HBPoint d) (hz : z ∈ U) (j : Fin d) :
    HBPair q (fun x => (x j - z j) * g x) z =
      HBPair (hb_symbol_partial j q) g z := by
  simp only [HBPair, Finsupp.sum, hb_multi_coord hU _ g hg z hz j]

  change (∑ β ∈ q.support, q β * ((β j : ℝ) * HBMultiDerivative (hb_lower β j) g z)) =
    hb_pair_linear g z (hb_symbol_partial j q)
  rw [hb_symbol_partial, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [map_smul, hb_pair_linear, Finsupp.linearCombination_single, smul_eq_mul, smul_eq_mul]

lemma hb_second_symbol_partial {d : ℕ} (j : Fin d) (β : HBMultiIndex d) (a : ℝ) :
    hb_symbol_partial j (hb_symbol_partial j (Finsupp.single β a)) = HBSecondSymbolPartial j β a := by
  classical
  rw [hb_symbol_partial_single, hb_symbol_partial_single]
  unfold HBSecondSymbolPartial
  have hl : hb_lower (hb_lower β j) j =
      fun l => if l = j then β l - 2 else β l := by
    funext l
    by_cases h : l = j <;> simp [hb_lower, h]
    omega
  rw [hl]
  split_ifs with h
  · simp [hb_lower]
  · have hn : β j = 0 ∨ β j = 1 := by omega
    rcases hn with hn | hn <;> simp [hb_lower, hn]

lemma hb_laplacian_eq {d : ℕ} (q : HBPoly d) :
    HBLaplacian q = ∑ j : Fin d, hb_symbol_partial j (hb_symbol_partial j q) := by
  classical
  have hq : q = ∑ β ∈ q.support, Finsupp.single β (q β) := by
    symm
    exact Finsupp.sum_single q
  unfold HBLaplacian
  conv_rhs =>
    rw [hq]
  simp only [map_sum]
  rw [Finset.sum_comm]
  simp_rw [hb_second_symbol_partial]

lemma hb_pair_radial {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (q : HBPoly d) (g : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U)
    (z : HBPoint d) (hz : z ∈ U) :
    HBPair q (fun x => (∑ j : Fin d, (x j - z j)^2) * g x) z =
      HBPair (HBLaplacian q) g z := by
  classical
  have hs (j : Fin d) (n : ℕ) : ContDiffOn ℝ n (fun x : HBPoint d => x j - z j) U :=
    ((contDiff_apply ℝ (fun _ : Fin d => ℝ) j).sub contDiff_const).contDiffOn
  have he : (fun x => (∑ j : Fin d, (x j - z j)^2) * g x) =
      (fun x => ∑ j : Fin d, (x j - z j) * ((x j - z j) * g x)) := by
    funext x
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he, hb_pair_sum hU Finset.univ _
    (fun j _ n => (hs j n).mul ((hs j n).mul (hg n))) q hz, hb_laplacian_eq,
    ← hb_pair_linear_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hb_pair_coord hU q _ (fun n => (hs j n).mul (hg n)) z hz j,
    hb_pair_coord hU _ g hg z hz j, hb_pair_linear_apply]

lemma hb_pair_radial_iterate {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (r : ℕ) (q : HBPoly d) (g : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U)
    (z : HBPoint d) (hz : z ∈ U) :
    HBPair q (fun x => (∑ j : Fin d, (x j - z j)^2)^r * g x) z =
      HBPair (HBIterate HBLaplacian r q) g z := by
  induction r generalizing q with
  | zero => simp [HBIterate]
  | succ r ih =>
    have hs (n : ℕ) : ContDiffOn ℝ n
        (fun x => (∑ j : Fin d, (x j - z j)^2)^r * g x) U := by
      apply ContDiffOn.mul _ (hg n)
      apply ContDiffOn.pow
      apply ContDiffOn.sum
      intro j _
      exact (((contDiff_apply ℝ (fun _ : Fin d => ℝ) j).sub contDiff_const).pow 2).contDiffOn
    have he : (fun x => (∑ j : Fin d, (x j - z j)^2)^(r+1) * g x) =
        fun x => (∑ j : Fin d, (x j - z j)^2) *
          ((∑ j : Fin d, (x j - z j)^2)^r * g x) := by
      funext x
      rw [pow_succ']
      ring
    rw [he, hb_pair_radial hU q _ hs z hz, ih (HBLaplacian q)]
    have h (r : ℕ) : HBIterate HBLaplacian (r+1) q = HBIterate HBLaplacian r (HBLaplacian q) := by
      induction r with
      | zero => rfl
      | succ r hr => exact congrArg HBLaplacian hr
    rw [h]

lemma hb_lower_order {d : ℕ} (β : HBMultiIndex d) (j : Fin d) (h : 0 < β j) :
    HBOrder (hb_lower β j) + 1 = HBOrder β := by
  classical
  unfold HBOrder
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have he : (∑ l ∈ Finset.univ.erase j, hb_lower β j l) =
      ∑ l ∈ Finset.univ.erase j, β l := by
    apply Finset.sum_congr rfl
    intro l hl
    simp [hb_lower, Finset.ne_of_mem_erase hl]
  rw [he]
  simp only [hb_lower, ite_true]
  omega

lemma hb_centered_factor {d : ℕ} (β : HBMultiIndex d) (j : Fin d) (h : 0 < β j)
    (z x : HBPoint d) :
    (∏ l, (x l - z l)^β l) =
      (x j - z j) * ∏ l, (x l - z l)^(hb_lower β j l) := by
  classical
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have he : (∏ l ∈ Finset.univ.erase j, (x l - z l)^(hb_lower β j l)) =
      ∏ l ∈ Finset.univ.erase j, (x l - z l)^β l := by
    apply Finset.prod_congr rfl
    intro l hl
    simp [hb_lower, Finset.ne_of_mem_erase hl]
  rw [he]
  simp only [hb_lower, ite_true]
  conv_lhs => rw [show β j = β j - 1 + 1 by omega, pow_succ]
  ring

lemma hb_centered_smooth {d : ℕ} (z : HBPoint d) (γ : HBMultiIndex d) (n : ℕ) :
    ContDiff ℝ n (fun x : HBPoint d => ∏ j, (x j - z j)^γ j) := by
  apply contDiff_prod
  intro j _
  exact ((contDiff_apply ℝ (fun _ : Fin d => ℝ) j).sub contDiff_const).pow _

lemma hb_pair_add {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (g h : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U)
    (hh : ∀ n : ℕ, ContDiffOn ℝ n h U) (q : HBPoly d)
    {z : HBPoint d} (hz : z ∈ U) :
    HBPair q (fun x => g x + h x) z = HBPair q g z + HBPair q h z := by
  let f : Bool → HBPoint d → ℝ := fun b => if b then g else h
  have hf (b : Bool) (_ : b ∈ Finset.univ) (n : ℕ) : ContDiffOn ℝ n (f b) U := by
    cases b <;> simp [f, hg, hh]
  simpa [f, Fintype.sum_bool, add_comm] using hb_pair_sum hU Finset.univ f hf q hz

lemma hb_t_smooth (S : HBSetting) (i : Fin S.K) (n : ℕ) : ContDiff ℝ n (hb_t S i) := by
  unfold hb_t
  apply ContDiff.pow
  apply ContDiff.sum
  intro j _
  exact ((contDiff_apply ℝ (fun _ : Fin S.d => ℝ) j).sub contDiff_const).pow 2

lemma hb_multi_congr {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    {g h : HBPoint d → ℝ} (he : Set.EqOn g h U) (β : HBMultiIndex d) :
    Set.EqOn (HBMultiDerivative β g) (HBMultiDerivative β h) U := by
  unfold HBMultiDerivative
  generalize List.ofFn (fun j : Fin d => j) = l
  induction l generalizing g h with
  | nil => exact he
  | cons j l ih =>
    simp only [List.foldl_cons]
    exact ih (hb_iterate_congr hU he j (β j))

lemma hb_pair_congr {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (q : HBPoly d) {g h : HBPoint d → ℝ} (he : Set.EqOn g h U)
    {z : HBPoint d} (hz : z ∈ U) : HBPair q g z = HBPair q h z := by
  unfold HBPair Finsupp.sum
  exact Finset.sum_congr rfl fun β _ => by
    exact congrArg (fun a : ℝ => q β * a) (hb_multi_congr hU he β hz)

lemma hb_monomial_degree {d k : ℕ} (β : HBMultiIndex d) (h : HBOrder β ≤ k) :
    HBDegreeLE k (HBMonomial β) := by
  classical
  intro γ hg
  by_cases e : β = γ
  · simpa [← e] using h
  · exact (hg (by simp [HBMonomial, e])).elim

lemma hb_eval_smooth {d : ℕ} (p : HBPoly d) (n : ℕ) : ContDiff ℝ n (HBEval p) := by
  unfold HBEval Finsupp.sum
  apply ContDiff.sum
  intro β hβ
  apply contDiff_const.mul
  apply contDiff_prod
  intro j hj
  exact (contDiff_apply ℝ (fun _ : Fin d => ℝ) j).pow _

lemma hb_symbol_partial_eq {d : ℕ} (j : Fin d) (q : HBPoly d) :
    HBSymbolPartial j q = hb_symbol_partial j q := by
  classical
  unfold HBSymbolPartial hb_symbol_partial
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [Finsupp.smul_single, smul_eq_mul]
  by_cases h : 0 < β j
  · rw [if_pos h]
    rfl
  · have he : β j = 0 := by omega
    simp [h, he]

lemma hb_symbol_partial_degree {d m : ℕ} (j : Fin d) (q : HBPoly d)
    (hq : HBDegreeLE m q) : HBDegreeLE m (hb_symbol_partial j q) := by
  classical
  intro γ hg
  by_contra! hn
  apply hg
  rw [← hb_symbol_partial_eq]
  unfold HBSymbolPartial
  rw [Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro β hb
  split_ifs with ht
  · by_cases he : hb_lower β j = γ
    · have h := hb_lower_order β j ht
      rw [he] at h
      have := hq β (Finsupp.mem_support_iff.mp hb)
      omega
    · change Finsupp.single (hb_lower β j) _ γ = 0
      exact Finsupp.single_eq_of_ne (Ne.symm he)
  · rfl

def hb_degree_submodule (d m : ℕ) : Submodule ℝ (HBPoly d) where
  carrier := {p | HBDegreeLE m p}
  zero_mem' := by simp [HBDegreeLE]
  add_mem' := by
    intro p q hp hq β hβ
    by_contra! h
    have hp' : p β = 0 := by by_contra hn; exact (not_le_of_gt h) (hp β hn)
    have hq' : q β = 0 := by by_contra hn; exact (not_le_of_gt h) (hq β hn)
    exact hβ (by simp [hp', hq'])
  smul_mem' := by
    intro a p hp β hβ
    apply hp β
    intro h
    exact hβ (by simp [h])

lemma hb_completion_degree (S : HBSetting) (i : Fin S.K) (ha : HBAssumptions S)
    (q : HBPoly S.d) (hq : HBDClosureMember S i q) : HBDegreeLE S.m q := by
  apply hq (hb_degree_submodule S.d S.m)
  · intro p hp j
    rw [hb_symbol_partial_eq]
    exact hb_symbol_partial_degree j p hp
  · exact ha.2.2.2.2.1 i

private lemma hb_append_combine (S : HBSetting) (r : Fin S.K → ℕ)
    (extra : (j : Fin S.K) → Fin (r j) → HBPoly S.d) (i : Fin S.K)
    (c : Fin (S.n i) → ℝ) :
    HBCombine (HBAppendSetting S r extra) i (Fin.addCases c (fun _ => 0)) =
      HBCombine S i c := by
  change (∑ s : Fin (S.n i + r i), (@Fin.addCases (S.n i) (r i) (fun _ => ℝ) c (fun _ => 0) s) •
    (@Fin.addCases (S.n i) (r i) (fun _ => HBPoly S.d) (S.symbols i) (extra i) s)) = _
  rw [Fin.sum_univ_add]
  simp [HBCombine]

lemma hb_addCases_li {m n : ℕ} {d : ℕ} (v : Fin m → HBPoly d) (w : Fin n → HBPoly d)
    (hn : n = 0) (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ (Fin.addCases v w) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c h
  rw [Fin.sum_univ_add] at h
  have hz : (∑ s : Fin n, c (Fin.natAdd m s) • w s) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    have hs := s.isLt
    omega
  simp only [Fin.addCases_left, Fin.addCases_right, hz, add_zero] at h
  have hzero := Fintype.linearIndependent_iff.mp hv _ h
  intro s
  refine Fin.addCases (fun k => hzero k) (fun k => ?_) s
  have hk := k.isLt
  omega

lemma hb_completion_symbols_degree (S : HBSetting) (i : Fin S.K)
    (r : Fin S.K → ℕ) (extra : (j : Fin S.K) → Fin (r j) → HBPoly S.d)
    (ha : HBAssumptions S) (hc : HBCompletionBasis S i r extra) :
    ∀ (j : Fin S.K) (s : Fin (S.n j + r j)),
      HBDegreeLE S.m (Fin.addCases (S.symbols j) (extra j) s) := by
  classical
  have hc' : ∀ q : HBPoly S.d,
      (∃ c : Fin (S.n i + r i) → ℝ, ∑ s, c s • Fin.addCases (S.symbols i) (extra i) s = q) ↔
        HBDClosureMember S i q := hc.2.2
  intro j s
  refine Fin.addCases (fun k => ?_) (fun k => ?_) s
  · simpa using ha.2.2.2.2.1 j k
  · by_cases hj : j = i
    · subst j
      have hm : ∃ c : Fin (S.n i + r i) → ℝ,
          ∑ s, c s • Fin.addCases (S.symbols i) (extra i) s = extra i k := by
        refine ⟨fun t => if t = Fin.natAdd (S.n i) k then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single (Fin.natAdd (S.n i) k)]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      rw [Fin.addCases_right]
      exact hb_completion_degree S i ha _ ((hc' _).mp hm)
    · have hzero := hc.1 j hj
      have hk := k.isLt
      omega

lemma hb_completion_symbols_li (S : HBSetting) (i : Fin S.K)
    (r : Fin S.K → ℕ) (extra : (j : Fin S.K) → Fin (r j) → HBPoly S.d)
    (ha : HBAssumptions S) (hc : HBCompletionBasis S i r extra) :
    ∀ j : Fin S.K, LinearIndependent ℝ (Fin.addCases (S.symbols j) (extra j)) := by
  intro j
  by_cases hj : j = i
  · subst j
    exact hc.2.1
  · exact hb_addCases_li _ _ (hc.1 j hj) (ha.2.2.2.2.2.2.2.2.1 j)

lemma hb_completion_assumptions (S : HBSetting) (i : Fin S.K)
    (r : Fin S.K → ℕ) (extra : (j : Fin S.K) → Fin (r j) → HBPoly S.d)
    (ha : HBAssumptions S) (hc : HBCompletionBasis S i r extra) :
    HBAssumptions (HBAppendSetting S r extra) := by
  have hdeg := hb_completion_symbols_degree S i r extra ha hc
  have hli := hb_completion_symbols_li S i r extra ha hc
  obtain ⟨hd,hΩ,hn,hinj,_,hα,heven,hρ,_,huni⟩ := ha
  refine ⟨hd,hΩ,hn,hinj,hdeg,hα,heven,hρ,hli,?_⟩
  intro p hp hz
  change HBPoly S.d at p
  apply huni p hp
  intro j s
  have he : HBPair (Fin.addCases (S.symbols j) (extra j) (Fin.castAdd (r j) s))
    (HBEval p) (S.nodes j) = 0 := hz j (Fin.castAdd (r j) s)
  rw [Fin.addCases_left] at he
  exact he

private lemma hb_completion_invariant (S : HBSetting) (i : Fin S.K)
    (r : Fin S.K → ℕ) (extra : (j : Fin S.K) → Fin (r j) → HBPoly S.d)
    (hc : HBCompletionBasis S i r extra) (q : HBPoly S.d)
    (hq : HBMember (HBAppendSetting S r extra) i q) (j : Fin S.d) :
    HBMember (HBAppendSetting S r extra) i (hb_symbol_partial j q) := by
  apply (hc.2.2 _).mpr
  intro W hW hs
  rw [← hb_symbol_partial_eq]
  exact hW q ((hc.2.2 q).mp hq W hW hs) j

lemma hb_pair_monomial_factor {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (P : HBPoly d → Prop) (hP : ∀ q, P q → ∀ j, P (hb_symbol_partial j q))
    (g : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U)
    (z : HBPoint d) (hz : z ∈ U) (hzero : ∀ q, P q → HBPair q g z = 0)
    (γ : HBMultiIndex d) (q : HBPoly d) (hq : P q) :
    HBPair q (fun x => (∏ j, (x j - z j)^γ j) * g x) z = 0 := by
  generalize hn : HBOrder γ = n
  induction n using Nat.strong_induction_on generalizing γ q with
  | ind n ih =>
    by_cases h : ∃ j, 0 < γ j
    · obtain ⟨j,hj⟩ := h
      have he : (fun x => (∏ j, (x j - z j)^γ j) * g x) =
          fun x => (x j - z j) * ((∏ l, (x l - z l)^(hb_lower γ j l)) * g x) := by
        funext x
        rw [hb_centered_factor γ j hj z x, mul_assoc]
      rw [he, hb_pair_coord hU q _ (fun n => (hb_centered_smooth z _ n).contDiffOn.mul (hg n)) z hz j]
      exact ih _ (by have := hb_lower_order γ j hj; omega) _ _ (hP q hq j) rfl
    · push Not at h
      have he : γ = 0 := funext fun j => by simpa using h j
      subst γ
      simpa using hzero q hq

lemma hb_pair_monomial_factor_congr {d m : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (g h : HBPoint d → ℝ)
    (hg : ∀ n : ℕ, ContDiffOn ℝ n g U) (hh : ∀ n : ℕ, ContDiffOn ℝ n h U)
    (z : HBPoint d) (hz : z ∈ U)
    (he : ∀ β, HBOrder β ≤ m → HBMultiDerivative β g z = HBMultiDerivative β h z)
    (γ : HBMultiIndex d) (q : HBPoly d) (hq : HBDegreeLE m q) :
    HBPair q (fun x => (∏ j, (x j - z j)^γ j) * g x) z =
      HBPair q (fun x => (∏ j, (x j - z j)^γ j) * h x) z := by
  generalize hn : HBOrder γ = n
  induction n using Nat.strong_induction_on generalizing γ q with
  | ind n ih =>
    by_cases hpos : ∃ j, 0 < γ j
    · obtain ⟨j,hj⟩ := hpos
      have hf (f : HBPoint d → ℝ) : (fun x => (∏ j, (x j - z j)^γ j) * f x) =
          fun x => (x j - z j) * ((∏ l, (x l - z l)^(hb_lower γ j l)) * f x) := by
        funext x
        rw [hb_centered_factor γ j hj z x, mul_assoc]
      rw [hf g, hf h, hb_pair_coord hU q _ (fun n => (hb_centered_smooth z _ n).contDiffOn.mul (hg n)) z hz j,
        hb_pair_coord hU q _ (fun n => (hb_centered_smooth z _ n).contDiffOn.mul (hh n)) z hz j]
      exact ih _ (by have := hb_lower_order γ j hj; omega) _ _ (hb_symbol_partial_degree j q hq) rfl
    · push Not at hpos
      have hf : γ = 0 := funext fun j => by simpa using hpos j
      subst γ
      simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul, HBPair, Finsupp.sum]
      apply Finset.sum_congr rfl
      intro β hb
      rw [he β (hq β (Finsupp.mem_support_iff.mp hb))]

lemma hb_pair_product_kernel {d m : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (P : HBPoly d → Prop) (hP : ∀ q, P q → ∀ j, P (hb_symbol_partial j q))
    (p : HBPoly d) (hp : HBDegreeLE m p)
    (g : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U)
    (z : HBPoint d) (hz : z ∈ U) (hzero : ∀ q, P q → HBPair q (HBEval p) z = 0)
    (q : HBPoly d) (hq : P q) (hd : HBDegreeLE m q) :
    HBPair q (fun x => g x * HBEval p x) z = 0 := by
  classical
  let c : HBDegreeIndex d m → ℝ := fun β =>
    HBMultiDerivative β.val g z / ∏ j, ((β.val j).factorial : ℝ)
  let T : HBPoly d := ∑ γ : HBDegreeIndex d m, c γ • hb_centered_poly z γ.val
  have hT (β : HBMultiIndex d) (hβ : HBOrder β ≤ m) :
      HBMultiDerivative β g z = HBMultiDerivative β (HBEval T) z := by
    have he := hb_centered_sum_derivative z c ⟨β,hβ⟩
    rw [show T = _ from rfl, he]
    exact (div_mul_cancel₀ _ (hb_factorial_ne_zero β)).symm
  have hh (f : HBPoint d → ℝ) : (fun x => f x * HBEval p x) =
      fun x => ∑ γ : HBDegreeIndex d m, hb_centered_coeff z p γ *
        ((∏ j, (x j - z j)^γ.val j) * f x) := by
    funext x
    rw [hb_centered_expand z p hp x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    ring
  rw [hh g, hb_pair_sum hU Finset.univ _ (fun γ _ n => contDiffOn_const.mul
    ((hb_centered_smooth z γ.val n).contDiffOn.mul (hg n))) q hz]
  have hmul (a : ℝ) (f : HBPoint d → ℝ) (hf : ∀ n : ℕ, ContDiffOn ℝ n f U) :
      HBPair q (fun x => a * f x) z = a * HBPair q f z := by
    unfold HBPair Finsupp.sum
    simp_rw [hb_multi_const_mul hU f hf a _ hz, Finset.mul_sum, mul_left_comm]
  simp_rw [hmul _ _ (fun n => (hb_centered_smooth z _ n).contDiffOn.mul (hg n))]
  simp_rw [hb_pair_monomial_factor_congr hU g (HBEval T) hg
    (fun n => (hb_eval_smooth T n).contDiffOn) z hz hT _ q hd]
  have he : HBPair q (fun x => HBEval T x * HBEval p x) z = 0 := by
    have he : (fun x => HBEval T x * HBEval p x) =
        fun x => ∑ γ : HBDegreeIndex d m, c γ * ((∏ j, (x j - z j)^γ.val j) * HBEval p x) := by
      funext x
      rw [show T = _ from rfl, hb_centered_sum_eval, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro γ _
      ring
    rw [he, hb_pair_sum hU Finset.univ _ (fun γ _ n => contDiffOn_const.mul
      ((hb_centered_smooth z γ.val n).contDiffOn.mul ((hb_eval_smooth p n).contDiffOn))) q hz]
    apply Finset.sum_eq_zero
    intro γ _
    rw [hmul _ _ (fun n => (hb_centered_smooth z γ.val n).contDiffOn.mul ((hb_eval_smooth p n).contDiffOn)),
      hb_pair_monomial_factor hU P hP (HBEval p) (fun n => (hb_eval_smooth p n).contDiffOn)
        z hz hzero _ q hq, mul_zero]
  rw [hh (HBEval T), hb_pair_sum hU Finset.univ _
    (fun γ _ n => contDiffOn_const.mul ((hb_centered_smooth z γ.val n).contDiffOn.mul
      ((hb_eval_smooth T n).contDiffOn))) q hz] at he
  simp_rw [hmul _ _ (fun n => (hb_centered_smooth z _ n).contDiffOn.mul ((hb_eval_smooth T n).contDiffOn))] at he
  exact he

lemma hb_node_dual (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) :
    ∃ p : Fin (S.n i) → HBPoly S.d,
      (∀ s, HBDegreeLE S.m (p s)) ∧
      (∀ s t, HBObservation S i t (p s) = if t = s then 1 else 0) := by
  classical
  let M : Matrix (Fin (S.n i)) (HBDegreeIndex S.d S.m) ℝ :=
    fun s β => HBObservation S i s (HBMonomial β.val)
  have hli : LinearIndependent ℝ M.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro a h
    have hz (β : HBDegreeIndex S.d S.m) : ∑ s, a s * M s β = 0 := by
      have he := congrFun h β
      simpa [Matrix.row, Pi.smul_apply, smul_eq_mul] using he
    have ha0 : a = 0 := hb_node_independent S ha i a (by
      intro p hp
      rw [← hb_coeff_poly_of_degree p hp]
      simp_rw [hb_observation_coeff_poly]
      calc
        _ = ∑ β : HBDegreeIndex S.d S.m, (∑ s, a s * M s β) * p β.val := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro β _
          apply Finset.sum_congr rfl
          intro s _
          ring
        _ = 0 := by simp [hz])
    exact fun s => congrFun ha0 s
  choose c hc using fun s : Fin (S.n i) =>
    hli.mulVec_surjective (fun t => if t = s then 1 else 0)
  refine ⟨fun s => hb_coeff_poly (c s), fun s => hb_coeff_poly_degree _, ?_⟩
  intro s t
  rw [hb_observation_coeff_poly]
  exact congrFun (hc s) t

lemma hb_reproduces_invariant (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K)
    (hP : ∀ q : HBPoly S.d, HBMember S i q → ∀ j, HBMember S i (hb_symbol_partial j q))
    (y : HBValues S) (u : HBPoint S.d → ℝ) (hu : HBIsSWIMLS S y u)
    (q : HBPoly S.d) (hq : HBMember S i q) (hl : HBIterate HBLaplacian (S.alpha / 2) q = 0) :
    HBReproduced S y u i q := by
  classical
  obtain ⟨p,hpd,hpo⟩ := hb_node_dual S ha i
  let z := S.nodes i
  let U := S.Ω
  have hU : IsOpen U := ha.2.1
  have hz : z ∈ U := ha.2.2.1 i
  let k : HBDegreeIndex S.d S.m → HBPoly S.d := fun β =>
    HBMonomial β.val - ∑ s, HBObservation S i s (HBMonomial β.val) • p s
  have hk (β : HBDegreeIndex S.d S.m) : HBDegreeLE S.m (k β) := by
    change k β ∈ hb_degree_submodule S.d S.m
    apply Submodule.sub_mem
    · exact hb_monomial_degree β.val β.property
    · exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hpd s)
  have hko (β : HBDegreeIndex S.d S.m) (s : Fin (S.n i)) :
      HBObservation S i s (k β) = 0 := by
    simp only [k, ← hb_observation_linear_apply, map_sub, map_sum, map_smul, smul_eq_mul]
    simp only [hb_observation_linear_apply, hpo, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single s]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  have hkzero (β : HBDegreeIndex S.d S.m) (q' : HBPoly S.d) (hq' : HBMember S i q') :
      HBPair q' (HBEval (k β)) z = 0 := by
    obtain ⟨a, rfl⟩ := hq'
    rw [hb_pair_combine]
    change (∑ s, a s * HBObservation S i s (k β)) = 0
    simp [hko]
  let c : HBDegreeIndex S.d S.m → HBPoint S.d → ℝ :=
    fun β x => hb_solution S y x (Sum.inr β)
  let l : Fin (S.n i) → HBPoint S.d → ℝ :=
    fun s x => -(hb_solution S y x (Sum.inl ⟨i,s⟩)) / S.rho i x
  let f : HBPoint S.d → ℝ := fun x => ∑ s, y i s * HBEval (p s) x
  let g : HBPoint S.d → ℝ := fun x => ∑ β, c β x * HBEval (k β) x
  let tau : HBPoint S.d → ℝ := fun x => ∑ s, l s x * HBEval (p s) x
  have hs (β : HBDegreeIndex S.d S.m) (n : ℕ) : ContDiffOn ℝ n (c β) U :=
    hb_solution_smooth S ha y (Sum.inr β) n
  have hl' (s : Fin (S.n i)) (n : ℕ) : ContDiffOn ℝ n (l s) U :=
    (hb_solution_smooth S ha y (Sum.inl ⟨i,s⟩) n).neg.div ((ha.2.2.2.2.2.2.2.1 i).1 n)
      (fun x hx => ne_of_gt ((ha.2.2.2.2.2.2.2.1 i).2 x hx))
  have hf (n : ℕ) : ContDiffOn ℝ n f U := ContDiffOn.sum fun s _ =>
    contDiffOn_const.mul (hb_eval_smooth (p s) n).contDiffOn
  have hg (n : ℕ) : ContDiffOn ℝ n g U := ContDiffOn.sum fun β _ =>
    (hs β n).mul (hb_eval_smooth (k β) n).contDiffOn
  have htau (n : ℕ) : ContDiffOn ℝ n tau U := ContDiffOn.sum fun s _ =>
    (hl' s n).mul (hb_eval_smooth (p s) n).contDiffOn
  have hres (x : HBPoint S.d) (hx : x ∈ U) (s : Fin (S.n i)) :
      HBObservation S i s (hb_fit S y x) = y i s + hb_t S i x * l s x := by
    have he := hb_fit_residual S ha y hx ⟨i,s⟩
    change HBObservation S i s (hb_fit S y x) - y i s =
      -(hb_t S i x / S.rho i x * hb_solution S y x (Sum.inl ⟨i,s⟩)) at he
    unfold l
    linarith [show hb_t S i x * (-hb_solution S y x (Sum.inl ⟨i,s⟩) / S.rho i x) =
      -(hb_t S i x / S.rho i x * hb_solution S y x (Sum.inl ⟨i,s⟩)) by ring]
  have hdecomp : Set.EqOn (hb_approximant S y)
      (fun x => f x + g x + hb_t S i x * tau x) U := by
    intro x hx
    have he (β : HBDegreeIndex S.d S.m) :
        HBEval (HBMonomial β.val) x =
          HBEval (k β) x + ∑ s, HBObservation S i s (HBMonomial β.val) * HBEval (p s) x := by
      simp only [k, ← hb_eval_linear_combination, map_sub, map_sum, map_smul, smul_eq_mul]
      ring
    have hpoly : hb_fit S y x = ∑ β : HBDegreeIndex S.d S.m, c β x • HBMonomial β.val := by
      unfold hb_fit hb_coeff_poly HBMonomial c
      simp [Finsupp.smul_single, smul_eq_mul]
    change HBEval (hb_fit S y x) x = _
    have hsum (s : Fin (S.n i)) :
        ∑ β : HBDegreeIndex S.d S.m, c β x * (HBObservation S i s (HBMonomial β.val) * HBEval (p s) x) =
          (y i s + hb_t S i x * l s x) * HBEval (p s) x := by
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      congr 1
      rw [← hres x hx s]
      change _ = HBObservation S i s (hb_coeff_poly (fun β => c β x))
      rw [hb_observation_coeff_poly]
      exact Finset.sum_congr rfl fun β _ => mul_comm _ _
    calc
      HBEval (hb_fit S y x) x = ∑ β, c β x * HBEval (HBMonomial β.val) x := by
        rw [hpoly]
        simp only [← hb_eval_linear_combination, map_sum, map_smul, smul_eq_mul]
      _ = g x + ∑ s, ∑ β, c β x * (HBObservation S i s (HBMonomial β.val) * HBEval (p s) x) := by
        simp_rw [he, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (HBDegreeIndex S.d S.m)))
          (t := (Finset.univ : Finset (Fin (S.n i))))]
      _ = f x + g x + hb_t S i x * tau x := by
        simp_rw [hsum, add_mul, Finset.sum_add_distrib, mul_assoc]
        unfold f tau
        rw [Finset.mul_sum]
        ring
  refine ⟨hq, fun a ha' => ?_⟩
  have hd : HBDegreeLE S.m q := by
    obtain ⟨a,rfl⟩ := hq
    exact hb_combine_degree S ha i a
  rw [hb_pair_congr hU q ((hb_approximant_eq S ha y u hu).trans hdecomp) hz,
    hb_pair_add hU _ _ (fun n => (hf n).add (hg n))
      (fun n => (hb_t_smooth S i n).contDiffOn.mul (htau n)) q hz,
    hb_pair_add hU f g hf hg q hz]
  have hgzero : HBPair q g z = 0 := by
    unfold g
    rw [hb_pair_sum hU Finset.univ _ (fun β _ n => (hs β n).mul
      (hb_eval_smooth (k β) n).contDiffOn) q hz]
    exact Finset.sum_eq_zero fun β _ => hb_pair_product_kernel hU (HBMember S i) hP
      (k β) (hk β) (c β) (hs β) z hz (hkzero β) q hq hd
  have hrad : HBPair q (fun x => hb_t S i x * tau x) z = 0 := by
    change HBPair q (fun x => (∑ j : Fin S.d, (x j - z j)^2)^(S.alpha / 2) * tau x) z = 0
    rw [hb_pair_radial_iterate hU (S.alpha / 2) q tau htau z hz, hl]
    simp [HBPair]
  rw [hgzero, hrad, add_zero, add_zero]
  have hfp : f = HBEval (∑ s, y i s • p s) := by
    funext x
    simp only [f, ← hb_eval_linear_combination, map_sum, map_smul, smul_eq_mul]
  rw [hfp, ← ha', hb_pair_combine]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  change HBObservation S i s (∑ t, y i t • p t) = y i s
  rw [← hb_observation_linear_apply, map_sum]
  simp only [map_smul, smul_eq_mul, hb_observation_linear_apply, hpo, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ ht; simp [Ne.symm ht]
  · simp

private lemma hb_completion_result : part3 := by
  classical
  intro S i y r extra ha hc
  let T := HBAppendSetting S r extra
  have hT : HBAssumptions T := hb_completion_assumptions S i r extra ha hc
  refine ⟨hT, fun v => ?_⟩
  let Y := HBAppendValues S r extra y v
  refine ⟨⟨hb_approximant T Y, hb_approximant_spec T hT Y⟩, ?_⟩
  intro u hu q hq hq'
  have hl : HBIterate HBLaplacian (S.alpha / 2) q = 0 := by
    rcases hq' with hl | horder
    · exact hl
    · apply hb_laplacian_iterate_half
      intro β hβ
      have h1 := horder β hβ
      have h2 := hb_half_le_order β
      have h3 := ha.2.2.2.2.2.2.1
      omega
  have hinv : ∀ q : HBPoly T.d, HBMember T i q → ∀ j,
      HBMember T i (hb_symbol_partial j q) := by
    exact hb_completion_invariant S i r extra hc
  have hmem : HBMember T i q := by
    obtain ⟨c,hc⟩ := hq
    refine ⟨Fin.addCases c (fun _ => 0), ?_⟩
    exact (hb_append_combine S r extra i c).trans hc
  have hrep := hb_reproduces_invariant T hT i hinv Y u hu q hmem hl
  refine ⟨hq, fun c hc => ?_⟩
  have h := hrep.2 (Fin.addCases c (fun _ => 0)) ((hb_append_combine S r extra i c).trans hc)
  change HBPair q u (S.nodes i) =
    ∑ s : Fin (S.n i + r i), (@Fin.addCases (S.n i) (r i) (fun _ => ℝ) c (fun _ => 0) s) *
      (@Fin.addCases (S.n i) (r i) (fun _ => ℝ) (y i) (v i) s) at h
  rw [Fin.sum_univ_add] at h
  simpa [Fin.addCases_right] using h

def hb_unit {d : ℕ} (j : Fin d) : HBMultiIndex d :=
  fun l => if l = j then 1 else 0

lemma hb_unit_ne_zero {d : ℕ} (j : Fin d) : hb_unit j ≠ 0 := by
  intro h
  have he := congrFun h j
  simp [hb_unit] at he

lemma hb_unit_inj {d : ℕ} : Function.Injective (@hb_unit d) := by
  intro j k h
  have he := congrFun h j
  by_contra hn
  simp [hb_unit, hn] at he

lemma hb_order_unit {d : ℕ} (j : Fin d) : HBOrder (hb_unit j) = 1 := by
  classical
  simp [HBOrder, hb_unit]

lemma hb_affine_index {d : ℕ} (β : HBMultiIndex d) (h : HBOrder β ≤ 1) :
    β = 0 ∨ ∃ j, β = hb_unit j := by
  classical
  by_cases he : β = 0
  · exact Or.inl he
  · right
    obtain ⟨j,hj⟩ : ∃ j, β j ≠ 0 := by
      by_contra! h
      exact he (funext h)
    have hj1 : β j = 1 := by
      have := hb_order_coord β j
      omega
    refine ⟨j, funext fun l => ?_⟩
    by_cases hl : l = j
    · simp [hb_unit, hl, hj1]
    · have hh : β j + β l ≤ HBOrder β := by
        unfold HBOrder
        have hs := Finset.sum_le_sum_of_subset (s := ({j,l} : Finset (Fin d))) (t := Finset.univ)
          (f := β) (Finset.subset_univ _)
        simpa [Ne.symm hl] using hs
      simp [hb_unit, hl]
      omega

noncomputable def hb_affine {d : ℕ} (a : ℝ) (b : Fin d → ℝ) : HBPoly d :=
  Finsupp.single 0 a + ∑ j, Finsupp.single (hb_unit j) (b j)

lemma hb_affine_degree {d : ℕ} (a : ℝ) (b : Fin d → ℝ) :
    HBDegreeLE 1 (hb_affine a b) := by
  classical
  intro β hβ
  by_contra! h
  apply hβ
  have h0 : (0 : HBMultiIndex d) ≠ β := by
    intro he; subst β; simp [HBOrder] at h
  have h1 (j : Fin d) : hb_unit j ≠ β := by
    intro he; rw [← he, hb_order_unit] at h; omega
  simp [hb_affine, Finsupp.single_apply, h0, Ne.symm h0, h1, fun j => Ne.symm (h1 j)]

lemma hb_affine_repr {d : ℕ} (p : HBPoly d) (hp : HBDegreeLE 1 p) :
    hb_affine (p 0) (fun j => p (hb_unit j)) = p := by
  classical
  ext β
  by_cases h : HBOrder β ≤ 1
  · obtain hβ | ⟨j,hβ⟩ := hb_affine_index β h
    · subst β
      simp [hb_affine, Finsupp.single_apply, hb_unit_ne_zero, fun j => Ne.symm (hb_unit_ne_zero j)]
    · subst β
      have he : (∑ l : Fin d, Finsupp.single (hb_unit l) (p (hb_unit l))) (hb_unit j) =
          p (hb_unit j) := by
        rw [Finset.sum_apply', Finset.sum_eq_single j]
        · simp
        · intro l _ hl; simp [Finsupp.single_apply, hb_unit_inj.ne hl, hb_unit_inj.ne (Ne.symm hl)]
        · simp
      rw [hb_affine, Finsupp.add_apply, he]
      simp [Finsupp.single_apply, hb_unit_ne_zero, Ne.symm (hb_unit_ne_zero j)]
  · have hp0 : p β = 0 := by by_contra hn; exact h (hp β hn)
    have hf0 : hb_affine (p 0) (fun j => p (hb_unit j)) β = 0 := by
      by_contra hn
      exact h (hb_affine_degree _ _ β hn)
    exact hf0.trans hp0.symm

lemma hb_affine_eval {d : ℕ} (a : ℝ) (b : Fin d → ℝ) (x : HBPoint d) :
    HBEval (hb_affine a b) x = a + ∑ j, b j * x j := by
  classical
  simp only [← hb_eval_linear_combination, hb_affine, map_add, map_sum,
    Finsupp.linearCombination_single, smul_eq_mul, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simp [hb_unit, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]

lemma hb_multi_zero {d : ℕ} (g : HBPoint d → ℝ) :
    HBMultiDerivative (0 : HBMultiIndex d) g = g := by
  unfold HBMultiDerivative
  generalize List.ofFn (fun j : Fin d => j) = l
  induction l with
  | nil => rfl
  | cons j l ih => simpa [HBIterate] using ih

lemma hb_multi_unit {d : ℕ} (j : Fin d) (g : HBPoint d → ℝ) :
    HBMultiDerivative (hb_unit j) g = HBPartial j g := by
  unfold HBMultiDerivative
  have h (l : List (Fin d)) (hl : l.Nodup) (f : HBPoint d → ℝ) :
      l.foldl (fun h a => HBIterate (HBPartial a) (hb_unit j a) h) f =
        if j ∈ l then HBPartial j f else f := by
    induction l generalizing f with
    | nil => simp
    | cons a l ih =>
      rw [List.foldl_cons, ih (List.nodup_cons.mp hl).2]
      by_cases he : a = j
      · subst a
        simp [hb_unit, HBIterate, (List.nodup_cons.mp hl).1]
      · simp [hb_unit, he, Ne.symm he, HBIterate]
  rw [h _ (List.nodup_ofFn_ofInjective (fun _ _ h => h))]
  simp

lemma hb_affine_partial {d : ℕ} (j : Fin d) (a : ℝ) (b : Fin d → ℝ) (x : HBPoint d) :
    HBPartial j (HBEval (hb_affine a b)) x = b j := by
  classical
  unfold HBPartial
  simp_rw [hb_affine_eval]
  have he (t : ℝ) : a + ∑ l, b l * (x l + if l = j then t else 0) =
      (a + ∑ l, b l * x l) + b j * t := by
    simp [mul_add, Finset.sum_add_distrib, mul_ite]
    ring
  simp_rw [he]
  have hd := (hasDerivAt_const (0 : ℝ) (a + ∑ l, b l * x l)).add
    ((hasDerivAt_id (0 : ℝ)).const_mul (b j))
  simpa using hd.deriv

lemma hb_affine_observe_zero {d : ℕ} (a : ℝ) (b : Fin d → ℝ) (x : HBPoint d) :
    HBPair (HBMonomial (0 : HBMultiIndex d)) (HBEval (hb_affine a b)) x =
      a + ∑ j, b j * x j := by
  rw [hb_pair_monomial, hb_multi_zero, hb_affine_eval]

lemma hb_affine_observe_unit {d : ℕ} (a : ℝ) (b : Fin d → ℝ) (x : HBPoint d) (j : Fin d) :
    HBPair (HBMonomial (hb_unit j)) (HBEval (hb_affine a b)) x = b j := by
  rw [hb_pair_monomial, hb_multi_unit, hb_affine_partial]

private lemma hb_example_one_objective (x a b : ℝ) :
    HBObjective HBExampleOne HBExampleOneValues (HBPointOne x)
      (hb_affine a (fun _ => b)) =
      a^2 / x^2 + (a + 2*b)^2 / (x-2)^2 +
        (b-1)^2 / (x-1)^2 + (b-1)^2 / (x-3)^2 := by
  classical
  change (∑ i : Fin 4, (1 / ((∑ _ : Fin 1,
    (x - (if i.val = 0 then 0 else if i.val = 1 then 2 else if i.val = 2 then 1 else 3))^2)^1)) *
    ∑ _ : Fin 1, (HBPair (HBMonomial (fun _ : Fin 1 => if i.val < 2 then 0 else 1))
      (HBEval (hb_affine a (fun _ : Fin 1 => b)))
      (HBPointOne (if i.val = 0 then 0 else if i.val = 1 then 2 else if i.val = 2 then 1 else 3)) -
        (if i.val < 2 then 0 else 1))^2) = _
  rw [Fin.sum_univ_four]
  norm_num [Fin.sum_univ_one]
  have h0 : (fun _ : Fin 1 => (0 : ℕ)) = 0 := rfl
  have h1 : (fun _ : Fin 1 => (1 : ℕ)) = hb_unit 0 := by
    funext j; fin_cases j; rfl
  simp only [h0, h1, hb_affine_observe_zero, hb_affine_observe_unit, Fin.sum_univ_one, HBPointOne]
  ring

private lemma hb_example_two_objective (x y a b c : ℝ) :
    HBObjective HBExampleTwo HBExampleTwoValues (HBPointTwo x y)
      (hb_affine a (fun j : Fin 2 => if j = 0 then b else c)) =
      a^2 / (x^2+y^2) + (a + 2*b)^2 / ((x-2)^2+y^2) +
        (a + 2*c)^2 / (x^2+(y-2)^2) +
        ((b-1)^2+(c-1)^2) / ((x-1)^2+(y-1)^2) := by
  classical
  change (∑ i : Fin 4, (1 / ((∑ j : Fin 2,
      (HBPointTwo x y j - (if i.val = 0 then HBPointTwo 0 0 else if i.val = 1 then HBPointTwo 2 0
        else if i.val = 2 then HBPointTwo 0 2 else HBPointTwo 1 1) j)^2)^1)) *
    ∑ s : Fin (if i.val = 3 then 2 else 1),
      (HBPair (HBMonomial (fun j : Fin 2 => if i.val = 3 ∧ j.val = s.val then 1 else 0))
        (HBEval (hb_affine a (fun j : Fin 2 => if j = 0 then b else c)))
        (if i.val = 0 then HBPointTwo 0 0 else if i.val = 1 then HBPointTwo 2 0
          else if i.val = 2 then HBPointTwo 0 2 else HBPointTwo 1 1) -
        (if i.val = 3 then 1 else 0))^2) = _
  rw [Fin.sum_univ_four]
  norm_num [Fin.sum_univ_one, Fin.sum_univ_two, HBPointTwo]
  have h0 : (fun _ : Fin 2 => (0 : ℕ)) = 0 := rfl
  have h1 : (fun j : Fin 2 => if j.val = 0 then (1 : ℕ) else 0) = hb_unit 0 := by
    funext j; fin_cases j <;> rfl
  have h2 : (fun j : Fin 2 => if j.val = 1 then (1 : ℕ) else 0) = hb_unit 1 := by
    funext j; fin_cases j <;> rfl
  simp only [h0, hb_affine_observe_zero, Fin.sum_univ_two]
  norm_num [HBPointTwo]
  change (x^2+y^2)⁻¹ * a^2 + ((x-2)^2+y^2)⁻¹ * (a+b*2)^2 +
    (x^2+(y-2)^2)⁻¹ * (a+c*2)^2 + ((x-1)^2+(y-1)^2)⁻¹ *
      (∑ s : Fin 2, (HBPair (HBMonomial (fun j : Fin 2 => if j.val = s.val then 1 else 0))
        (HBEval (hb_affine a (fun j : Fin 2 => if j=0 then b else c))) (HBPointTwo 1 1) - 1)^2) = _
  rw [Fin.sum_univ_two]
  norm_num [h1, h2, hb_affine_observe_unit]
  have h0' : (fun j : Fin 2 => if j = 0 then (1 : ℕ) else 0) = hb_unit 0 := rfl
  rw [h0', hb_affine_observe_unit]
  norm_num
  ring

noncomputable def hb_D1 (x : ℝ) : ℝ := 2*x^4 - 14*x^3 + 37*x^2 - 42*x + 19

noncomputable def hb_N1 (x : ℝ) : ℝ := x*(x-1)*(x-2)*(x^2-4*x+5)

noncomputable def hb_a1 (x : ℝ) : ℝ := -x^2*((x-2)^2+1) / hb_D1 x

noncomputable def hb_b1 (x : ℝ) : ℝ := ((x-1)^2+1)*((x-2)^2+1) / hb_D1 x

lemma hb_D1_pos (x : ℝ) : 0 < hb_D1 x := by
  have he : hb_D1 x = (x-1)^2*(x-3)^2 + ((x-1)^2+1)*((x-2)^2+1) := by
    unfold hb_D1; ring
  rw [he]
  positivity

lemma hb_a1_b1_eval (x : ℝ) : hb_a1 x + hb_b1 x * x = hb_N1 x / hb_D1 x := by
  unfold hb_a1 hb_b1 hb_N1
  ring

noncomputable def hb_J1 (x a b : ℝ) : ℝ :=
  a^2 / x^2 + (a + 2*b)^2 / (x-2)^2 + (b-1)^2 / (x-1)^2 + (b-1)^2 / (x-3)^2

lemma hb_J1_gap (x a b : ℝ) (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ 2) (h3 : x ≠ 3) :
    hb_J1 x a b - hb_J1 x (hb_a1 x) (hb_b1 x) =
      (a - hb_a1 x)^2 / x^2 + ((a - hb_a1 x) + 2*(b - hb_b1 x))^2 / (x-2)^2 +
        (b - hb_b1 x)^2 / (x-1)^2 + (b - hb_b1 x)^2 / (x-3)^2 := by
  have hn := ne_of_gt (hb_D1_pos x)
  have h1' := sub_ne_zero.mpr h1
  have h2' := sub_ne_zero.mpr h2
  have h3' := sub_ne_zero.mpr h3
  have he1 : hb_a1 x / x^2 + (hb_a1 x + 2*hb_b1 x)/(x-2)^2 = 0 := by
    unfold hb_a1 hb_b1
    field_simp [h0,h2',hn]
    ring
  have he2 : 2*(hb_a1 x + 2*hb_b1 x)/(x-2)^2 + (hb_b1 x-1)/(x-1)^2 +
      (hb_b1 x-1)/(x-3)^2 = 0 := by
    unfold hb_a1 hb_b1
    field_simp [h1',h2',h3',hn]
    unfold hb_D1
    ring
  unfold hb_J1
  linear_combination 2*(a-hb_a1 x)*he1 + 2*(b-hb_b1 x)*he2

lemma hb_J1_min (x a b : ℝ) (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ 2) (h3 : x ≠ 3) :
    hb_J1 x (hb_a1 x) (hb_b1 x) ≤ hb_J1 x a b := by
  apply sub_nonneg.mp
  rw [hb_J1_gap x a b h0 h1 h2 h3]
  positivity

lemma hb_J1_unique (x a b : ℝ) (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ 2) (h3 : x ≠ 3)
    (h : hb_J1 x a b ≤ hb_J1 x (hb_a1 x) (hb_b1 x)) :
    a = hb_a1 x ∧ b = hb_b1 x := by
  have he := hb_J1_gap x a b h0 h1 h2 h3
  have hA : 0 ≤ (a - hb_a1 x)^2 / x^2 := by positivity
  have hB : 0 ≤ ((a - hb_a1 x) + 2*(b - hb_b1 x))^2 / (x-2)^2 := by positivity
  have hC : 0 ≤ (b - hb_b1 x)^2 / (x-1)^2 := by positivity
  have hD : 0 ≤ (b - hb_b1 x)^2 / (x-3)^2 := by positivity
  have ha : (a - hb_a1 x)^2 / x^2 = 0 := by linarith
  have hb : (b - hb_b1 x)^2 / (x-1)^2 = 0 := by linarith
  constructor
  · have he := (div_eq_zero_iff.mp ha).resolve_right (pow_ne_zero _ h0)
    nlinarith
  · have he := (div_eq_zero_iff.mp hb).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr h1))
    nlinarith

lemma hb_one_point (z : HBPoint 1) : HBPointOne (z 0) = z := by
  funext j
  fin_cases j
  rfl

lemma hb_one_slope (b : Fin 1 → ℝ) : (fun _ : Fin 1 => b 0) = b := by
  funext j; fin_cases j; rfl

private lemma hb_one_off_nodes (x : ℝ) :
    (∀ j : Fin 4, HBPointOne x ≠ HBExampleOne.nodes j) ↔
      x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 3 := by
  have he (a b : ℝ) : HBPointOne a = HBPointOne b ↔ a = b := by
    exact ⟨fun h => congrFun h 0, fun h => congrArg HBPointOne h⟩
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 2
    have h2 := h 1
    have h3 := h 3
    simpa [HBExampleOne, he] using And.intro h0 (And.intro h1 (And.intro h2 h3))
  · intro h j
    fin_cases j <;> simp [HBExampleOne, he, h]

private lemma hb_example_one_spec :
    HBIsSWIMLS HBExampleOne HBExampleOneValues (fun z : HBPoint 1 => hb_N1 (z 0) / hb_D1 (z 0)) := by
  refine ⟨?_, ?_⟩
  · change ∀ n : ℕ, ContDiffOn ℝ n (fun z : HBPoint 1 => hb_N1 (z 0) / hb_D1 (z 0)) Set.univ
    intro n
    apply ContDiff.contDiffOn
    apply ContDiff.div
    · unfold hb_N1; fun_prop
    · unfold hb_D1; fun_prop
    · intro z; exact ne_of_gt (hb_D1_pos (z 0))
  · intro z _ hn
    change HBPoint 1 at z
    let x := z 0
    have hz : HBPointOne x = z := hb_one_point z
    rw [← hz] at hn ⊢
    obtain ⟨h0,h1,h2,h3⟩ := (hb_one_off_nodes x).mp hn
    refine ⟨hb_affine (hb_a1 x) (fun _ : Fin 1 => hb_b1 x), hb_affine_degree _ _, ?_, ?_⟩
    · intro p hp
      change HBPoly 1 at p
      change HBDegreeLE 1 p at hp
      have hr := hb_affine_repr p hp
      have hs := hb_one_slope (fun j => p (hb_unit j))
      rw [← hs] at hr
      erw [← hr, hb_example_one_objective, hb_example_one_objective]
      exact hb_J1_min x _ _ h0 h1 h2 h3
    · change hb_N1 x / hb_D1 x = HBEval (hb_affine (hb_a1 x) (fun _ : Fin 1 => hb_b1 x)) (HBPointOne x)
      rw [hb_affine_eval, Fin.sum_univ_one]
      exact (hb_a1_b1_eval x).symm

private lemma hb_example_one_formula (u : HBPoint 1 → ℝ)
    (hu : HBIsSWIMLS HBExampleOne HBExampleOneValues u) :
    ∀ x : ℝ, u (HBPointOne x) = hb_N1 x / hb_D1 x := by
  let U : ℝ → ℝ := fun x => u (HBPointOne x)
  let R : ℝ → ℝ := fun x => hb_N1 x / hb_D1 x
  let E : Set ℝ := ⋂ i : Fin 4, ({(if i.val = 0 then 0 else if i.val = 1 then 2 else if i.val = 2 then 1 else 3 : ℝ)} : Set ℝ)ᶜ
  have hE : Dense E := dense_iInter_of_isOpen (fun _ => isOpen_compl_singleton)
    (fun _ => dense_compl_singleton _)
  have hU : Continuous U := by
    apply Continuous.comp _ (continuous_pi fun _ => continuous_id)
    exact continuousOn_univ.mp (hu.1 0).continuousOn
  have hR : Continuous R := by
    apply Continuous.div
    · unfold hb_N1; fun_prop
    · unfold hb_D1; fun_prop
    · exact fun x => ne_of_gt (hb_D1_pos x)
  have he : Set.EqOn U R E := by
    intro x hx
    have hn : ∀ j : Fin 4, HBPointOne x ≠ HBExampleOne.nodes j := by
      intro j h
      have he := congrFun h 0
      exact (Set.mem_iInter.mp hx j) (by simpa [HBExampleOne, HBPointOne] using he)
    obtain ⟨h0,h1,h2,h3⟩ := (hb_one_off_nodes x).mp hn
    obtain ⟨p,hp,hmin,hu'⟩ := hu.2 (HBPointOne x) (Set.mem_univ _) hn
    change HBPoly 1 at p
    change HBDegreeLE 1 p at hp
    have hr := hb_affine_repr p hp
    rw [← hb_one_slope (fun j => p (hb_unit j))] at hr
    have hm := hmin (hb_affine (hb_a1 x) (fun _ : Fin 1 => hb_b1 x)) (hb_affine_degree _ _)
    erw [← hr, hb_example_one_objective, hb_example_one_objective] at hm
    obtain ⟨ha,hb⟩ := hb_J1_unique x _ _ h0 h1 h2 h3 hm
    rw [show U x = u (HBPointOne x) from rfl, hu', ← hr]
    change HBEval (hb_affine (p 0) (fun _ : Fin 1 => p (hb_unit 0))) (HBPointOne x) = R x
    rw [hb_affine_eval, Fin.sum_univ_one, ha, hb]
    exact hb_a1_b1_eval x
  intro x
  exact he.of_subset_closure hU.continuousOn hR.continuousOn
    (Set.subset_univ _) (by simp [hE.closure_eq]) (Set.mem_univ x)

lemma hb_deriv_R1 (x : ℝ) :
    deriv (fun x => hb_N1 x / hb_D1 x) x =
      (((x-1)*(x-2)*(x^2-4*x+5) + x*(x-2)*(x^2-4*x+5) +
        x*(x-1)*(x^2-4*x+5) + x*(x-1)*(x-2)*(2*x-4)) * hb_D1 x -
        hb_N1 x * (8*x^3-42*x^2+74*x-42)) / (hb_D1 x)^2 := by
  have hN : HasDerivAt hb_N1
      ((x-1)*(x-2)*(x^2-4*x+5) + x*(x-2)*(x^2-4*x+5) +
        x*(x-1)*(x^2-4*x+5) + x*(x-1)*(x-2)*(2*x-4)) x := by
    unfold hb_N1
    convert (((hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const 1)).mul
      ((hasDerivAt_id x).sub_const 2)).mul
        ((((hasDerivAt_id x).pow 2).sub ((hasDerivAt_id x).const_mul 4)).add_const 5) using 1
    · ext t; simp [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.add_apply, id] <;> ring
    · simp [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.add_apply, id] <;> ring
  have hD : HasDerivAt hb_D1 (8*x^3-42*x^2+74*x-42) x := by
    unfold hb_D1
    convert (((((hasDerivAt_id x).pow 4).const_mul 2).sub
      (((hasDerivAt_id x).pow 3).const_mul 14)).add
      (((hasDerivAt_id x).pow 2).const_mul 37)).sub
      ((hasDerivAt_id x).const_mul 42) |>.add_const 19 using 1 <;> simp [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.add_apply, id] <;> ring
  exact (hN.div hD (ne_of_gt (hb_D1_pos x))).deriv

lemma hb_example_one_result : part1 := by
  refine ⟨⟨_, hb_example_one_spec⟩, ?_⟩
  intro u hu
  dsimp
  have h := hb_example_one_formula u hu
  have he : (fun x => u (HBPointOne x)) = fun x => hb_N1 x / hb_D1 x := funext h
  refine ⟨fun x => ⟨ne_of_gt (hb_D1_pos x), h x⟩, ?_, ?_, ?_, ?_⟩
  · rw [h]; norm_num [hb_N1, hb_D1]
  · rw [h]; norm_num [hb_N1, hb_D1]
  · rw [he, hb_deriv_R1]; norm_num [hb_N1, hb_D1]
  · rw [he, hb_deriv_R1]; norm_num [hb_N1, hb_D1]

noncomputable def hb_D2 (A B C T : ℝ) : ℝ :=
  16*T^2 + 4*T*(B+C+2*A) + (B*C+A*C+A*B)

noncomputable def hb_N2 (x y : ℝ) : ℝ :=
  let a := x+y
  let b := x^2+y^2
  let c := x*y
  15*a*b^2 - 68*b^2 - 64*b*c + 128*a*b + 16*a*c - 128*b - 96*c + 48*a

noncomputable def hb_D2xy (x y : ℝ) : ℝ :=
  let a := x+y
  let b := x^2+y^2
  let c := x*y
  35*b^2 - 120*a*b + 240*b + 208*c - 240*a + 144

noncomputable def hb_A (x y : ℝ) := x^2+y^2

noncomputable def hb_B (x y : ℝ) := (x-2)^2+y^2

noncomputable def hb_C (x y : ℝ) := x^2+(y-2)^2

noncomputable def hb_T (x y : ℝ) := (x-1)^2+(y-1)^2

lemma hb_D2eq (x y : ℝ) :
    hb_D2 (hb_A x y) (hb_B x y) (hb_C x y) (hb_T x y) = hb_D2xy x y := by
  unfold hb_D2 hb_A hb_B hb_C hb_T hb_D2xy
  ring

lemma hb_D2xy_pos (x y : ℝ) : 0 < hb_D2xy x y := by
  by_cases hA : hb_A x y = 0
  · unfold hb_A at hA
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    subst x; subst y
    norm_num [hb_D2xy]
  · by_cases hB : hb_B x y = 0
    · unfold hb_B at hB
      have hx : x = 2 := by nlinarith [sq_nonneg (x-2), sq_nonneg y]
      have hy : y = 0 := by nlinarith [sq_nonneg (x-2), sq_nonneg y]
      subst x; subst y
      norm_num [hb_D2xy]
    · rw [← hb_D2eq]
      have hA' : 0 < hb_A x y := lt_of_le_of_ne (by unfold hb_A; positivity) (Ne.symm hA)
      have hB' : 0 < hb_B x y := lt_of_le_of_ne (by unfold hb_B; positivity) (Ne.symm hB)
      have hC' : 0 ≤ hb_C x y := by unfold hb_C; positivity
      have hT' : 0 ≤ hb_T x y := by unfold hb_T; positivity
      unfold hb_D2
      positivity

noncomputable def hb_a2 (A B C T : ℝ) : ℝ := (-16*A*T - 2*A*(B+C)) / hb_D2 A B C T

noncomputable def hb_b2 (A B C T : ℝ) : ℝ := (4*T*(B+2*A) + B*C+A*C+A*B) / hb_D2 A B C T

noncomputable def hb_c2 (A B C T : ℝ) : ℝ := (4*T*(C+2*A) + B*C+A*C+A*B) / hb_D2 A B C T

lemma hb_a2_b2_c2_eval (x y : ℝ) :
    hb_a2 (hb_A x y) (hb_B x y) (hb_C x y) (hb_T x y) +
      hb_b2 (hb_A x y) (hb_B x y) (hb_C x y) (hb_T x y) * x +
      hb_c2 (hb_A x y) (hb_B x y) (hb_C x y) (hb_T x y) * y =
      hb_N2 x y / hb_D2xy x y := by
  unfold hb_a2 hb_b2 hb_c2
  rw [hb_D2eq]
  unfold hb_A hb_B hb_C hb_T hb_N2
  ring

noncomputable def hb_J2 (A B C T a b c : ℝ) : ℝ :=
  a^2/A + (a+2*b)^2/B + (a+2*c)^2/C + ((b-1)^2+(c-1)^2)/T

lemma hb_J2_gap (A B C T a b c : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hT : 0 < T) :
    let a' := hb_a2 A B C T
    let b' := hb_b2 A B C T
    let c' := hb_c2 A B C T
    hb_J2 A B C T a b c - hb_J2 A B C T a' b' c' =
      (a-a')^2/A + ((a-a')+2*(b-b'))^2/B + ((a-a')+2*(c-c'))^2/C +
        ((b-b')^2+(c-c')^2)/T := by
  dsimp
  have hD : hb_D2 A B C T ≠ 0 := by unfold hb_D2; positivity
  have he1 : hb_a2 A B C T / A + (hb_a2 A B C T + 2*hb_b2 A B C T)/B +
      (hb_a2 A B C T + 2*hb_c2 A B C T)/C = 0 := by
    unfold hb_a2 hb_b2 hb_c2
    field_simp [ne_of_gt hA,ne_of_gt hB,ne_of_gt hC,hD]
    ring
  have he2 : 2*(hb_a2 A B C T + 2*hb_b2 A B C T)/B + (hb_b2 A B C T-1)/T = 0 := by
    unfold hb_a2 hb_b2
    field_simp [ne_of_gt hB,ne_of_gt hT,hD]
    unfold hb_D2
    ring
  have he3 : 2*(hb_a2 A B C T + 2*hb_c2 A B C T)/C + (hb_c2 A B C T-1)/T = 0 := by
    unfold hb_a2 hb_c2
    field_simp [ne_of_gt hC,ne_of_gt hT,hD]
    unfold hb_D2
    ring
  unfold hb_J2
  linear_combination 2*(a-hb_a2 A B C T)*he1 + 2*(b-hb_b2 A B C T)*he2 + 2*(c-hb_c2 A B C T)*he3

lemma hb_J2_min (A B C T a b c : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hT : 0 < T) :
    hb_J2 A B C T (hb_a2 A B C T) (hb_b2 A B C T) (hb_c2 A B C T) ≤ hb_J2 A B C T a b c := by
  apply sub_nonneg.mp
  rw [hb_J2_gap A B C T a b c hA hB hC hT]
  positivity

lemma hb_J2_unique (A B C T a b c : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hT : 0 < T)
    (h : hb_J2 A B C T a b c ≤ hb_J2 A B C T (hb_a2 A B C T) (hb_b2 A B C T) (hb_c2 A B C T)) :
    a = hb_a2 A B C T ∧ b = hb_b2 A B C T ∧ c = hb_c2 A B C T := by
  have he := hb_J2_gap A B C T a b c hA hB hC hT
  dsimp at he
  have h1 : 0 ≤ (a-hb_a2 A B C T)^2/A := by positivity
  have h2 : 0 ≤ ((a-hb_a2 A B C T)+2*(b-hb_b2 A B C T))^2/B := by positivity
  have h3 : 0 ≤ ((a-hb_a2 A B C T)+2*(c-hb_c2 A B C T))^2/C := by positivity
  have h4 : 0 ≤ (b-hb_b2 A B C T)^2/T := by positivity
  have h5 : 0 ≤ (c-hb_c2 A B C T)^2/T := by positivity
  rw [add_div] at he
  have ha : (a-hb_a2 A B C T)^2/A = 0 := by linarith
  have hb : (b-hb_b2 A B C T)^2/T = 0 := by linarith
  have hc : (c-hb_c2 A B C T)^2/T = 0 := by linarith
  have h1 := (div_eq_zero_iff.mp ha).resolve_right (ne_of_gt hA)
  have h2 := (div_eq_zero_iff.mp hb).resolve_right (ne_of_gt hT)
  have h3 := (div_eq_zero_iff.mp hc).resolve_right (ne_of_gt hT)
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma hb_two_point (z : HBPoint 2) : HBPointTwo (z 0) (z 1) = z := by
  funext j
  fin_cases j <;> rfl

lemma hb_two_slope (b : Fin 2 → ℝ) : (fun j : Fin 2 => if j = 0 then b 0 else b 1) = b := by
  funext j; fin_cases j <;> simp

lemma hb_two_dist_pos (x y a b : ℝ) (h : HBPointTwo x y ≠ HBPointTwo a b) :
    0 < (x-a)^2+(y-b)^2 := by
  by_contra! hn
  have hx : x = a := by nlinarith [sq_nonneg (x-a), sq_nonneg (y-b)]
  have hy : y = b := by nlinarith [sq_nonneg (x-a), sq_nonneg (y-b)]
  exact h (by rw [hx,hy])

private lemma hb_two_off_nodes (x y : ℝ)
    (h : ∀ j : Fin 4, HBPointTwo x y ≠ HBExampleTwo.nodes j) :
    0 < hb_A x y ∧ 0 < hb_B x y ∧ 0 < hb_C x y ∧ 0 < hb_T x y := by
  have h0 : HBPointTwo x y ≠ HBPointTwo 0 0 := h 0
  have h1 : HBPointTwo x y ≠ HBPointTwo 2 0 := h 1
  have h2 : HBPointTwo x y ≠ HBPointTwo 0 2 := h 2
  have h3 : HBPointTwo x y ≠ HBPointTwo 1 1 := h 3
  exact ⟨by simpa [hb_A] using hb_two_dist_pos x y 0 0 h0,
    by simpa [hb_B] using hb_two_dist_pos x y 2 0 h1,
    by simpa [hb_C] using hb_two_dist_pos x y 0 2 h2,
    hb_two_dist_pos x y 1 1 h3⟩

noncomputable def hb_R2 (z : HBPoint 2) : ℝ := hb_N2 (z 0) (z 1) / hb_D2xy (z 0) (z 1)

lemma hb_R2_smooth (n : ℕ) : ContDiff ℝ n hb_R2 := by
  unfold hb_R2
  apply ContDiff.div
  · unfold hb_N2; dsimp; fun_prop
  · unfold hb_D2xy; dsimp; fun_prop
  · intro z; exact ne_of_gt (hb_D2xy_pos (z 0) (z 1))

private lemma hb_example_two_spec :
    HBIsSWIMLS HBExampleTwo HBExampleTwoValues hb_R2 := by
  refine ⟨fun n => (hb_R2_smooth n).contDiffOn, ?_⟩
  intro z _ hn
  change HBPoint 2 at z
  let x := z 0
  let y := z 1
  have hz : HBPointTwo x y = z := hb_two_point z
  rw [← hz] at hn ⊢
  obtain ⟨hA,hB,hC,hT⟩ := hb_two_off_nodes x y hn
  let A := hb_A x y
  let B := hb_B x y
  let C := hb_C x y
  let T := hb_T x y
  let a := hb_a2 A B C T
  let b := hb_b2 A B C T
  let c := hb_c2 A B C T
  refine ⟨hb_affine a (fun j : Fin 2 => if j = 0 then b else c), hb_affine_degree _ _, ?_, ?_⟩
  · intro p hp
    change HBPoly 2 at p
    change HBDegreeLE 1 p at hp
    have hr := hb_affine_repr p hp
    rw [← hb_two_slope (fun j => p (hb_unit j))] at hr
    erw [← hr, hb_example_two_objective, hb_example_two_objective]
    exact hb_J2_min A B C T _ _ _ hA hB hC hT
  · change hb_N2 x y / hb_D2xy x y =
      HBEval (hb_affine a (fun j : Fin 2 => if j = 0 then b else c)) (HBPointTwo x y)
    rw [hb_affine_eval, Fin.sum_univ_two]
    simpa [HBPointTwo, add_assoc] using (hb_a2_b2_c2_eval x y).symm

private lemma hb_example_two_formula (u : HBPoint 2 → ℝ)
    (hu : HBIsSWIMLS HBExampleTwo HBExampleTwoValues u) :
    u = hb_R2 := by
  let nodes : Fin 4 → HBPoint 2 := fun j => HBExampleTwo.nodes j
  let E : Set (HBPoint 2) := ⋂ j : Fin 4, ({nodes j} : Set (HBPoint 2))ᶜ
  let : Nontrivial (HBPoint 2) := Pi.nontrivial_at (0 : Fin 2)
  have hE : Dense E := dense_iInter_of_isOpen (fun _ => isOpen_compl_singleton)
    (fun j => dense_compl_singleton (nodes j))
  have hU : Continuous u := continuousOn_univ.mp (hu.1 0).continuousOn
  have hR : Continuous hb_R2 := (hb_R2_smooth 0).continuous
  have he : Set.EqOn u hb_R2 E := by
    intro z hz
    have hn : ∀ j : Fin 4, z ≠ HBExampleTwo.nodes j := by
      change ∀ j : Fin 4, z ≠ nodes j
      simpa only [E, Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff] using hz
    let x := z 0
    let y := z 1
    have heq : HBPointTwo x y = z := hb_two_point z
    rw [← heq] at hn ⊢
    obtain ⟨hA,hB,hC,hT⟩ := hb_two_off_nodes x y hn
    let A := hb_A x y
    let B := hb_B x y
    let C := hb_C x y
    let T := hb_T x y
    let a := hb_a2 A B C T
    let b := hb_b2 A B C T
    let c := hb_c2 A B C T
    obtain ⟨p,hp,hmin,hu'⟩ := hu.2 (HBPointTwo x y) (Set.mem_univ _) hn
    change HBPoly 2 at p
    change HBDegreeLE 1 p at hp
    have hr := hb_affine_repr p hp
    rw [← hb_two_slope (fun j => p (hb_unit j))] at hr
    have hm := hmin (hb_affine a (fun j : Fin 2 => if j=0 then b else c)) (hb_affine_degree _ _)
    erw [← hr, hb_example_two_objective, hb_example_two_objective] at hm
    obtain ⟨ha,hb,hc⟩ := hb_J2_unique A B C T _ _ _ hA hB hC hT hm
    rw [hu', ← hr]
    change HBEval (hb_affine (p 0) (fun j : Fin 2 => if j=0 then p (hb_unit 0) else p (hb_unit 1)))
      (HBPointTwo x y) = hb_N2 x y / hb_D2xy x y
    rw [hb_affine_eval, Fin.sum_univ_two, ha, hb, hc]
    simpa [HBPointTwo, add_assoc] using hb_a2_b2_c2_eval x y
  funext z
  exact he.of_subset_closure hU.continuousOn hR.continuousOn (Set.subset_univ _)
    (by simp [hE.closure_eq]) (Set.mem_univ z)

lemma hb_R2_partial (j : Fin 2) :
    HBPartial j hb_R2 (HBPointTwo 1 1) = (5 : ℝ) / 9 := by
  unfold HBPartial
  let N : ℝ → ℝ := fun t => 8+12*t+24*t^2+32*t^3+22*t^4+15*t^5
  let D : ℝ → ℝ := fun t => 12+8*t+40*t^2+20*t^3+35*t^4
  have he : (fun t : ℝ => hb_R2 (fun l => HBPointTwo 1 1 l + if l = j then t else 0)) =
      fun t => N t / D t := by
    funext t
    fin_cases j <;> simp [hb_R2, HBPointTwo, hb_N2, hb_D2xy, N, D] <;> ring
  rw [he]
  have hN : HasDerivAt N 12 0 := by
    unfold N
    convert ((((((hasDerivAt_const (0 : ℝ) (8 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).const_mul 12)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 24)).add
      (((hasDerivAt_id (0 : ℝ)).pow 3).const_mul 32)).add
      (((hasDerivAt_id (0 : ℝ)).pow 4).const_mul 22)).add
      (((hasDerivAt_id (0 : ℝ)).pow 5).const_mul 15)) using 1
    · ext t; simp [Pi.add_apply, Pi.pow_apply, id] <;> ring
    · norm_num
  have hD : HasDerivAt D 8 0 := by
    unfold D
    convert (((((hasDerivAt_const (0 : ℝ) (12 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).const_mul 8)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 40)).add
      (((hasDerivAt_id (0 : ℝ)).pow 3).const_mul 20)).add
      (((hasDerivAt_id (0 : ℝ)).pow 4).const_mul 35)) using 1
    · ext t; simp [Pi.add_apply, Pi.pow_apply, id] <;> ring
    · norm_num
  have hv := (hN.div hD (by norm_num [D])).deriv
  change deriv (N / D) 0 = _
  rw [hv]
  norm_num [N,D]

lemma hb_example_two_result : part2 := by
  refine ⟨⟨hb_R2, hb_example_two_spec⟩, ?_⟩
  intro u hu
  rw [hb_example_two_formula u hu]
  refine ⟨fun z => ⟨ne_of_gt (hb_D2xy_pos (z 0) (z 1)), rfl⟩, ?_, ?_, ?_, hb_R2_partial⟩
  all_goals norm_num [hb_R2, hb_N2, hb_D2xy, HBPointTwo]


theorem proposition_5_1_one_dimensional_counterexample : _root_.part1 :=
  by
    exact hb_example_one_result


theorem proposition_5_2_two_dimensional_counterexample : _root_.part2 :=
  by
    exact hb_example_two_result


theorem proposition_5_3_completion_of_differential_data : _root_.part3 :=
  by
    exact hb_completion_result

