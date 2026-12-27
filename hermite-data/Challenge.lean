module

public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true

open scoped BigOperators

/-- The space $\mathbb{R}^d$, given as the functions from a $d$-element index set to $\mathbb{R}$. For
$d=0$ it is a single point. -/
abbrev HBPoint (d : ℕ) := Fin d → ℝ

/-- The set $\mathbb{N}^d$ of multi-indices with $d$ natural-number entries, where zero is a natural
number. -/
abbrev HBMultiIndex (d : ℕ) := Fin d → ℕ

/-- The finitely supported functions from $\mathbb{N}^d$ to $\mathbb{R}$. Such a function $\beta\mapsto
p_\beta$ is the list of coefficients of the real polynomial $\sum_\beta p_\beta\xi^\beta$ in $d$
variables. -/
abbrev HBPoly (d : ℕ) := HBMultiIndex d →₀ ℝ

/-- For a map $f:A\to A$, a natural number $n$ and $a\in A$, this is $f^n(a)$, the result of applying
$f$ to $a$ exactly $n$ times. For $n=0$ it is $a$. -/
def HBIterate {A : Type} (f : A → A) : ℕ → A → A
  | 0, a => a
  | n + 1, a => f (HBIterate f n a)

/-- The order of a multi-index $\beta\in\mathbb{N}^d$, that is, the sum $\sum_j\beta_j$ of its entries. -/
def HBOrder {d : ℕ} (β : HBMultiIndex d) : ℕ :=
  ∑ j : Fin d, β j

/-- The property that every multi-index $\beta$ with nonzero coefficient $p_\beta$ satisfies
$\sum_j\beta_j\le k$, that is, $p$ has total degree at most $k$. The zero polynomial satisfies it
for every $k$. -/
def HBDegreeLE {d : ℕ} (k : ℕ) (p : HBPoly d) : Prop :=
  ∀ β, p β ≠ 0 → HBOrder β ≤ k

/-- The monomial $\xi^\beta$, that is, the polynomial whose coefficient at $\beta$ is $1$ and whose
other coefficients are $0$. -/
noncomputable def HBMonomial {d : ℕ} (β : HBMultiIndex d) : HBPoly d := by
  classical
  exact Finsupp.single β (1 : ℝ)

/-- The value $p(x)=\sum_\beta p_\beta\prod_j x_j^{\beta_j}$ of a polynomial $p$ at a point
$x\in\mathbb{R}^d$, with the convention $0^0=1$. -/
noncomputable def HBEval {d : ℕ} (p : HBPoly d) (x : HBPoint d) : ℝ :=
  p.sum (fun β a => a * ∏ j : Fin d, x j ^ β j)

/-- The partial derivative of $g:\mathbb{R}^d\to\mathbb{R}$ in the $j$-th coordinate, defined at $x$ as
the derivative at $t=0$ of $t\mapsto g(x+t e_j)$, where $e_j$ is the $j$-th unit vector. Its value
is $0$ at points where this derivative does not exist. -/
noncomputable def HBPartial {d : ℕ} (j : Fin d) (g : HBPoint d → ℝ) : HBPoint d → ℝ :=
  fun x => deriv (fun t : ℝ => g (fun l => x l + if l = j then t else 0)) 0

/-- The iterated partial derivative $\partial^\beta g$, computed by differentiating $\beta_1$ times in
the first variable, then $\beta_2$ times in the second, and so on up to the last variable. The order
is fixed, and any derivative that does not exist is given the value $0$. -/
noncomputable def HBMultiDerivative {d : ℕ} (β : HBMultiIndex d) (g : HBPoint d → ℝ) : HBPoint d → ℝ :=
  (List.ofFn (fun j : Fin d => j)).foldl
    (fun h j => HBIterate (HBPartial j) (β j) h) g

/-- The value at $x$ of the differential operator with symbol $q$ applied to $g$, that is,
$(q(\partial)g)(x)=\sum_\beta q_\beta\,(\partial^\beta g)(x)$. The derivatives are iterated
one-variable derivatives, each of which is set to $0$ where it does not exist. -/
noncomputable def HBPair {d : ℕ} (q : HBPoly d) (g : HBPoint d → ℝ) (x : HBPoint d) : ℝ :=
  q.sum (fun β a => a * HBMultiDerivative β g x)

/-- The formal second partial derivative in the $j$-th variable of the single term $a\,\xi^\beta$. It
equals $a\,\beta_j(\beta_j-1)\,\xi^{\beta-2e_j}$ if $\beta_j\ge 2$ and $0$ otherwise, where $e_j$ is
the $j$-th unit multi-index. The subtractions are in the natural numbers, but the condition
$\beta_j\ge 2$ keeps them from being truncated. -/
noncomputable def HBSecondSymbolPartial {d : ℕ} (j : Fin d) (β : HBMultiIndex d) (a : ℝ) : HBPoly d := by
  classical
  exact if 2 ≤ β j then
    Finsupp.single (fun l : Fin d => if l = j then β l - 2 else β l)
      (a * (β j : ℝ) * ((β j - 1 : ℕ) : ℝ))
    else 0

/-- The formal Laplacian of a polynomial $q=\sum_\beta q_\beta\xi^\beta$ in its own variables. It is the
sum, over all $\beta$ with $q_\beta\ne 0$ and all coordinates $j$ with $\beta_j\ge 2$, of
$q_\beta\,\beta_j(\beta_j-1)\,\xi^{\beta-2e_j}$, where $e_j$ is the $j$-th unit multi-index. -/
noncomputable def HBLaplacian {d : ℕ} (q : HBPoly d) : HBPoly d := by
  classical
  exact ∑ β ∈ q.support, ∑ j : Fin d, HBSecondSymbolPartial j β (q β)

/-- A bundle of data with no conditions imposed: natural numbers $d$, $m$, $K$ and $\alpha$, natural
numbers $n_1,\dots,n_K$, a set $\Omega\subseteq\mathbb{R}^d$, points $x_1,\dots,x_K\in\mathbb{R}^d$,
polynomials $q_{j,s}$ for $1\le j\le K$ and $1\le s\le n_j$, and functions
$\rho_1,\dots,\rho_K:\mathbb{R}^d\to\mathbb{R}$. -/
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

/-- The space of real data families $y=(y_{j,s})$ with $1\le j\le K$ and $1\le s\le n_j$, one number for
each polynomial $q_{j,s}$ of the setting. -/
abbrev HBValues (S : HBSetting) := (i : Fin S.K) → Fin (S.n i) → ℝ

/-- The space of real data families $(y_{j,s})$ indexed only by those $j$ with $j\ne i$ and by $1\le
s\le n_j$. It is the zero space if there are no such pairs $(j,s)$. -/
abbrev HBOtherValues (S : HBSetting) (i : Fin S.K) :=
  (j : {j : Fin S.K // j ≠ i}) → Fin (S.n j.val) → ℝ

/-- The number $(q_{i,s}(\partial)p)(x_i)$, obtained by applying the constant-coefficient differential
operator with symbol $q_{i,s}$ to the polynomial function $p$ and evaluating at $x_i$. -/
noncomputable def HBObservation (S : HBSetting) (i : Fin S.K) (s : Fin (S.n i)) (p : HBPoly S.d) : ℝ :=
  HBPair (S.symbols i s) (HBEval p) (S.nodes i)

/-- The linear combination $\sum_{s=1}^{n_i}c_s q_{i,s}$ of the polynomials attached to index $i$, with
coefficient vector $c\in\mathbb{R}^{n_i}$. It is $0$ when $n_i=0$. -/
noncomputable def HBCombine (S : HBSetting) (i : Fin S.K) (c : Fin (S.n i) → ℝ) : HBPoly S.d :=
  ∑ s : Fin (S.n i), c s • S.symbols i s

/-- The property that the polynomial $q$ is a real linear combination of $q_{i,1},\dots,q_{i,n_i}$, that
is, $q=\sum_s c_s q_{i,s}$ for some $c\in\mathbb{R}^{n_i}$. -/
def HBMember (S : HBSetting) (i : Fin S.K) (q : HBPoly S.d) : Prop :=
  ∃ c : Fin (S.n i) → ℝ, HBCombine S i c = q

/-- The property that $k\le m$ and that a polynomial is in the linear span of $q_{i,1},\dots,q_{i,n_i}$
if and only if its total degree is at most $k$. The zero polynomial counts as having degree at most
$k$. -/
def HBHermite (S : HBSetting) (i : Fin S.K) (k : ℕ) : Prop :=
  k ≤ S.m ∧ ∀ q : HBPoly S.d, HBMember S i q ↔ HBDegreeLE k q

/-- The conditions on a setting: $d\ge 1$; $\Omega$ is open and contains all $x_j$; the $x_j$ are
pairwise distinct; every $q_{j,s}$ has degree at most $m$; $\alpha$ is positive and even; and each
$\rho_j$ is of class $C^r$ on $\Omega$ for every natural number $r$ and strictly positive on
$\Omega$. In addition, for each $j$ the polynomials $q_{j,1},\dots,q_{j,n_j}$ are linearly
independent, and the only polynomial $p$ of degree at most $m$ with $(q_{j,s}(\partial)p)(x_j)=0$
for all $j$ and $s$ is $p=0$. -/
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

/-- The property that the only polynomial $p$ of degree at most $m$ with $(q_{j,s}(\partial)p)(x_j)=0$
for all $j\ne i$ and all $s$ is $p=0$. -/
def HBOtherUnisolvent (S : HBSetting) (i : Fin S.K) : Prop :=
  ∀ p : HBPoly S.d, HBDegreeLE S.m p →
    (∀ j : Fin S.K, j ≠ i → ∀ s : Fin (S.n j), HBObservation S j s p = 0) → p = 0

/-- The weight $\rho_i(x)/\left(\sum_j(x_j-x_{i,j})^2\right)^{\lfloor\alpha/2\rfloor}$, where $x_{i,j}$
is the $j$-th coordinate of the point $x_i$. The exponent is rounded down if $\alpha$ is odd. By the
convention $x/0=0$, the weight is $0$ at $x=x_i$ when $\alpha\ge 2$. -/
noncomputable def HBWeight (S : HBSetting) (i : Fin S.K) (x : HBPoint S.d) : ℝ :=
  S.rho i x / ((∑ j : Fin S.d, (x j - S.nodes i j) ^ 2) ^ (S.alpha / 2))

/-- The weighted least-squares objective $\sum_{j=1}^K
w_j(x)\sum_{s=1}^{n_j}\left((q_{j,s}(\partial)p)(x_j)-y_{j,s}\right)^2$ for data $y$, a point $x$
and a polynomial $p$, where $w_j(x)=\rho_j(x)/\left(|x-x_j|^2\right)^{\lfloor\alpha/2\rfloor}$ and
$|\cdot|$ is the Euclidean norm. -/
noncomputable def HBObjective (S : HBSetting) (y : HBValues S) (x : HBPoint S.d) (p : HBPoly S.d) : ℝ :=
  ∑ i : Fin S.K, HBWeight S i x *
    (∑ s : Fin (S.n i), (HBObservation S i s p - y i s) ^ 2)

/-- The property that $u:\mathbb{R}^d\to\mathbb{R}$ is of class $C^r$ on $\Omega$ for every natural
number $r$ and that, for every $x\in\Omega$ different from all $x_j$, there is a polynomial $p$ of
degree at most $m$ that minimizes the weighted least-squares objective at $x$ among all polynomials
of degree at most $m$ and satisfies $u(x)=p(x)$. At the points $x_j$ only the smoothness condition
applies, and outside $\Omega$ there is no condition. -/
def HBIsSWIMLS (S : HBSetting) (y : HBValues S) (u : HBPoint S.d → ℝ) : Prop :=
  (∀ r : ℕ, ContDiffOn ℝ r u S.Ω) ∧
  (∀ x ∈ S.Ω, (∀ j : Fin S.K, x ≠ S.nodes j) →
    ∃ p : HBPoly S.d, HBDegreeLE S.m p ∧
      (∀ v : HBPoly S.d, HBDegreeLE S.m v →
        HBObjective S y x p ≤ HBObjective S y x v) ∧
      u x = HBEval p x)

/-- The property that $q$ is in the span of $q_{i,1},\dots,q_{i,n_i}$ and that, for every
$c\in\mathbb{R}^{n_i}$ with $\sum_s c_s q_{i,s}=q$, one has $(q(\partial)u)(x_i)=\sum_s c_s
y_{i,s}$. -/
def HBReproduced (S : HBSetting) (y : HBValues S) (u : HBPoint S.d → ℝ) (i : Fin S.K) (q : HBPoly S.d) : Prop :=
  HBMember S i q ∧
  (∀ c : Fin (S.n i) → ℝ, HBCombine S i c = q →
    HBPair q u (S.nodes i) = ∑ s : Fin (S.n i), c s * y i s)

/-- For a multi-index $\beta\in\mathbb{N}^d$, the natural number $\sum_j\lfloor\beta_j/2\rfloor$. Each
entry is halved and rounded down before summing. -/
def HBHalfOrder {d : ℕ} (β : HBMultiIndex d) : ℕ :=
  ∑ j : Fin d, β j / 2

/-- The monomial $\xi_1^\alpha$, the power $\alpha$ of the first coordinate variable. In the degenerate
case $d=0$ there is no first coordinate and it is the constant $1$. -/
noncomputable def HBFirstSymbol (S : HBSetting) : HBPoly S.d :=
  HBMonomial (fun j : Fin S.d => if j.val = 0 then S.alpha else 0)

/-- The map that takes a full data family $y=(y_{j,s})$ and forgets the entries with $j=i$, leaving the
family $(y_{j,s})_{j\ne i}$. -/
def HBRestrictOther (S : HBSetting) (i : Fin S.K) (y : HBValues S) : HBOtherValues S i :=
  fun j => y j.val

def part1 : Prop :=
  ∀ (S : HBSetting) (i : Fin S.K) (k : ℕ),
    HBAssumptions S → HBHermite S i k →
    ∀ y : HBValues S,
      (∃ u : HBPoint S.d → ℝ, HBIsSWIMLS S y u) ∧
      (∀ u : HBPoint S.d → ℝ,
        HBIsSWIMLS S y u →
        (∀ q : HBPoly S.d, HBMember S i q →
          HBIterate (HBLaplacian (d := S.d)) (S.alpha / 2) q = 0 →
          HBReproduced S y u i q) ∧
        (∀ β : HBMultiIndex S.d, HBOrder β ≤ k →
          HBHalfOrder β < S.alpha / 2 →
          HBReproduced S y u i (HBMonomial β)) ∧
        (k < S.alpha → ∀ q : HBPoly S.d, HBMember S i q →
          HBReproduced S y u i q) ∧
        (k < S.alpha ↔ (if k % 2 = 1 then k + 1 else k + 2) ≤ S.alpha) ∧
        (S.alpha = 2 → ∀ β : HBMultiIndex S.d, HBOrder β ≤ k →
          (HBHalfOrder β < S.alpha / 2 ↔ ∀ j : Fin S.d, β j ≤ 1)))

def part2 : Prop :=
  ∀ (S : HBSetting) (i : Fin S.K) (k : ℕ),
    HBAssumptions S → HBOtherUnisolvent S i → HBHermite S i k →
    (∀ y : HBValues S, ∃ u : HBPoint S.d → ℝ, HBIsSWIMLS S y u) ∧
    (S.alpha ≤ k →
      ∀ a : Fin (S.n i) → ℝ,
        ∃ (L : HBOtherValues S i →ₗ[ℝ] ℝ) (b : ℝ),
          L ≠ 0 ∧
          ∀ y : HBValues S, y i = a → L (HBRestrictOther S i y) ≠ b →
            ∀ u : HBPoint S.d → ℝ, HBIsSWIMLS S y u →
              ¬ HBReproduced S y u i (HBFirstSymbol S)) ∧
    (k < S.alpha ↔
      ∀ (y : HBValues S) (u : HBPoint S.d → ℝ),
        HBIsSWIMLS S y u →
        ∀ q : HBPoly S.d, HBMember S i q → HBReproduced S y u i q)


end
public section


theorem result1 : _root_.part1 :=
  by sorry

theorem result2 : _root_.part2 :=
  by sorry
