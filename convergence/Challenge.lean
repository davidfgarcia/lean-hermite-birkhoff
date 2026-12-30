module

public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true

open scoped BigOperators

/-- The space $\mathbb{R}^d$, as functions from a $d$-element index set to $\mathbb{R}$. Euclidean
distance is defined separately. -/
abbrev HBPoint (d : ℕ) := Fin d → ℝ

/-- The set $\mathbb{N}^d$ of multi-indices with $d$ natural number entries, zero allowed. -/
abbrev HBMultiIndex (d : ℕ) := Fin d → ℕ

/-- A real polynomial in $d$ variables, represented by its finitely supported family of coefficients
indexed by multi-indices. -/
abbrev HBPoly (d : ℕ) := HBMultiIndex d →₀ ℝ

/-- The $n$-fold iterate of a map $f$ from a type to itself, applied to $a$. For $n=0$ it returns $a$. -/
def HBIterate {A : Type} (f : A → A) : ℕ → A → A
  | 0, a => a
  | n + 1, a => f (HBIterate f n a)

/-- The order $|\beta|=\sum_j\beta_j$ of a multi-index $\beta$, a natural number. -/
def HBOrder {d : ℕ} (β : HBMultiIndex d) : ℕ :=
  ∑ j : Fin d, β j

/-- The condition that every multi-index with nonzero coefficient in $p$ has order at most $k$, that is,
$p$ has total degree at most $k$. The zero polynomial satisfies it for every $k$. -/
def HBDegreeLE {d : ℕ} (k : ℕ) (p : HBPoly d) : Prop :=
  ∀ β, p β ≠ 0 → HBOrder β ≤ k

/-- The value $p(x)=\sum_\beta p_\beta\prod_j x_j^{\beta_j}$ of the polynomial $p$ at $x$, with $0^0=1$. -/
noncomputable def HBEval {d : ℕ} (p : HBPoly d) (x : HBPoint d) : ℝ :=
  p.sum (fun β a => a * ∏ j : Fin d, x j ^ β j)

/-- The partial derivative of $g$ in the $j$-th coordinate at $x$, defined as the derivative at $t=0$ of
$t\mapsto g(x+te_j)$, where $e_j$ is the $j$-th standard basis vector. It is $0$ if that derivative
does not exist. -/
noncomputable def HBPartial {d : ℕ} (j : Fin d) (g : HBPoint d → ℝ) : HBPoint d → ℝ :=
  fun x => deriv (fun t : ℝ => g (fun l => x l + if l = j then t else 0)) 0

/-- The function $D^\beta g$ obtained from $g:\mathbb{R}^d\to\mathbb{R}$ by taking the partial
derivative $\beta_1$ times in the first coordinate, then $\beta_2$ times in the second, and so on up
to the last. Any partial derivative that does not exist at a point is given the value $0$ there. -/
noncomputable def HBMultiDerivative {d : ℕ} (β : HBMultiIndex d) (g : HBPoint d → ℝ) : HBPoint d → ℝ :=
  (List.ofFn (fun j : Fin d => j)).foldl
    (fun h j => HBIterate (HBPartial j) (β j) h) g

/-- The value at $x$ of the constant-coefficient differential operator with symbol $q$ applied to $g$,
namely $q(D)g(x)=\sum_\beta q_\beta D^\beta g(x)$. Partial derivatives that do not exist are counted
as $0$. -/
noncomputable def HBPair {d : ℕ} (q : HBPoly d) (g : HBPoint d → ℝ) (x : HBPoint d) : ℝ :=
  q.sum (fun β a => a * HBMultiDerivative β g x)

/-- The total degree of $q$, the largest order of a multi-index with nonzero coefficient. The zero
polynomial has degree $0$. -/
noncomputable def HBDegree {d : ℕ} (q : HBPoly d) : ℕ :=
  q.support.sup HBOrder

/-- The Euclidean distance $|x-y|=\sqrt{\sum_j(x_j-y_j)^2}$. -/
noncomputable def HBEuclideanDistance {d : ℕ} (x y : HBPoint d) : ℝ :=
  Real.sqrt (∑ j : Fin d, (x j - y j) ^ 2)

/-- The open Euclidean ball of centre $x$ and radius $\delta$, that is, all $z$ with $|z-x|<\delta$. It
is empty if $\delta\le 0$. -/
def HBEuclideanBall {d : ℕ} (x : HBPoint d) (δ : ℝ) : Set (HBPoint d) :=
  {z | HBEuclideanDistance z x < δ}

/-- The condition that $\psi:\mathbb{R}\to\mathbb{R}$ is $C^k$ on $[0,\infty)$ for every natural number
$k$, is strictly positive on $[0,1)$, and equals $0$ on $[1,\infty)$. Nothing is required on
negative numbers. -/
def HBBumpValid (ψ : ℝ → ℝ) : Prop :=
  (∀ k : ℕ, ContDiffOn ℝ k ψ (Set.Ici 0)) ∧
  (∀ t : ℝ, 0 ≤ t → t < 1 → 0 < ψ t) ∧
  (∀ t : ℝ, 1 ≤ t → ψ t = 0)

/-- A family that assigns to each natural number $n$ a set $Q_n$ of $n$-tuples of polynomials in $d$
variables. -/
abbrev HBTuplePatterns (d : ℕ) :=
  (n : ℕ) → Set (Fin n → HBPoly d)

/-- The condition that $q$ has degree at most $m$, that all multi-indices with nonzero coefficient have
the same order $\deg q$, and that the sum of the squares of its coefficients is $1$. In particular
$q\ne 0$. -/
def HBNormalizedHomogeneous {d : ℕ} (m : ℕ) (q : HBPoly d) : Prop :=
  HBDegreeLE m q ∧
  (∀ β : HBMultiIndex d, q β ≠ 0 → HBOrder β = HBDegree q) ∧
  q.sum (fun _ a => a ^ 2) = 1

/-- The condition that, for every $n$, each tuple in $Q_n$ is linearly independent over $\mathbb{R}$
with entries of degree at most $m$, and that the set of coefficient arrays of tuples in $Q_n$ is
compact. The arrays record the coefficients at multi-indices with every entry at most $m$, which
includes all coefficients that can be nonzero. -/
def HBCompactPatterns {d : ℕ} (m : ℕ) (Q : HBTuplePatterns d) : Prop :=
  (∀ n : ℕ, ∀ t ∈ Q n,
    LinearIndependent ℝ t ∧ ∀ s : Fin n, HBDegreeLE m (t s)) ∧
  (∀ n : ℕ, IsCompact
    ((fun t : Fin n → HBPoly d =>
      fun (s : Fin n) (b : Fin d → Fin (m + 1)) =>
        t s (fun j => (b j).val)) '' Q n))

/-- A datum consisting of a natural number $K$, natural numbers $n_i$ for each of $K$ indices $i$, a set
$\Omega\subseteq\mathbb{R}^d$, nodes $a_i\in\mathbb{R}^d$, and polynomials $q_{i,s}$ for $1\le s\le
n_i$. No conditions are imposed, and $K$ or any $n_i$ may be $0$. -/
structure HBCompactData (d : ℕ) where
  K : ℕ
  n : Fin K → ℕ
  Ω : Set (HBPoint d)
  nodes : Fin K → HBPoint d
  symbols : (i : Fin K) → Fin (n i) → HBPoly d

/-- A family of real numbers $y_{i,s}$, one for each node index $i$ and each $s$ with $1\le s\le n_i$. -/
abbrev HBCompactValues {d : ℕ} (A : HBCompactData d) :=
  (i : Fin A.K) → Fin (A.n i) → ℝ

/-- The condition that $\delta>0$, $\Omega$ is open and contains the nodes, the nodes are distinct with
$|a_i-a_j|\ge\theta\delta$ for $i\ne j$, each tuple $(q_{i,s})_s$ lies in $Q_{n_i}$, and each
$q_{i,s}$ is homogeneous of degree at most $m$ with sum of squared coefficients $1$. In addition,
for every $x\in\Omega$ and every polynomial $p$ of degree at most $m$ there are $i$ and $s$ with
$|a_i-x|\le c_0\delta$ and $|p(x+\delta z)|\le C_N\delta^{\deg q_{i,s}}|q_{i,s}(D)p(a_i)|$ for all
$z$ with $|z|\le 1$. -/
def HBCompactAdmissible {d : ℕ} (m : ℕ) (Q : HBTuplePatterns d)
    (θ c₀ C_N δ : ℝ) (A : HBCompactData d) : Prop :=
  0 < δ ∧ IsOpen A.Ω ∧
  (∀ i, A.nodes i ∈ A.Ω) ∧
  Function.Injective A.nodes ∧
  (∀ i j : Fin A.K, i ≠ j → θ * δ ≤ HBEuclideanDistance (A.nodes i) (A.nodes j)) ∧
  (∀ i, A.symbols i ∈ Q (A.n i)) ∧
  (∀ i s, HBNormalizedHomogeneous m (A.symbols i s)) ∧
  (∀ x ∈ A.Ω, ∀ p : HBPoly d, HBDegreeLE m p →
    ∃ (i : Fin A.K) (s : Fin (A.n i)),
      HBEuclideanDistance (A.nodes i) x ≤ c₀ * δ ∧
      ∀ z : HBPoint d, HBEuclideanDistance z 0 ≤ 1 →
        |HBEval p (x + δ • z)| ≤
          C_N * (δ ^ HBDegree (A.symbols i s) *
            |HBPair (A.symbols i s) (HBEval p) (A.nodes i)|))

/-- The function $\rho(x)=\psi(|x-a|^2/\delta^2)$ for a centre $a$ and scale $\delta$. If $\delta=0$ the
quotient is $0$ by the convention for division by zero. -/
noncomputable def HBCompactRho {d : ℕ} (ψ : ℝ → ℝ) (δ : ℝ)
    (a x : HBPoint d) : ℝ :=
  ψ ((HBEuclideanDistance x a) ^ 2 / δ ^ 2)

/-- The condition that $\alpha$ is positive and even; that each $\rho_i(x)=\psi(|x-a_i|^2/\delta^2)$ is
$C^k$ on $\Omega$ for every natural number $k$, nonnegative on $\Omega$ and positive at $a_i$; and
that each tuple $(q_{i,s})_s$ is linearly independent. It also requires that, for every
$x\in\Omega$, the only polynomial $p$ of degree at most $m$ with $q_{i,s}(D)p(a_i)=0$ for all $s$
and all $i$ with $\rho_i(x)>0$ is $p=0$. -/
def HBCompactWeightAssumptions {d : ℕ} (m α : ℕ) (ψ : ℝ → ℝ) (δ : ℝ)
    (A : HBCompactData d) : Prop :=
  (0 < α ∧ α % 2 = 0 ∧
    ∀ i : Fin A.K,
      (∀ k : ℕ, ContDiffOn ℝ k (HBCompactRho ψ δ (A.nodes i)) A.Ω) ∧
      (∀ x ∈ A.Ω, 0 ≤ HBCompactRho ψ δ (A.nodes i) x) ∧
      0 < HBCompactRho ψ δ (A.nodes i) (A.nodes i)) ∧
  (∀ i : Fin A.K, LinearIndependent ℝ (A.symbols i)) ∧
  (∀ x ∈ A.Ω, ∀ p : HBPoly d, HBDegreeLE m p →
    (∀ i : Fin A.K, 0 < HBCompactRho ψ δ (A.nodes i) x →
      ∀ s : Fin (A.n i), HBPair (A.symbols i s) (HBEval p) (A.nodes i) = 0) →
    p = 0)

/-- The weight $w(x)=\psi(|x-a|^2/\delta^2)/|x-a|^\alpha$ with centre $a$. At $x=a$ with $\alpha>0$ the
denominator is $0$, and the weight has the value $0$ by the convention for division by zero. -/
noncomputable def HBCompactWeight {d : ℕ} (α : ℕ) (ψ : ℝ → ℝ) (δ : ℝ)
    (a x : HBPoint d) : ℝ :=
  HBCompactRho ψ δ a x / (HBEuclideanDistance x a) ^ α

/-- The family of values $y_{i,s}=q_{i,s}(D)f(a_i)$ obtained from a function
$f:\mathbb{R}^d\to\mathbb{R}$. Partial derivatives of $f$ that do not exist are counted as $0$. -/
noncomputable def HBSampledValues {d : ℕ} (A : HBCompactData d)
    (f : HBPoint d → ℝ) : HBCompactValues A :=
  fun i s => HBPair (A.symbols i s) f (A.nodes i)

/-- The weighted least-squares functional $\sum_i w_i(x)\sum_s\delta^{2\deg
q_{i,s}}(q_{i,s}(D)p(a_i)-y_{i,s})^2$, where $w_i(x)=\psi(|x-a_i|^2/\delta^2)/|x-a_i|^\alpha$. -/
noncomputable def HBScaledObjective {d : ℕ} (α : ℕ) (ψ : ℝ → ℝ) (δ : ℝ)
    (A : HBCompactData d) (y : HBCompactValues A)
    (x : HBPoint d) (p : HBPoly d) : ℝ :=
  ∑ i : Fin A.K, HBCompactWeight α ψ δ (A.nodes i) x *
    (∑ s : Fin (A.n i), δ ^ (2 * HBDegree (A.symbols i s)) *
      (HBPair (A.symbols i s) (HBEval p) (A.nodes i) - y i s) ^ 2)

/-- The condition that $p$ has degree at most $m$ and that its value of the weighted least-squares
functional at $x$ is less than or equal to that of every polynomial of degree at most $m$.
Uniqueness is not part of this definition. -/
def HBIsScaledMinimizer {d : ℕ} (m α : ℕ) (ψ : ℝ → ℝ) (δ : ℝ)
    (A : HBCompactData d) (y : HBCompactValues A)
    (x : HBPoint d) (p : HBPoly d) : Prop :=
  HBDegreeLE m p ∧
  ∀ v : HBPoly d, HBDegreeLE m v →
    HBScaledObjective α ψ δ A y x p ≤ HBScaledObjective α ψ δ A y x v

/-- The condition that $u$ is $C^k$ on $\Omega$ for every natural number $k$ and that, at every
$x\in\Omega$ which is not a node, the weighted least-squares functional for the values $y$ has
exactly one minimizer $p$ among polynomials of degree at most $m$, with $u(x)=p(x)$. At nodes only
the smoothness of $u$ is required. -/
def HBIsCompactSWIMLS {d : ℕ} (m α : ℕ) (ψ : ℝ → ℝ) (δ : ℝ)
    (A : HBCompactData d) (y : HBCompactValues A) (u : HBPoint d → ℝ) : Prop :=
  (∀ k : ℕ, ContDiffOn ℝ k u A.Ω) ∧
  (∀ x ∈ A.Ω, (∀ i : Fin A.K, x ≠ A.nodes i) →
    ∃ p : HBPoly d,
      (∀ v : HBPoly d, HBIsScaledMinimizer m α ψ δ A y x v ↔ v = p) ∧
      u x = HBEval p x)

/-- The supremum in $[0,\infty]$ of $|D^\gamma f(z)|$ over all multi-indices $\gamma$ of order exactly
$k$ and all points $z\in B$. It is $0$ if $B$ is empty. -/
noncomputable def HBDerivativeSeminorm {d : ℕ} (k : ℕ)
    (f : HBPoint d → ℝ) (B : Set (HBPoint d)) : ENNReal :=
  ⨆ (γ : {γ : HBMultiIndex d // HBOrder γ = k}),
    ⨆ (z : {z : HBPoint d // z ∈ B}),
      ENNReal.ofReal |HBMultiDerivative γ.val f z.val|

open MeasureTheory in
/-- The essential supremum of $|D^\beta g|$ on $B$ for Lebesgue measure, defined as the infimum of all
$t\in[0,\infty]$ such that $|D^\beta g(z)|\le t$ for almost every $z\in B$. -/
noncomputable def HBEssentialDerivativeNorm {d : ℕ} (β : HBMultiIndex d)
    (g : HBPoint d → ℝ) (B : Set (HBPoint d)) : ENNReal :=
  ⨅ (t : {t : ENNReal // ∀ᵐ z ∂(volume.restrict B),
    ENNReal.ofReal |HBMultiDerivative β g z| ≤ t}), t.val

/-- The set of all points at Euclidean distance less than $\delta$ from some point of $\Omega$, that is,
the union of the open balls of radius $\delta$ centred in $\Omega$. -/
def HBEnlargedDomain {d : ℕ} (Ω : Set (HBPoint d)) (δ : ℝ) : Set (HBPoint d) :=
  {z | ∃ x ∈ Ω, z ∈ HBEuclideanBall x δ}

/-- The condition that $h>0$ and that $h$ is the least upper bound, over $x\in\Omega$, of the distance
from $x$ to a nearest node. It fails if $\Omega$ is empty or there are no nodes, since the empty set
has no least upper bound in $\mathbb{R}$. -/
def HBFillDistance {d : ℕ} (A : HBCompactData d) (h : ℝ) : Prop :=
  0 < h ∧ IsLUB
    {t : ℝ | ∃ x ∈ A.Ω, ∃ i : Fin A.K,
      t = HBEuclideanDistance x (A.nodes i) ∧
      ∀ j : Fin A.K, t ≤ HBEuclideanDistance x (A.nodes j)} h

def part1 : Prop :=
  ∀ (d m α : ℕ) (ψ : ℝ → ℝ) (θ c₀ C_N : ℝ) (Q : HBTuplePatterns d),
    1 ≤ d → 0 < α → α % 2 = 0 → HBBumpValid ψ →
    0 < θ → 0 < c₀ → c₀ < 1 → HBCompactPatterns m Q →
    (∀ (δ : ℝ) (A : HBCompactData d),
      HBCompactAdmissible m Q θ c₀ C_N δ A →
      HBCompactWeightAssumptions m α ψ δ A ∧
        (∀ y : HBCompactValues A,
          ∃ u : HBPoint d → ℝ, HBIsCompactSWIMLS m α ψ δ A y u)) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (δ : ℝ) (A : HBCompactData d),
        HBCompactAdmissible m Q θ c₀ C_N δ A →
        ∀ (f u : HBPoint d → ℝ),
          HBIsCompactSWIMLS m α ψ δ A (HBSampledValues A f) u →
          ∀ x ∈ A.Ω, ∀ β : HBMultiIndex d, HBOrder β ≤ m →
            ContDiffOn ℝ (m + 1) f (HBEuclideanBall x δ) →
            ENNReal.ofReal |HBMultiDerivative β (fun z => u z - f z) x| ≤
              ENNReal.ofReal (C * δ ^ (m + 1 - HBOrder β)) *
                HBDerivativeSeminorm (m + 1) f (HBEuclideanBall x δ)) ∧
    (∀ c : ℝ, 0 < c →
      ∃ C : ℝ, 0 < C ∧
        ∀ (h δ : ℝ) (A : HBCompactData d),
          HBFillDistance A h → δ = c * h →
          HBCompactAdmissible m Q θ c₀ C_N δ A →
          ∀ (f u : HBPoint d → ℝ),
            ContDiffOn ℝ (m + 1) f (HBEnlargedDomain A.Ω δ) →
            HBIsCompactSWIMLS m α ψ δ A (HBSampledValues A f) u →
            ∀ β : HBMultiIndex d, HBOrder β ≤ m →
              HBEssentialDerivativeNorm β (fun z => u z - f z) A.Ω ≤
                ENNReal.ofReal (C * h ^ (m + 1 - HBOrder β)) *
                  HBDerivativeSeminorm (m + 1) f (HBEnlargedDomain A.Ω δ))


end
public section


theorem theorem_6_1_convergence : _root_.part1 :=
  by sorry
