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

lemma hb_det_smooth {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (HBPoint d)} (A : HBPoint d → Matrix ι ι ℝ) (n : ℕ)
    (hA : ∀ r s, ContDiffOn ℝ n (fun x => A x r s) U) :
    ContDiffOn ℝ n (fun x => (A x).det) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  apply contDiffOn_const.mul
  exact contDiffOn_prod (fun j _ => hA (σ j) j)

lemma hb_degree_sub {d m : ℕ} {p q : HBPoly d}
    (hp : HBDegreeLE m p) (hq : HBDegreeLE m q) : HBDegreeLE m (p-q) := by
  intro β hβ
  by_contra! h
  have hp0 : p β = 0 := by by_contra hn; exact (not_le_of_gt h) (hp β hn)
  have hq0 : q β = 0 := by by_contra hn; exact (not_le_of_gt h) (hq β hn)
  simp [hp0,hq0] at hβ

lemma hb_sqdist {d : ℕ} (x a : HBPoint d) :
    HBEuclideanDistance x a ^ 2 = ∑ j, (x j - a j)^2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma hb_dist_nonneg {d : ℕ} (x a : HBPoint d) : 0 ≤ HBEuclideanDistance x a :=
  Real.sqrt_nonneg _

lemma hb_dist_self {d : ℕ} (x : HBPoint d) : HBEuclideanDistance x x = 0 := by
  simp [HBEuclideanDistance]

lemma hb_dist_pos {d : ℕ} {x a : HBPoint d} (h : x ≠ a) :
    0 < HBEuclideanDistance x a := by
  apply Real.sqrt_pos.2
  apply lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro he
  apply h
  funext j
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun l (_ : l ∈ Finset.univ) =>
    sq_nonneg (x l - a l))).mp he.symm j (Finset.mem_univ j)
  nlinarith

lemma hb_dist_continuous {d : ℕ} (a : HBPoint d) :
    Continuous (fun x => HBEuclideanDistance x a) := by
  unfold HBEuclideanDistance
  fun_prop

lemma hb_ball_open {d : ℕ} (a : HBPoint d) (δ : ℝ) :
    IsOpen (HBEuclideanBall a δ) :=
  isOpen_lt (hb_dist_continuous a) continuous_const

lemma hb_dist_affine {d : ℕ} (x z : HBPoint d) (δ : ℝ) :
    HBEuclideanDistance (x + δ • z) x = |δ| * HBEuclideanDistance z 0 := by
  unfold HBEuclideanDistance
  have he : (∑ j, ((x + δ • z) j - x j)^2) =
      δ^2 * ∑ j, (z j - (0 : HBPoint d) j)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero]
    ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

lemma hb_rho_smooth {d : ℕ} {ψ : ℝ → ℝ} (hψ : HBBumpValid ψ)
    (δ : ℝ) (a : HBPoint d) (k : ℕ) :
    ContDiff ℝ k (HBCompactRho ψ δ a) := by
  apply contDiffOn_univ.mp
  unfold HBCompactRho
  simp_rw [hb_sqdist]
  apply (hψ.1 k).comp
  · apply ContDiffOn.div_const
    apply ContDiffOn.sum
    intro j _
    exact (((contDiff_apply ℝ (fun _ : Fin d => ℝ) j).sub contDiff_const).pow 2).contDiffOn
  · intro x _
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

lemma hb_rho_nonneg {d : ℕ} {ψ : ℝ → ℝ} (hψ : HBBumpValid ψ)
    (δ : ℝ) (a x : HBPoint d) : 0 ≤ HBCompactRho ψ δ a x := by
  unfold HBCompactRho
  by_cases h : HBEuclideanDistance x a ^ 2 / δ ^ 2 < 1
  · exact (hψ.2.1 _ (div_nonneg (sq_nonneg _) (sq_nonneg _)) h).le
  · rw [hψ.2.2 _ (le_of_not_gt h)]

lemma hb_rho_pos {d : ℕ} {ψ : ℝ → ℝ} (hψ : HBBumpValid ψ)
    {δ : ℝ} (hδ : 0 < δ) (a x : HBPoint d)
    (h : HBEuclideanDistance x a < δ) : 0 < HBCompactRho ψ δ a x := by
  apply hψ.2.1
  · exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  · apply (div_lt_one (by positivity : 0 < δ^2)).2
    nlinarith [hb_dist_nonneg x a]

lemma hb_dist_symm {d : ℕ} (x a : HBPoint d) :
    HBEuclideanDistance x a = HBEuclideanDistance a x := by
  unfold HBEuclideanDistance
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma hb_multi_zero {d : ℕ} (β : HBMultiIndex d) :
    HBMultiDerivative β (0 : HBPoint d → ℝ) = 0 := by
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

lemma hb_poly_zero_of_ball {d m : ℕ} {p : HBPoly d} (hp : HBDegreeLE m p)
    (x : HBPoint d) {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ z, HBEuclideanDistance z x < δ → HBEval p z = 0) : p = 0 := by
  obtain ⟨c, hc⟩ := hb_centered_sum_repr x p hp
  have hx : x ∈ HBEuclideanBall x δ := by
    simpa [HBEuclideanBall, hb_dist_self] using hδ
  have he : Set.EqOn (HBEval p) (0 : HBPoint d → ℝ) (HBEuclideanBall x δ) :=
    fun z hz' => hz z hz'
  have hc0 (β : HBDegreeIndex d m) : c β = 0 := by
    have h := hb_multi_congr (hb_ball_open x δ) he β.val hx
    rw [hc, hb_centered_sum_derivative, hb_multi_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (hb_factorial_ne_zero β.val)
  rw [hc]
  simp [hc0]

lemma hb_weight_assumptions {d m α : ℕ} {ψ : ℝ → ℝ} {θ c₀ C_N δ : ℝ}
    {Q : HBTuplePatterns d} {A : HBCompactData d}
    (hα : 0 < α) (he : α % 2 = 0) (hψ : HBBumpValid ψ)
    (hc : c₀ < 1) (hQ : HBCompactPatterns m Q)
    (ha : HBCompactAdmissible m Q θ c₀ C_N δ A) :
    HBCompactWeightAssumptions m α ψ δ A := by
  rcases ha with ⟨hδ,hΩ,hn,hinj,hsep,hpat,hnorm,hN⟩
  refine ⟨⟨hα,he,fun i => ⟨fun k => (hb_rho_smooth hψ δ _ k).contDiffOn,
    fun x _ => hb_rho_nonneg hψ δ _ x,
    hb_rho_pos hψ hδ _ _ (by simpa [hb_dist_self] using hδ)⟩⟩,
    fun i => (hQ.1 _ _ (hpat i)).1, ?_⟩
  intro x hx p hp hzero
  obtain ⟨i,s,hi,hs⟩ := hN x hx p hp
  have hr : 0 < HBCompactRho ψ δ (A.nodes i) x := by
    apply hb_rho_pos hψ hδ
    rw [hb_dist_symm]
    exact hi.trans_lt (by nlinarith)
  have hval := hzero i hr s
  apply hb_poly_zero_of_ball hp x hδ
  intro z hz
  let v : HBPoint d := δ⁻¹ • (z - x)
  have hv : x + δ • v = z := by
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, add_sub_cancel]
  have hv' : HBEuclideanDistance v 0 ≤ 1 := by
    have hh := hb_dist_affine x v δ
    rw [hv, abs_of_pos hδ] at hh
    nlinarith
  have hh := hs v hv'
  rw [hv, hval, abs_zero, mul_zero, mul_zero] at hh
  exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))

lemma hb_global_of_local {d m α : ℕ} {ψ : ℝ → ℝ} {θ c₀ C_N : ℝ}
    {Q : HBTuplePatterns d} {C : ℝ} (hC : 0 < C)
    (hlocal : ∀ (δ : ℝ) (A : HBCompactData d),
        HBCompactAdmissible m Q θ c₀ C_N δ A →
        ∀ (f u : HBPoint d → ℝ),
          HBIsCompactSWIMLS m α ψ δ A (HBSampledValues A f) u →
          ∀ x ∈ A.Ω, ∀ β : HBMultiIndex d, HBOrder β ≤ m →
            ContDiffOn ℝ (m + 1) f (HBEuclideanBall x δ) →
            ENNReal.ofReal |HBMultiDerivative β (fun z => u z - f z) x| ≤
              ENNReal.ofReal (C * δ ^ (m + 1 - HBOrder β)) *
                HBDerivativeSeminorm (m + 1) f (HBEuclideanBall x δ)) :
    ∀ c : ℝ, 0 < c →
      ∃ C' : ℝ, 0 < C' ∧
        ∀ (h δ : ℝ) (A : HBCompactData d),
          HBFillDistance A h → δ = c * h →
          HBCompactAdmissible m Q θ c₀ C_N δ A →
          ∀ (f u : HBPoint d → ℝ),
            ContDiffOn ℝ (m + 1) f (HBEnlargedDomain A.Ω δ) →
            HBIsCompactSWIMLS m α ψ δ A (HBSampledValues A f) u →
            ∀ β : HBMultiIndex d, HBOrder β ≤ m →
              HBEssentialDerivativeNorm β (fun z => u z - f z) A.Ω ≤
                ENNReal.ofReal (C' * h ^ (m + 1 - HBOrder β)) *
                  HBDerivativeSeminorm (m + 1) f (HBEnlargedDomain A.Ω δ) := by
  intro c hc
  let C' := C * (max 1 c)^(m+1)
  refine ⟨C', by dsimp [C']; positivity, ?_⟩
  intro h δ A hh he ha f u hf hu β hβ
  have hpow : c^(m+1-HBOrder β) ≤ (max 1 c)^(m+1) :=
    (pow_le_pow_left₀ hc.le (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le _ _))
  have hconst : C * δ^(m+1-HBOrder β) ≤ C' * h^(m+1-HBOrder β) := by
    rw [he, mul_pow]
    dsimp [C']
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le)
      (pow_nonneg hh.1.le _)
  unfold HBEssentialDerivativeNorm
  apply iInf_le_of_le
    (⟨ENNReal.ofReal (C' * h ^ (m+1-HBOrder β)) *
      HBDerivativeSeminorm (m+1) f (HBEnlargedDomain A.Ω δ), ?_⟩ :
      {t : ENNReal // ∀ᵐ z ∂(MeasureTheory.volume.restrict A.Ω),
        ENNReal.ofReal |HBMultiDerivative β (fun z => u z - f z) z| ≤ t})
  · exact le_rfl
  · apply (MeasureTheory.ae_restrict_iff' ha.2.1.measurableSet).2
    filter_upwards [] with x hx
    have hsub : HBEuclideanBall x δ ⊆ HBEnlargedDomain A.Ω δ :=
      fun z hz => ⟨x,hx,hz⟩
    have hseminorm : HBDerivativeSeminorm (m+1) f (HBEuclideanBall x δ) ≤
        HBDerivativeSeminorm (m+1) f (HBEnlargedDomain A.Ω δ) := by
      unfold HBDerivativeSeminorm
      apply iSup_le
      intro γ
      apply iSup_le
      intro z
      exact le_iSup_of_le γ (le_iSup_of_le ⟨z.val,hsub z.property⟩ le_rfl)
    exact (hlocal δ A ha f u hu x hx β hβ (hf.mono hsub)).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hconst) hseminorm)
noncomputable def hb_pair_linear {d : ℕ} (g : HBPoint d → ℝ) (z : HBPoint d) :
    HBPoly d →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun β => HBMultiDerivative β g z)

lemma hb_pair_linear_apply {d : ℕ} (q : HBPoly d) (g : HBPoint d → ℝ) (z : HBPoint d) :
    hb_pair_linear g z q = HBPair q g z := by
  simp [hb_pair_linear, Finsupp.linearCombination_apply, HBPair, smul_eq_mul]


abbrev HBCompactRow {d : ℕ} (A : HBCompactData d) := (i : Fin A.K) × Fin (A.n i)

noncomputable def hb_scaled_obs {d : ℕ} (A : HBCompactData d) (δ : ℝ)
    (o : HBCompactRow A) : HBPoly d →ₗ[ℝ] ℝ :=
  δ ^ HBDegree (A.symbols o.1 o.2) •
    Finsupp.linearCombination ℝ (fun γ => HBPair (A.symbols o.1 o.2)
      (fun x => ∏ j, x j ^ γ j) (A.nodes o.1))

lemma hb_scaled_obs_apply {d : ℕ} (A : HBCompactData d) (δ : ℝ)
    (o : HBCompactRow A) (p : HBPoly d) :
    hb_scaled_obs A δ o p =
      δ ^ HBDegree (A.symbols o.1 o.2) * HBPair (A.symbols o.1 o.2) (HBEval p) (A.nodes o.1) := by
  simp only [hb_scaled_obs, LinearMap.smul_apply, smul_eq_mul, hb_observation_linear_aux]

noncomputable def hb_scaled_matrix {d : ℕ} (m : ℕ) (A : HBCompactData d) (δ : ℝ) :
    Matrix (HBCompactRow A) (HBDegreeIndex d m) ℝ :=
  fun o β => hb_scaled_obs A δ o (Finsupp.single β.val 1)

lemma hb_scaled_matrix_apply {d m : ℕ} (A : HBCompactData d) (δ : ℝ)
    (c : HBDegreeIndex d m → ℝ) (o : HBCompactRow A) :
    (hb_scaled_matrix m A δ).mulVec c o = hb_scaled_obs A δ o (hb_coeff_poly c) := by
  unfold hb_coeff_poly hb_scaled_matrix Matrix.mulVec dotProduct
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [← Finsupp.smul_single_one, map_smul, smul_eq_mul, mul_comm]

lemma hb_scaled_node_independent {d m : ℕ} (A : HBCompactData d) {δ : ℝ}
    (hδ : 0 < δ) (i : Fin A.K)
    (hdeg : ∀ s, HBDegreeLE m (A.symbols i s))
    (hind : LinearIndependent ℝ (A.symbols i))
    (c : Fin (A.n i) → ℝ)
    (hc : ∀ p : HBPoly d, HBDegreeLE m p →
      ∑ s, c s * hb_scaled_obs A δ ⟨i,s⟩ p = 0) : c = 0 := by
  let b : Fin (A.n i) → ℝ := fun s => c s * δ^HBDegree (A.symbols i s)
  let q : HBPoly d := ∑ s, b s • A.symbols i s
  have hqdeg : HBDegreeLE m q := by
    intro β hβ
    by_contra! h
    apply hβ
    dsimp [q]
    rw [Finset.sum_apply']
    apply Finset.sum_eq_zero
    intro s _
    have hz : A.symbols i s β = 0 := by
      by_contra hn
      exact (not_le_of_gt h) (hdeg s β hn)
    simp [hz]
  have hq : q = 0 := by
    ext β
    by_contra hn
    have hd := hqdeg β (by simpa using hn)
    have hp : HBDegreeLE m (hb_centered_poly (A.nodes i) β) :=
      fun γ hg => (hb_centered_poly_degree _ _ γ hg).trans hd
    have hz := hc _ hp
    have hz' : HBPair q (HBEval (hb_centered_poly (A.nodes i) β)) (A.nodes i) = 0 := by
      rw [← hb_pair_linear_apply]
      dsimp [q]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, hb_pair_linear_apply]
      simpa only [hb_scaled_obs_apply, b, mul_assoc] using hz
    rw [hb_centered_poly_eval, hb_pair_centered_monomial] at hz'
    exact hn (by simpa using (mul_eq_zero.mp hz').resolve_right (hb_factorial_ne_zero β))
  have hb := Fintype.linearIndependent_iff.mp hind b hq
  funext s
  exact (mul_eq_zero.mp (hb s)).resolve_right (pow_ne_zero _ hδ.ne')

lemma hb_scaled_matrix_node_ker {d m : ℕ} (A : HBCompactData d) {δ : ℝ}
    (hδ : 0 < δ) (i : Fin A.K)
    (hdeg : ∀ s, HBDegreeLE m (A.symbols i s))
    (hind : LinearIndependent ℝ (A.symbols i))
    (a : HBCompactRow A → ℝ) (hs : ∀ o, o.1 ≠ i → a o = 0)
    (h : (hb_scaled_matrix m A δ).transpose.mulVec a = 0) : a = 0 := by
  classical
  have h0 (p : HBPoly d) (hp : HBDegreeLE m p) :
      ∑ s, a ⟨i,s⟩ * hb_scaled_obs A δ ⟨i,s⟩ p = 0 := by
    let c : HBDegreeIndex d m → ℝ := fun β => p β.val
    have he : ∑ o : HBCompactRow A, a o * (hb_scaled_matrix m A δ).mulVec c o = 0 := by
      change dotProduct a ((hb_scaled_matrix m A δ).mulVec c) = 0
      rw [← Matrix.dotProduct_transpose_mulVec, h, dotProduct_zero]
    have hcp : hb_coeff_poly c = p := hb_coeff_poly_of_degree p hp
    simp_rw [hb_scaled_matrix_apply, hcp] at he
    rw [Fintype.sum_sigma, Finset.sum_eq_single i] at he
    · exact he
    · intro j _ hj
      exact Finset.sum_eq_zero fun s _ => by simp [hs ⟨j,s⟩ hj]
    · simp
  have h1 := hb_scaled_node_independent A hδ i hdeg hind (fun s => a ⟨i,s⟩) h0
  funext o
  rcases o with ⟨j,s⟩
  by_cases e : j = i
  · subst j
    exact congrFun h1 s
  · exact hs ⟨j,s⟩ e

noncomputable def hb_scaled_t {d : ℕ} (α : ℕ) (A : HBCompactData d)
    (x : HBPoint d) (o : HBCompactRow A) : ℝ :=
  HBEuclideanDistance x (A.nodes o.1) ^ α

noncomputable def hb_scaled_rho {d : ℕ} (ψ : ℝ → ℝ) (δ : ℝ) (A : HBCompactData d)
    (x : HBPoint d) (o : HBCompactRow A) : ℝ :=
  HBCompactRho ψ δ (A.nodes o.1) x

abbrev HBScaledIndex {d : ℕ} (m : ℕ) (A : HBCompactData d) :=
  HBCompactRow A ⊕ HBDegreeIndex d m

noncomputable def hb_scaled_system {d : ℕ} (m α : ℕ) (ψ : ℝ → ℝ) (δ : ℝ)
    (A : HBCompactData d) (x : HBPoint d) :
    Matrix (HBScaledIndex m A) (HBScaledIndex m A) ℝ := by
  classical
  exact Matrix.fromBlocks (Matrix.diagonal (hb_scaled_t α A x))
    (Matrix.diagonal (hb_scaled_rho ψ δ A x) * hb_scaled_matrix m A δ)
    (hb_scaled_matrix m A δ).transpose 0

lemma hb_scaled_system_mulVec {d : ℕ} (m α : ℕ) (ψ : ℝ → ℝ) (δ : ℝ)
    (A : HBCompactData d) (x : HBPoint d) (v : HBScaledIndex m A → ℝ) :
    (hb_scaled_system m α ψ δ A x).mulVec v =
      Sum.elim (fun o => hb_scaled_t α A x o * v (Sum.inl o) +
        hb_scaled_rho ψ δ A x o * (hb_scaled_matrix m A δ).mulVec (fun β => v (Sum.inr β)) o)
        ((hb_scaled_matrix m A δ).transpose.mulVec (fun o => v (Sum.inl o))) := by
  classical
  unfold hb_scaled_system
  rw [Matrix.fromBlocks_mulVec]
  funext j
  cases j with
  | inr β => simp only [Sum.elim_inr, Pi.add_apply, Matrix.zero_mulVec, Pi.zero_apply, add_zero]; rfl
  | inl o =>
    simp only [Sum.elim_inl, ← Matrix.mulVec_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
    rfl

lemma hb_scaled_t_pos {d : ℕ} (α : ℕ) (A : HBCompactData d)
    (x : HBPoint d) (o : HBCompactRow A) (h : x ≠ A.nodes o.1) :
    0 < hb_scaled_t α A x o :=
  pow_pos (hb_dist_pos h) _

lemma hb_scaled_t_nonneg {d : ℕ} (α : ℕ) (A : HBCompactData d)
    (x : HBPoint d) (o : HBCompactRow A) :
    0 ≤ hb_scaled_t α A x o :=
  pow_nonneg (hb_dist_nonneg _ _) _

lemma hb_scaled_system_ker {d m α : ℕ} {ψ : ℝ → ℝ} {δ : ℝ}
    {A : HBCompactData d} (hδ : 0 < δ) (hinj : Function.Injective A.nodes)
    (hdeg : ∀ i s, HBDegreeLE m (A.symbols i s))
    (ha : HBCompactWeightAssumptions m α ψ δ A)
    {x : HBPoint d} (hx : x ∈ A.Ω)
    (v : HBScaledIndex m A → ℝ)
    (hv : (hb_scaled_system m α ψ δ A x).mulVec v = 0) : v = 0 := by
  classical
  let a : HBCompactRow A → ℝ := fun o => v (Sum.inl o)
  let c : HBDegreeIndex d m → ℝ := fun β => v (Sum.inr β)
  let B := hb_scaled_matrix m A δ
  let t := hb_scaled_t α A x
  let r := hb_scaled_rho ψ δ A x
  have hr (o : HBCompactRow A) : 0 ≤ r o := (ha.1.2.2 o.1).2.1 x hx
  rw [hb_scaled_system_mulVec] at hv
  have h1 (o : HBCompactRow A) : t o * a o + r o * B.mulVec c o = 0 :=
    congrFun hv (Sum.inl o)
  have h2 : B.transpose.mulVec a = 0 := funext fun β => congrFun hv (Sum.inr β)
  have hdot : dotProduct a (B.mulVec c) = 0 := by
    rw [← Matrix.dotProduct_transpose_mulVec, h2, dotProduct_zero]
  have hzero (o : HBCompactRow A) (ho : r o = 0) : a o = 0 := by
    have hne : x ≠ A.nodes o.1 := by
      intro he
      have hp : 0 < r o := by
        dsimp [r, hb_scaled_rho]
        rw [he]
        exact (ha.1.2.2 o.1).2.2
      exact hp.ne' ho
    have he := h1 o
    rw [ho, zero_mul, add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (hb_scaled_t_pos α A x o hne).ne'
  have he (o : HBCompactRow A) :
      t o / r o * (a o)^2 = -(a o * B.mulVec c o) := by
    by_cases ho : r o = 0
    · simp [hzero o ho]
    · have h := h1 o
      field_simp
      nlinarith only [congrArg (fun z : ℝ => a o * z) h]
  have hsum : ∑ o : HBCompactRow A, t o / r o * (a o)^2 = 0 := by
    simp_rw [he]
    rw [Finset.sum_neg_distrib, ← dotProduct, hdot, neg_zero]
  have hn (o : HBCompactRow A) (ho : x ≠ A.nodes o.1) : a o = 0 := by
    by_cases hro : r o = 0
    · exact hzero o hro
    · have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun o _ =>
        mul_nonneg (div_nonneg (hb_scaled_t_nonneg α A x o) (hr o)) (sq_nonneg _))).mp
          hsum o (Finset.mem_univ o)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left
        (div_pos (hb_scaled_t_pos α A x o ho) (lt_of_le_of_ne (hr o) (Ne.symm hro))).ne')
  have ha0 : a = 0 := by
    by_cases he : ∃ i, x = A.nodes i
    · obtain ⟨i,hi⟩ := he
      apply hb_scaled_matrix_node_ker A hδ i (hdeg i) (ha.2.1 i) a _ h2
      intro o ho
      apply hn o
      intro hh
      exact ho (hinj (hh.symm.trans hi))
    · funext o
      exact hn o (fun h => he ⟨o.1,h⟩)
  have hp0 : hb_coeff_poly c = 0 := by
    apply ha.2.2 x hx _ (hb_coeff_poly_degree c)
    intro i hi s
    have hh := h1 ⟨i,s⟩
    rw [ha0] at hh
    simp only [Pi.zero_apply, mul_zero, zero_add] at hh
    have hz := (mul_eq_zero.mp hh).resolve_left hi.ne'
    dsimp [B] at hz
    rw [hb_scaled_matrix_apply, hb_scaled_obs_apply] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hδ.ne')
  have hc0 : c = 0 := by
    funext β
    have h := congrArg (fun p : HBPoly d => p β.val) hp0
    simpa [hb_coeff_poly_apply, β.property] using h
  funext o
  cases o with
  | inl o => exact congrFun ha0 o
  | inr β => exact congrFun hc0 β

lemma hb_scaled_system_det_ne_zero {d m α : ℕ} {ψ : ℝ → ℝ} {δ : ℝ}
    {A : HBCompactData d} (hδ : 0 < δ) (hinj : Function.Injective A.nodes)
    (hdeg : ∀ i s, HBDegreeLE m (A.symbols i s))
    (ha : HBCompactWeightAssumptions m α ψ δ A) {x : HBPoint d} (hx : x ∈ A.Ω) :
    (hb_scaled_system m α ψ δ A x).det ≠ 0 := by
  classical
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  apply sub_eq_zero.mp
  apply hb_scaled_system_ker hδ hinj hdeg ha hx
  rw [Matrix.mulVec_sub, h, sub_self]

lemma hb_scaled_system_smooth {d m α : ℕ} {ψ : ℝ → ℝ} {δ : ℝ}
    {A : HBCompactData d} (ha : HBCompactWeightAssumptions m α ψ δ A)
    (r s : HBScaledIndex m A) (n : ℕ) :
    ContDiffOn ℝ n (fun x => hb_scaled_system m α ψ δ A x r s) A.Ω := by
  classical
  cases r <;> cases s
  · unfold hb_scaled_system
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
    split_ifs
    · unfold hb_scaled_t
      have he : α = 2 * (α / 2) := by have := ha.1.2.1; omega
      rw [he]
      simp_rw [pow_mul, hb_sqdist]
      apply ContDiffOn.pow
      apply ContDiffOn.sum
      intro j _
      exact (((contDiff_apply ℝ (fun _ : Fin d => ℝ) j).sub contDiff_const).pow 2).contDiffOn
    · exact contDiffOn_const
  · unfold hb_scaled_system
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.diagonal_mul]
    exact ((ha.1.2.2 _).1 n).mul contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const

noncomputable def hb_scaled_rhs {d : ℕ} (m : ℕ) (ψ : ℝ → ℝ) (δ : ℝ)
    (A : HBCompactData d) (y : HBCompactValues A) (x : HBPoint d) :
    HBScaledIndex m A → ℝ :=
  Sum.elim (fun o => hb_scaled_rho ψ δ A x o *
    (δ ^ HBDegree (A.symbols o.1 o.2) * y o.1 o.2)) 0

noncomputable def hb_scaled_solution {d : ℕ} (m α : ℕ) (ψ : ℝ → ℝ) (δ : ℝ)
    (A : HBCompactData d) (y : HBCompactValues A) (x : HBPoint d) :
    HBScaledIndex m A → ℝ := by
  classical
  exact ((hb_scaled_system m α ψ δ A x).det)⁻¹ •
    (hb_scaled_system m α ψ δ A x).cramer (hb_scaled_rhs m ψ δ A y x)

lemma hb_scaled_solution_eq {d m α : ℕ} {ψ : ℝ → ℝ} {δ : ℝ}
    {A : HBCompactData d} (hδ : 0 < δ) (hinj : Function.Injective A.nodes)
    (hdeg : ∀ i s, HBDegreeLE m (A.symbols i s))
    (ha : HBCompactWeightAssumptions m α ψ δ A)
    (y : HBCompactValues A) {x : HBPoint d} (hx : x ∈ A.Ω) :
    (hb_scaled_system m α ψ δ A x).mulVec (hb_scaled_solution m α ψ δ A y x) =
      hb_scaled_rhs m ψ δ A y x := by
  classical
  rw [hb_scaled_solution, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul,
    inv_mul_cancel₀ (hb_scaled_system_det_ne_zero hδ hinj hdeg ha hx), one_smul]

lemma hb_scaled_solution_smooth {d m α : ℕ} {ψ : ℝ → ℝ} {δ : ℝ}
    {A : HBCompactData d} (hδ : 0 < δ) (hinj : Function.Injective A.nodes)
    (hdeg : ∀ i s, HBDegreeLE m (A.symbols i s))
    (ha : HBCompactWeightAssumptions m α ψ δ A)
    (y : HBCompactValues A) (r : HBScaledIndex m A) (n : ℕ) :
    ContDiffOn ℝ n (fun x => hb_scaled_solution m α ψ δ A y x r) A.Ω := by
  classical
  have h1 : ContDiffOn ℝ n (fun x => (hb_scaled_system m α ψ δ A x).det⁻¹) A.Ω :=
    (hb_det_smooth _ n (fun r s => hb_scaled_system_smooth ha r s n)).inv
      (fun _ hx => hb_scaled_system_det_ne_zero hδ hinj hdeg ha hx)
  have h2 : ContDiffOn ℝ n (fun x => ((hb_scaled_system m α ψ δ A x).updateCol r
      (hb_scaled_rhs m ψ δ A y x)).det) A.Ω := by
    apply hb_det_smooth
    intro a b
    by_cases h : b = r
    · subst b
      simp only [Matrix.updateCol_apply, if_pos rfl]
      cases a with
      | inl o => exact ((ha.1.2.2 o.1).1 n).mul contDiffOn_const
      | inr β => exact contDiffOn_const
    · simpa [Matrix.updateCol_apply, h] using hb_scaled_system_smooth ha a b n
  simpa only [hb_scaled_solution, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] using h1.mul h2

noncomputable def hb_scaled_fit {d : ℕ} (m α : ℕ) (ψ : ℝ → ℝ) (δ : ℝ)
    (A : HBCompactData d) (y : HBCompactValues A) (x : HBPoint d) : HBPoly d :=
  hb_coeff_poly (fun β : HBDegreeIndex d m => hb_scaled_solution m α ψ δ A y x (Sum.inr β))

noncomputable def hb_scaled_approximant {d : ℕ} (m α : ℕ) (ψ : ℝ → ℝ) (δ : ℝ)
    (A : HBCompactData d) (y : HBCompactValues A) (x : HBPoint d) : ℝ :=
  HBEval (hb_scaled_fit m α ψ δ A y x) x

lemma hb_scaled_fit_degree {d : ℕ} (m α : ℕ) (ψ : ℝ → ℝ) (δ : ℝ)
    (A : HBCompactData d) (y : HBCompactValues A) (x : HBPoint d) :
    HBDegreeLE m (hb_scaled_fit m α ψ δ A y x) := hb_coeff_poly_degree _

lemma hb_scaled_approximant_smooth {d m α : ℕ} {ψ : ℝ → ℝ} {δ : ℝ}
    {A : HBCompactData d} (hδ : 0 < δ) (hinj : Function.Injective A.nodes)
    (hdeg : ∀ i s, HBDegreeLE m (A.symbols i s))
    (ha : HBCompactWeightAssumptions m α ψ δ A)
    (y : HBCompactValues A) (n : ℕ) :
    ContDiffOn ℝ n (hb_scaled_approximant m α ψ δ A y) A.Ω := by
  unfold hb_scaled_approximant hb_scaled_fit
  simp_rw [hb_eval_coeff_poly]
  apply ContDiffOn.sum
  intro β _
  apply (hb_scaled_solution_smooth hδ hinj hdeg ha y (Sum.inr β) n).mul
  apply contDiffOn_prod
  intro j _
  exact ((contDiff_apply ℝ (fun _ : Fin d => ℝ) j).pow _).contDiffOn

lemma hb_scaled_objective_rows {d : ℕ} (α : ℕ) (ψ : ℝ → ℝ) (δ : ℝ)
    (A : HBCompactData d) (y : HBCompactValues A) (x : HBPoint d) (p : HBPoly d) :
    HBScaledObjective α ψ δ A y x p = ∑ o : HBCompactRow A,
      HBCompactWeight α ψ δ (A.nodes o.1) x *
        (hb_scaled_obs A δ o p - δ ^ HBDegree (A.symbols o.1 o.2) * y o.1 o.2)^2 := by
  unfold HBScaledObjective
  rw [Fintype.sum_sigma]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro s _
  rw [hb_scaled_obs_apply, ← mul_sub, mul_pow, ← pow_mul]
  ring_nf

lemma hb_scaled_fit_gap {d m α : ℕ} {ψ : ℝ → ℝ} {δ : ℝ}
    {A : HBCompactData d} (hδ : 0 < δ) (hinj : Function.Injective A.nodes)
    (hdeg : ∀ i s, HBDegreeLE m (A.symbols i s))
    (ha : HBCompactWeightAssumptions m α ψ δ A)
    (y : HBCompactValues A) {x : HBPoint d} (hx : x ∈ A.Ω)
    (hn : ∀ i, x ≠ A.nodes i) (p : HBPoly d) (hp : HBDegreeLE m p) :
    HBScaledObjective α ψ δ A y x p =
      HBScaledObjective α ψ δ A y x (hb_scaled_fit m α ψ δ A y x) +
      ∑ o : HBCompactRow A, HBCompactWeight α ψ δ (A.nodes o.1) x *
        (hb_scaled_obs A δ o p - hb_scaled_obs A δ o (hb_scaled_fit m α ψ δ A y x))^2 := by
  classical
  let v := hb_scaled_solution m α ψ δ A y x
  let a : HBCompactRow A → ℝ := fun o => v (Sum.inl o)
  let c : HBDegreeIndex d m → ℝ := fun β => p β.val - v (Sum.inr β)
  let B := hb_scaled_matrix m A δ
  let fit := hb_scaled_fit m α ψ δ A y x
  have hs := hb_scaled_solution_eq hδ hinj hdeg ha y hx
  rw [hb_scaled_system_mulVec] at hs
  have h1 : B.transpose.mulVec a = 0 := funext fun β => congrFun hs (Sum.inr β)
  have hc (o : HBCompactRow A) : B.mulVec c o =
      hb_scaled_obs A δ o p - hb_scaled_obs A δ o fit := by
    change (hb_scaled_matrix m A δ).mulVec ((fun β => p β.val) -
      (fun β => v (Sum.inr β))) o = _
    rw [Matrix.mulVec_sub]
    change (hb_scaled_matrix m A δ).mulVec (fun β => p β.val) o -
      (hb_scaled_matrix m A δ).mulVec (fun β => v (Sum.inr β)) o = _
    rw [hb_scaled_matrix_apply, hb_scaled_matrix_apply, hb_coeff_poly_of_degree p hp]
    rfl
  have hdot : dotProduct a (B.mulVec c) = 0 := by
    rw [← Matrix.dotProduct_transpose_mulVec, h1, dotProduct_zero]
  have he (o : HBCompactRow A) :
      HBCompactWeight α ψ δ (A.nodes o.1) x *
        (hb_scaled_obs A δ o p - δ ^ HBDegree (A.symbols o.1 o.2) * y o.1 o.2)^2 =
      HBCompactWeight α ψ δ (A.nodes o.1) x *
        (hb_scaled_obs A δ o fit - δ ^ HBDegree (A.symbols o.1 o.2) * y o.1 o.2)^2 +
      HBCompactWeight α ψ δ (A.nodes o.1) x * (B.mulVec c o)^2 -
      2 * (a o * B.mulVec c o) := by
    have hh := congrFun hs (Sum.inl o)
    change hb_scaled_t α A x o * a o + hb_scaled_rho ψ δ A x o *
      (hb_scaled_matrix m A δ).mulVec (fun β => v (Sum.inr β)) o =
      hb_scaled_rho ψ δ A x o * (δ ^ HBDegree (A.symbols o.1 o.2) * y o.1 o.2) at hh
    rw [hb_scaled_matrix_apply] at hh
    change hb_scaled_t α A x o * a o + hb_scaled_rho ψ δ A x o *
      hb_scaled_obs A δ o fit = _ at hh
    have ht := (hb_scaled_t_pos α A x o (hn o.1)).ne'
    have hrel : HBCompactWeight α ψ δ (A.nodes o.1) x *
        (hb_scaled_obs A δ o fit - δ ^ HBDegree (A.symbols o.1 o.2) * y o.1 o.2) = -a o := by
      change hb_scaled_rho ψ δ A x o / hb_scaled_t α A x o * _ = _
      field_simp
      linarith
    rw [hc]
    nlinarith only [hrel, congrArg (fun z : ℝ =>
      z * (2 * (hb_scaled_obs A δ o p - hb_scaled_obs A δ o fit))) hrel]
  change HBScaledObjective α ψ δ A y x p =
    HBScaledObjective α ψ δ A y x fit +
      ∑ o : HBCompactRow A, HBCompactWeight α ψ δ (A.nodes o.1) x *
        (hb_scaled_obs A δ o p - hb_scaled_obs A δ o fit)^2
  have hgap : (∑ o : HBCompactRow A, HBCompactWeight α ψ δ (A.nodes o.1) x *
        (hb_scaled_obs A δ o p - hb_scaled_obs A δ o fit)^2) =
      ∑ o : HBCompactRow A, HBCompactWeight α ψ δ (A.nodes o.1) x * (B.mulVec c o)^2 := by
    apply Finset.sum_congr rfl
    intro o _
    rw [hc]
  rw [hgap, hb_scaled_objective_rows, hb_scaled_objective_rows]
  calc
    _ = ∑ o : HBCompactRow A, (HBCompactWeight α ψ δ (A.nodes o.1) x *
        (hb_scaled_obs A δ o fit - δ ^ HBDegree (A.symbols o.1 o.2) * y o.1 o.2)^2 +
        HBCompactWeight α ψ δ (A.nodes o.1) x * (B.mulVec c o)^2 -
        2 * (a o * B.mulVec c o)) := Finset.sum_congr rfl fun o _ => he o
    _ = _ := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      change _ + _ - 2 * dotProduct a (B.mulVec c) = _
      rw [hdot, mul_zero, sub_zero]

lemma hb_scaled_weight_nonneg {d m α : ℕ} {ψ : ℝ → ℝ} {δ : ℝ}
    {A : HBCompactData d} (ha : HBCompactWeightAssumptions m α ψ δ A)
    {x : HBPoint d} (hx : x ∈ A.Ω) (i : Fin A.K) :
    0 ≤ HBCompactWeight α ψ δ (A.nodes i) x :=
  div_nonneg ((ha.1.2.2 i).2.1 x hx) (pow_nonneg (hb_dist_nonneg _ _) _)

lemma hb_scaled_minimizer_spec {d m α : ℕ} {ψ : ℝ → ℝ} {δ : ℝ}
    {A : HBCompactData d} (hδ : 0 < δ) (hinj : Function.Injective A.nodes)
    (hdeg : ∀ i s, HBDegreeLE m (A.symbols i s))
    (ha : HBCompactWeightAssumptions m α ψ δ A)
    (y : HBCompactValues A) {x : HBPoint d} (hx : x ∈ A.Ω)
    (hn : ∀ i, x ≠ A.nodes i) (p : HBPoly d) :
    HBIsScaledMinimizer m α ψ δ A y x p ↔ p = hb_scaled_fit m α ψ δ A y x := by
  let fit := hb_scaled_fit m α ψ δ A y x
  have hf := hb_scaled_fit_degree m α ψ δ A y x
  have hnonneg (v : HBPoly d) :
      0 ≤ ∑ o : HBCompactRow A, HBCompactWeight α ψ δ (A.nodes o.1) x *
        (hb_scaled_obs A δ o v - hb_scaled_obs A δ o fit)^2 :=
      Finset.sum_nonneg fun o _ => mul_nonneg (hb_scaled_weight_nonneg ha hx o.1) (sq_nonneg _)
  constructor
  · intro hp
    have hmin := hp.2 fit hf
    rw [hb_scaled_fit_gap hδ hinj hdeg ha y hx hn p hp.1] at hmin
    have hsum : ∑ o : HBCompactRow A, HBCompactWeight α ψ δ (A.nodes o.1) x *
        (hb_scaled_obs A δ o p - hb_scaled_obs A δ o fit)^2 = 0 :=
      le_antisymm (by linarith) (hnonneg p)
    apply sub_eq_zero.mp
    apply ha.2.2 x hx _ (hb_degree_sub hp.1 hf)
    intro i hi s
    have ho := (Finset.sum_eq_zero_iff_of_nonneg (fun o _ =>
      mul_nonneg (hb_scaled_weight_nonneg ha hx o.1) (sq_nonneg _))).mp hsum ⟨i,s⟩
      (Finset.mem_univ _)
    have hw : 0 < HBCompactWeight α ψ δ (A.nodes i) x :=
      div_pos hi (pow_pos (hb_dist_pos (hn i)) _)
    have hz := sq_eq_zero_iff.mp ((mul_eq_zero.mp ho).resolve_left hw.ne')
    rw [← map_sub, hb_scaled_obs_apply] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hδ.ne')
  · intro he
    subst p
    refine ⟨hf, fun v hv => ?_⟩
    rw [hb_scaled_fit_gap hδ hinj hdeg ha y hx hn v hv]
    exact le_add_of_nonneg_right (hnonneg v)

lemma hb_compact_approximant_exists {d m α : ℕ} {ψ : ℝ → ℝ} {δ : ℝ}
    {A : HBCompactData d} (hδ : 0 < δ) (hinj : Function.Injective A.nodes)
    (hdeg : ∀ i s, HBDegreeLE m (A.symbols i s))
    (ha : HBCompactWeightAssumptions m α ψ δ A)
    (y : HBCompactValues A) :
    ∃ u : HBPoint d → ℝ, HBIsCompactSWIMLS m α ψ δ A y u := by
  refine ⟨hb_scaled_approximant m α ψ δ A y, hb_scaled_approximant_smooth hδ hinj hdeg ha y, ?_⟩
  intro x hx hn
  exact ⟨hb_scaled_fit m α ψ δ A y x,
    fun p => hb_scaled_minimizer_spec hδ hinj hdeg ha y hx hn p, rfl⟩

lemma hb_fit_eq_approximant {d m α : ℕ} {ψ : ℝ → ℝ} {δ : ℝ}
    {A : HBCompactData d} (hd : 1 ≤ d) (hΩ : IsOpen A.Ω)
    (hδ : 0 < δ) (hinj : Function.Injective A.nodes)
    (hdeg : ∀ i s, HBDegreeLE m (A.symbols i s))
    (ha : HBCompactWeightAssumptions m α ψ δ A)
    (y : HBCompactValues A) (u : HBPoint d → ℝ)
    (hu : HBIsCompactSWIMLS m α ψ δ A y u) :
    Set.EqOn u (hb_scaled_approximant m α ψ δ A y) A.Ω := by
  classical
  let j : Fin d := ⟨0, by omega⟩
  let : Nontrivial (HBPoint d) := Pi.nontrivial_at j
  let X : Set (HBPoint d) := ⋂ i : Fin A.K, ({A.nodes i} : Set (HBPoint d))ᶜ
  have hd' : Dense X := dense_iInter_of_isOpen (fun _ => isOpen_compl_singleton)
    (fun i => dense_compl_singleton (A.nodes i))
  have he : Set.EqOn u (hb_scaled_approximant m α ψ δ A y) (X ∩ A.Ω) := by
    intro x hx
    have hn : ∀ j, x ≠ A.nodes j := by simpa [X] using hx.1
    obtain ⟨p, hp, he⟩ := hu.2 x hx.2 hn
    have hmin := (hp p).2 rfl
    rw [he, hb_scaled_approximant, (hb_scaled_minimizer_spec hδ hinj hdeg ha y hx.2 hn p).1 hmin]
  exact he.of_subset_closure (hu.1 0).continuousOn
    (hb_scaled_approximant_smooth hδ hinj hdeg ha y 0).continuousOn Set.inter_subset_right
    (by simpa [Set.inter_comm] using hd'.open_subset_closure_inter hΩ)

lemma hb_reproduce {d m α : ℕ} {ψ : ℝ → ℝ} {δ : ℝ}
    {A : HBCompactData d} (hd : 1 ≤ d) (hΩ : IsOpen A.Ω)
    (hδ : 0 < δ) (hinj : Function.Injective A.nodes)
    (hdeg : ∀ i s, HBDegreeLE m (A.symbols i s))
    (ha : HBCompactWeightAssumptions m α ψ δ A)
    (p : HBPoly d) (hp : HBDegreeLE m p) :
    HBIsCompactSWIMLS m α ψ δ A (HBSampledValues A (HBEval p)) (HBEval p) := by
  refine ⟨fun k => ?_, ?_⟩
  · unfold HBEval Finsupp.sum
    apply ContDiffOn.sum
    intro β _
    apply contDiffOn_const.mul
    apply contDiffOn_prod
    intro j _
    exact ((contDiff_apply ℝ (fun _ : Fin d => ℝ) j).pow _).contDiffOn
  · intro x hx hn
    have hmin : HBIsScaledMinimizer m α ψ δ A (HBSampledValues A (HBEval p)) x p := by
      refine ⟨hp, fun v hv => ?_⟩
      have hz : HBScaledObjective α ψ δ A (HBSampledValues A (HBEval p)) x p = 0 := by
        simp [HBScaledObjective, HBSampledValues]
      rw [hz]
      unfold HBScaledObjective
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (hb_scaled_weight_nonneg ha hx i) (Finset.sum_nonneg fun s _ =>
          mul_nonneg (pow_nonneg hδ.le _) (sq_nonneg _))
    have he := (hb_scaled_minimizer_spec hδ hinj hdeg ha _ hx hn p).1 hmin
    refine ⟨p, fun v => ?_, rfl⟩
    rw [hb_scaled_minimizer_spec hδ hinj hdeg ha _ hx hn v, ← he]

lemma hb_euclidean_dist_eq {d : ℕ} (x y : HBPoint d) :
    dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y) =
      HBEuclideanDistance x y := by
  simp [EuclideanSpace.dist_eq, HBEuclideanDistance, Real.dist_eq, sq_abs]

lemma hb_packing_bound (d : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ M : ℕ, ∀ (K : ℕ) (z : Fin K → HBPoint d),
      (∀ i, HBEuclideanDistance (z i) 0 ≤ 1) →
      (∀ i j, i ≠ j → θ ≤ HBEuclideanDistance (z i) (z j)) → K ≤ M := by
  classical
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  obtain ⟨T, hTB, hfin, hcover⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).finite_cover_balls
    (by linarith : 0 < θ / 3)
  letI := hfin.fintype
  refine ⟨Fintype.card T, ?_⟩
  intro K z hz hsep
  let f : Fin K → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (z i)
  have hf (i : Fin K) : f i ∈ B := by
    change dist (f i) 0 ≤ 1
    have hh := hb_euclidean_dist_eq (z i) 0
    simpa [f] using hh.le.trans (hz i)
  have hmem (i : Fin K) : ∃ t : T, dist (f i) t.val < θ / 3 := by
    have h := hcover (hf i)
    simp only [Set.mem_iUnion, Metric.mem_ball] at h
    obtain ⟨t, ht, hh⟩ := h
    exact ⟨⟨t,ht⟩,hh⟩
  choose g hg using hmem
  have hginj : Function.Injective g := by
    intro i j he
    by_contra hn
    have h1 := hg i
    have h2 := hg j
    rw [he] at h1
    have htri := dist_triangle (f i) (g j).val (f j)
    rw [dist_comm (g j).val (f j)] at htri
    have hl := hsep i j hn
    rw [← hb_euclidean_dist_eq] at hl
    change θ ≤ dist (f i) (f j) at hl
    linarith
  simpa using Fintype.card_le_of_injective g hginj

lemma hb_symbol_count_bound {d m n : ℕ} (t : Fin n → HBPoly d)
    (hdeg : ∀ s, HBDegreeLE m (t s)) (hind : LinearIndependent ℝ t) :
    n ≤ Fintype.card (HBDegreeIndex d m) := by
  classical
  let w : Fin n → (HBDegreeIndex d m → ℝ) := fun s β => t s β.val
  let L : (HBDegreeIndex d m → ℝ) →ₗ[ℝ] HBPoly d := {
    toFun := hb_coeff_poly
    map_add' := by
      intro a b
      unfold hb_coeff_poly
      simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]
    map_smul' := by
      intro a b
      ext β
      simp only [hb_coeff_poly_apply, Finsupp.smul_apply, RingHom.id_apply, Pi.smul_apply]
      split_ifs <;> simp
  }
  have he (s : Fin n) : L (w s) = t s := hb_coeff_poly_of_degree (t s) (hdeg s)
  have hw : LinearIndependent ℝ w := by
    apply LinearIndependent.of_comp L
    simpa only [Function.comp_def, he] using hind
  simpa using hw.fintype_card_le_finrank

lemma hb_partial_affine {d : ℕ} (g : HBPoint d → ℝ) (x : HBPoint d)
    (δ k : ℝ) (j : Fin d) :
    HBPartial j (fun z => k * g (x + δ • z)) =
      fun z => (k * δ) * HBPartial j g (x + δ • z) := by
  funext z
  unfold HBPartial
  have he (t : ℝ) :
      x + δ • (fun l => z l + if l = j then t else 0) =
        (fun l => (x + δ • z) l + if l = j then δ * t else 0) := by
    funext l
    by_cases h : l = j <;> simp [h, mul_add, add_assoc]
  simp_rw [he]
  rw [deriv_const_mul_field, deriv_comp_mul_left δ (fun t =>
    g (fun l => (x + δ • z) l + if l = j then t else 0)), mul_zero, smul_eq_mul, mul_assoc]

lemma hb_iterate_affine {d : ℕ} (g : HBPoint d → ℝ) (x : HBPoint d)
    (δ k : ℝ) (j : Fin d) (n : ℕ) :
    HBIterate (HBPartial j) n (fun z => k * g (x + δ • z)) =
      fun z => (k * δ^n) * HBIterate (HBPartial j) n g (x + δ • z) := by
  induction n with
  | zero => simp [HBIterate]
  | succ n ih =>
    rw [HBIterate, ih, hb_partial_affine, pow_succ, ← mul_assoc, HBIterate]

lemma hb_multi_affine {d : ℕ} (g : HBPoint d → ℝ) (x : HBPoint d)
    (δ k : ℝ) (β : HBMultiIndex d) :
    HBMultiDerivative β (fun z => k * g (x + δ • z)) =
      fun z => (k * δ^HBOrder β) * HBMultiDerivative β g (x + δ • z) := by
  have h (l : List (Fin d)) (g : HBPoint d → ℝ) (k : ℝ) :
      l.foldl (fun h j => HBIterate (HBPartial j) (β j) h) (fun z => k * g (x + δ • z)) =
        fun z => (k * δ^(l.map β).sum) *
          l.foldl (fun h j => HBIterate (HBPartial j) (β j) h) g (x + δ • z) := by
    induction l generalizing g k with
    | nil => simp
    | cons j l ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [hb_iterate_affine, ih, pow_add, mul_assoc]
  unfold HBMultiDerivative HBOrder
  simpa only [List.map_ofFn, Function.comp_def, List.sum_ofFn] using h (List.ofFn fun j : Fin d => j) g k

lemma hb_pair_affine {d m : ℕ} {q : HBPoly d} (hq : HBNormalizedHomogeneous m q)
    (g : HBPoint d → ℝ) (x z : HBPoint d) (δ : ℝ) :
    HBPair q (fun v => g (x + δ • v)) z =
      δ^HBDegree q * HBPair q g (x + δ • z) := by
  unfold HBPair Finsupp.sum
  have he := hb_multi_affine g x δ 1
  simp only [one_mul] at he
  simp_rw [he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β hb
  rw [hq.2.1 β (Finsupp.mem_support_iff.mp hb)]
  ring

lemma hb_poly_affine {d m : ℕ} (p : HBPoly d) (hp : HBDegreeLE m p)
    (x : HBPoint d) (δ : ℝ) :
    ∃ q : HBPoly d, HBDegreeLE m q ∧
      HBEval q = fun z => HBEval p (x + δ • z) := by
  obtain ⟨c, hc⟩ := hb_centered_sum_repr x p hp
  let a : HBDegreeIndex d m → ℝ := fun β => c β * δ^HBOrder β.val
  refine ⟨hb_coeff_poly a, hb_coeff_poly_degree a, ?_⟩
  funext z
  rw [hb_eval_coeff_poly, hc, hb_centered_sum_eval]
  apply Finset.sum_congr rfl
  intro β _
  dsimp only [a, HBOrder]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]

lemma hb_param_partial_smooth {d : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set (P × HBPoint d)} (hU : IsOpen U)
    {F : P × HBPoint d → ℝ} (hf : ∀ k : ℕ, ContDiffOn ℝ k F U) (j : Fin d) :
    ∀ k : ℕ, ContDiffOn ℝ k (fun a : P × HBPoint d => HBPartial j (fun z => F (a.1,z)) a.2) U := by
  intro k
  let e : P × HBPoint d := (0, fun l => if l = j then 1 else 0)
  have hs : ContDiffOn ℝ k (fun a => fderiv ℝ F a e) U := by
    intro a ha
    have hh := (hf (k+1)).contDiffAt (hU.mem_nhds ha)
    exact ((hh.fderiv_right (m := k) (by exact_mod_cast Nat.le_refl (k+1))).clm_apply
      contDiffAt_const).contDiffWithinAt
  refine hs.congr ?_
  intro a ha
  unfold HBPartial
  have he (t : ℝ) : (a.1, fun l => a.2 l + if l = j then t else 0) = a + t • e := by
    apply Prod.ext
    · simp [e]
    · funext l
      by_cases h : l = j <;> simp [e,h]
  simp_rw [he]
  have hl : HasDerivAt (fun t : ℝ => a + t • e) e 0 := by
    have h := (hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id (0 : ℝ)).smul_const e)
    rw [one_smul, zero_add] at h
    exact h
  have hF : HasFDerivAt F (fderiv ℝ F a) (a + (0 : ℝ) • e) := by
    simpa using (((hf 1).differentiableOn (by norm_num) a ha).differentiableAt
      (hU.mem_nhds ha)).hasFDerivAt
  exact (hF.comp_hasDerivAt 0 hl).deriv

lemma hb_param_multi_smooth {d : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set (P × HBPoint d)} (hU : IsOpen U)
    {F : P × HBPoint d → ℝ} (hf : ∀ k : ℕ, ContDiffOn ℝ k F U) (β : HBMultiIndex d) :
    ∀ k : ℕ, ContDiffOn ℝ k (fun a : P × HBPoint d =>
      HBMultiDerivative β (fun z => F (a.1,z)) a.2) U := by
  have hit (F : P × HBPoint d → ℝ) (hf : ∀ k : ℕ, ContDiffOn ℝ k F U)
      (j : Fin d) (n : ℕ) :
      ∀ k : ℕ, ContDiffOn ℝ k (fun a : P × HBPoint d =>
        HBIterate (HBPartial j) n (fun z => F (a.1,z)) a.2) U := by
    induction n with
    | zero => simpa [HBIterate] using hf
    | succ n ih => exact hb_param_partial_smooth hU ih j
  unfold HBMultiDerivative
  generalize List.ofFn (fun j : Fin d => j) = l
  induction l generalizing F with
  | nil => simpa using hf
  | cons j l ih =>
    exact ih (hit F hf j (β j))

noncomputable def hb_row_data {d : ℕ} {A : HBCompactData d}
    (y : HBCompactRow A → ℝ) : HBCompactValues A :=
  fun i s => y ⟨i,s⟩

noncomputable def hb_scaled_rhs_linear {d : ℕ} (m : ℕ) (ψ : ℝ → ℝ) (δ : ℝ)
    (A : HBCompactData d) (x : HBPoint d) :
    (HBCompactRow A → ℝ) →ₗ[ℝ] (HBScaledIndex m A → ℝ) where
  toFun y := hb_scaled_rhs m ψ δ A (hb_row_data y) x
  map_add' y z := by
    funext o
    cases o <;> simp [hb_scaled_rhs,hb_row_data,mul_add]
  map_smul' a y := by
    funext o
    cases o <;> simp [hb_scaled_rhs,hb_row_data] <;> ring

noncomputable def hb_scaled_solution_linear {d : ℕ} (m α : ℕ) (ψ : ℝ → ℝ) (δ : ℝ)
    (A : HBCompactData d) (x : HBPoint d) :
    (HBCompactRow A → ℝ) →ₗ[ℝ] (HBScaledIndex m A → ℝ) := by
  classical
  exact ((hb_scaled_system m α ψ δ A x).det)⁻¹ •
    ((hb_scaled_system m α ψ δ A x).cramer.comp (hb_scaled_rhs_linear m ψ δ A x))

lemma hb_scaled_solution_linear_apply {d : ℕ} (m α : ℕ) (ψ : ℝ → ℝ) (δ : ℝ)
    (A : HBCompactData d) (x : HBPoint d) (y : HBCompactRow A → ℝ) :
    hb_scaled_solution_linear m α ψ δ A x y =
      hb_scaled_solution m α ψ δ A (hb_row_data y) x := by
  simp [hb_scaled_solution_linear,hb_scaled_solution,hb_scaled_rhs_linear]

noncomputable def hb_scaled_approximant_linear {d : ℕ} (m α : ℕ) (ψ : ℝ → ℝ) (δ : ℝ)
    (A : HBCompactData d) : (HBCompactRow A → ℝ) →ₗ[ℝ] (HBPoint d → ℝ) :=
  LinearMap.pi fun x =>
    ∑ β : HBDegreeIndex d m, (∏ j, x j ^ β.val j) •
      ((LinearMap.proj (Sum.inr β)).comp (hb_scaled_solution_linear m α ψ δ A x))

lemma hb_scaled_approximant_linear_apply {d : ℕ} (m α : ℕ) (ψ : ℝ → ℝ) (δ : ℝ)
    (A : HBCompactData d) (y : HBCompactRow A → ℝ) :
    hb_scaled_approximant_linear m α ψ δ A y =
      hb_scaled_approximant m α ψ δ A (hb_row_data y) := by
  funext x
  simp only [hb_scaled_approximant_linear, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul,
    hb_scaled_solution_linear_apply, hb_scaled_approximant, hb_scaled_fit, hb_eval_coeff_poly]
  apply Finset.sum_congr rfl
  intro β _
  ring

noncomputable def hb_shape {d : ℕ} (m α : ℕ) (ψ : ℝ → ℝ) (δ : ℝ)
    (A : HBCompactData d) (o : HBCompactRow A) : HBPoint d → ℝ := by
  classical
  exact hb_scaled_approximant_linear m α ψ δ A (Pi.single o 1)

lemma hb_approximant_shape_sum {d : ℕ} (m α : ℕ) (ψ : ℝ → ℝ) (δ : ℝ)
    (A : HBCompactData d) (y : HBCompactValues A) :
    hb_scaled_approximant m α ψ δ A y =
      fun x => ∑ o : HBCompactRow A, y o.1 o.2 * hb_shape m α ψ δ A o x := by
  classical
  let Y : HBCompactRow A → ℝ := fun o => y o.1 o.2
  have hy : Y = ∑ o : HBCompactRow A, (Y o) • Pi.single o (1 : ℝ) := by
    funext o
    rw [Finset.sum_apply]
    simp [Pi.single_apply, mul_ite]
  have he : hb_row_data Y = y := rfl
  rw [← he, ← hb_scaled_approximant_linear_apply]
  calc
    _ = hb_scaled_approximant_linear m α ψ δ A (∑ o : HBCompactRow A, (Y o) • Pi.single o (1 : ℝ)) :=
      congrArg (hb_scaled_approximant_linear m α ψ δ A) hy
    _ = _ := by
      funext x
      simp only [hb_shape, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rfl

lemma hb_multi_smooth {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    {g : HBPoint d → ℝ} (hg : ∀ k : ℕ, ContDiffOn ℝ k g U) (β : HBMultiIndex d) :
    ∀ k : ℕ, ContDiffOn ℝ k (HBMultiDerivative β g) U := by
  unfold HBMultiDerivative
  generalize List.ofFn (fun j : Fin d => j) = l
  induction l generalizing g with
  | nil => exact hg
  | cons j l ih => exact ih (hb_iterate_smooth hU hg j (β j))

lemma hb_rho_zero {d : ℕ} {ψ : ℝ → ℝ} (hψ : HBBumpValid ψ)
    {δ : ℝ} (hδ : 0 < δ) (a x : HBPoint d) (h : δ ≤ HBEuclideanDistance x a) :
    HBCompactRho ψ δ a x = 0 := by
  apply hψ.2.2
  apply (le_div_iff₀ (by positivity : 0 < δ^2)).2
  nlinarith [hb_dist_nonneg x a]

lemma hb_shape_smooth {d m α : ℕ} {ψ : ℝ → ℝ} {δ : ℝ}
    {A : HBCompactData d} (hδ : 0 < δ) (hinj : Function.Injective A.nodes)
    (hdeg : ∀ i s, HBDegreeLE m (A.symbols i s))
    (ha : HBCompactWeightAssumptions m α ψ δ A)
    (o : HBCompactRow A) (k : ℕ) :
    ContDiffOn ℝ k (hb_shape m α ψ δ A o) A.Ω := by
  classical
  rw [hb_shape, hb_scaled_approximant_linear_apply]
  exact hb_scaled_approximant_smooth hδ hinj hdeg ha _ k

lemma hb_shape_zero {d m α : ℕ} {ψ : ℝ → ℝ} {δ : ℝ}
    {A : HBCompactData d} (o : HBCompactRow A) (x : HBPoint d)
    (hr : HBCompactRho ψ δ (A.nodes o.1) x = 0) :
    hb_shape m α ψ δ A o x = 0 := by
  classical
  have h : hb_scaled_rhs m ψ δ A (hb_row_data (Pi.single o 1)) x = 0 := by
    funext k
    cases k with
    | inr β => rfl
    | inl p =>
      by_cases hp : p = o
      · subst p
        simp [hb_scaled_rhs,hb_scaled_rho,hb_row_data,hr]
      · simp [hb_scaled_rhs,hb_row_data,Pi.single_apply,hp]
  rw [hb_shape,hb_scaled_approximant_linear_apply,hb_scaled_approximant,hb_scaled_fit]
  have he : hb_scaled_solution m α ψ δ A (hb_row_data (Pi.single o 1)) x = 0 := by
    rw [hb_scaled_solution,h,map_zero,smul_zero]
  simp [he,hb_eval_coeff_poly]

lemma hb_shape_derivative_zero {d m α : ℕ} {ψ : ℝ → ℝ} {δ : ℝ}
    {A : HBCompactData d} (hψ : HBBumpValid ψ) (hΩ : IsOpen A.Ω)
    (hδ : 0 < δ) (hinj : Function.Injective A.nodes)
    (hdeg : ∀ i s, HBDegreeLE m (A.symbols i s))
    (ha : HBCompactWeightAssumptions m α ψ δ A)
    (o : HBCompactRow A) (β : HBMultiIndex d) {x : HBPoint d} (hx : x ∈ A.Ω)
    (hr : δ ≤ HBEuclideanDistance x (A.nodes o.1)) :
    HBMultiDerivative β (hb_shape m α ψ δ A o) x = 0 := by
  let a := A.nodes o.1
  let U : Set (HBPoint d) := A.Ω ∩ {z | δ < HBEuclideanDistance z a}
  have hU : IsOpen U := hΩ.inter (isOpen_lt continuous_const (hb_dist_continuous a))
  have he : Set.EqOn (hb_shape m α ψ δ A o) (0 : HBPoint d → ℝ) U :=
    fun z hz => hb_shape_zero o z (hb_rho_zero hψ hδ a z hz.2.le)
  have hm := hb_multi_congr hU he β
  rw [hb_multi_zero] at hm
  have hcont := (hb_multi_smooth hΩ (hb_shape_smooth hδ hinj hdeg ha o) β 0).continuousOn
  have hsub : U ⊆ A.Ω := Set.inter_subset_left
  have hcl : x ∈ closure U := by
    let F : ℝ → HBPoint d := fun t => a + (1+t) • (x-a)
    have hF : Continuous F := by dsimp [F]; fun_prop
    have hF0 : F 0 = x := by simp [F, add_sub_cancel]
    have ht : Filter.Tendsto F (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds x) := by
      rw [← hF0]
      exact hF.continuousAt.continuousWithinAt.tendsto
    apply mem_closure_of_tendsto ht
    have h1 := ht.eventually (hΩ.mem_nhds hx)
    filter_upwards [h1, self_mem_nhdsWithin] with t htΩ htpos
    refine ⟨htΩ, ?_⟩
    change 0 < t at htpos
    change δ < HBEuclideanDistance (F t) a
    rw [show HBEuclideanDistance (F t) a =
      |1+t| * HBEuclideanDistance (x-a) 0 from hb_dist_affine a (x-a) (1+t),
      abs_of_pos (by linarith)]
    have hh : HBEuclideanDistance (x-a) 0 = HBEuclideanDistance x a := by
      simp [HBEuclideanDistance,Pi.sub_apply]
    rw [hh]
    nlinarith only [hr, hδ, htpos, mul_pos htpos (lt_of_lt_of_le hδ hr)]
  have hsub' : U ⊆ A.Ω ∩ closure U := fun z hz => ⟨hsub hz, subset_closure hz⟩
  exact hm.of_subset_closure (hcont.mono Set.inter_subset_left) continuousOn_const hsub'
    Set.inter_subset_right ⟨hx,hcl⟩

lemma hb_multi_eval_smooth {d : ℕ} (p : HBPoly d) (β : HBMultiIndex d) (k : ℕ) :
    ContDiff ℝ k (HBMultiDerivative β (HBEval p)) := by
  have h (n : ℕ) : ContDiffOn ℝ n (HBEval p) Set.univ := by
    unfold HBEval Finsupp.sum
    apply ContDiffOn.sum
    intro γ _
    apply contDiffOn_const.mul
    apply contDiffOn_prod
    intro j _
    exact ((contDiff_apply ℝ (fun _ : Fin d => ℝ) j).pow _).contDiffOn
  exact contDiffOn_univ.mp (hb_multi_smooth isOpen_univ h β k)

lemma hb_pair_coeff_poly {d m : ℕ} (c : HBDegreeIndex d m → ℝ)
    (g : HBPoint d → ℝ) (x : HBPoint d) :
    HBPair (hb_coeff_poly c) g x =
      ∑ β : HBDegreeIndex d m, c β * HBMultiDerivative β.val g x := by
  rw [← hb_pair_linear_apply, hb_coeff_poly, map_sum]
  simp [hb_pair_linear,Finsupp.linearCombination_single,smul_eq_mul]

abbrev HBConfig (d m K : ℕ) (n : Fin K → ℕ) :=
  (Fin K → HBPoint d) × ((i : Fin K) → Fin (n i) → HBDegreeIndex d m → ℝ)

noncomputable abbrev hb_config_data {d m K : ℕ} {n : Fin K → ℕ} (a : HBConfig d m K n) :
    HBCompactData d where
  K := K
  n := n
  Ω := {0}
  nodes := a.1
  symbols := fun i s => hb_coeff_poly (a.2 i s)

lemma hb_config_obs_smooth {d m K : ℕ} {n : Fin K → ℕ} (i : Fin K) (s : Fin (n i))
    (p : HBPoly d) (k : ℕ) :
    ContDiff ℝ k (fun a : HBConfig d m K n =>
      HBPair ((hb_config_data a).symbols i s) (HBEval p) (a.1 i)) := by
  change ContDiff ℝ k (fun a : HBConfig d m K n => HBPair (hb_coeff_poly (a.2 i s)) (HBEval p) (a.1 i))
  simp_rw [hb_pair_coeff_poly]
  apply ContDiff.sum
  intro β _
  apply ContDiff.mul
  · fun_prop
  · exact (hb_multi_eval_smooth p β.val k).comp (by fun_prop)

lemma hb_config_dist_smooth {d m K : ℕ} {n : Fin K → ℕ} (i : Fin K) (k : ℕ) :
    ContDiff ℝ k (fun b : HBConfig d m K n × HBPoint d =>
      (HBEuclideanDistance b.2 (b.1.1 i))^2) := by
  simp_rw [hb_sqdist]
  apply ContDiff.sum
  intro j _
  fun_prop

lemma hb_config_rho_smooth {d m K : ℕ} {n : Fin K → ℕ} {ψ : ℝ → ℝ}
    (hψ : HBBumpValid ψ) (i : Fin K) (k : ℕ) :
    ContDiff ℝ k (fun b : HBConfig d m K n × HBPoint d =>
      HBCompactRho ψ 1 (b.1.1 i) b.2) := by
  apply contDiffOn_univ.mp
  unfold HBCompactRho
  simp only [one_pow,div_one]
  exact (hψ.1 k).comp (hb_config_dist_smooth i k).contDiffOn
    (fun _ _ => sq_nonneg _)

lemma hb_config_system_smooth {d m K α : ℕ} {n : Fin K → ℕ} {ψ : ℝ → ℝ}
    (hψ : HBBumpValid ψ) (heven : α % 2 = 0)
    (r s : ((i : Fin K) × Fin (n i)) ⊕ HBDegreeIndex d m) (k : ℕ) :
    ContDiff ℝ k (fun b : HBConfig d m K n × HBPoint d =>
      hb_scaled_system m α ψ 1 (hb_config_data b.1) b.2 r s) := by
  classical
  have hB (o : (i : Fin K) × Fin (n i)) (β : HBDegreeIndex d m) :
      ContDiff ℝ k (fun b : HBConfig d m K n × HBPoint d =>
        hb_scaled_matrix m (hb_config_data b.1) 1 o β) := by
    simp only [hb_scaled_matrix, hb_scaled_obs_apply, one_pow, one_mul]
    exact (hb_config_obs_smooth (m := m) o.1 o.2 (Finsupp.single β.val 1) k).comp contDiff_fst
  rcases r with r | r <;> rcases s with s | s
  · by_cases h : r = s
    · subst s
      change ContDiff ℝ k (fun b : HBConfig d m K n × HBPoint d =>
        hb_scaled_system m α ψ 1 (hb_config_data b.1) b.2 (Sum.inl r) (Sum.inl r))
      simp only [hb_scaled_system,Matrix.fromBlocks_apply₁₁,Matrix.diagonal_apply_eq]
      unfold hb_scaled_t
      have he : α = 2 * (α / 2) := by omega
      rw [he]
      simp_rw [pow_mul]
      exact (hb_config_dist_smooth _ k).pow _
    · simp only [hb_scaled_system,Matrix.fromBlocks_apply₁₁,Matrix.diagonal_apply, if_neg h]
      exact contDiff_const
  · unfold hb_scaled_system
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.diagonal_mul]
    exact (hb_config_rho_smooth hψ _ k).mul (hB _ _)
  · unfold hb_scaled_system
    simp only [Matrix.fromBlocks_apply₂₁,Matrix.transpose_apply]
    exact hB _ _
  · exact contDiff_const

lemma hb_det_smooth_general {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {ι : Type} [Fintype ι] [DecidableEq ι] {U : Set A} (F : A → Matrix ι ι ℝ) (n : ℕ)
    (hF : ∀ r s, ContDiffOn ℝ n (fun x => F x r s) U) :
    ContDiffOn ℝ n (fun x => (F x).det) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  apply contDiffOn_const.mul
  exact contDiffOn_prod (fun j _ => hF (σ j) j)


lemma hb_config_det_smooth {d m K α : ℕ} {n : Fin K → ℕ} {ψ : ℝ → ℝ}
    (hψ : HBBumpValid ψ) (heven : α % 2 = 0) (k : ℕ) :
    ContDiff ℝ k (fun b : HBConfig d m K n × HBPoint d =>
      (hb_scaled_system m α ψ 1 (hb_config_data b.1) b.2).det) := by
  classical
  apply contDiffOn_univ.mp
  let M : HBConfig d m K n × HBPoint d →
      Matrix (((i : Fin K) × Fin (n i)) ⊕ HBDegreeIndex d m)
        (((i : Fin K) × Fin (n i)) ⊕ HBDegreeIndex d m) ℝ :=
    fun b => hb_scaled_system m α ψ 1 (hb_config_data b.1) b.2
  exact hb_det_smooth_general M k (fun r s => (hb_config_system_smooth hψ heven r s k).contDiffOn)

lemma hb_closed_ball_compact (d : ℕ) :
    IsCompact {z : HBPoint d | HBEuclideanDistance z 0 ≤ 1} := by
  have he : {z : HBPoint d | HBEuclideanDistance z 0 ≤ 1} =
      WithLp.ofLp '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.toLp 2 x, ?_, rfl⟩
      change dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) 0 ≤ 1
      simpa using (hb_euclidean_dist_eq x 0).le.trans hx
    · rintro ⟨z,hz,rfl⟩
      change HBEuclideanDistance (WithLp.ofLp z) 0 ≤ 1
      rw [← hb_euclidean_dist_eq]
      simpa using hz
  rw [he]
  exact (isCompact_closedBall _ _).image (PiLp.continuous_ofLp _ _)

lemma hb_pattern_coeff_compact {d m : ℕ} {Q : HBTuplePatterns d}
    (hQ : HBCompactPatterns m Q) (n : ℕ) :
    IsCompact ((fun t : Fin n → HBPoly d => fun s (β : HBDegreeIndex d m) => t s β.val) '' Q n) := by
  let f : (Fin n → (Fin d → Fin (m+1)) → ℝ) → (Fin n → HBDegreeIndex d m → ℝ) :=
    fun a s β => a s (fun j => ⟨β.val j, Nat.lt_succ_of_le ((hb_order_coord β.val j).trans β.property)⟩)
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have he : (fun t : Fin n → HBPoly d => fun s (β : HBDegreeIndex d m) => t s β.val) =
      f ∘ (fun t : Fin n → HBPoly d => fun s (b : Fin d → Fin (m+1)) => t s (fun j => (b j).val)) := rfl
  rw [he,Set.image_comp]
  exact (hQ.2 n).image hf

def hb_config_patterns {d m K : ℕ} {n : Fin K → ℕ} (Q : HBTuplePatterns d)
    (a : HBConfig d m K n) : Prop :=
  ∀ i, a.2 i ∈ ((fun t : Fin (n i) → HBPoly d => fun s (β : HBDegreeIndex d m) =>
    t s β.val) '' Q (n i))

def hb_config_norming {d m K : ℕ} {n : Fin K → ℕ}
    (c₀ C_N : ℝ) (a : HBConfig d m K n) : Prop :=
  ∀ (p : HBPoly d), HBDegreeLE m p →
    ∃ o : (i : Fin K) × Fin (n i),
      HBEuclideanDistance (a.1 o.1) 0 ≤ c₀ ∧
      ∀ z : HBPoint d, HBEuclideanDistance z 0 ≤ 1 →
        |HBEval p z| ≤ C_N * |HBPair ((hb_config_data a).symbols o.1 o.2)
          (HBEval p) (a.1 o.1)|

def hb_config_set {d m K : ℕ} {n : Fin K → ℕ}
    (Q : HBTuplePatterns d) (θ c₀ C_N : ℝ) : Set (HBConfig d m K n) :=
  {a | (∀ i, HBEuclideanDistance (a.1 i) 0 ≤ 1) ∧
       hb_config_patterns Q a ∧
       (∀ i j, i ≠ j → θ ≤ HBEuclideanDistance (a.1 i) (a.1 j)) ∧
       hb_config_norming c₀ C_N a}

lemma hb_config_compact {d m K : ℕ} {n : Fin K → ℕ} {Q : HBTuplePatterns d}
    (hQ : HBCompactPatterns m Q) (θ c₀ C_N : ℝ) :
    IsCompact (hb_config_set (m := m) (n := n) Q θ c₀ C_N) := by
  let P : Set (Fin K → HBPoint d) := Set.pi Set.univ fun _ => {z | HBEuclideanDistance z 0 ≤ 1}
  let T : Set ((i : Fin K) → Fin (n i) → HBDegreeIndex d m → ℝ) :=
    Set.pi Set.univ fun i => (fun t : Fin (n i) → HBPoly d => fun s (β : HBDegreeIndex d m) =>
      t s β.val) '' Q (n i)
  let S : Set (HBConfig d m K n) :=
    {a | ∀ i j, i ≠ j → θ ≤ HBEuclideanDistance (a.1 i) (a.1 j)}
  let N : Set (HBConfig d m K n) := {a | hb_config_norming c₀ C_N a}
  have hP : IsCompact P := isCompact_univ_pi fun _ => hb_closed_ball_compact d
  have hT : IsCompact T := isCompact_univ_pi fun i => hb_pattern_coeff_compact hQ (n i)
  have hS : IsClosed S := by
    dsimp [S]
    simp_rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    apply isClosed_iInter
    intro hij
    apply isClosed_le continuous_const
    unfold HBEuclideanDistance
    fun_prop
  have hN : IsClosed N := by
    dsimp [N,hb_config_norming]
    simp_rw [Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_and]
    apply isClosed_iInter
    intro p
    apply isClosed_iInter
    intro hp
    apply isClosed_iUnion_of_finite
    intro o
    apply IsClosed.inter
    · exact isClosed_le ((hb_dist_continuous 0).comp (by fun_prop)) continuous_const
    · simp_rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro z
      apply isClosed_iInter
      intro hz
      exact isClosed_le continuous_const
        (continuous_const.mul ((hb_config_obs_smooth (m := m) o.1 o.2 p 0).continuous.abs))
  have he : hb_config_set (m := m) (n := n) Q θ c₀ C_N = (P ×ˢ T) ∩ (S ∩ N) := by
    ext a
    simp [hb_config_set,P,T,S,N,hb_config_patterns]
    tauto
  rw [he]
  exact (hP.prod hT).inter_right (hS.inter hN)

lemma hb_config_symbols {d m K : ℕ} {n : Fin K → ℕ} {Q : HBTuplePatterns d}
    (hQ : HBCompactPatterns m Q) {a : HBConfig d m K n}
    (ha : hb_config_patterns Q a) (i : Fin K) :
    (hb_config_data a).symbols i ∈ Q (n i) := by
  obtain ⟨t, ht, he⟩ := ha i
  have hdeg := (hQ.1 _ _ ht).2
  have hh : (hb_config_data a).symbols i = t := by
    funext s
    change hb_coeff_poly (a.2 i s) = t s
    rw [← he]
    exact hb_coeff_poly_of_degree _ (hdeg s)
  rwa [hh]

lemma hb_config_det_ne_zero {d m K α : ℕ} {n : Fin K → ℕ} {ψ : ℝ → ℝ}
    {Q : HBTuplePatterns d} {θ c₀ C_N : ℝ}
    (hα : 0 < α) (heven : α % 2 = 0) (hψ : HBBumpValid ψ) (hθ : 0 < θ)
    (hc : c₀ < 1) (hQ : HBCompactPatterns m Q)
    (a : HBConfig d m K n) (ha : a ∈ hb_config_set Q θ c₀ C_N) :
    (hb_scaled_system m α ψ 1 (hb_config_data a) 0).det ≠ 0 := by
  have hpat := ha.2.1
  let A := hb_config_data a
  have hi : Function.Injective A.nodes := by
    intro i j he
    by_contra hn
    have hh := ha.2.2.1 i j hn
    change a.1 i = a.1 j at he
    rw [he,hb_dist_self] at hh
    linarith
  have hind (i : Fin A.K) : LinearIndependent ℝ (A.symbols i) :=
    (hQ.1 _ _ (hb_config_symbols hQ hpat i)).1
  have hdeg (i : Fin A.K) (s : Fin (A.n i)) : HBDegreeLE m (A.symbols i s) :=
    hb_coeff_poly_degree _
  have hw : HBCompactWeightAssumptions m α ψ 1 A := by
    refine ⟨⟨hα,heven,fun i => ⟨fun k => (hb_rho_smooth hψ 1 _ k).contDiffOn,
      fun x _ => hb_rho_nonneg hψ 1 _ x,
      hb_rho_pos hψ zero_lt_one _ _ (by simp [hb_dist_self])⟩⟩, hind, ?_⟩
    intro x hx p hp hp0
    have hx0 : x = 0 := hx
    subst x
    obtain ⟨o, ho, hz⟩ := ha.2.2.2 p hp
    have hr : 0 < HBCompactRho ψ 1 (A.nodes o.1) 0 := by
      apply hb_rho_pos hψ zero_lt_one
      rw [hb_dist_symm]
      exact ho.trans_lt hc
    have hval := hp0 o.1 hr o.2
    apply hb_poly_zero_of_ball hp 0 zero_lt_one
    intro z hz'
    have hh := hz z hz'.le
    rw [hval,abs_zero,mul_zero] at hh
    exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
  exact hb_scaled_system_det_ne_zero zero_lt_one hi hdeg hw (Set.mem_singleton 0)

def hb_config_invertible {d m K α : ℕ} {n : Fin K → ℕ} (ψ : ℝ → ℝ) :
    Set (HBConfig d m K n × HBPoint d) :=
  {b | (hb_scaled_system m α ψ 1 (hb_config_data b.1) b.2).det ≠ 0}

lemma hb_config_invertible_open {d m K α : ℕ} {n : Fin K → ℕ} {ψ : ℝ → ℝ}
    (hψ : HBBumpValid ψ) (heven : α % 2 = 0) :
    IsOpen (hb_config_invertible (d := d) (m := m) (n := n) (α := α) ψ) :=
  isOpen_ne_fun (hb_config_det_smooth (d := d) (m := m) (n := n) (α := α) hψ heven 0).continuous continuous_const

lemma hb_config_shape_smooth {d m K α : ℕ} {n : Fin K → ℕ} {ψ : ℝ → ℝ}
    (hψ : HBBumpValid ψ) (heven : α % 2 = 0)
    (o : (i : Fin K) × Fin (n i)) (k : ℕ) :
    ContDiffOn ℝ k (fun b : HBConfig d m K n × HBPoint d =>
      hb_shape m α ψ 1 (hb_config_data b.1) o b.2)
      (hb_config_invertible (α := α) ψ) := by
  classical
  let U := hb_config_invertible (d := d) (m := m) (n := n) (α := α) ψ
  have hsol (j : ((i : Fin K) × Fin (n i)) ⊕ HBDegreeIndex d m) :
      ContDiffOn ℝ k (fun b : HBConfig d m K n × HBPoint d =>
        hb_scaled_solution m α ψ 1 (hb_config_data b.1) (hb_row_data (Pi.single o 1)) b.2 j) U := by
    have hdet : ContDiffOn ℝ k (fun b : HBConfig d m K n × HBPoint d =>
      (hb_scaled_system m α ψ 1 (hb_config_data b.1) b.2).det⁻¹) U :=
      (hb_config_det_smooth hψ heven k).contDiffOn.inv (fun _ h => h)
    have hnum : ContDiffOn ℝ k (fun b : HBConfig d m K n × HBPoint d =>
        ((hb_scaled_system m α ψ 1 (hb_config_data b.1) b.2).updateCol j
          (hb_scaled_rhs m ψ 1 (hb_config_data b.1) (hb_row_data (Pi.single o 1)) b.2)).det) U := by
      let M : HBConfig d m K n × HBPoint d →
          Matrix (((i : Fin K) × Fin (n i)) ⊕ HBDegreeIndex d m)
            (((i : Fin K) × Fin (n i)) ⊕ HBDegreeIndex d m) ℝ :=
        fun b => (hb_scaled_system m α ψ 1 (hb_config_data b.1) b.2).updateCol j
          (hb_scaled_rhs m ψ 1 (hb_config_data b.1) (hb_row_data (Pi.single o 1)) b.2)
      apply hb_det_smooth_general M
      intro r l
      dsimp only [M]
      by_cases h : l = j
      · subst l
        simp only [Matrix.updateCol_apply,if_pos rfl]
        cases r with
        | inl p =>
          simp only [hb_scaled_rhs,Sum.elim_inl,hb_row_data,one_pow,one_mul]
          exact (hb_config_rho_smooth (d := d) (m := m) (n := n) hψ p.1 k).contDiffOn.mul
            (contDiffOn_const (c := (Pi.single o 1 : ((i : Fin K) × Fin (n i)) → ℝ) p))
        | inr β => exact contDiffOn_const
      · simp only [Matrix.updateCol_apply,h,if_false]
        exact (hb_config_system_smooth hψ heven r l k).contDiffOn
    simpa only [hb_scaled_solution,Pi.smul_apply,smul_eq_mul,Matrix.cramer_apply] using hdet.mul hnum
  simp_rw [hb_shape,hb_scaled_approximant_linear_apply,hb_scaled_approximant,hb_scaled_fit,
    hb_eval_coeff_poly]
  apply ContDiffOn.sum
  intro β _
  apply (hsol (Sum.inr β)).mul
  apply contDiffOn_prod
  intro j _
  fun_prop

lemma hb_config_shape_derivative_continuous {d m K α : ℕ} {n : Fin K → ℕ} {ψ : ℝ → ℝ}
    (hψ : HBBumpValid ψ) (heven : α % 2 = 0)
    (o : (i : Fin K) × Fin (n i)) (β : HBMultiIndex d) :
    ContinuousOn (fun b : HBConfig d m K n × HBPoint d =>
      HBMultiDerivative β (hb_shape m α ψ 1 (hb_config_data b.1) o) b.2)
      (hb_config_invertible (α := α) ψ) := by
  let F : HBConfig d m K n × HBPoint d → ℝ :=
    fun b => hb_shape m α ψ 1 (hb_config_data b.1) o b.2
  have hU := hb_config_invertible_open (d := d) (m := m) (n := n) (α := α) hψ heven
  have hF : ∀ k : ℕ, ContDiffOn ℝ k F (hb_config_invertible (α := α) ψ) :=
    hb_config_shape_smooth (d := d) (m := m) (n := n) (α := α) hψ heven o
  exact (hb_param_multi_smooth (F := F) hU hF β 0).continuousOn

lemma hb_config_shape_bound {d m K α : ℕ} {n : Fin K → ℕ} {ψ : ℝ → ℝ}
    {Q : HBTuplePatterns d} {θ c₀ C_N : ℝ}
    (hα : 0 < α) (heven : α % 2 = 0) (hψ : HBBumpValid ψ) (hθ : 0 < θ)
    (hc : c₀ < 1) (hQ : HBCompactPatterns m Q) (β : HBMultiIndex d) :
    ∃ C : ℝ, ∀ a : HBConfig d m K n, a ∈ hb_config_set Q θ c₀ C_N →
      (∑ o : (i : Fin K) × Fin (n i),
        |HBMultiDerivative β (hb_shape m α ψ 1 (hb_config_data a) o) 0|) ≤ C := by
  let S := hb_config_set (m := m) (n := n) Q θ c₀ C_N
  let U := hb_config_invertible (d := d) (m := m) (n := n) (α := α) ψ
  let T : Set (HBConfig d m K n × HBPoint d) := S ×ˢ {0}
  have hsub : T ⊆ U := by
    rintro ⟨a,z⟩ ⟨ha,hz⟩
    have hz' : z = 0 := hz
    subst z
    exact hb_config_det_ne_zero hα heven hψ hθ hc hQ a ha
  let F : HBConfig d m K n × HBPoint d → ℝ := fun b =>
    ∑ o : (i : Fin K) × Fin (n i),
      |HBMultiDerivative β (hb_shape m α ψ 1 (hb_config_data b.1) o) b.2|
  have hf : ContinuousOn F U := by
    apply continuousOn_finsetSum _
    intro o _
    exact (hb_config_shape_derivative_continuous (d := d) (m := m) (n := n) (α := α)
      hψ heven o β).abs
  have hT : IsCompact T := (hb_config_compact (n := n) hQ θ c₀ C_N).prod isCompact_singleton
  obtain ⟨C,hC⟩ := hT.bddAbove_image (hf.mono hsub)
  refine ⟨C,fun a ha => ?_⟩
  exact hC ⟨(a,0),⟨ha,rfl⟩,rfl⟩

lemma hb_partial_smooth_fin {d k : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    {g : HBPoint d → ℝ} (hg : ContDiffOn ℝ (k+1 : ℕ) g U) (j : Fin d) :
    ContDiffOn ℝ k (HBPartial j g) U := by
  let e : HBPoint d := fun l => if l = j then 1 else 0
  have h1 : ContDiffOn ℝ k (fun x => fderiv ℝ g x e) U := by
    intro x hx
    have hs := hg.contDiffAt (hU.mem_nhds hx)
    exact ((hs.fderiv_right (m := k) (by exact_mod_cast Nat.le_refl (k+1))).clm_apply
      contDiffAt_const).contDiffWithinAt
  refine h1.congr ?_
  intro x hx
  exact hb_partial_fderiv _ _ _ ((hg.differentiableOn (by positivity) x hx).differentiableAt
    (hU.mem_nhds hx))

lemma hb_partial_comm_fin {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    {g : HBPoint d → ℝ} (hg : ContDiffOn ℝ 2 g U) (i j : Fin d) :
    Set.EqOn (HBPartial i (HBPartial j g)) (HBPartial j (HBPartial i g)) U := by
  let e (j : Fin d) : HBPoint d := fun l => if l = j then 1 else 0
  have hs (x : HBPoint d) (hx : x ∈ U) :
      ContDiffAt ℝ 2 g x := hg.contDiffAt (hU.mem_nhds hx)
  have hEq (j : Fin d) :
      Set.EqOn (HBPartial j g) (fun x => fderiv ℝ g x (e j)) U := by
    intro x hx
    exact hb_partial_fderiv _ _ _ ((hs x hx).differentiableAt (by norm_num))
  have hpart (i j : Fin d) (x : HBPoint d) (hx : x ∈ U) :
      HBPartial i (HBPartial j g) x = fderiv ℝ (fderiv ℝ g) x (e i) (e j) := by
    rw [hb_partial_congr hU (hEq j) i hx]
    have hfd : DifferentiableAt ℝ (fderiv ℝ g) x :=
      ((hs x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hdiff : DifferentiableAt ℝ (fun x => fderiv ℝ g x (e j)) x :=
      hfd.clm_apply (differentiableAt_const _)
    rw [hb_partial_fderiv _ _ _ hdiff, fderiv_clm_apply hfd (differentiableAt_const _)]
    simp [e]
  intro x hx
  rw [hpart i j x hx,hpart j i x hx]
  exact (hs x hx).isSymmSndFDerivAt (by simp) (e i) (e j)

noncomputable def hb_word {d : ℕ} (l : List (Fin d)) (g : HBPoint d → ℝ) : HBPoint d → ℝ :=
  l.foldl (fun f j => HBPartial j f) g

lemma hb_word_congr_fin {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    {g h : HBPoint d → ℝ} (he : Set.EqOn g h U) (l : List (Fin d)) :
    Set.EqOn (hb_word l g) (hb_word l h) U := by
  induction l generalizing g h with
  | nil => exact he
  | cons j l ih => exact ih (hb_partial_congr hU he j)

lemma hb_word_smooth_fin {d k : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    {g : HBPoint d → ℝ} (l : List (Fin d))
    (hg : ContDiffOn ℝ (k+l.length : ℕ) g U) :
    ContDiffOn ℝ k (hb_word l g) U := by
  induction l generalizing g with
  | nil => simpa [hb_word] using hg
  | cons j l ih =>
    exact ih (hb_partial_smooth_fin hU (by simpa [Nat.add_assoc] using hg) j)

lemma hb_word_perm_fin {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    {g : HBPoint d → ℝ} {l l' : List (Fin d)} (h : l.Perm l')
    (hg : ContDiffOn ℝ (l.length : ℕ) g U) :
    Set.EqOn (hb_word l g) (hb_word l' g) U := by
  induction h generalizing g with
  | nil => exact fun _ _ => rfl
  | cons j h ih =>
    exact ih (hb_partial_smooth_fin hU hg j)
  | swap i j l =>
    change Set.EqOn (hb_word l (HBPartial i (HBPartial j g)))
      (hb_word l (HBPartial j (HBPartial i g))) U
    apply hb_word_congr_fin hU _ l
    apply hb_partial_comm_fin hU
    exact hg.of_le (by norm_cast; simp only [List.length_cons]; omega)
  | trans h₁ h₂ ih₁ ih₂ =>
    exact (ih₁ hg).trans (ih₂ (by simpa only [← h₁.length_eq] using hg))

def hb_index_word {d : ℕ} (β : HBMultiIndex d) : List (Fin d) :=
  (List.ofFn (fun j : Fin d => j)).flatMap (fun j => List.replicate (β j) j)

lemma hb_multi_eq_word {d : ℕ} (β : HBMultiIndex d) (g : HBPoint d → ℝ) :
    HBMultiDerivative β g = hb_word (hb_index_word β) g := by
  have hrep (j : Fin d) (n : ℕ) (g : HBPoint d → ℝ) :
      hb_word (List.replicate n j) g = HBIterate (HBPartial j) n g := by
    induction n generalizing g with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ', hb_word, List.foldl_append]
      change HBPartial j (hb_word (List.replicate n j) g) = _
      rw [ih, HBIterate]
  unfold HBMultiDerivative hb_index_word
  generalize List.ofFn (fun j : Fin d => j) = l
  induction l generalizing g with
  | nil => rfl
  | cons j l ih =>
    simp only [List.flatMap_cons,List.foldl_cons]
    unfold hb_word
    rw [List.foldl_append]
    change _ = hb_word (l.flatMap fun j => List.replicate (β j) j) (hb_word (List.replicate (β j) j) g)
    rw [hrep]
    exact ih _

lemma hb_index_word_count {d : ℕ} (β : HBMultiIndex d) (j : Fin d) :
    (hb_index_word β).count j = β j := by
  have h (l : List (Fin d)) (hn : l.Nodup) :
      (l.flatMap (fun i => List.replicate (β i) i)).count j = if j ∈ l then β j else 0 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.flatMap_cons,List.count_append,ih (List.nodup_cons.mp hn).2]
      by_cases hij : i = j
      · subst i
        simp [(List.nodup_cons.mp hn).1]
      · simp [List.count_replicate,hij,Ne.symm hij]
  simp [hb_index_word,h _ (List.nodup_ofFn_ofInjective (fun _ _ h => h))]

lemma hb_count_order {d : ℕ} (l : List (Fin d)) :
    HBOrder (fun i => l.count i) = l.length := by
  unfold HBOrder
  rw [← List.sum_toFinset_count_eq_length l]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  exact List.count_eq_zero_of_not_mem (by simpa using hi)

lemma hb_index_word_length {d : ℕ} (β : HBMultiIndex d) :
    (hb_index_word β).length = HBOrder β := by
  rw [← hb_count_order (hb_index_word β)]
  simp_rw [hb_index_word_count]

lemma hb_word_to_multi {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (l : List (Fin d)) {g : HBPoint d → ℝ} (hg : ContDiffOn ℝ (l.length : ℕ) g U) :
    Set.EqOn (hb_word l g) (HBMultiDerivative (fun i => l.count i) g) U := by
  rw [hb_multi_eq_word]
  apply hb_word_perm_fin hU _ hg
  exact List.perm_iff_count.mpr (fun i => by rw [hb_index_word_count])

lemma hb_dist_affine_both {d : ℕ} (x z w : HBPoint d) (δ : ℝ) :
    HBEuclideanDistance (x + δ • z) (x + δ • w) =
      |δ| * HBEuclideanDistance z w := by
  unfold HBEuclideanDistance
  have he : (∑ j, ((x + δ • z) j - (x + δ • w) j)^2) =
      δ^2 * ∑ j, (z j - w j)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

lemma hb_affine_inverse {d : ℕ} (x z : HBPoint d) {δ : ℝ} (hδ : δ ≠ 0) :
    x + δ • (δ⁻¹ • (z-x)) = z := by
  rw [smul_smul,mul_inv_cancel₀ hδ,one_smul,add_sub_cancel]

lemma hb_affine_inverse' {d : ℕ} (x z : HBPoint d) {δ : ℝ} (hδ : δ ≠ 0) :
    δ⁻¹ • ((x + δ • z)-x) = z := by
  rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hδ,one_smul]

lemma hb_poly_affine_surj {d m : ℕ} (q : HBPoly d) (hq : HBDegreeLE m q)
    (x : HBPoint d) {δ : ℝ} (hδ : δ ≠ 0) :
    ∃ p : HBPoly d, HBDegreeLE m p ∧ HBEval q = fun z => HBEval p (x + δ • z) := by
  obtain ⟨p,hp,he⟩ := hb_poly_affine q hq (-(δ⁻¹ • x)) δ⁻¹
  refine ⟨p,hp,?_⟩
  funext z
  rw [he]
  dsimp only
  rw [smul_add, smul_smul, inv_mul_cancel₀ hδ,one_smul]
  simp

lemma hb_rho_affine {d : ℕ} (ψ : ℝ → ℝ) (x z w : HBPoint d)
    {δ : ℝ} (hδ : 0 < δ) :
    HBCompactRho ψ δ (x+δ • w) (x+δ • z) = HBCompactRho ψ 1 w z := by
  unfold HBCompactRho
  rw [hb_dist_affine_both,abs_of_pos hδ,mul_pow,one_pow,div_one]
  congr 1
  field_simp

lemma hb_weight_affine {d α : ℕ} (ψ : ℝ → ℝ) (x z w : HBPoint d)
    {δ : ℝ} (hδ : 0 < δ) :
    HBCompactWeight α ψ δ (x+δ • w) (x+δ • z) =
      δ⁻¹^α * HBCompactWeight α ψ 1 w z := by
  unfold HBCompactWeight
  rw [hb_rho_affine ψ x z w hδ,hb_dist_affine_both,abs_of_pos hδ,mul_pow,div_mul_eq_div_div,
    inv_pow,div_eq_mul_inv]
  ring

lemma hb_word_sub_fin {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (l : List (Fin d)) {g h : HBPoint d → ℝ}
    (hg : ContDiffOn ℝ (l.length : ℕ) g U) (hh : ContDiffOn ℝ (l.length : ℕ) h U) :
    Set.EqOn (hb_word l (fun x => g x - h x)) (fun x => hb_word l g x - hb_word l h x) U := by
  induction l generalizing g h with
  | nil => exact fun _ _ => rfl
  | cons j l ih =>
    have hs : Set.EqOn (HBPartial j (fun x => g x - h x))
        (fun x => HBPartial j g x - HBPartial j h x) U := by
      intro x hx
      have hdg := (hg.differentiableOn (by norm_cast) x hx).differentiableAt (hU.mem_nhds hx)
      have hdh := (hh.differentiableOn (by norm_cast) x hx).differentiableAt (hU.mem_nhds hx)
      change HBPartial j (g-h) x = HBPartial j g x - HBPartial j h x
      rw [hb_partial_fderiv _ _ _ (hdg.sub hdh), hb_partial_fderiv _ _ _ hdg,
        hb_partial_fderiv _ _ _ hdh, fderiv_sub hdg hdh]
      rfl
    exact (hb_word_congr_fin hU hs l).trans
      (ih (hb_partial_smooth_fin hU hg j) (hb_partial_smooth_fin hU hh j))

lemma hb_multi_sub_fin {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (β : HBMultiIndex d) {g h : HBPoint d → ℝ}
    (hg : ContDiffOn ℝ (HBOrder β : ℕ) g U)
    (hh : ContDiffOn ℝ (HBOrder β : ℕ) h U) :
    Set.EqOn (HBMultiDerivative β (fun x => g x - h x))
      (fun x => HBMultiDerivative β g x - HBMultiDerivative β h x) U := by
  simp only [hb_multi_eq_word]
  apply hb_word_sub_fin hU
  · simpa only [hb_index_word_length] using hg
  · simpa only [hb_index_word_length] using hh

lemma hb_eval_smooth {d : ℕ} (p : HBPoly d) (n : ℕ) : ContDiff ℝ n (HBEval p) := by
  unfold HBEval Finsupp.sum
  apply ContDiff.sum
  intro β _
  apply contDiff_const.mul
  apply contDiff_prod
  intro j _
  exact (contDiff_apply ℝ (fun _ : Fin d => ℝ) j).pow _

lemma hb_poly_high_derivative_zero {d m : ℕ} {p : HBPoly d} (hp : HBDegreeLE m p)
    (β : HBMultiIndex d) (hβ : m < HBOrder β) (x : HBPoint d) :
    HBMultiDerivative β (HBEval p) x = 0 := by
  rw [hb_multi_eval,Finsupp.sum]
  apply Finset.sum_eq_zero
  intro γ hγ
  have hdeg := hp γ (Finsupp.mem_support_iff.mp hγ)
  obtain ⟨j,hj⟩ : ∃ j : Fin d, γ j < β j := by
    by_contra! he
    exact (not_le_of_gt hβ) ((Finset.sum_le_sum fun j _ => he j).trans hdeg)
  rw [hb_multi_separable β (fun j t => t^γ j)]
  have hz : iteratedDeriv (β j) (fun t : ℝ => t^γ j) (x j) = 0 := by
    rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hj]
    simp
  dsimp only
  rw [Finset.prod_eq_zero (Finset.mem_univ j) hz,mul_zero]

lemma hb_taylor_exists {d m : ℕ} (f : HBPoint d → ℝ) (x : HBPoint d) :
    ∃ T : HBPoly d, HBDegreeLE m T ∧
      ∀ β : HBMultiIndex d, HBOrder β ≤ m →
        HBMultiDerivative β (HBEval T) x = HBMultiDerivative β f x := by
  let c : HBDegreeIndex d m → ℝ :=
    fun β => HBMultiDerivative β.val f x / (∏ j, ((β.val j).factorial : ℝ))
  refine ⟨∑ γ : HBDegreeIndex d m, c γ • hb_centered_poly x γ.val,
    hb_centered_sum_degree x c, ?_⟩
  intro β hβ
  rw [hb_centered_sum_derivative x c ⟨β,hβ⟩]
  exact div_mul_cancel₀ _ (hb_factorial_ne_zero β)

lemma hb_coord_abs_le_dist {d : ℕ} (x a : HBPoint d) (j : Fin d) :
    |x j - a j| ≤ HBEuclideanDistance x a := by
  have hh := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => sq_nonneg (x l - a l))
    (Finset.mem_univ j)
  rw [← hb_sqdist] at hh
  exact (sq_le_sq₀ (abs_nonneg _) (hb_dist_nonneg _ _)).mp (by simpa only [sq_abs] using hh)

lemma hb_norm_le_distance {d : ℕ} (x a : HBPoint d) :
    ‖x-a‖ ≤ HBEuclideanDistance x a := by
  apply (pi_norm_le_iff_of_nonneg (hb_dist_nonneg x a)).2
  intro j
  simpa [Real.norm_eq_abs] using hb_coord_abs_le_dist x a j

lemma hb_unit_ball_convex (d : ℕ) : Convex ℝ (HBEuclideanBall (0 : HBPoint d) 1) := by
  let L : HBPoint d →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toLinearMap
  have he : HBEuclideanBall (0 : HBPoint d) 1 = L ⁻¹' Metric.ball 0 1 := by
    ext z
    change HBEuclideanDistance z 0 < 1 ↔ dist (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d)) 0 < 1
    rw [show dist (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d)) 0 = HBEuclideanDistance z 0 from by simpa using hb_euclidean_dist_eq z 0]
  rw [he]
  exact (convex_ball (0 : EuclideanSpace ℝ (Fin d)) 1).linear_preimage L

lemma hb_fderiv_bound_of_partials {d : ℕ} {g : HBPoint d → ℝ} {x : HBPoint d}
    (hg : DifferentiableAt ℝ g x) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ j, |HBPartial j g x| ≤ M) :
    ‖fderiv ℝ g x‖ ≤ (d : ℝ)*M := by
  let e (j : Fin d) : HBPoint d := fun l => if l = j then 1 else 0
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv : v = ∑ j : Fin d, v j • e j := by
    funext l
    simp [e,Finset.sum_apply,Pi.smul_apply,mul_ite]
  have hval : fderiv ℝ g x v = ∑ j : Fin d, v j * HBPartial j g x := by
    conv_lhs => rw [hv]
    simp only [map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [hb_partial_fderiv _ _ _ hg]
  rw [hval,Real.norm_eq_abs]
  calc
    _ ≤ ∑ j : Fin d, |v j * HBPartial j g x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, ‖v‖ * M := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j)
        (h j) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

lemma hb_word_remainder_bound {d m : ℕ} (g : HBPoint d → ℝ)
    (hg : ContDiffOn ℝ (m+1 : ℕ) g (HBEuclideanBall 0 1))
    (hzero : ∀ l : List (Fin d), l.length ≤ m → hb_word l g 0 = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ l : List (Fin d), l.length = m+1 → ∀ z ∈ HBEuclideanBall (0 : HBPoint d) 1,
      |hb_word l g z| ≤ M) :
    ∀ r : ℕ, r ≤ m+1 → ∀ l : List (Fin d), l.length + r = m+1 →
      ∀ z ∈ HBEuclideanBall (0 : HBPoint d) 1, |hb_word l g z| ≤ ((d:ℝ)+1)^r * M := by
  let U := HBEuclideanBall (0 : HBPoint d) 1
  have hU : IsOpen U := hb_ball_open _ _
  have h0 : (0 : HBPoint d) ∈ U := by simp [U,HBEuclideanBall,hb_dist_self]
  intro r
  induction r with
  | zero =>
    intro hr l hl z hz
    simpa using hbound l (by omega) z hz
  | succ r ih =>
    intro hr l hl z hz
    have hdiff : ContDiffOn ℝ (1 : ℕ) (hb_word l g) U :=
      hb_word_smooth_fin hU l (hg.of_le (by norm_cast; omega))
    have hd (y : HBPoint d) (hy : y ∈ U) : DifferentiableAt ℝ (hb_word l g) y :=
      (hdiff.differentiableOn (by norm_num) y hy).differentiableAt (hU.mem_nhds hy)
    have hb (y : HBPoint d) (hy : y ∈ U) :
        ‖fderiv ℝ (hb_word l g) y‖ ≤ (d:ℝ) * (((d:ℝ)+1)^r*M) := by
      apply hb_fderiv_bound_of_partials (hd y hy) (by positivity)
      intro j
      have hi := ih (by omega) (l ++ [j]) (by simp; omega) y hy
      simpa [hb_word,List.foldl_append] using hi
    have hmv := (hb_unit_ball_convex d).norm_image_sub_le_of_norm_fderiv_le hd hb h0 hz
    rw [hzero l (by omega), sub_zero, sub_zero,Real.norm_eq_abs] at hmv
    have hnorm : ‖z‖ ≤ 1 := by
      have hh := hb_norm_le_distance z 0
      rw [sub_zero] at hh
      exact hh.trans hz.le
    calc
      _ ≤ (d:ℝ) * (((d:ℝ)+1)^r*M) := hmv.trans
        (mul_le_of_le_one_right (by positivity) hnorm)
      _ ≤ _ := by rw [pow_succ]; nlinarith only [show 0 ≤ ((d:ℝ)+1)^r*M by positivity]

lemma hb_taylor_remainder {d m : ℕ} (f : HBPoint d → ℝ)
    (hf : ContDiffOn ℝ (m+1 : ℕ) f (HBEuclideanBall 0 1))
    {T : HBPoly d} (hT : HBDegreeLE m T)
    (hmatch : ∀ β : HBMultiIndex d, HBOrder β ≤ m →
      HBMultiDerivative β (HBEval T) 0 = HBMultiDerivative β f 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ γ : HBMultiIndex d, HBOrder γ = m+1 →
      ∀ z ∈ HBEuclideanBall (0 : HBPoint d) 1, |HBMultiDerivative γ f z| ≤ M) :
    ∀ β : HBMultiIndex d, HBOrder β ≤ m → ∀ z ∈ HBEuclideanBall (0 : HBPoint d) 1,
      |HBMultiDerivative β f z - HBMultiDerivative β (HBEval T) z| ≤ ((d:ℝ)+1)^(m+1)*M := by
  let U := HBEuclideanBall (0 : HBPoint d) 1
  let g := fun z => f z - HBEval T z
  have ho : IsOpen U := hb_ball_open _ _
  have h0 : (0 : HBPoint d) ∈ U := by simp [U,HBEuclideanBall,hb_dist_self]
  have hg : ContDiffOn ℝ (m+1 : ℕ) g U := hf.sub (hb_eval_smooth _ _).contDiffOn
  have hzero (l : List (Fin d)) (hl : l.length ≤ m) : hb_word l g 0 = 0 := by
    let β : HBMultiIndex d := fun j => l.count j
    have horder : HBOrder β = l.length := hb_count_order l
    rw [hb_word_to_multi ho l (hg.of_le (by norm_cast; omega)) h0]
    rw [hb_multi_sub_fin ho β (hf.of_le (by norm_cast; omega)) (hb_eval_smooth _ _).contDiffOn h0]
    dsimp only
    rw [hmatch β (by omega),sub_self]
  have hlast (l : List (Fin d)) (hl : l.length = m+1) (z : HBPoint d) (hz : z ∈ U) :
      |hb_word l g z| ≤ M := by
    let β : HBMultiIndex d := fun j => l.count j
    have horder : HBOrder β = l.length := hb_count_order l
    rw [hb_word_to_multi ho l (hg.of_le (by norm_cast; omega)) hz]
    rw [hb_multi_sub_fin ho β (hf.of_le (by norm_cast; omega)) (hb_eval_smooth _ _).contDiffOn hz]
    dsimp only
    rw [hb_poly_high_derivative_zero hT β (by omega),sub_zero]
    exact hbound β (by omega) z hz
  intro β hβ z hz
  have hb := hb_word_remainder_bound g hg hzero hM hlast (m+1-HBOrder β)
    (Nat.sub_le _ _) (hb_index_word β) (by rw [hb_index_word_length]; omega) z hz
  rw [← hb_multi_eq_word] at hb
  have hs := hb_multi_sub_fin (h := HBEval T) ho β (hf.of_le (by norm_cast; omega))
    (hb_eval_smooth T _).contDiffOn hz
  change HBMultiDerivative β g z =
    HBMultiDerivative β f z - HBMultiDerivative β (HBEval T) z at hs
  rw [hs] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by have hd : 0 ≤ (d:ℝ) := Nat.cast_nonneg _; linarith : 1 ≤ (d:ℝ)+1) (Nat.sub_le _ _)) hM)

lemma hb_normalized_coeff_bound {d m : ℕ} {q : HBPoly d}
    (hq : HBNormalizedHomogeneous m q) (β : HBMultiIndex d) :
    |q β| ≤ 1 := by
  by_cases h : q β = 0
  · simp [h]
  · have hm := Finset.single_le_sum (fun γ (_ : γ ∈ q.support) => sq_nonneg (q γ))
      (Finsupp.mem_support_iff.mpr h)
    change q β ^ 2 ≤ q.sum (fun _ a => a ^ 2) at hm
    rw [hq.2.2] at hm
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa [sq_abs] using hm)

lemma hb_pair_remainder_bound {d m : ℕ} {f : HBPoint d → ℝ} {T q : HBPoly d}
    (hq : HBNormalizedHomogeneous m q)
    (z : HBPoint d) {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ β : HBMultiIndex d, HBOrder β ≤ m →
      |HBMultiDerivative β f z - HBMultiDerivative β (HBEval T) z| ≤ L) :
    |HBPair q f z - HBPair q (HBEval T) z| ≤ (Fintype.card (HBDegreeIndex d m) : ℝ)*L := by
  let c : HBDegreeIndex d m → ℝ := fun β => q β.val
  have hc : hb_coeff_poly c = q := hb_coeff_poly_of_degree q hq.1
  rw [← hc,hb_pair_coeff_poly,hb_pair_coeff_poly,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ β : HBDegreeIndex d m, |c β * HBMultiDerivative β.val f z -
        c β * HBMultiDerivative β.val (HBEval T) z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : HBDegreeIndex d m, L := by
      apply Finset.sum_le_sum
      intro β _
      rw [← mul_sub,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hb_normalized_coeff_bound hq β.val) |>.trans
        (hb β.val β.property)
    _ = _ := by simp

lemma hb_config_uniform_bound {d m α : ℕ} {ψ : ℝ → ℝ} {Q : HBTuplePatterns d}
    {θ c₀ C_N : ℝ} (hα : 0 < α) (heven : α % 2 = 0)
    (hψ : HBBumpValid ψ) (hθ : 0 < θ) (hc : c₀ < 1)
    (hQ : HBCompactPatterns m Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (n : Fin K → ℕ) (a : HBConfig d m K n),
      a ∈ hb_config_set Q θ c₀ C_N → ∀ β : HBDegreeIndex d m,
        (∑ o : (i : Fin K) × Fin (n i),
          |HBMultiDerivative β.val (hb_shape m α ψ 1 (hb_config_data a) o) 0|) ≤ C := by
  classical
  obtain ⟨M,hM⟩ := hb_packing_bound d hθ
  let D := Fintype.card (HBDegreeIndex d m)
  have H (K : Fin (M+1)) (n : Fin K.val → Fin (D+1)) (β : HBDegreeIndex d m) :
      ∃ C : ℝ, ∀ a : HBConfig d m K.val (fun i => (n i).val), a ∈ hb_config_set Q θ c₀ C_N →
        (∑ o : (i : Fin K.val) × Fin (n i).val,
          |HBMultiDerivative β.val (hb_shape m α ψ 1 (hb_config_data a) o) 0|) ≤ C :=
    hb_config_shape_bound hα heven hψ hθ hc hQ β.val
  choose C hC using H
  let C' : ℝ := 1+∑ K : Fin (M+1), ∑ n : Fin K.val → Fin (D+1), ∑ β : HBDegreeIndex d m, |C K n β|
  refine ⟨C',by dsimp [C']; positivity,?_⟩
  intro K n a ha β
  have hk : K ≤ M := hM K a.1 ha.1 ha.2.2.1
  have hn (i : Fin K) : n i ≤ D := by
    have hpat := hb_config_symbols hQ ha.2.1 i
    exact hb_symbol_count_bound _ (hQ.1 _ _ hpat).2 (hQ.1 _ _ hpat).1
  let k : Fin (M+1) := ⟨K,by omega⟩
  let n' : Fin k.val → Fin (D+1) := fun i => ⟨n i,by have := hn i; omega⟩
  have hval : (∑ o : (i : Fin K) × Fin (n i),
      |HBMultiDerivative β.val (hb_shape m α ψ 1 (hb_config_data a) o) 0|) ≤ C k n' β :=
    hC k n' β a ha
  have h1 : |C k n' β| ≤ ∑ γ : HBDegreeIndex d m, |C k n' γ| :=
    Finset.single_le_sum (f := fun γ => |C k n' γ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ β)
  have h2 : (∑ γ : HBDegreeIndex d m, |C k n' γ|) ≤
      ∑ n : Fin k.val → Fin (D+1), ∑ γ : HBDegreeIndex d m, |C k n γ| :=
    Finset.single_le_sum (f := fun n => ∑ γ : HBDegreeIndex d m, |C k n γ|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ n')
  have h3 : (∑ n : Fin k.val → Fin (D+1), ∑ γ : HBDegreeIndex d m, |C k n γ|) ≤
      ∑ k : Fin (M+1), ∑ n : Fin k.val → Fin (D+1), ∑ γ : HBDegreeIndex d m, |C k n γ| :=
    Finset.single_le_sum (f := fun k => ∑ n : Fin k.val → Fin (D+1), ∑ γ : HBDegreeIndex d m, |C k n γ|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      abs_nonneg _) (Finset.mem_univ k)
  exact hval.trans ((le_abs_self _).trans (h1.trans (h2.trans (h3.trans (by dsimp [C']; linarith)))))

lemma hb_unit_error {d m α : ℕ} {ψ : ℝ → ℝ} {A : HBCompactData d}
    (hd : 1 ≤ d) (hψ : HBBumpValid ψ) (hΩ : IsOpen A.Ω) (hx : (0 : HBPoint d) ∈ A.Ω)
    (hinj : Function.Injective A.nodes)
    (hq : ∀ i s, HBNormalizedHomogeneous m (A.symbols i s))
    (ha : HBCompactWeightAssumptions m α ψ 1 A)
    (f u : HBPoint d → ℝ) (hu : HBIsCompactSWIMLS m α ψ 1 A (HBSampledValues A f) u)
    (hf : ContDiffOn ℝ (m+1 : ℕ) f (HBEuclideanBall 0 1))
    (β : HBMultiIndex d) (hβ : HBOrder β ≤ m) {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hshape : (∑ o : HBCompactRow A, |HBMultiDerivative β (hb_shape m α ψ 1 A o) 0|) ≤ C)
    (hbound : ∀ γ : HBMultiIndex d, HBOrder γ = m+1 →
      ∀ z ∈ HBEuclideanBall (0 : HBPoint d) 1, |HBMultiDerivative γ f z| ≤ M) :
    |HBMultiDerivative β (fun z => u z - f z) 0| ≤
      C * (Fintype.card (HBDegreeIndex d m) : ℝ) * ((d:ℝ)+1)^(m+1)*M := by
  obtain ⟨T,hT,hmatch⟩ := hb_taylor_exists (m := m) f 0
  let Y : HBCompactValues A := fun i s => HBSampledValues A f i s - HBSampledValues A (HBEval T) i s
  let D : ℝ := (Fintype.card (HBDegreeIndex d m) : ℝ)
  let L : ℝ := ((d:ℝ)+1)^(m+1)*M
  have hdeg (i : Fin A.K) (s : Fin (A.n i)) := (hq i s).1
  have hU := hb_fit_eq_approximant hd hΩ zero_lt_one hinj hdeg ha _ u hu
  have hP := hb_fit_eq_approximant hd hΩ zero_lt_one hinj hdeg ha _ (HBEval T)
    (hb_reproduce hd hΩ zero_lt_one hinj hdeg ha T hT)
  have hdiff : Set.EqOn (fun z => u z - HBEval T z)
      (fun z => ∑ o : HBCompactRow A, Y o.1 o.2 * hb_shape m α ψ 1 A o z) A.Ω := by
    intro z hz
    dsimp only
    rw [hU hz,hP hz,hb_approximant_shape_sum,hb_approximant_shape_sum]
    simp only [Y,sub_mul,Finset.sum_sub_distrib]
  have hs := hb_multi_congr hΩ hdiff β hx
  have hsum := hb_multi_sum hΩ Finset.univ
    (fun o : HBCompactRow A => fun z => Y o.1 o.2 * hb_shape m α ψ 1 A o z)
    (fun o _ k => contDiffOn_const.mul (hb_shape_smooth zero_lt_one hinj hdeg ha o k)) β hx
  have hmul (o : HBCompactRow A) :
      HBMultiDerivative β (fun z => Y o.1 o.2 * hb_shape m α ψ 1 A o z) 0 =
        Y o.1 o.2 * HBMultiDerivative β (hb_shape m α ψ 1 A o) 0 :=
    hb_multi_const_mul hΩ _ (hb_shape_smooth zero_lt_one hinj hdeg ha o) _ β hx
  rw [hsum] at hs
  simp_rw [hmul] at hs
  let V := A.Ω ∩ HBEuclideanBall (0 : HBPoint d) 1
  have hv : IsOpen V := hΩ.inter (hb_ball_open _ _)
  have hxv : (0 : HBPoint d) ∈ V := ⟨hx,by simp [HBEuclideanBall,hb_dist_self]⟩
  have hdu : ContDiffOn ℝ (HBOrder β : ℕ) u V := (hu.1 _).mono Set.inter_subset_left
  have hdf : ContDiffOn ℝ (HBOrder β : ℕ) f V :=
    (hf.of_le (by norm_cast; omega)).mono Set.inter_subset_right
  have hdt : ContDiffOn ℝ (HBOrder β : ℕ) (HBEval T) V := (hb_eval_smooth _ _).contDiffOn
  have he : HBMultiDerivative β (fun z => u z - f z) 0 =
      HBMultiDerivative β (fun z => u z - HBEval T z) 0 := by
    rw [hb_multi_sub_fin hv β hdu hdf hxv, hb_multi_sub_fin hv β hdu hdt hxv]
    dsimp only
    rw [hmatch β hβ]
  rw [he,hs]
  have hy (o : HBCompactRow A) (ho : A.nodes o.1 ∈ HBEuclideanBall (0 : HBPoint d) 1) :
      |Y o.1 o.2| ≤ D*L := by
    apply hb_pair_remainder_bound (hq o.1 o.2) _ (by dsimp [L]; positivity)
    intro γ hγ
    exact hb_taylor_remainder f hf hT hmatch hM hbound γ hγ _ ho
  calc
    _ ≤ ∑ o : HBCompactRow A, |Y o.1 o.2 * HBMultiDerivative β (hb_shape m α ψ 1 A o) 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ o : HBCompactRow A, (D*L) * |HBMultiDerivative β (hb_shape m α ψ 1 A o) 0| := by
      apply Finset.sum_le_sum
      intro o _
      by_cases ho : A.nodes o.1 ∈ HBEuclideanBall (0 : HBPoint d) 1
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hy o ho) (abs_nonneg _)
      · have hz : HBMultiDerivative β (hb_shape m α ψ 1 A o) 0 = 0 := by
          apply hb_shape_derivative_zero hψ hΩ zero_lt_one hinj hdeg ha o β hx
          rw [hb_dist_symm]
          exact le_of_not_gt ho
        simp [hz]
    _ = (D*L) * (∑ o : HBCompactRow A, |HBMultiDerivative β (hb_shape m α ψ 1 A o) 0|) := by
      rw [Finset.mul_sum]
    _ ≤ (D*L)*C := mul_le_mul_of_nonneg_left hshape (by dsimp [D,L]; positivity)
    _ = _ := by dsimp [D,L]; ring

noncomputable def hb_active {d : ℕ} (A : HBCompactData d) (x : HBPoint d) (δ : ℝ) :
    Finset (Fin A.K) := by
  classical
  exact Finset.univ.filter fun i => HBEuclideanDistance (A.nodes i) x ≤ δ

noncomputable def hb_active_map {d : ℕ} (A : HBCompactData d) (x : HBPoint d) (δ : ℝ)
    (i : Fin (hb_active A x δ).card) : Fin A.K :=
  ((hb_active A x δ).equivFin.symm i).val

lemma hb_active_mem {d : ℕ} (A : HBCompactData d) (x : HBPoint d) (δ : ℝ)
    (j : Fin A.K) : j ∈ hb_active A x δ ↔ HBEuclideanDistance (A.nodes j) x ≤ δ := by
  classical
  simp [hb_active]

lemma hb_active_map_mem {d : ℕ} (A : HBCompactData d) (x : HBPoint d) (δ : ℝ)
    (i : Fin (hb_active A x δ).card) :
    hb_active_map A x δ i ∈ hb_active A x δ :=
  ((hb_active A x δ).equivFin.symm i).property

lemma hb_active_map_injective {d : ℕ} (A : HBCompactData d) (x : HBPoint d) (δ : ℝ) :
    Function.Injective (hb_active_map A x δ) := by
  intro i j h
  exact (hb_active A x δ).equivFin.symm.injective (Subtype.ext h)

lemma hb_active_map_surj {d : ℕ} (A : HBCompactData d) (x : HBPoint d) (δ : ℝ)
    (j : Fin A.K) (hj : j ∈ hb_active A x δ) :
    ∃ i, hb_active_map A x δ i = j :=
  ⟨(hb_active A x δ).equivFin ⟨j,hj⟩, by simp [hb_active_map]⟩

noncomputable abbrev hb_rescaled_data {d : ℕ} (A : HBCompactData d) (x : HBPoint d) (δ : ℝ) :
    HBCompactData d where
  K := (hb_active A x δ).card
  n := fun i => A.n (hb_active_map A x δ i)
  Ω := {v | x + δ • v ∈ A.Ω ∧ ∀ j : Fin A.K, j ∉ hb_active A x δ →
    δ < HBEuclideanDistance (x+δ • v) (A.nodes j)}
  nodes := fun i => δ⁻¹ • (A.nodes (hb_active_map A x δ i)-x)
  symbols := fun i => A.symbols (hb_active_map A x δ i)

lemma hb_rescaled_domain_open {d : ℕ} (A : HBCompactData d) (x : HBPoint d) (δ : ℝ)
    (hΩ : IsOpen A.Ω) : IsOpen (hb_rescaled_data A x δ).Ω := by
  change IsOpen {v | x + δ • v ∈ A.Ω ∧ ∀ j : Fin A.K, j ∉ hb_active A x δ →
    δ < HBEuclideanDistance (x+δ • v) (A.nodes j)}
  simp only [Set.ofPred_and,Set.ofPred_forall]
  apply IsOpen.inter
  · exact hΩ.preimage (by fun_prop)
  · apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro hj
    exact isOpen_lt continuous_const ((hb_dist_continuous (A.nodes j)).comp (by fun_prop))

lemma hb_rescaled_zero_mem {d : ℕ} (A : HBCompactData d) (x : HBPoint d) (δ : ℝ)
    (hx : x ∈ A.Ω) : (0 : HBPoint d) ∈ (hb_rescaled_data A x δ).Ω := by
  refine ⟨by simpa using hx, ?_⟩
  intro j hj
  simpa [hb_dist_symm] using (lt_of_not_ge (fun h => hj ((hb_active_mem A x δ j).2 h)))

lemma hb_rescaled_node_eq {d : ℕ} (A : HBCompactData d) (x : HBPoint d) {δ : ℝ}
    (hδ : 0 < δ) (i : Fin (hb_rescaled_data A x δ).K) :
    x + δ • (hb_rescaled_data A x δ).nodes i = A.nodes (hb_active_map A x δ i) :=
  hb_affine_inverse _ _ hδ.ne'

lemma hb_rescaled_injective {d : ℕ} (A : HBCompactData d) (x : HBPoint d) {δ : ℝ}
    (hδ : 0 < δ) (hi : Function.Injective A.nodes) :
    Function.Injective (hb_rescaled_data A x δ).nodes := by
  intro i j h
  apply hb_active_map_injective A x δ
  apply hi
  rw [← hb_rescaled_node_eq A x hδ i, ← hb_rescaled_node_eq A x hδ j, h]

lemma hb_rescaled_node_dist {d : ℕ} (A : HBCompactData d) (x : HBPoint d) {δ : ℝ}
    (hδ : 0 < δ) (i : Fin (hb_rescaled_data A x δ).K) :
    HBEuclideanDistance ((hb_rescaled_data A x δ).nodes i) 0 ≤ 1 := by
  have h := (hb_active_mem A x δ _).1 (hb_active_map_mem A x δ i)
  have he := hb_dist_affine x ((hb_rescaled_data A x δ).nodes i) δ
  rw [hb_rescaled_node_eq A x hδ i,abs_of_pos hδ] at he
  nlinarith

lemma hb_rescaled_norming {d m : ℕ} {Q : HBTuplePatterns d} {θ c₀ C_N δ : ℝ}
    {A : HBCompactData d} (ha : HBCompactAdmissible m Q θ c₀ C_N δ A)
    (hc : c₀ < 1) (x : HBPoint d) :
    ∀ v ∈ (hb_rescaled_data A x δ).Ω, ∀ p : HBPoly d, HBDegreeLE m p →
      ∃ i : Fin (hb_rescaled_data A x δ).K, ∃ s : Fin ((hb_rescaled_data A x δ).n i),
        HBEuclideanDistance ((hb_rescaled_data A x δ).nodes i) v ≤ c₀ ∧
        ∀ z : HBPoint d, HBEuclideanDistance z 0 ≤ 1 →
          |HBEval p (v+z)| ≤ C_N * |HBPair ((hb_rescaled_data A x δ).symbols i s)
            (HBEval p) ((hb_rescaled_data A x δ).nodes i)| := by
  let B := hb_rescaled_data A x δ
  intro v hv p hp
  obtain ⟨q,hq,hqp⟩ := hb_poly_affine_surj p hp x ha.1.ne'
  obtain ⟨j,s,hj,hs⟩ := ha.2.2.2.2.2.2.2 (x+δ • v) hv.1 q hq
  have hjmem : j ∈ hb_active A x δ := by
    by_contra hnot
    have hh := hv.2 j hnot
    rw [hb_dist_symm] at hh
    nlinarith [ha.1]
  obtain ⟨i,hei⟩ := hb_active_map_surj A x δ j hjmem
  have hj' : x + δ • B.nodes i = A.nodes j := by rw [hb_rescaled_node_eq A x ha.1 i,hei]
  have hsym : ∀ t : Fin (B.n i), HBNormalizedHomogeneous m (B.symbols i t) :=
    ha.2.2.2.2.2.2.1 _
  have hdist : HBEuclideanDistance (B.nodes i) v ≤ c₀ := by
    have hh := hb_dist_affine_both x (B.nodes i) v δ
    rw [hj',abs_of_pos ha.1] at hh
    nlinarith [ha.1]
  subst j
  refine ⟨i,s,hdist,?_⟩
  intro z hz
  have hh := hs z hz
  rw [hqp, hb_pair_affine (hsym s) (HBEval q) x (B.nodes i) δ, hj']
  dsimp only
  have he : x+δ • (v+z) = (x+δ • v)+δ • z := by rw [smul_add,add_assoc]
  rw [he,abs_mul,abs_of_pos (pow_pos ha.1 _)]
  exact hh

lemma hb_rescaled_weights {d m α : ℕ} {ψ : ℝ → ℝ} {Q : HBTuplePatterns d}
    {θ c₀ C_N δ : ℝ} {A : HBCompactData d}
    (hα : 0 < α) (heven : α % 2 = 0) (hψ : HBBumpValid ψ) (hQ : HBCompactPatterns m Q)
    (ha : HBCompactAdmissible m Q θ c₀ C_N δ A) (hc : c₀ < 1) (x : HBPoint d) :
    HBCompactWeightAssumptions m α ψ 1 (hb_rescaled_data A x δ) := by
  let B := hb_rescaled_data A x δ
  refine ⟨⟨hα,heven,fun i => ⟨fun k => (hb_rho_smooth hψ 1 _ k).contDiffOn,
    fun z _ => hb_rho_nonneg hψ 1 _ z, hb_rho_pos hψ zero_lt_one _ _ (by simp [hb_dist_self])⟩⟩,
    fun i => (hQ.1 _ _ (ha.2.2.2.2.2.1 (hb_active_map A x δ i))).1, ?_⟩
  intro v hv p hp hz
  obtain ⟨i,s,hi,hs⟩ := hb_rescaled_norming ha hc x v hv p hp
  have hr : 0 < HBCompactRho ψ 1 (B.nodes i) v := by
    apply hb_rho_pos hψ zero_lt_one
    rw [hb_dist_symm]
    exact hi.trans_lt hc
  apply hb_poly_zero_of_ball hp v zero_lt_one
  intro z hz'
  have hd : HBEuclideanDistance (z-v) 0 ≤ 1 := by
    have he := hb_dist_affine v (z-v) 1
    simp only [one_smul,add_sub_cancel,abs_one,one_mul] at he
    rw [← he]
    exact hz'.le
  have hh := hs (z-v) hd
  rw [hz i hr s,abs_zero,mul_zero,add_sub_cancel] at hh
  exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))

lemma hb_rescaled_config {d m : ℕ} {Q : HBTuplePatterns d} {θ c₀ C_N δ : ℝ}
    {A : HBCompactData d} (ha : HBCompactAdmissible m Q θ c₀ C_N δ A)
    (hc : c₀ < 1) (x : HBPoint d) (hx : x ∈ A.Ω) :
    ∃ a : HBConfig d m (hb_rescaled_data A x δ).K (hb_rescaled_data A x δ).n,
      a ∈ hb_config_set Q θ c₀ C_N ∧
      (hb_config_data a).nodes = (hb_rescaled_data A x δ).nodes ∧
      (hb_config_data a).symbols = (hb_rescaled_data A x δ).symbols := by
  let B := hb_rescaled_data A x δ
  let a : HBConfig d m B.K B.n := (B.nodes, fun i s β => B.symbols i s β.val)
  have hq (i : Fin B.K) (s : Fin (B.n i)) : HBNormalizedHomogeneous m (B.symbols i s) :=
    ha.2.2.2.2.2.2.1 _ _
  have hs : (hb_config_data a).symbols = B.symbols := by
    funext i s
    exact hb_coeff_poly_of_degree _ (hq i s).1
  refine ⟨a, ⟨fun i => hb_rescaled_node_dist A x ha.1 i, ?_, ?_, ?_⟩, rfl, hs⟩
  · intro i
    exact ⟨B.symbols i,ha.2.2.2.2.2.1 _,rfl⟩
  · intro i j hij
    have hsep := ha.2.2.2.2.1 (hb_active_map A x δ i) (hb_active_map A x δ j)
      (fun h => hij (hb_active_map_injective A x δ h))
    have hd := hb_dist_affine_both x (B.nodes i) (B.nodes j) δ
    rw [hb_rescaled_node_eq A x ha.1 i,hb_rescaled_node_eq A x ha.1 j,abs_of_pos ha.1] at hd
    change θ ≤ HBEuclideanDistance (B.nodes i) (B.nodes j)
    nlinarith [ha.1]
  · intro p hp
    obtain ⟨i,s,hi,hz⟩ := hb_rescaled_norming ha hc x 0 (hb_rescaled_zero_mem A x δ hx) p hp
    refine ⟨⟨i,s⟩,hi,?_⟩
    intro z hz'
    rw [hs]
    simpa using hz z hz'

lemma hb_shape_domain_irrel {d m α : ℕ} {ψ : ℝ → ℝ} {δ : ℝ}
    (K : ℕ) (n : Fin K → ℕ) (a : Fin K → HBPoint d) (q : (i : Fin K) → Fin (n i) → HBPoly d)
    (U V : Set (HBPoint d)) (o : (i : Fin K) × Fin (n i)) :
    hb_shape m α ψ δ (⟨K,n,U,a,q⟩ : HBCompactData d) o =
      hb_shape m α ψ δ (⟨K,n,V,a,q⟩ : HBCompactData d) o := by
  rfl

lemma hb_rescaled_shape_bound {d m α : ℕ} {ψ : ℝ → ℝ} {Q : HBTuplePatterns d}
    {θ c₀ C_N δ : ℝ} {A : HBCompactData d}
    (ha : HBCompactAdmissible m Q θ c₀ C_N δ A) (hc : c₀ < 1)
    (x : HBPoint d) (hx : x ∈ A.Ω) (β : HBDegreeIndex d m) {C : ℝ}
    (hC : ∀ (K : ℕ) (n : Fin K → ℕ) (a : HBConfig d m K n),
      a ∈ hb_config_set Q θ c₀ C_N → ∀ β : HBDegreeIndex d m,
        (∑ o : (i : Fin K) × Fin (n i),
          |HBMultiDerivative β.val (hb_shape m α ψ 1 (hb_config_data a) o) 0|) ≤ C) :
    (∑ o : HBCompactRow (hb_rescaled_data A x δ),
      |HBMultiDerivative β.val (hb_shape m α ψ 1 (hb_rescaled_data A x δ) o) 0|) ≤ C := by
  obtain ⟨a,ha',hn,hq⟩ := hb_rescaled_config ha hc x hx
  have hb := hC _ _ a ha' β
  have he (o : HBCompactRow (hb_rescaled_data A x δ)) :
      hb_shape m α ψ 1 (hb_config_data a) o =
        hb_shape m α ψ 1 (hb_rescaled_data A x δ) o := by
    let B := hb_rescaled_data A x δ
    change hb_shape m α ψ 1
      (⟨B.K,B.n,{0},a.1,fun i s => hb_coeff_poly (a.2 i s)⟩ : HBCompactData d) o = _
    change a.1 = B.nodes at hn
    change (fun i s => hb_coeff_poly (a.2 i s)) = B.symbols at hq
    rw [hn,hq]
    exact hb_shape_domain_irrel B.K B.n B.nodes B.symbols _ _ o
  simpa only [he] using hb

lemma hb_rescaled_objective {d m α : ℕ} {ψ : ℝ → ℝ} {Q : HBTuplePatterns d}
    {θ c₀ C_N δ : ℝ} {A : HBCompactData d}
    (ha : HBCompactAdmissible m Q θ c₀ C_N δ A) (hψ : HBBumpValid ψ)
    (x : HBPoint d) (f : HBPoint d → ℝ) (v : HBPoint d) (hv : v ∈ (hb_rescaled_data A x δ).Ω)
    (p q : HBPoly d) (hq : HBEval q = fun z => HBEval p (x+δ • z)) :
    HBScaledObjective α ψ δ A (HBSampledValues A f) (x+δ • v) p =
      δ⁻¹^α * HBScaledObjective α ψ 1 (hb_rescaled_data A x δ)
        (HBSampledValues (hb_rescaled_data A x δ) (fun z => f (x+δ • z))) v q := by
  classical
  let B := hb_rescaled_data A x δ
  let F (j : Fin A.K) := HBCompactWeight α ψ δ (A.nodes j) (x+δ • v) *
    (∑ s : Fin (A.n j), δ^(2*HBDegree (A.symbols j s)) *
      (HBPair (A.symbols j s) (HBEval p) (A.nodes j) - HBPair (A.symbols j s) f (A.nodes j))^2)
  change ∑ j, F j = _
  have hsum : (∑ j, F j) = ∑ j ∈ hb_active A x δ, F j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j hj hnot
    have hh := hv.2 j hnot
    have hz := hb_rho_zero hψ ha.1 _ _ hh.le
    simp [F,HBCompactWeight,hz]
  rw [hsum, ← Finset.sum_coe_sort, ← (hb_active A x δ).equivFin.symm.sum_comp]
  unfold HBScaledObjective
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi := hb_rescaled_node_eq A x ha.1 i
  change F (hb_active_map A x δ i) = _
  have hw : HBCompactWeight α ψ δ (A.nodes (hb_active_map A x δ i)) (x+δ • v) =
      δ⁻¹^α * HBCompactWeight α ψ 1 (B.nodes i) v := by
    rw [← hi]
    exact hb_weight_affine ψ x v (B.nodes i) ha.1
  dsimp only [F]
  rw [hw,mul_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro s _
  have hsym := ha.2.2.2.2.2.2.1 (hb_active_map A x δ i) s
  change _ = 1^(2*HBDegree (B.symbols i s)) *
    (HBPair (B.symbols i s) (HBEval q) (B.nodes i) -
      HBPair (B.symbols i s) (fun z => f (x+δ • z)) (B.nodes i))^2
  rw [hq,hb_pair_affine hsym, hb_pair_affine hsym, hi,one_pow,one_mul,← mul_sub,mul_pow,← pow_mul]
  rw [Nat.mul_comm 2]

lemma hb_rescaled_is_approximant {d m α : ℕ} {ψ : ℝ → ℝ} {Q : HBTuplePatterns d}
    {θ c₀ C_N δ : ℝ} {A : HBCompactData d}
    (hα : 0 < α) (heven : α % 2 = 0) (hψ : HBBumpValid ψ) (hQ : HBCompactPatterns m Q)
    (ha : HBCompactAdmissible m Q θ c₀ C_N δ A) (hc : c₀ < 1) (x : HBPoint d)
    (f u : HBPoint d → ℝ) (hu : HBIsCompactSWIMLS m α ψ δ A (HBSampledValues A f) u) :
    HBIsCompactSWIMLS m α ψ 1 (hb_rescaled_data A x δ)
      (HBSampledValues (hb_rescaled_data A x δ) (fun z => f (x+δ • z)))
      (fun z => u (x+δ • z)) := by
  let B := hb_rescaled_data A x δ
  let f' : HBPoint d → ℝ := fun z => f (x+δ • z)
  refine ⟨fun k => (hu.1 k).comp (by fun_prop) (fun v hv => hv.1), ?_⟩
  intro v hv hn
  have hn' (j : Fin A.K) : x+δ • v ≠ A.nodes j := by
    intro h
    by_cases hj : j ∈ hb_active A x δ
    · obtain ⟨i,hi⟩ := hb_active_map_surj A x δ j hj
      have hh := hb_rescaled_node_eq A x ha.1 i
      rw [hi,← h] at hh
      apply hn i
      have he := congrArg (fun z : HBPoint d => δ⁻¹ • (z-x)) hh
      rw [hb_affine_inverse' _ _ ha.1.ne',hb_affine_inverse' _ _ ha.1.ne'] at he
      exact he.symm
    · have hh := hv.2 j hj
      rw [h,hb_dist_self] at hh
      linarith [ha.1]
  obtain ⟨p,hp,he⟩ := hu.2 (x+δ • v) hv.1 hn'
  have hmin := (hp p).2 rfl
  obtain ⟨q,hq,hqp⟩ := hb_poly_affine p hmin.1 x δ
  have hw := hb_rescaled_weights hα heven hψ hQ ha hc x
  have hdeg (i : Fin B.K) (s : Fin (B.n i)) : HBDegreeLE m (B.symbols i s) :=
    (ha.2.2.2.2.2.2.1 _ _).1
  have hmin' : HBIsScaledMinimizer m α ψ 1 B (HBSampledValues B f') v q := by
    refine ⟨hq, ?_⟩
    intro r hr
    obtain ⟨p',hp',he'⟩ := hb_poly_affine_surj r hr x ha.1.ne'
    have hh := hmin.2 p' hp'
    rw [hb_rescaled_objective ha hψ x f v hv p q hqp,
      hb_rescaled_objective ha hψ x f v hv p' r he'] at hh
    exact (mul_le_mul_iff_right₀ (pow_pos (inv_pos.mpr ha.1) α)).mp hh
  have hspec := hb_scaled_minimizer_spec zero_lt_one (hb_rescaled_injective A x ha.1 ha.2.2.2.1)
    hdeg hw (HBSampledValues B f') hv hn
  have hfit := (hspec q).1 hmin'
  refine ⟨q,fun r => ?_,?_⟩
  · rw [hspec r, ← hfit]
  · dsimp only
    rw [he,hqp]

lemma hb_local_convergence {d m α : ℕ} {ψ : ℝ → ℝ} {Q : HBTuplePatterns d}
    {θ c₀ C_N : ℝ} (hd : 1 ≤ d) (hα : 0 < α) (heven : α % 2 = 0)
    (hψ : HBBumpValid ψ) (hθ : 0 < θ) (hc : c₀ < 1)
    (hQ : HBCompactPatterns m Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (A : HBCompactData d),
      HBCompactAdmissible m Q θ c₀ C_N δ A →
      ∀ (f u : HBPoint d → ℝ),
        HBIsCompactSWIMLS m α ψ δ A (HBSampledValues A f) u →
        ∀ x ∈ A.Ω, ∀ β : HBMultiIndex d, HBOrder β ≤ m →
          ContDiffOn ℝ (m + 1) f (HBEuclideanBall x δ) →
          ENNReal.ofReal |HBMultiDerivative β (fun z => u z - f z) x| ≤
            ENNReal.ofReal (C * δ ^ (m + 1 - HBOrder β)) *
              HBDerivativeSeminorm (m + 1) f (HBEuclideanBall x δ) := by
  obtain ⟨C₀,hC₀,hbound⟩ := hb_config_uniform_bound hα heven hψ hθ hc hQ
  let D : ℝ := Fintype.card (HBDegreeIndex d m)
  let C := 1+C₀*D*((d:ℝ)+1)^(m+1)
  have hC : 0 < C := by dsimp [C,D]; positivity
  refine ⟨C,hC,?_⟩
  intro δ A ha f u hu x hx β hβ hf
  let S := HBDerivativeSeminorm (m+1) f (HBEuclideanBall x δ)
  by_cases hS : S = ⊤
  · change _ ≤ ENNReal.ofReal (C * δ ^ (m+1-HBOrder β)) * S
    rw [hS,ENNReal.mul_top (by exact (ENNReal.ofReal_pos.mpr (mul_pos hC (pow_pos ha.1 _))).ne')]
    exact le_top
  let M := S.toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  let B := hb_rescaled_data A x δ
  let f' : HBPoint d → ℝ := fun z => f (x+δ • z)
  let u' : HBPoint d → ℝ := fun z => u (x+δ • z)
  have hmaps : Set.MapsTo (fun z : HBPoint d => x+δ • z)
      (HBEuclideanBall 0 1) (HBEuclideanBall x δ) := by
    intro z hz
    change HBEuclideanDistance (x+δ • z) x < δ
    rw [hb_dist_affine,abs_of_pos ha.1]
    exact mul_lt_of_lt_one_right ha.1 hz
  have hf' : ContDiffOn ℝ (m+1) f' (HBEuclideanBall 0 1) :=
    hf.comp (by fun_prop) hmaps
  have hu' : HBIsCompactSWIMLS m α ψ 1 B (HBSampledValues B f') u' :=
    hb_rescaled_is_approximant hα heven hψ hQ ha hc x f u hu
  have hnorm (i : Fin B.K) (s : Fin (B.n i)) : HBNormalizedHomogeneous m (B.symbols i s) :=
    ha.2.2.2.2.2.2.1 _ _
  have hderiv (γ : HBMultiIndex d) (hγ : HBOrder γ = m+1)
      (z : HBPoint d) (hz : z ∈ HBEuclideanBall (0 : HBPoint d) 1) :
      |HBMultiDerivative γ f' z| ≤ δ^(m+1)*M := by
    have hle : ENNReal.ofReal |HBMultiDerivative γ f (x+δ • z)| ≤ S :=
      le_iSup_of_le ⟨γ,hγ⟩ (le_iSup_of_le ⟨x+δ • z,hmaps hz⟩ le_rfl)
    have hreal := ENNReal.toReal_mono hS hle
    rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hreal
    have he := congrFun (hb_multi_affine f x δ 1 γ) z
    simp only [one_mul] at he
    change HBMultiDerivative γ f' z = _ at he
    rw [he,hγ,abs_mul,abs_of_pos (pow_pos ha.1 _)]
    exact mul_le_mul_of_nonneg_left hreal (pow_nonneg ha.1.le _)
  have hscaled := hb_unit_error hd hψ (hb_rescaled_domain_open A x δ ha.2.1)
    (hb_rescaled_zero_mem A x δ hx) (hb_rescaled_injective A x ha.1 ha.2.2.2.1)
    hnorm (hb_rescaled_weights hα heven hψ hQ ha hc x) f' u' hu' hf' β hβ
    hC₀.le (mul_nonneg (pow_nonneg ha.1.le _) hM)
    (hb_rescaled_shape_bound ha hc x hx ⟨β,hβ⟩ hbound) hderiv
  have he := congrFun (hb_multi_affine (fun z => u z-f z) x δ 1 β) (0 : HBPoint d)
  simp only [one_mul,smul_zero,add_zero] at he
  change HBMultiDerivative β (fun z => u' z-f' z) 0 = _ at he
  rw [he,abs_mul,abs_of_pos (pow_pos ha.1 _)] at hscaled
  have hpow : δ^(m+1) = δ^HBOrder β * δ^(m+1-HBOrder β) := by
    rw [← pow_add,show HBOrder β+(m+1-HBOrder β) = m+1 by omega]
  rw [hpow] at hscaled
  have hs : |HBMultiDerivative β (fun z => u z - f z) x| ≤
      C₀*D*((d:ℝ)+1)^(m+1)*δ^(m+1-HBOrder β)*M := by
    apply (mul_le_mul_iff_right₀ (pow_pos ha.1 (HBOrder β))).mp
    convert hscaled using 1 <;> dsimp [D] <;> ring
  have hreal : |HBMultiDerivative β (fun z => u z - f z) x| ≤
      C*δ^(m+1-HBOrder β)*M := hs.trans (by
        apply mul_le_mul_of_nonneg_right _ hM
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg ha.1.le _)
        dsimp [C]
        linarith)
  have hen := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul (mul_nonneg hC.le (pow_nonneg ha.1.le _))] at hen
  change ENNReal.ofReal _ ≤ ENNReal.ofReal _ * ENNReal.ofReal S.toReal at hen
  rw [ENNReal.ofReal_toReal hS] at hen
  exact hen


theorem theorem_6_1_convergence : _root_.part1 :=
  by
    intro d m α ψ θ c₀ C_N Q hd hα he hψ hθ hc₀ hc hQ
    have hlocal : (∃ C : ℝ, 0 < C ∧
        ∀ (δ : ℝ) (A : HBCompactData d),
          HBCompactAdmissible m Q θ c₀ C_N δ A →
          ∀ (f u : HBPoint d → ℝ),
            HBIsCompactSWIMLS m α ψ δ A (HBSampledValues A f) u →
            ∀ x ∈ A.Ω, ∀ β : HBMultiIndex d, HBOrder β ≤ m →
              ContDiffOn ℝ (m + 1) f (HBEuclideanBall x δ) →
              ENNReal.ofReal |HBMultiDerivative β (fun z => u z - f z) x| ≤
                ENNReal.ofReal (C * δ ^ (m + 1 - HBOrder β)) *
                  HBDerivativeSeminorm (m + 1) f (HBEuclideanBall x δ)) := by
      exact hb_local_convergence hd hα he hψ hθ hc hQ
    refine ⟨?_, hlocal, ?_⟩
    · intro δ A ha
      have hw := hb_weight_assumptions hα he hψ hc hQ ha
      refine ⟨hw, fun y => hb_compact_approximant_exists ha.1 ha.2.2.2.1
        (fun i s => (ha.2.2.2.2.2.2.1 i s).1) hw y⟩
    · obtain ⟨C, hC, hbound⟩ := hlocal
      exact hb_global_of_local hC hbound

