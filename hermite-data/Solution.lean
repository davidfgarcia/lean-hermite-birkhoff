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

lemma hb_monomial_degree {d k : ℕ} (β : HBMultiIndex d) (h : HBOrder β ≤ k) :
    HBDegreeLE k (HBMonomial β) := by
  classical
  intro γ hg
  by_cases e : β = γ
  · simpa [← e] using h
  · exact (hg (by simp [HBMonomial, e])).elim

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

lemma hb_half_multilinear {d : ℕ} (β : HBMultiIndex d) :
    HBHalfOrder β < 1 ↔ ∀ j, β j ≤ 1 := by
  unfold HBHalfOrder
  constructor
  · intro h j
    have hj := Finset.single_le_sum (f := fun j : Fin d => β j / 2)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  · intro h
    have hsum : (∑ j : Fin d, β j / 2) = 0 := Finset.sum_eq_zero fun j _ => by
      have := h j
      omega
    omega

lemma hb_even_threshold (k α : ℕ) (h : α % 2 = 0) :
    k < α ↔ (if k % 2 = 1 then k + 1 else k + 2) ≤ α := by
  split_ifs <;> omega

lemma hb_laplacian_monomial_zero {d : ℕ} (β : HBMultiIndex d) (r : ℕ)
    (h : HBHalfOrder β < r) :
    HBIterate HBLaplacian r (HBMonomial β) = 0 := by
  classical
  apply hb_laplacian_iterate_half
  intro γ hg
  by_cases e : β = γ
  · simpa [← e] using h
  · exact (hg (by simp [HBMonomial, e])).elim

lemma hb_laplacian_degree_zero {d k α : ℕ} (q : HBPoly d)
    (hq : HBDegreeLE k q) (hk : k < α) (hα : α % 2 = 0) :
    HBIterate HBLaplacian (α / 2) q = 0 := by
  apply hb_laplacian_iterate_half
  intro β hβ
  have h₁ := hq β hβ
  have h₂ := hb_half_le_order β
  omega

lemma hb_first_member (S : HBSetting) (i : Fin S.K) (k : ℕ)
    (hh : HBHermite S i k) (hk : S.alpha ≤ k) (hd : 1 ≤ S.d) :
    HBMember S i (HBFirstSymbol S) := by
  apply (hh.2 _).2
  apply hb_monomial_degree
  unfold HBOrder
  let j : Fin S.d := ⟨0, by omega⟩
  have he (l : Fin S.d) : (if l.val = 0 then S.alpha else 0) =
      if l = j then S.alpha else 0 := by
    congr 1
    exact propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  simp_rw [he]
  simpa using hk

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

lemma hb_eval_smooth {d : ℕ} (p : HBPoly d) (n : ℕ) : ContDiff ℝ n (HBEval p) := by
  unfold HBEval Finsupp.sum
  apply ContDiff.sum
  intro β hβ
  apply contDiff_const.mul
  apply contDiff_prod
  intro j hj
  exact (contDiff_apply ℝ (fun _ : Fin d => ℝ) j).pow _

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

lemma hb_pair_congr {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (q : HBPoly d) {g h : HBPoint d → ℝ} (he : Set.EqOn g h U)
    {z : HBPoint d} (hz : z ∈ U) : HBPair q g z = HBPair q h z := by
  unfold HBPair Finsupp.sum
  exact Finset.sum_congr rfl fun β _ => by
    exact congrArg (fun a : ℝ => q β * a) (hb_multi_congr hU he β hz)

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

lemma hb_centered_coeff_linear {d m : ℕ} (z : HBPoint d) (β : HBDegreeIndex d m) (p : HBPoly d) :
    hb_centered_coeff z p β =
      Finsupp.linearCombination ℝ
        (fun γ : HBMultiIndex d => HBMultiDerivative β.val (fun x => ∏ j, x j ^ γ j) z /
          ∏ j, ((β.val j).factorial : ℝ)) p := by
  simp [hb_centered_coeff, hb_multi_eval, Finsupp.linearCombination_apply,
    smul_eq_mul, Finsupp.sum, Finset.sum_div, mul_div_assoc]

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

lemma hb_centered_mul_derivative_zero {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (γ β : HBMultiIndex d) (h : HBOrder β < HBOrder γ)
    (g : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U)
    (z : HBPoint d) (hz : z ∈ U) :
    HBMultiDerivative β (fun x => (∏ j, (x j - z j)^γ j) * g x) z = 0 := by
  generalize hn : HBOrder γ = n at h
  induction n using Nat.strong_induction_on generalizing γ β with
  | ind n ih =>
    have hγ : 0 < HBOrder γ := by omega
    obtain ⟨j,hj⟩ : ∃ j : Fin d, 0 < γ j := by
      by_contra! hh
      have hzero : HBOrder γ = 0 := Finset.sum_eq_zero fun j _ => by have := hh j; omega
      omega
    have he : (fun x => (∏ j, (x j - z j)^γ j) * g x) =
        fun x => (x j - z j) * ((∏ l, (x l - z l)^(hb_lower γ j l)) * g x) := by
      funext x
      rw [hb_centered_factor γ j hj z x, mul_assoc]
    rw [he, hb_multi_coord hU β _ (fun n => (hb_centered_smooth z _ n).contDiffOn.mul (hg n)) z hz j]
    by_cases hb : β j = 0
    · simp [hb]
    · have h₁ := hb_lower_order γ j hj
      have h₂ := hb_lower_order β j (by omega)
      rw [ih (HBOrder (hb_lower γ j)) (by omega) (hb_lower γ j) (hb_lower β j)
        rfl (by omega), mul_zero]

lemma hb_pair_centered_mul_zero {d k : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (q : HBPoly d) (hq : HBDegreeLE k q) (γ : HBMultiIndex d) (hγ : k < HBOrder γ)
    (g : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U)
    (z : HBPoint d) (hz : z ∈ U) :
    HBPair q (fun x => (∏ j, (x j - z j)^γ j) * g x) z = 0 := by
  unfold HBPair Finsupp.sum
  apply Finset.sum_eq_zero
  intro β hb
  simp only [hb_centered_mul_derivative_zero hU γ β
    (lt_of_le_of_lt (hq β (Finsupp.mem_support_iff.mp hb)) hγ) g hg z hz, mul_zero]

lemma hb_pair_centered_mul_zero' {d k : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (q : HBPoly d) (hq : HBDegreeLE k q) (γ : HBMultiIndex d) (hγ : k < HBOrder γ)
    (g : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U)
    (z : HBPoint d) (hz : z ∈ U) :
    HBPair q (fun x => g x * ∏ j, (x j - z j)^γ j) z = 0 := by
  simp_rw [mul_comm (g _)]
  exact hb_pair_centered_mul_zero hU q hq γ hγ g hg z hz

lemma hb_centered_fit_smooth (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S)
    (z : HBPoint S.d) (β : HBDegreeIndex S.d S.m) (n : ℕ) :
    ContDiffOn ℝ n (fun x => hb_centered_coeff z (hb_fit S y x) β) S.Ω := by
  simp_rw [hb_centered_coeff_linear, hb_fit, hb_coeff_poly, map_sum,
    Finsupp.linearCombination_single, smul_eq_mul]
  exact ContDiffOn.sum fun γ _ => (hb_solution_smooth S ha y (Sum.inr γ) n).mul contDiffOn_const

noncomputable def hb_hermite_comb (S : HBSetting) (i : Fin S.K) (k : ℕ)
    (hh : HBHermite S i k) (β : HBMultiIndex S.d) : Fin (S.n i) → ℝ := by
  classical
  exact if h : HBOrder β ≤ k then
    Classical.choose ((hh.2 _).2 (hb_monomial_degree β h)) else 0

lemma hb_hermite_comb_spec (S : HBSetting) (i : Fin S.K) (k : ℕ)
    (hh : HBHermite S i k) (β : HBMultiIndex S.d) (h : HBOrder β ≤ k) :
    HBCombine S i (hb_hermite_comb S i k hh β) = HBMonomial β := by
  classical
  unfold hb_hermite_comb
  rw [dite_eq_left h]
  exact Classical.choose_spec ((hh.2 _).2 (hb_monomial_degree β h))

noncomputable def hb_err_coeff (S : HBSetting) (i : Fin S.K) (k : ℕ)
    (hh : HBHermite S i k) (y : HBValues S) (β : HBDegreeIndex S.d S.m) (x : HBPoint S.d) : ℝ :=
  -(∑ s, hb_hermite_comb S i k hh β.val s * hb_solution S y x (Sum.inl ⟨i,s⟩)) /
    S.rho i x / ∏ j, ((β.val j).factorial : ℝ)

lemma hb_err_coeff_smooth (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) (k : ℕ)
    (hh : HBHermite S i k) (y : HBValues S) (β : HBDegreeIndex S.d S.m) (n : ℕ) :
    ContDiffOn ℝ n (hb_err_coeff S i k hh y β) S.Ω := by
  unfold hb_err_coeff
  apply ContDiffOn.div _ contDiffOn_const (fun _ _ => hb_factorial_ne_zero β.val)
  apply ContDiffOn.div _ ((ha.2.2.2.2.2.2.2.1 i).1 n)
    (fun x hx => ((ha.2.2.2.2.2.2.2.1 i).2 x hx).ne')
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro s _
  exact contDiffOn_const.mul (hb_solution_smooth S ha y (Sum.inl ⟨i,s⟩) n)

lemma hb_t_node_zero (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) :
    hb_t S i (S.nodes i) = 0 := by
  unfold hb_t
  have h : S.alpha / 2 ≠ 0 := by
    have h1 := ha.2.2.2.2.2.1
    have h2 := ha.2.2.2.2.2.2.1
    omega
  simp [zero_pow h]

lemma hb_fit_node_observation (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S)
    (i : Fin S.K) (s : Fin (S.n i)) : HBObservation S i s (hb_fit S y (S.nodes i)) = y i s := by
  have h := hb_fit_residual S ha y (ha.2.2.1 i) ⟨i,s⟩
  apply sub_eq_zero.mp
  simpa [hb_inv_weight, hb_t_node_zero S ha i] using h

lemma hb_centered_fit_low_diff (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K)
    (k : ℕ) (hh : HBHermite S i k) (y : HBValues S)
    (β : HBDegreeIndex S.d S.m) (hβ : HBOrder β.val ≤ k)
    {x : HBPoint S.d} (hx : x ∈ S.Ω) :
    hb_centered_coeff (S.nodes i) (hb_fit S y x) β -
      hb_centered_coeff (S.nodes i) (hb_fit S y (S.nodes i)) β =
      hb_t S i x * hb_err_coeff S i k hh y β x := by
  classical
  let c := hb_hermite_comb S i k hh β.val
  have hc := hb_hermite_comb_spec S i k hh β.val hβ
  have he (p : HBPoly S.d) : HBMultiDerivative β.val (HBEval p) (S.nodes i) =
      ∑ s, c s * HBObservation S i s p := by
    rw [← hb_pair_monomial, ← hc, hb_pair_combine]
    rfl
  simp only [hb_centered_coeff, he, hb_err_coeff]
  rw [← sub_div, ← Finset.sum_sub_distrib]
  have hr (s : Fin (S.n i)) : HBObservation S i s (hb_fit S y x) - y i s =
      -(hb_t S i x / S.rho i x * hb_solution S y x (Sum.inl ⟨i,s⟩)) :=
    hb_fit_residual S ha y hx ⟨i,s⟩
  simp_rw [← mul_sub, hb_fit_node_observation S ha y i, hr]
  simp only [mul_neg, Finset.sum_neg_distrib]
  have hh' : (∑ s : Fin (S.n i), c s *
        (hb_t S i x / S.rho i x * hb_solution S y x (Sum.inl ⟨i,s⟩))) =
      hb_t S i x / S.rho i x *
        ∑ s, c s * hb_solution S y x (Sum.inl ⟨i,s⟩) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hh']
  ring

noncomputable def hb_tau (S : HBSetting) (i : Fin S.K) (k : ℕ)
    (hh : HBHermite S i k) (y : HBValues S) (x : HBPoint S.d) : ℝ :=
  ∑ β ∈ Finset.univ.filter (fun β : HBDegreeIndex S.d S.m => HBOrder β.val ≤ k),
    hb_err_coeff S i k hh y β x * ∏ j, (x j - S.nodes i j)^β.val j

noncomputable def hb_high (S : HBSetting) (i : Fin S.K) (k : ℕ)
    (y : HBValues S) (x : HBPoint S.d) : ℝ :=
  ∑ β ∈ Finset.univ.filter (fun β : HBDegreeIndex S.d S.m => ¬ HBOrder β.val ≤ k),
    (hb_centered_coeff (S.nodes i) (hb_fit S y x) β -
      hb_centered_coeff (S.nodes i) (hb_fit S y (S.nodes i)) β) *
        ∏ j, (x j - S.nodes i j)^β.val j

lemma hb_tau_smooth (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) (k : ℕ)
    (hh : HBHermite S i k) (y : HBValues S) (n : ℕ) :
    ContDiffOn ℝ n (hb_tau S i k hh y) S.Ω := by
  unfold hb_tau
  apply ContDiffOn.sum
  intro β _
  exact (hb_err_coeff_smooth S ha i k hh y β n).mul (hb_centered_smooth _ _ n).contDiffOn

lemma hb_high_smooth (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) (k : ℕ)
    (y : HBValues S) (n : ℕ) : ContDiffOn ℝ n (hb_high S i k y) S.Ω := by
  unfold hb_high
  apply ContDiffOn.sum
  intro β _
  exact ((hb_centered_fit_smooth S ha y _ β n).sub contDiffOn_const).mul
    (hb_centered_smooth _ _ n).contDiffOn

lemma hb_high_pair_zero (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) (k : ℕ)
    (y : HBValues S) (q : HBPoly S.d) (hq : HBDegreeLE k q) :
    HBPair q (hb_high S i k y) (S.nodes i) = 0 := by
  unfold hb_high
  rw [hb_pair_sum ha.2.1 _ _ (fun β _ n =>
    ((hb_centered_fit_smooth S ha y _ β n).sub contDiffOn_const).mul
      (hb_centered_smooth _ _ n).contDiffOn) q (ha.2.2.1 i)]
  apply Finset.sum_eq_zero
  intro β hβ
  exact hb_pair_centered_mul_zero' ha.2.1 q hq β.val
    (by have := (Finset.mem_filter.mp hβ).2; omega) _
      (fun n => (hb_centered_fit_smooth S ha y _ β n).sub contDiffOn_const) _ (ha.2.2.1 i)

lemma hb_approximant_decomp (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) (k : ℕ)
    (hh : HBHermite S i k) (y : HBValues S) :
    Set.EqOn (hb_approximant S y) (fun x =>
      HBEval (hb_fit S y (S.nodes i)) x + hb_t S i x * hb_tau S i k hh y x +
        hb_high S i k y x) S.Ω := by
  classical
  intro x hx
  unfold hb_approximant hb_tau hb_high
  dsimp only
  rw [hb_centered_expand (S.nodes i) _ (hb_fit_degree S y x),
    hb_centered_expand (S.nodes i) _ (hb_fit_degree S y (S.nodes i))]
  rw [Finset.mul_sum]
  have he : ∑ β : HBDegreeIndex S.d S.m,
      (hb_centered_coeff (S.nodes i) (hb_fit S y x) β -
        hb_centered_coeff (S.nodes i) (hb_fit S y (S.nodes i)) β) *
          (∏ j, (x j - S.nodes i j)^β.val j) =
      (∑ β ∈ Finset.univ.filter (fun β : HBDegreeIndex S.d S.m => HBOrder β.val ≤ k),
        hb_t S i x * (hb_err_coeff S i k hh y β x * ∏ j, (x j - S.nodes i j)^β.val j)) +
      (∑ β ∈ Finset.univ.filter (fun β : HBDegreeIndex S.d S.m => ¬ HBOrder β.val ≤ k),
        (hb_centered_coeff (S.nodes i) (hb_fit S y x) β -
          hb_centered_coeff (S.nodes i) (hb_fit S y (S.nodes i)) β) *
            ∏ j, (x j - S.nodes i j)^β.val j) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun β : HBDegreeIndex S.d S.m => HBOrder β.val ≤ k)]
    congr 1
    apply Finset.sum_congr rfl
    intro β hβ
    rw [hb_centered_fit_low_diff S ha i k hh y β (Finset.mem_filter.mp hβ).2 hx]
    ring
  simp_rw [sub_mul, Finset.sum_sub_distrib] at he ⊢
  linarith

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

lemma hb_error_representation (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) (k : ℕ)
    (hh : HBHermite S i k) (y : HBValues S) (u : HBPoint S.d → ℝ) (hu : HBIsSWIMLS S y u)
    (q : HBPoly S.d) (hq : HBDegreeLE k q) :
    HBPair q u (S.nodes i) =
      HBPair q (HBEval (hb_fit S y (S.nodes i))) (S.nodes i) +
      HBPair (HBIterate HBLaplacian (S.alpha / 2) q) (hb_tau S i k hh y) (S.nodes i) := by
  have hz := ha.2.2.1 i
  rw [hb_pair_congr ha.2.1 q ((hb_approximant_eq S ha y u hu).trans
      (hb_approximant_decomp S ha i k hh y)) hz]
  let f := HBEval (hb_fit S y (S.nodes i))
  let g := fun x => hb_t S i x * hb_tau S i k hh y x
  have hf (n : ℕ) : ContDiffOn ℝ n f S.Ω := (hb_eval_smooth _ n).contDiffOn
  have hg (n : ℕ) : ContDiffOn ℝ n g S.Ω :=
    (hb_t_smooth S i n).contDiffOn.mul (hb_tau_smooth S ha i k hh y n)
  change HBPair q (fun x => (f x + g x) + hb_high S i k y x) (S.nodes i) = _
  rw [hb_pair_add ha.2.1 _ _ (fun n => (hf n).add (hg n))
    (hb_high_smooth S ha i k y) q hz, hb_high_pair_zero S ha i k y q hq, add_zero,
    hb_pair_add ha.2.1 f g hf hg q hz]
  congr 1
  exact hb_pair_radial_iterate ha.2.1 (S.alpha / 2) q _ (hb_tau_smooth S ha i k hh y) _ hz

lemma hb_frozen_reproduces (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K)
    (y : HBValues S) (q : HBPoly S.d) (c : Fin (S.n i) → ℝ)
    (hc : HBCombine S i c = q) :
    HBPair q (HBEval (hb_fit S y (S.nodes i))) (S.nodes i) = ∑ s, c s * y i s := by
  rw [← hc, hb_pair_combine]
  exact Finset.sum_congr rfl fun s _ => congrArg (c s * ·) (hb_fit_node_observation S ha y i s)

lemma hb_reproduces_harmonic (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) (k : ℕ)
    (hh : HBHermite S i k) (y : HBValues S) (u : HBPoint S.d → ℝ) (hu : HBIsSWIMLS S y u)
    (q : HBPoly S.d) (hq : HBMember S i q) (hl : HBIterate HBLaplacian (S.alpha / 2) q = 0) :
    HBReproduced S y u i q := by
  refine ⟨hq, fun c hc => ?_⟩
  rw [hb_error_representation S ha i k hh y u hu q ((hh.2 q).mp hq), hl,
    hb_frozen_reproduces S ha i y q c hc]
  simp [HBPair]

def hb_axis_power {d : ℕ} (j : Fin d) (n : ℕ) : HBMultiIndex d :=
  fun l => if l = j then n else 0

lemma hb_laplacian_axis_power {d : ℕ} (j : Fin d) (n : ℕ) (a : ℝ) (hn : 2 ≤ n) :
    HBLaplacian (Finsupp.single (hb_axis_power j n) a) =
      Finsupp.single (hb_axis_power j (n-2)) (a * (n : ℝ) * ((n-1 : ℕ) : ℝ)) := by
  classical
  rw [hb_laplacian_eq, Finset.sum_eq_single j]
  · rw [hb_second_symbol_partial]
    unfold HBSecondSymbolPartial
    simp only [hb_axis_power, ite_true, ite_eq_left hn]
    congr 1
    funext l
    by_cases h : l = j <;> simp [hb_axis_power, h]
  · intro l _ hl
    rw [hb_second_symbol_partial]
    simp [HBSecondSymbolPartial, hb_axis_power, hl]
  · simp

lemma hb_laplacian_axis_iterate {d : ℕ} (j : Fin d) (r : ℕ) (a : ℝ) :
    HBIterate HBLaplacian r (Finsupp.single (hb_axis_power j (2*r)) a) =
      Finsupp.single (0 : HBMultiIndex d) (a * ((2*r).factorial : ℝ)) := by
  induction r generalizing a with
  | zero =>
    simp [HBIterate]
    congr 1
    funext l
    simp [hb_axis_power]
  | succ r ih =>
    have he (q : HBPoly d) : HBIterate HBLaplacian (r + 1) q =
        HBIterate HBLaplacian r (HBLaplacian q) := by
      clear ih
      induction r with
      | zero => rfl
      | succ r hr => exact congrArg HBLaplacian hr
    rw [he, hb_laplacian_axis_power j _ a (by omega),
      show 2 * (r+1) - 2 = 2*r by omega, ih]
    congr 1
    rw [show 2 * (r + 1) = 2*r+2 by omega]
    rw [Nat.factorial_succ, Nat.factorial_succ]
    rw [show 2*r+2-1 = 2*r+1 by omega]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring

lemma hb_laplacian_first_symbol (S : HBSetting) (ha : HBAssumptions S) :
    HBIterate HBLaplacian (S.alpha / 2) (HBFirstSymbol S) =
      Finsupp.single (0 : HBMultiIndex S.d) (S.alpha.factorial : ℝ) := by
  classical
  let j : Fin S.d := ⟨0, by have := ha.1; omega⟩
  have he : (fun l : Fin S.d => if l.val = 0 then S.alpha else 0) = hb_axis_power j S.alpha := by
    funext l
    simp only [hb_axis_power]
    congr 1
    exact propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  unfold HBFirstSymbol HBMonomial
  rw [he]
  have hα : 2 * (S.alpha / 2) = S.alpha := by
    have := ha.2.2.2.2.2.2.1
    omega
  simpa only [hα, one_mul] using hb_laplacian_axis_iterate j (S.alpha/2) 1

lemma hb_pair_constant {d : ℕ} (a : ℝ) (g : HBPoint d → ℝ) (z : HBPoint d) :
    HBPair (Finsupp.single (0 : HBMultiIndex d) a) g z = a * g z := by
  rw [← hb_pair_linear_apply]
  simp only [hb_pair_linear, Finsupp.linearCombination_single, smul_eq_mul]
  congr 1
  unfold HBMultiDerivative
  generalize List.ofFn (fun j : Fin d => j) = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    simpa only [List.foldl_cons, Pi.zero_apply, HBIterate] using ih

lemma hb_order_zero {d : ℕ} : HBOrder (0 : HBMultiIndex d) = 0 := by simp [HBOrder]

lemma hb_tau_node (S : HBSetting) (i : Fin S.K) (k : ℕ)
    (hh : HBHermite S i k) (y : HBValues S) :
    hb_tau S i k hh y (S.nodes i) =
      -(∑ s, hb_hermite_comb S i k hh 0 s * hb_solution S y (S.nodes i) (Sum.inl ⟨i,s⟩)) /
        S.rho i (S.nodes i) := by
  classical
  let β0 : HBDegreeIndex S.d S.m := ⟨0, by simp [hb_order_zero]⟩
  unfold hb_tau
  rw [Finset.sum_eq_single β0]
  · simp [β0, hb_err_coeff]
  · intro β _ hβ
    have h : β.val ≠ 0 := fun h => hβ (Subtype.ext h)
    obtain ⟨j,hj⟩ : ∃ j, β.val j ≠ 0 := by
      by_contra! hh
      exact h (funext hh)
    have he : (∏ j, (S.nodes i j - S.nodes i j)^β.val j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    rw [he, mul_zero]
  · intro h
    exact (h (by simp [β0, hb_order_zero])).elim

noncomputable def hb_other_matrix (S : HBSetting) (i : Fin S.K) :
    Matrix (HBRow S) (HBDegreeIndex S.d S.m) ℝ :=
  fun o β => if o.1 ≠ i then hb_obs_matrix S o β else 0

lemma hb_other_matrix_ker (S : HBSetting) (i : Fin S.K) (ho : HBOtherUnisolvent S i)
    (c : HBDegreeIndex S.d S.m → ℝ) (hc : (hb_other_matrix S i).mulVec c = 0) : c = 0 := by
  classical
  have hp := ho (hb_coeff_poly c) (hb_coeff_poly_degree c)
    (fun j h s => by
      have he := congrFun hc ⟨j,s⟩
      have hh : (hb_other_matrix S i).mulVec c ⟨j,s⟩ =
          (hb_obs_matrix S).mulVec c ⟨j,s⟩ := by simp [Matrix.mulVec, dotProduct, hb_other_matrix, h]
      simpa [hh, hb_obs_matrix_apply] using he)
  funext β
  have he := congrArg (fun p : HBPoly S.d => p β.val) hp
  simpa [hb_coeff_poly_apply, β.property] using he

lemma hb_other_matrix_transpose_surjective (S : HBSetting) (i : Fin S.K)
    (ho : HBOtherUnisolvent S i) :
    Function.Surjective (hb_other_matrix S i).transpose.mulVec := by
  have hinj : Function.Injective (hb_other_matrix S i).mulVec := by
    intro c d h
    apply sub_eq_zero.mp
    apply hb_other_matrix_ker S i ho
    rw [Matrix.mulVec_sub, h, sub_self]
  have h := (Matrix.mulVec_injective_iff.mp hinj).vecMul_surjective
  intro b
  obtain ⟨v,hv⟩ := h b
  exact ⟨v, by rw [Matrix.mulVec_transpose]; exact hv⟩

lemma hb_node_multiplier_realize (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K)
    (ho : HBOtherUnisolvent S i) (v : Fin (S.n i) → ℝ) :
    ∃ y : HBValues S, y i = 0 ∧
      ∀ s, hb_solution S y (S.nodes i) (Sum.inl ⟨i,s⟩) = v s := by
  classical
  let a : HBRow S → ℝ := fun o => if h : o.1 = i then v (h ▸ o.2) else 0
  obtain ⟨w, hw⟩ := hb_other_matrix_transpose_surjective S i ho
    (- (hb_obs_matrix S).transpose.mulVec a)
  let b : HBRow S → ℝ := a + fun o => if o.1 ≠ i then w o else 0
  have hb : (hb_obs_matrix S).transpose.mulVec b = 0 := by
    rw [show b = a + (fun o => if o.1 ≠ i then w o else 0) by rfl, Matrix.mulVec_add]
    have h : (hb_obs_matrix S).transpose.mulVec (fun o => if o.1 ≠ i then w o else 0) =
        (hb_other_matrix S i).transpose.mulVec w := by
      ext β
      unfold Matrix.mulVec dotProduct
      apply Finset.sum_congr rfl
      intro o _
      by_cases h : o.1 ≠ i <;> simp [hb_other_matrix, h]
    rw [h, hw, add_neg_cancel]
  let y : HBValues S := fun j s => hb_inv_weight S (S.nodes i) ⟨j,s⟩ * b ⟨j,s⟩
  have hy : y i = 0 := by
    funext s
    simp [y, hb_inv_weight, hb_t_node_zero S ha i]
  let t : HBSystemIndex S → ℝ := Sum.elim b 0
  have ht : (hb_system S (S.nodes i)).mulVec t = hb_system_rhs S y := by
    rw [hb_system_mulVec]
    funext o
    cases o with
    | inl o => simp [t, hb_system_rhs, y, Matrix.mulVec, dotProduct]
    | inr β => exact congrFun hb β
  have he : hb_solution S y (S.nodes i) = t := by
    apply sub_eq_zero.mp
    apply hb_system_ker S ha (ha.2.2.1 i)
    rw [Matrix.mulVec_sub, hb_solution_eq S ha y (ha.2.2.1 i), ht, sub_self]
  refine ⟨y, hy, fun s => ?_⟩
  rw [he]
  simp [t, b, a]

noncomputable def hb_system_rhs_linear (S : HBSetting) :
    HBValues S →ₗ[ℝ] (HBSystemIndex S → ℝ) where
  toFun := hb_system_rhs S
  map_add' y y' := by
    funext o
    cases o <;> simp [hb_system_rhs]
  map_smul' a y := by
    funext o
    cases o <;> simp [hb_system_rhs]

noncomputable def hb_solution_linear (S : HBSetting) (x : HBPoint S.d) :
    HBValues S →ₗ[ℝ] (HBSystemIndex S → ℝ) := by
  classical
  exact ((hb_system S x).det)⁻¹ • ((hb_system S x).cramer.comp (hb_system_rhs_linear S))

lemma hb_solution_linear_apply (S : HBSetting) (x : HBPoint S.d) (y : HBValues S) :
    hb_solution_linear S x y = hb_solution S y x := by
  simp [hb_solution_linear, hb_solution, hb_system_rhs_linear]

noncomputable def hb_tau_node_linear (S : HBSetting) (i : Fin S.K) (k : ℕ)
    (hh : HBHermite S i k) : HBValues S →ₗ[ℝ] ℝ where
  toFun y := hb_tau S i k hh y (S.nodes i)
  map_add' y y' := by
    simp only [hb_tau_node, ← hb_solution_linear_apply, map_add, Pi.add_apply,
      mul_add, Finset.sum_add_distrib, neg_add, add_div]
  map_smul' a y := by
    simp only [hb_tau_node, ← hb_solution_linear_apply, map_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    simp_rw [mul_left_comm (hb_hermite_comb S i k hh 0 _) a]
    rw [← Finset.mul_sum]
    ring

noncomputable def hb_extend_other (S : HBSetting) (i : Fin S.K) :
    HBOtherValues S i →ₗ[ℝ] HBValues S where
  toFun z j := if h : j = i then 0 else z ⟨j,h⟩
  map_add' x y := by
    funext j
    by_cases h : j = i <;> simp [h]
  map_smul' a x := by
    funext j
    by_cases h : j = i <;> simp [h]

noncomputable def hb_base_data (S : HBSetting) (i : Fin S.K) (a : Fin (S.n i) → ℝ) :
    HBValues S := fun j => if h : j = i then fun s => a (h ▸ s) else 0

lemma hb_data_split (S : HBSetting) (i : Fin S.K) (a : Fin (S.n i) → ℝ)
    (y : HBValues S) (hy : y i = a) :
    y = hb_base_data S i a + hb_extend_other S i (HBRestrictOther S i y) := by
  funext j s
  by_cases h : j = i
  · subst j
    simp [hb_base_data, hb_extend_other, hy]
  · simp [hb_base_data, hb_extend_other, HBRestrictOther, h]

lemma hb_tau_node_linear_apply (S : HBSetting) (i : Fin S.K) (k : ℕ)
    (hh : HBHermite S i k) (y : HBValues S) :
    hb_tau_node_linear S i k hh y = hb_tau S i k hh y (S.nodes i) := by
  simp [hb_tau_node_linear]

lemma hb_hermite_comb_zero_ne_zero (S : HBSetting) (i : Fin S.K) (k : ℕ)
    (hh : HBHermite S i k) :
    hb_hermite_comb S i k hh 0 ≠ 0 := by
  intro h
  have he := hb_hermite_comb_spec S i k hh 0 (by simp [hb_order_zero])
  rw [h] at he
  have hz : HBCombine S i 0 = 0 := by simp [HBCombine]
  rw [hz] at he
  have h0 := congrArg (fun p : HBPoly S.d => p 0) he
  simp [HBMonomial] at h0

lemma hb_other_tau_ne_zero (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) (k : ℕ)
    (hh : HBHermite S i k) (ho : HBOtherUnisolvent S i) :
    (hb_tau_node_linear S i k hh).comp (hb_extend_other S i) ≠ 0 := by
  let c := hb_hermite_comb S i k hh 0
  have hc : c ≠ 0 := hb_hermite_comb_zero_ne_zero S i k hh
  obtain ⟨y,hy,hs⟩ := hb_node_multiplier_realize S ha i ho c
  have hsum : (∑ s, c s * c s) ≠ 0 := by
    intro h
    apply hc
    funext s
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => mul_self_nonneg (c s))).mp h s
      (Finset.mem_univ s)
    exact (mul_eq_zero.mp he).elim id id
  have hτ : hb_tau S i k hh y (S.nodes i) ≠ 0 := by
    rw [hb_tau_node]
    simp_rw [hs]
    exact div_ne_zero (neg_ne_zero.mpr hsum) ((ha.2.2.2.2.2.2.2.1 i).2 _ (ha.2.2.1 i)).ne'
  have hy' : y = hb_extend_other S i (HBRestrictOther S i y) := by
    have he := hb_data_split S i 0 y hy
    have h0 : hb_base_data S i 0 = 0 := by
      funext j s
      by_cases h : j = i <;> simp [hb_base_data, h]
    simpa [h0] using he
  intro h
  apply hτ
  have h0 := DFunLike.congr_fun h (HBRestrictOther S i y)
  change hb_tau_node_linear S i k hh (hb_extend_other S i (HBRestrictOther S i y)) = 0 at h0
  rw [← hy', hb_tau_node_linear_apply] at h0
  exact h0

lemma hb_first_symbol_error (S : HBSetting) (ha : HBAssumptions S)
    (i : Fin S.K) (k : ℕ) (hh : HBHermite S i k) (hk : S.alpha ≤ k)
    (y : HBValues S) (u : HBPoint S.d → ℝ) (hu : HBIsSWIMLS S y u)
    (ht : hb_tau S i k hh y (S.nodes i) ≠ 0) :
    ¬ HBReproduced S y u i (HBFirstSymbol S) := by
  intro hr
  have hq := hb_first_member S i k hh hk ha.1
  obtain ⟨c,hc⟩ := hq
  have he := hr.2 c hc
  rw [hb_error_representation S ha i k hh y u hu _ ((hh.2 _).1 ⟨c,hc⟩),
    hb_frozen_reproduces S ha i y _ c hc, hb_laplacian_first_symbol S ha,
    hb_pair_constant] at he
  have h0 : (S.alpha.factorial : ℝ) * hb_tau S i k hh y (S.nodes i) = 0 := by linarith
  exact ht ((mul_eq_zero.mp h0).resolve_left (by positivity))

lemma hb_sharpness (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) (k : ℕ)
    (hh : HBHermite S i k) (ho : HBOtherUnisolvent S i) (hk : S.alpha ≤ k)
    (a : Fin (S.n i) → ℝ) :
    ∃ (L : HBOtherValues S i →ₗ[ℝ] ℝ) (b : ℝ), L ≠ 0 ∧
      ∀ y : HBValues S, y i = a → L (HBRestrictOther S i y) ≠ b →
        ∀ u : HBPoint S.d → ℝ, HBIsSWIMLS S y u →
          ¬ HBReproduced S y u i (HBFirstSymbol S) := by
  let T := hb_tau_node_linear S i k hh
  let L := T.comp (hb_extend_other S i)
  let b := -T (hb_base_data S i a)
  refine ⟨L,b,hb_other_tau_ne_zero S ha i k hh ho, ?_⟩
  intro y hy hne u hu
  apply hb_first_symbol_error S ha i k hh hk y u hu
  intro ht
  have h0 : T y = 0 := ht
  have he := hb_data_split S i a y hy
  rw [he, map_add] at h0
  apply hne
  change T (hb_extend_other S i (HBRestrictOther S i y)) = -T (hb_base_data S i a)
  linarith


theorem result1 : _root_.part1 :=
  by
    intro S i k ha hh y
    have hα := ha.2.2.2.2.2.2.1
    constructor
    · exact ⟨hb_approximant S y, hb_approximant_spec S ha y⟩
    · intro u hu
      have hmain : ∀ q : HBPoly S.d, HBMember S i q →
          HBIterate HBLaplacian (S.alpha / 2) q = 0 → HBReproduced S y u i q := by
        exact hb_reproduces_harmonic S ha i k hh y u hu
      refine ⟨hmain, ?_, ?_, hb_even_threshold k S.alpha hα, ?_⟩
      · intro β hb hhalf
        exact hmain _ ((hh.2 _).2 (hb_monomial_degree β hb))
          (hb_laplacian_monomial_zero β _ hhalf)
      · intro hk q hq
        exact hmain q hq (hb_laplacian_degree_zero q ((hh.2 q).1 hq) hk hα)
      · intro htwo β _
        rw [htwo]
        exact hb_half_multilinear β


theorem result2 : _root_.part2 :=
  by
    intro S i k ha ho hh
    have hex (y : HBValues S) : ∃ u : HBPoint S.d → ℝ, HBIsSWIMLS S y u :=
      (result1 S i k ha hh y).1
    have hsharp : S.alpha ≤ k →
        ∀ a : Fin (S.n i) → ℝ,
          ∃ (L : HBOtherValues S i →ₗ[ℝ] ℝ) (b : ℝ),
            L ≠ 0 ∧
            ∀ y : HBValues S, y i = a → L (HBRestrictOther S i y) ≠ b →
              ∀ u : HBPoint S.d → ℝ, HBIsSWIMLS S y u →
                ¬ HBReproduced S y u i (HBFirstSymbol S) := by
      exact hb_sharpness S ha i k hh ho
    refine ⟨hex, hsharp, ?_⟩
    constructor
    · intro hk y u hu
      exact ((result1 S i k ha hh y).2 u hu).2.2.1 hk
    · intro hr
      by_contra! hk
      classical
      obtain ⟨L, b, hL, hhL⟩ := hsharp hk 0
      have hne : ∃ z : HBOtherValues S i, L z ≠ b := by
        by_contra! h
        apply hL
        apply LinearMap.ext
        intro z
        have hz := h z
        have h0 := h 0
        simpa using hz.trans h0.symm
      obtain ⟨z, hz⟩ := hne
      let y : HBValues S := fun j => if h : j = i then 0 else z ⟨j, h⟩
      have hy : y i = 0 := by simp [y]
      have hyz : HBRestrictOther S i y = z := by
        funext j
        simp [HBRestrictOther, y, j.property]
      obtain ⟨u, hu⟩ := hex y
      exact hhL y hy (by rwa [hyz]) u hu
        (hr y u hu _ (hb_first_member S i k hh hk ha.1))

