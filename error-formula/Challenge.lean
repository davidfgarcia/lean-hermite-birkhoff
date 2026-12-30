module

public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true

open scoped BigOperators

/-- The space $\mathbb R^d$, as functions from a $d$-element index set to $\mathbb R$. For $d=0$ it is a
single point. -/
abbrev HBPoint (d : ℕ) := Fin d → ℝ

/-- The set $\mathbb N^d$ of multi-indices, with $0$ allowed as an entry. -/
abbrev HBMultiIndex (d : ℕ) := Fin d → ℕ

/-- Real polynomials in $d$ variables, stored as finitely supported families of coefficients indexed by
$\mathbb N^d$. -/
abbrev HBPoly (d : ℕ) := HBMultiIndex d →₀ ℝ

/-- The $n$-fold iterate $f^n(a)$ of a map $f:A\to A$ applied to $a$, with $f^0(a)=a$. -/
def HBIterate {A : Type} (f : A → A) : ℕ → A → A
  | 0, a => a
  | n + 1, a => f (HBIterate f n a)

/-- The order $|\beta|=\sum_j\beta_j$ of a multi-index. -/
def HBOrder {d : ℕ} (β : HBMultiIndex d) : ℕ :=
  ∑ j : Fin d, β j

/-- The polynomial $p$ has total degree at most $k$, meaning that every $\beta$ with $p_\beta\ne0$
satisfies $|\beta|\le k$. The zero polynomial satisfies this for every $k$. -/
def HBDegreeLE {d : ℕ} (k : ℕ) (p : HBPoly d) : Prop :=
  ∀ β, p β ≠ 0 → HBOrder β ≤ k

/-- The value $p(x)=\sum_\beta p_\beta\prod_jx_j^{\beta_j}$ of a polynomial at a point, with the
convention $0^0=1$. -/
noncomputable def HBEval {d : ℕ} (p : HBPoly d) (x : HBPoint d) : ℝ :=
  p.sum (fun β a => a * ∏ j : Fin d, x j ^ β j)

/-- The partial derivative of $g$ in the $j$-th coordinate, defined as the derivative at $t=0$ of
$t\mapsto g(x+te_j)$. It is $0$ where that derivative does not exist. -/
noncomputable def HBPartial {d : ℕ} (j : Fin d) (g : HBPoint d → ℝ) : HBPoint d → ℝ :=
  fun x => deriv (fun t : ℝ => g (fun l => x l + if l = j then t else 0)) 0

/-- The iterated partial derivative $D^\beta g$, computed by differentiating $\beta_1$ times in the
first variable, then $\beta_2$ times in the second, and so on. Any one-variable derivative that does
not exist is given the value $0$. -/
noncomputable def HBMultiDerivative {d : ℕ} (β : HBMultiIndex d) (g : HBPoint d → ℝ) : HBPoint d → ℝ :=
  (List.ofFn (fun j : Fin d => j)).foldl
    (fun h j => HBIterate (HBPartial j) (β j) h) g

/-- The number $q(D)g(x)=\sum_\beta q_\beta D^\beta g(x)$, obtained by applying to $g$ the
constant-coefficient differential operator with symbol $q$ and evaluating at $x$. No factor such as
$\beta!$ or a power of $\mathrm i$ is inserted, and derivatives that do not exist count as $0$. -/
noncomputable def HBPair {d : ℕ} (q : HBPoly d) (g : HBPoint d → ℝ) (x : HBPoint d) : ℝ :=
  q.sum (fun β a => a * HBMultiDerivative β g x)

/-- The second partial derivative $\partial_j^2(a\xi^\beta)=a\beta_j(\beta_j-1)\xi^{\beta-2e_j}$ of a
monomial when $\beta_j\ge2$, and $0$ otherwise. -/
noncomputable def HBSecondSymbolPartial {d : ℕ} (j : Fin d) (β : HBMultiIndex d) (a : ℝ) : HBPoly d := by
  classical
  exact if 2 ≤ β j then
    Finsupp.single (fun l : Fin d => if l = j then β l - 2 else β l)
      (a * (β j : ℝ) * ((β j - 1 : ℕ) : ℝ))
    else 0

/-- The usual Laplacian $\Delta q=\sum_j\partial_j^2q$ of a polynomial, computed coefficient by
coefficient. -/
noncomputable def HBLaplacian {d : ℕ} (q : HBPoly d) : HBPoly d := by
  classical
  exact ∑ β ∈ q.support, ∑ j : Fin d, HBSecondSymbolPartial j β (q β)

/-- A record of raw data: natural numbers $d,m,K,\alpha$, sizes $n_1,\dots,n_K\in\mathbb N$, a set
$\Omega\subseteq\mathbb R^d$, nodes $x_1,\dots,x_K\in\mathbb R^d$, polynomials $q_{i,s}$ for $1\le
s\le n_i$, and functions $\rho_i:\mathbb R^d\to\mathbb R$. The record itself imposes no conditions
on these data. -/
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

/-- The space of data vectors $y=(y_{i,s})$ with one real number for each node index $i$ and each $1\le
s\le n_i$. -/
abbrev HBValues (S : HBSetting) := (i : Fin S.K) → Fin (S.n i) → ℝ

/-- The space $\prod_{j\ne i}\mathbb R^{n_j}$ of data vectors at all nodes except node $i$. -/
abbrev HBOtherValues (S : HBSetting) (i : Fin S.K) :=
  (j : {j : Fin S.K // j ≠ i}) → Fin (S.n j.val) → ℝ

/-- The number $\lambda_{i,s}(p)=q_{i,s}(D)p(x_i)$, that is, the differential operator with symbol
$q_{i,s}$ applied to the polynomial $p$ and evaluated at the node $x_i$. -/
noncomputable def HBObservation (S : HBSetting) (i : Fin S.K) (s : Fin (S.n i)) (p : HBPoly S.d) : ℝ :=
  HBPair (S.symbols i s) (HBEval p) (S.nodes i)

/-- The linear combination $\sum_{s=1}^{n_i}c_sq_{i,s}$ of the symbols at node $i$. It is $0$ when
$n_i=0$. -/
noncomputable def HBCombine (S : HBSetting) (i : Fin S.K) (c : Fin (S.n i) → ℝ) : HBPoly S.d :=
  ∑ s : Fin (S.n i), c s • S.symbols i s

/-- The polynomial $q$ lies in the real linear span $Q_i$ of the symbols $q_{i,1},\dots,q_{i,n_i}$ at
node $i$. -/
def HBMember (S : HBSetting) (i : Fin S.K) (q : HBPoly S.d) : Prop :=
  ∃ c : Fin (S.n i) → ℝ, HBCombine S i c = q

/-- The standing hypotheses on the data. They say that $d\ge1$, $\Omega$ is open, the nodes are distinct
and lie in $\Omega$, every $q_{i,s}$ has degree at most $m$, $\alpha$ is positive and even, and each
$\rho_i$ is $C^r$ on $\Omega$ for every natural number $r$ and strictly positive there. They also
say that for each $i$ the family $(q_{i,s})_s$ is linearly independent over $\mathbb R$, and that a
polynomial $p$ of degree at most $m$ with $q_{i,s}(D)p(x_i)=0$ for all $i,s$ is zero. -/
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

/-- A polynomial $p$ of degree at most $m$ with $q_{j,s}(D)p(x_j)=0$ for all $j\ne i$ and all $s$ must
be zero. -/
def HBOtherUnisolvent (S : HBSetting) (i : Fin S.K) : Prop :=
  ∀ p : HBPoly S.d, HBDegreeLE S.m p →
    (∀ j : Fin S.K, j ≠ i → ∀ s : Fin (S.n j), HBObservation S j s p = 0) → p = 0

/-- The weight $w_i(x)=\rho_i(x)/\big(\sum_j(x_j-(x_i)_j)^2\big)^{\alpha/2}$, where $(x_i)_j$ is the
$j$-th coordinate of the node $x_i$ and $\alpha/2$ is rounded down in $\mathbb N$. For positive even
$\alpha$ it equals $\rho_i(x)/|x-x_i|^\alpha$ away from the node, and it is $0$ at $x=x_i$ because
Lean sets $a/0=0$. -/
noncomputable def HBWeight (S : HBSetting) (i : Fin S.K) (x : HBPoint S.d) : ℝ :=
  S.rho i x / ((∑ j : Fin S.d, (x j - S.nodes i j) ^ 2) ^ (S.alpha / 2))

/-- The weighted sum of squares $J_x(p)=\sum_iw_i(x)\sum_s(\lambda_{i,s}(p)-y_{i,s})^2$, with the
weights of HBWeight. -/
noncomputable def HBObjective (S : HBSetting) (y : HBValues S) (x : HBPoint S.d) (p : HBPoly S.d) : ℝ :=
  ∑ i : Fin S.K, HBWeight S i x *
    (∑ s : Fin (S.n i), (HBObservation S i s p - y i s) ^ 2)

/-- The function $u$ is $C^r$ on $\Omega$ for every natural number $r$, and for every $x\in\Omega$ that
is not a node there is a polynomial $p$ of degree at most $m$ that minimises the weighted objective
at $x$ among such polynomials and satisfies $u(x)=p(x)$. At the nodes only the smoothness is
required, and outside $\Omega$ nothing is required. -/
def HBIsSWIMLS (S : HBSetting) (y : HBValues S) (u : HBPoint S.d → ℝ) : Prop :=
  (∀ r : ℕ, ContDiffOn ℝ r u S.Ω) ∧
  (∀ x ∈ S.Ω, (∀ j : Fin S.K, x ≠ S.nodes j) →
    ∃ p : HBPoly S.d, HBDegreeLE S.m p ∧
      (∀ v : HBPoly S.d, HBDegreeLE S.m v →
        HBObjective S y x p ≤ HBObjective S y x v) ∧
      u x = HBEval p x)

/-- The polynomial $q$ lies in the span of the symbols at node $i$, and $q(D)u(x_i)=\sum_sc_sy_{i,s}$
for every choice of real coefficients with $\sum_sc_sq_{i,s}=q$. -/
def HBReproduced (S : HBSetting) (y : HBValues S) (u : HBPoint S.d → ℝ) (i : Fin S.K) (q : HBPoly S.d) : Prop :=
  HBMember S i q ∧
  (∀ c : Fin (S.n i) → ℝ, HBCombine S i c = q →
    HBPair q u (S.nodes i) = ∑ s : Fin (S.n i), c s * y i s)

/-- The map that drops the block $y_i$ from a data vector $y$ and keeps the blocks $y_j$ with $j\ne i$. -/
def HBRestrictOther (S : HBSetting) (i : Fin S.K) (y : HBValues S) : HBOtherValues S i :=
  fun j => y j.val

/-- The total degree of a polynomial, that is, the largest $|\beta|$ with a nonzero coefficient. The
zero polynomial has degree $0$ here. -/
noncomputable def HBDegree {d : ℕ} (q : HBPoly d) : ℕ :=
  q.support.sup HBOrder

/-- The usual partial derivative $\partial^\gamma q$ of a polynomial, given by
$\sum_{\beta\ge\gamma}q_\beta\frac{\beta!}{(\beta-\gamma)!}\xi^{\beta-\gamma}$. -/
noncomputable def HBMultiSymbolPartial {d : ℕ} (γ : HBMultiIndex d) (q : HBPoly d) : HBPoly d := by
  classical
  exact q.sum (fun β a => if ∀ j : Fin d, γ j ≤ β j then
    Finsupp.single (fun j => β j - γ j)
      (a * ∏ j : Fin d, ((β j).factorial : ℝ) / (((β j - γ j).factorial : ℕ) : ℝ))
    else 0)

/-- Every partial derivative $\partial^\gamma q$, for every $\gamma\in\mathbb N^d$ including $\gamma=0$,
lies in the span of the symbols at node $i$. -/
noncomputable def HBDerivativeClosed (S : HBSetting) (i : Fin S.K) (q : HBPoly S.d) : Prop :=
  ∀ γ : HBMultiIndex S.d, HBMember S i (HBMultiSymbolPartial γ q)

/-- The span of the symbols at node $i$ is closed under all partial derivatives $\partial^\gamma$ of
polynomials. -/
def HBDInvariant (S : HBSetting) (i : Fin S.K) : Prop :=
  ∀ q : HBPoly S.d, HBMember S i q → HBDerivativeClosed S i q

/-- The space of real bilinear forms on the space of all real polynomials in $d$ variables. Neither
symmetry nor positivity is included. -/
abbrev HBInner (d : ℕ) := HBPoly d →ₗ[ℝ] (HBPoly d →ₗ[ℝ] ℝ)

/-- The bilinear form $G$ satisfies $G(p,q)=G(q,p)$ for all $p,q$ of degree at most $m$, and $G(p,p)>0$
for all nonzero $p$ of degree at most $m$. Nothing is required for polynomials of higher degree. -/
def HBInnerOK (S : HBSetting) (G : HBInner S.d) : Prop :=
  (∀ p q : HBPoly S.d, HBDegreeLE S.m p → HBDegreeLE S.m q → G p q = G q p) ∧
  (∀ p : HBPoly S.d, HBDegreeLE S.m p → p ≠ 0 → 0 < G p p)

/-- The polynomial $p$ belongs to $N_i$, meaning that it has degree at most $m$ and $\lambda_{i,s}(p)=0$
for all $1\le s\le n_i$. -/
def HBNull (S : HBSetting) (i : Fin S.K) (p : HBPoly S.d) : Prop :=
  HBDegreeLE S.m p ∧ ∀ s : Fin (S.n i), HBObservation S i s p = 0

/-- The polynomial $p$ has degree at most $m$ and satisfies $G(p,n)=0$ for every $n\in N_i$, where $N_i$
is the set of polynomials of degree at most $m$ on which all observations at node $i$ vanish. This
set is written $N_i^\perp$. -/
def HBComplement (S : HBSetting) (i : Fin S.K) (G : HBInner S.d) (p : HBPoly S.d) : Prop :=
  HBDegreeLE S.m p ∧ ∀ n : HBPoly S.d, HBNull S i n → G p n = 0

/-- The function $t_i(x)=\big(\sum_j(x_j-(x_i)_j)^2\big)^{\alpha/2}$, where $(x_i)_j$ is the $j$-th
coordinate of the node $x_i$. The exponent $\alpha/2$ is rounded down in $\mathbb N$, so for even
$\alpha$ this is $|x-x_i|^\alpha$ with the Euclidean norm. -/
noncomputable def HBTime (S : HBSetting) (i : Fin S.K) (x : HBPoint S.d) : ℝ :=
  (∑ j : Fin S.d, (x j - S.nodes i j) ^ 2) ^ (S.alpha / 2)

/-- The polynomial $p$ has degree at most $m$ and $J_x(p)\le J_x(v)$ for every polynomial $v$ of degree
at most $m$. Uniqueness is not part of the definition. -/
def HBIsMinimizer (S : HBSetting) (y : HBValues S) (x : HBPoint S.d) (p : HBPoly S.d) : Prop :=
  HBDegreeLE S.m p ∧
  ∀ v : HBPoly S.d, HBDegreeLE S.m v → HBObjective S y x p ≤ HBObjective S y x v

/-- The sum $\sum_{j\ne i}\frac{w_j(x)}{\rho_i(x)}\sum_s(\lambda_{j,s}(p)-y_{j,s})^2$, which omits node
$i$ and divides the other weights by $\rho_i(x)$. -/
noncomputable def HBFrozenObjective (S : HBSetting) (y : HBValues S) (i : Fin S.K)
    (x : HBPoint S.d) (p : HBPoly S.d) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin S.K => j ≠ i),
    (HBWeight S j x / S.rho i x) *
      ∑ s : Fin (S.n j), (HBObservation S j s p - y j s) ^ 2

/-- For every multi-index $\beta$, the coefficient function $x\mapsto f(x)_\beta$ is $C^r$ on the set
$U$ for every natural number $r$. -/
def HBSmoothPolynomialMap {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {d : ℕ} (U : Set A) (f : A → HBPoly d) : Prop :=
  ∀ β : HBMultiIndex d, ∀ r : ℕ, ContDiffOn ℝ r (fun x => f x β) U

/-- A record of raw local data: a set $U\subseteq\mathbb R^d$, a set $V\subseteq\mathbb R^d\times\mathbb
R$, a polynomial $p^*$, polynomial-valued maps $\nu,\sigma$ on $\mathbb R^d$ and polynomial-valued
maps $\mathbf n,\mathbf s$ on $\mathbb R^d\times\mathbb R$. No conditions are included. -/
structure HBLocal (S : HBSetting) where
  U : Set (HBPoint S.d)
  V : Set (HBPoint S.d × ℝ)
  pStar : HBPoly S.d
  nu : HBPoint S.d → HBPoly S.d
  sigma : HBPoint S.d → HBPoly S.d
  n : (HBPoint S.d × ℝ) → HBPoly S.d
  s : (HBPoint S.d × ℝ) → HBPoly S.d

/-- The local data describe the minimisers near $x_i$: $U$ is an open subset of $\Omega$ whose only node
is $x_i$, $p^*\in N_i^\perp$ matches the data at $x_i$, $\nu$ and $\sigma$ are smooth on $U$ with
values in $N_i$ and $N_i^\perp$, and for $x\in U$ with $x\ne x_i$ the unique minimiser of the
objective is $p^*+\nu(x)+|x-x_i|^\alpha\sigma(x)$. In addition $V$ is open and contains $(x_i,0)$,
the maps $\mathbf n,\mathbf s$ are smooth on $V$ with values in $N_i$ and $N_i^\perp$, and for $x\in
U$ the points $(x,|x-x_i|^\alpha)$ and $(x,0)$ lie in $V$, with $\nu$ and $\sigma$ equal to $\mathbf
n$ and $\mathbf s$ at the first of them. Finally, for $x\in U$ the polynomial $\mathbf n(x,0)$ is
the unique $n\in N_i$ minimising the objective without node $i$ at $p^*+n$, and $u(x_i)=(p^*+\mathbf
n(x_i,0))(x_i)$. -/
def HBLocalValid (S : HBSetting) (y : HBValues S) (i : Fin S.K)
    (G : HBInner S.d) (u : HBPoint S.d → ℝ) (C : HBLocal S) : Prop :=
  IsOpen C.U ∧ C.U ⊆ S.Ω ∧ S.nodes i ∈ C.U ∧
  C.U ∩ Set.range S.nodes = {S.nodes i} ∧
  HBComplement S i G C.pStar ∧
  (∀ a : Fin (S.n i), HBObservation S i a C.pStar = y i a) ∧
  (∀ x ∈ C.U, HBNull S i (C.nu x) ∧ HBComplement S i G (C.sigma x)) ∧
  HBSmoothPolynomialMap C.U C.nu ∧ HBSmoothPolynomialMap C.U C.sigma ∧
  (∀ x ∈ C.U, x ≠ S.nodes i →
    ∀ p : HBPoly S.d, HBIsMinimizer S y x p ↔
      p = C.pStar + C.nu x + HBTime S i x • C.sigma x) ∧
  IsOpen C.V ∧ (S.nodes i, (0 : ℝ)) ∈ C.V ∧
  HBSmoothPolynomialMap C.V C.n ∧ HBSmoothPolynomialMap C.V C.s ∧
  (∀ a ∈ C.V, HBNull S i (C.n a) ∧ HBComplement S i G (C.s a)) ∧
  (∀ x ∈ C.U, (x, HBTime S i x) ∈ C.V ∧ (x, (0 : ℝ)) ∈ C.V ∧
    C.nu x = C.n (x, HBTime S i x) ∧ C.sigma x = C.s (x, HBTime S i x)) ∧
  (∀ x ∈ C.U, ∀ n : HBPoly S.d,
    (HBNull S i n ∧ (∀ v : HBPoly S.d, HBNull S i v →
      HBFrozenObjective S y i x (C.pStar + n) ≤ HBFrozenObjective S y i x (C.pStar + v))) ↔
      n = C.n (x, 0)) ∧
  u (S.nodes i) = HBEval (C.pStar + C.n (S.nodes i, 0)) (S.nodes i)

/-- The function $\tau(z)=\sigma(z)(z)$, which evaluates the polynomial $\sigma(z)$ from the local data
at the same point $z$. -/
noncomputable def HBTau {S : HBSetting} (C : HBLocal S) : HBPoint S.d → ℝ :=
  fun z => HBEval (C.sigma z) z

/-- The number $\frac1{\gamma!}D_x^\gamma\big[(\partial^\gamma q)(D)(\nu(x))(x_i)\big]_{x=x_i}$. The
inner operator acts on the polynomial $\nu(x)$ with $x$ fixed and is evaluated at $x_i$, and the
outer derivative is in the parameter $x$. -/
noncomputable def HBErrorSummand (S : HBSetting) (i : Fin S.K) (C : HBLocal S)
    (q : HBPoly S.d) (γ : HBMultiIndex S.d) : ℝ :=
  (1 / (∏ j : Fin S.d, ((γ j).factorial : ℝ))) *
    HBMultiDerivative γ
      (fun x => HBPair (HBMultiSymbolPartial γ q) (HBEval (C.nu x)) (S.nodes i))
      (S.nodes i)

/-- The sum of the terms of HBErrorSummand over all multi-indices $\gamma$ whose entries each lie
between $0$ and $\deg q$. The term $\gamma=0$ is included. -/
noncomputable def HBMiddleSum (S : HBSetting) (i : Fin S.K) (C : HBLocal S)
    (q : HBPoly S.d) : ℝ :=
  ∑ γ : Fin S.d → Fin (HBDegree q + 1),
    HBErrorSummand S i C q (fun j => (γ j).val)

/-- The bilinear expression $\sum_{a=1}^{n_i}\lambda_{i,a}(p)\lambda_{i,a}(v)$ in two polynomials, where
$\lambda_{i,a}(p)=q_{i,a}(D)p(x_i)$. -/
noncomputable def HBNodeForm (S : HBSetting) (i : Fin S.K) (p v : HBPoly S.d) : ℝ :=
  ∑ a : Fin (S.n i), HBObservation S i a p * HBObservation S i a v

/-- The bilinear expression $\Theta_x(p,v)=\sum_{j\ne
i}\frac{w_j(x)}{\rho_i(x)}\sum_a\lambda_{j,a}(p)\lambda_{j,a}(v)$, which uses all nodes except node
$i$. -/
noncomputable def HBThetaForm (S : HBSetting) (i : Fin S.K) (x : HBPoint S.d)
    (p v : HBPoly S.d) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin S.K => j ≠ i),
    (HBWeight S j x / S.rho i x) * HBNodeForm S j p v

/-- The expression $R_x(v)=\sum_{j\ne
i}\frac{w_j(x)}{\rho_i(x)}\sum_a(y_{j,a}-\lambda_{j,a}(p^*))\lambda_{j,a}(v)$, where $p^*$ comes
from the local data. -/
noncomputable def HBRhsForm (S : HBSetting) (y : HBValues S) (i : Fin S.K)
    (C : HBLocal S) (x : HBPoint S.d) (v : HBPoly S.d) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin S.K => j ≠ i),
    (HBWeight S j x / S.rho i x) * ∑ a : Fin (S.n j),
      (y j a - HBObservation S j a C.pStar) * HBObservation S j a v

/-- The space of real linear maps from the space of all polynomials in $d$ variables to itself. -/
abbrev HBEnd (d : ℕ) := HBPoly d →ₗ[ℝ] HBPoly d

/-- Conditions tying $M$, $\Gamma_x$ and $\zeta(x)$ to the forms $B$ (HBNodeForm at node $i$),
$\Theta_x$ (HBThetaForm) and $R_x$ (HBRhsForm). On $N_i^\perp$ the map $M$ takes values in
$N_i^\perp$ and satisfies $B(Mh,v)=G(h,v)$ for $v\in N_i^\perp$. For $x\in U$, $\Gamma_xh$ and
$\zeta(x)$ lie in $N_i^\perp$ and represent through $G$ on $N_i^\perp$ the functionals
$\Theta_x(h-n,\cdot)$ and $R_x-\Theta_x(n',\cdot)$, where $n,n'\in N_i$ are some elements for which
these functionals vanish on $N_i$. -/
def HBReducedOperators (S : HBSetting) (y : HBValues S) (i : Fin S.K)
    (G : HBInner S.d) (C : HBLocal S) (M : HBEnd S.d)
    (Γ : HBPoint S.d → HBEnd S.d) (ζ : HBPoint S.d → HBPoly S.d) : Prop :=
  (∀ h : HBPoly S.d, HBComplement S i G h →
    HBComplement S i G (M h) ∧
    (∀ v : HBPoly S.d, HBComplement S i G v → HBNodeForm S i (M h) v = G h v)) ∧
  (∀ x ∈ C.U, ∀ h : HBPoly S.d, HBComplement S i G h →
    HBComplement S i G (Γ x h) ∧
    ∃ n : HBPoly S.d, HBNull S i n ∧
      (∀ v : HBPoly S.d, HBNull S i v → HBThetaForm S i x n v = HBThetaForm S i x h v) ∧
      (∀ v : HBPoly S.d, HBComplement S i G v →
        G (Γ x h) v = HBThetaForm S i x (h - n) v)) ∧
  (∀ x ∈ C.U, HBComplement S i G (ζ x) ∧
    ∃ n : HBPoly S.d, HBNull S i n ∧
      (∀ v : HBPoly S.d, HBNull S i v → HBThetaForm S i x n v = HBRhsForm S y i C x v) ∧
      (∀ v : HBPoly S.d, HBComplement S i G v →
        G (ζ x) v = HBRhsForm S y i C x v - HBThetaForm S i x n v))

/-- The polynomial $\Delta^{k\alpha/2}q$, where the exponent is $k\alpha$ divided by $2$ and rounded
down in $\mathbb N$. The rounding has no effect when $\alpha$ is even. -/
noncomputable def HBPowerLaplacian (S : HBSetting) (q : HBPoly S.d) (k : ℕ) : HBPoly S.d :=
  HBIterate HBLaplacian (k * S.alpha / 2) q

/-- The polynomial $M(\Gamma_zM)^{k-1}\zeta(z)$. The subtraction $k-1$ stops at zero, so $k=0$ gives the
same polynomial as $k=1$. -/
noncomputable def HBEpsilonPoly {d : ℕ} (M : HBEnd d) (Γ : HBPoint d → HBEnd d)
    (ζ : HBPoint d → HBPoly d) (k : ℕ) (z : HBPoint d) : HBPoly d :=
  M (HBIterate (fun h => Γ z (M h)) (k - 1) (ζ z))

/-- The function $\varepsilon_k(z)$ obtained by evaluating the polynomial $M(\Gamma_zM)^{k-1}\zeta(z)$
at the same point $z$. -/
noncomputable def HBEpsilon {d : ℕ} (M : HBEnd d) (Γ : HBPoint d → HBEnd d)
    (ζ : HBPoint d → HBPoly d) (k : ℕ) (z : HBPoint d) : ℝ :=
  HBEval (HBEpsilonPoly M Γ ζ k z) z

def part1 : Prop :=
  ∀ (S : HBSetting) (y : HBValues S) (G : HBInner S.d),
    HBAssumptions S → HBInnerOK S G →
    ∃ u : HBPoint S.d → ℝ, HBIsSWIMLS S y u ∧
      ∀ i : Fin S.K, ∃ C : HBLocal S, HBLocalValid S y i G u C

def part2 : Prop :=
  ∀ (S : HBSetting) (y : HBValues S) (i : Fin S.K) (G : HBInner S.d)
    (u : HBPoint S.d → ℝ) (C : HBLocal S),
    HBAssumptions S → HBInnerOK S G → HBIsSWIMLS S y u →
    HBLocalValid S y i G u C →
    (∀ r : ℕ, ContDiffOn ℝ r (HBTau C) C.U) ∧
    ∀ q : HBPoly S.d,
      HBPair q u (S.nodes i) =
        HBPair q (HBEval C.pStar) (S.nodes i) + HBMiddleSum S i C q +
          HBPair (HBIterate HBLaplacian (S.alpha / 2) q) (HBTau C) (S.nodes i) ∧
      HBErrorSummand S i C q 0 = HBPair q (HBEval (C.nu (S.nodes i))) (S.nodes i)

def part3 : Prop :=
  ∀ (S : HBSetting) (y : HBValues S) (i : Fin S.K) (u : HBPoint S.d → ℝ),
    HBAssumptions S → HBIsSWIMLS S y u →
    (∀ q : HBPoly S.d, HBMember S i q → HBDerivativeClosed S i q →
      HBIterate HBLaplacian (S.alpha / 2) q = 0 → HBReproduced S y u i q) ∧
    (HBDInvariant S i →
      ∀ (G : HBInner S.d) (C : HBLocal S), HBInnerOK S G → HBLocalValid S y i G u C →
      ∃ E : HBPoly S.d →ₗ[ℝ] ℝ,
        (∀ q : HBPoly S.d, E q =
          HBPair (HBIterate HBLaplacian (S.alpha / 2) q) (HBTau C) (S.nodes i)) ∧
        (∀ q : HBPoly S.d, HBMember S i q →
          ∀ c : Fin (S.n i) → ℝ, HBCombine S i c = q →
            HBPair q u (S.nodes i) - (∑ a : Fin (S.n i), c a * y i a) = E q))

def part4 : Prop :=
  ∀ (S : HBSetting) (y : HBValues S) (i : Fin S.K) (G : HBInner S.d)
    (u : HBPoint S.d → ℝ) (C : HBLocal S),
    HBAssumptions S → HBInnerOK S G → HBIsSWIMLS S y u → HBLocalValid S y i G u C →
    ∃ (M : HBEnd S.d) (Γ : HBPoint S.d → HBEnd S.d) (ζ : HBPoint S.d → HBPoly S.d),
      HBReducedOperators S y i G C M Γ ζ ∧
      (∀ x ∈ C.U, ∀ h : HBPoly S.d,
        (HBComplement S i G h ∧ (∀ v : HBPoly S.d, HBComplement S i G v →
          HBNodeForm S i h v + HBTime S i x * G (Γ x h) v = G (ζ x) v)) ↔
          h = C.sigma x) ∧
      (HBDInvariant S i →
        ∀ q : HBPoly S.d, HBMember S i q → q ≠ 0 →
        ∃ kStar : ℕ,
          HBPowerLaplacian S q kStar ≠ 0 ∧
          (∀ k : ℕ, HBPowerLaplacian S q k ≠ 0 → k ≤ kStar) ∧
          (∀ k : ℕ, HBPowerLaplacian S q k ≠ 0 →
            (HBDegree (HBPowerLaplacian S q k) : ℤ) ≤
              (HBDegree q : ℤ) - (k : ℤ) * (S.alpha : ℤ)) ∧
          kStar ≤ HBDegree q / S.alpha ∧
          (∀ k : ℕ, 1 ≤ k → ∀ z ∈ C.U,
            HBComplement S i G (HBEpsilonPoly M Γ ζ k z)) ∧
          (∀ c : Fin (S.n i) → ℝ, HBCombine S i c = q →
            HBPair q u (S.nodes i) - (∑ a : Fin (S.n i), c a * y i a) =
              ∑ k ∈ Finset.Icc 1 kStar, (-1 : ℝ) ^ (k - 1) *
                HBPair (HBPowerLaplacian S q k) (HBEpsilon M Γ ζ k) (S.nodes i)) ∧
          (kStar = 0 ↔ HBIterate HBLaplacian (S.alpha / 2) q = 0) ∧
          (kStar = 0 → HBReproduced S y u i q) ∧
          (∀ z ∈ C.U, HBEpsilon M Γ ζ 1 z = HBEval (M (ζ z)) z) ∧
          (kStar = 1 → ∀ c : Fin (S.n i) → ℝ, HBCombine S i c = q →
            HBPair q u (S.nodes i) - (∑ a : Fin (S.n i), c a * y i a) =
              HBPair (HBIterate HBLaplacian (S.alpha / 2) q) (HBEpsilon M Γ ζ 1) (S.nodes i)))

def part5 : Prop :=
  ∀ (S : HBSetting) (i : Fin S.K) (q : HBPoly S.d),
    HBAssumptions S → HBOtherUnisolvent S i → HBMember S i q → HBDerivativeClosed S i q →
    (∃ c : ℝ, c ≠ 0 ∧ HBIterate HBLaplacian (S.alpha / 2) q = Finsupp.single 0 c) →
    ∀ yi : Fin (S.n i) → ℝ,
      ∃ (ℓ : HBOtherValues S i →ₗ[ℝ] ℝ) (a : ℝ), ℓ ≠ 0 ∧
        ∀ (y : HBValues S) (u : HBPoint S.d → ℝ),
          y i = yi → HBIsSWIMLS S y u → HBReproduced S y u i q →
          ℓ (HBRestrictOther S i y) = a


end
public section


theorem theorem_4_1_structure_near_a_node : _root_.part1 :=
  by sorry

theorem theorem_4_4_error_representation : _root_.part2 :=
  by sorry

theorem corollary_4_5_sufficient_condition_for_exact_reproduction : _root_.part3 :=
  by sorry

theorem theorem_4_6_exact_finite_expansion : _root_.part4 :=
  by sorry

theorem proposition_4_10_leading_order_necessity : _root_.part5 :=
  by sorry
