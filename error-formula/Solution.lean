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

noncomputable def HBMonomial {d : ℕ} (β : HBMultiIndex d) : HBPoly d := by
  classical
  exact Finsupp.single β (1 : ℝ)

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

noncomputable def hb_t (S : HBSetting) (j : Fin S.K) (x : HBPoint S.d) : ℝ :=
  (∑ l : Fin S.d, (x l - S.nodes j l)^2)^(S.alpha / 2)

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

lemma hb_multi_zero {d : ℕ} (g : HBPoint d → ℝ) :
    HBMultiDerivative 0 g = g := by
  unfold HBMultiDerivative
  simp [HBIterate]

lemma hb_multi_symbol_coeff {d : ℕ} (γ : HBMultiIndex d) (q : HBPoly d)
    (δ : HBMultiIndex d) :
    HBMultiSymbolPartial γ q δ =
      q (δ + γ) * ∏ j : Fin d, (((δ j + γ j).factorial : ℝ) / (δ j).factorial) := by
  classical
  unfold HBMultiSymbolPartial Finsupp.sum
  rw [Finset.sum_apply', Finset.sum_eq_single (δ + γ)]
  · simp [Pi.add_apply]
  · intro β _ hβ
    dsimp only
    split_ifs with h
    · have he : (fun j => β j - γ j) ≠ δ := by
        intro he
        apply hβ
        funext j
        have hj := congrFun he j
        simp only [Pi.add_apply]
        have := h j
        omega
      simp [he]
    · rfl
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

lemma hb_multi_symbol_zero {d : ℕ} (q : HBPoly d) :
    HBMultiSymbolPartial 0 q = q := by
  ext δ
  rw [hb_multi_symbol_coeff]
  simp [hb_factorial_ne_zero]

lemma hb_symbol_partial_coeff {d : ℕ} (j : Fin d) (q : HBPoly d)
    (δ : HBMultiIndex d) :
    hb_symbol_partial j q δ = q (δ + Pi.single j 1) * (δ j + 1 : ℝ) := by
  classical
  unfold hb_symbol_partial
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply',
    Finset.sum_eq_single (δ + Pi.single j 1)]
  · have he : hb_lower (δ + Pi.single j 1) j = δ := by
      funext l
      by_cases h : l = j <;> simp [hb_lower, h]
    simp [he, smul_eq_mul]
    ring
  · intro β _ hβ
    by_cases hj : β j = 0
    · simp [hj]
    · have he : hb_lower β j ≠ δ := by
        intro he
        apply hβ
        funext l
        have hl := congrFun he l
        by_cases h : l = j
        · subst l
          simp [hb_lower] at hl
          simp
          omega
        · simpa [hb_lower, h, Pi.single_apply] using hl
      simp [he]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

lemma hb_multi_symbol_succ {d : ℕ} (γ : HBMultiIndex d) (q : HBPoly d) (j : Fin d)
    (hj : 0 < γ j) :
    HBMultiSymbolPartial γ q = HBMultiSymbolPartial (hb_lower γ j) (hb_symbol_partial j q) := by
  classical
  ext δ
  rw [hb_multi_symbol_coeff, hb_multi_symbol_coeff, hb_symbol_partial_coeff]
  have he : δ + hb_lower γ j + Pi.single j 1 = δ + γ := by
    funext l
    by_cases h : l = j
    · subst l
      simp [hb_lower]
      omega
    · simp [hb_lower, h]
  rw [he]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hp : (∏ l ∈ Finset.univ.erase j, ((δ l + hb_lower γ j l).factorial : ℝ) /
      (δ l).factorial) =
      ∏ l ∈ Finset.univ.erase j, ((δ l + γ l).factorial : ℝ) / (δ l).factorial := by
    apply Finset.prod_congr rfl
    intro l hl
    simp [hb_lower, Finset.ne_of_mem_erase hl]
  rw [hp]
  simp only [Pi.add_apply, hb_lower, ite_true]
  have hnat : δ j + γ j = δ j + (γ j - 1) + 1 := by omega
  rw [hnat, Nat.factorial_succ]
  push_cast
  ring

lemma hb_pair_centered_mul {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (q : HBPoly d) (γ : HBMultiIndex d)
    (g : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U)
    (z : HBPoint d) (hz : z ∈ U) :
    HBPair q (fun x => (∏ j, (x j - z j)^γ j) * g x) z =
      HBPair (HBMultiSymbolPartial γ q) g z := by
  generalize hn : HBOrder γ = n
  induction n using Nat.strong_induction_on generalizing γ q with
  | ind n ih =>
    by_cases h : γ = 0
    · subst γ
      simp [hb_multi_symbol_zero]
    · obtain ⟨j,hj⟩ : ∃ j : Fin d, 0 < γ j := by
        by_contra! hh
        apply h
        funext j
        have := hh j
        simp only [Pi.zero_apply]
        omega
      have he : (fun x => (∏ j, (x j - z j)^γ j) * g x) =
          fun x => (x j - z j) * ((∏ l, (x l - z l)^(hb_lower γ j l)) * g x) := by
        funext x
        rw [hb_centered_factor γ j hj z x, mul_assoc]
      rw [he, hb_pair_coord hU q _ (fun n => (hb_centered_smooth z _ n).contDiffOn.mul (hg n)) z hz j,
        hb_multi_symbol_succ γ q j hj]
      exact ih _ (by have := hb_lower_order γ j hj; omega) _ _ rfl

lemma hb_degree_bound {d : ℕ} (q : HBPoly d) : HBDegreeLE (HBDegree q) q := by
  intro β hβ
  exact Finset.le_sup (f := HBOrder) (Finsupp.mem_support_iff.mpr hβ)

lemma hb_linear_smooth {d m : ℕ} {U : Set (HBPoint d)} {f : HBPoint d → HBPoly d}
    (hf : HBSmoothPolynomialMap U f) (hd : ∀ x ∈ U, HBDegreeLE m (f x))
    (L : HBPoly d →ₗ[ℝ] ℝ) (n : ℕ) :
    ContDiffOn ℝ n (fun x => L (f x)) U := by
  have he : Set.EqOn (fun x => L (f x))
      (fun x => ∑ β : HBDegreeIndex d m, f x β.val * L (Finsupp.single β.val 1)) U := by
    intro x hx
    dsimp only
    conv_lhs => rw [← hb_coeff_poly_of_degree (f x) (hd x hx)]
    rw [hb_coeff_poly, map_sum]
    apply Finset.sum_congr rfl
    intro β _
    change L (Finsupp.single β.val (f x β.val)) = (f x β.val) • L (Finsupp.single β.val 1)
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  apply (ContDiffOn.sum fun (β : HBDegreeIndex d m) _ => (hf β.val n).mul contDiffOn_const).congr
  exact he

lemma hb_diagonal_smooth {d m : ℕ} {U : Set (HBPoint d)} {f : HBPoint d → HBPoly d}
    (hf : HBSmoothPolynomialMap U f) (hd : ∀ x ∈ U, HBDegreeLE m (f x)) (n : ℕ) :
    ContDiffOn ℝ n (fun x => HBEval (f x) x) U := by
  have he : Set.EqOn (fun x => HBEval (f x) x)
      (fun x => ∑ β : HBDegreeIndex d m, f x β.val * ∏ j, x j ^ β.val j) U := by
    intro x hx
    dsimp only
    conv_lhs => rw [← hb_coeff_poly_of_degree (f x) (hd x hx)]
    exact hb_eval_coeff_poly _ _
  apply (ContDiffOn.sum fun (β : HBDegreeIndex d m) _ => (hf β.val n).mul
    ((contDiff_prod fun j _ => (contDiff_apply ℝ (fun _ : Fin d => ℝ) j).pow _).contDiffOn)).congr
  exact he

lemma hb_centered_coeff_smooth {d m : ℕ} {U : Set (HBPoint d)} {f : HBPoint d → HBPoly d}
    (hf : HBSmoothPolynomialMap U f) (hd : ∀ x ∈ U, HBDegreeLE m (f x))
    (z : HBPoint d) (β : HBDegreeIndex d m) (n : ℕ) :
    ContDiffOn ℝ n (fun x => hb_centered_coeff z (f x) β) U := by
  simp_rw [hb_centered_coeff_linear]
  exact hb_linear_smooth hf hd _ n

lemma hb_pair_frozen_centered {d m : ℕ} (p r : HBPoly d) (hp : HBDegreeLE m p)
    (z : HBPoint d) :
    HBPair r (HBEval p) z =
      ∑ β : HBDegreeIndex d m, hb_centered_coeff z p β *
        (r β.val * ∏ j, ((β.val j).factorial : ℝ)) := by
  rw [show HBEval p = _ from funext (hb_centered_expand z p hp)]
  rw [hb_pair_sum (U := Set.univ) isOpen_univ Finset.univ _
    (fun β _ n => (contDiff_const.mul (hb_centered_smooth z β.val n)).contDiffOn)
    r (Set.mem_univ z)]
  apply Finset.sum_congr rfl
  intro β _
  unfold HBPair Finsupp.sum
  simp_rw [hb_multi_const_mul (U := Set.univ) isOpen_univ _
    (fun n => (hb_centered_smooth z β.val n).contDiffOn) _ _ (Set.mem_univ z),
    ← mul_assoc, mul_comm (r _), mul_assoc, ← Finset.mul_sum]

  change hb_centered_coeff z p β * HBPair r (fun x => ∏ j, (x j - z j)^β.val j) z = _
  rw [hb_pair_centered_monomial]

noncomputable def hb_grid_poly {d : ℕ} (n : ℕ) (γ : Fin d → Fin (n+1)) : HBMultiIndex d :=
  fun j => (γ j).val

lemma hb_pair_grid {d : ℕ} (r : HBPoly d) (n : ℕ)
    (hr : ∀ β, r β ≠ 0 → ∀ j, β j ≤ n) (g : HBPoint d → ℝ) (z : HBPoint d) :
    HBPair r g z = ∑ γ : Fin d → Fin (n+1),
      r (hb_grid_poly n γ) * HBMultiDerivative (hb_grid_poly n γ) g z := by
  classical
  unfold HBPair Finsupp.sum
  calc
    _ = ∑ γ ∈ Finset.univ.filter (fun γ : Fin d → Fin (n+1) => r (hb_grid_poly n γ) ≠ 0),
        r (hb_grid_poly n γ) * HBMultiDerivative (hb_grid_poly n γ) g z := by
      apply Finset.sum_bij (fun β hβ => (fun j => ⟨β j, Nat.lt_succ_of_le
        (hr β (Finsupp.mem_support_iff.mp hβ) j)⟩ : Fin d → Fin (n+1)))
      · intro β hβ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finsupp.mem_support_iff.mp hβ⟩
      · intro β _ δ _ h
        exact funext fun j => congrArg Fin.val (congrFun h j)
      · intro γ hγ
        refine ⟨hb_grid_poly n γ, Finsupp.mem_support_iff.mpr ((Finset.mem_filter.mp hγ).2), ?_⟩
        funext j
        apply Fin.ext
        rfl
      · intros
        rfl
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro γ _
      split_ifs with h <;> simp_all


lemma hb_multi_symbol_swap {d : ℕ} (q : HBPoly d) (γ δ : HBMultiIndex d) :
    HBMultiSymbolPartial δ q γ =
      (1 / ∏ j, ((γ j).factorial : ℝ)) *
        (HBMultiSymbolPartial γ q δ * ∏ j, ((δ j).factorial : ℝ)) := by
  simp only [hb_multi_symbol_coeff, Finset.prod_div_distrib]
  rw [add_comm γ δ]
  simp_rw [add_comm (γ _) (δ _)]
  field_simp [hb_factorial_ne_zero]

lemma hb_diagonal_middle {d m : ℕ} {U : Set (HBPoint d)} {f : HBPoint d → HBPoly d}
    (hU : IsOpen U) (hf : HBSmoothPolynomialMap U f)
    (hd : ∀ x ∈ U, HBDegreeLE m (f x)) (q : HBPoly d) (z : HBPoint d) (hz : z ∈ U) :
    HBPair q (fun x => HBEval (f x) x) z =
      ∑ γ : Fin d → Fin (HBDegree q+1),
        (1 / ∏ j, (((hb_grid_poly (HBDegree q) γ j).factorial : ℝ))) *
        HBMultiDerivative (hb_grid_poly (HBDegree q) γ)
          (fun x => HBPair (HBMultiSymbolPartial (hb_grid_poly (HBDegree q) γ) q)
            (HBEval (f x)) z) z := by
  classical
  let a : HBDegreeIndex d m → HBPoint d → ℝ := fun δ x => hb_centered_coeff z (f x) δ
  have hs (δ : HBDegreeIndex d m) (n : ℕ) : ContDiffOn ℝ n (a δ) U :=
    hb_centered_coeff_smooth hf hd z δ n
  have he : Set.EqOn (fun x => HBEval (f x) x)
      (fun x => ∑ δ : HBDegreeIndex d m, (∏ j, (x j - z j)^δ.val j) * a δ x) U := by
    intro x hx
    dsimp only
    rw [hb_centered_expand z (f x) (hd x hx)]
    exact Finset.sum_congr rfl fun δ _ => mul_comm _ _
  rw [hb_pair_congr hU q he hz, hb_pair_sum hU Finset.univ _
    (fun δ _ n => (hb_centered_smooth z δ.val n).contDiffOn.mul (hs δ n)) q hz]
  simp_rw [hb_pair_centered_mul hU q _ _ (fun n => hs _ n) z hz]
  have hgrid (δ : HBDegreeIndex d m) :
      HBPair (HBMultiSymbolPartial δ.val q) (a δ) z =
        ∑ γ : Fin d → Fin (HBDegree q+1),
          HBMultiSymbolPartial δ.val q (hb_grid_poly (HBDegree q) γ) *
            HBMultiDerivative (hb_grid_poly (HBDegree q) γ) (a δ) z := by
    apply hb_pair_grid
    intro β hβ j
    rw [hb_multi_symbol_coeff] at hβ
    have hq : q (β + δ.val) ≠ 0 := fun h => hβ (by simp [h])
    have hle := (hb_order_coord (β + δ.val) j).trans (hb_degree_bound q _ hq)
    simp only [Pi.add_apply] at hle
    omega
  simp_rw [hgrid]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro γ _
  let β := hb_grid_poly (HBDegree q) γ
  let r := HBMultiSymbolPartial β q
  have hfreeze : Set.EqOn (fun x => HBPair r (HBEval (f x)) z)
      (fun x => ∑ δ : HBDegreeIndex d m, (r δ.val * ∏ j, ((δ.val j).factorial : ℝ)) * a δ x) U := by
    intro x hx
    dsimp only
    rw [hb_pair_frozen_centered (f x) r (hd x hx) z]
    exact Finset.sum_congr rfl fun δ _ => mul_comm _ _
  change _ = (1 / ∏ j, ((β j).factorial : ℝ)) *
    HBMultiDerivative β (fun x => HBPair r (HBEval (f x)) z) z
  rw [hb_multi_congr hU hfreeze β hz, hb_multi_sum hU Finset.univ _
    (fun δ _ n => contDiffOn_const.mul (hs δ n)) β hz, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro δ _
  rw [hb_multi_const_mul hU (a δ) (hs δ) _ β hz]
  rw [hb_multi_symbol_swap q β δ.val]
  dsimp [r]
  ring

lemma hb_eval_add {d : ℕ} (p q : HBPoly d) (x : HBPoint d) :
    HBEval (p + q) x = HBEval p x + HBEval q x := by
  simp only [← hb_eval_linear_combination, map_add]

lemma hb_eval_smul {d : ℕ} (p : HBPoly d) (a : ℝ) (x : HBPoint d) :
    HBEval (a • p) x = a * HBEval p x := by
  simp only [← hb_eval_linear_combination, map_smul, smul_eq_mul]

lemma hb_time_node (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) :
    HBTime S i (S.nodes i) = 0 := by
  have h : S.alpha / 2 ≠ 0 := by
    have hp := ha.2.2.2.2.2.1
    have he := ha.2.2.2.2.2.2.1
    omega
  simp [HBTime, zero_pow h]

lemma hb_local_diagonal (S : HBSetting) (y : HBValues S) (i : Fin S.K)
    (G : HBInner S.d) (u : HBPoint S.d → ℝ) (C : HBLocal S)
    (ha : HBAssumptions S) (hu : HBIsSWIMLS S y u) (hc : HBLocalValid S y i G u C) :
    Set.EqOn u (fun x => HBEval C.pStar x + HBEval (C.nu x) x +
      HBTime S i x * HBTau C x) C.U := by
  rcases hc with ⟨hU,hsub,hz,hinter,hpStar,hobs,hns,hnu,hsigma,hmin,
    hV,hVmem,hn,hs,hVns,hcomp,hfrozen,hnode⟩
  intro x hx
  dsimp only
  by_cases h : x = S.nodes i
  · subst x
    rw [hb_time_node S ha, zero_mul, add_zero]
    have hn := (hcomp _ hx).2.2.1
    rw [hb_time_node S ha] at hn
    rw [hn, ← hb_eval_add]
    exact hnode
  · have hn (j : Fin S.K) : x ≠ S.nodes j := by
      intro h'
      apply h
      have hx' : x ∈ C.U ∩ Set.range S.nodes := ⟨hx, j, h'.symm⟩
      rwa [hinter] at hx'
    obtain ⟨p,hp,hm,he⟩ := hu.2 x (hsub hx) hn
    have hrepr := (hmin x hx h p).mp ⟨hp,hm⟩
    rw [he, hrepr, hb_eval_add, hb_eval_add, hb_eval_smul]
    rfl

lemma hb_part2_proof : part2 := by
  intro S y i G u C ha hG hu hc
  have hU := hc.1
  have hz := hc.2.2.1
  have hdν : ∀ x ∈ C.U, HBDegreeLE S.m (C.nu x) := fun x hx =>
    (hc.2.2.2.2.2.2.1 x hx).1.1
  have hdσ : ∀ x ∈ C.U, HBDegreeLE S.m (C.sigma x) := fun x hx =>
    (hc.2.2.2.2.2.2.1 x hx).2.1
  have hsν := hb_diagonal_smooth hc.2.2.2.2.2.2.2.1 hdν
  have hsσ : ∀ r : ℕ, ContDiffOn ℝ r (HBTau C) C.U :=
    hb_diagonal_smooth hc.2.2.2.2.2.2.2.2.1 hdσ
  refine ⟨hsσ, fun q => ⟨?_, ?_⟩⟩
  · rw [hb_pair_congr hU q (hb_local_diagonal S y i G u C ha hu hc) hz,
      hb_pair_add hU _ _ (fun n => (hb_eval_smooth C.pStar n).contDiffOn.add (hsν n))
        (fun n => (show ContDiffOn ℝ n (HBTime S i) C.U from (hb_t_smooth S i n).contDiffOn).mul (hsσ n)) q hz,
      hb_pair_add hU _ _ (fun n => (hb_eval_smooth C.pStar n).contDiffOn) hsν q hz,
      hb_diagonal_middle hU hc.2.2.2.2.2.2.2.1 hdν q _ hz]
    rw [show (fun x => HBTime S i x * HBTau C x) =
        (fun x => (∑ j : Fin S.d, (x j - S.nodes i j)^2)^(S.alpha / 2) * HBTau C x) from rfl,
      hb_pair_radial_iterate hU _ q _ hsσ _ hz]
    rfl
  · simp [HBErrorSummand, hb_multi_symbol_zero, hb_multi_zero]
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

lemma hb_t_node_zero (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) :
    hb_t S i (S.nodes i) = 0 := by
  unfold hb_t
  have h : S.alpha / 2 ≠ 0 := by
    have h1 := ha.2.2.2.2.2.1
    have h2 := ha.2.2.2.2.2.2.1
    omega
  simp [zero_pow h]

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


noncomputable def hb_coeff_linear {d m : ℕ} : (HBDegreeIndex d m → ℝ) →ₗ[ℝ] HBPoly d where
  toFun := hb_coeff_poly
  map_add' a b := by
    ext β
    simp [hb_coeff_poly_apply]
    split_ifs <;> simp
  map_smul' a b := by
    ext β
    simp [hb_coeff_poly_apply]

noncomputable def hb_node_matrix (S : HBSetting) (i : Fin S.K) :
    Matrix (Fin (S.n i)) (HBDegreeIndex S.d S.m) ℝ :=
  fun s β => hb_obs_matrix S ⟨i,s⟩ β

lemma hb_node_matrix_surj (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) :
    Function.Surjective (hb_node_matrix S i).mulVec := by
  have hinj : Function.Injective (hb_node_matrix S i).transpose.mulVec := by
    intro a b h
    apply sub_eq_zero.mp
    have hk : (hb_node_matrix S i).transpose.mulVec (a-b) = 0 := by
      rw [Matrix.mulVec_sub, h, sub_self]
    apply hb_node_independent S ha i (a-b)
    intro p hp
    let c : HBDegreeIndex S.d S.m → ℝ := fun β => p β.val
    have hdot : dotProduct (a-b) ((hb_node_matrix S i).mulVec c) = 0 := by
      rw [← Matrix.dotProduct_transpose_mulVec, hk, dotProduct_zero]
    have he (s : Fin (S.n i)) : (hb_node_matrix S i).mulVec c s = HBObservation S i s p := by
      change (hb_obs_matrix S).mulVec c ⟨i,s⟩ = _
      rw [hb_obs_matrix_apply, hb_coeff_poly_of_degree p hp]
    simpa only [dotProduct, he] using hdot
  have h := (Matrix.mulVec_injective_iff.mp hinj).vecMul_surjective
  intro b
  obtain ⟨v,hv⟩ := h b
  exact ⟨v, by rw [← Matrix.transpose_transpose (hb_node_matrix S i), Matrix.mulVec_transpose]; exact hv⟩

lemma hb_exists_node_inverse (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) :
    ∃ L : (Fin (S.n i) → ℝ) →ₗ[ℝ] HBPoly S.d,
      (∀ a, HBDegreeLE S.m (L a)) ∧ (∀ a s, HBObservation S i s (L a) = a s) := by
  classical
  let F := (hb_node_matrix S i).mulVecLin
  have hF : Function.Surjective F := hb_node_matrix_surj S ha i
  obtain ⟨J,hJ⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hF)
  refine ⟨hb_coeff_linear.comp J, fun _ => hb_coeff_poly_degree _, ?_⟩
  intro a s
  have he := congrArg (fun f : (Fin (S.n i) → ℝ) →ₗ[ℝ] (Fin (S.n i) → ℝ) => f a s) hJ
  change (hb_node_matrix S i).mulVec (J a) s = a s at he
  change (hb_obs_matrix S).mulVec (J a) ⟨i,s⟩ = a s at he
  rwa [hb_obs_matrix_apply] at he

lemma hb_degree_sub {d m : ℕ} {p q : HBPoly d}
    (hp : HBDegreeLE m p) (hq : HBDegreeLE m q) : HBDegreeLE m (p-q) := by
  intro β hβ
  by_contra! h
  have hp0 : p β = 0 := by by_contra hn; exact (not_le_of_gt h) (hp β hn)
  have hq0 : q β = 0 := by by_contra hn; exact (not_le_of_gt h) (hq β hn)
  simp [hp0,hq0] at hβ

lemma hb_degree_smul {d m : ℕ} {p : HBPoly d} (hp : HBDegreeLE m p) (a : ℝ) :
    HBDegreeLE m (a • p) := by
  intro β hβ
  apply hp
  intro h
  simp [h] at hβ

lemma hb_fit_smooth_coeff (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S) :
    HBSmoothPolynomialMap S.Ω (hb_fit S y) := by
  intro β n
  simp only [hb_fit, hb_coeff_poly_apply]
  split_ifs
  · exact hb_solution_smooth S ha y _ n
  · exact contDiffOn_const

noncomputable def hb_corr (S : HBSetting) (i : Fin S.K) (y : HBValues S)
    (L : (Fin (S.n i) → ℝ) →ₗ[ℝ] HBPoly S.d) (x : HBPoint S.d) : HBPoly S.d :=
  L (fun s => -hb_solution S y x (Sum.inl ⟨i,s⟩) / S.rho i x)

lemma hb_corr_smooth (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) (y : HBValues S)
    (L : (Fin (S.n i) → ℝ) →ₗ[ℝ] HBPoly S.d) :
    HBSmoothPolynomialMap S.Ω (hb_corr S i y L) := by
  intro β n
  simp only [hb_corr]
  have he (x : HBPoint S.d) : L (fun s => -hb_solution S y x (Sum.inl ⟨i,s⟩) / S.rho i x) β =
      ∑ s : Fin (S.n i), (-hb_solution S y x (Sum.inl ⟨i,s⟩) / S.rho i x) * L (Pi.single s 1) β := by
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro s _
    congr 2
    congr 1
    funext j
    by_cases h : s = j
    · subst j; simp
    · simp [h, Ne.symm h]
  simp_rw [he]
  apply ContDiffOn.sum
  intro s _
  exact (((hb_solution_smooth S ha y _ n).neg.div ((ha.2.2.2.2.2.2.2.1 i).1 n)
    (fun x hx => ((ha.2.2.2.2.2.2.2.1 i).2 x hx).ne')).mul contDiffOn_const)

lemma hb_pair_null (S : HBSetting) (i : Fin S.K) (p q : HBPoly S.d)
    (hp : HBNull S i p) (hq : HBMember S i q) :
    HBPair q (HBEval p) (S.nodes i) = 0 := by
  obtain ⟨c,rfl⟩ := hq
  rw [hb_pair_combine]
  exact Finset.sum_eq_zero fun s _ => by
    change c s * HBObservation S i s p = 0
    rw [hp.2 s, mul_zero]

lemma hb_pair_zero {d : ℕ} (g : HBPoint d → ℝ) (z : HBPoint d) :
    HBPair (0 : HBPoly d) g z = 0 := by
  rw [← hb_pair_linear_apply, map_zero]

lemma hb_middle_null (S : HBSetting) (i : Fin S.K)
    {U : Set (HBPoint S.d)} {f : HBPoint S.d → HBPoly S.d} (hU : IsOpen U)
    (hz : S.nodes i ∈ U) (hf : HBSmoothPolynomialMap U f)
    (hn : ∀ x ∈ U, HBNull S i (f x)) (q : HBPoly S.d)
    (hq : HBDerivativeClosed S i q) :
    HBPair q (fun x => HBEval (f x) x) (S.nodes i) = 0 := by
  rw [hb_diagonal_middle hU hf (fun x hx => (hn x hx).1) q _ hz]
  apply Finset.sum_eq_zero
  intro γ _
  have he : Set.EqOn (fun x => HBPair (HBMultiSymbolPartial (hb_grid_poly (HBDegree q) γ) q)
        (HBEval (f x)) (S.nodes i)) 0 U :=
    fun x hx => hb_pair_null S i _ _ (hn x hx) (hq _)
  rw [hb_multi_congr hU he _ hz]
  have hzero : HBMultiDerivative (hb_grid_poly (HBDegree q) γ) (0 : HBPoint S.d → ℝ) = 0 := by
    unfold HBMultiDerivative
    generalize List.ofFn (fun j : Fin S.d => j) = l
    induction l with
    | nil => rfl
    | cons j l ih =>
      have he (n : ℕ) : HBIterate (HBPartial j) n (0 : HBPoint S.d → ℝ) = 0 := by
        induction n with
        | zero => rfl
        | succ n hn =>
          rw [HBIterate, hn]
          funext x
          simp [HBPartial]
      simpa only [List.foldl_cons, he] using ih
  rw [hzero]
  simp

lemma hb_global_error (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K)
    (y : HBValues S) (u : HBPoint S.d → ℝ) (hu : HBIsSWIMLS S y u)
    (q : HBPoly S.d) (hq : HBDerivativeClosed S i q)
    (c : Fin (S.n i) → ℝ) (hc : HBCombine S i c = q)
    (L : (Fin (S.n i) → ℝ) →ₗ[ℝ] HBPoly S.d)
    (hdL : ∀ a, HBDegreeLE S.m (L a))
    (hL : ∀ a s, HBObservation S i s (L a) = a s) :
    HBPair q u (S.nodes i) - (∑ a, c a * y i a) =
      HBPair (HBIterate HBLaplacian (S.alpha / 2) q)
        (fun x => HBEval (hb_corr S i y L x) x) (S.nodes i) := by
  let p := L (y i)
  let σ := hb_corr S i y L
  let ν : HBPoint S.d → HBPoly S.d := fun x => hb_fit S y x - p - HBTime S i x • σ x
  have hsσ : HBSmoothPolynomialMap S.Ω σ := hb_corr_smooth S ha i y L
  have hsν : HBSmoothPolynomialMap S.Ω ν := by
    intro β n
    exact ((hb_fit_smooth_coeff S ha y β n).sub contDiffOn_const).sub
      ((hb_t_smooth S i n).contDiffOn.mul (hsσ β n))
  have hn (x : HBPoint S.d) (hx : x ∈ S.Ω) : HBNull S i (ν x) := by
    refine ⟨hb_degree_sub (hb_degree_sub (hb_fit_degree S y x) (hdL _)) (hb_degree_smul (hdL _) _), ?_⟩
    intro s
    rw [← hb_observation_linear_apply]
    simp only [ν, map_sub, map_smul, smul_eq_mul,
      hb_observation_linear_apply, p, σ, hb_corr, hL]
    rw [hb_fit_residual S ha y hx ⟨i,s⟩]
    unfold hb_inv_weight
    change -(HBTime S i x / S.rho i x * _) - HBTime S i x * (-_ / S.rho i x) = 0
    ring
  have he : Set.EqOn u (fun x => HBEval p x + HBEval (ν x) x +
      HBTime S i x * HBEval (σ x) x) S.Ω := by
    intro x hx
    rw [hb_approximant_eq S ha y u hu hx, hb_approximant]
    have hp : hb_fit S y x = p + ν x + HBTime S i x • σ x := by dsimp [ν]; abel
    rw [hp, hb_eval_add, hb_eval_add, hb_eval_smul]
  have hσd : ∀ n : ℕ, ContDiffOn ℝ n (fun x => HBEval (σ x) x) S.Ω :=
    hb_diagonal_smooth hsσ (fun _ _ => hdL _)
  have hνd : ∀ n : ℕ, ContDiffOn ℝ n (fun x => HBEval (ν x) x) S.Ω :=
    hb_diagonal_smooth hsν (fun x hx => (hn x hx).1)
  have hU := ha.2.1
  have hz := ha.2.2.1 i
  rw [hb_pair_congr hU q he hz, hb_pair_add hU _ _
    (fun n => (hb_eval_smooth p n).contDiffOn.add (hνd n))
    (fun n => (show ContDiffOn ℝ n (HBTime S i) S.Ω from (hb_t_smooth S i n).contDiffOn).mul (hσd n)) q hz,
    hb_pair_add hU _ _ (fun n => (hb_eval_smooth p n).contDiffOn) hνd q hz,
    hb_middle_null S i hU hz hsν hn q hq, add_zero]
  change _ + HBPair q (fun x => (∑ j : Fin S.d, (x j - S.nodes i j)^2)^(S.alpha/2) *
    HBEval (σ x) x) (S.nodes i) - _ = _
  rw [hb_pair_radial_iterate hU _ q _ hσd _ hz]
  have hp : HBPair q (HBEval p) (S.nodes i) = ∑ a, c a * y i a := by
    rw [← hc, hb_pair_combine]
    change (∑ a, c a * HBObservation S i a p) = _
    simp [p, hL]
  rw [hp]
  ring

noncomputable def hb_laplacian_linear {d : ℕ} : HBPoly d →ₗ[ℝ] HBPoly d :=
  ∑ j : Fin d, (hb_symbol_partial j).comp (hb_symbol_partial j)

lemma hb_laplacian_linear_apply {d : ℕ} (q : HBPoly d) :
    hb_laplacian_linear q = HBLaplacian q := by
  simp [hb_laplacian_linear, hb_laplacian_eq]

noncomputable def hb_laplacian_iterate_linear {d : ℕ} (n : ℕ) : HBPoly d →ₗ[ℝ] HBPoly d :=
  HBIterate (fun T => hb_laplacian_linear.comp T) n LinearMap.id

lemma hb_laplacian_iterate_linear_apply {d : ℕ} (q : HBPoly d) (n : ℕ) :
    hb_laplacian_iterate_linear n q = HBIterate HBLaplacian n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change hb_laplacian_linear (hb_laplacian_iterate_linear n q) =
      HBLaplacian (HBIterate HBLaplacian n q)
    rw [hb_laplacian_linear_apply, ih]

lemma hb_part3_proof : part3 := by
  intro S y i u ha hu
  constructor
  · intro q hq hclosed hzero
    obtain ⟨L,hdL,hL⟩ := hb_exists_node_inverse S ha i
    refine ⟨hq, fun c hc => sub_eq_zero.mp ?_⟩
    rw [hb_global_error S ha i y u hu q hclosed c hc L hdL hL, hzero, hb_pair_zero]
  · intro hinv G C hG hC
    refine ⟨(hb_pair_linear (HBTau C) (S.nodes i)).comp
      (hb_laplacian_iterate_linear (S.alpha / 2)), ?_, ?_⟩
    · intro q
      simp [hb_laplacian_iterate_linear_apply, hb_pair_linear_apply]
    · intro q hq c hc
      rw [LinearMap.comp_apply, hb_laplacian_iterate_linear_apply, hb_pair_linear_apply]
      have hp := ((hb_part2_proof S y i G u C ha hG hu hC).2 q).1
      have hd := hinv q hq
      have hm : HBMiddleSum S i C q = 0 := by
        have he := hb_diagonal_middle hC.1 hC.2.2.2.2.2.2.2.1
          (fun x hx => (hC.2.2.2.2.2.2.1 x hx).1.1) q _ hC.2.2.1
        change HBPair q (fun x => HBEval (C.nu x) x) (S.nodes i) = HBMiddleSum S i C q at he
        rw [← he]
        exact hb_middle_null S i hC.1 hC.2.2.1 hC.2.2.2.2.2.2.2.1
          (fun x hx => (hC.2.2.2.2.2.2.1 x hx).1) q hd
      have hstar : HBPair q (HBEval C.pStar) (S.nodes i) = ∑ a, c a * y i a := by
        rw [← hc, hb_pair_combine]
        change (∑ a, c a * HBObservation S i a C.pStar) = _
        simp [hC.2.2.2.2.2.1]
      rw [hp, hm, hstar]
      ring

lemma hb_top_symbol_derivative {d : ℕ} (q : HBPoly d) (hq : q ≠ 0) :
    ∃ β : HBMultiIndex d, ∃ a : ℝ, a ≠ 0 ∧ HBMultiSymbolPartial β q = Finsupp.single 0 a := by
  classical
  have hs : q.support.Nonempty := Finsupp.support_nonempty_iff.mpr hq
  obtain ⟨β,hβ,hmax⟩ := Finset.exists_max_image q.support HBOrder hs
  let a := q β * ∏ j, ((β j).factorial : ℝ)
  refine ⟨β,a,mul_ne_zero (Finsupp.mem_support_iff.mp hβ) (hb_factorial_ne_zero β), ?_⟩
  ext δ
  rw [hb_multi_symbol_coeff]
  by_cases h : δ = 0
  · subst δ
    simp [a]
  · have hq0 : q (δ + β) = 0 := by
      by_contra hn
      have hle := hmax (δ+β) (Finsupp.mem_support_iff.mpr hn)
      have hpos : 0 < HBOrder δ := by
        by_contra! h'
        apply h
        funext j
        have := hb_order_coord δ j
        simp only [Pi.zero_apply]
        omega
      simp only [HBOrder, Pi.add_apply, Finset.sum_add_distrib] at hle
      unfold HBOrder at hpos
      omega
    simp [hq0, Ne.symm h]

lemma hb_eval_one_repr (S : HBSetting) (i : Fin S.K) (q : HBPoly S.d)
    (hq : q ≠ 0) (hclosed : HBDerivativeClosed S i q)
    (L : (Fin (S.n i) → ℝ) →ₗ[ℝ] HBPoly S.d)
    (hL : ∀ a s, HBObservation S i s (L a) = a s) :
    ∃ a : Fin (S.n i) → ℝ, HBEval (L a) (S.nodes i) = 1 := by
  obtain ⟨β,b,hb,hder⟩ := hb_top_symbol_derivative q hq
  obtain ⟨c,hc⟩ := hclosed β
  rw [hder] at hc
  let p : HBPoly S.d := Finsupp.single 0 1
  let a : Fin (S.n i) → ℝ := fun s => HBObservation S i s p
  refine ⟨a, ?_⟩
  have h : HBPair (Finsupp.single 0 b) (HBEval (L a)) (S.nodes i) =
      HBPair (Finsupp.single 0 b) (HBEval p) (S.nodes i) := by
    rw [← hc, hb_pair_combine, hb_pair_combine]
    change (∑ s, c s * HBObservation S i s (L a)) = ∑ s, c s * HBObservation S i s p
    simp [hL, a]
  rw [hb_pair_constant, hb_pair_constant] at h
  have hp : HBEval p (S.nodes i) = 1 := by simp [p, HBEval]
  rw [hp, mul_one] at h
  exact mul_left_cancel₀ hb (by rwa [mul_one])

noncomputable def hb_corr_node_linear (S : HBSetting) (i : Fin S.K)
    (L : (Fin (S.n i) → ℝ) →ₗ[ℝ] HBPoly S.d) : HBValues S →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (fun β : HBMultiIndex S.d => ∏ j, S.nodes i j ^ β j)).comp
    (L.comp ({
      toFun := fun y s => -hb_solution S y (S.nodes i) (Sum.inl ⟨i,s⟩) / S.rho i (S.nodes i)
      map_add' := by
        intro y z
        funext s
        simp only [← hb_solution_linear_apply, map_add, Pi.add_apply, neg_add, add_div]
      map_smul' := by
        intro a y
        funext s
        simp only [← hb_solution_linear_apply, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
    } : HBValues S →ₗ[ℝ] (Fin (S.n i) → ℝ)))

lemma hb_corr_node_linear_apply (S : HBSetting) (i : Fin S.K)
    (L : (Fin (S.n i) → ℝ) →ₗ[ℝ] HBPoly S.d) (y : HBValues S) :
    hb_corr_node_linear S i L y = HBEval (hb_corr S i y L (S.nodes i)) (S.nodes i) := by
  simp [hb_corr_node_linear, hb_eval_linear_combination, hb_corr]

lemma hb_part5_proof : part5 := by
  intro S i q ha ho hq hclosed hconst yi
  obtain ⟨b,hb,hder⟩ := hconst
  have hq0 : q ≠ 0 := by
    intro h
    have he := hb_laplacian_iterate_linear_apply q (S.alpha / 2)
    rw [hder, h, map_zero] at he
    have := congrArg (fun p : HBPoly S.d => p 0) he
    exact hb (by simpa using this.symm)
  obtain ⟨L,hdL,hL⟩ := hb_exists_node_inverse S ha i
  let F := hb_corr_node_linear S i L
  let ℓ := F.comp (hb_extend_other S i)
  have hnz : ℓ ≠ 0 := by
    obtain ⟨v,hv⟩ := hb_eval_one_repr S i q hq0 hclosed L hL
    obtain ⟨y,hy,hys⟩ := hb_node_multiplier_realize S ha i ho
      (fun s => -S.rho i (S.nodes i) * v s)
    have hρ := ((ha.2.2.2.2.2.2.2.1 i).2 _ (ha.2.2.1 i)).ne'
    have he : hb_corr S i y L (S.nodes i) = L v := by
      unfold hb_corr
      congr 1
      funext s
      rw [hys]
      field_simp
    have hsplit : y = hb_extend_other S i (HBRestrictOther S i y) := by
      conv_lhs => rw [hb_data_split S i 0 y hy]
      have hbase : hb_base_data S i 0 = 0 := by
        funext j s
        by_cases h : j = i <;> simp [hb_base_data, h]
      rw [hbase, zero_add]
    intro hzero
    have hval : ℓ (HBRestrictOther S i y) = 1 := by
      change F (hb_extend_other S i (HBRestrictOther S i y)) = 1
      rw [← hsplit, hb_corr_node_linear_apply, he, hv]
    simp [hzero] at hval
  refine ⟨ℓ, -F (hb_base_data S i yi), hnz, ?_⟩
  intro y u hy hu hrep
  obtain ⟨c,hc⟩ := hq
  have herr := hb_global_error S ha i y u hu q hclosed c hc L hdL hL
  rw [hrep.2 c hc, sub_self, hder, hb_pair_constant, ← hb_corr_node_linear_apply] at herr
  have hF : F y = 0 := (mul_eq_zero.mp herr.symm).resolve_left hb
  rw [hb_data_split S i yi y hy, map_add] at hF
  change ℓ (HBRestrictOther S i y) = _
  change F (hb_extend_other S i (HBRestrictOther S i y)) = _
  linarith

lemma hb_coeff_linear_injective {d m : ℕ} :
    Function.Injective (hb_coeff_linear (d := d) (m := m)) := by
  intro a b h
  funext β
  have he := congrArg (fun p : HBPoly d => p β.val) h
  simpa [hb_coeff_linear, hb_coeff_poly_apply, β.property] using he

lemma hb_exists_complement_inverse (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K)
    (G : HBInner S.d) (hG : HBInnerOK S G) :
    ∃ L : (Fin (S.n i) → ℝ) →ₗ[ℝ] HBPoly S.d,
      (∀ a, HBComplement S i G (L a)) ∧ (∀ a s, HBObservation S i s (L a) = a s) := by
  classical
  let F := (hb_node_matrix S i).mulVecLin
  let N := LinearMap.ker F
  let B : LinearMap.BilinForm ℝ (HBDegreeIndex S.d S.m → ℝ) :=
    G.compl₁₂ hb_coeff_linear hb_coeff_linear
  let R := B.orthogonal N
  have hB (a b) : B a b = B b a := hG.1 _ _ (hb_coeff_poly_degree a) (hb_coeff_poly_degree b)
  have hRefl : B.IsRefl := fun a b h => (hB b a).trans h
  have hdis : Disjoint N R := by
    rw [Submodule.disjoint_def]
    intro a hN hR
    by_contra hn
    have hpos : 0 < B a a := hG.2 _ (hb_coeff_poly_degree a)
      (fun h => hn (hb_coeff_linear_injective (by simpa using h)))
    exact hpos.ne' (hR a hN)
  have hcompl : IsCompl N R := (B.isCompl_orthogonal_iff_disjoint hRefl).mpr hdis
  have hF : Function.Surjective F := hb_node_matrix_surj S ha i
  obtain ⟨J,hJ⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hF)
  let P := R.projection N hcompl.symm
  let L := hb_coeff_linear.comp (P.comp J)
  refine ⟨L, ?_, ?_⟩
  · intro a
    refine ⟨hb_coeff_poly_degree _, ?_⟩
    intro n hn
    let c : HBDegreeIndex S.d S.m → ℝ := fun β => n β.val
    have hc : hb_coeff_poly c = n := hb_coeff_poly_of_degree n hn.1
    have hcN : c ∈ N := by
      change F c = 0
      funext s
      change (hb_obs_matrix S).mulVec c ⟨i,s⟩ = 0
      rw [hb_obs_matrix_apply, hc, hn.2]
    have hPR : P (J a) ∈ R := Submodule.projection_apply_mem hcompl.symm _
    have he : B c (P (J a)) = 0 := hPR c hcN
    rw [hB] at he
    change G (hb_coeff_poly (P (J a))) (hb_coeff_poly c) = 0 at he
    rwa [hc] at he
  · intro a s
    have hker : J a - P (J a) ∈ N := Submodule.sub_projection_mem hcompl.symm _
    have hdiff : F (J a - P (J a)) = 0 := hker
    rw [map_sub, sub_eq_zero] at hdiff
    have he := congrArg (fun f : _ →ₗ[ℝ] _ => f a) hJ
    have hs : F (P (J a)) = a := hdiff.symm.trans he
    have hh := congrFun hs s
    change (hb_obs_matrix S).mulVec (P (J a)) ⟨i,s⟩ = a s at hh
    rwa [hb_obs_matrix_apply] at hh

abbrev HBLocalArg (S : HBSetting) := HBPoint S.d × ℝ

noncomputable def hb_local_inv_weight (S : HBSetting) (i : Fin S.K) (a : HBLocalArg S)
    (o : HBRow S) : ℝ :=
  if o.1 = i then a.2 / S.rho i a.1 else hb_inv_weight S a.1 o

noncomputable def hb_local_system (S : HBSetting) (i : Fin S.K) (a : HBLocalArg S) :
    Matrix (HBSystemIndex S) (HBSystemIndex S) ℝ := by
  classical
  exact Matrix.fromBlocks (Matrix.diagonal (hb_local_inv_weight S i a)) (hb_obs_matrix S)
    (hb_obs_matrix S).transpose 0

lemma hb_local_system_diag (S : HBSetting) (i : Fin S.K) (x : HBPoint S.d) :
    hb_local_system S i (x, HBTime S i x) = hb_system S x := by
  classical
  unfold hb_local_system hb_system
  congr 1
  ext r s
  by_cases h : r = s
  · subst s
    by_cases hr : r.1 = i <;> simp [hb_local_inv_weight, hr, hb_inv_weight, HBTime, hb_t]
  · simp [h]

lemma hb_local_system_smooth (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K)
    (r s : HBSystemIndex S) (n : ℕ) :
    ContDiffOn ℝ n (fun a => hb_local_system S i a r s) (Prod.fst ⁻¹' S.Ω) := by
  classical
  cases r <;> cases s
  · unfold hb_local_system
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
    split_ifs with h
    · unfold hb_local_inv_weight
      split_ifs
      · exact contDiff_snd.contDiffOn.div
          (((ha.2.2.2.2.2.2.2.1 i).1 n).comp contDiff_fst.contDiffOn (Set.mapsTo_preimage _ _))
          (fun a ha' => ((ha.2.2.2.2.2.2.2.1 i).2 a.1 ha').ne')
      · exact (hb_inv_weight_smooth S ha _ n).comp contDiff_fst.contDiffOn (Set.mapsTo_preimage _ _)
    · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const

lemma hb_det_smooth_general {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {ι : Type} [Fintype ι] [DecidableEq ι] {U : Set A} (F : A → Matrix ι ι ℝ) (n : ℕ)
    (hF : ∀ r s, ContDiffOn ℝ n (fun x => F x r s) U) :
    ContDiffOn ℝ n (fun x => (F x).det) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  apply contDiffOn_const.mul
  exact contDiffOn_prod (fun j _ => hF (σ j) j)

noncomputable def hb_local_V (S : HBSetting) (i : Fin S.K) : Set (HBLocalArg S) :=
  {a | a.1 ∈ S.Ω ∧ (hb_local_system S i a).det ≠ 0}

lemma hb_local_V_open (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) :
    IsOpen (hb_local_V S i) := by
  classical
  have h : ContinuousOn (fun a => (hb_local_system S i a).det) (Prod.fst ⁻¹' S.Ω) :=
    (hb_det_smooth_general _ 0 (hb_local_system_smooth S ha i · · 0)).continuousOn
  exact h.isOpen_inter_preimage (ha.2.1.preimage continuous_fst) isOpen_compl_singleton

lemma hb_local_V_node (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) :
    (S.nodes i, (0 : ℝ)) ∈ hb_local_V S i := by
  change S.nodes i ∈ S.Ω ∧ (hb_local_system S i (S.nodes i, 0)).det ≠ 0
  rw [show (S.nodes i, (0 : ℝ)) = (S.nodes i, HBTime S i (S.nodes i)) by rw [hb_time_node S ha i],
    hb_local_system_diag]
  exact ⟨ha.2.2.1 i, hb_system_det_ne_zero S ha (ha.2.2.1 i)⟩

noncomputable def hb_local_solution (S : HBSetting) (i : Fin S.K) (y : HBValues S)
    (a : HBLocalArg S) : HBSystemIndex S → ℝ := by
  classical
  exact (hb_local_system S i a).det⁻¹ • (hb_local_system S i a).cramer (hb_system_rhs S y)

lemma hb_local_solution_eq (S : HBSetting) (i : Fin S.K) (y : HBValues S)
    {a : HBLocalArg S} (ha : a ∈ hb_local_V S i) :
    (hb_local_system S i a).mulVec (hb_local_solution S i y a) = hb_system_rhs S y := by
  classical
  rw [hb_local_solution, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul,
    inv_mul_cancel₀ ha.2, one_smul]

lemma hb_local_solution_smooth (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) (y : HBValues S)
    (r : HBSystemIndex S) (n : ℕ) :
    ContDiffOn ℝ n (fun a => hb_local_solution S i y a r) (hb_local_V S i) := by
  classical
  have hsub : hb_local_V S i ⊆ Prod.fst ⁻¹' S.Ω := fun a h => h.1
  have hs (r s) : ContDiffOn ℝ n (fun a => hb_local_system S i a r s) (hb_local_V S i) :=
    (hb_local_system_smooth S ha i r s n).mono hsub
  have h1 : ContDiffOn ℝ n (fun a => (hb_local_system S i a).det⁻¹) (hb_local_V S i) :=
    (hb_det_smooth_general _ n hs).inv (fun _ ha' => ha'.2)
  have h2 : ContDiffOn ℝ n (fun a => ((hb_local_system S i a).updateCol r (hb_system_rhs S y)).det)
      (hb_local_V S i) := by
    apply hb_det_smooth_general
    intro b c
    by_cases h : c = r
    · subst c
      simpa [Matrix.updateCol_apply] using
        (contDiffOn_const : ContDiffOn ℝ n (fun _ : HBLocalArg S => hb_system_rhs S y b) (hb_local_V S i))
    · simpa [Matrix.updateCol_apply, h] using hs b c
  simpa only [hb_local_solution, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] using h1.mul h2

noncomputable def hb_local_fit (S : HBSetting) (i : Fin S.K) (y : HBValues S) (a : HBLocalArg S) :
    HBPoly S.d := hb_coeff_poly (fun β => hb_local_solution S i y a (Sum.inr β))

lemma hb_local_fit_diag (S : HBSetting) (i : Fin S.K) (y : HBValues S) (x : HBPoint S.d) :
    hb_local_fit S i y (x, HBTime S i x) = hb_fit S y x := by
  simp [hb_local_fit, hb_fit, hb_local_solution, hb_solution, hb_local_system_diag]

lemma hb_local_solution_residual (S : HBSetting) (i : Fin S.K) (y : HBValues S)
    {a : HBLocalArg S} (ha : a ∈ hb_local_V S i) (o : HBRow S) :
    HBObservation S o.1 o.2 (hb_local_fit S i y a) - y o.1 o.2 =
      -(hb_local_inv_weight S i a o * hb_local_solution S i y a (Sum.inl o)) := by
  classical
  have h := hb_local_solution_eq S i y ha
  unfold hb_local_system at h
  rw [Matrix.fromBlocks_mulVec] at h
  have he := congrFun h (Sum.inl o)
  simp only [Matrix.mulVec_diagonal, Pi.add_apply, hb_system_rhs, Sum.elim_inl] at he
  change hb_local_inv_weight S i a o * hb_local_solution S i y a (Sum.inl o) +
      (hb_obs_matrix S).mulVec (fun β => hb_local_solution S i y a (Sum.inr β)) o = y o.1 o.2 at he
  rw [hb_obs_matrix_apply, ← hb_local_fit] at he
  linarith

lemma hb_local_solution_normal (S : HBSetting) (i : Fin S.K) (y : HBValues S)
    {a : HBLocalArg S} (ha : a ∈ hb_local_V S i) (v : HBPoly S.d) (hv : HBDegreeLE S.m v) :
    ∑ o : HBRow S, hb_local_solution S i y a (Sum.inl o) * HBObservation S o.1 o.2 v = 0 := by
  classical
  let b : HBRow S → ℝ := fun o => hb_local_solution S i y a (Sum.inl o)
  have h := hb_local_solution_eq S i y ha
  unfold hb_local_system at h
  rw [Matrix.fromBlocks_mulVec] at h
  have h₂ : (hb_obs_matrix S).transpose.mulVec b = 0 := by
    funext β
    have he := congrFun h (Sum.inr β)
    simpa [b, hb_system_rhs, Function.comp_def] using he
  let c : HBDegreeIndex S.d S.m → ℝ := fun β => v β.val
  have hdot : dotProduct b ((hb_obs_matrix S).mulVec c) = 0 := by
    rw [← Matrix.dotProduct_transpose_mulVec, h₂, dotProduct_zero]
  have he (o : HBRow S) : (hb_obs_matrix S).mulVec c o = HBObservation S o.1 o.2 v := by
    rw [hb_obs_matrix_apply, hb_coeff_poly_of_degree v hv]
  change (∑ o : HBRow S, b o * (hb_obs_matrix S).mulVec c o) = 0 at hdot
  simp_rw [he] at hdot
  exact hdot

noncomputable def hb_local_corr (S : HBSetting) (i : Fin S.K) (y : HBValues S)
    (L : (Fin (S.n i) → ℝ) →ₗ[ℝ] HBPoly S.d) (a : HBLocalArg S) : HBPoly S.d :=
  L (fun s => -hb_local_solution S i y a (Sum.inl ⟨i,s⟩) / S.rho i a.1)

lemma hb_local_corr_smooth (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) (y : HBValues S)
    (L : (Fin (S.n i) → ℝ) →ₗ[ℝ] HBPoly S.d) :
    HBSmoothPolynomialMap (hb_local_V S i) (hb_local_corr S i y L) := by
  intro β n
  simp only [hb_local_corr]
  have he (a : HBLocalArg S) :
      L (fun s => -hb_local_solution S i y a (Sum.inl ⟨i,s⟩) / S.rho i a.1) β =
      ∑ s : Fin (S.n i), (-hb_local_solution S i y a (Sum.inl ⟨i,s⟩) / S.rho i a.1) *
        L (Pi.single s 1) β := by
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro s _
    congr 3
    funext j
    by_cases h : s = j
    · subst j; simp
    · simp [h, Ne.symm h]
  simp_rw [he]
  apply ContDiffOn.sum
  intro s _
  exact (((hb_local_solution_smooth S ha i y _ n).neg.div
    (((ha.2.2.2.2.2.2.2.1 i).1 n).comp contDiff_fst.contDiffOn (fun a h => h.1))
    (fun a h => ((ha.2.2.2.2.2.2.2.1 i).2 a.1 h.1).ne')).mul contDiffOn_const)

lemma hb_local_fit_smooth (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K) (y : HBValues S) :
    HBSmoothPolynomialMap (hb_local_V S i) (hb_local_fit S i y) := by
  intro β n
  simp only [hb_local_fit, hb_coeff_poly_apply]
  split_ifs
  · exact hb_local_solution_smooth S ha i y _ n
  · exact contDiffOn_const

lemma hb_frozen_rows (S : HBSetting) (y : HBValues S) (i : Fin S.K)
    (x : HBPoint S.d) (p : HBPoly S.d) :
    HBFrozenObjective S y i x p = ∑ o : HBRow S,
      if o.1 ≠ i then (HBWeight S o.1 x / S.rho i x) *
        (HBObservation S o.1 o.2 p - y o.1 o.2)^2 else 0 := by
  classical
  unfold HBFrozenObjective
  rw [Fintype.sum_sigma, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ≠ i <;> simp [h, Finset.mul_sum]

lemma hb_frozen_gap (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S) (i : Fin S.K)
    {x : HBPoint S.d} (hx : (x, (0 : ℝ)) ∈ hb_local_V S i)
    (hn : ∀ j : Fin S.K, j ≠ i → x ≠ S.nodes j)
    (p : HBPoly S.d) (hp : HBDegreeLE S.m p)
    (hobs : ∀ s, HBObservation S i s p = y i s) :
    HBFrozenObjective S y i x p = HBFrozenObjective S y i x (hb_local_fit S i y (x,0)) +
      ∑ o : HBRow S, if o.1 ≠ i then (HBWeight S o.1 x / S.rho i x) *
        (HBObservation S o.1 o.2 p - HBObservation S o.1 o.2 (hb_local_fit S i y (x,0)))^2 else 0 := by
  classical
  let f := hb_local_fit S i y (x,0)
  let b : HBRow S → ℝ := fun o => hb_local_solution S i y (x,0) (Sum.inl o)
  have hf (s : Fin (S.n i)) : HBObservation S i s f = y i s := by
    have h := hb_local_solution_residual S i y hx ⟨i,s⟩
    apply sub_eq_zero.mp
    simpa [f, hb_local_inv_weight] using h
  have hv : HBDegreeLE S.m (p-f) := hb_degree_sub hp (hb_coeff_poly_degree _)
  have hnormal := hb_local_solution_normal S i y hx (p-f) hv
  have hsub (o : HBRow S) : HBObservation S o.1 o.2 (p-f) =
      HBObservation S o.1 o.2 p - HBObservation S o.1 o.2 f := by
    rw [← hb_observation_linear_apply, map_sub, hb_observation_linear_apply, hb_observation_linear_apply]
  simp_rw [hsub] at hnormal
  have he (o : HBRow S) :
      (if o.1 ≠ i then (HBWeight S o.1 x / S.rho i x) * (HBObservation S o.1 o.2 p - y o.1 o.2)^2 else 0) =
      (if o.1 ≠ i then (HBWeight S o.1 x / S.rho i x) * (HBObservation S o.1 o.2 f - y o.1 o.2)^2 else 0) +
      (if o.1 ≠ i then (HBWeight S o.1 x / S.rho i x) *
        (HBObservation S o.1 o.2 p - HBObservation S o.1 o.2 f)^2 else 0) -
      2 / S.rho i x * (b o * (HBObservation S o.1 o.2 p - HBObservation S o.1 o.2 f)) := by
    by_cases h : o.1 = i
    · obtain ⟨j,s⟩ := o
      change j = i at h
      subst j
      simp [hf, hobs]
    · simp only [h, ne_eq, not_false_eq_true, ite_true]
      have hr := hb_local_solution_residual S i y hx o
      simp only [hb_local_inv_weight, h, ite_false] at hr
      have hw := hb_weight_mul_inv S ha hx.1 o (hn o.1 h)
      change HBObservation S o.1 o.2 f - y o.1 o.2 = -(hb_inv_weight S x o * b o) at hr
      have hh : (HBWeight S o.1 x / S.rho i x) *
          (HBObservation S o.1 o.2 f - y o.1 o.2) = -b o / S.rho i x := by
        rw [hr]
        calc
          _ = -(HBWeight S o.1 x * hb_inv_weight S x o) * b o / S.rho i x := by ring
          _ = _ := by rw [hw]; ring
      calc
        _ = (HBWeight S o.1 x / S.rho i x) *
            (HBObservation S o.1 o.2 f - y o.1 o.2)^2 +
            (HBWeight S o.1 x / S.rho i x) *
              (HBObservation S o.1 o.2 p - HBObservation S o.1 o.2 f)^2 +
            2 * ((HBWeight S o.1 x / S.rho i x) *
              (HBObservation S o.1 o.2 f - y o.1 o.2)) *
              (HBObservation S o.1 o.2 p - HBObservation S o.1 o.2 f) := by ring
        _ = _ := by rw [hh]; ring
  rw [hb_frozen_rows, hb_frozen_rows]
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  change _ + _ - 2 / S.rho i x * (∑ o : HBRow S, hb_local_solution S i y (x,0) (Sum.inl o) *
    (HBObservation S o.1 o.2 p - HBObservation S o.1 o.2 f)) = _
  rw [hnormal, mul_zero, sub_zero]

lemma hb_frozen_min (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S) (i : Fin S.K)
    {x : HBPoint S.d} (hx : (x, (0 : ℝ)) ∈ hb_local_V S i)
    (hn : ∀ j : Fin S.K, j ≠ i → x ≠ S.nodes j)
    (p : HBPoly S.d) (hp : HBDegreeLE S.m p)
    (hobs : ∀ s, HBObservation S i s p = y i s) :
    HBFrozenObjective S y i x (hb_local_fit S i y (x,0)) ≤ HBFrozenObjective S y i x p ∧
    (HBFrozenObjective S y i x p ≤ HBFrozenObjective S y i x (hb_local_fit S i y (x,0)) →
      p = hb_local_fit S i y (x,0)) := by
  classical
  let f := hb_local_fit S i y (x,0)
  let g : HBRow S → ℝ := fun o => if o.1 ≠ i then (HBWeight S o.1 x / S.rho i x) *
        (HBObservation S o.1 o.2 p - HBObservation S o.1 o.2 f)^2 else 0
  have hpos (o : HBRow S) (h : o.1 ≠ i) : 0 < HBWeight S o.1 x / S.rho i x :=
    div_pos (hb_weight_pos S ha hx.1 o.1 (hn o.1 h)) ((ha.2.2.2.2.2.2.2.1 i).2 x hx.1)
  have hnon (o : HBRow S) : 0 ≤ g o := by
    unfold g
    split_ifs with h
    · exact mul_nonneg (hpos o h).le (sq_nonneg _)
    · rfl
  have hgap : HBFrozenObjective S y i x p = HBFrozenObjective S y i x f + ∑ o, g o :=
    hb_frozen_gap S ha y i hx hn p hp hobs
  constructor
  · rw [hgap]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun o _ => hnon o)
  · intro h
    rw [hgap] at h
    have hs : ∑ o, g o = 0 := le_antisymm (by linarith) (Finset.sum_nonneg fun o _ => hnon o)
    apply sub_eq_zero.mp
    apply ha.2.2.2.2.2.2.2.2.2 _ (hb_degree_sub hp (hb_coeff_poly_degree _))
    intro j s
    rw [← hb_observation_linear_apply, map_sub, hb_observation_linear_apply, hb_observation_linear_apply]
    by_cases hj : j = i
    · subst j
      have hr := hb_local_solution_residual S i y hx ⟨i,s⟩
      have hf : HBObservation S i s f = y i s := by
        apply sub_eq_zero.mp
        simpa [f, hb_local_inv_weight] using hr
      change HBObservation S i s p - HBObservation S i s f = 0
      rw [hobs, hf, sub_self]
    · have hg := (Finset.sum_eq_zero_iff_of_nonneg (fun o _ => hnon o)).mp hs ⟨j,s⟩ (Finset.mem_univ _)
      change (if j ≠ i then (HBWeight S j x / S.rho i x) *
        (HBObservation S j s p - HBObservation S j s f)^2 else 0) = 0 at hg
      rw [ite_eq_left hj] at hg
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hg).resolve_left (hpos ⟨j,s⟩ hj).ne')

lemma hb_degree_add {d m : ℕ} {p q : HBPoly d}
    (hp : HBDegreeLE m p) (hq : HBDegreeLE m q) : HBDegreeLE m (p+q) := by
  intro β hβ
  by_contra! h
  have hp0 : p β = 0 := by by_contra hn; exact (not_le_of_gt h) (hp β hn)
  have hq0 : q β = 0 := by by_contra hn; exact (not_le_of_gt h) (hq β hn)
  simp [hp0,hq0] at hβ

lemma hb_part1_proof : part1 := by
  intro S y G ha hG
  classical
  refine ⟨hb_approximant S y, hb_approximant_spec S ha y, ?_⟩
  intro i
  obtain ⟨L,hdL,hL⟩ := hb_exists_complement_inverse S ha i G hG
  let V := hb_local_V S i
  let U : Set (HBPoint S.d) :=
    ((fun x => (x, (0 : ℝ))) ⁻¹' V ∩ (fun x => (x, HBTime S i x)) ⁻¹' V) ∩
      ⋂ j : {j : Fin S.K // j ≠ i}, ({S.nodes j.val} : Set (HBPoint S.d))ᶜ
  let pStar := L (y i)
  let s := hb_local_corr S i y L
  let n : HBLocalArg S → HBPoly S.d := fun a => hb_local_fit S i y a - pStar - a.2 • s a
  let ν : HBPoint S.d → HBPoly S.d := fun x => n (x, HBTime S i x)
  let σ : HBPoint S.d → HBPoly S.d := fun x => s (x, HBTime S i x)
  have hV : IsOpen V := hb_local_V_open S ha i
  have hzV : (S.nodes i, (0 : ℝ)) ∈ V := hb_local_V_node S ha i
  have hU : IsOpen U := by
    apply IsOpen.inter
    · exact (hV.preimage (continuous_id.prodMk continuous_const)).inter
        (hV.preimage (continuous_id.prodMk (hb_t_smooth S i 0).continuous))
    · exact isOpen_iInter_of_finite fun _ => isOpen_compl_singleton
  have hzU : S.nodes i ∈ U := by
    refine ⟨⟨hzV, ?_⟩, ?_⟩
    · change (S.nodes i, HBTime S i (S.nodes i)) ∈ V
      rwa [hb_time_node S ha i]
    · simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff]
      intro j h
      exact j.property (ha.2.2.2.1 h.symm)
  have hUΩ : U ⊆ S.Ω := fun x hx => hx.1.1.1
  have hother (x : HBPoint S.d) (hx : x ∈ U) (j : Fin S.K) (hj : j ≠ i) :
      x ≠ S.nodes j := by
    have h := Set.mem_iInter.mp hx.2 ⟨j,hj⟩
    simpa using h
  have hdiag (x : HBPoint S.d) (hx : x ∈ U) : (x, HBTime S i x) ∈ V := hx.1.2
  have hzero (x : HBPoint S.d) (hx : x ∈ U) : (x, (0 : ℝ)) ∈ V := hx.1.1
  have hs (a : HBLocalArg S) : HBComplement S i G (s a) := hdL _
  have hn (a : HBLocalArg S) (ha' : a ∈ V) : HBNull S i (n a) := by
    refine ⟨hb_degree_sub (hb_degree_sub (hb_coeff_poly_degree _) (hdL _).1)
      (hb_degree_smul (hs a).1 _), ?_⟩
    intro j
    rw [← hb_observation_linear_apply]
    simp only [n, map_sub, map_smul, smul_eq_mul, hb_observation_linear_apply, pStar, s, hb_local_corr, hL]
    rw [hb_local_solution_residual S i y ha' ⟨i,j⟩]
    simp only [hb_local_inv_weight, ite_true]
    ring
  have hss : HBSmoothPolynomialMap V s := hb_local_corr_smooth S ha i y L
  have hnn : HBSmoothPolynomialMap V n := by
    intro β k
    exact ((hb_local_fit_smooth S ha i y β k).sub contDiffOn_const).sub
      (contDiff_snd.contDiffOn.mul (hss β k))
  have hν : HBSmoothPolynomialMap U ν := fun β k =>
    (hnn β k).comp (contDiff_id.prodMk (hb_t_smooth S i k)).contDiffOn hdiag
  have hσ : HBSmoothPolynomialMap U σ := fun β k =>
    (hss β k).comp (contDiff_id.prodMk (hb_t_smooth S i k)).contDiffOn hdiag
  have hrepr (a : HBLocalArg S) :
      hb_local_fit S i y a = pStar + n a + a.2 • s a := by dsimp [n]; abel
  let C : HBLocal S := ⟨U,V,pStar,ν,σ,n,s⟩
  refine ⟨C, hU, hUΩ, hzU, ?_, hdL _, hL _, ?_, hν, hσ, ?_,
    hV, hzV, hnn, hss, ?_, ?_, ?_, ?_⟩
  · change U ∩ Set.range S.nodes = {S.nodes i}
    ext x
    constructor
    · rintro ⟨hx,⟨j,rfl⟩⟩
      by_cases hj : j = i
      · simp [hj]
      · exact False.elim (hother _ hx j hj rfl)
    · intro hx
      have h : x = S.nodes i := hx
      subst x
      exact ⟨hzU, ⟨i,rfl⟩⟩
  · exact fun x hx => ⟨hn _ (hdiag x hx), hs _⟩
  · intro x hx hxi p
    have hall (j : Fin S.K) : x ≠ S.nodes j := by
      by_cases hj : j = i
      · simpa [hj] using hxi
      · exact hother x hx j hj
    have he : hb_fit S y x = pStar + ν x + HBTime S i x • σ x := by
      rw [← hb_local_fit_diag S i y x]
      exact hrepr _
    change HBIsMinimizer S y x p ↔ p = pStar + ν x + HBTime S i x • σ x
    rw [← he]
    constructor
    · intro hp
      exact hb_fit_unique S ha y (hUΩ hx) hall p hp.1 (hp.2 _ (hb_fit_degree S y x))
    · rintro rfl
      exact ⟨hb_fit_degree S y x, hb_fit_minimizes S ha y (hUΩ hx) hall⟩
  · exact fun a ha' => ⟨hn a ha', hs a⟩
  · exact fun x hx => ⟨hdiag x hx, hzero x hx, rfl, rfl⟩
  · intro x hx w
    change (HBNull S i w ∧ (∀ v : HBPoly S.d, HBNull S i v →
      HBFrozenObjective S y i x (pStar + w) ≤ HBFrozenObjective S y i x (pStar + v))) ↔ w = n (x,0)
    have hf : hb_local_fit S i y (x,0) = pStar + n (x,0) := by
      simpa using hrepr (x,0)
    have hnn' := hn (x,0) (hzero x hx)
    have hobs (v : HBPoly S.d) (hv : HBNull S i v) (j : Fin (S.n i)) :
        HBObservation S i j (pStar + v) = y i j := by
      rw [← hb_observation_linear_apply, map_add, hb_observation_linear_apply, hb_observation_linear_apply,
        hv.2, add_zero]
      exact hL _ _
    have hmin (v : HBPoly S.d) (hv : HBNull S i v) :=
      hb_frozen_min S ha y i (hzero x hx) (hother x hx) (pStar + v)
        (hb_degree_add (hdL _).1 hv.1) (hobs v hv)
    constructor
    · intro h
      have hle := h.2 _ hnn'
      rw [← hf] at hle
      have he := (hmin w h.1).2 hle
      rw [hf] at he
      exact add_left_cancel he
    · rintro rfl
      refine ⟨hnn', fun v hv => ?_⟩
      rw [← hf]
      exact (hmin v hv).1
  · change HBEval (hb_fit S y (S.nodes i)) (S.nodes i) =
      HBEval (pStar + n (S.nodes i,0)) (S.nodes i)
    rw [← hb_local_fit_diag S i y, hb_time_node S ha i]
    simp [hrepr (S.nodes i,0)]

lemma hb_order_add {d : ℕ} (β γ : HBMultiIndex d) :
    HBOrder (β+γ) = HBOrder β + HBOrder γ := by
  simp [HBOrder, Pi.add_apply, Finset.sum_add_distrib]

lemma hb_laplacian_degree_drop {d : ℕ} (q : HBPoly d) (β : HBMultiIndex d)
    (h : HBLaplacian q β ≠ 0) :
    ∃ δ, q δ ≠ 0 ∧ HBOrder β + 2 = HBOrder δ := by
  classical
  rw [hb_laplacian_eq, Finset.sum_apply'] at h
  obtain ⟨j,_,hj⟩ : ∃ j ∈ (Finset.univ : Finset (Fin d)),
      hb_symbol_partial j (hb_symbol_partial j q) β ≠ 0 := by
    by_contra! hh
    exact h (Finset.sum_eq_zero hh)
  rw [hb_symbol_partial_coeff, hb_symbol_partial_coeff] at hj
  let δ := (β + Pi.single j 1) + Pi.single j 1
  have hδ : q δ ≠ 0 := by
    intro he
    simp [δ, he] at hj
  refine ⟨δ,hδ,?_⟩
  have he : HBOrder (Pi.single j 1 : HBMultiIndex d) = 1 := by
    simp [HBOrder, Pi.single_apply]
  simp [δ, hb_order_add, he]

lemma hb_iterate_laplacian_degree {d : ℕ} (q : HBPoly d) (r : ℕ) (β : HBMultiIndex d)
    (h : HBIterate HBLaplacian r q β ≠ 0) :
    HBOrder β + 2*r ≤ HBDegree q := by
  induction r generalizing β with
  | zero => simpa [HBIterate] using hb_degree_bound q β h
  | succ r ih =>
    obtain ⟨δ,hδ,he⟩ := hb_laplacian_degree_drop _ β h
    have hle := ih δ hδ
    omega

lemma hb_power_degree (S : HBSetting) (ha : HBAssumptions S) (q : HBPoly S.d) (k : ℕ)
    (h : HBPowerLaplacian S q k ≠ 0) :
    (HBDegree (HBPowerLaplacian S q k) : ℤ) ≤
      (HBDegree q : ℤ) - (k : ℤ) * (S.alpha : ℤ) := by
  classical
  obtain ⟨β,hβ,he⟩ := Finset.exists_mem_eq_sup _ (Finsupp.support_nonempty_iff.mpr h) HBOrder
  change HBDegree (HBPowerLaplacian S q k) = HBOrder β at he
  have hle := hb_iterate_laplacian_degree q (k*S.alpha/2) β (Finsupp.mem_support_iff.mp hβ)
  have hα : S.alpha = 2 * (S.alpha / 2) := by
    have := ha.2.2.2.2.2.2.1
    omega
  have hmul : 2 * (k*S.alpha/2) = k*S.alpha := by
    rw [hα, ← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
    simp
  rw [hmul, ← he] at hle
  have hi : (HBDegree (HBPowerLaplacian S q k) : ℤ) + (k : ℤ) * (S.alpha : ℤ) ≤ HBDegree q := by
    exact_mod_cast hle
  linarith

lemma hb_iterate_laplacian_add {d : ℕ} (r s : ℕ) (q : HBPoly d) :
    HBIterate HBLaplacian (r+s) q =
      HBIterate HBLaplacian r (HBIterate HBLaplacian s q) := by
  induction r with
  | zero => simp [HBIterate]
  | succ r ih =>
    rw [Nat.succ_add, HBIterate, HBIterate, ih]

lemma hb_iterate_laplacian_zero {d : ℕ} (r : ℕ) :
    HBIterate HBLaplacian r (0 : HBPoly d) = 0 := by
  rw [← hb_laplacian_iterate_linear_apply, map_zero]

lemma hb_power_succ (S : HBSetting) (ha : HBAssumptions S) (q : HBPoly S.d) (k : ℕ) :
    HBPowerLaplacian S q (k+1) =
      HBIterate HBLaplacian (S.alpha / 2) (HBPowerLaplacian S q k) := by
  have hα : S.alpha = 2 * (S.alpha / 2) := by
    have := ha.2.2.2.2.2.2.1
    omega
  unfold HBPowerLaplacian
  have h (l : ℕ) : l*S.alpha/2 = l*(S.alpha/2) := by
    conv_lhs => rw [hα]
    rw [← Nat.mul_assoc, Nat.mul_comm l 2, Nat.mul_assoc]
    simp
  rw [h, h, Nat.add_mul, one_mul, add_comm, hb_iterate_laplacian_add]

lemma hb_power_max (S : HBSetting) (ha : HBAssumptions S) (q : HBPoly S.d) (hq : q ≠ 0) :
    ∃ kStar : ℕ,
      HBPowerLaplacian S q kStar ≠ 0 ∧
      (∀ k : ℕ, HBPowerLaplacian S q k ≠ 0 → k ≤ kStar) ∧
      (∀ k : ℕ, HBPowerLaplacian S q k ≠ 0 →
        (HBDegree (HBPowerLaplacian S q k) : ℤ) ≤
          (HBDegree q : ℤ) - (k : ℤ) * (S.alpha : ℤ)) ∧
      kStar ≤ HBDegree q / S.alpha ∧
      (kStar = 0 ↔ HBIterate HBLaplacian (S.alpha / 2) q = 0) := by
  classical
  have hα := ha.2.2.2.2.2.1
  have hbound (k : ℕ) (hk : HBPowerLaplacian S q k ≠ 0) : k ≤ HBDegree q / S.alpha := by
    have hdeg := hb_power_degree S ha q k hk
    have hnon : (0 : ℤ) ≤ (HBDegree (HBPowerLaplacian S q k) : ℤ) := by positivity
    have hh : (k : ℤ) * (S.alpha : ℤ) ≤ HBDegree q := by linarith
    exact (Nat.le_div_iff_mul_le hα).mpr (by exact_mod_cast hh)
  let A := (Finset.range (HBDegree q / S.alpha + 1)).filter
    (fun k => HBPowerLaplacian S q k ≠ 0)
  have h0 : 0 ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simpa [HBPowerLaplacian, HBIterate] using hq⟩
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image A id ⟨0,h0⟩
  have hk' := (Finset.mem_filter.mp hk).2
  have hmax' (l : ℕ) (hl : HBPowerLaplacian S q l ≠ 0) : l ≤ k :=
    hmax l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound l hl; omega),hl⟩)
  refine ⟨k,hk',hmax',fun l hl => hb_power_degree S ha q l hl,hbound k hk', ?_⟩
  constructor
  · intro h
    by_contra hn
    have h1 := hmax' 1 (by simpa [HBPowerLaplacian] using hn)
    omega
  · intro h
    have hz (n : ℕ) : HBPowerLaplacian S q (n+1) = 0 := by
      induction n with
      | zero => simpa [HBPowerLaplacian] using h
      | succ n ih => rw [hb_power_succ S ha, ih, hb_iterate_laplacian_zero]
    cases k with
    | zero => rfl
    | succ k => exact (hk' (hz k)).elim

lemma hb_local_zero_mem (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K)
    {x : HBPoint S.d} (hx : x ∈ S.Ω) (hn : ∀ j, j ≠ i → x ≠ S.nodes j) :
    (x, (0 : ℝ)) ∈ hb_local_V S i := by
  classical
  refine ⟨hx, ?_⟩
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  suffices hk : ∀ v : HBSystemIndex S → ℝ, (hb_local_system S i (x,0)).mulVec v = 0 → v = 0 by
    intro v w h
    apply sub_eq_zero.mp
    apply hk
    rw [Matrix.mulVec_sub, h, sub_self]
  intro v hv
  let a : HBRow S → ℝ := fun o => v (Sum.inl o)
  let c : HBDegreeIndex S.d S.m → ℝ := fun β => v (Sum.inr β)
  unfold hb_local_system at hv
  rw [Matrix.fromBlocks_mulVec] at hv
  have h1 (o : HBRow S) : hb_local_inv_weight S i (x,0) o * a o +
      (hb_obs_matrix S).mulVec c o = 0 := by
    have he := congrFun hv (Sum.inl o)
    simpa [a,c,Function.comp_def,Matrix.mulVec_diagonal] using he
  have h2 : (hb_obs_matrix S).transpose.mulVec a = 0 := by
    funext β
    have he := congrFun hv (Sum.inr β)
    simpa [a,Function.comp_def] using he
  have hdot : dotProduct a ((hb_obs_matrix S).mulVec c) = 0 := by
    rw [← Matrix.dotProduct_transpose_mulVec, h2, dotProduct_zero]
  have hsum : ∑ o : HBRow S, hb_local_inv_weight S i (x,0) o * (a o)^2 = 0 := by
    have he (o : HBRow S) : hb_local_inv_weight S i (x,0) o * (a o)^2 =
        -(a o * (hb_obs_matrix S).mulVec c o) := by
      calc
        _ = a o * (hb_local_inv_weight S i (x,0) o * a o) := by ring
        _ = _ := by rw [eq_neg_of_add_eq_zero_left (h1 o)]; ring
    simp_rw [he]
    rw [Finset.sum_neg_distrib, ← dotProduct, hdot, neg_zero]
  have hnon (o : HBRow S) : 0 ≤ hb_local_inv_weight S i (x,0) o := by
    by_cases h : o.1 = i
    · simp [hb_local_inv_weight,h]
    · simpa [hb_local_inv_weight,h] using hb_inv_weight_nonneg S ha hx o
  have ha0 : a = 0 := by
    apply hb_obs_matrix_node_ker S ha i a _ h2
    intro o ho
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun o _ => mul_nonneg (hnon o) (sq_nonneg _))).mp
      hsum o (Finset.mem_univ o)
    have hp : 0 < hb_local_inv_weight S i (x,0) o := by
      simpa [hb_local_inv_weight,ho] using hb_inv_weight_pos S ha hx o (hn o.1 ho)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left hp.ne')
  have hc0 : c = 0 := by
    apply hb_obs_matrix_ker S ha
    funext o
    simpa [ha0] using h1 o
  funext o
  cases o with
  | inl o => exact congrFun ha0 o
  | inr β => exact congrFun hc0 β

lemma hb_complement_eq (S : HBSetting) (i : Fin S.K) (G : HBInner S.d) (hG : HBInnerOK S G)
    {p q : HBPoly S.d} (hp : HBComplement S i G p) (hq : HBComplement S i G q)
    (h : ∀ s, HBObservation S i s p = HBObservation S i s q) : p = q := by
  apply sub_eq_zero.mp
  by_contra hn
  have hv : HBNull S i (p-q) := ⟨hb_degree_sub hp.1 hq.1, fun s => by
    rw [← hb_observation_linear_apply, map_sub, hb_observation_linear_apply, hb_observation_linear_apply,h,sub_self]⟩
  have hpos := hG.2 _ hv.1 hn
  have he : G (p-q) (p-q) = 0 := by
    rw [G.map_sub p q, LinearMap.sub_apply, hp.2 _ hv, hq.2 _ hv, sub_self]
  exact hpos.ne' he

lemma hb_null_positive (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K)
    {x : HBPoint S.d} (hx : x ∈ S.Ω) (hn : ∀ j, j ≠ i → x ≠ S.nodes j)
    (p : HBPoly S.d) (hp : HBNull S i p) (h : p ≠ 0) : 0 < HBThetaForm S i x p p := by
  classical
  unfold HBThetaForm HBNodeForm
  have hpos (j : Fin S.K) (hj : j ≠ i) : 0 < HBWeight S j x / S.rho i x :=
    div_pos (hb_weight_pos S ha hx j (hn j hj)) ((ha.2.2.2.2.2.2.2.1 i).2 x hx)
  have hnon (j : Fin S.K) (hj : j ∈ Finset.univ.filter (fun j => j ≠ i)) :
      0 ≤ (HBWeight S j x / S.rho i x) *
        ∑ a : Fin (S.n j), HBObservation S j a p * HBObservation S j a p :=
    mul_nonneg (hpos j (Finset.mem_filter.mp hj).2).le
      (Finset.sum_nonneg fun a _ => mul_self_nonneg _)
  apply lt_of_le_of_ne (Finset.sum_nonneg hnon)
  intro he
  apply h
  apply ha.2.2.2.2.2.2.2.2.2 p hp.1
  intro j s
  by_cases hj : j = i
  · subst j; exact hp.2 s
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg hnon).mp he.symm j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    have hs := (mul_eq_zero.mp hz).resolve_left (hpos j hj).ne'
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      mul_self_nonneg (HBObservation S j a p))).mp hs s (Finset.mem_univ s))

noncomputable def hb_node_obs_linear (S : HBSetting) (i : Fin S.K) :
    HBPoly S.d →ₗ[ℝ] (Fin (S.n i) → ℝ) :=
  LinearMap.pi fun s => hb_observation_linear S i s

lemma hb_node_obs_apply (S : HBSetting) (i : Fin S.K) (p : HBPoly S.d) (s : Fin (S.n i)) :
    hb_node_obs_linear S i p s = HBObservation S i s p :=
  hb_observation_linear_apply S i s p

lemma hb_node_form_add (S : HBSetting) (i : Fin S.K) (p q v : HBPoly S.d) :
    HBNodeForm S i (p+q) v = HBNodeForm S i p v + HBNodeForm S i q v := by
  simp only [HBNodeForm, ← hb_observation_linear_apply]
  simp only [map_add, add_mul, Finset.sum_add_distrib]

lemma hb_node_form_smul (S : HBSetting) (i : Fin S.K) (a : ℝ) (p v : HBPoly S.d) :
    HBNodeForm S i (a • p) v = a * HBNodeForm S i p v := by
  simp only [HBNodeForm, ← hb_observation_linear_apply, map_smul, smul_eq_mul,
    ← mul_assoc, Finset.mul_sum]

lemma hb_theta_add (S : HBSetting) (i : Fin S.K) (x : HBPoint S.d) (p q v : HBPoly S.d) :
    HBThetaForm S i x (p+q) v = HBThetaForm S i x p v + HBThetaForm S i x q v := by
  simp [HBThetaForm, hb_node_form_add, mul_add, Finset.sum_add_distrib]

lemma hb_theta_smul (S : HBSetting) (i : Fin S.K) (x : HBPoint S.d) (a : ℝ) (p v : HBPoly S.d) :
    HBThetaForm S i x (a • p) v = a * HBThetaForm S i x p v := by
  simp [HBThetaForm, hb_node_form_smul, Finset.mul_sum, mul_left_comm]

lemma hb_theta_sub (S : HBSetting) (i : Fin S.K) (x : HBPoint S.d) (p q v : HBPoly S.d) :
    HBThetaForm S i x (p-q) v = HBThetaForm S i x p v - HBThetaForm S i x q v := by
  rw [sub_eq_add_neg, hb_theta_add, ← neg_one_smul ℝ q, hb_theta_smul]
  ring

lemma hb_theta_symm (S : HBSetting) (i : Fin S.K) (x : HBPoint S.d) (p q : HBPoly S.d) :
    HBThetaForm S i x p q = HBThetaForm S i x q p := by
  simp [HBThetaForm, HBNodeForm, mul_comm (HBObservation S _ _ p)]

lemma hb_theta_null_unique (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K)
    {x : HBPoint S.d} (hx : x ∈ S.Ω) (hn : ∀ j, j ≠ i → x ≠ S.nodes j)
    (p q : HBPoly S.d) (hp : HBNull S i p) (hq : HBNull S i q)
    (he : ∀ v, HBNull S i v → HBThetaForm S i x p v = HBThetaForm S i x q v) : p = q := by
  apply sub_eq_zero.mp
  by_contra h
  have hv : HBNull S i (p-q) := ⟨hb_degree_sub hp.1 hq.1, fun s => by
    rw [← hb_observation_linear_apply, map_sub, hb_observation_linear_apply, hb_observation_linear_apply,
      hp.2, hq.2, sub_self]⟩
  have hp' := hb_null_positive S ha i hx hn (p-q) hv h
  rw [hb_theta_sub, he _ hv, sub_self] at hp'
  exact (lt_irrefl 0) hp'

lemma hb_complement_add (S : HBSetting) (i : Fin S.K) (G : HBInner S.d)
    {p q : HBPoly S.d} (hp : HBComplement S i G p) (hq : HBComplement S i G q) :
    HBComplement S i G (p+q) := by
  refine ⟨hb_degree_add hp.1 hq.1, ?_⟩
  intro n hn
  rw [G.map_add, LinearMap.add_apply, hp.2 _ hn, hq.2 _ hn, add_zero]

lemma hb_complement_smul (S : HBSetting) (i : Fin S.K) (G : HBInner S.d)
    {p : HBPoly S.d} (hp : HBComplement S i G p) (a : ℝ) :
    HBComplement S i G (a • p) := by
  refine ⟨hb_degree_smul hp.1 a, ?_⟩
  intro n hn
  rw [G.map_smul, LinearMap.smul_apply, hp.2 _ hn, smul_zero]

lemma hb_complement_sub (S : HBSetting) (i : Fin S.K) (G : HBInner S.d)
    {p q : HBPoly S.d} (hp : HBComplement S i G p) (hq : HBComplement S i G q) :
    HBComplement S i G (p-q) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ q]
  exact hb_complement_add S i G hp (hb_complement_smul S i G hq _)

lemma hb_node_form_sub (S : HBSetting) (i : Fin S.K) (p q v : HBPoly S.d) :
    HBNodeForm S i (p-q) v = HBNodeForm S i p v - HBNodeForm S i q v := by
  rw [sub_eq_add_neg, hb_node_form_add, ← neg_one_smul ℝ q,hb_node_form_smul]
  ring

lemma hb_node_form_separate (S : HBSetting) (i : Fin S.K) (G : HBInner S.d)
    (hG : HBInnerOK S G) (p q : HBPoly S.d)
    (hp : HBComplement S i G p) (hq : HBComplement S i G q)
    (h : ∀ v, HBComplement S i G v → HBNodeForm S i p v = HBNodeForm S i q v) :
    p = q := by
  have hv := hb_complement_sub S i G hp hq
  have he := h (p-q) hv
  have hz : HBNodeForm S i (p-q) (p-q) = 0 := by rw [hb_node_form_sub, he, sub_self]
  apply hb_complement_eq S i G hG hp hq
  intro j
  unfold HBNodeForm at hz
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
    mul_self_nonneg (HBObservation S i a (p-q)))).mp hz j (Finset.mem_univ _)
  have hzero' := mul_self_eq_zero.mp hzero
  rwa [← hb_observation_linear_apply, map_sub, hb_observation_linear_apply, hb_observation_linear_apply,
    sub_eq_zero] at hzero'

lemma hb_eps_complement (S : HBSetting) (y : HBValues S) (i : Fin S.K) (G : HBInner S.d)
    (C : HBLocal S) (M : HBEnd S.d) (Γ : HBPoint S.d → HBEnd S.d) (ζ : HBPoint S.d → HBPoly S.d)
    (h : HBReducedOperators S y i G C M Γ ζ) (k : ℕ) (x : HBPoint S.d) (hx : x ∈ C.U) :
    HBComplement S i G (HBEpsilonPoly M Γ ζ k x) := by
  apply (h.1 _ ?_).1
  generalize k-1 = r
  induction r with
  | zero => exact (h.2.2 x hx).1
  | succ r ih => exact (h.2.1 x hx _ (h.1 _ ih).1).1

lemma hb_resolvent_step (S : HBSetting) (y : HBValues S) (i : Fin S.K) (G : HBInner S.d)
    (C : HBLocal S) (M : HBEnd S.d) (Γ : HBPoint S.d → HBEnd S.d) (ζ : HBPoint S.d → HBPoly S.d)
    (hG : HBInnerOK S G) (h : HBReducedOperators S y i G C M Γ ζ)
    (x : HBPoint S.d) (hx : x ∈ C.U)
    (hs : HBComplement S i G (C.sigma x))
    (he : ∀ v : HBPoly S.d, HBComplement S i G v →
      HBNodeForm S i (C.sigma x) v + HBTime S i x * G (Γ x (C.sigma x)) v = G (ζ x) v) :
    C.sigma x = M (ζ x) - HBTime S i x • M (Γ x (C.sigma x)) := by
  have hζ := (h.2.2 x hx).1
  have hΓ := (h.2.1 x hx _ hs).1
  apply hb_node_form_separate S i G hG _ _ hs
    (hb_complement_sub S i G (h.1 _ hζ).1 (hb_complement_smul S i G (h.1 _ hΓ).1 _))
  intro v hv
  rw [hb_node_form_sub, hb_node_form_smul, (h.1 _ hζ).2 v hv, (h.1 _ hΓ).2 v hv]
  linarith [he v hv]

lemma hb_iterate_linear_comm {d : ℕ} (M Γ : HBEnd d) (ζ : HBPoly d) (n : ℕ) :
    HBIterate (fun h => M (Γ h)) n (M ζ) =
      M (HBIterate (fun h => Γ (M h)) n ζ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [HBIterate, ih]

lemma hb_iterate_linear_add {d : ℕ} (A : HBEnd d) (n : ℕ) (p q : HBPoly d) :
    HBIterate A n (p+q) = HBIterate A n p + HBIterate A n q := by
  induction n with
  | zero => rfl
  | succ n ih => simp [HBIterate,ih,map_add]

lemma hb_iterate_linear_smul {d : ℕ} (A : HBEnd d) (n : ℕ) (a : ℝ) (p : HBPoly d) :
    HBIterate A n (a • p) = a • HBIterate A n p := by
  induction n with
  | zero => rfl
  | succ n ih => simp [HBIterate,ih,map_smul]

lemma hb_resolvent_finite {d : ℕ} (A : HBEnd d) (p b : HBPoly d) (t : ℝ)
    (h : p = b + (-t) • A p) (J : ℕ) :
    p = (∑ k ∈ Finset.range J, (-t)^k • HBIterate A k b) +
      (-t)^J • HBIterate A J p := by
  induction J with
  | zero => simp [HBIterate]
  | succ J ih =>
    conv_lhs => rw [ih]
    rw [Finset.sum_range_succ]
    have he : HBIterate A J p = HBIterate A J b + (-t) • HBIterate A (J+1) p := by
      conv_lhs => rw [h]
      rw [hb_iterate_linear_add, hb_iterate_linear_smul]
      congr 2
      clear ih
      induction J with
      | zero => rfl
      | succ J ih => exact congrArg A ih
    rw [he, smul_add, smul_smul, pow_succ]
    abel

lemma hb_pair_const_mul {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (g : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U) (a : ℝ)
    (q : HBPoly d) (z : HBPoint d) (hz : z ∈ U) :
    HBPair q (fun x => a * g x) z = a * HBPair q g z := by
  unfold HBPair Finsupp.sum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  dsimp only
  rw [hb_multi_const_mul hU g hg a β hz]
  ring

lemma hb_pair_time_pow (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K)
    {U : Set (HBPoint S.d)} (hU : IsOpen U) (hz : S.nodes i ∈ U)
    (q : HBPoly S.d) (g : HBPoint S.d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U) (k : ℕ) :
    HBPair (HBIterate HBLaplacian (S.alpha/2) q)
      (fun x => (-HBTime S i x)^k * g x) (S.nodes i) =
      (-1 : ℝ)^k * HBPair (HBPowerLaplacian S q (k+1)) g (S.nodes i) := by
  have hα : S.alpha = 2 * (S.alpha / 2) := by
    have := ha.2.2.2.2.2.2.1
    omega
  have he : k * S.alpha / 2 = S.alpha / 2 * k := by
    conv_lhs => rw [hα]
    rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
    simp [Nat.mul_comm]
  have hpow : (fun x => (-HBTime S i x)^k * g x) =
      (fun x => (-1 : ℝ)^k * ((∑ j : Fin S.d, (x j - S.nodes i j)^2)^(k*S.alpha/2) * g x)) := by
    funext x
    rw [he, HBTime, ← neg_one_mul, mul_pow, pow_mul]
    ring
  rw [hpow, hb_pair_const_mul hU _ (fun n => (show ContDiff ℝ n
      (fun x => (∑ j : Fin S.d, (x j - S.nodes i j)^2)^(k*S.alpha/2)) from by
        apply ContDiff.pow
        apply ContDiff.sum
        intro j _
        exact ((contDiff_apply ℝ (fun _ : Fin S.d => ℝ) j).sub contDiff_const).pow 2).contDiffOn.mul (hg n))
      _ _ _ hz,
    hb_pair_radial_iterate hU _ _ _ hg _ hz]
  congr 2
  rw [hb_power_succ S ha, HBPowerLaplacian, ← hb_iterate_laplacian_add,
    ← hb_iterate_laplacian_add, Nat.add_comm]

lemma hb_finite_expansion (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S)
    (i : Fin S.K) (G : HBInner S.d) (hG : HBInnerOK S G)
    (u : HBPoint S.d → ℝ) (C : HBLocal S) (hu : HBIsSWIMLS S y u)
    (hc : HBLocalValid S y i G u C)
    (M : HBEnd S.d) (Γ : HBPoint S.d → HBEnd S.d) (ζ : HBPoint S.d → HBPoly S.d)
    (h : HBReducedOperators S y i G C M Γ ζ)
    (he : ∀ x ∈ C.U, ∀ v : HBPoly S.d, HBComplement S i G v →
      HBNodeForm S i (C.sigma x) v + HBTime S i x * G (Γ x (C.sigma x)) v = G (ζ x) v)
    (hsmooth : ∀ f : HBPoint S.d → HBPoly S.d, HBSmoothPolynomialMap C.U f →
      (∀ x ∈ C.U, HBComplement S i G (f x)) →
      HBSmoothPolynomialMap C.U (fun x => M (Γ x (f x))))
    (hbase : HBSmoothPolynomialMap C.U (fun x => M (ζ x)))
    (q : HBPoly S.d) (_hq : HBMember S i q) (hclosed : HBDerivativeClosed S i q)
    (J : ℕ) (hJ : HBPowerLaplacian S q (J+1) = 0)
    (c : Fin (S.n i) → ℝ) (hcomb : HBCombine S i c = q) :
    HBPair q u (S.nodes i) - (∑ a, c a * y i a) =
      ∑ k ∈ Finset.Icc 1 J, (-1 : ℝ)^(k-1) *
        HBPair (HBPowerLaplacian S q k) (HBEpsilon M Γ ζ k) (S.nodes i) := by
  classical
  let A (x : HBPoint S.d) : HBEnd S.d := M.comp (Γ x)
  let f (k : ℕ) (x : HBPoint S.d) := HBIterate (A x) k (M (ζ x))
  let r (k : ℕ) (x : HBPoint S.d) := HBIterate (A x) k (C.sigma x)
  have hA (x : HBPoint S.d) (hx : x ∈ C.U) (p : HBPoly S.d) (hp : HBComplement S i G p) :
      HBComplement S i G (A x p) := (h.1 _ (h.2.1 x hx p hp).1).1
  have hfc (k : ℕ) (x : HBPoint S.d) (hx : x ∈ C.U) : HBComplement S i G (f k x) := by
    induction k with
    | zero => exact (h.1 _ (h.2.2 x hx).1).1
    | succ k ih => exact hA x hx _ ih
  have hrc (k : ℕ) (x : HBPoint S.d) (hx : x ∈ C.U) : HBComplement S i G (r k x) := by
    induction k with
    | zero => exact (hc.2.2.2.2.2.2.1 x hx).2
    | succ k ih => exact hA x hx _ ih
  have hfs (k : ℕ) : HBSmoothPolynomialMap C.U (f k) := by
    induction k with
    | zero => exact hbase
    | succ k ih => exact hsmooth _ ih (hfc k)
  have hrs (k : ℕ) : HBSmoothPolynomialMap C.U (r k) := by
    induction k with
    | zero => exact hc.2.2.2.2.2.2.2.2.1
    | succ k ih => exact hsmooth _ ih (hrc k)
  have hfe (k : ℕ) (x : HBPoint S.d) : f k x = HBEpsilonPoly M Γ ζ (k+1) x := by
    simpa [f, A, HBEpsilonPoly, Function.comp_def] using hb_iterate_linear_comm M (Γ x) (ζ x) k
  have hse : Set.EqOn (HBTau C)
      (fun x => (∑ k ∈ Finset.range J, (-HBTime S i x)^k * HBEval (f k x) x) +
        (-HBTime S i x)^J * HBEval (r J x) x) C.U := by
    intro x hx
    have hstep := hb_resolvent_step S y i G C M Γ ζ hG h x hx
      (hc.2.2.2.2.2.2.1 x hx).2 (he x hx)
    have hstep' : C.sigma x = M (ζ x) + (-HBTime S i x) • A x (C.sigma x) := by
      rw [neg_smul, ← sub_eq_add_neg]
      exact hstep
    have hfin := hb_resolvent_finite (A x) (C.sigma x) (M (ζ x)) (HBTime S i x) hstep' J
    dsimp [HBTau]
    conv_lhs => rw [hfin]
    rw [hb_eval_add, hb_eval_smul]
    simp only [← hb_eval_linear_combination, map_sum, map_smul, smul_eq_mul]
    rfl
  have hsmf (k : ℕ) (n : ℕ) : ContDiffOn ℝ n (fun x => HBEval (f k x) x) C.U :=
    hb_diagonal_smooth (hfs k) (fun x hx => (hfc k x hx).1) n
  have hsmr (k : ℕ) (n : ℕ) : ContDiffOn ℝ n (fun x => HBEval (r k x) x) C.U :=
    hb_diagonal_smooth (hrs k) (fun x hx => (hrc k x hx).1) n
  have hsm (k : ℕ) (n : ℕ) : ContDiffOn ℝ n (fun x => (-HBTime S i x)^k) C.U :=
    ((hb_t_smooth S i n).neg.pow k).contDiffOn
  have hU := hc.1
  have hz := hc.2.2.1
  have hp := ((hb_part2_proof S y i G u C ha hG hu hc).2 q).1
  have hm : HBMiddleSum S i C q = 0 := by
    have hi := hb_diagonal_middle hc.1 hc.2.2.2.2.2.2.2.1
      (fun x hx => (hc.2.2.2.2.2.2.1 x hx).1.1) q _ hz
    change HBPair q (fun x => HBEval (C.nu x) x) (S.nodes i) = HBMiddleSum S i C q at hi
    rw [← hi]
    exact hb_middle_null S i hU hz hc.2.2.2.2.2.2.2.1 (fun x hx => (hc.2.2.2.2.2.2.1 x hx).1) q hclosed
  have hstar : HBPair q (HBEval C.pStar) (S.nodes i) = ∑ a, c a * y i a := by
    rw [← hcomb, hb_pair_combine]
    change (∑ a, c a * HBObservation S i a C.pStar) = _
    simp [hc.2.2.2.2.2.1]
  rw [hp, hm, hstar, add_zero, add_sub_cancel_left,
    hb_pair_congr hU _ hse hz,
    hb_pair_add hU _ _ (fun n => ContDiffOn.sum fun k _ => (hsm k n).mul (hsmf k n))
      (fun n => (hsm J n).mul (hsmr J n)) _ hz,
    hb_pair_sum hU (Finset.range J) _ (fun k _ n => (hsm k n).mul (hsmf k n)) _ hz,
    hb_pair_time_pow S ha i hU hz q _ (hsmr J) J, hJ, hb_pair_zero, mul_zero, add_zero]
  simp_rw [hb_pair_time_pow S ha i hU hz q _ (hsmf _) _]
  apply Finset.sum_bij (fun k _ => k+1)
  · intro k hk
    simp only [Finset.mem_Icc, Finset.mem_range] at *
    omega
  · intro a _ b _ hab
    omega
  · intro b hb
    simp only [Finset.mem_Icc] at hb
    exact ⟨b-1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    simp only [Nat.add_sub_cancel]
    congr 2
    funext x
    exact congrArg (fun p => HBEval p x) (hfe k x)

noncomputable def hb_theta_linear (S : HBSetting) (i : Fin S.K) (x : HBPoint S.d) : HBInner S.d :=
  LinearMap.mk₂ ℝ (HBThetaForm S i x)
    (fun p q v => hb_theta_add S i x p q v)
    (fun a p v => hb_theta_smul S i x a p v)
    (fun p q v => by rw [hb_theta_symm S i x p (q+v), hb_theta_add,
      hb_theta_symm S i x q p, hb_theta_symm S i x v p])
    (fun a p v => by rw [hb_theta_symm S i x p (a • v), hb_theta_smul, hb_theta_symm S i x v p]; rfl)

noncomputable def hb_rhs_linear (S : HBSetting) (y : HBValues S) (i : Fin S.K) (C : HBLocal S)
    (x : HBPoint S.d) : HBPoly S.d →ₗ[ℝ] ℝ where
  toFun := HBRhsForm S y i C x
  map_add' p q := by
    simp only [HBRhsForm, ← hb_observation_linear_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' a p := by
    simp only [HBRhsForm, ← hb_observation_linear_apply, map_smul, smul_eq_mul, RingHom.id_apply]
    simp [Finset.mul_sum, mul_left_comm, mul_comm, mul_assoc]

noncomputable def hb_local_fit_linear (S : HBSetting) (i : Fin S.K) (a : HBLocalArg S) :
    HBValues S →ₗ[ℝ] HBPoly S.d :=
  hb_coeff_linear.comp ((LinearMap.pi fun β : HBDegreeIndex S.d S.m =>
      LinearMap.proj (Sum.inr β)).comp
    ((hb_local_system S i a).det⁻¹ • ((hb_local_system S i a).cramer.comp (hb_system_rhs_linear S))))

lemma hb_local_fit_linear_apply (S : HBSetting) (i : Fin S.K) (a : HBLocalArg S) (y : HBValues S) :
    hb_local_fit_linear S i a y = hb_local_fit S i y a := by
  rfl

noncomputable def hb_other_obs (S : HBSetting) (i : Fin S.K) : HBPoly S.d →ₗ[ℝ] HBValues S :=
  (hb_extend_other S i).comp (LinearMap.pi fun j : {j : Fin S.K // j ≠ i} =>
    hb_node_obs_linear S j.val)

lemma hb_other_obs_apply (S : HBSetting) (i : Fin S.K) (p : HBPoly S.d) (j : Fin S.K) :
    hb_other_obs S i p j = if j = i then 0 else fun s => HBObservation S j s p := by
  by_cases h : j = i <;> simp [hb_other_obs, hb_extend_other, h]
  funext s
  exact hb_node_obs_apply S j p s

lemma hb_sum_other_rows (S : HBSetting) (i : Fin S.K) (f : HBRow S → ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin S.K => j ≠ i), ∑ s : Fin (S.n j), f ⟨j,s⟩) =
      ∑ o : HBRow S, if o.1 ≠ i then f o else 0 := by
  classical
  rw [Fintype.sum_sigma, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ≠ i <;> simp [h]

lemma hb_frozen_normal (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K)
    {x : HBPoint S.d} (hx : (x, (0 : ℝ)) ∈ hb_local_V S i)
    (hn : ∀ j, j ≠ i → x ≠ S.nodes j) (y : HBValues S)
    (v : HBPoly S.d) (hv : HBNull S i v) :
    HBThetaForm S i x (hb_local_fit S i y (x,0)) v =
      ∑ j ∈ Finset.univ.filter (fun j : Fin S.K => j ≠ i),
        (HBWeight S j x / S.rho i x) * ∑ s : Fin (S.n j), y j s * HBObservation S j s v := by
  classical
  let f := hb_local_fit S i y (x,0)
  let b : HBRow S → ℝ := fun o => hb_local_solution S i y (x,0) (Sum.inl o)
  have hnorm := hb_local_solution_normal S i y hx v hv.1

  apply sub_eq_zero.mp
  unfold HBThetaForm HBNodeForm
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← sub_mul, Finset.mul_sum]
  rw [hb_sum_other_rows S i (fun o => HBWeight S o.1 x / S.rho i x *
    ((HBObservation S o.1 o.2 f - y o.1 o.2) * HBObservation S o.1 o.2 v))]
  have he (o : HBRow S) :
      (if o.1 ≠ i then HBWeight S o.1 x / S.rho i x *
        ((HBObservation S o.1 o.2 f - y o.1 o.2) * HBObservation S o.1 o.2 v) else 0) =
      (-1 / S.rho i x) * (b o * HBObservation S o.1 o.2 v) := by
    by_cases h : o.1 = i
    · obtain ⟨j,s⟩ := o
      change j = i at h
      subst j
      simp [hv.2]
    · rw [ite_eq_left h]
      have hr := hb_local_solution_residual S i y hx o
      change HBObservation S o.1 o.2 f - y o.1 o.2 =
        -(hb_local_inv_weight S i (x,0) o * b o) at hr
      simp only [hb_local_inv_weight, h, ite_false] at hr
      rw [hr]
      calc
        _ = (-1 / S.rho i x) * (HBWeight S o.1 x * hb_inv_weight S x o) *
          (b o * HBObservation S o.1 o.2 v) := by ring
        _ = _ := by rw [hb_weight_mul_inv S ha hx.1 o (hn o.1 h), mul_one]
  simp_rw [he, ← Finset.mul_sum]
  rw [show (∑ o : HBRow S, b o * HBObservation S o.1 o.2 v) = 0 from hnorm, mul_zero]

lemma hb_frozen_null (S : HBSetting) (i : Fin S.K) (y : HBValues S)
    {x : HBPoint S.d} (hx : (x,(0:ℝ)) ∈ hb_local_V S i) (hy : y i = 0) :
    HBNull S i (hb_local_fit S i y (x,0)) := by
  refine ⟨hb_coeff_poly_degree _, fun s => ?_⟩
  have h := hb_local_solution_residual S i y hx ⟨i,s⟩
  simpa [hb_local_inv_weight,hy] using h

lemma hb_node_avoid (S : HBSetting) (y : HBValues S) (i : Fin S.K) (G : HBInner S.d)
    (u : HBPoint S.d → ℝ) (C : HBLocal S) (hc : HBLocalValid S y i G u C)
    {x : HBPoint S.d} (hx : x ∈ C.U) (j : Fin S.K) (hj : j ≠ i)
    (ha : HBAssumptions S) : x ≠ S.nodes j := by
  intro he
  have hm : x ∈ C.U ∩ Set.range S.nodes := ⟨hx, j, he.symm⟩
  rw [hc.2.2.2.1] at hm
  exact hj (ha.2.2.2.1 (he.symm.trans hm))

lemma hb_weight_smooth_on (S : HBSetting) (ha : HBAssumptions S) (i j : Fin S.K)
    {U : Set (HBPoint S.d)} (hU : U ⊆ S.Ω)
    (hn : ∀ x ∈ U, x ≠ S.nodes j) (n : ℕ) :
    ContDiffOn ℝ n (fun x => HBWeight S j x / S.rho i x) U := by
  apply ContDiffOn.div
  · unfold HBWeight
    exact (((ha.2.2.2.2.2.2.2.1 j).1 n).mono hU).div
      ((hb_t_smooth S j n).contDiffOn)
      (fun x hx => (hb_t_pos S j x (hn x hx)).ne')
  · exact ((ha.2.2.2.2.2.2.2.1 i).1 n).mono hU
  · exact fun x hx => ((ha.2.2.2.2.2.2.2.1 i).2 x (hU hx)).ne'

lemma hb_theta_smooth (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K)
    {U : Set (HBPoint S.d)} (hU : U ⊆ S.Ω) (hn : ∀ x ∈ U, ∀ j, j ≠ i → x ≠ S.nodes j)
    (f : HBPoint S.d → HBPoly S.d) (hf : HBSmoothPolynomialMap U f)
    (hd : ∀ x ∈ U, HBDegreeLE S.m (f x)) (v : HBPoly S.d) (n : ℕ) :
    ContDiffOn ℝ n (fun x => HBThetaForm S i x (f x) v) U := by
  unfold HBThetaForm HBNodeForm
  apply ContDiffOn.sum
  intro j hj
  apply (hb_weight_smooth_on S ha i j hU (fun x hx => hn x hx j (Finset.mem_filter.mp hj).2) n).mul
  apply ContDiffOn.sum
  intro a _
  exact (show ContDiffOn ℝ n (fun x => HBObservation S j a (f x)) U by
    simpa only [← hb_observation_linear_apply] using hb_linear_smooth hf hd (hb_observation_linear S j a) n).mul
      contDiffOn_const

lemma hb_rhs_smooth (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S) (i : Fin S.K)
    (C : HBLocal S) {U : Set (HBPoint S.d)} (hU : U ⊆ S.Ω)
    (hn : ∀ x ∈ U, ∀ j, j ≠ i → x ≠ S.nodes j) (v : HBPoly S.d) (n : ℕ) :
    ContDiffOn ℝ n (fun x => HBRhsForm S y i C x v) U := by
  unfold HBRhsForm
  exact ContDiffOn.sum fun j hj => (hb_weight_smooth_on S ha i j hU
    (fun x hx => hn x hx j (Finset.mem_filter.mp hj).2) n).mul contDiffOn_const

lemma hb_node_form_smooth (S : HBSetting) (i : Fin S.K) {U : Set (HBPoint S.d)}
    {f : HBPoint S.d → HBPoly S.d} (hf : HBSmoothPolynomialMap U f)
    (hd : ∀ x ∈ U, HBDegreeLE S.m (f x)) (v : HBPoly S.d) (n : ℕ) :
    ContDiffOn ℝ n (fun x => HBNodeForm S i (f x) v) U := by
  unfold HBNodeForm
  exact ContDiffOn.sum fun a _ => (show ContDiffOn ℝ n (fun x => HBObservation S i a (f x)) U by
    simpa only [← hb_observation_linear_apply] using hb_linear_smooth hf hd (hb_observation_linear S i a) n).mul
      contDiffOn_const

lemma hb_fit_weighted_normal (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S)
    (i : Fin S.K) {x : HBPoint S.d} (hx : x ∈ S.Ω) (hn : ∀ j, x ≠ S.nodes j)
    (v : HBPoly S.d) (hv : HBDegreeLE S.m v) :
    ∑ o : HBRow S, HBWeight S o.1 x *
      (HBObservation S o.1 o.2 (hb_fit S y x) - y o.1 o.2) * HBObservation S o.1 o.2 v = 0 := by
  have hmem : (x, HBTime S i x) ∈ hb_local_V S i := by
    exact ⟨hx, by rw [hb_local_system_diag]; exact hb_system_det_ne_zero S ha hx⟩
  have he := hb_local_solution_normal S i y hmem v hv
  have hsol : hb_local_solution S i y (x,HBTime S i x) = hb_solution S y x := by
    simp [hb_local_solution, hb_solution, hb_local_system_diag]
  rw [hsol] at he
  have hrow (o : HBRow S) :
      HBWeight S o.1 x * (HBObservation S o.1 o.2 (hb_fit S y x) - y o.1 o.2) *
        HBObservation S o.1 o.2 v =
        -(hb_solution S y x (Sum.inl o) * HBObservation S o.1 o.2 v) := by
    rw [hb_fit_residual S ha y hx o, mul_neg, ← mul_assoc, hb_weight_mul_inv S ha hx o (hn o.1),
      one_mul, neg_mul]
  simp_rw [hrow, Finset.sum_neg_distrib, he, neg_zero]

lemma hb_local_normal_forms (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S)
    (i : Fin S.K) (G : HBInner S.d) (u : HBPoint S.d → ℝ) (C : HBLocal S)
    (hc : HBLocalValid S y i G u C) (v : HBPoly S.d) (hv : HBDegreeLE S.m v) :
    ∀ x ∈ C.U, HBNodeForm S i (C.sigma x) v +
      HBThetaForm S i x (C.nu x + HBTime S i x • C.sigma x) v = HBRhsForm S y i C x v := by
  classical
  let j : Fin S.d := ⟨0, by have := ha.1; omega⟩
  let : Nontrivial (HBPoint S.d) := Pi.nontrivial_at j
  have hU := hc.1
  have hsub := hc.2.1
  have hn (x : HBPoint S.d) (hx : x ∈ C.U) (j : Fin S.K) (hj : j ≠ i) :=
    hb_node_avoid S y i G u C hc hx j hj ha
  have hσd (x : HBPoint S.d) (hx : x ∈ C.U) := (hc.2.2.2.2.2.2.1 x hx).2.1
  have hνd (x : HBPoint S.d) (hx : x ∈ C.U) := (hc.2.2.2.2.2.2.1 x hx).1.1
  have hσs := hc.2.2.2.2.2.2.2.2.1
  have hνs := hc.2.2.2.2.2.2.2.1
  let w : HBPoint S.d → HBPoly S.d := fun x => C.nu x + HBTime S i x • C.sigma x
  have hws : HBSmoothPolynomialMap C.U w := fun β n =>
    (hνs β n).add ((hb_t_smooth S i n).contDiffOn.mul (hσs β n))
  have hwd (x : HBPoint S.d) (hx : x ∈ C.U) : HBDegreeLE S.m (w x) :=
    hb_degree_add (hνd x hx) (hb_degree_smul (hσd x hx) _)
  have hleft : ContinuousOn (fun x => HBNodeForm S i (C.sigma x) v + HBThetaForm S i x (w x) v) C.U :=
    ((hb_node_form_smooth S i hσs hσd v 0).add (hb_theta_smooth S ha i hsub hn w hws hwd v 0)).continuousOn
  have hright := (hb_rhs_smooth S ha y i C hsub hn v 0).continuousOn
  have he : Set.EqOn (fun x => HBNodeForm S i (C.sigma x) v + HBThetaForm S i x (w x) v)
      (fun x => HBRhsForm S y i C x v) (({S.nodes i} : Set (HBPoint S.d))ᶜ ∩ C.U) := by
    intro x hx'
    have hx := hx'.2
    have hxi : x ≠ S.nodes i := hx'.1
    have hall (j : Fin S.K) : x ≠ S.nodes j := by
      by_cases h : j = i
      · simpa [h] using hxi
      · exact hn x hx j h
    have hfit : hb_fit S y x = C.pStar + C.nu x + HBTime S i x • C.sigma x :=
      (hc.2.2.2.2.2.2.2.2.2.1 x hx hxi _).mp
        ⟨hb_fit_degree S y x, hb_fit_minimizes S ha y (hsub hx) hall⟩
    have hnorm := hb_fit_weighted_normal S ha y i (hsub hx) hall v hv
    rw [Fintype.sum_sigma] at hnorm
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin S.K))) (p := fun j => j ≠ i)
      (f := fun j => ∑ a : Fin (S.n j), HBWeight S j x *
        (HBObservation S j a (hb_fit S y x) - y j a) * HBObservation S j a v)
    simp only [ne_eq, not_not, Finset.filter_eq', Finset.mem_univ, ite_true, Finset.sum_singleton] at hsplit
    have hnorm' : (∑ j ∈ Finset.univ.filter (fun j : Fin S.K => j ≠ i), ∑ a : Fin (S.n j),
      HBWeight S j x * (HBObservation S j a (hb_fit S y x) - y j a) * HBObservation S j a v) +
      ∑ a : Fin (S.n i), HBWeight S i x * (HBObservation S i a (hb_fit S y x) - y i a) * HBObservation S i a v = 0 :=
      hsplit.trans hnorm
    have hobs (a : Fin (S.n i)) :
        HBObservation S i a (hb_fit S y x) - y i a = HBTime S i x * HBObservation S i a (C.sigma x) := by
      rw [hfit]
      simp only [← hb_observation_linear_apply, map_add, map_smul, smul_eq_mul]
      simp [hb_observation_linear_apply, hc.2.2.2.2.2.1 a, (hc.2.2.2.2.2.2.1 x hx).1.2 a]
    have hwt : HBWeight S i x * HBTime S i x = S.rho i x := by
      unfold HBWeight HBTime
      exact div_mul_cancel₀ _ (hb_t_pos S i x hxi).ne'
    have hnode : (∑ a : Fin (S.n i), HBWeight S i x *
        (HBObservation S i a (hb_fit S y x) - y i a) * HBObservation S i a v) =
        S.rho i x * HBNodeForm S i (C.sigma x) v := by
      rw [HBNodeForm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [hobs, ← mul_assoc (HBWeight S i x), hwt]
      ring
    rw [hnode] at hnorm'
    have hρ := ((ha.2.2.2.2.2.2.2.1 i).2 x (hsub hx)).ne'
    have hother : (∑ j ∈ Finset.univ.filter (fun j : Fin S.K => j ≠ i), ∑ a : Fin (S.n j),
      HBWeight S j x * (HBObservation S j a (hb_fit S y x) - y j a) * HBObservation S j a v) =
      S.rho i x * (HBThetaForm S i x (w x) v - HBRhsForm S y i C x v) := by
      unfold HBThetaForm HBRhsForm HBNodeForm
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc]
      have hcancel : S.rho i x * (HBWeight S j x / S.rho i x) = HBWeight S j x := by field_simp
      rw [hcancel, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      have hp : hb_fit S y x = C.pStar + w x := by rw [hfit]; dsimp [w]; abel
      rw [hp, ← hb_observation_linear_apply, map_add, hb_observation_linear_apply, hb_observation_linear_apply]
      ring
    rw [hother, ← mul_add] at hnorm'
    have hz := (mul_eq_zero.mp hnorm').resolve_left hρ
    dsimp only
    linarith
  have hD : Dense (({S.nodes i} : Set (HBPoint S.d))ᶜ) := dense_compl_singleton _
  exact he.of_subset_closure hleft hright Set.inter_subset_right
    (by simpa [Set.inter_comm] using hD.open_subset_closure_inter hU)

lemma hb_local_fit_smooth_data (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K)
    {U : Set (HBPoint S.d)} (hV : ∀ x ∈ U, (x,(0:ℝ)) ∈ hb_local_V S i)
    (y : HBPoint S.d → HBValues S)
    (hy : ∀ j s (n : ℕ), ContDiffOn ℝ n (fun x => y x j s) U) :
    HBSmoothPolynomialMap U (fun x => hb_local_fit S i (y x) (x,0)) := by
  classical
  intro β n
  simp only [hb_local_fit, hb_coeff_poly_apply]
  split_ifs with h
  · let r : HBSystemIndex S := Sum.inr ⟨β,h⟩
    have hs (a b : HBSystemIndex S) : ContDiffOn ℝ n (fun x => hb_local_system S i (x,0) a b) U :=
      (hb_local_system_smooth S ha i a b n).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn (fun x hx => (hV x hx).1)
    have h1 : ContDiffOn ℝ n (fun x => (hb_local_system S i (x,0)).det⁻¹) U :=
      (hb_det_smooth_general _ n hs).inv (fun x hx => (hV x hx).2)
    have h2 : ContDiffOn ℝ n (fun x => ((hb_local_system S i (x,0)).updateCol r (hb_system_rhs S (y x))).det) U := by
      apply hb_det_smooth_general
      intro a b
      by_cases h' : b = r
      · subst b
        rw [show (fun x => ((hb_local_system S i (x,0)).updateCol r (hb_system_rhs S (y x))) a r) =
          (fun x => hb_system_rhs S (y x) a) by funext x; simp]
        cases a
        · exact hy _ _ n
        · exact contDiffOn_const
      · simpa [Matrix.updateCol_apply,h'] using hs a b
    simpa only [hb_local_solution, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, r] using h1.mul h2
  · exact contDiffOn_const

lemma hb_map_coeff_smooth (S : HBSetting) (i : Fin S.K) {U : Set (HBPoint S.d)}
    (L : (Fin (S.n i) → ℝ) →ₗ[ℝ] HBPoly S.d) (a : HBPoint S.d → Fin (S.n i) → ℝ)
    (hs : ∀ s (n : ℕ), ContDiffOn ℝ n (fun x => a x s) U) :
    HBSmoothPolynomialMap U (fun x => L (a x)) := by
  intro β n
  have he (x : HBPoint S.d) : L (a x) β =
      ∑ s : Fin (S.n i), a x s * L (fun j => if s = j then 1 else 0) β := by
    rw [LinearMap.pi_apply_eq_sum_univ L (a x)]
    simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
  simp_rw [he]
  exact ContDiffOn.sum fun s _ => (hs s n).mul contDiffOn_const

lemma hb_eval_compl_inverse (S : HBSetting) (i : Fin S.K) (G : HBInner S.d)
    (hG : HBInnerOK S G)
    (L : (Fin (S.n i) → ℝ) →ₗ[ℝ] HBPoly S.d)
    (hdL : ∀ a, HBComplement S i G (L a))
    (hL : ∀ a s, HBObservation S i s (L a) = a s)
    (v : HBPoly S.d) (hv : HBComplement S i G v) :
    L (hb_node_obs_linear S i v) = v :=
  hb_complement_eq S i G hG (hdL _) hv (fun s => (hL _ s).trans (hb_node_obs_apply _ _ _ _))

lemma hb_node_form_repr (S : HBSetting) (i : Fin S.K) (G : HBInner S.d)
    (hG : HBInnerOK S G)
    (L : (Fin (S.n i) → ℝ) →ₗ[ℝ] HBPoly S.d)
    (hdL : ∀ a, HBComplement S i G (L a))
    (hL : ∀ a s, HBObservation S i s (L a) = a s)
    (F : HBPoly S.d →ₗ[ℝ] ℝ) (v : HBPoly S.d) (hv : HBComplement S i G v) :
    HBNodeForm S i (L (fun s => F (L (Pi.single s 1)))) v = F v := by
  unfold HBNodeForm
  simp only [hL]
  have he := hb_eval_compl_inverse S i G hG L hdL hL v hv
  conv_rhs => rw [← he, LinearMap.pi_apply_eq_sum_univ L]
  simp only [map_sum, map_smul, smul_eq_mul, hb_node_obs_apply]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_comm]
  congr 3
  funext j
  by_cases h : s = j
  · subst j; simp
  · simp [h, Ne.symm h]

lemma hb_reduced_exists (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S)
    (i : Fin S.K) (G : HBInner S.d) (hG : HBInnerOK S G)
    (u : HBPoint S.d → ℝ) (C : HBLocal S) (hc : HBLocalValid S y i G u C) :
    ∃ (M : HBEnd S.d) (Γ : HBPoint S.d → HBEnd S.d) (ζ : HBPoint S.d → HBPoly S.d),
      HBReducedOperators S y i G C M Γ ζ ∧
      (∀ x ∈ C.U, ∀ h : HBPoly S.d,
        (HBComplement S i G h ∧ (∀ v : HBPoly S.d, HBComplement S i G v →
          HBNodeForm S i h v + HBTime S i x * G (Γ x h) v = G (ζ x) v)) ↔
          h = C.sigma x) ∧
      (∀ f : HBPoint S.d → HBPoly S.d, HBSmoothPolynomialMap C.U f →
        (∀ x ∈ C.U, HBComplement S i G (f x)) →
        HBSmoothPolynomialMap C.U (fun x => M (Γ x (f x)))) ∧
      HBSmoothPolynomialMap C.U (fun x => M (ζ x)) := by
  classical
  obtain ⟨L,hdL,hL⟩ := hb_exists_complement_inverse S ha i G hG
  let D := Fin (S.n i) → ℝ
  let B : LinearMap.BilinForm ℝ D := G.compl₁₂ L L
  have hBpos (a : D) (hn : a ≠ 0) : 0 < B a a := by
    apply hG.2 _ (hdL a).1
    intro he
    apply hn
    funext s
    have hh := hL a s
    rw [he, ← hb_observation_linear_apply, map_zero] at hh
    exact hh.symm
  have hB : B.Nondegenerate := by
    constructor
    · intro a h
      by_contra hn
      exact (hBpos a hn).ne' (h a)
    · intro a h
      by_contra hn
      exact (hBpos a hn).ne' (h a)
  let K : Module.Dual ℝ D →ₗ[ℝ] HBPoly S.d := L.comp (B.toDual hB).symm.toLinearMap
  let M : HBEnd S.d := L.comp (LinearMap.pi fun s : Fin (S.n i) => G.flip (L (Pi.single s 1)))
  let N (x : HBPoint S.d) : HBEnd S.d := (hb_local_fit_linear S i (x,0)).comp (hb_other_obs S i)
  let y0 : HBValues S := hb_extend_other S i (HBRestrictOther S i y) - hb_other_obs S i C.pStar
  let z (x : HBPoint S.d) := hb_local_fit S i y0 (x,0)
  let Γ (x : HBPoint S.d) : HBEnd S.d :=
    K.comp (((hb_theta_linear S i x).compl₂ L).comp (LinearMap.id - N x))
  let ζ (x : HBPoint S.d) := K ((hb_rhs_linear S y i C x - hb_theta_linear S i x (z x)).comp L)
  have hU := hc.1
  have hsub := hc.2.1
  have hn (x : HBPoint S.d) (hx : x ∈ C.U) (j : Fin S.K) (hj : j ≠ i) :=
    hb_node_avoid S y i G u C hc hx j hj ha
  have hV (x : HBPoint S.d) (hx : x ∈ C.U) : (x,(0:ℝ)) ∈ hb_local_V S i :=
    hb_local_zero_mem S ha i (hsub hx) (hn x hx)
  have hnN (x : HBPoint S.d) (hx : x ∈ C.U) (p : HBPoly S.d) : HBNull S i (N x p) := by
    change HBNull S i (hb_local_fit_linear S i (x,0) (hb_other_obs S i p))
    rw [hb_local_fit_linear_apply]
    apply hb_frozen_null S i _ (hV x hx)
    simp [hb_other_obs_apply]
  have hNz (x : HBPoint S.d) (hx : x ∈ C.U) : HBNull S i (z x) := by
    apply hb_frozen_null S i _ (hV x hx)
    simp [y0, hb_extend_other, hb_other_obs_apply]
  have hNform (x : HBPoint S.d) (hx : x ∈ C.U) (p v : HBPoly S.d) (hv : HBNull S i v) :
      HBThetaForm S i x (N x p) v = HBThetaForm S i x p v := by
    change HBThetaForm S i x (hb_local_fit_linear S i (x,0) (hb_other_obs S i p)) v = _
    rw [hb_local_fit_linear_apply, hb_frozen_normal S ha i (hV x hx) (hn x hx) _ _ hv]
    unfold HBThetaForm HBNodeForm
    apply Finset.sum_congr rfl
    intro j hj
    rw [hb_other_obs_apply, ite_eq_right (Finset.mem_filter.mp hj).2]
  have hzform (x : HBPoint S.d) (hx : x ∈ C.U) (v : HBPoly S.d) (hv : HBNull S i v) :
      HBThetaForm S i x (z x) v = HBRhsForm S y i C x v := by
    unfold z
    rw [hb_frozen_normal S ha i (hV x hx) (hn x hx) _ _ hv]
    unfold HBRhsForm
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    simp [y0, hb_extend_other, HBRestrictOther, hb_other_obs_apply, hj']
  have hK (F : Module.Dual ℝ D) (v : HBPoly S.d) (hv : HBComplement S i G v) :
      G (K F) v = F (hb_node_obs_linear S i v) := by
    conv_lhs => rw [← hb_eval_compl_inverse S i G hG L hdL hL v hv]
    change B ((B.toDual hB).symm F) (hb_node_obs_linear S i v) = _
    exact LinearMap.BilinForm.apply_toDual_symm_apply F (hb_node_obs_linear S i v)
  have hM (h : HBPoly S.d) (v : HBPoly S.d) (hv : HBComplement S i G v) :
      HBNodeForm S i (M h) v = G h v :=
    hb_node_form_repr S i G hG L hdL hL (G h) v hv
  have hΓ (x : HBPoint S.d) (p v : HBPoly S.d) (hv : HBComplement S i G v) :
      G (Γ x p) v = HBThetaForm S i x (p - N x p) v := by
    change G (K ((hb_theta_linear S i x (p - N x p)).comp L)) v = _
    rw [hK _ v hv, LinearMap.comp_apply, hb_eval_compl_inverse S i G hG L hdL hL v hv]
    rfl
  have hζ (x : HBPoint S.d) (v : HBPoly S.d) (hv : HBComplement S i G v) :
      G (ζ x) v = HBRhsForm S y i C x v - HBThetaForm S i x (z x) v := by
    dsimp only [ζ]
    rw [hK _ v hv, LinearMap.comp_apply, hb_eval_compl_inverse S i G hG L hdL hL v hv]
    rfl
  have hR : HBReducedOperators S y i G C M Γ ζ := by
    refine ⟨fun p hp => ⟨hdL _, fun v hv => hM p v hv⟩, ?_, ?_⟩
    · intro x hx p hp
      exact ⟨hdL _, N x p, hnN x hx p, fun v hv => hNform x hx p v hv, fun v hv => hΓ x p v hv⟩
    · intro x hx
      exact ⟨hdL _, z x, hNz x hx, fun v hv => hzform x hx v hv, fun v hv => hζ x v hv⟩
  have hnorm (x : HBPoint S.d) (hx : x ∈ C.U) (v : HBPoly S.d) (hv : HBDegreeLE S.m v) :=
    hb_local_normal_forms S ha y i G u C hc v hv x hx
  have hν (x : HBPoint S.d) (hx : x ∈ C.U) :
      C.nu x = z x - HBTime S i x • N x (C.sigma x) := by
    have hnull := (hc.2.2.2.2.2.2.1 x hx).1
    have hs := hnN x hx (C.sigma x)
    have hdiff : HBNull S i (z x - HBTime S i x • N x (C.sigma x)) := by
      refine ⟨hb_degree_sub (hNz x hx).1 (hb_degree_smul hs.1 _), ?_⟩
      intro s
      rw [← hb_observation_linear_apply, map_sub, map_smul, hb_observation_linear_apply,
        hb_observation_linear_apply, (hNz x hx).2, hs.2, smul_zero, sub_zero]
    apply hb_theta_null_unique S ha i (hsub hx) (hn x hx) _ _ hnull hdiff
    intro v hv
    have hh := hnorm x hx v hv.1
    have hzero : HBNodeForm S i (C.sigma x) v = 0 := by simp [HBNodeForm,hv.2]
    rw [hzero, zero_add, hb_theta_add, hb_theta_smul] at hh
    rw [hb_theta_sub,hb_theta_smul,hzform x hx v hv,hNform x hx _ v hv]
    linarith
  have hσ (x : HBPoint S.d) (hx : x ∈ C.U) (v : HBPoly S.d) (hv : HBComplement S i G v) :
      HBNodeForm S i (C.sigma x) v + HBTime S i x * G (Γ x (C.sigma x)) v = G (ζ x) v := by
    have hh := hnorm x hx v hv.1
    rw [hν x hx, hb_theta_add, hb_theta_sub, hb_theta_smul, hb_theta_smul] at hh
    rw [hΓ x _ v hv, hζ x v hv, hb_theta_sub]
    linarith
  refine ⟨M,Γ,ζ,hR,?_,?_,?_⟩
  · intro x hx p
    constructor
    · rintro ⟨hp,hp'⟩
      have hs := (hc.2.2.2.2.2.2.1 x hx).2
      let r := p - C.sigma x
      have hr : HBComplement S i G r := hb_complement_sub S i G hp hs
      have hd : HBNodeForm S i r r + HBTime S i x * G (Γ x r) r = 0 := by
        change HBNodeForm S i (p - C.sigma x) r +
          HBTime S i x * G (Γ x (p-C.sigma x)) r = 0
        rw [hb_node_form_sub, (Γ x).map_sub, G.map_sub, LinearMap.sub_apply]
        linarith [hp' r hr, hσ x hx r hr]
      have hΘ : 0 ≤ G (Γ x r) r := by
        rw [hΓ x r r hr]
        have hzero : HBThetaForm S i x (r-N x r) (N x r) = 0 := by
          rw [hb_theta_sub,hNform x hx r _ (hnN x hx r),sub_self]
        have hnon : 0 ≤ HBThetaForm S i x (r-N x r) (r-N x r) := by
          unfold HBThetaForm HBNodeForm
          exact Finset.sum_nonneg fun j hj => mul_nonneg
            (div_nonneg (hb_weight_pos S ha (hsub hx) j (hn x hx j (Finset.mem_filter.mp hj).2)).le
              ((ha.2.2.2.2.2.2.2.1 i).2 x (hsub hx)).le)
            (Finset.sum_nonneg fun a _ => mul_self_nonneg _)
        rw [hb_theta_symm S i x (r-N x r) (r-N x r), hb_theta_sub,
          hb_theta_symm S i x r (r-N x r), hb_theta_symm S i x (N x r) (r-N x r), hzero, sub_zero] at hnon
        exact hnon
      have ht : 0 ≤ HBTime S i x := by unfold HBTime; positivity
      have hnform : 0 ≤ HBNodeForm S i r r := Finset.sum_nonneg fun a _ => mul_self_nonneg _
      have hzero : HBNodeForm S i r r = 0 := by
        have := mul_nonneg ht hΘ
        linarith
      have hobs (a : Fin (S.n i)) : HBObservation S i a r = 0 :=
        mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun s _ => mul_self_nonneg _)).mp hzero a (Finset.mem_univ _))
      apply hb_complement_eq S i G hG hp hs
      intro a
      have hh := hobs a
      dsimp only [r] at hh
      rwa [← hb_observation_linear_apply, map_sub, hb_observation_linear_apply, hb_observation_linear_apply,sub_eq_zero] at hh
    · rintro rfl
      exact ⟨(hc.2.2.2.2.2.2.1 x hx).2, hσ x hx⟩
  · intro f hf hfc
    have hNd (x : HBPoint S.d) (hx : x ∈ C.U) := (hnN x hx (f x)).1
    have hNs : HBSmoothPolynomialMap C.U (fun x => N x (f x)) := by
      simp only [N, LinearMap.comp_apply, hb_local_fit_linear_apply]
      apply hb_local_fit_smooth_data S ha i hV
      intro j a n
      by_cases hj : j = i
      · simp [hb_other_obs_apply,hj]
        exact contDiffOn_const
      · simp only [hb_other_obs_apply,hj,ite_false]
        simpa only [← hb_observation_linear_apply] using hb_linear_smooth hf
          (fun x hx => (hfc x hx).1) (hb_observation_linear S j a) n
    have he : Set.EqOn (fun x => M (Γ x (f x)))
        (fun x => L (fun s => HBThetaForm S i x (f x - N x (f x)) (L (Pi.single s 1)))) C.U := by
      intro x hx
      change L (fun s => G (Γ x (f x)) (L (Pi.single s 1))) = _
      congr 1
      funext s
      exact hΓ x (f x) _ (hdL _)
    intro β n
    apply (hb_map_coeff_smooth S i L _ (fun s n => hb_theta_smooth S ha i hsub hn _
      (fun β n => (hf β n).sub (hNs β n))
      (fun x hx => hb_degree_sub (hfc x hx).1 (hNd x hx)) _ n) β n).congr
    exact fun x hx => congrArg (fun p : HBPoly S.d => p β) (he hx)
  · have hzs : HBSmoothPolynomialMap C.U z :=
      hb_local_fit_smooth_data S ha i hV _ (fun _ _ _ => contDiffOn_const)
    intro β n
    have he : Set.EqOn (fun x => M (ζ x))
        (fun x => L (fun s => HBRhsForm S y i C x (L (Pi.single s 1)) -
          HBThetaForm S i x (z x) (L (Pi.single s 1)))) C.U := by
      intro x hx
      change L (fun s => G (ζ x) (L (Pi.single s 1))) = _
      congr 1
      funext s
      exact hζ x _ (hdL _)
    apply (hb_map_coeff_smooth S i L _ (fun s n =>
      (hb_rhs_smooth S ha y i C hsub hn _ n).sub
      (hb_theta_smooth S ha i hsub hn z hzs (fun x hx => (hNz x hx).1) _ n)) β n).congr
    exact fun x hx => congrArg (fun p : HBPoly S.d => p β) (he hx)

lemma hb_part4_proof : part4 := by
  intro S y i G u C ha hG hu hc
  obtain ⟨M,Γ,ζ,hR,he,hsm,hbase⟩ := hb_reduced_exists S ha y i G hG u C hc
  refine ⟨M,Γ,ζ,hR,he,?_⟩
  intro hinv q hq hq0
  obtain ⟨k,hk,hmax,hdegree,hbound,hk0⟩ := hb_power_max S ha q hq0
  have hlast : HBPowerLaplacian S q (k+1) = 0 := by
    by_contra hn
    have := hmax _ hn
    omega
  have herr (c : Fin (S.n i) → ℝ) (hcomb : HBCombine S i c = q) :=
    hb_finite_expansion S ha y i G hG u C hu hc M Γ ζ hR
      (fun x hx => ((he x hx (C.sigma x)).mpr rfl).2) hsm hbase q hq (hinv q hq) k hlast c hcomb
  refine ⟨k,hk,hmax,hdegree,hbound,fun l hl x hx => hb_eps_complement S y i G C M Γ ζ hR l x hx,
    herr,hk0,?_,?_,?_⟩
  · intro hz
    exact (hb_part3_proof S y i u ha hu).1 q hq (hinv q hq) (hk0.mp hz)
  · intro z hz
    rfl
  · intro h1 c hcomb
    have hh := herr c hcomb
    rw [h1] at hh
    simpa [Finset.Icc_self, HBPowerLaplacian] using hh


theorem theorem_4_1_structure_near_a_node : _root_.part1 :=
  by
    exact hb_part1_proof


theorem theorem_4_4_error_representation : _root_.part2 :=
  by
    exact hb_part2_proof


theorem corollary_4_5_sufficient_condition_for_exact_reproduction : _root_.part3 :=
  by
    exact hb_part3_proof


theorem theorem_4_6_exact_finite_expansion : _root_.part4 :=
  by
    exact hb_part4_proof


theorem proposition_4_10_leading_order_necessity : _root_.part5 :=
  by
    exact hb_part5_proof

