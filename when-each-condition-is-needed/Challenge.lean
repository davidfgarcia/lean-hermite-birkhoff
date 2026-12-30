module

public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true

open scoped BigOperators

/-- The space $\mathbb{R}^d$, whose points are functions from a $d$-element index set to $\mathbb{R}$.
The case $d=0$ is allowed by the definition. -/
abbrev HBPoint (d : ℕ) := Fin d → ℝ

/-- Multi-indices $\beta\in\mathbb{N}^d$, that is, $d$-tuples of natural numbers including $0$. -/
abbrev HBMultiIndex (d : ℕ) := Fin d → ℕ

/-- Real polynomials in $d$ variables, given by their coefficients: a finitely supported function
assigning a real coefficient $a_\beta$ to each multi-index $\beta\in\mathbb{N}^d$. They are used
both as functions on $\mathbb{R}^d$ and as symbols of constant-coefficient differential operators. -/
abbrev HBPoly (d : ℕ) := HBMultiIndex d →₀ ℝ

/-- The $n$-fold iterate of a map $f:A\to A$ applied to a point $a$, with the zeroth iterate equal to
$a$. -/
def HBIterate {A : Type} (f : A → A) : ℕ → A → A
  | 0, a => a
  | n + 1, a => f (HBIterate f n a)

/-- The order $|\beta|=\sum_j\beta_j$ of a multi-index. -/
def HBOrder {d : ℕ} (β : HBMultiIndex d) : ℕ :=
  ∑ j : Fin d, β j

/-- The condition that every multi-index with nonzero coefficient in $p$ has order at most $k$, that is,
$p$ has total degree at most $k$. The zero polynomial satisfies it for every $k$. -/
def HBDegreeLE {d : ℕ} (k : ℕ) (p : HBPoly d) : Prop :=
  ∀ β, p β ≠ 0 → HBOrder β ≤ k

/-- The value at $x\in\mathbb{R}^d$ of the polynomial with coefficients $a_\beta$, namely $\sum_\beta
a_\beta\prod_j x_j^{\beta_j}$, with $0^0=1$. -/
noncomputable def HBEval {d : ℕ} (p : HBPoly d) (x : HBPoint d) : ℝ :=
  p.sum (fun β a => a * ∏ j : Fin d, x j ^ β j)

/-- The partial derivative of $g$ in the $j$-th coordinate, defined at $x$ as the derivative at $t=0$ of
$t\mapsto g(x+te_j)$. It equals $0$ where this derivative does not exist. -/
noncomputable def HBPartial {d : ℕ} (j : Fin d) (g : HBPoint d → ℝ) : HBPoint d → ℝ :=
  fun x => deriv (fun t : ℝ => g (fun l => x l + if l = j then t else 0)) 0

/-- The iterated partial derivative $\partial^\beta g$ of a function $g:\mathbb{R}^d\to\mathbb{R}$,
obtained by differentiating $\beta_1$ times in the first coordinate, then $\beta_2$ times in the
second, and so on. Any one-variable derivative that does not exist is given the value $0$. -/
noncomputable def HBMultiDerivative {d : ℕ} (β : HBMultiIndex d) (g : HBPoint d → ℝ) : HBPoint d → ℝ :=
  (List.ofFn (fun j : Fin d => j)).foldl
    (fun h j => HBIterate (HBPartial j) (β j) h) g

/-- For a polynomial $q$ with coefficients $a_\beta$, a function $g:\mathbb{R}^d\to\mathbb{R}$ and a
point $x$, this is $q(\partial)g(x)=\sum_\beta a_\beta\,\partial^\beta g(x)$. The derivatives are
iterated one-variable derivatives, with the value $0$ wherever a derivative does not exist. -/
noncomputable def HBPair {d : ℕ} (q : HBPoly d) (g : HBPoint d → ℝ) (x : HBPoint d) : ℝ :=
  q.sum (fun β a => a * HBMultiDerivative β g x)

/-- The second partial derivative $\partial_j^2$ of the monomial $a\xi^\beta$: the monomial with
coefficient $a\,\beta_j(\beta_j-1)$ and exponent $\beta_j$ lowered by $2$ if $\beta_j\ge 2$, and $0$
otherwise. The natural-number subtractions are never truncated in the case where they are used. -/
noncomputable def HBSecondSymbolPartial {d : ℕ} (j : Fin d) (β : HBMultiIndex d) (a : ℝ) : HBPoly d := by
  classical
  exact if 2 ≤ β j then
    Finsupp.single (fun l : Fin d => if l = j then β l - 2 else β l)
      (a * (β j : ℝ) * ((β j - 1 : ℕ) : ℝ))
    else 0

/-- The Laplacian $\Delta q=\sum_j\partial_j^2 q$ of a polynomial $q$, computed on its coefficients. -/
noncomputable def HBLaplacian {d : ℕ} (q : HBPoly d) : HBPoly d := by
  classical
  exact ∑ β ∈ q.support, ∑ j : Fin d, HBSecondSymbolPartial j β (q β)

/-- A bundle of data with no conditions imposed: natural numbers $d,m,K,\alpha$, natural numbers $n_i$
for $i$ in a $K$-element index set, a set $\Omega\subseteq\mathbb{R}^d$, nodes $x_i\in\mathbb{R}^d$,
polynomials (symbols) $q_{i,s}$ for $s$ in an $n_i$-element index set, and functions
$\rho_i:\mathbb{R}^d\to\mathbb{R}$. -/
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

/-- The space of data for a setting: families of real numbers $y_{i,s}$, one for each node index $i$ and
each of the $n_i$ symbols at that node. -/
abbrev HBValues (S : HBSetting) := (i : Fin S.K) → Fin (S.n i) → ℝ

/-- The number $(q_{i,s}(\partial)p)(x_i)$, obtained by applying the differential operator with symbol
$q_{i,s}$ to the polynomial $p$ and evaluating at the node $x_i$. -/
noncomputable def HBObservation (S : HBSetting) (i : Fin S.K) (s : Fin (S.n i)) (p : HBPoly S.d) : ℝ :=
  HBPair (S.symbols i s) (HBEval p) (S.nodes i)

/-- The linear combination $\sum_s c_s q_{i,s}$ of the symbols at node $i$ with real coefficients $c_s$.
It is $0$ when there are no symbols at that node. -/
noncomputable def HBCombine (S : HBSetting) (i : Fin S.K) (c : Fin (S.n i) → ℝ) : HBPoly S.d :=
  ∑ s : Fin (S.n i), c s • S.symbols i s

/-- The condition that the polynomial $q$ lies in the real span $Q_i$ of the symbols at node $i$. -/
def HBMember (S : HBSetting) (i : Fin S.K) (q : HBPoly S.d) : Prop :=
  ∃ c : Fin (S.n i) → ℝ, HBCombine S i c = q

/-- The standing conditions on a setting: $d\ge 1$; $\Omega$ is open and contains the nodes, which are
pairwise distinct; all symbols have degree at most $m$; $\alpha$ is positive and even; each $\rho_i$
is $C^\infty$ and strictly positive on $\Omega$. In addition, the symbols at each node are linearly
independent, and the only polynomial $p$ of degree at most $m$ with $(q_{i,s}(\partial)p)(x_i)=0$
for all $i,s$ is $p=0$. -/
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

/-- The condition that the only polynomial $p$ of degree at most $m$ with $(q_{j,s}(\partial)p)(x_j)=0$
for all nodes $j\ne i$ and all $s$ is $p=0$. The observations at node $i$ are not used. -/
def HBOtherUnisolvent (S : HBSetting) (i : Fin S.K) : Prop :=
  ∀ p : HBPoly S.d, HBDegreeLE S.m p →
    (∀ j : Fin S.K, j ≠ i → ∀ s : Fin (S.n j), HBObservation S j s p = 0) → p = 0

/-- The weight $\rho_i(x)\big/\big(\sum_j(x_j-(x_i)_j)^2\big)^{\lfloor\alpha/2\rfloor}$, where $j$ runs
over the coordinates, which equals $\rho_i(x)/|x-x_i|^\alpha$ for even $\alpha$. For $\alpha\ge 2$,
its value at $x=x_i$ is $0$, because division by $0$ gives $0$. -/
noncomputable def HBWeight (S : HBSetting) (i : Fin S.K) (x : HBPoint S.d) : ℝ :=
  S.rho i x / ((∑ j : Fin S.d, (x j - S.nodes i j) ^ 2) ^ (S.alpha / 2))

/-- The weighted sum of squares $\sum_i w_i(x)\sum_s\big((q_{i,s}(\partial)p)(x_i)-y_{i,s}\big)^2$,
where $w_i(x)$ is the weight HBWeight of node $i$ at $x$. -/
noncomputable def HBObjective (S : HBSetting) (y : HBValues S) (x : HBPoint S.d) (p : HBPoly S.d) : ℝ :=
  ∑ i : Fin S.K, HBWeight S i x *
    (∑ s : Fin (S.n i), (HBObservation S i s p - y i s) ^ 2)

/-- The condition that $u:\mathbb{R}^d\to\mathbb{R}$ is $C^\infty$ on $\Omega$ and that, for every
$x\in\Omega$ which is not a node, some polynomial $p$ minimising the objective at $x$ among
polynomials of degree at most $m$ satisfies $u(x)=p(x)$. Nothing else is required at the nodes, and
nothing at all outside $\Omega$. -/
def HBIsSWIMLS (S : HBSetting) (y : HBValues S) (u : HBPoint S.d → ℝ) : Prop :=
  (∀ r : ℕ, ContDiffOn ℝ r u S.Ω) ∧
  (∀ x ∈ S.Ω, (∀ j : Fin S.K, x ≠ S.nodes j) →
    ∃ p : HBPoly S.d, HBDegreeLE S.m p ∧
      (∀ v : HBPoly S.d, HBDegreeLE S.m v →
        HBObjective S y x p ≤ HBObjective S y x v) ∧
      u x = HBEval p x)

/-- The condition that $q$ lies in the span of the symbols at node $i$ and that
$q(\partial)u(x_i)=\sum_s c_s y_{i,s}$ for every choice of real coefficients with $\sum_s c_s
q_{i,s}=q$. -/
def HBReproduced (S : HBSetting) (y : HBValues S) (u : HBPoint S.d → ℝ) (i : Fin S.K) (q : HBPoly S.d) : Prop :=
  HBMember S i q ∧
  (∀ c : Fin (S.n i) → ℝ, HBCombine S i c = q →
    HBPair q u (S.nodes i) = ∑ s : Fin (S.n i), c s * y i s)

/-- The total degree of a polynomial, the largest order $|\beta|$ of a multi-index with nonzero
coefficient. The zero polynomial has degree $0$ under this convention. -/
noncomputable def HBDegree {d : ℕ} (q : HBPoly d) : ℕ :=
  q.support.sup HBOrder

/-- The partial derivative $\partial^\gamma q$ of a polynomial, computed on coefficients: each monomial
$a\xi^\beta$ with $\gamma\le\beta$ in every coordinate becomes
$a\prod_j\frac{\beta_j!}{(\beta_j-\gamma_j)!}\,\xi^{\beta-\gamma}$, and all other monomials become
$0$. The subtractions are exact where they are used, and the quotients are real. -/
noncomputable def HBMultiSymbolPartial {d : ℕ} (γ : HBMultiIndex d) (q : HBPoly d) : HBPoly d := by
  classical
  exact q.sum (fun β a => if ∀ j : Fin d, γ j ≤ β j then
    Finsupp.single (fun j => β j - γ j)
      (a * ∏ j : Fin d, ((β j).factorial : ℝ) / (((β j - γ j).factorial : ℕ) : ℝ))
    else 0)

/-- The condition that $\partial^\gamma q$ lies in the span of the symbols at node $i$ for every
multi-index $\gamma$. The case $\gamma=0$ says that $q$ itself lies in the span. -/
noncomputable def HBDerivativeClosed (S : HBSetting) (i : Fin S.K) (q : HBPoly S.d) : Prop :=
  ∀ γ : HBMultiIndex S.d, HBMember S i (HBMultiSymbolPartial γ q)

/-- The condition that the span $Q_i$ of the symbols at node $i$ is closed under all partial
derivatives: if $q\in Q_i$, then $\partial^\gamma q\in Q_i$ for every multi-index $\gamma$. -/
def HBDInvariant (S : HBSetting) (i : Fin S.K) : Prop :=
  ∀ q : HBPoly S.d, HBMember S i q → HBDerivativeClosed S i q

/-- Real bilinear forms $G$ on the space of all real polynomials in $d$ variables. Symmetry and
positivity are not part of this definition. -/
abbrev HBInner (d : ℕ) := HBPoly d →ₗ[ℝ] (HBPoly d →ₗ[ℝ] ℝ)

/-- The condition that the bilinear form $G$ is symmetric on polynomials of degree at most $m$ and
satisfies $G(p,p)>0$ for every nonzero $p$ of degree at most $m$. Nothing is required on polynomials
of higher degree. -/
def HBInnerOK (S : HBSetting) (G : HBInner S.d) : Prop :=
  (∀ p q : HBPoly S.d, HBDegreeLE S.m p → HBDegreeLE S.m q → G p q = G q p) ∧
  (∀ p : HBPoly S.d, HBDegreeLE S.m p → p ≠ 0 → 0 < G p p)

/-- The condition that $p$ has degree at most $m$ and that all its observations at node $i$ vanish, that
is, $(q_{i,s}(\partial)p)(x_i)=0$ for all $s$. -/
def HBNull (S : HBSetting) (i : Fin S.K) (p : HBPoly S.d) : Prop :=
  HBDegreeLE S.m p ∧ ∀ s : Fin (S.n i), HBObservation S i s p = 0

/-- The condition that $p$ has degree at most $m$ and that $G(p,n)=0$ for every polynomial $n$ of degree
at most $m$ whose observations at node $i$ all vanish. -/
def HBComplement (S : HBSetting) (i : Fin S.K) (G : HBInner S.d) (p : HBPoly S.d) : Prop :=
  HBDegreeLE S.m p ∧ ∀ n : HBPoly S.d, HBNull S i n → G p n = 0

/-- The number $\big(\sum_j(x_j-(x_i)_j)^2\big)^{\lfloor\alpha/2\rfloor}$, where $j$ runs over the
coordinates and $x_i$ is the node. For even $\alpha$ this equals $|x-x_i|^\alpha$ with the Euclidean
norm. -/
noncomputable def HBTime (S : HBSetting) (i : Fin S.K) (x : HBPoint S.d) : ℝ :=
  (∑ j : Fin S.d, (x j - S.nodes i j) ^ 2) ^ (S.alpha / 2)

/-- The condition that $p$ has degree at most $m$ and that the objective at $x$ takes at $p$ a value no
larger than at any other polynomial of degree at most $m$. Uniqueness is not part of the definition. -/
def HBIsMinimizer (S : HBSetting) (y : HBValues S) (x : HBPoint S.d) (p : HBPoly S.d) : Prop :=
  HBDegreeLE S.m p ∧
  ∀ v : HBPoly S.d, HBDegreeLE S.m v → HBObjective S y x p ≤ HBObjective S y x v

/-- The sum over the nodes $j\ne i$ only, $\sum_{j\ne
i}\frac{w_j(x)}{\rho_i(x)}\sum_s\big((q_{j,s}(\partial)p)(x_j)-y_{j,s}\big)^2$, where $w_j(x)$ is
the weight HBWeight. It is $0$ if there is no other node, and division by $0$ gives $0$. -/
noncomputable def HBFrozenObjective (S : HBSetting) (y : HBValues S) (i : Fin S.K)
    (x : HBPoint S.d) (p : HBPoly S.d) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin S.K => j ≠ i),
    (HBWeight S j x / S.rho i x) *
      ∑ s : Fin (S.n j), (HBObservation S j s p - y j s) ^ 2

/-- The condition that a polynomial-valued map $f$ on a real normed space has, for every multi-index
$\beta$, a coefficient function $x\mapsto f(x)_\beta$ that is $C^r$ on the set $U$ for every natural
number $r$. No common bound on the degrees of the polynomials $f(x)$ is required. -/
def HBSmoothPolynomialMap {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {d : ℕ} (U : Set A) (f : A → HBPoly d) : Prop :=
  ∀ β : HBMultiIndex d, ∀ r : ℕ, ContDiffOn ℝ r (fun x => f x β) U

/-- A bundle of data with no conditions imposed: a set $U\subseteq\mathbb{R}^d$, a set
$V\subseteq\mathbb{R}^d\times\mathbb{R}$, a polynomial $p_*$, polynomial-valued maps $\nu$ and
$\sigma$ on $\mathbb{R}^d$, and polynomial-valued maps $N$ and $R$ on
$\mathbb{R}^d\times\mathbb{R}$. In the Lean code $N$ and $R$ are the fields called n and s. -/
structure HBLocal (S : HBSetting) where
  U : Set (HBPoint S.d)
  V : Set (HBPoint S.d × ℝ)
  pStar : HBPoly S.d
  nu : HBPoint S.d → HBPoly S.d
  sigma : HBPoint S.d → HBPoly S.d
  n : (HBPoint S.d × ℝ) → HBPoly S.d
  s : (HBPoint S.d × ℝ) → HBPoly S.d

/-- The conditions tying local data to $y$, a node $x_i$, a form $G$ and a function $u$, with
$T(x)=|x-x_i|^\alpha$ for even $\alpha$: $U$ is an open subset of $\Omega$ whose only node is $x_i$;
$p_*$ matches the data at $x_i$; $p_*$ and the values of $\sigma$ on $U$ and $R$ on $V$ are
$G$-orthogonal to the polynomials of degree at most $m$ with vanishing observations at $x_i$, while
the values of $\nu$ on $U$ and $N$ on $V$ are such polynomials; and all four maps have $C^\infty$
coefficients on $U$ or $V$, where $V$ is open and contains $(x_i,0)$. For $x\in U$ the points
$(x,T(x))$ and $(x,0)$ lie in $V$, $\nu(x)=N(x,T(x))$, $\sigma(x)=R(x,T(x))$, and for $x\ne x_i$ the
polynomial $p_*+\nu(x)+T(x)\sigma(x)$ is the unique minimiser of the objective. Finally, for $x\in
U$, $N(x,0)$ is the unique minimiser $n$ of the frozen objective at $p_*+n$ among polynomials of
degree at most $m$ with vanishing observations at $x_i$, and $u(x_i)$ is the value at $x_i$ of
$p_*+N(x_i,0)$. -/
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

/-- The Laplacian applied $k\alpha/2$ times to the polynomial $q$, where $k\alpha/2$ is computed in the
natural numbers and rounded down. For even $\alpha$ there is no rounding, so $k=1$ gives
$\Delta^{\alpha/2}q$ and $k=2$ gives $\Delta^{\alpha}q$. -/
noncomputable def HBPowerLaplacian (S : HBSetting) (q : HBPoly S.d) (k : ℕ) : HBPoly S.d :=
  HBIterate HBLaplacian (k * S.alpha / 2) q

/-- The polynomial-valued map $x\mapsto N(x,0)$ obtained from local data by setting the second argument
of $N$ equal to $0$. -/
def HBFrozenMap {S : HBSetting} (C : HBLocal S) (x : HBPoint S.d) : HBPoly S.d :=
  C.n (x, 0)

/-- The condition that a polynomial-valued map $g$ has coefficients that are $C^\infty$ on $U$, that for
$x\in U$ the polynomial $g(x)$ has degree at most $m$ and vanishing observations at $x_i$, and that
$\nu(x)=N(x,0)+T(x)g(x)$ for all $x\in U$. Here $T(x)=|x-x_i|^\alpha$ for even $\alpha$. -/
def HBFrozenRemainderValid (S : HBSetting) (i : Fin S.K) (C : HBLocal S)
    (g : HBPoint S.d → HBPoly S.d) : Prop :=
  HBSmoothPolynomialMap C.U g ∧
  (∀ x ∈ C.U, HBNull S i (g x)) ∧
  (∀ x ∈ C.U,
    C.nu x = HBFrozenMap C x + HBTime S i x • g x)

/-- The real function on $\mathbb{R}^d$ sending $z$ to the value at the point $z$ of the polynomial
$g(z)+\sigma(z)$. The point $z$ is thus used both as parameter and as evaluation point. -/
noncomputable def HBEta {S : HBSetting} (C : HBLocal S)
    (g : HBPoint S.d → HBPoly S.d) : HBPoint S.d → ℝ :=
  fun z => HBEval (g z + C.sigma z) z

/-- For a multi-index $\gamma$, the number $\frac{1}{\gamma!}\,\partial_x^\gamma\big[((\partial^\gamma
q)(\partial)N(x,0))(x_i)\big]_{x=x_i}$. The inner operator differentiates the polynomial $N(x,0)$ in
its own variable with $x$ fixed and evaluates at $x_i$, and the outer derivative is taken in the
parameter $x$. -/
noncomputable def HBFrozenErrorSummand (S : HBSetting) (i : Fin S.K)
    (C : HBLocal S) (q : HBPoly S.d) (γ : HBMultiIndex S.d) : ℝ :=
  (1 / (∏ j : Fin S.d, ((γ j).factorial : ℝ))) *
    HBMultiDerivative γ
      (fun x => HBPair (HBMultiSymbolPartial γ q) (HBEval (HBFrozenMap C x)) (S.nodes i))
      (S.nodes i)

/-- The sum of the frozen error summands over all multi-indices $\gamma$ whose entries each lie in
$\{0,\dots,\deg q\}$. The index $\gamma=0$ is included, and indices with $|\gamma|>\deg q$ are
included but contribute $0$. -/
noncomputable def HBFrozenMiddleSum (S : HBSetting) (i : Fin S.K)
    (C : HBLocal S) (q : HBPoly S.d) : ℝ :=
  ∑ γ : Fin S.d → Fin (HBDegree q + 1),
    HBFrozenErrorSummand S i C q (fun j => (γ j).val)

/-- The condition that there is an open set $W\subseteq U$ containing $x_i$ on which the polynomial
$N(x,0)$ does not depend on $x$, so that $N(x,0)=N(x_i,0)$ for all $x\in W$. -/
def HBFrozenConstantNear (S : HBSetting) (i : Fin S.K) (C : HBLocal S) : Prop :=
  ∃ W : Set (HBPoint S.d), IsOpen W ∧ W ⊆ C.U ∧ S.nodes i ∈ W ∧
    ∀ x ∈ W, HBFrozenMap C x = HBFrozenMap C (S.nodes i)

/-- The condition that there are a polynomial $p_*$ of degree at most $m$ matching the data at $x_i$ and
$G$-orthogonal to all polynomials of degree at most $m$ with vanishing observations at $x_i$, an
open set $W\subseteq\Omega$ whose only node is $x_i$, and a polynomial-valued map $Z$ with the
following property. For each $x\in W$, $Z(x)$ is the unique minimiser $n$ of the frozen objective at
$p_*+n$ among polynomials of degree at most $m$ with vanishing observations at $x_i$, and
$Z(x)=Z(x_i)$. -/
def HBDirectFrozenConstantNear (S : HBSetting) (y : HBValues S)
    (i : Fin S.K) (G : HBInner S.d) : Prop :=
  ∃ pStar : HBPoly S.d,
    HBComplement S i G pStar ∧
    (∀ a : Fin (S.n i), HBObservation S i a pStar = y i a) ∧
    ∃ W : Set (HBPoint S.d),
      IsOpen W ∧ W ⊆ S.Ω ∧ S.nodes i ∈ W ∧
      W ∩ Set.range S.nodes = {S.nodes i} ∧
      ∃ Z : HBPoint S.d → HBPoly S.d,
        (∀ x ∈ W, ∀ n : HBPoly S.d,
          (HBNull S i n ∧
            (∀ v : HBPoly S.d, HBNull S i v →
              HBFrozenObjective S y i x (pStar + n) ≤
                HBFrozenObjective S y i x (pStar + v))) ↔ n = Z x) ∧
        (∀ x ∈ W, Z x = Z (S.nodes i))

/-- For given data $y$, this says first that there is a function $u$ satisfying HBIsSWIMLS which has
valid local data for every node index $i$ and every form $G$ that is symmetric and positive definite
in degree at most $m$. It says second that for every function $u$ satisfying HBIsSWIMLS, every $i$
and every such $G$, valid local data exist and every choice of valid local data admits a valid
remainder $g$. -/
def HBLocalFrozenExistence (S : HBSetting) (y : HBValues S) : Prop :=
  (∃ u : HBPoint S.d → ℝ,
    HBIsSWIMLS S y u ∧
    (∀ (i : Fin S.K) (G : HBInner S.d), HBInnerOK S G →
      ∃ C : HBLocal S, HBLocalValid S y i G u C)) ∧
  (∀ (u : HBPoint S.d → ℝ), HBIsSWIMLS S y u →
    ∀ (i : Fin S.K) (G : HBInner S.d), HBInnerOK S G →
      (∃ C : HBLocal S, HBLocalValid S y i G u C) ∧
      (∀ C : HBLocal S, HBLocalValid S y i G u C →
        ∃ g : HBPoint S.d → HBPoly S.d, HBFrozenRemainderValid S i C g))

/-- The setting obtained from a given one by keeping $d,m,K,n_i,\alpha$ and the symbols, replacing the
nodes by a given family of points, taking $\Omega=\mathbb{R}^d$, and setting every $\rho_i$ equal to
the constant $1$. -/
def HBPurePowerAt (S : HBSetting) (x : Fin S.K → HBPoint S.d) : HBSetting :=
  { d := S.d
    m := S.m
    K := S.K
    n := S.n
    Ω := Set.univ
    nodes := x
    symbols := S.symbols
    alpha := S.alpha
    rho := fun _ _ => 1 }

/-- The conditions that $d\ge 1$, that $\alpha$ is positive and even, that all symbols have degree at
most $m$, and that the symbols at each node are linearly independent. Nothing is required of
$\Omega$, the nodes or the functions $\rho_i$. -/
def HBFixedSymbolAssumptions (S : HBSetting) : Prop :=
  1 ≤ S.d ∧
  0 < S.alpha ∧ S.alpha % 2 = 0 ∧
  (∀ i s, HBDegreeLE S.m (S.symbols i s)) ∧
  (∀ i, LinearIndependent ℝ (S.symbols i))

/-- The set of node configurations $(x_1,\dots,x_K)\in(\mathbb{R}^d)^K$ for which the setting with these
nodes, $\Omega=\mathbb{R}^d$ and all $\rho_i=1$ satisfies HBAssumptions. When
HBFixedSymbolAssumptions holds, this means that the points are distinct and that only the zero
polynomial of degree at most $m$ has all observations equal to $0$. -/
def HBAdmissiblePositions (S : HBSetting) : Set (Fin S.K → HBPoint S.d) :=
  {x | HBAssumptions (HBPurePowerAt S x)}

/-- The condition that $Z\subseteq(\mathbb{R}^d)^K$ is not the whole space and is the common zero set of
some set, possibly infinite, of real polynomials in the $Kd$ coordinates. The empty set is allowed. -/
def HBProperAlgebraicSubset (d K : ℕ) (Z : Set (Fin K → HBPoint d)) : Prop :=
  Z ≠ Set.univ ∧
  ∃ P : Set (MvPolynomial (Fin K × Fin d) ℝ),
    Z = {x | ∀ p ∈ P,
      MvPolynomial.eval (fun a => x a.1 a.2) p = 0}

/-- The condition that there is a nonzero real linear functional $L$ on the data space such that, for
every $y$, a function satisfying HBIsSWIMLS exists, and every such function $u$ satisfies
$q(\partial)u(x_i)-\sum_s c_s y_{i,s}=L(y)$ whenever $\sum_s c_s q_{i,s}=q$. It also requires that,
for every such $y$ and $u$, $q$ is reproduced in the sense of HBReproduced if and only if $L(y)=0$. -/
def HBNonzeroErrorFunctional (S : HBSetting) (i : Fin S.K)
    (q : HBPoly S.d) : Prop :=
  ∃ L : HBValues S →ₗ[ℝ] ℝ,
    L ≠ 0 ∧
    (∀ y : HBValues S, ∃ u : HBPoint S.d → ℝ, HBIsSWIMLS S y u) ∧
    (∀ (y : HBValues S) (u : HBPoint S.d → ℝ),
      HBIsSWIMLS S y u →
      ∀ c : Fin (S.n i) → ℝ, HBCombine S i c = q →
        HBPair q u (S.nodes i) - (∑ s : Fin (S.n i), c s * y i s) = L y) ∧
    (∀ (y : HBValues S) (u : HBPoint S.d → ℝ),
      HBIsSWIMLS S y u → (HBReproduced S y u i q ↔ L y = 0))

def part1 : Prop :=
  ∀ (S : HBSetting), HBAssumptions S →
    ∀ y : HBValues S,
      HBLocalFrozenExistence S y ∧
      (∀ (i : Fin S.K) (G : HBInner S.d),
        HBInnerOK S G →
        ∀ (u : HBPoint S.d → ℝ) (C : HBLocal S),
          HBIsSWIMLS S y u → HBLocalValid S y i G u C →
          ∀ g : HBPoint S.d → HBPoly S.d,
            HBFrozenRemainderValid S i C g →
            ∀ q : HBPoly S.d,
              HBPair q u (S.nodes i) =
                HBPair q (HBEval C.pStar) (S.nodes i) +
                HBFrozenMiddleSum S i C q +
                HBPair (HBPowerLaplacian S q 1) (HBEta C g) (S.nodes i))

def part2 : Prop :=
  ∀ (S : HBSetting), HBAssumptions S →
    ∀ y : HBValues S,
      HBLocalFrozenExistence S y ∧
      (∀ (i : Fin S.K) (G : HBInner S.d),
        HBInnerOK S G →
        ∀ (u : HBPoint S.d → ℝ) (C : HBLocal S),
          HBIsSWIMLS S y u → HBLocalValid S y i G u C →
          ∀ g : HBPoint S.d → HBPoly S.d,
            HBFrozenRemainderValid S i C g → HBFrozenConstantNear S i C →
            ∀ q : HBPoly S.d, HBMember S i q →
              ∀ c : Fin (S.n i) → ℝ, HBCombine S i c = q →
                HBPair q u (S.nodes i) - (∑ s : Fin (S.n i), c s * y i s) =
                  HBPair (HBPowerLaplacian S q 1) (HBEta C g) (S.nodes i)) ∧
      (∀ (i : Fin S.K) (G : HBInner S.d),
        HBInnerOK S G → HBDirectFrozenConstantNear S y i G →
        ∀ u : HBPoint S.d → ℝ, HBIsSWIMLS S y u →
          ∀ q : HBPoly S.d, HBMember S i q →
            HBPowerLaplacian S q 1 = 0 → HBReproduced S y u i q)

def part3 : Prop :=
  ∀ (S : HBSetting), HBFixedSymbolAssumptions S →
    ∀ (i : Fin S.K) (q : HBPoly S.d), HBMember S i q →
      (∀ x ∈ HBAdmissiblePositions S,
        ∀ y : HBValues (HBPurePowerAt S x),
          (∃ u : HBPoint S.d → ℝ, HBIsSWIMLS (HBPurePowerAt S x) y u) ∧
          (∀ u : HBPoint S.d → ℝ,
            HBIsSWIMLS (HBPurePowerAt S x) y u →
            HBReproduced (HBPurePowerAt S x) y u i q)) ∨
      (∃ Z : Set (Fin S.K → HBPoint S.d),
        HBProperAlgebraicSubset S.d S.K Z ∧
        ∀ x ∈ HBAdmissiblePositions S \ Z,
          HBNonzeroErrorFunctional (HBPurePowerAt S x) i q)

def part4 : Prop :=
  ∀ (S : HBSetting), HBAssumptions S → S.K = 2 →
    (∀ j : Fin S.K, ∀ x ∈ S.Ω, S.rho j x = 1) →
    ∀ (i : Fin S.K), HBDInvariant S i → HBOtherUnisolvent S i →
      ∀ q : HBPoly S.d, HBMember S i q →
        HBPowerLaplacian S q 1 ≠ 0 →
        (HBPowerLaplacian S q 2 = 0 ∨ HBDegree q < 2 * S.alpha) →
        HBNonzeroErrorFunctional S i q


end
public section


theorem theorem_4_13_error_representation_in_frozen_form : _root_.part1 :=
  by sorry

theorem theorem_4_14_frozen_minimizer : _root_.part2 :=
  by sorry

theorem proposition_4_18_algebraic_dichotomy_in_node_positions : _root_.part3 :=
  by sorry

theorem proposition_4_19_two_node_obstruction_to_exact_reproduction : _root_.part4 :=
  by sorry
