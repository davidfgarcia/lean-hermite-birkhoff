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

noncomputable def HBTau {S : HBSetting} (C : HBLocal S) : HBPoint S.d → ℝ :=
  fun z => HBEval (C.sigma z) z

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

lemma hb_local_exists (S : HBSetting) (y : HBValues S) (G : HBInner S.d)
    (ha : HBAssumptions S) (hG : HBInnerOK S G) :
    ∀ i : Fin S.K, ∃ C : HBLocal S, HBLocalValid S y i G (hb_approximant S y) C := by
  classical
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



lemma hb_eval_smooth {d : ℕ} (p : HBPoly d) (n : ℕ) : ContDiff ℝ n (HBEval p) := by
  unfold HBEval Finsupp.sum
  apply ContDiff.sum
  intro β hβ
  apply contDiff_const.mul
  apply contDiff_prod
  intro j hj
  exact (contDiff_apply ℝ (fun _ : Fin d => ℝ) j).pow _


lemma hb_approximant_spec (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S) :
    HBIsSWIMLS S y (hb_approximant S y) := by
  refine ⟨hb_approximant_smooth S ha y, ?_⟩
  intro x hx hn
  exact ⟨hb_fit S y x, hb_fit_degree S y x, hb_fit_minimizes S ha y hx hn, rfl⟩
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
lemma hb_local_frozen_smooth (S : HBSetting) (y : HBValues S) (i : Fin S.K)
    (G : HBInner S.d) (u : HBPoint S.d → ℝ) (C : HBLocal S)
    (hc : HBLocalValid S y i G u C) :
    HBSmoothPolynomialMap C.U (HBFrozenMap C) ∧
    ∀ x ∈ C.U, HBNull S i (HBFrozenMap C x) := by
  rcases hc with ⟨hU,hsub,hz,hinter,hpStar,hobs,hns,hnu,hsigma,hmin,
    hV,hVmem,hn,hs,hVns,hcomp,hfrozen,hnode⟩
  refine ⟨?_, fun x hx => (hVns _ (hcomp x hx).2.1).1⟩
  intro β k
  exact (hn β k).comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun x hx => (hcomp x hx).2.1)

lemma hb_frozen_error (S : HBSetting) (y : HBValues S) (i : Fin S.K)
    (G : HBInner S.d) (u : HBPoint S.d → ℝ) (C : HBLocal S)
    (ha : HBAssumptions S) (hu : HBIsSWIMLS S y u) (hc : HBLocalValid S y i G u C)
    (g : HBPoint S.d → HBPoly S.d) (hg : HBFrozenRemainderValid S i C g)
    (q : HBPoly S.d) :
    HBPair q u (S.nodes i) =
      HBPair q (HBEval C.pStar) (S.nodes i) + HBFrozenMiddleSum S i C q +
        HBPair (HBPowerLaplacian S q 1) (HBEta C g) (S.nodes i) := by
  obtain ⟨hZ, hnZ⟩ := hb_local_frozen_smooth S y i G u C hc
  have hU := hc.1
  have hz := hc.2.2.1
  have hdZ (x : HBPoint S.d) (hx : x ∈ C.U) := (hnZ x hx).1
  have hsZ := hb_diagonal_smooth hZ hdZ
  have hsη : ∀ n : ℕ, ContDiffOn ℝ n (HBEta C g) C.U := by
    apply hb_diagonal_smooth (m := S.m)
    · intro β n
      exact (hg.1 β n).add (hc.2.2.2.2.2.2.2.2.1 β n)
    · intro x hx
      exact hb_degree_add (hg.2.1 x hx).1 (hc.2.2.2.2.2.2.1 x hx).2.1
  have he : Set.EqOn u (fun x => HBEval C.pStar x + HBEval (HBFrozenMap C x) x +
      HBTime S i x * HBEta C g x) C.U := by
    intro x hx
    rw [hb_local_diagonal S y i G u C ha hu hc hx]
    dsimp only
    rw [hg.2.2 x hx,
      hb_eval_add, hb_eval_smul]
    simp only [HBTau, HBEta, hb_eval_add]
    ring
  rw [hb_pair_congr hU q he hz,
    hb_pair_add hU _ _ (fun n => (hb_eval_smooth C.pStar n).contDiffOn.add (hsZ n))
      (fun n => (show ContDiffOn ℝ n (HBTime S i) C.U from (hb_t_smooth S i n).contDiffOn).mul (hsη n)) q hz,
    hb_pair_add hU _ _ (fun n => (hb_eval_smooth C.pStar n).contDiffOn) hsZ q hz,
    hb_diagonal_middle hU hZ hdZ q _ hz]
  change _ = _
  rw [show (fun x => HBTime S i x * HBEta C g x) =
    (fun x => (∑ j : Fin S.d, (x j - S.nodes i j)^2)^(S.alpha/2) * HBEta C g x) from rfl,
    hb_pair_radial_iterate hU _ q _ hsη _ hz]
  simp only [HBPowerLaplacian, one_mul]
  rfl

lemma hb_frozen_constant_middle (S : HBSetting) (y : HBValues S) (i : Fin S.K)
    (G : HBInner S.d) (u : HBPoint S.d → ℝ) (C : HBLocal S)
    (hc : HBLocalValid S y i G u C) (hconst : HBFrozenConstantNear S i C)
    (q : HBPoly S.d) (hq : HBMember S i q) :
    HBFrozenMiddleSum S i C q = 0 := by
  obtain ⟨W,hW,hsub,hz,hconst⟩ := hconst
  obtain ⟨hZ,hnZ⟩ := hb_local_frozen_smooth S y i G u C hc
  have he : Set.EqOn (fun x => HBEval (HBFrozenMap C x) x)
      (HBEval (HBFrozenMap C (S.nodes i))) W := fun x hx => by dsimp only; rw [hconst x hx]
  have hm := hb_diagonal_middle hc.1 hZ (fun x hx => (hnZ x hx).1) q _ hc.2.2.1
  change HBPair q (fun x => HBEval (HBFrozenMap C x) x) (S.nodes i) =
    HBFrozenMiddleSum S i C q at hm
  rw [← hm, hb_pair_congr hW q he hz]
  exact hb_pair_null S i _ q (hnZ _ (hsub hz)) hq

lemma hb_frozen_constant_error (S : HBSetting) (y : HBValues S) (i : Fin S.K)
    (G : HBInner S.d) (u : HBPoint S.d → ℝ) (C : HBLocal S)
    (ha : HBAssumptions S) (hu : HBIsSWIMLS S y u) (hc : HBLocalValid S y i G u C)
    (g : HBPoint S.d → HBPoly S.d) (hg : HBFrozenRemainderValid S i C g)
    (hconst : HBFrozenConstantNear S i C) (q : HBPoly S.d) (hq : HBMember S i q)
    (c : Fin (S.n i) → ℝ) (hcomb : HBCombine S i c = q) :
    HBPair q u (S.nodes i) - (∑ s : Fin (S.n i), c s * y i s) =
      HBPair (HBPowerLaplacian S q 1) (HBEta C g) (S.nodes i) := by
  rw [hb_frozen_error S y i G u C ha hu hc g hg q,
    hb_frozen_constant_middle S y i G u C hc hconst q hq, add_zero]
  have hp : HBPair q (HBEval C.pStar) (S.nodes i) = ∑ s, c s * y i s := by
    rw [← hcomb, hb_pair_combine]
    change (∑ s, c s * HBObservation S i s C.pStar) = _
    simp_rw [hc.2.2.2.2.2.1]
  rw [hp]
  ring

lemma hb_local_transfer (S : HBSetting) (y : HBValues S) (i : Fin S.K)
    (G : HBInner S.d) (ha : HBAssumptions S) (hG : HBInnerOK S G)
    (u : HBPoint S.d → ℝ) (hu : HBIsSWIMLS S y u) :
    ∃ C : HBLocal S, HBLocalValid S y i G u C := by
  obtain ⟨C,hC⟩ := hb_local_exists S y G ha hG i
  refine ⟨C, ?_⟩
  rcases hC with ⟨hU,hsub,hz,hinter,hpStar,hobs,hns,hnu,hsigma,hmin,
    hV,hVmem,hn,hs,hVns,hcomp,hfrozen,hnode⟩
  exact ⟨hU,hsub,hz,hinter,hpStar,hobs,hns,hnu,hsigma,hmin,
    hV,hVmem,hn,hs,hVns,hcomp,hfrozen,
    (hb_approximant_eq S ha y u hu (ha.2.2.1 i)).trans hnode⟩

open MeasureTheory in
lemma hb_smooth_divided_difference {d : ℕ} {U : Set (HBPoint d)}
    {V : Set (HBPoint d × ℝ)} {z : HBPoint d} {T : HBPoint d → ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hz : z ∈ U)
    (hT : ∀ n : ℕ, ContDiff ℝ n T) (hTz : T z = 0)
    (hTne : ∀ x ∈ U, x ≠ z → T x ≠ 0)
    (hgraph : ∀ x ∈ U, (x,T x) ∈ V ∧ (x,0) ∈ V)
    (f : HBPoint d × ℝ → ℝ) (hf : ∀ n : ℕ, ContDiffOn ℝ n f V) :
    ∃ b : HBPoint d → ℝ, (∀ n : ℕ, ContDiffOn ℝ n b U) ∧
      ∀ x ∈ U, f (x,T x) - f (x,0) = T x * b x := by
  classical
  let D : HBPoint d × ℝ → ℝ := fun a => fderiv ℝ f a (0,1)
  have hD (n : ℕ) : ContDiffOn ℝ n D V := by
    intro a ha
    exact (((hf (n+1)).contDiffAt (hV.mem_nhds ha)).fderiv_right (m := n)
      (by exact_mod_cast Nat.le_refl (n+1))).clm_apply contDiffAt_const |>.contDiffWithinAt
  obtain ⟨A,B,hA,hzA,hB,h0B,hAB⟩ :=
    mem_nhds_prod_iff'.mp (hV.mem_nhds (hgraph z hz).2)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds h0B)
  let W := (U ∩ A) ∩ T ⁻¹' Metric.ball 0 ε
  have hW : IsOpen W := (hU.inter hA).inter (Metric.isOpen_ball.preimage (hT 0).continuous)
  have hzW : z ∈ W := ⟨⟨hz,hzA⟩, by simp [hTz, hε]⟩
  let k : HBPoint d → ℝ → ℝ := fun x θ => D (x, θ * T x)
  have hseg : ∀ x ∈ W, ∀ θ ∈ Set.uIcc (0 : ℝ) 1, (x,θ*T x) ∈ V := by
    intro x hx θ hθ
    apply hAB
    refine ⟨hx.1.2,hball ?_⟩
    have ht : |T x| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hx.2
    have hθ' : θ ∈ Set.Icc (0 : ℝ) 1 := by simpa using hθ
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hθ'.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hθ'.2).trans_lt ht
  have hk (n : ℕ) : ContDiffOn ℝ n (Function.uncurry k) (W ×ˢ Set.uIcc (0 : ℝ) 1) := by
    exact (hD n).comp (show ContDiff ℝ n (fun a : HBPoint d × ℝ => (a.1,a.2*T a.1)) from
      contDiff_fst.prodMk (contDiff_snd.mul ((hT n).comp contDiff_fst))).contDiffOn
      (fun a ha => hseg a.1 ha.1 a.2 ha.2)
  let b₀ : HBPoint d → ℝ := fun x => ∫ θ in (0 : ℝ)..1, k x θ
  have hb₀ (n : ℕ) : ContDiffOn ℝ n b₀ W :=
    (hk n).parametric_intervalIntegral hW
  have hFTC (x : HBPoint d) (hx : x ∈ W) :
      f (x,T x) - f (x,0) = T x * b₀ x := by
    have hd (θ : ℝ) (hθ : θ ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt (fun θ : ℝ => f (x,θ*T x)) (T x * k x θ) θ := by
      have hlin : HasDerivAt (fun θ : ℝ => (x,θ*T x)) (0,T x) θ :=
        by simpa using (hasDerivAt_const θ x).prodMk ((hasDerivAt_id θ).mul_const (T x))
      have hh := (((hf 1).contDiffAt (hV.mem_nhds (hseg x hx θ hθ))).differentiableAt
        (by norm_num)).hasFDerivAt.comp_hasDerivAt θ hlin
      convert hh using 1 <;> try rfl
      change T x * (fderiv ℝ f (x,θ*T x)) (0,1) = _
      exact (map_smul (fderiv ℝ f (x,θ*T x)) (T x) ((0 : HBPoint d),(1 : ℝ))).symm.trans
        (congrArg (fderiv ℝ f (x,θ*T x)) (by simp))
    have hcont : ContinuousOn (k x) (Set.uIcc (0 : ℝ) 1) := by
      exact (hD 0).continuousOn.comp (by fun_prop) (fun θ hθ => hseg x hx θ hθ)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hcont.const_mul (T x)).intervalIntegrable)
    rw [intervalIntegral.integral_const_mul] at hi
    simpa [b₀] using hi.symm
  let b : HBPoint d → ℝ := fun x =>
    if x = z then b₀ z else (f (x,T x) - f (x,0)) / T x
  have he : Set.EqOn b b₀ W := by
    intro x hx
    by_cases h : x = z
    · simp [b,h]
    · simp only [b,ite_eq_right h, hFTC x hx]
      exact mul_div_cancel_left₀ _ (hTne x hx.1.1 h)
  refine ⟨b, ?_, ?_⟩
  · intro n x hx
    by_cases h : x = z
    · subst x
      exact ((hb₀ n).congr he).contDiffAt (hW.mem_nhds hzW) |>.contDiffWithinAt
    · let O := U \ {z}
      have hO : IsOpen O := hU.sdiff isClosed_singleton
      have hxO : x ∈ O := ⟨hx,h⟩
      have hs : ContDiffOn ℝ n (fun x => (f (x,T x) - f (x,0)) / T x) O := by
        apply ContDiffOn.div
        · exact ((hf n).comp (contDiff_id.prodMk (hT n)).contDiffOn
            (fun w (hw : w ∈ O) => (hgraph w hw.1).1)).sub
            ((hf n).comp (contDiff_id.prodMk contDiff_const).contDiffOn
            (fun w (hw : w ∈ O) => (hgraph w hw.1).2))
        · exact (hT n).contDiffOn
        · exact fun w hw => hTne w hw.1 hw.2
      exact (hs.congr (fun w hw => by simp [b, show w ≠ z from hw.2])).contDiffAt
        (hO.mem_nhds hxO) |>.contDiffWithinAt
  · intro x hx
    by_cases h : x = z
    · simp [h,hTz]
    · simp only [b,ite_eq_right h]
      field_simp [hTne x hx h]

lemma hb_frozen_remainder (S : HBSetting) (y : HBValues S) (i : Fin S.K)
    (G : HBInner S.d) (u : HBPoint S.d → ℝ) (C : HBLocal S)
    (ha : HBAssumptions S) (hc : HBLocalValid S y i G u C) :
    ∃ g : HBPoint S.d → HBPoly S.d, HBFrozenRemainderValid S i C g := by
  classical
  rcases hc with ⟨hU,hsub,hz,hinter,hpStar,hobs,hns,hnu,hsigma,hmin,
    hV,hVmem,hn,hs,hVns,hcomp,hfrozen,hnode⟩
  have hTne (x : HBPoint S.d) (hx : x ∈ C.U) (h : x ≠ S.nodes i) :
      HBTime S i x ≠ 0 := (hb_t_pos S i x h).ne'
  have hgraph (x : HBPoint S.d) (hx : x ∈ C.U) :
      (x,HBTime S i x) ∈ C.V ∧ (x,0) ∈ C.V := ⟨(hcomp x hx).1,(hcomp x hx).2.1⟩
  have hex (β : HBDegreeIndex S.d S.m) := hb_smooth_divided_difference hU hV hz
    (hb_t_smooth S i) (hb_time_node S ha i) hTne hgraph (fun a => C.n a β.val) (hn β.val)
  choose b hb hb_eq using hex
  let g : HBPoint S.d → HBPoly S.d := fun x => hb_coeff_poly (fun β => b β x)
  have hgd (x : HBPoint S.d) : HBDegreeLE S.m (g x) := hb_coeff_poly_degree _
  have hgs : HBSmoothPolynomialMap C.U g := by
    intro β n
    simp only [g, hb_coeff_poly_apply]
    split_ifs
    · exact hb _ n
    · exact contDiffOn_const
  have he (x : HBPoint S.d) (hx : x ∈ C.U) :
      C.nu x = HBFrozenMap C x + HBTime S i x • g x := by
    ext β
    by_cases hβ : HBOrder β ≤ S.m
    · have he' := hb_eq ⟨β,hβ⟩ x hx
      change C.n (x,HBTime S i x) β - C.n (x,0) β = HBTime S i x * b ⟨β,hβ⟩ x at he'
      rw [(hcomp x hx).2.2.1]
      change C.n (x,HBTime S i x) β = C.n (x,0) β + HBTime S i x * g x β
      simp [g, hb_coeff_poly_apply, hβ]
      linarith
    · have h₁ : C.nu x β = 0 := by
        by_contra hh
        exact hβ ((hns x hx).1.1 β hh)
      have h₂ : HBFrozenMap C x β = 0 := by
        by_contra hh
        exact hβ ((hVns _ (hgraph x hx).2).1.1 β hh)
      have h₃ : g x β = 0 := by
        by_contra hh
        exact hβ (hgd x β hh)
      simp [h₁,h₂,h₃]
  refine ⟨g,hgs,?_,he⟩
  intro x hx
  refine ⟨hgd x, fun s => ?_⟩
  let j : Fin S.d := ⟨0, by have := ha.1; omega⟩
  let : Nontrivial (HBPoint S.d) := Pi.nontrivial_at j
  let O : Set (HBPoint S.d) := {S.nodes i}ᶜ
  have hd : Dense O := dense_compl_singleton _
  have hobs : Set.EqOn (fun x => HBObservation S i s (g x)) (fun _ => 0) (O ∩ C.U) := by
    intro w hw
    have hwne : w ≠ S.nodes i := hw.1
    have h := congrArg (hb_observation_linear S i s) (he w hw.2)
    simp only [map_add, map_smul, hb_observation_linear_apply, smul_eq_mul,
      (hns w hw.2).1.2, show HBObservation S i s (HBFrozenMap C w) = 0 from
        (hVns _ (hgraph w hw.2).2).1.2 s, zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (hTne w hw.2 hwne)
  have hcont : ContinuousOn (fun x => HBObservation S i s (g x)) C.U := by
    simp_rw [← hb_observation_linear_apply]
    exact (hb_linear_smooth hgs (fun x _ => hgd x) _ 0).continuousOn
  exact hobs.of_subset_closure hcont continuousOn_const Set.inter_subset_right
    (by simpa [Set.inter_comm] using hd.open_subset_closure_inter hU) hx

lemma hb_local_frozen_existence (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S) :
    HBLocalFrozenExistence S y := by
  refine ⟨⟨hb_approximant S y, hb_approximant_spec S ha y, fun i G hG =>
    hb_local_exists S y G ha hG i⟩, ?_⟩
  intro u hu i G hG
  exact ⟨hb_local_transfer S y i G ha hG u hu,
    fun C hc => hb_frozen_remainder S y i G u C ha hc⟩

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


lemma hb_direct_frozen_constant (S : HBSetting) (y : HBValues S) (i : Fin S.K)
    (G : HBInner S.d) (hG : HBInnerOK S G) (u : HBPoint S.d → ℝ) (C : HBLocal S)
    (hc : HBLocalValid S y i G u C) (hd : HBDirectFrozenConstantNear S y i G) :
    HBFrozenConstantNear S i C := by
  obtain ⟨p,hp,hobs,W,hW,hsub,hz,hWnodes,Z,hZ,hconst⟩ := hd
  rcases hc with ⟨hU,hsubU,hzU,hinter,hpStar,hobsStar,hns,hnu,hsigma,hmin,
    hV,hVmem,hn,hs,hVns,hcomp,hfrozen,hnode⟩
  have he : p = C.pStar := hb_complement_eq S i G hG hp hpStar
    (fun s => (hobs s).trans (hobsStar s).symm)
  subst p
  refine ⟨W ∩ C.U,hW.inter hU,Set.inter_subset_right,⟨hz,hzU⟩,?_⟩
  have heq (x : HBPoint S.d) (hx : x ∈ W ∩ C.U) : HBFrozenMap C x = Z x :=
    (hZ x hx.1 _).mp ((hfrozen x hx.2 _).mpr rfl)
  intro x hx
  rw [heq x hx,hconst x hx.1,heq _ ⟨hz,hzU⟩]

lemma hb_result1 : part1 := by
  intro S ha y
  refine ⟨hb_local_frozen_existence S ha y, ?_⟩
  intro i G hG u C hu hc g hg q
  exact hb_frozen_error S y i G u C ha hu hc g hg q

lemma hb_result2 : part2 := by
  intro S ha y
  refine ⟨hb_local_frozen_existence S ha y, ?_, ?_⟩
  · intro i G hG u C hu hc g hg hconst q hq c hcomb
    exact hb_frozen_constant_error S y i G u C ha hu hc g hg hconst q hq c hcomb
  · intro i G hG hd u hu q hq hlap
    obtain ⟨C,hc⟩ := hb_local_transfer S y i G ha hG u hu
    obtain ⟨g,hg⟩ := hb_frozen_remainder S y i G u C ha hc
    have hconst := hb_direct_frozen_constant S y i G hG u C hc hd
    refine ⟨hq, fun c hcomb => ?_⟩
    have he := hb_frozen_constant_error S y i G u C ha hu hc g hg hconst q hq c hcomb
    rw [hlap,hb_pair_zero] at he
    exact sub_eq_zero.mp he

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


noncomputable def hb_approximant_linear (S : HBSetting) :
    HBValues S →ₗ[ℝ] (HBPoint S.d → ℝ) :=
  LinearMap.pi fun x =>
    (Finsupp.linearCombination ℝ (fun β : HBMultiIndex S.d => ∏ j, x j ^ β j)).comp
      (hb_coeff_linear.comp ((LinearMap.pi fun β : HBDegreeIndex S.d S.m =>
        LinearMap.proj (Sum.inr β)).comp (hb_solution_linear S x)))

lemma hb_approximant_linear_apply (S : HBSetting) (y : HBValues S) :
    hb_approximant_linear S y = hb_approximant S y := by
  funext x
  simp [hb_approximant_linear, hb_solution_linear_apply, hb_approximant, hb_fit,
    hb_coeff_linear, hb_eval_linear_combination, LinearMap.pi_apply]
  rfl

noncomputable def hb_error_linear (S : HBSetting) (ha : HBAssumptions S)
    (i : Fin S.K) (q : HBPoly S.d) (c : Fin (S.n i) → ℝ) : HBValues S →ₗ[ℝ] ℝ where
  toFun y := HBPair q (hb_approximant S y) (S.nodes i) - ∑ s, c s * y i s
  map_add' y v := by
    have he : hb_approximant S (y+v) = fun x => hb_approximant S y x + hb_approximant S v x := by
      rw [← hb_approximant_linear_apply, map_add, hb_approximant_linear_apply, hb_approximant_linear_apply]
      rfl
    rw [he, hb_pair_add ha.2.1 _ _ (hb_approximant_smooth S ha y)
      (hb_approximant_smooth S ha v) q (ha.2.2.1 i)]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' a y := by
    have he : hb_approximant S (a • y) = fun x => a * hb_approximant S y x := by
      rw [← hb_approximant_linear_apply, map_smul, hb_approximant_linear_apply]
      rfl
    rw [he, hb_pair_const_mul ha.2.1 _ (hb_approximant_smooth S ha y) a q _ (ha.2.2.1 i)]
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm (c _), ← Finset.mul_sum]
    ring

lemma hb_error_linear_spec (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K)
    (q : HBPoly S.d) (c : Fin (S.n i) → ℝ) (hc : HBCombine S i c = q)
    (y : HBValues S) (u : HBPoint S.d → ℝ) (hu : HBIsSWIMLS S y u)
    (c' : Fin (S.n i) → ℝ) (hc' : HBCombine S i c' = q) :
    HBPair q u (S.nodes i) - (∑ s, c' s * y i s) = hb_error_linear S ha i q c y := by
  have he : c' = c := by
    apply (linearIndependent_iff_injective_fintypeLinearCombination.mp
      (ha.2.2.2.2.2.2.2.2.1 i))
    exact hc'.trans hc.symm
  rw [he,hb_pair_congr ha.2.1 q (hb_approximant_eq S ha y u hu) (ha.2.2.1 i)]
  rfl

lemma hb_error_reproduced (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K)
    (q : HBPoly S.d) (c : Fin (S.n i) → ℝ) (hc : HBCombine S i c = q)
    (y : HBValues S) (u : HBPoint S.d → ℝ) (hu : HBIsSWIMLS S y u) :
    HBReproduced S y u i q ↔ hb_error_linear S ha i q c y = 0 := by
  constructor
  · intro h
    rw [← hb_error_linear_spec S ha i q c hc y u hu c hc, h.2 c hc, sub_self]
  · intro hy
    refine ⟨⟨c,hc⟩,fun c' hc' => sub_eq_zero.mp ?_⟩
    rw [hb_error_linear_spec S ha i q c hc y u hu c' hc',hy]

lemma hb_nonzero_error_of_linear (S : HBSetting) (ha : HBAssumptions S) (i : Fin S.K)
    (q : HBPoly S.d) (c : Fin (S.n i) → ℝ) (hc : HBCombine S i c = q)
    (hne : hb_error_linear S ha i q c ≠ 0) : HBNonzeroErrorFunctional S i q := by
  exact ⟨hb_error_linear S ha i q c,hne,
    fun y => ⟨hb_approximant S y,hb_approximant_spec S ha y⟩,
    fun y u hu c' hc' => hb_error_linear_spec S ha i q c hc y u hu c' hc',
    fun y u hu => hb_error_reproduced S ha i q c hc y u hu⟩

noncomputable def hb_param_eval {ι : Type} {d : ℕ}
    (a : ι → ℝ) (p : MvPolynomial (ι ⊕ Fin d) ℝ) (x : HBPoint d) : ℝ :=
  MvPolynomial.eval (Sum.elim a x) p

lemma hb_param_line_deriv {ι : Type} {d : ℕ} (a : ι → ℝ)
    (p : MvPolynomial (ι ⊕ Fin d) ℝ) (j : Fin d) (x : HBPoint d) :
    HasDerivAt (fun t : ℝ => hb_param_eval a p (fun l => x l + if l = j then t else 0))
      (hb_param_eval a (MvPolynomial.pderiv (Sum.inr j) p) x) 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C b => simpa [hb_param_eval] using hasDerivAt_const (0 : ℝ) b
  | add p q hp hq =>
    convert hp.add hq using 1 <;> simp [hb_param_eval]
    rfl
  | mul_X p k hp =>
    have hk : HasDerivAt (fun t : ℝ => Sum.elim a
        (fun l => x l + if l = j then t else 0) k)
        (hb_param_eval a (MvPolynomial.pderiv (Sum.inr j) (MvPolynomial.X k)) x) 0 := by
      cases k with
      | inl k => simpa [hb_param_eval, MvPolynomial.pderiv_X_of_ne] using hasDerivAt_const (0 : ℝ) (a k)
      | inr k =>
        by_cases h : k = j
        · subst k
          simpa [hb_param_eval] using (hasDerivAt_id (0 : ℝ)).const_add (x j)
        · simpa [hb_param_eval, h, MvPolynomial.pderiv_X_of_ne] using hasDerivAt_const (0 : ℝ) (x k)
    convert hp.mul hk using 1
    · funext t
      simp [hb_param_eval,Pi.mul_apply]
    · simp only [hb_param_eval,MvPolynomial.pderiv_mul,map_add,map_mul,MvPolynomial.eval_X]
      have he : (fun l : Fin d => x l + if l = j then (0 : ℝ) else 0) = x := by funext l; simp
      rw [he]

lemma hb_param_partial {ι : Type} {d : ℕ} (a : ι → ℝ)
    (p : MvPolynomial (ι ⊕ Fin d) ℝ) (j : Fin d) :
    HBPartial j (hb_param_eval a p) = hb_param_eval a (MvPolynomial.pderiv (Sum.inr j) p) :=
  funext fun x => (hb_param_line_deriv a p j x).deriv

noncomputable def hb_param_diff {ι : Type} {d : ℕ} (β : HBMultiIndex d)
    (p : MvPolynomial (ι ⊕ Fin d) ℝ) : MvPolynomial (ι ⊕ Fin d) ℝ :=
  (List.ofFn (fun j : Fin d => j)).foldl
    (fun p j => HBIterate (MvPolynomial.pderiv (Sum.inr j)) (β j) p) p

lemma hb_param_multi {ι : Type} {d : ℕ} (a : ι → ℝ) (β : HBMultiIndex d)
    (p : MvPolynomial (ι ⊕ Fin d) ℝ) :
    HBMultiDerivative β (hb_param_eval a p) = hb_param_eval a (hb_param_diff β p) := by
  have hit (j : Fin d) (n : ℕ) (p : MvPolynomial (ι ⊕ Fin d) ℝ) :
      HBIterate (HBPartial j) n (hb_param_eval a p) =
      hb_param_eval a (HBIterate (MvPolynomial.pderiv (Sum.inr j)) n p) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [HBIterate,HBIterate,ih,hb_param_partial]
  unfold HBMultiDerivative hb_param_diff
  generalize List.ofFn (fun j : Fin d => j) = l
  induction l generalizing p with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons,hit]
    exact ih _

noncomputable def hb_param_monomial {ι : Type} {d : ℕ} (β : HBMultiIndex d) :
    MvPolynomial (ι ⊕ Fin d) ℝ := ∏ j : Fin d, MvPolynomial.X (Sum.inr j) ^ β j

lemma hb_param_monomial_eval {ι : Type} {d : ℕ} (a : ι → ℝ) (β : HBMultiIndex d) :
    hb_param_eval a (hb_param_monomial β) = HBEval (HBMonomial β) := by
  funext x
  simp [hb_param_eval,hb_param_monomial,HBMonomial,HBEval]

noncomputable def hb_param_pair {ι : Type} {d : ℕ} (q : HBPoly d)
    (p : MvPolynomial (ι ⊕ Fin d) ℝ) : MvPolynomial (ι ⊕ Fin d) ℝ :=
  ∑ β ∈ q.support, MvPolynomial.C (q β) * hb_param_diff β p

lemma hb_param_pair_eval {ι : Type} {d : ℕ} (a : ι → ℝ) (q : HBPoly d)
    (p : MvPolynomial (ι ⊕ Fin d) ℝ) (x : HBPoint d) :
    hb_param_eval a (hb_param_pair q p) x = HBPair q (hb_param_eval a p) x := by
  unfold HBPair Finsupp.sum hb_param_pair
  simp_rw [hb_param_multi]
  simp [hb_param_eval]


noncomputable def hb_rat_partial {ι : Type} {d : ℕ} (j : Fin d)
    (p : MvPolynomial (ι ⊕ Fin d) ℝ × MvPolynomial (ι ⊕ Fin d) ℝ) :
    MvPolynomial (ι ⊕ Fin d) ℝ × MvPolynomial (ι ⊕ Fin d) ℝ :=
  (MvPolynomial.pderiv (Sum.inr j) p.1 * p.2 - p.1 * MvPolynomial.pderiv (Sum.inr j) p.2,
    p.2 ^ 2)

noncomputable def hb_rat_eval {ι : Type} {d : ℕ} (a : ι → ℝ)
    (p : MvPolynomial (ι ⊕ Fin d) ℝ × MvPolynomial (ι ⊕ Fin d) ℝ)
    (x : HBPoint d) : ℝ := hb_param_eval a p.1 x / hb_param_eval a p.2 x

lemma hb_rat_partial_eval {ι : Type} {d : ℕ} (a : ι → ℝ)
    (p : MvPolynomial (ι ⊕ Fin d) ℝ × MvPolynomial (ι ⊕ Fin d) ℝ)
    (j : Fin d) (x : HBPoint d) (hx : hb_param_eval a p.2 x ≠ 0) :
    HBPartial j (hb_rat_eval a p) x = hb_rat_eval a (hb_rat_partial j p) x := by
  have hnum := hb_param_line_deriv a p.1 j x
  have hden := hb_param_line_deriv a p.2 j x
  have hne : hb_param_eval a p.2 (fun l => x l + if l = j then (0 : ℝ) else 0) ≠ 0 := by
    simpa using hx
  convert (hnum.div hden hne).deriv using 1 <;>
    simp [HBPartial,hb_rat_eval,hb_rat_partial,hb_param_eval]
  rfl

noncomputable def hb_rat_diff {ι : Type} {d : ℕ} (β : HBMultiIndex d)
    (p : MvPolynomial (ι ⊕ Fin d) ℝ × MvPolynomial (ι ⊕ Fin d) ℝ) :=
  (List.ofFn (fun j : Fin d => j)).foldl
    (fun p j => HBIterate (hb_rat_partial j) (β j) p) p

lemma hb_rat_diff_eval {ι : Type} {d : ℕ} (a : ι → ℝ) (β : HBMultiIndex d)
    (p : MvPolynomial (ι ⊕ Fin d) ℝ × MvPolynomial (ι ⊕ Fin d) ℝ)
    {U : Set (HBPoint d)} (hU : IsOpen U) (hp : ∀ x ∈ U, hb_param_eval a p.2 x ≠ 0) :
    Set.EqOn (HBMultiDerivative β (hb_rat_eval a p)) (hb_rat_eval a (hb_rat_diff β p)) U ∧
    ∀ x ∈ U, hb_param_eval a (hb_rat_diff β p).2 x ≠ 0 := by
  have hit (j : Fin d) (n : ℕ)
      (p : MvPolynomial (ι ⊕ Fin d) ℝ × MvPolynomial (ι ⊕ Fin d) ℝ)
      (hp : ∀ x ∈ U, hb_param_eval a p.2 x ≠ 0) :
      Set.EqOn (HBIterate (HBPartial j) n (hb_rat_eval a p))
        (hb_rat_eval a (HBIterate (hb_rat_partial j) n p)) U ∧
      ∀ x ∈ U, hb_param_eval a (HBIterate (hb_rat_partial j) n p).2 x ≠ 0 := by
    induction n with
    | zero => exact ⟨fun _ _ => rfl,hp⟩
    | succ n ih =>
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · rw [HBIterate, HBIterate, hb_partial_congr hU ih.1 j hx]
        exact hb_rat_partial_eval _ _ _ _ (ih.2 x hx)
      · simpa [HBIterate,hb_rat_partial,hb_param_eval] using
          pow_ne_zero 2 (ih.2 x hx)
  unfold HBMultiDerivative hb_rat_diff
  generalize List.ofFn (fun j : Fin d => j) = l
  induction l generalizing p with
  | nil => exact ⟨fun _ _ => rfl,hp⟩
  | cons j l ih =>
    simp only [List.foldl_cons]
    have h := hit j (β j) p hp
    have h' := ih _ h.2
    refine ⟨fun x hx => ?_, h'.2⟩
    exact (hb_fold_congr hU l β h.1 hx).trans (h'.1 hx)

abbrev HBPositions (S : HBSetting) := Fin S.K → HBPoint S.d

abbrev hb_pure (S : HBSetting) (x : HBPositions S) : HBSetting :=
  { d := S.d, m := S.m, K := S.K, n := S.n, Ω := Set.univ, nodes := x,
    symbols := S.symbols, alpha := S.alpha, rho := fun _ _ => 1 }

abbrev HBPositionVars (S : HBSetting) := Fin S.K × Fin S.d

abbrev HBJointPoly (S : HBSetting) := MvPolynomial (HBPositionVars S ⊕ Fin S.d) ℝ

noncomputable def hb_position_eval (S : HBSetting) (x : HBPositions S)
    (p : HBJointPoly S) (z : HBPoint S.d) : ℝ :=
  hb_param_eval (fun a => x a.1 a.2) p z

noncomputable def hb_observation_poly (S : HBSetting) (o : HBRow S)
    (β : HBDegreeIndex S.d S.m) : HBJointPoly S :=
  MvPolynomial.rename (Sum.elim Sum.inl (fun j => Sum.inl (o.1,j)))
    (hb_param_pair (S.symbols o.1 o.2) (hb_param_monomial β.val))

lemma hb_observation_poly_eval (S : HBSetting) (x : HBPositions S) (z : HBPoint S.d)
    (o : HBRow S) (β : HBDegreeIndex S.d S.m) :
    hb_position_eval S x (hb_observation_poly S o β) z =
    hb_obs_matrix (hb_pure S x) o β := by
  unfold hb_position_eval hb_observation_poly hb_param_eval
  rw [MvPolynomial.eval_rename]
  have he : Sum.elim (fun a : HBPositionVars S => x a.1 a.2) z ∘
      Sum.elim Sum.inl (fun j : Fin S.d => Sum.inl (o.1,j)) =
      Sum.elim (fun a : HBPositionVars S => x a.1 a.2) (x o.1) := by
    funext v
    cases v <;> rfl
  rw [he]
  change hb_param_eval (fun a : HBPositionVars S => x a.1 a.2)
    (hb_param_pair (S.symbols o.1 o.2) (hb_param_monomial β.val)) (x o.1) = _
  rw [hb_param_pair_eval,hb_param_monomial_eval]
  rfl

noncomputable def hb_system_poly (S : HBSetting) :
    Matrix (HBSystemIndex S) (HBSystemIndex S) (HBJointPoly S) := by
  classical
  let A : Matrix (HBRow S) (HBDegreeIndex S.d S.m) (HBJointPoly S) :=
    fun o β => hb_observation_poly S o β
  let T : HBRow S → HBJointPoly S := fun o =>
    (∑ j : Fin S.d, (MvPolynomial.X (Sum.inr j) -
      MvPolynomial.X (Sum.inl (o.1,j))) ^ 2) ^ (S.alpha / 2)
  exact Matrix.fromBlocks (Matrix.diagonal T) A A.transpose 0

lemma hb_system_poly_eval (S : HBSetting) (x : HBPositions S) (z : HBPoint S.d) :
    (hb_system_poly S).map (fun p => hb_position_eval S x p z) =
      hb_system (hb_pure S x) z := by
  classical
  ext r s
  cases r <;> cases s
  case inl.inl r s =>
    change hb_position_eval S x
      ((Matrix.diagonal fun o : HBRow S =>
        ((∑ j : Fin S.d, (MvPolynomial.X (Sum.inr j) -
          MvPolynomial.X (Sum.inl (o.1,j))) ^ 2) ^ (S.alpha / 2) : HBJointPoly S)) r s) z =
      Matrix.diagonal (hb_inv_weight (hb_pure S x) z) r s
    rw [Matrix.diagonal_apply,Matrix.diagonal_apply]
    split_ifs with h
    · simp [hb_position_eval,hb_param_eval,hb_inv_weight,hb_t]
    · simp [hb_position_eval,hb_param_eval]
  case inl.inr => exact hb_observation_poly_eval S x z _ _
  case inr.inl => exact hb_observation_poly_eval S x z _ _
  case inr.inr =>
    change hb_position_eval S x 0 z = 0
    simp [hb_position_eval,hb_param_eval]

noncomputable def hb_approximant_rat (S : HBSetting) (y : HBValues S) :
    HBJointPoly S × HBJointPoly S := by
  classical
  exact (∑ β : HBDegreeIndex S.d S.m,
    ((hb_system_poly S).updateCol (Sum.inr β)
      (fun o => MvPolynomial.C (hb_system_rhs S y o))).det * hb_param_monomial β.val,
    (hb_system_poly S).det)

lemma hb_approximant_rat_eval (S : HBSetting) (x : HBPositions S) (y : HBValues S) (z : HBPoint S.d) :
    hb_rat_eval (fun a : HBPositionVars S => x a.1 a.2) (hb_approximant_rat S y) z =
      hb_approximant (hb_pure S x) y z := by
  classical
  let E := MvPolynomial.eval (Sum.elim (fun a : HBPositionVars S => x a.1 a.2) z)
  have hE : (hb_system_poly S).map E = hb_system (hb_pure S x) z :=
    hb_system_poly_eval S x z
  have hdet : E (hb_system_poly S).det = (hb_system (hb_pure S x) z).det := by
    rw [RingHom.map_det]
    change ((hb_system_poly S).map E).det = _
    rw [hE]
  have hnum (β : HBDegreeIndex S.d S.m) :
      E ((hb_system_poly S).updateCol (Sum.inr β)
        (fun o => MvPolynomial.C (hb_system_rhs S y o))).det =
      ((hb_system (hb_pure S x) z).updateCol (Sum.inr β)
        (hb_system_rhs (hb_pure S x) y)).det := by
    rw [RingHom.map_det]
    change (((hb_system_poly S).updateCol _ _).map E).det = _
    rw [Matrix.map_updateCol,hE]
    have hcol : E ∘ (fun o => MvPolynomial.C (hb_system_rhs S y o)) =
        hb_system_rhs (hb_pure S x) y := by
      funext o
      exact MvPolynomial.eval_C _
    rw [hcol]
  simp only [hb_rat_eval,hb_approximant_rat,hb_param_eval,map_sum,map_mul]
  change (∑ β, E _ * E _) / E (hb_system_poly S).det = _
  simp_rw [hnum,hdet]
  unfold hb_approximant hb_fit
  rw [hb_eval_coeff_poly]
  simp only [hb_solution,Pi.smul_apply,smul_eq_mul,Matrix.cramer_apply]
  simp only [E,hb_param_monomial,map_prod,map_pow,MvPolynomial.eval_X,Sum.elim_inr]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro β _
  ring

lemma hb_approximant_rat_den (S : HBSetting) (x : HBPositions S)
    (hx : x ∈ HBAdmissiblePositions S) (y : HBValues S) (z : HBPoint S.d) :
    hb_param_eval (fun a : HBPositionVars S => x a.1 a.2) (hb_approximant_rat S y).2 z ≠ 0 := by
  classical
  change MvPolynomial.eval (Sum.elim (fun a : HBPositionVars S => x a.1 a.2) z)
    (hb_system_poly S).det ≠ 0
  rw [RingHom.map_det]
  change ((hb_system_poly S).map (MvPolynomial.eval (Sum.elim (fun a : HBPositionVars S => x a.1 a.2) z))).det ≠ 0
  rw [show (hb_system_poly S).map
      (MvPolynomial.eval (Sum.elim (fun a : HBPositionVars S => x a.1 a.2) z)) =
      hb_system (hb_pure S x) z from hb_system_poly_eval S x z]
  exact hb_system_det_ne_zero _ hx (Set.mem_univ z)

def HBPositionRational (S : HBSetting) (f : HBPositions S → ℝ) : Prop :=
  ∃ p q : MvPolynomial (HBPositionVars S) ℝ,
    ∀ x ∈ HBAdmissiblePositions S,
      MvPolynomial.eval (fun a => x a.1 a.2) q ≠ 0 ∧
      f x = MvPolynomial.eval (fun a => x a.1 a.2) p /
        MvPolynomial.eval (fun a => x a.1 a.2) q

lemma hb_position_rational_const (S : HBSetting) (b : ℝ) :
    HBPositionRational S (fun _ => b) := by
  exact ⟨MvPolynomial.C b,1,fun _ _ => by simp⟩

lemma hb_position_rational_add (S : HBSetting) {f g : HBPositions S → ℝ}
    (hf : HBPositionRational S f) (hg : HBPositionRational S g) :
    HBPositionRational S (fun x => f x + g x) := by
  obtain ⟨p,q,hpq⟩ := hf
  obtain ⟨r,s,hrs⟩ := hg
  refine ⟨p*s+r*q,q*s,fun x hx => ?_⟩
  obtain ⟨hq,hf⟩ := hpq x hx
  obtain ⟨hs,hg⟩ := hrs x hx
  simp only [map_mul,map_add]
  refine ⟨mul_ne_zero hq hs,?_⟩
  rw [hf,hg]
  field_simp
lemma hb_position_rational_mul (S : HBSetting) {f g : HBPositions S → ℝ}
    (hf : HBPositionRational S f) (hg : HBPositionRational S g) :
    HBPositionRational S (fun x => f x * g x) := by
  obtain ⟨p,q,hpq⟩ := hf
  obtain ⟨r,s,hrs⟩ := hg
  refine ⟨p*r,q*s,fun x hx => ?_⟩
  obtain ⟨hq,hf⟩ := hpq x hx
  obtain ⟨hs,hg⟩ := hrs x hx
  simp [hf,hg,map_mul,mul_ne_zero hq hs,div_mul_div_comm]

lemma hb_position_rational_sum (S : HBSetting) {ι : Type} (s : Finset ι)
    (f : ι → HBPositions S → ℝ) (hf : ∀ a ∈ s, HBPositionRational S (f a)) :
    HBPositionRational S (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb_position_rational_const S 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact hb_position_rational_add S (hf a (Finset.mem_insert_self _ _))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma hb_position_rational_derivative (S : HBSetting) (y : HBValues S) (i : Fin S.K)
    (β : HBMultiIndex S.d) :
    HBPositionRational S (fun x =>
      HBMultiDerivative β (hb_approximant (hb_pure S x) y) (x i)) := by
  let p := hb_rat_diff β (hb_approximant_rat S y)
  let k : HBPositionVars S ⊕ Fin S.d → HBPositionVars S := Sum.elim id (fun j => (i,j))
  refine ⟨MvPolynomial.rename k p.1,MvPolynomial.rename k p.2,fun x hx => ?_⟩
  let a : HBPositionVars S → ℝ := fun v => x v.1 v.2
  have h := hb_rat_diff_eval a β (hb_approximant_rat S y)
    isOpen_univ (fun z _ => hb_approximant_rat_den S x hx y z)
  have he (r : HBJointPoly S) : MvPolynomial.eval a (MvPolynomial.rename k r) =
      hb_param_eval a r (x i) := by
    rw [MvPolynomial.eval_rename]
    unfold hb_param_eval
    apply congrArg (fun v => MvPolynomial.eval v r)
    funext v
    cases v <;> rfl
  change MvPolynomial.eval a (MvPolynomial.rename k p.2) ≠ 0 ∧
    _ = MvPolynomial.eval a (MvPolynomial.rename k p.1) / MvPolynomial.eval a (MvPolynomial.rename k p.2)
  simp_rw [he]
  refine ⟨h.2 _ (Set.mem_univ _),?_⟩
  have hfun : hb_rat_eval a (hb_approximant_rat S y) =
      hb_approximant (hb_pure S x) y := funext (hb_approximant_rat_eval S x y)
  rw [← hfun]
  exact h.1 (Set.mem_univ _)

lemma hb_position_rational_error (S : HBSetting) (y : HBValues S) (i : Fin S.K)
    (q : HBPoly S.d) (c : Fin (S.n i) → ℝ) :
    HBPositionRational S (fun x =>
      HBPair q (hb_approximant (hb_pure S x) y) (x i) - ∑ s, c s * y i s) := by
  simp only [HBPair,Finsupp.sum,sub_eq_add_neg]
  exact hb_position_rational_add S (hb_position_rational_sum S q.support _ (fun β _ =>
    hb_position_rational_mul S (hb_position_rational_const S (q β))
      (hb_position_rational_derivative S y i β)))
    (hb_position_rational_const S _)

lemma hb_dichotomy (S : HBSetting) (i : Fin S.K) (q : HBPoly S.d)
    (hq : HBMember S i q) :
    (∀ x ∈ HBAdmissiblePositions S,
      ∀ y : HBValues S,
        (∃ u : HBPoint S.d → ℝ, HBIsSWIMLS (hb_pure S x) y u) ∧
        (∀ u : HBPoint S.d → ℝ, HBIsSWIMLS (hb_pure S x) y u →
          HBReproduced (hb_pure S x) y u i q)) ∨
    (∃ Z : Set (HBPositions S), HBProperAlgebraicSubset S.d S.K Z ∧
      ∀ x ∈ HBAdmissiblePositions S \ Z, HBNonzeroErrorFunctional (hb_pure S x) i q) := by
  classical
  obtain ⟨c,hc⟩ := hq
  by_cases hzero : ∀ (x : HBPositions S) (hx : x ∈ HBAdmissiblePositions S),
      hb_error_linear (hb_pure S x) hx i q c = 0
  · left
    intro x hx y
    refine ⟨⟨hb_approximant (hb_pure S x) y,hb_approximant_spec (hb_pure S x) hx y⟩,fun u hu => ?_⟩
    exact (hb_error_reproduced (hb_pure S x) hx i q c hc y u hu).mpr (by rw [hzero x hx]; rfl)
  · right
    push Not at hzero
    obtain ⟨x₀,hx₀,hne⟩ := hzero
    obtain ⟨y,hy⟩ : ∃ y : HBValues S, hb_error_linear (hb_pure S x₀) hx₀ i q c y ≠ 0 := by
      by_contra! h
      apply hne
      apply LinearMap.ext
      intro v
      exact h v
    obtain ⟨p,r,hr⟩ := hb_position_rational_error S y i q c
    let Z : Set (HBPositions S) := {x | MvPolynomial.eval (fun a : HBPositionVars S => x a.1 a.2) p = 0}
    have he (x : HBPositions S) (hx : x ∈ HBAdmissiblePositions S) :
        hb_error_linear (hb_pure S x) hx i q c y =
        MvPolynomial.eval (fun a : HBPositionVars S => x a.1 a.2) p /
          MvPolynomial.eval (fun a : HBPositionVars S => x a.1 a.2) r :=
      (hr x hx).2
    refine ⟨Z,⟨?_,⟨{p},?_⟩⟩,?_⟩
    · intro hZ
      have hz : x₀ ∈ Z := hZ.symm ▸ Set.mem_univ _
      exact hy (by rw [he x₀ hx₀,show MvPolynomial.eval (fun a : HBPositionVars S => x₀ a.1 a.2) p = 0 from hz,zero_div])
    · ext x
      simp [Z]
    · intro x hx
      refine hb_nonzero_error_of_linear (hb_pure S x) hx.1 i q c hc ?_
      intro heq
      have h := he x hx.1
      rw [heq,LinearMap.zero_apply] at h
      exact hx.2 ((div_eq_zero_iff.mp h.symm).resolve_right (hr x hx.1).1)

lemma hb_result3 : part3 := by
  intro S hS i q hq
  exact hb_dichotomy S i q hq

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


lemma hb_iterate_laplacian_add {d : ℕ} (r s : ℕ) (q : HBPoly d) :
    HBIterate HBLaplacian (r+s) q =
      HBIterate HBLaplacian r (HBIterate HBLaplacian s q) := by
  induction r with
  | zero => simp [HBIterate]
  | succ r ih =>
    rw [Nat.succ_add, HBIterate, HBIterate, ih]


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


lemma hb_member_sum (S : HBSetting) (i : Fin S.K) {ι : Type} (s : Finset ι)
    (p : ι → HBPoly S.d) (h : ∀ a ∈ s, HBMember S i (p a)) :
    HBMember S i (∑ a ∈ s, p a) := by
  classical
  have hh (a : ι) : ∃ c : Fin (S.n i) → ℝ, a ∈ s → HBCombine S i c = p a := by
    by_cases ha : a ∈ s
    · obtain ⟨c,hc⟩ := h a ha
      exact ⟨c,fun _ => hc⟩
    · exact ⟨0,fun h => False.elim (ha h)⟩
  choose c hc using hh
  refine ⟨∑ a ∈ s, c a,?_⟩
  rw [show HBCombine S i (∑ a ∈ s, c a) = ∑ a ∈ s, HBCombine S i (c a) by
    ext δ
    simp only [HBCombine,Finset.sum_apply',Finset.sum_apply,Finsupp.smul_apply,
      smul_eq_mul,Finset.sum_mul]
    rw [Finset.sum_comm]]
  exact Finset.sum_congr rfl hc

lemma hb_member_laplacian (S : HBSetting) (i : Fin S.K) (hi : HBDInvariant S i)
    (q : HBPoly S.d) (hq : HBMember S i q) : HBMember S i (HBLaplacian q) := by
  classical
  have he (j : Fin S.d) (p : HBPoly S.d) :
      hb_symbol_partial j p = HBMultiSymbolPartial (Pi.single j 1) p := by
    ext β
    rw [hb_symbol_partial_coeff,hb_multi_symbol_coeff]
    congr 1
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    have hp : (∏ l ∈ Finset.univ.erase j, (((β l + (Pi.single j 1 : HBMultiIndex S.d) l).factorial : ℝ) /
        (β l).factorial)) = 1 := by
      apply Finset.prod_eq_one
      intro l hl
      simp [Finset.ne_of_mem_erase hl, Nat.factorial_ne_zero]
    rw [hp,one_mul]
    simp [Nat.factorial_succ]
    field_simp
  rw [hb_laplacian_eq]
  apply hb_member_sum
  intro j _
  rw [he,he]
  exact hi _ (hi q hq (Pi.single j 1)) (Pi.single j 1)

lemma hb_member_power (S : HBSetting) (i : Fin S.K) (hi : HBDInvariant S i)
    (q : HBPoly S.d) (hq : HBMember S i q) (k : ℕ) :
    HBMember S i (HBPowerLaplacian S q k) := by
  unfold HBPowerLaplacian
  generalize k*S.alpha/2 = r
  induction r with
  | zero => exact hq
  | succ r ih => exact hb_member_laplacian S i hi _ ih

lemma hb_two_indices (S : HBSetting) (hK : S.K = 2) (i : Fin S.K) :
    ∃ j : Fin S.K, j ≠ i ∧ ∀ k : Fin S.K, k ≠ i → k = j := by
  let j : Fin S.K := ⟨1-i.val,by omega⟩
  refine ⟨j,?_ ,?_⟩
  · intro h
    have := congrArg Fin.val h
    change 1-i.val = i.val at this
    omega
  · intro k hk
    apply Fin.ext
    change k.val = 1-i.val
    have h : k.val ≠ i.val := fun h => hk (Fin.ext h)
    omega

lemma hb_two_data_scale (S : HBSetting) (ha : HBAssumptions S) (i j : Fin S.K)
    (_hji : j ≠ i) (hother : ∀ k : Fin S.K, k ≠ i → k = j)
    (hρ : ∀ j : Fin S.K, ∀ x ∈ S.Ω, S.rho j x = 1)
    (ho : HBOtherUnisolvent S i) (p : HBPoly S.d) :
    ∃ y' y : HBValues S,
      (∀ s, y' i s = HBObservation S i s p) ∧
      (∀ s, y i s = 0) ∧
      (∀ x ∈ S.Ω, x ≠ S.nodes j →
        hb_approximant S y x = (HBTime S i x / HBTime S j x) * hb_approximant S y' x) := by
  classical
  let a : HBRow S → ℝ := fun o => if o.1 = i then HBObservation S o.1 o.2 p else 0
  obtain ⟨w,hw⟩ := hb_other_matrix_transpose_surjective S i ho
    ((hb_obs_matrix S).transpose.mulVec a)
  let b : HBRow S → ℝ := fun o => if o.1 ≠ i then w o else 0
  have hb : (hb_obs_matrix S).transpose.mulVec b = (hb_obs_matrix S).transpose.mulVec a := by
    rw [← hw]
    ext β
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro o _
    by_cases h : o.1 ≠ i <;> simp [b,h,hb_other_matrix]
  let y' : HBValues S := fun k s => a ⟨k,s⟩
  let y : HBValues S := fun k s => b ⟨k,s⟩
  refine ⟨y',y,fun s => by simp [y',a],fun s => by simp [y,b],?_⟩
  intro x hx hxj
  let t := HBTime S i x / HBTime S j x
  let v' := hb_solution S y' x
  let v : HBSystemIndex S → ℝ := Sum.elim
    (fun o => t * v' (Sum.inl o) + (b o - a o) / HBTime S j x)
    (fun β => t * v' (Sum.inr β))
  have htj : HBTime S j x ≠ 0 := (hb_t_pos S j x hxj).ne'
  have hD (o : HBRow S) : hb_inv_weight S x o = HBTime S o.1 x := by
    simp [hb_inv_weight,hρ _ x hx,hb_t,HBTime]
  have hv' := hb_solution_eq S ha y' hx
  rw [hb_system_mulVec] at hv'
  have hnorm : (hb_obs_matrix S).transpose.mulVec (fun o => v' (Sum.inl o)) = 0 := by
    exact funext fun β => congrFun hv' (Sum.inr β)
  have hv : (hb_system S x).mulVec v = hb_system_rhs S y := by
    rw [hb_system_mulVec]
    funext o
    cases o with
    | inl o =>
      have hrow := congrFun hv' (Sum.inl o)
      change hb_inv_weight S x o * v' (Sum.inl o) +
        (hb_obs_matrix S).mulVec (fun β => v' (Sum.inr β)) o = a o at hrow
      rw [hD] at hrow
      change hb_inv_weight S x o * (t * v' (Sum.inl o) + (b o - a o) / HBTime S j x) +
        (hb_obs_matrix S).mulVec (t • fun β => v' (Sum.inr β)) o = b o
      rw [hD,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
      by_cases hi : o.1 = i
      · have hzero : b o = 0 := by simp [b,hi]
        rw [hi] at hrow ⊢
        rw [hzero]
        unfold t
        field_simp
        linear_combination HBTime S i x * hrow
      · have hzero : a o = 0 := by simp [a,hi]
        rw [hother o.1 hi,hzero] at hrow
        rw [hother o.1 hi,hzero]
        unfold t
        field_simp
        linear_combination HBTime S i x * hrow
    | inr β =>
      change (hb_obs_matrix S).transpose.mulVec (fun o => t * v' (Sum.inl o) +
        (b o - a o) / HBTime S j x) β = 0
      have he : (fun o => t * v' (Sum.inl o) + (b o - a o) / HBTime S j x) =
          t • (fun o => v' (Sum.inl o)) + (HBTime S j x)⁻¹ • (b-a) := by
        funext o
        simp [div_eq_mul_inv,mul_comm]
      rw [he,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_sub,
        hb,sub_self,hnorm,smul_zero,smul_zero,add_zero]
      rfl
  have hsol : hb_solution S y x = v := by
    apply sub_eq_zero.mp
    apply hb_system_ker S ha hx
    rw [Matrix.mulVec_sub,hb_solution_eq S ha y hx,hv,sub_self]
  unfold hb_approximant hb_fit
  rw [hsol]
  change HBEval (hb_coeff_linear (t • (fun β => v' (Sum.inr β)))) x = _
  rw [map_smul,hb_eval_smul]
  rfl

lemma hb_two_frozen_fit (S : HBSetting) (ha : HBAssumptions S) (i j : Fin S.K)
    (hji : j ≠ i) (hother : ∀ k : Fin S.K, k ≠ i → k = j)
    (y : HBValues S) {x : HBPoint S.d} (hx : x ∈ S.Ω) (hxj : x ≠ S.nodes j) :
    hb_local_fit S i y (x,0) = hb_local_fit S i y (S.nodes i,0) := by
  classical
  let p₀ := hb_local_fit S i y (S.nodes i,0)
  let p₁ := hb_local_fit S i y (x,0)
  have hxi : S.nodes i ≠ S.nodes j := fun h => hji (ha.2.2.2.1 h).symm
  have hnon (w : HBPoint S.d) (hw : w ≠ S.nodes j) (k : Fin S.K) (hk : k ≠ i) :
      w ≠ S.nodes k := by simpa [hother k hk] using hw
  have h0 := hb_local_V_node S ha i
  have h1 := hb_local_zero_mem S ha i hx (hnon x hxj)
  have hobs (a : HBLocalArg S) (h : a ∈ hb_local_V S i) (ht : a.2 = 0) (s : Fin (S.n i)) :
      HBObservation S i s (hb_local_fit S i y a) = y i s := by
    apply sub_eq_zero.mp
    simpa [hb_local_inv_weight,ht] using hb_local_solution_residual S i y h ⟨i,s⟩
  have hm0 := (hb_frozen_min S ha y i h0 (hnon _ hxi) p₁ (hb_coeff_poly_degree _) (hobs _ h1 rfl)).1
  have hm1 := (hb_frozen_min S ha y i h1 (hnon _ hxj) p₀ (hb_coeff_poly_degree _) (hobs _ h0 rfl)).2
  have hfilter : Finset.univ.filter (fun k : Fin S.K => k ≠ i) = {j} := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨hother k,fun h => h ▸ hji⟩
  have he (z : HBPoint S.d) (p : HBPoly S.d) :
      HBFrozenObjective S y i z p = (HBWeight S j z / S.rho i z) *
        ∑ s, (HBObservation S j s p-y j s)^2 := by simp [HBFrozenObjective,hfilter]
  have hpos (z : HBPoint S.d) (hz : z ∈ S.Ω) (hn : z ≠ S.nodes j) :
      0 < HBWeight S j z / S.rho i z :=
    div_pos (hb_weight_pos S ha hz j hn) ((ha.2.2.2.2.2.2.2.1 i).2 z hz)
  rw [he,he] at hm0
  apply Eq.symm
  apply hm1
  rw [he,he]
  exact mul_le_mul_of_nonneg_left
    (le_of_mul_le_mul_left hm0 (hpos _ (ha.2.2.1 i) hxi)) (hpos _ hx hxj).le


lemma hb_two_node_nonzero (S : HBSetting) (ha : HBAssumptions S) (i j : Fin S.K)
    (hji : j ≠ i) (hother : ∀ k : Fin S.K, k ≠ i → k = j)
    (hρ : ∀ j : Fin S.K, ∀ x ∈ S.Ω, S.rho j x = 1)
    (hi : HBDInvariant S i) (ho : HBOtherUnisolvent S i)
    (q : HBPoly S.d) (hq : HBMember S i q)
    (hr : HBPowerLaplacian S q 1 ≠ 0) (hr₂ : HBPowerLaplacian S q 2 = 0) :
    HBNonzeroErrorFunctional S i q := by
  classical
  let r := HBPowerLaplacian S q 1
  have hrmem : HBMember S i r := hb_member_power S i hi q hq 1
  obtain ⟨c,hc⟩ := hq
  obtain ⟨cr,hcr⟩ := hrmem
  have hdr : HBDegreeLE S.m r := by rw [← hcr]; exact hb_combine_degree S ha i cr
  obtain ⟨β,b,hb,hβ⟩ := hb_top_symbol_derivative r hr
  have hβne : r β ≠ 0 := by
    intro hzero
    have h := congrArg (fun p : HBPoly S.d => p 0) hβ
    rw [hb_multi_symbol_coeff] at h
    simp [hzero] at h
    exact hb h.symm
  let p := hb_centered_poly (S.nodes i) β
  have hdp : HBDegreeLE S.m p := fun δ hδ =>
    (hb_centered_poly_degree (S.nodes i) β δ hδ).trans (hdr β hβne)
  obtain ⟨y',y,hy',hy,he⟩ := hb_two_data_scale S ha i j hji hother hρ ho p
  let U : Set (HBPoint S.d) := S.Ω \ {S.nodes j}
  have hU : IsOpen U := ha.2.1.sdiff isClosed_singleton
  have hxi : S.nodes i ≠ S.nodes j := fun h => hji (ha.2.2.2.1 h).symm
  have hz : S.nodes i ∈ U := ⟨ha.2.2.1 i,hxi⟩
  let T := HBTime S i
  let w : HBPoint S.d → ℝ := fun x => (HBTime S j x)⁻¹
  have hw (n : ℕ) : ContDiffOn ℝ n w U :=
    (hb_t_smooth S j n).contDiffOn.inv (fun x (hx : x ∈ U) => (hb_t_pos S j x hx.2).ne')
  have hwz : w (S.nodes i) ≠ 0 := inv_ne_zero (hb_t_pos S j _ hxi).ne'
  let u' := hb_approximant S y'
  let u := hb_approximant S y
  let f : HBLocalArg S → ℝ := fun a => HBEval (hb_local_fit S i y' a) a.1
  have hf (n : ℕ) : ContDiffOn ℝ n f (hb_local_V S i) := by
    unfold f hb_local_fit
    simp_rw [hb_eval_coeff_poly]
    apply ContDiffOn.sum
    intro δ _
    apply (hb_local_solution_smooth S ha i y' (Sum.inr δ) n).mul
    exact (contDiff_prod fun l _ => ((contDiff_apply ℝ (fun _ : Fin S.d => ℝ) l).comp contDiff_fst).pow _).contDiffOn
  have hgraph (x : HBPoint S.d) (hx : x ∈ U) :
      (x,T x) ∈ hb_local_V S i ∧ (x,0) ∈ hb_local_V S i := by
    refine ⟨⟨hx.1,?_⟩,hb_local_zero_mem S ha i hx.1 (fun k hk => ?_)⟩
    · rw [hb_local_system_diag]
      exact hb_system_det_ne_zero S ha hx.1
    · rw [hother k hk]
      exact hx.2
  obtain ⟨g,hg,hg_eq⟩ := hb_smooth_divided_difference hU (hb_local_V_open S ha i) hz
    (hb_t_smooth S i) (hb_time_node S ha i) (fun x _ hx => (hb_t_pos S i x hx).ne') hgraph f hf
  let p₀ := hb_local_fit S i y' (S.nodes i,0)
  have hdp₀ : HBDegreeLE S.m p₀ := hb_coeff_poly_degree _
  have hpobs (s : Fin (S.n i)) : HBObservation S i s p₀ = HBObservation S i s p := by
    rw [← hy' s]
    apply sub_eq_zero.mp
    simpa [p₀,hb_local_inv_weight] using
      hb_local_solution_residual S i y' (hb_local_V_node S ha i) ⟨i,s⟩
  have hrepr : Set.EqOn u' (fun x => HBEval p₀ x + T x * g x) U := by
    intro x hx
    have hh := hg_eq x hx
    change HBEval (hb_local_fit S i y' (x,T x)) x - HBEval (hb_local_fit S i y' (x,0)) x = _ at hh
    rw [hb_local_fit_diag,hb_two_frozen_fit S ha i j hji hother y' hx.1 hx.2] at hh
    exact sub_eq_iff_eq_add'.mp hh
  have hscale : Set.EqOn u (fun x => T x * (w x * u' x)) U := by
    intro x hx
    exact (he x hx.1 hx.2).trans (by simp [T,w,u',div_eq_mul_inv,mul_assoc])
  have hsu' (n : ℕ) : ContDiffOn ℝ n u' U :=
    (hb_approximant_smooth S ha y' n).mono Set.sdiff_subset
  have hfirst : HBPair q u (S.nodes i) =
      HBPair r (fun x => w x * u' x) (S.nodes i) := by
    rw [hb_pair_congr hU q hscale hz]
    simpa [T,r,HBTime,HBPowerLaplacian] using
      hb_pair_radial_iterate hU (S.alpha/2) q _ (fun n => (hw n).mul (hsu' n)) _ hz
  have hsplit : Set.EqOn (fun x => w x * u' x)
      (fun x => w x * HBEval p₀ x + T x * (w x * g x)) U := by
    intro x hx
    dsimp only
    rw [hrepr hx]
    ring
  have hkill : HBIterate HBLaplacian (S.alpha/2) r = 0 := by
    rw [← hb_power_succ S ha q 1]
    exact hr₂
  have hsecond : HBPair r (fun x => w x * u' x) (S.nodes i) =
      HBPair r (fun x => w x * HBEval p₀ x) (S.nodes i) := by
    rw [hb_pair_congr hU r hsplit hz,
      hb_pair_add hU _ _ (fun n => (hw n).mul (hb_eval_smooth p₀ n).contDiffOn)
        (fun n => (show ContDiffOn ℝ n T U from (hb_t_smooth S i n).contDiffOn).mul
          ((hw n).mul (hg n))) r hz]
    change _ + HBPair r (fun x => (∑ l : Fin S.d, (x l - S.nodes i l)^2)^(S.alpha/2) *
      (w x * g x)) (S.nodes i) = _
    rw [hb_pair_radial_iterate hU _ r _ (fun n => (hw n).mul (hg n)) _ hz,hkill,hb_pair_zero,add_zero]
  have hN : HBNull S i (p₀-p) := by
    refine ⟨hb_degree_sub hdp₀ hdp,fun s => ?_⟩
    rw [← hb_observation_linear_apply,map_sub,hb_observation_linear_apply,
      hb_observation_linear_apply,hpobs,sub_self]
  have hscaledN (x : HBPoint S.d) (hx : x ∈ U) : HBNull S i (w x • (p₀-p)) := by
    refine ⟨hb_degree_smul hN.1 _,fun s => ?_⟩
    rw [← hb_observation_linear_apply,map_smul,hb_observation_linear_apply,hN.2,smul_zero]
  have hsm : HBSmoothPolynomialMap U (fun x => w x • (p₀-p)) := by
    intro δ n
    exact (hw n).mul contDiffOn_const
  have hnull := hb_middle_null S i hU hz hsm hscaledN r (hi r ⟨cr,hcr⟩)
  have hrew : (fun x => w x * HBEval p₀ x) =
      fun x => w x * HBEval p x + HBEval (w x • (p₀-p)) x := by
    funext x
    rw [hb_eval_smul,show HBEval (p₀-p) x = HBEval p₀ x - HBEval p x by
      simp only [← hb_eval_linear_combination,map_sub]]
    ring
  have hthird : HBPair r (fun x => w x * HBEval p₀ x) (S.nodes i) =
      HBPair r (fun x => w x * HBEval p x) (S.nodes i) := by
    rw [hrew,hb_pair_add hU _ _ (fun n => (hw n).mul (hb_eval_smooth p n).contDiffOn)
      (hb_diagonal_smooth hsm (fun x hx => (hscaledN x hx).1)) r hz,hnull,add_zero]
  have hfinal : HBPair r (fun x => w x * HBEval p x) (S.nodes i) = b * w (S.nodes i) := by
    simp_rw [p,hb_centered_poly_eval,mul_comm (w _)]
    rw [hb_pair_centered_mul hU r β w hw _ hz,hβ,hb_pair_constant]
  apply hb_nonzero_error_of_linear S ha i q c hc
  intro hzero
  have hval := congrArg (fun L : HBValues S →ₗ[ℝ] ℝ => L y) hzero
  change HBPair q u (S.nodes i) - ∑ s, c s * y i s = 0 at hval
  simp_rw [hy,mul_zero,Finset.sum_const_zero,sub_zero,hfirst,hsecond,hthird,hfinal] at hval
  exact (mul_ne_zero hb hwz) hval

lemma hb_result4 : part4 := by
  intro S ha hK hρ i hi ho q hq hr hr₂
  obtain ⟨j,hji,hother⟩ := hb_two_indices S hK i
  have hz : HBPowerLaplacian S q 2 = 0 := by
    rcases hr₂ with h | h
    · exact h
    · by_contra hn
      have hh := hb_power_degree S ha q 2 hn
      omega
  exact hb_two_node_nonzero S ha i j hji hother hρ hi ho q hq hr hz


theorem theorem_4_13_error_representation_in_frozen_form : _root_.part1 :=
  by
    exact hb_result1


theorem theorem_4_14_frozen_minimizer : _root_.part2 :=
  by
    exact hb_result2


theorem proposition_4_18_algebraic_dichotomy_in_node_positions : _root_.part3 :=
  by
    exact hb_result3


theorem proposition_4_19_two_node_obstruction_to_exact_reproduction : _root_.part4 :=
  by
    exact hb_result4

