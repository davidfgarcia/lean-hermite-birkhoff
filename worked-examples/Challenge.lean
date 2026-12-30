module

public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true

open scoped BigOperators

/-- For a natural number $d$, this is the space $\mathbb{R}^d$ of real $d$-tuples. -/
abbrev HBPoint (d : ℕ) := Fin d → ℝ

/-- For a natural number $d$, this is the set $\mathbb{N}^d$ of $d$-tuples of natural numbers, with $0$
included in $\mathbb{N}$. -/
abbrev HBMultiIndex (d : ℕ) := Fin d → ℕ

/-- This is the space of finitely supported functions from $\mathbb{N}^d$ to $\mathbb{R}$. Such a
function is read as a real polynomial in $d$ variables, its value at $\beta$ being the coefficient
of $X^\beta$. -/
abbrev HBPoly (d : ℕ) := HBMultiIndex d →₀ ℝ

/-- For a map $f:A\to A$ and a natural number $n$, this is the $n$-fold iterate $f^n$ applied to a point
of $A$. For $n=0$ it is the identity. -/
def HBIterate {A : Type} (f : A → A) : ℕ → A → A
  | 0, a => a
  | n + 1, a => f (HBIterate f n a)

/-- This is the order $|\beta|=\sum_j\beta_j$ of an exponent $\beta\in\mathbb{N}^d$. -/
def HBOrder {d : ℕ} (β : HBMultiIndex d) : ℕ :=
  ∑ j : Fin d, β j

/-- This says that every exponent $\beta$ with nonzero coefficient in $p$ satisfies
$|\beta|=\sum_j\beta_j\le k$, so $p$ has total degree at most $k$. The zero polynomial satisfies it
for every $k$. -/
def HBDegreeLE {d : ℕ} (k : ℕ) (p : HBPoly d) : Prop :=
  ∀ β, p β ≠ 0 → HBOrder β ≤ k

/-- This is the value of the polynomial $p$ at the point $x$, namely $\sum_\beta
p_\beta\prod_jx_j^{\beta_j}$, with $x_j^0=1$ also when $x_j=0$. -/
noncomputable def HBEval {d : ℕ} (p : HBPoly d) (x : HBPoint d) : ℝ :=
  p.sum (fun β a => a * ∏ j : Fin d, x j ^ β j)

/-- This is the partial derivative of $g$ in the $j$-th coordinate, defined as the derivative at $t=0$
of $t\mapsto g(x+te_j)$. It is $0$ if that derivative does not exist. -/
noncomputable def HBPartial {d : ℕ} (j : Fin d) (g : HBPoint d → ℝ) : HBPoint d → ℝ :=
  fun x => deriv (fun t : ℝ => g (fun l => x l + if l = j then t else 0)) 0

/-- This is the iterated partial derivative $\partial^\beta g$, obtained by differentiating $\beta_1$
times in the first coordinate, then $\beta_2$ times in the second, and so on. Each one-variable
derivative that does not exist is given the value $0$. -/
noncomputable def HBMultiDerivative {d : ℕ} (β : HBMultiIndex d) (g : HBPoint d → ℝ) : HBPoint d → ℝ :=
  (List.ofFn (fun j : Fin d => j)).foldl
    (fun h j => HBIterate (HBPartial j) (β j) h) g

/-- For a polynomial $q$, a function $g:\mathbb{R}^d\to\mathbb{R}$ and a point $x$, this is
$q(\partial)g(x)=\sum_\beta q_\beta\,\partial^\beta g(x)$. The derivatives are iterated partial
derivatives, with value $0$ wherever a one-variable derivative does not exist. -/
noncomputable def HBPair {d : ℕ} (q : HBPoly d) (g : HBPoint d → ℝ) (x : HBPoint d) : ℝ :=
  q.sum (fun β a => a * HBMultiDerivative β g x)

/-- This is the formal second derivative in the $j$-th variable of the single term $aX^\beta$. It is
$a\,\beta_j(\beta_j-1)X^{\beta-2e_j}$ if $\beta_j\ge 2$ and $0$ otherwise, so the natural-number
subtractions are never cut off at zero. -/
noncomputable def HBSecondSymbolPartial {d : ℕ} (j : Fin d) (β : HBMultiIndex d) (a : ℝ) : HBPoly d := by
  classical
  exact if 2 ≤ β j then
    Finsupp.single (fun l : Fin d => if l = j then β l - 2 else β l)
      (a * (β j : ℝ) * ((β j - 1 : ℕ) : ℝ))
    else 0

/-- This is the formal Laplacian of a polynomial,
$\sum_\beta\sum_jq_\beta\,\beta_j(\beta_j-1)X^{\beta-2e_j}$, where $e_j$ is the $j$-th unit
exponent. Terms with $\beta_j<2$ contribute $0$. -/
noncomputable def HBLaplacian {d : ℕ} (q : HBPoly d) : HBPoly d := by
  classical
  exact ∑ β ∈ q.support, ∑ j : Fin d, HBSecondSymbolPartial j β (q β)

/-- This is a record of data with no conditions imposed: a dimension $d$, a degree bound $m$, a number
$K$ of nodes, a number $n_i$ of symbols at each node, a set $\Omega\subseteq\mathbb{R}^d$, the nodes
in $\mathbb{R}^d$, the symbols (polynomials in $d$ variables) at each node, a natural number
$\alpha$, and a function $\rho_i:\mathbb{R}^d\to\mathbb{R}$ for each node. -/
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

/-- For a setting, this is the space of data $y$: one real number $y_{i,s}$ for each node $i$ and each
symbol index $s$ at that node. -/
abbrev HBValues (S : HBSetting) := (i : Fin S.K) → Fin (S.n i) → ℝ

/-- This is the number obtained by applying the $s$-th symbol at node $i$, as a constant-coefficient
differential operator, to the function defined by the polynomial $p$, and evaluating at node $i$. -/
noncomputable def HBObservation (S : HBSetting) (i : Fin S.K) (s : Fin (S.n i)) (p : HBPoly S.d) : ℝ :=
  HBPair (S.symbols i s) (HBEval p) (S.nodes i)

/-- This is the linear combination $\sum_sc_s\sigma_{i,s}$ of the symbols $\sigma_{i,s}$ at node $i$
with real coefficients $c_s$. -/
noncomputable def HBCombine (S : HBSetting) (i : Fin S.K) (c : Fin (S.n i) → ℝ) : HBPoly S.d :=
  ∑ s : Fin (S.n i), c s • S.symbols i s

/-- This says that the polynomial $q$ is a real linear combination of the symbols at node $i$. -/
def HBMember (S : HBSetting) (i : Fin S.K) (q : HBPoly S.d) : Prop :=
  ∃ c : Fin (S.n i) → ℝ, HBCombine S i c = q

/-- This is the conjunction of these conditions on a setting: $d\ge 1$; $\Omega$ is open; the nodes lie
in $\Omega$ and are pairwise distinct; all symbols have degree at most $m$; $\alpha$ is positive and
even; and each $\rho_i$ is $C^r$ on $\Omega$ for every natural $r$ and positive on $\Omega$. It also
requires that the symbols at each node be linearly independent and that the only polynomial of
degree at most $m$ with all observations equal to zero be $0$. -/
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

/-- This says that a polynomial of degree at most $m$ whose observations vanish at every node other than
node $i$ must be $0$. -/
def HBOtherUnisolvent (S : HBSetting) (i : Fin S.K) : Prop :=
  ∀ p : HBPoly S.d, HBDegreeLE S.m p →
    (∀ j : Fin S.K, j ≠ i → ∀ s : Fin (S.n j), HBObservation S j s p = 0) → p = 0

/-- This is the weight $w_i(x)=\rho_i(x)/\left(|x-z_i|^2\right)^{\alpha/2}$, where $z_i$ is node $i$ and
$\alpha/2$ is computed in $\mathbb{N}$, so it is rounded down when $\alpha$ is odd. At $x=z_i$ the
value is $0$ if $\alpha\ge 2$, by the convention that division by zero gives $0$. -/
noncomputable def HBWeight (S : HBSetting) (i : Fin S.K) (x : HBPoint S.d) : ℝ :=
  S.rho i x / ((∑ j : Fin S.d, (x j - S.nodes i j) ^ 2) ^ (S.alpha / 2))

/-- This is the weighted least-squares sum $\sum_iw_i(x)\sum_s\left(L_{i,s}(p)-y_{i,s}\right)^2$, where
$L_{i,s}(p)$ is the observation `HBObservation` and $w_i$ is the weight `HBWeight`. -/
noncomputable def HBObjective (S : HBSetting) (y : HBValues S) (x : HBPoint S.d) (p : HBPoly S.d) : ℝ :=
  ∑ i : Fin S.K, HBWeight S i x *
    (∑ s : Fin (S.n i), (HBObservation S i s p - y i s) ^ 2)

/-- This says that $u$ is $C^r$ on $\Omega$ for every natural $r$ and that, at each $x\in\Omega$ that is
not a node, $u(x)=p(x)$ for some polynomial $p$ of degree at most $m$ that minimizes the weighted
objective at $x$ among all polynomials of degree at most $m$. No value is prescribed directly at the
nodes or outside $\Omega$. -/
def HBIsSWIMLS (S : HBSetting) (y : HBValues S) (u : HBPoint S.d → ℝ) : Prop :=
  (∀ r : ℕ, ContDiffOn ℝ r u S.Ω) ∧
  (∀ x ∈ S.Ω, (∀ j : Fin S.K, x ≠ S.nodes j) →
    ∃ p : HBPoly S.d, HBDegreeLE S.m p ∧
      (∀ v : HBPoly S.d, HBDegreeLE S.m v →
        HBObjective S y x p ≤ HBObjective S y x v) ∧
      u x = HBEval p x)

/-- This says that $q$ is a linear combination of the symbols at node $i$ and that, for every
coefficient vector $c$ whose combination of these symbols is $q$, the value of $q(\partial)u$ at
node $i$ equals $\sum_sc_sy_{i,s}$. -/
def HBReproduced (S : HBSetting) (y : HBValues S) (u : HBPoint S.d → ℝ) (i : Fin S.K) (q : HBPoly S.d) : Prop :=
  HBMember S i q ∧
  (∀ c : Fin (S.n i) → ℝ, HBCombine S i c = q →
    HBPair q u (S.nodes i) = ∑ s : Fin (S.n i), c s * y i s)

/-- This is the formal derivative $\partial^\gamma q=\sum_\beta
q_\beta\prod_j\frac{\beta_j!}{(\beta_j-\gamma_j)!}X^{\beta-\gamma}$. The sum runs over those $\beta$
with $\gamma_j\le\beta_j$ for all $j$, so the natural-number subtractions are never cut off at zero. -/
noncomputable def HBMultiSymbolPartial {d : ℕ} (γ : HBMultiIndex d) (q : HBPoly d) : HBPoly d := by
  classical
  exact q.sum (fun β a => if ∀ j : Fin d, γ j ≤ β j then
    Finsupp.single (fun j => β j - γ j)
      (a * ∏ j : Fin d, ((β j).factorial : ℝ) / (((β j - γ j).factorial : ℕ) : ℝ))
    else 0)

/-- This says that, for every exponent $\gamma\in\mathbb{N}^d$, the formal derivative $\partial^\gamma
q$ is a linear combination of the symbols at node $i$. The case $\gamma=0$ includes $q$ itself. -/
noncomputable def HBDerivativeClosed (S : HBSetting) (i : Fin S.K) (q : HBPoly S.d) : Prop :=
  ∀ γ : HBMultiIndex S.d, HBMember S i (HBMultiSymbolPartial γ q)

/-- This says that the span of the symbols at node $i$ contains every formal partial derivative, of
every order, of each of its elements. -/
def HBDInvariant (S : HBSetting) (i : Fin S.K) : Prop :=
  ∀ q : HBPoly S.d, HBMember S i q → HBDerivativeClosed S i q

/-- This says that $p$ has degree at most $m$ and that all of its observations at node $i$ are zero. -/
def HBNull (S : HBSetting) (i : Fin S.K) (p : HBPoly S.d) : Prop :=
  HBDegreeLE S.m p ∧ ∀ s : Fin (S.n i), HBObservation S i s p = 0

/-- This says that $p$ has degree at most $m$ and that its objective at $x$ is at most that of every
polynomial of degree at most $m$. -/
def HBIsMinimizer (S : HBSetting) (y : HBValues S) (x : HBPoint S.d) (p : HBPoly S.d) : Prop :=
  HBDegreeLE S.m p ∧
  ∀ v : HBPoly S.d, HBDegreeLE S.m v → HBObjective S y x p ≤ HBObjective S y x v

/-- This is the monomial $X^\beta$ with coefficient $1$. -/
noncomputable def HBMonomial {d : ℕ} (β : HBMultiIndex d) : HBPoly d := by
  classical
  exact Finsupp.single β 1

/-- This is the constant polynomial $1$ in $d$ variables. -/
noncomputable def HBOne (d : ℕ) : HBPoly d :=
  HBMonomial (fun _ : Fin d => 0)

/-- This is the $j$-th unit exponent $e_j$, with entry $1$ in position $j$ and $0$ elsewhere. -/
def HBUnitIndex {d : ℕ} (j : Fin d) : HBMultiIndex d :=
  fun l => if l = j then 1 else 0

/-- This is the polynomial $|X|^2=\sum_{j=1}^dX_j^2$. For $d=0$ it is $0$. -/
noncomputable def HBRadialSquare (d : ℕ) : HBPoly d :=
  ∑ j : Fin d, HBMonomial (fun l => 2 * HBUnitIndex j l)

/-- These are the data obtained from a polynomial $p$ by taking all its observations at all nodes. -/
noncomputable def HBPolynomialData (S : HBSetting) (p : HBPoly S.d) : HBValues S :=
  fun i s => HBObservation S i s p

/-- This says that, for the data $y$, at every point of $\Omega$ that is not a node there is exactly one
polynomial of degree at most $m$ minimizing the weighted objective. -/
def HBUniqueFits (S : HBSetting) (y : HBValues S) : Prop :=
  ∀ x ∈ S.Ω, (∀ i : Fin S.K, x ≠ S.nodes i) →
    ∃! p : HBPoly S.d, HBIsMinimizer S y x p

/-- This says that there is a function $u$ satisfying the fit condition `HBIsSWIMLS` for the data $y$,
and that every function satisfying it agrees with $u$ on $\Omega$. Nothing is claimed about
agreement outside $\Omega$. -/
def HBSWIMLSExistsUniqueOn (S : HBSetting) (y : HBValues S) : Prop :=
  ∃ u : HBPoint S.d → ℝ, HBIsSWIMLS S y u ∧
    ∀ v : HBPoint S.d → ℝ, HBIsSWIMLS S y v → Set.EqOn u v S.Ω

/-- This regards a real number $x$ as a point of $\mathbb{R}^1$. -/
def HB1Point (x : ℝ) : HBPoint 1 := fun _ => x

/-- This is the monomial $X^j$ in one variable. -/
noncomputable def HB1Monomial (j : ℕ) : HBPoly 1 :=
  HBMonomial (fun _ => j)

/-- This is the one-variable polynomial $X^j/j!$. -/
noncomputable def HB1Jet (j : ℕ) : HBPoly 1 :=
  (1 / (j.factorial : ℝ)) • HB1Monomial j

/-- For $j\in\{0,\dots,4\}$, this is the one-variable polynomial
$\Lambda_j=\sum_{k=0}^{4-j}\frac{(-1)^k}{j!\,k!}X^{j+k}$. -/
noncomputable def HB1ShiftedJet (j : Fin 5) : HBPoly 1 :=
  ∑ k ∈ Finset.range (5 - j.val),
    (((-1 : ℝ) ^ k) / ((j.val.factorial : ℝ) * (k.factorial : ℝ))) • HB1Monomial (j.val + k)

/-- This is a family of five one-variable polynomials built from the polynomials $\Lambda_j$ of
`HB1ShiftedJet`. If the flag is true it is $\Lambda_0,\dots,\Lambda_4$; if the flag is false it is,
in order, $\Lambda_0+\Lambda_1$, $\Lambda_0+\Lambda_1+\Lambda_2$, $\Lambda_0$, $\Lambda_3$,
$\Lambda_4$. -/
noncomputable def HB1OtherTuple (plain : Bool) (s : Fin 5) : HBPoly 1 :=
  if plain then HB1ShiftedJet s else
    if s.val = 0 then HB1ShiftedJet 0 + HB1ShiftedJet 1 else
    if s.val = 1 then HB1ShiftedJet 0 + HB1ShiftedJet 1 + HB1ShiftedJet 2 else
    if s.val = 2 then HB1ShiftedJet 0 else HB1ShiftedJet s

/-- This is the one-dimensional setting with degree bound $4$, nodes $0$ and $a$, five symbols at each
node, $\alpha=2$ and $\rho_i=1$. The symbols at $0$ are $X^s/s!$ for $s=0,\dots,4$, and those at $a$
are the family `HB1OtherTuple` selected by the flag. -/
noncomputable abbrev HB1Setting (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool) : HBSetting where
  d := 1
  m := 4
  K := 2
  n := fun _ => 5
  Ω := Ω
  nodes := fun i => if i = 0 then HB1Point 0 else HB1Point a
  symbols := fun i s => if i = 0 then HB1Jet s.val else HB1OtherTuple plain s
  alpha := 2
  rho := fun _ _ => 1

/-- These are data for the one-dimensional setting that are $0$ at the node $0$ and equal the
observations of the polynomial $h$ at the node $a$. -/
noncomputable def HB1ZeroCentralData (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool) (h : HBPoly 1) : HBValues (HB1Setting Ω a plain) :=
  fun i s => if i = (0 : Fin 2) then 0 else HBObservation (HB1Setting Ω a plain) i s h

/-- For $j,k\in\{0,\dots,4\}$, this is $G_{jk}=\sum_{s=0}^4L_s(X^j)L_s(X^k)$, where $L_s$ is the $s$-th
observation at the node $a$ in the one-dimensional setting. -/
noncomputable def HB1Gram (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool) (j k : Fin 5) : ℝ :=
  ∑ s : Fin 5, HBObservation (HB1Setting Ω a plain) (1 : Fin 2) s (HB1Monomial j.val) *
    HBObservation (HB1Setting Ω a plain) (1 : Fin 2) s (HB1Monomial k.val)

/-- This is the matrix-vector product $(Gv)_j=\sum_{k=0}^4G_{jk}v_k$, where $G$ is the matrix `HB1Gram`. -/
noncomputable def HB1GramAction (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool) (v : Fin 5 → ℝ) (j : Fin 5) : ℝ :=
  ∑ k : Fin 5, HB1Gram Ω a plain j k * v k

/-- This is the vector of the coefficients of $X^0,\dots,X^4$ in a one-variable polynomial. Coefficients
of higher powers are ignored. -/
noncomputable def HB1Coefficients (p : HBPoly 1) : Fin 5 → ℝ :=
  fun j => p (fun _ => j.val)

/-- This is the real function $a\mapsto\frac{-24(a-1)(9a^7-15a^6+10a^5-8a^4+13a^3-5a^2+2a-2)}{a^4}$,
which takes the value $0$ at $a=0$ by the convention that division by zero gives $0$. -/
noncomputable def HB1ErrorFormula (a : ℝ) : ℝ :=
  -24 * (a - 1) * (9 * a^7 - 15 * a^6 + 10 * a^5 - 8 * a^4 + 13 * a^3 - 5 * a^2 + 2 * a - 2) / a^4

/-- For $a=1$, the mixed symbols at node $1$, and data that are $0$ at node $0$ and the observations of
$h$ at node $1$, let $G$ be the matrix of `HB1Gram`, $h_\bullet$ the vector of coefficients of $h$
up to degree $4$, and $g=Gh_\bullet$. The property says that every minimizer $p$ at
$x\in\Omega\setminus\{0,1\}$ satisfies $p_j+\frac{x^2}{(x-1)^2}(Gp)_j=\frac{x^2}{(x-1)^2}g_j$ for
$j=0,\dots,4$, and that $g_2+2g_1+3g_0-(Gg)_0=0$. It also says that there are $C\ge 0$ and
$0<\delta<1$ such that $|x|<\delta$ implies $x\in\Omega$ and, for $0<|x|<\delta$, both
$\frac{x^2}{(x-1)^2}-x^2(1+2x+3x^2)$ and $p_j-\left(x^2(1+2x+3x^2)g_j-x^4(Gg)_j\right)$ have
absolute value at most $C|x|^5$, for every minimizer $p$ at $x$ and every $j$. -/
noncomputable def HB1CancellationExpansion (Ω : Set (HBPoint 1)) (h : HBPoly 1) : Prop :=
  let S := HB1Setting Ω 1 false
  let y := HB1ZeroCentralData Ω 1 false h
  let g := HB1GramAction Ω 1 false (HB1Coefficients h)
  let Bg := HB1GramAction Ω 1 false g
  (∀ x : ℝ, HB1Point x ∈ Ω → x ≠ 0 → x ≠ 1 →
    ∀ p : HBPoly 1, HBIsMinimizer S y (HB1Point x) p →
      ∀ j : Fin 5,
        HB1Coefficients p j + (x^2 / (x - 1)^2) * HB1GramAction Ω 1 false (HB1Coefficients p) j =
          (x^2 / (x - 1)^2) * g j) ∧
  (∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ δ < 1 ∧
    (∀ x : ℝ, |x| < δ → HB1Point x ∈ Ω) ∧
    ∀ x : ℝ, 0 < |x| → |x| < δ →
      |x^2 / (x - 1)^2 - x^2 * (1 + 2*x + 3*x^2)| ≤ C * |x|^5 ∧
      (∀ p : HBPoly 1, HBIsMinimizer S y (HB1Point x) p →
        ∀ j : Fin 5,
          |HB1Coefficients p j - (x^2 * (1 + 2*x + 3*x^2) * g j - x^4 * Bg j)| ≤ C * |x|^5)) ∧
  g 2 + 2 * g 1 + 3 * g 0 - Bg 0 = 0

/-- For a given choice of the flag, this is the set of reals $a\neq 0$ such that, for every open
$\Omega\subseteq\mathbb{R}$ containing $0$ and $a$, all data $y$ and every function $u$ satisfying
the fit condition for $y$ in the one-dimensional setting, the polynomial $X^4$ is reproduced by $u$
at the node $0$ in the sense of `HBReproduced`. -/
def HB1Exceptional (plain : Bool) : Set ℝ :=
  {a | a ≠ 0 ∧
    ∀ (Ω : Set (HBPoint 1)), IsOpen Ω → HB1Point 0 ∈ Ω → HB1Point a ∈ Ω →
      ∀ (y : HBValues (HB1Setting Ω a plain)) (u : HBPoint 1 → ℝ),
        HBIsSWIMLS (HB1Setting Ω a plain) y u →
        HBReproduced (HB1Setting Ω a plain) y u 0 (HB1Monomial 4)}

/-- This is the set of $6$-tuples with entries in $\{0,\dots,6\}$ whose sum is at most $6$. It
corresponds to the exponents $\beta\in\mathbb{N}^6$ with $|\beta|\le 6$. -/
abbrev HB6Index := {β : Fin 6 → Fin 7 // ∑ j : Fin 6, (β j).val ≤ 6}

/-- This regards an element of the index set `HB6Index` as an exponent in $\mathbb{N}^6$. -/
def HB6Exponent (β : HB6Index) : HBMultiIndex 6 :=
  fun j => (β.val j).val

/-- This assigns to an exponent $\beta\in\mathbb{N}^6$ a polynomial in six variables: $1-\frac23|X|^2$
if $|\beta|=0$, $X^\beta-\frac{11}{12}X^\beta|X|^2$ if $|\beta|=1$, and $X^\beta$ otherwise, where
$|X|^2=\sum_jX_j^2$. -/
noncomputable def HB6Phi (β : HBMultiIndex 6) : HBPoly 6 :=
  if HBOrder β = 0 then
    HBOne 6 - (2 / 3 : ℝ) • HBRadialSquare 6
  else if HBOrder β = 1 then
    HBMonomial β - (11 / 12 : ℝ) •
      (∑ j : Fin 6, HBMonomial (fun l => β l + 2 * HBUnitIndex j l))
  else HBMonomial β

/-- Given a bijection $e$ from $\{0,\dots,923\}$ to the exponents of order at most $6$ in six variables,
this is the polynomial $b_s=\varphi_{e(s)}$, where $\varphi_\beta$ is the polynomial `HB6Phi`. -/
noncomputable def HB6Basis (e : Fin 924 ≃ HB6Index) (s : Fin 924) : HBPoly 6 :=
  HB6Phi (HB6Exponent (e s))

/-- This is the polynomial $\sum_{i,j,k=1}^6X_i^2X_j^2X_k^2$ in six variables, that is, $(|X|^2)^3$. -/
noncomputable def HB6RadialSymbol : HBPoly 6 :=
  ∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6,
    HBMonomial (fun l => 2 * HBUnitIndex i l + 2 * HBUnitIndex j l + 2 * HBUnitIndex k l)

/-- This says that the $924$ polynomials $q_s$ all have degree at most $6$ and satisfy
$q_s(\partial)b_r(0)=1$ if $s=r$ and $0$ otherwise, where $b_r$ are the polynomials `HB6Basis`. -/
def HB6DualTuple (e : Fin 924 ≃ HB6Index) (qs : Fin 924 → HBPoly 6) : Prop :=
  (∀ s : Fin 924, HBDegreeLE 6 (qs s)) ∧
  (∀ s r : Fin 924, HBPair (qs s) (HBEval (HB6Basis e r)) 0 = if s = r then 1 else 0)

/-- This says that the $924$ polynomials $b_s$ have degree at most $6$, are linearly independent, and
that each polynomial of degree at most $6$ is $\sum_sc_sb_s$ for exactly one real coefficient vector
$c$. -/
def HB6BasisProperties (e : Fin 924 ≃ HB6Index) : Prop :=
  (∀ s : Fin 924, HBDegreeLE 6 (HB6Basis e s)) ∧
  LinearIndependent ℝ (HB6Basis e) ∧
  (∀ p : HBPoly 6, HBDegreeLE 6 p →
    ∃! c : Fin 924 → ℝ, p = ∑ s : Fin 924, c s • HB6Basis e s)

/-- This is the number of symbols at each node of the six-dimensional setting: $924$ at node $0$ and $1$
at every other node. -/
abbrev HB6Count {N : ℕ} (i : Fin (N + 1)) : ℕ :=
  if i.val = 0 then 924 else 1

/-- This is the assignment of symbols in the six-dimensional setting: at node $0$ the $s$-th symbol is
the given polynomial $q_s$, and at every other node the only symbol is the constant polynomial $1$. -/
noncomputable def HB6Symbols {N : ℕ} (qs : Fin 924 → HBPoly 6)
    (i : Fin (N + 1)) (s : Fin (HB6Count i)) : HBPoly 6 :=
  if h : i.val = 0 then
    qs ⟨s.val, by simpa [HB6Count, h] using s.isLt⟩
  else HBOne 6

/-- This is the six-dimensional setting with degree bound $6$, $\alpha=4$, $\rho_i=1$, and $N+1$ nodes:
the origin followed by $a_1,\dots,a_N$. The origin carries the $924$ given symbols $q_s$, and each
$a_j$ carries the single symbol $1$. -/
noncomputable abbrev HB6Setting {N : ℕ} (Ω : Set (HBPoint 6)) (a : Fin N → HBPoint 6) (qs : Fin 924 → HBPoly 6) : HBSetting where
  d := 6
  m := 6
  K := N + 1
  n := HB6Count
  Ω := Ω
  nodes := Fin.cases (0 : HBPoint 6) a
  symbols := HB6Symbols qs
  alpha := 4
  rho := fun _ _ => 1

/-- This says that one can choose $924$ distinct indices $f(0),\dots,f(923)$ in the family $a$ such that
the determinant of the matrix with entries $b_s(a_{f(r)})$ is nonzero. It is false when $N<924$. -/
noncomputable def HB6GeneralPosition {N : ℕ} (e : Fin 924 ≃ HB6Index) (a : Fin N → HBPoint 6) : Prop :=
  ∃ f : Fin 924 ↪ Fin N,
    Matrix.det (fun r s : Fin 924 => HBEval (HB6Basis e s) (a (f r))) ≠ 0

/-- This is $K(x,a)=\sum_{s=0}^{923}b_s(x)b_s(a)$ for $x,a\in\mathbb{R}^6$, where $b_s$ are the
polynomials `HB6Basis`. -/
noncomputable def HB6Kernel (e : Fin 924 ≃ HB6Index) (x a : HBPoint 6) : ℝ :=
  ∑ s : Fin 924, HBEval (HB6Basis e s) x * HBEval (HB6Basis e s) a

/-- This is the squared Euclidean length $|a|^2=\sum_{j=1}^6a_j^2$ of a point of $\mathbb{R}^6$. -/
noncomputable def HB6SquaredLength (a : HBPoint 6) : ℝ :=
  ∑ j : Fin 6, (a j)^2

/-- This is the function $W_a(x)=1/(|x-a|^2)^2$ on $\mathbb{R}^6$, with value $0$ at $x=a$ by the
convention $1/0=0$. -/
noncomputable def HB6PowerWeight (a x : HBPoint 6) : ℝ :=
  1 / (HB6SquaredLength (x - a))^2

/-- This is $\sum_j\partial_j\partial_jf(x)$ for a function $f:\mathbb{R}^d\to\mathbb{R}$, where each
one-variable derivative that does not exist is given the value $0$. -/
noncomputable def HBLaplacianFunction {d : ℕ} (f : HBPoint d → ℝ) (x : HBPoint d) : ℝ :=
  ∑ j : Fin d, HBPartial j (HBPartial j f) x

/-- This is the function $x\mapsto\sum_{j=1}^Nv_jW_{a_j}(x)K(x,a_j)$, where $W_{a_j}$ is
`HB6PowerWeight` and $K$ is `HB6Kernel`. -/
noncomputable def HB6FirstCorrection {N : ℕ} (e : Fin 924 ≃ HB6Index) (a : Fin N → HBPoint 6) (v : Fin N → ℝ) (x : HBPoint 6) : ℝ :=
  ∑ j : Fin N, v j * HB6PowerWeight (a j) x * HB6Kernel e x (a j)

/-- With $A=|a|^2$, this lists the identities $K(0,a)=1-\frac23A$,
$\partial_jK(\cdot,a)(0)=a_j\left(1-\frac{11}{12}A\right)$, $\Delta K(\cdot,a)(0)=-8+\frac{22}{3}A$,
$W_a(0)=1/A^2$, $\partial_jW_a(0)=4a_j/A^3$, and $\Delta W_a(x)=0$ for all $x\neq a$. It also says
that $\Delta\left(W_aK(\cdot,a)\right)(0)$ equals
$\frac{-8+\frac{22}{3}A}{A^2}+\frac{8\left(1-\frac{11}{12}A\right)}{A^2}$ and equals $0$. -/
noncomputable def HB6KernelIdentities (e : Fin 924 ≃ HB6Index) (a : HBPoint 6) : Prop :=
  let A := HB6SquaredLength a
  HB6Kernel e 0 a = 1 - (2 / 3 : ℝ) * A ∧
  (∀ j : Fin 6, HBPartial j (fun x => HB6Kernel e x a) 0 = a j * (1 - (11 / 12 : ℝ) * A)) ∧
  HBLaplacianFunction (fun x => HB6Kernel e x a) 0 = -8 + (22 / 3 : ℝ) * A ∧
  HB6PowerWeight a 0 = 1 / A^2 ∧
  (∀ j : Fin 6, HBPartial j (HB6PowerWeight a) 0 = 4 * a j / A^3) ∧
  (∀ x : HBPoint 6, x ≠ a → HBLaplacianFunction (HB6PowerWeight a) x = 0) ∧
  HBLaplacianFunction (fun x => HB6PowerWeight a x * HB6Kernel e x a) 0 =
    (-8 + (22 / 3 : ℝ) * A) / A^2 + 8 * (1 - (11 / 12 : ℝ) * A) / A^2 ∧
  HBLaplacianFunction (fun x => HB6PowerWeight a x * HB6Kernel e x a) 0 = 0

/-- This says that, for each $j\in\{1,\dots,6\}$, the sum over $s$ of the product of $q_s(\partial)$
applied to the constant function $1$ at $0$ and $q_s(\partial)$ applied to $x\mapsto x_j^2$ at $0$
equals $\frac23$. -/
noncomputable def HB6ResidualDegreeCoupling (e : Fin 924 ≃ HB6Index) (qs : Fin 924 → HBPoly 6) : Prop :=
  ∀ j : Fin 6,
    (∑ s : Fin 924, HBPair (qs s) (HBEval (HBOne 6)) 0 *
      HBPair (qs s) (HBEval (HBMonomial (fun l => 2 * HBUnitIndex j l))) 0) = (2 / 3 : ℝ)

/-- This says that there is a natural number $k$ such that every exponent with nonzero coefficient in
$q$ has order exactly $k$. The zero polynomial satisfies it. -/
def HBHomogeneous {d : ℕ} (q : HBPoly d) : Prop :=
  ∃ k : ℕ, ∀ β : HBMultiIndex d, q β ≠ 0 → HBOrder β = k

def part1 : Prop :=
  let q := HB1Monomial 4
  HBLaplacian q = (12 : ℝ) • HB1Monomial 2 ∧
  HBLaplacian q ≠ 0 ∧
  HBIterate HBLaplacian 2 q = (24 : ℝ) • HBOne 1 ∧
  HBIterate HBLaplacian 2 q ≠ 0 ∧
  (∀ (a : ℝ) (Ω : Set (HBPoint 1)),
    a ≠ 0 → IsOpen Ω → HB1Point 0 ∈ Ω → HB1Point a ∈ Ω →
    let S := HB1Setting Ω a false
    let T := HB1Setting Ω a true
    let i : Fin 2 := 0
    let j : Fin 2 := 1
    HBAssumptions S ∧ HBAssumptions T ∧
    HBOtherUnisolvent S i ∧ HBOtherUnisolvent T i ∧
    HBDInvariant S i ∧
    (∀ p : HBPoly 1, HBNull S i p ↔ p = 0) ∧
    (∀ p : HBPoly 1, HBMember S i p ↔ HBDegreeLE 4 p) ∧
    (∀ p : HBPoly 1, HBMember S j p ↔ HBDegreeLE 4 p) ∧
    (∀ p : HBPoly 1, HBMember T j p ↔ HBMember S j p) ∧
    (∀ s : Fin 5, ∀ p : HBPoly 1, HBDegreeLE 4 p →
      HBPair (HB1ShiftedJet s) (HBEval p) (HB1Point a) =
        HBPair (HB1Jet s.val) (HBEval p) (HB1Point (a - 1))) ∧
    (∀ r k : Fin 5,
      (∑ s : Fin 5, HBObservation S i s (HB1Monomial r.val) * HBObservation S i s (HB1Monomial k.val)) =
        if r = k then 1 else 0) ∧
    (∀ y : HBValues S,
      HBUniqueFits S y ∧
      HBSWIMLSExistsUniqueOn S y ∧
      (∃! p : HBPoly 1, HBDegreeLE 4 p ∧ ∀ s : Fin 5, HBObservation S i s p = y i s) ∧
      (∃! h : HBPoly 1, HBDegreeLE 4 h ∧ ∀ s : Fin 5, HBObservation S j s h = y j s) ∧
      (∀ u : HBPoint 1 → ℝ, HBIsSWIMLS S y u → a = 1 →
        HBReproduced S y u i q ∧ HBPair q u 0 = 24 * y i (4 : Fin 5))) ∧
    (∀ y : HBValues T, HBUniqueFits T y ∧ HBSWIMLSExistsUniqueOn T y) ∧
    (∀ h : HBPoly 1, HBDegreeLE 4 h →
      HBIsSWIMLS S (HBPolynomialData S h) (HBEval h)) ∧
    (∀ u : HBPoint 1 → ℝ,
      HBIsSWIMLS S (HB1ZeroCentralData Ω a false (HBOne 1)) u →
      HBPair q u 0 = HB1ErrorFormula a ∧
      (a = 2 → HBPair q u 0 = -705)) ∧
    (a = 1 →
      (∀ s : Fin 5, ∀ p : HBPoly 1, HBDegreeLE 4 p →
        HBPair (HB1ShiftedJet s) (HBEval p) (HB1Point a) = HB1Coefficients p s) ∧
      HB1Gram Ω a false 0 0 = 3 ∧
      HB1Gram Ω a false 0 1 = 2 ∧
      HB1Gram Ω a false 0 2 = 1 ∧
      HB1Gram Ω a false 0 3 = 0 ∧
      HB1Gram Ω a false 0 4 = 0 ∧
      (∀ h : HBPoly 1, HBDegreeLE 4 h → HB1CancellationExpansion Ω h) ∧
      (∀ v : HBPoint 1 → ℝ,
        HBIsSWIMLS T (HB1ZeroCentralData Ω a true (HBOne 1)) v → HBPair q v 0 = 48))) ∧
  (1 : ℝ) ∈ HB1Exceptional false ∧
  (2 : ℝ) ∉ HB1Exceptional false ∧
  (1 : ℝ) ∉ HB1Exceptional true ∧
  (HB1Exceptional false).Nonempty ∧
  HB1Exceptional false ⊂ {a : ℝ | a ≠ 0} ∧
  HB1Exceptional false ≠ HB1Exceptional true

def part2 : Prop :=
  let q := HB6RadialSymbol
  HBDegreeLE 6 q ∧
  (∀ x : HBPoint 6, HBEval q x = (HB6SquaredLength x)^3) ∧
  HBIterate HBLaplacian 2 q = (1920 : ℝ) • HBRadialSquare 6 ∧
  HBIterate HBLaplacian 2 q ≠ 0 ∧
  HBIterate HBLaplacian 4 q = 0 ∧
  Nonempty (Fin 924 ≃ HB6Index) ∧
  ∀ e : Fin 924 ≃ HB6Index,
    HB6BasisProperties e ∧
    (∃! qs : Fin 924 → HBPoly 6, HB6DualTuple e qs) ∧
    (∀ N : ℕ, 924 ≤ N →
      Dense {a : Fin N → HBPoint 6 | Function.Injective a ∧ (∀ j, a j ≠ 0) ∧ HB6GeneralPosition e a}) ∧
    (∀ a : HBPoint 6, a ≠ 0 → HB6KernelIdentities e a) ∧
    ∀ qs : Fin 924 → HBPoly 6, HB6DualTuple e qs →
      LinearIndependent ℝ qs ∧
      (∀ j : Fin 6, ∃ s : Fin 924,
        HB6Exponent (e s) = (fun l => 2 * HBUnitIndex j l) ∧
        qs s = (1 / 2 : ℝ) • HBMonomial (fun l => 2 * HBUnitIndex j l) + (2 / 3 : ℝ) • HBOne 6 ∧
        ¬ HBHomogeneous (qs s)) ∧
      (∀ p : HBPoly 6, ∀ c : Fin 924 → ℝ,
        p = (∑ s : Fin 924, c s • HB6Basis e s) →
        ∀ r : Fin 924, HBPair (qs r) (HBEval p) 0 = c r) ∧
      HB6ResidualDegreeCoupling e qs ∧
      ∀ (N : ℕ) (a : Fin N → HBPoint 6) (Ω : Set (HBPoint 6)),
        Function.Injective a → (∀ j, a j ≠ 0) →
        IsOpen Ω → (0 : HBPoint 6) ∈ Ω → (∀ j, a j ∈ Ω) →
        let S := HB6Setting Ω a qs
        let i : Fin (N + 1) := 0
        HBAssumptions S ∧
        (∀ p : HBPoly 6, HBMember S i p ↔ HBDegreeLE 6 p) ∧
        HBMember S i q ∧ HBDInvariant S i ∧ HBDerivativeClosed S i q ∧
        (∀ p : HBPoly 6, HBNull S i p ↔ p = 0) ∧
        (HB6GeneralPosition e a → HBOtherUnisolvent S i) ∧
        (∀ h : HBPoly 6, HBDegreeLE 6 h → HBIsSWIMLS S (HBPolynomialData S h) (HBEval h)) ∧
        ∀ y : HBValues S,
          HBUniqueFits S y ∧
          HBSWIMLSExistsUniqueOn S y ∧
          (∀ u : HBPoint 6 → ℝ, HBIsSWIMLS S y u →
            HBReproduced S y u i q ∧
            ((∀ s : Fin 924, y i s = 0) →
              HBPair q u 0 = 1920 * HBLaplacianFunction (HB6FirstCorrection e a (fun j => y j.succ (0 : Fin 1))) 0 ∧
              HBPair q u 0 = 1920 * (∑ j : Fin N, y j.succ (0 : Fin 1) *
                HBLaplacianFunction (fun x => HB6PowerWeight (a j) x * HB6Kernel e x (a j)) 0) ∧
              HBPair q u 0 = 0))


end
public section


theorem example_4_20_exceptional_exact_reproduction_through : _root_.part1 :=
  by sorry

theorem example_4_23_failure_of_generic_necessity_for_nonhomogeneous : _root_.part2 :=
  by sorry
