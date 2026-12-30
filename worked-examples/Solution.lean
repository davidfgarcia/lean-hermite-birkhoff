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

def HBSmoothPolynomialMap {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {d : ℕ} (U : Set A) (f : A → HBPoly d) : Prop :=
  ∀ β : HBMultiIndex d, ∀ r : ℕ, ContDiffOn ℝ r (fun x => f x β) U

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

lemma hb_pair_add {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (g h : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U)
    (hh : ∀ n : ℕ, ContDiffOn ℝ n h U) (q : HBPoly d)
    {z : HBPoint d} (hz : z ∈ U) :
    HBPair q (fun x => g x + h x) z = HBPair q g z + HBPair q h z := by
  let f : Bool → HBPoint d → ℝ := fun b => if b then g else h
  have hf (b : Bool) (_ : b ∈ Finset.univ) (n : ℕ) : ContDiffOn ℝ n (f b) U := by
    cases b <;> simp [f, hg, hh]
  simpa [f, Fintype.sum_bool, add_comm] using hb_pair_sum hU Finset.univ f hf q hz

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

lemma hb_pair_zero {d : ℕ} (g : HBPoint d → ℝ) (z : HBPoint d) :
    HBPair (0 : HBPoly d) g z = 0 := by
  rw [← hb_pair_linear_apply, map_zero]

noncomputable def hb_laplacian_linear {d : ℕ} : HBPoly d →ₗ[ℝ] HBPoly d :=
  ∑ j : Fin d, (hb_symbol_partial j).comp (hb_symbol_partial j)

lemma hb_laplacian_linear_apply {d : ℕ} (q : HBPoly d) :
    hb_laplacian_linear q = HBLaplacian q := by
  simp [hb_laplacian_linear, hb_laplacian_eq]

lemma hb_degree_add {d m : ℕ} {p q : HBPoly d}
    (hp : HBDegreeLE m p) (hq : HBDegreeLE m q) : HBDegreeLE m (p+q) := by
  intro β hβ
  by_contra! h
  have hp0 : p β = 0 := by by_contra hn; exact (not_le_of_gt h) (hp β hn)
  have hq0 : q β = 0 := by by_contra hn; exact (not_le_of_gt h) (hq β hn)
  simp [hp0,hq0] at hβ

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

lemma hb_monomial_degree {d : ℕ} (β : HBMultiIndex d) (k : ℕ) (h : HBOrder β ≤ k) :
    HBDegreeLE k (HBMonomial β) := by
  classical
  intro γ hg
  by_cases he : β = γ
  · rwa [← he]
  · simp [HBMonomial, Finsupp.single_apply, he] at hg

lemma hb_degree_zero {d m : ℕ} : HBDegreeLE m (0 : HBPoly d) := by
  simp [HBDegreeLE]

lemma hb_multi_symbol_degree {d m : ℕ} (γ : HBMultiIndex d) (p : HBPoly d)
    (hp : HBDegreeLE m p) : HBDegreeLE m (HBMultiSymbolPartial γ p) := by
  intro β hb
  rw [hb_multi_symbol_coeff] at hb
  have h := hp (β + γ) (fun h => hb (by rw [h, zero_mul]))
  apply le_trans _ h
  unfold HBOrder
  exact Finset.sum_le_sum (fun j _ => Nat.le_add_right _ _)

lemma hb_eval_monomial {d : ℕ} (β : HBMultiIndex d) (x : HBPoint d) :
    HBEval (HBMonomial β) x = ∏ j, x j ^ β j := by
  rw [← hb_eval_linear_combination, HBMonomial, Finsupp.linearCombination_single, one_smul]

lemma hb_laplacian_monomial {d : ℕ} (β : HBMultiIndex d) :
    HBLaplacian (HBMonomial β) = ∑ j : Fin d, HBSecondSymbolPartial j β 1 := by
  classical
  simp [HBLaplacian, HBMonomial]

lemma hb1_laplacian (n : ℕ) :
    HBLaplacian (HB1Monomial n) =
      if 2 ≤ n then ((n : ℝ) * ((n-1 : ℕ) : ℝ)) • HB1Monomial (n-2) else 0 := by
  classical

  change HBLaplacian (HBMonomial (fun _ : Fin 1 => n)) = _
  rw [hb_laplacian_monomial, Fin.sum_univ_one]
  simp only [HBSecondSymbolPartial]
  split_ifs with h
  · have he : (fun l : Fin 1 => if l = 0 then n - 2 else n) = fun _ => n - 2 := by
      funext l
      fin_cases l
      rfl
    rw [he]
    simp [HB1Monomial, HBMonomial, Finsupp.smul_single, smul_eq_mul, mul_assoc]
  · rfl

lemma hb1_laplacians :
    HBLaplacian (HB1Monomial 4) = (12 : ℝ) • HB1Monomial 2 ∧
    HBLaplacian (HB1Monomial 4) ≠ 0 ∧
    HBIterate HBLaplacian 2 (HB1Monomial 4) = (24 : ℝ) • HBOne 1 ∧
    HBIterate HBLaplacian 2 (HB1Monomial 4) ≠ 0 := by
  have h : HBLaplacian (HB1Monomial 4) = (12 : ℝ) • HB1Monomial 2 := by
    norm_num [hb1_laplacian]
  have h2 : HBIterate HBLaplacian 2 (HB1Monomial 4) = (24 : ℝ) • HBOne 1 := by
    change HBLaplacian (HBLaplacian (HB1Monomial 4)) = _
    rw [h, ← hb_laplacian_linear_apply, map_smul, hb_laplacian_linear_apply]
    rw [hb1_laplacian 2]
    norm_num [smul_smul, HBOne, HB1Monomial]
  refine ⟨h, ?_, h2, ?_⟩
  · rw [h]
    simp [HB1Monomial, HBMonomial]
  · rw [h2]
    simp [HBOne, HBMonomial]

lemma hb1_index_constant (β : HBMultiIndex 1) : β = fun _ => β 0 := by
  funext j
  fin_cases j
  rfl

lemma hb1_coeff_sum (p : HBPoly 1) (hp : HBDegreeLE 4 p) :
    p = ∑ j : Fin 5, HB1Coefficients p j • HB1Monomial j.val := by
  classical
  ext β
  rw [Finset.sum_apply']
  have hβ : HBOrder β = β 0 := by simp [HBOrder]
  by_cases hn : β 0 < 5
  · let j : Fin 5 := ⟨β 0, hn⟩
    rw [Finset.sum_eq_single j]
    · have he : (fun _ : Fin 1 => j.val) = β := (hb1_index_constant β).symm
      simp [HB1Coefficients, HB1Monomial, HBMonomial, he]
    · intro k _ hk
      have hne : (fun _ : Fin 1 => k.val) ≠ β := by
        intro he
        apply hk
        exact Fin.ext (congrFun he 0)
      simp [HB1Monomial, HBMonomial, Finsupp.single_apply, hne]
    · simp
  · have hz : p β = 0 := by
      by_contra h
      have := hp β h
      omega
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have he : (fun _ : Fin 1 => j.val) ≠ β := by
      intro h
      have := congrFun h 0
      omega
    simp [HB1Monomial, HBMonomial, Finsupp.single_apply, he]

lemma hb1_pair_monomial (r k : ℕ) (a : ℝ) :
    HBPair (HB1Monomial r) (HBEval (HB1Monomial k)) (HB1Point a) =
      (k.descFactorial r : ℝ) * a ^ (k-r) := by
  classical
  rw [← hb_pair_linear_apply]
  change hb_pair_linear _ _ (Finsupp.single (fun _ : Fin 1 => r) 1) = _
  simp only [hb_pair_linear, Finsupp.linearCombination_single, one_smul]
  have he : HBEval (HB1Monomial k) =
      (fun x : HBPoint 1 => ∏ j : Fin 1, x j ^ k) := by
    funext x
    exact hb_eval_monomial _ x
  rw [he, hb_multi_separable (fun _ : Fin 1 => r) (fun _ t => t ^ k)]
  simp [HB1Point, iteratedDeriv_pow]

lemma hb1_jet_monomial (r k : ℕ) (a : ℝ) :
    HBPair (HB1Jet r) (HBEval (HB1Monomial k)) (HB1Point a) =
      (k.descFactorial r : ℝ) * a ^ (k-r) / r.factorial := by
  rw [← hb_pair_linear_apply, HB1Jet, map_smul, hb_pair_linear_apply, hb1_pair_monomial]
  ring

lemma hb1_shift_monomial (r k : Fin 5) (a : ℝ) :
    HBPair (HB1ShiftedJet r) (HBEval (HB1Monomial k.val)) (HB1Point a) =
      HBPair (HB1Jet r.val) (HBEval (HB1Monomial k.val)) (HB1Point (a-1)) := by
  rw [← hb_pair_linear_apply, HB1ShiftedJet, map_sum]
  simp only [map_smul, hb_pair_linear_apply, hb1_pair_monomial, smul_eq_mul, hb1_jet_monomial]
  fin_cases r <;> fin_cases k <;> norm_num [Finset.sum_range_succ, Nat.descFactorial] <;> ring

lemma hb1_shift (r : Fin 5) (a : ℝ) (p : HBPoly 1) (hp : HBDegreeLE 4 p) :
    HBPair (HB1ShiftedJet r) (HBEval p) (HB1Point a) =
      HBPair (HB1Jet r.val) (HBEval p) (HB1Point (a-1)) := by
  rw [← hb_observation_linear_aux, ← hb_observation_linear_aux]
  conv_lhs => rw [hb1_coeff_sum p hp]
  conv_rhs => rw [hb1_coeff_sum p hp]
  simp only [map_sum, map_smul, hb_observation_linear_aux, hb1_shift_monomial]

lemma hb1_jet_zero (r : Fin 5) (p : HBPoly 1) (hp : HBDegreeLE 4 p) :
    HBPair (HB1Jet r.val) (HBEval p) (HB1Point 0) = HB1Coefficients p r := by
  rw [← hb_observation_linear_aux]
  conv_lhs => rw [hb1_coeff_sum p hp]
  simp only [map_sum, map_smul, hb_observation_linear_aux, hb1_jet_monomial, smul_eq_mul]
  have he (k : Fin 5) :
      (k.val.descFactorial r.val : ℝ) * (0 : ℝ) ^ (k.val-r.val) / r.val.factorial =
        if k = r then 1 else 0 := by
    fin_cases r <;> fin_cases k <;> norm_num [Nat.descFactorial]
  simp_rw [he, mul_ite, mul_one, mul_zero]
  simp

lemma hb1_observation_central (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool) (r : Fin 5)
    (p : HBPoly 1) (hp : HBDegreeLE 4 p) :
    HBObservation (HB1Setting Ω a plain) 0 r p = HB1Coefficients p r := by
  simpa [HBObservation, HB1Setting] using hb1_jet_zero r p hp

lemma hb1_monomial_degree (j : Fin 5) : HBDegreeLE 4 (HB1Monomial j.val) :=
  hb_monomial_degree _ _ (by simpa [HBOrder] using Nat.le_of_lt_succ j.isLt)

lemma hb1_coeff_monomial (r k : Fin 5) :
    HB1Coefficients (HB1Monomial k.val) r = if r = k then 1 else 0 := by
  classical
  have he : ((fun _ : Fin 1 => k.val) = fun _ => r.val) ↔ r = k := by
    constructor
    · intro h
      exact Fin.ext (congrFun h.symm 0)
    · rintro rfl
      rfl
  simp [HB1Coefficients, HB1Monomial, HBMonomial, Finsupp.single_apply, he]

lemma hb1_central_gram (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool) (r k : Fin 5) :
    (∑ s : Fin 5, HBObservation (HB1Setting Ω a plain) 0 s (HB1Monomial r.val) *
      HBObservation (HB1Setting Ω a plain) 0 s (HB1Monomial k.val)) =
        if r = k then 1 else 0 := by
  classical
  simp only [hb1_observation_central _ _ _ _ _ (hb1_monomial_degree _), hb1_coeff_monomial]
  simp [ite_mul, eq_comm]

lemma hb1_null (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool) (p : HBPoly 1) :
    HBNull (HB1Setting Ω a plain) 0 p ↔ p = 0 := by
  constructor
  · rintro ⟨hp, ho⟩
    rw [hb1_coeff_sum p hp]
    have hz (r : Fin 5) : HB1Coefficients p r = 0 := by
      rw [← hb1_observation_central Ω a plain r p hp]
      exact ho r
    simp [hz]
  · rintro rfl
    refine ⟨hb_degree_zero, fun s => ?_⟩
    rw [← hb_observation_linear_apply, map_zero]

lemma hb_fits (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S) :
    HBUniqueFits S y ∧ HBSWIMLSExistsUniqueOn S y := by
  constructor
  · intro x hx hn
    refine ⟨hb_fit S y x, ⟨hb_fit_degree S y x, hb_fit_minimizes S ha y hx hn⟩, ?_⟩
    intro p hp
    exact hb_fit_unique S ha y hx hn p hp.1 (hp.2 _ (hb_fit_degree S y x))
  · exact ⟨hb_approximant S y, hb_approximant_spec S ha y,
      fun v hv => (hb_approximant_eq S ha y v hv).symm⟩

lemma hb_polynomial_fit (S : HBSetting) (ha : HBAssumptions S)
    (p : HBPoly S.d) (hp : HBDegreeLE S.m p) :
    HBIsSWIMLS S (HBPolynomialData S p) (HBEval p) := by
  refine ⟨fun n => (hb_eval_smooth p n).contDiffOn, ?_⟩
  intro x hx hn
  refine ⟨p, hp, ?_, rfl⟩
  intro v hv
  have he : HBObjective S (HBPolynomialData S p) x p = 0 := by
    simp [HBObjective, HBPolynomialData]
  rw [he]
  exact Finset.sum_nonneg fun i _ => mul_nonneg
    (hb_weight_pos S ha hx i (hn i)).le
    (Finset.sum_nonneg fun s _ => sq_nonneg _)

lemma hb6_index_card : Nonempty (Fin 924 ≃ HB6Index) := by
  classical
  let f : HB6Index ≃ {p : Fin 7 → ℕ // ∑ j, p j = 6} :=
    { toFun := fun β => ⟨Fin.cons (6 - ∑ j : Fin 6, (β.val j).val) (fun j => (β.val j).val),
        by rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega⟩
      invFun := fun p => ⟨fun j => ⟨p.val j.succ, by
        have h := Finset.single_le_sum (f := p.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j.succ)
        rw [p.property] at h
        omega⟩, by
          have h := p.property
          rw [Fin.sum_univ_succ] at h
          exact Nat.le_of_add_left_le h.le⟩
      left_inv := fun β => by ext j; rfl
      right_inv := fun p => by
        apply Subtype.ext
        funext j
        refine Fin.cases ?_ (fun k => ?_) j
        · have h := p.property
          rw [Fin.sum_univ_succ] at h
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
        · rfl }
  have hcard : Fintype.card HB6Index = 924 := by
    rw [Fintype.card_congr (f.trans (Sym.equivNatSumOfFintype (Fin 7) 6).symm),
      Sym.card_sym_eq_choose]
    decide
  exact ⟨(Fintype.equivFinOfCardEq hcard).symm⟩

lemma hb_radial_index_order {d : ℕ} (j : Fin d) : HBOrder (fun l => 2 * HBUnitIndex j l) = 2 := by
  classical
  simp [HBOrder, HBUnitIndex, mul_ite]

lemma hb_radial_symbol_degree : HBDegreeLE 6 HB6RadialSymbol := by
  classical
  intro β hb
  unfold HB6RadialSymbol at hb
  simp only [Finset.sum_apply'] at hb
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  apply hb_monomial_degree _ 6 _ β hk
  simp only [HBOrder, Finset.sum_add_distrib]
  have h (j : Fin 6) : (∑ l : Fin 6, 2 * HBUnitIndex j l) = 2 := hb_radial_index_order j
  rw [h i, h j, h k]

lemma hb6_radial_eval (x : HBPoint 6) :
    HBEval HB6RadialSymbol x = (HB6SquaredLength x)^3 := by
  rw [← hb_eval_linear_combination, HB6RadialSymbol]
  simp only [map_sum, hb_eval_linear_combination, hb_eval_monomial, pow_add, Finset.prod_mul_distrib]
  have h (i : Fin 6) : (∏ l : Fin 6, x l ^ (2 * HBUnitIndex i l)) = x i ^ 2 := by
    classical
    rw [Finset.prod_eq_single i]
    · simp [HBUnitIndex]
    · intro j _ hj
      simp [HBUnitIndex, hj]
    · simp
  simp_rw [h, ← Finset.mul_sum, ← Finset.sum_mul]
  unfold HB6SquaredLength
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  ring

lemma hb_degree_sum {d m : ℕ} {ι : Type} (s : Finset ι) (p : ι → HBPoly d)
    (hp : ∀ i ∈ s, HBDegreeLE m (p i)) : HBDegreeLE m (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hb_degree_zero : HBDegreeLE m (0 : HBPoly d))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hb_degree_add (hp a (Finset.mem_insert_self _ _))
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi))

lemma hb1_jet_degree (j : Fin 5) : HBDegreeLE 4 (HB1Jet j.val) :=
  hb_degree_smul (hb1_monomial_degree j) _

lemma hb1_shift_degree (j : Fin 5) : HBDegreeLE 4 (HB1ShiftedJet j) := by
  unfold HB1ShiftedJet
  apply hb_degree_sum
  intro k hk
  apply hb_degree_smul
  apply hb_monomial_degree
  simp only [HBOrder, Fin.sum_univ_one]
  have := Finset.mem_range.mp hk
  omega

lemma hb1_symbol_degree (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool)
    (i : Fin 2) (s : Fin 5) : HBDegreeLE 4 ((HB1Setting Ω a plain).symbols i s) := by
  change HBDegreeLE 4 (if i = 0 then HB1Jet s.val else HB1OtherTuple plain s)
  split_ifs
  · exact hb1_jet_degree _
  · unfold HB1OtherTuple
    split_ifs <;> first | exact hb1_shift_degree _ | exact hb_degree_add (hb1_shift_degree _) (hb1_shift_degree _) | exact hb_degree_add (hb_degree_add (hb1_shift_degree _) (hb1_shift_degree _)) (hb1_shift_degree _)

lemma hb1_jet_interp (z : ℝ) (y : Fin 5 → ℝ) :
    ∃ p : HBPoly 1, HBDegreeLE 4 p ∧
      ∀ r : Fin 5, HBPair (HB1Jet r.val) (HBEval p) (HB1Point z) = y r := by
  classical
  let p : HBPoly 1 := ∑ k : Fin 5, y k • hb_centered_poly (HB1Point z) (fun _ => k.val)
  refine ⟨p, ?_, ?_⟩
  · apply hb_degree_sum
    intro k _
    apply hb_degree_smul
    have h := hb_centered_poly_degree (HB1Point z) (fun _ => k.val)
    exact fun β hβ => (h β hβ).trans (by simpa [HBOrder] using Nat.le_of_lt_succ k.isLt)
  · intro r
    rw [← hb_observation_linear_aux]
    simp only [p, map_sum, map_smul, smul_eq_mul]
    simp_rw [hb_observation_linear_aux, hb_centered_poly_eval, hb_pair_centered_monomial]
    simp only [HB1Jet, HB1Monomial, HBMonomial, Finsupp.smul_apply, smul_eq_mul, Fin.prod_univ_one]
    have he (k : Fin 5) : ((fun _ : Fin 1 => r.val) = fun _ => k.val) ↔ k = r := by
      constructor
      · intro h
        exact Fin.ext (congrFun h.symm 0)
      · rintro rfl
        rfl
    simp only [Finsupp.single_apply, he, mul_ite, mul_one, mul_zero, ite_mul]
    simp only [zero_mul, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
    field_simp

lemma hb1_obs_interp (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool) (i : Fin 2)
    (y : Fin 5 → ℝ) :
    ∃ p : HBPoly 1, HBDegreeLE 4 p ∧ ∀ r : Fin 5, HBObservation (HB1Setting Ω a plain) i r p = y r := by
  classical
  fin_cases i
  · obtain ⟨p, hp, he⟩ := hb1_jet_interp 0 y
    exact ⟨p, hp, fun r => by simpa [HBObservation, HB1Setting] using he r⟩
  · cases plain
    · let v : Fin 5 → ℝ := ![y 2, y 0 - y 2, y 1 - y 0, y 3, y 4]
      obtain ⟨p, hp, he⟩ := hb1_jet_interp (a-1) v
      have h (r : Fin 5) := (hb1_shift r a p hp).trans (he r)
      refine ⟨p, hp, fun r => ?_⟩
      change HBPair (HB1OtherTuple false r) (HBEval p) (HB1Point a) = y r
      fin_cases r
      · change HBPair (HB1ShiftedJet 0 + HB1ShiftedJet 1) (HBEval p) (HB1Point a) = y 0
        rw [← hb_pair_linear_apply, map_add, hb_pair_linear_apply, hb_pair_linear_apply, h, h]
        simp [v]
      · change HBPair (HB1ShiftedJet 0 + HB1ShiftedJet 1 + HB1ShiftedJet 2) (HBEval p) (HB1Point a) = y 1
        rw [← hb_pair_linear_apply, map_add, map_add, hb_pair_linear_apply, hb_pair_linear_apply,
          hb_pair_linear_apply, h, h, h]
        simp [v]
      · exact h 0
      · exact h 3
      · exact h 4
    · obtain ⟨p, hp, he⟩ := hb1_jet_interp (a-1) y
      exact ⟨p, hp, fun r => (hb1_shift r a p hp).trans (he r)⟩

lemma hb1_symbol_independent (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool) (i : Fin 2) :
    LinearIndependent ℝ ((HB1Setting Ω a plain).symbols i) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc r
  obtain ⟨p, hp, ho⟩ := hb1_obs_interp Ω a plain i (fun s => if s = r then 1 else 0)
  have he := hb_pair_combine (HB1Setting Ω a plain) i c (HBEval p) ((HB1Setting Ω a plain).nodes i)
  change HBCombine (HB1Setting Ω a plain) i c = 0 at hc
  rw [hc, hb_pair_zero] at he
  change 0 = ∑ s, c s * HBObservation (HB1Setting Ω a plain) i s p at he
  simpa [ho, mul_ite] using he.symm

lemma hb1_member_degree (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool) (i : Fin 2)
    (p : HBPoly 1) : HBMember (HB1Setting Ω a plain) i p ↔ HBDegreeLE 4 p := by
  classical
  let S := HB1Setting Ω a plain
  have hd (c : Fin 5 → ℝ) : HBDegreeLE 4 (HBCombine S i c) :=
    hb_degree_sum _ _ (fun s _ => hb_degree_smul (hb1_symbol_degree Ω a plain i s) _)
  constructor
  · rintro ⟨c, rfl⟩
    exact hd c
  · intro hp
    let L : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
      { toFun := fun c => HB1Coefficients (HBCombine S i c)
        map_add' := by
          intro c d
          funext j
          simp [HB1Coefficients, HBCombine, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := by
          intro a c
          funext j
          simp [HB1Coefficients, HBCombine, Pi.smul_apply, Finset.smul_sum, smul_smul, Finset.mul_sum, mul_assoc] }
    have hinj : Function.Injective L := by
      apply (LinearMap.ker_eq_bot).mp
      rw [LinearMap.ker_eq_bot']
      intro c hc
      have hc' : HBCombine S i c = 0 := by
        rw [hb1_coeff_sum _ (hd c)]
        have he : HB1Coefficients (HBCombine S i c) = 0 := hc
        simp [he]
      funext j
      exact (Fintype.linearIndependent_iff.mp (hb1_symbol_independent Ω a plain i)) c hc' j
    obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.mp hinj) (HB1Coefficients p)
    refine ⟨c, ?_⟩
    change HB1Coefficients (HBCombine S i c) = HB1Coefficients p at hc
    rw [hb1_coeff_sum _ (hd c), hc, ← hb1_coeff_sum p hp]

lemma hb1_obs_unique (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool) (i : Fin 2)
    (y : Fin 5 → ℝ) :
    ∃! p : HBPoly 1, HBDegreeLE 4 p ∧ ∀ r : Fin 5, HBObservation (HB1Setting Ω a plain) i r p = y r := by
  classical
  let S := HB1Setting Ω a plain
  let L : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun c r => ∑ k : Fin 5, HBObservation S i r (HB1Monomial k.val) * c k
      map_add' := by
        intro c d
        funext r
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        funext r
        simp [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring }
  have hL (p : HBPoly 1) (hp : HBDegreeLE 4 p) (r : Fin 5) :
      L (HB1Coefficients p) r = HBObservation S i r p := by
    conv_rhs => rw [hb1_coeff_sum p hp]
    rw [← hb_observation_linear_apply]
    simp only [map_sum, map_smul, hb_observation_linear_apply, smul_eq_mul]
    change (∑ k : Fin 5, HBObservation S i r (HB1Monomial k.val) * HB1Coefficients p k) = _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hsur : Function.Surjective L := by
    intro z
    obtain ⟨p, hp, ho⟩ := hb1_obs_interp Ω a plain i z
    exact ⟨HB1Coefficients p, funext fun r => (hL p hp r).trans (ho r)⟩
  obtain ⟨p, hp, ho⟩ := hb1_obs_interp Ω a plain i y
  refine ⟨p, ⟨hp, ho⟩, ?_⟩
  rintro q ⟨hq, hqo⟩
  have he : HB1Coefficients q = HB1Coefficients p :=
    (LinearMap.injective_iff_surjective.mpr hsur) (funext fun r => by rw [hL q hq, hL p hp, hqo, ho])
  rw [hb1_coeff_sum q hq, he, ← hb1_coeff_sum p hp]

lemma hb1_observations_zero (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool) (i : Fin 2)
    (p : HBPoly 1) (hp : HBDegreeLE 4 p)
    (ho : ∀ s : Fin 5, HBObservation (HB1Setting Ω a plain) i s p = 0) : p = 0 := by
  obtain ⟨q, hq, hu⟩ := hb1_obs_unique Ω a plain i (fun _ => 0)
  have hz : ∀ s : Fin 5, HBObservation (HB1Setting Ω a plain) i s 0 = 0 := by
    intro s
    rw [← hb_observation_linear_apply, map_zero]
  exact (hu p ⟨hp, ho⟩).trans (hu 0 ⟨hb_degree_zero, hz⟩).symm

lemma hb1_assumptions (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool)
    (ha : a ≠ 0) (hΩ : IsOpen Ω) (h0 : HB1Point 0 ∈ Ω) (h1 : HB1Point a ∈ Ω) :
    HBAssumptions (HB1Setting Ω a plain) := by
  refine ⟨Nat.le_refl 1, hΩ, ?_, ?_, hb1_symbol_degree Ω a plain, by norm_num [HB1Setting], by norm_num [HB1Setting], ?_,
    hb1_symbol_independent Ω a plain, ?_⟩
  · intro i
    fin_cases i <;> assumption
  · intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (ha (congrFun h 0).symm).elim
    · exact (ha (congrFun h 0)).elim
    · rfl
  · intro i
    exact ⟨fun r => contDiffOn_const, fun x hx => zero_lt_one⟩
  · intro p hp ho
    exact hb1_observations_zero Ω a plain 0 p hp (ho 0)

lemma hb1_other_unisolvent (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool) :
    HBOtherUnisolvent (HB1Setting Ω a plain) 0 := by
  intro p hp ho
  exact hb1_observations_zero Ω a plain 1 p hp (ho 1 (by simp))

lemma hb_from_mv_pderiv {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (j : Fin d) :
    hb_from_mv (MvPolynomial.pderiv j p) = hb_symbol_partial j (hb_from_mv p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial β a =>
    rw [MvPolynomial.pderiv_monomial, hb_from_mv_single, hb_from_mv_single, hb_symbol_partial_single]
    congr 1
    funext k
    by_cases hk : k = j <;> simp [hb_lower, Finsupp.sub_apply, Finsupp.single_apply, hk]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq, map_add]

lemma hb_from_mv_laplacian {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    HBLaplacian (hb_from_mv p) =
      hb_from_mv (∑ j : Fin d, MvPolynomial.pderiv j (MvPolynomial.pderiv j p)) := by
  rw [hb_laplacian_eq, map_sum]
  simp_rw [hb_from_mv_pderiv]

lemma hb_from_mv_Xpow (j : Fin 6) :
    hb_from_mv ((MvPolynomial.X j : MvPolynomial (Fin 6) ℝ)^2) =
      HBMonomial (fun l => 2 * HBUnitIndex j l) := by
  rw [MvPolynomial.X_pow_eq_monomial, hb_from_mv_single]
  unfold HBMonomial
  congr 1
  funext l
  by_cases h : l = j <;> simp [HBUnitIndex, Finsupp.single_apply, h, eq_comm]

lemma hb_from_mv_radial_sq :
    hb_from_mv (∑ j : Fin 6, (MvPolynomial.X j : MvPolynomial (Fin 6) ℝ)^2) = HBRadialSquare 6 := by
  rw [map_sum, HBRadialSquare]
  simp_rw [hb_from_mv_Xpow]

lemma hb_from_mv_radial_cube :
    hb_from_mv ((∑ j : Fin 6, (MvPolynomial.X j : MvPolynomial (Fin 6) ℝ)^2)^3) =
      HB6RadialSymbol := by
  classical
  rw [pow_succ, pow_two]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, Finset.sum_mul]
  unfold HB6RadialSymbol
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    hb_from_mv_single, HBMonomial]
  congr 1
  funext l
  simp only [Finsupp.add_apply, Finsupp.single_apply, HBUnitIndex, eq_comm]
  split_ifs <;> omega

lemma hb_mv_radial_partial (j : Fin 6) :
    MvPolynomial.pderiv j (∑ l : Fin 6, (MvPolynomial.X l : MvPolynomial (Fin 6) ℝ)^2) =
      2 * MvPolynomial.X j := by
  classical
  rw [map_sum, Finset.sum_eq_single j]
  · simp [MvPolynomial.pderiv_pow]
  · intro k _ hk
    simp [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hk]
  · simp

lemma hb_mv_radial_laplacian_cube :
    ∑ j : Fin 6, MvPolynomial.pderiv j (MvPolynomial.pderiv j
      ((∑ l : Fin 6, (MvPolynomial.X l : MvPolynomial (Fin 6) ℝ)^2)^3)) =
        60 * (∑ l : Fin 6, (MvPolynomial.X l : MvPolynomial (Fin 6) ℝ)^2)^2 := by
  let R := ∑ l : Fin 6, (MvPolynomial.X l : MvPolynomial (Fin 6) ℝ)^2
  change ∑ j : Fin 6, MvPolynomial.pderiv j (MvPolynomial.pderiv j (R^3)) = 60 * R^2
  have hp (j : Fin 6) : MvPolynomial.pderiv j R = 2 * MvPolynomial.X j := hb_mv_radial_partial j
  have he (j : Fin 6) : MvPolynomial.pderiv j (MvPolynomial.pderiv j (R^3)) =
      24 * R * (MvPolynomial.X j)^2 + 6 * R^2 := by
    rw [MvPolynomial.pderiv_pow, hp]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_self, hp,
      show MvPolynomial.pderiv j (2 : MvPolynomial (Fin 6) ℝ) = 0 from (MvPolynomial.pderiv j).map_natCast 2,
      show MvPolynomial.pderiv j (3 : MvPolynomial (Fin 6) ℝ) = 0 from (MvPolynomial.pderiv j).map_natCast 3]
    simp only [Derivation.map_natCast, zero_mul, mul_zero, zero_add, add_zero]
    ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  change 24 * R * R + 6 * (6 * R^2) = _
  ring

lemma hb_mv_radial_laplacian_square :
    ∑ j : Fin 6, MvPolynomial.pderiv j (MvPolynomial.pderiv j
      ((∑ l : Fin 6, (MvPolynomial.X l : MvPolynomial (Fin 6) ℝ)^2)^2)) =
        32 * (∑ l : Fin 6, (MvPolynomial.X l : MvPolynomial (Fin 6) ℝ)^2) := by
  let R := ∑ l : Fin 6, (MvPolynomial.X l : MvPolynomial (Fin 6) ℝ)^2
  change ∑ j : Fin 6, MvPolynomial.pderiv j (MvPolynomial.pderiv j (R^2)) = 32 * R
  have hp (j : Fin 6) : MvPolynomial.pderiv j R = 2 * MvPolynomial.X j := hb_mv_radial_partial j
  have he (j : Fin 6) : MvPolynomial.pderiv j (MvPolynomial.pderiv j (R^2)) =
      8 * (MvPolynomial.X j)^2 + 4 * R := by
    rw [MvPolynomial.pderiv_pow, hp]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_self, hp,
      show MvPolynomial.pderiv j (2 : MvPolynomial (Fin 6) ℝ) = 0 from (MvPolynomial.pderiv j).map_natCast 2,
      show MvPolynomial.pderiv j (3 : MvPolynomial (Fin 6) ℝ) = 0 from (MvPolynomial.pderiv j).map_natCast 3]
    simp only [Derivation.map_natCast, zero_mul, mul_zero, zero_add, add_zero]
    ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  change 8 * R + 4 * (6 * R) = _
  ring

lemma hb6_radial_square_laplacian :
    HBLaplacian (HBRadialSquare 6) = (12 : ℝ) • HBOne 6 := by
  rw [← hb_from_mv_radial_sq, hb_from_mv_laplacian]
  have h (j : Fin 6) : MvPolynomial.pderiv j (MvPolynomial.pderiv j
      (∑ l : Fin 6, (MvPolynomial.X l : MvPolynomial (Fin 6) ℝ)^2)) = 2 := by
    rw [hb_mv_radial_partial, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self]
    rw [show MvPolynomial.pderiv j (2 : MvPolynomial (Fin 6) ℝ) = 0 from (MvPolynomial.pderiv j).map_natCast 2]
    ring
  simp_rw [h]
  norm_num [Finset.sum_const, nsmul_eq_mul]
  have he : hb_from_mv (1 : MvPolynomial (Fin 6) ℝ) = HBOne 6 := by
    rw [MvPolynomial.one_def, hb_from_mv_single]
    rfl
  rw [← he, ← map_smul]
  congr 1
  rw [MvPolynomial.smul_eq_C_mul, mul_one]
  exact (MvPolynomial.C_eq_natCast (σ := Fin 6) (R := ℝ) 12).symm

lemma hb6_radial_laplacians :
    HBIterate HBLaplacian 2 HB6RadialSymbol = (1920 : ℝ) • HBRadialSquare 6 ∧
    HBIterate HBLaplacian 2 HB6RadialSymbol ≠ 0 ∧
    HBIterate HBLaplacian 4 HB6RadialSymbol = 0 := by
  have he (n : ℕ) (p : MvPolynomial (Fin 6) ℝ) :
      hb_from_mv ((n : MvPolynomial (Fin 6) ℝ) * p) = (n : ℝ) • hb_from_mv p := by
    rw [← map_smul]
    congr 1
    simp [MvPolynomial.smul_eq_C_mul]
  have h : HBIterate HBLaplacian 2 HB6RadialSymbol = (1920 : ℝ) • HBRadialSquare 6 := by
    change HBLaplacian (HBLaplacian HB6RadialSymbol) = _
    rw [← hb_from_mv_radial_cube, hb_from_mv_laplacian, hb_mv_radial_laplacian_cube]
    rw [show (60 : MvPolynomial (Fin 6) ℝ) = (60 : ℕ) by norm_num, he,
      ← hb_laplacian_linear_apply, map_smul, hb_laplacian_linear_apply,
      hb_from_mv_laplacian, hb_mv_radial_laplacian_square]
    rw [show (32 : MvPolynomial (Fin 6) ℝ) = (32 : ℕ) by norm_num, he, hb_from_mv_radial_sq]
    norm_num [smul_smul]
  refine ⟨h, ?_, ?_⟩
  · rw [h]
    have hn : HBRadialSquare 6 ≠ 0 := by
      intro hz
      have he := congrArg (fun p => HBEval p (fun _ => 1)) hz
      have he' : HBEval (HBRadialSquare 6) (fun _ => 1) = 6 := by
        rw [← hb_eval_linear_combination, HBRadialSquare, map_sum]
        rw [show (∑ j : Fin 6, Finsupp.linearCombination ℝ (fun β : HBMultiIndex 6 => ∏ l, (1 : ℝ)^β l) (HBMonomial (fun l => 2 * HBUnitIndex j l))) = ∑ _j : Fin 6, (1 : ℝ) by
          apply Finset.sum_congr rfl
          intro j _
          rw [hb_eval_linear_combination, hb_eval_monomial]
          simp]
        norm_num
      rw [he'] at he
      norm_num [HBEval] at he
    exact smul_ne_zero (by norm_num) hn
  · change HBLaplacian (HBLaplacian (HBIterate HBLaplacian 2 HB6RadialSymbol)) = _
    rw [h]
    simp only [← hb_laplacian_linear_apply, map_smul]
    rw [hb_laplacian_linear_apply (HBRadialSquare 6), hb6_radial_square_laplacian]
    rw [map_smul, hb_laplacian_linear_apply]
    have hz : HBLaplacian (HBOne 6) = 0 := by
      unfold HBOne
      rw [hb_laplacian_monomial]
      simp [HBSecondSymbolPartial]
    rw [hz, smul_zero, smul_zero]

lemma hb1_invariant (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool) :
    HBDInvariant (HB1Setting Ω a plain) 0 := by
  intro p hp γ
  exact (hb1_member_degree Ω a plain 0 _).mpr
    (hb_multi_symbol_degree γ p ((hb1_member_degree Ω a plain 0 p).mp hp))

lemma hb1_shift_one (r : Fin 5) (p : HBPoly 1) (hp : HBDegreeLE 4 p) :
    HBPair (HB1ShiftedJet r) (HBEval p) (HB1Point 1) = HB1Coefficients p r := by
  rw [hb1_shift r 1 p hp, sub_self, hb1_jet_zero r p hp]

lemma hb1_gram_first_row (Ω : Set (HBPoint 1)) :
    HB1Gram Ω 1 false 0 0 = 3 ∧
    HB1Gram Ω 1 false 0 1 = 2 ∧
    HB1Gram Ω 1 false 0 2 = 1 ∧
    HB1Gram Ω 1 false 0 3 = 0 ∧
    HB1Gram Ω 1 false 0 4 = 0 := by
  classical
  have h (r k : Fin 5) : HBPair (HB1ShiftedJet r) (HBEval (HB1Monomial k.val)) (HB1Point 1) =
      if r = k then 1 else 0 := (hb1_shift_one r _ (hb1_monomial_degree k)).trans (hb1_coeff_monomial r k)
  have ho (r k : Fin 5) : HBObservation (HB1Setting Ω 1 false) 1 r (HB1Monomial k.val) =
      if r = 0 then (if 0 = k then 1 else 0) + (if 1 = k then 1 else 0) else
      if r = 1 then (if 0 = k then 1 else 0) + (if 1 = k then 1 else 0) + (if 2 = k then 1 else 0) else
      if r = 2 then (if 0 = k then 1 else 0) else if r = k then 1 else 0 := by
    fin_cases r
    · change HBPair (HB1ShiftedJet 0 + HB1ShiftedJet 1) (HBEval _) (HB1Point 1) = _
      rw [← hb_pair_linear_apply, map_add, hb_pair_linear_apply, hb_pair_linear_apply, h, h]
      simp
    · change HBPair (HB1ShiftedJet 0 + HB1ShiftedJet 1 + HB1ShiftedJet 2) (HBEval _) (HB1Point 1) = _
      rw [← hb_pair_linear_apply, map_add, map_add, hb_pair_linear_apply, hb_pair_linear_apply,
        hb_pair_linear_apply, h, h, h]
      simp
    · change HBPair (HB1ShiftedJet 0) (HBEval _) (HB1Point 1) = _
      simpa using h 0 k
    · change HBPair (HB1ShiftedJet 3) (HBEval _) (HB1Point 1) = _
      simpa using h 3 k
    · change HBPair (HB1ShiftedJet 4) (HBEval _) (HB1Point 1) = _
      simpa using h 4 k
  simp only [HB1Gram, ho]
  norm_num [Fin.sum_univ_succ]

lemma hb_fit_normal_monomial (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S)
    {x : HBPoint S.d} (hx : x ∈ S.Ω) (hn : ∀ i, x ≠ S.nodes i)
    (β : HBMultiIndex S.d) (hβ : HBOrder β ≤ S.m) :
    ∑ o : HBRow S, HBWeight S o.1 x *
      (HBObservation S o.1 o.2 (hb_fit S y x) - y o.1 o.2) *
      HBObservation S o.1 o.2 (HBMonomial β) = 0 := by
  have hsol := hb_solution_eq S ha y hx
  rw [hb_system_mulVec] at hsol
  have he := congrFun hsol (Sum.inr (⟨β,hβ⟩ : HBDegreeIndex S.d S.m))
  change (hb_obs_matrix S).transpose.mulVec (fun o => hb_solution S y x (Sum.inl o)) ⟨β,hβ⟩ = 0 at he
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hb_obs_matrix] at he
  have hrow (o : HBRow S) :
      HBWeight S o.1 x * (HBObservation S o.1 o.2 (hb_fit S y x) - y o.1 o.2) *
        HBObservation S o.1 o.2 (HBMonomial β) =
        -(HBObservation S o.1 o.2 (HBMonomial β) * hb_solution S y x (Sum.inl o)) := by
    rw [hb_fit_residual S ha y hx o, mul_neg, ← mul_assoc, hb_weight_mul_inv S ha hx o (hn o.1),
      one_mul, neg_mul, mul_comm (hb_solution S y x (Sum.inl o))]
  simp_rw [hrow, Finset.sum_neg_distrib, he, neg_zero]

lemma hb1_observation_sum (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool) (i : Fin 2)
    (s : Fin 5) (p : HBPoly 1) (hp : HBDegreeLE 4 p) :
    HBObservation (HB1Setting Ω a plain) i s p =
      ∑ k : Fin 5, HBObservation (HB1Setting Ω a plain) i s (HB1Monomial k.val) * HB1Coefficients p k := by
  conv_lhs => rw [hb1_coeff_sum p hp]
  rw [← hb_observation_linear_apply]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [hb_observation_linear_apply, mul_comm]

lemma hb1_gram_residual (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool)
    (p h : HBPoly 1) (hp : HBDegreeLE 4 p) (hh : HBDegreeLE 4 h) (j : Fin 5) :
    (∑ s : Fin 5, (HBObservation (HB1Setting Ω a plain) 1 s p -
      HBObservation (HB1Setting Ω a plain) 1 s h) *
      HBObservation (HB1Setting Ω a plain) 1 s (HB1Monomial j.val)) =
    HB1GramAction Ω a plain (HB1Coefficients p) j -
      HB1GramAction Ω a plain (HB1Coefficients h) j := by
  rw [HB1GramAction, HB1GramAction]
  simp_rw [hb1_observation_sum Ω a plain 1 _ p hp, hb1_observation_sum Ω a plain 1 _ h hh,
    sub_mul, Finset.sum_sub_distrib]
  congr 1 <;> unfold HB1Gram <;> simp_rw [Finset.sum_mul, mul_assoc] <;> rw [Finset.sum_comm] <;>
    apply Finset.sum_congr rfl <;> intro k _ <;>
    apply Finset.sum_congr rfl <;> intro s _ <;> ring

lemma hb1_weight (Ω : Set (HBPoint 1)) (a x : ℝ) (plain : Bool) :
    HBWeight (HB1Setting Ω a plain) 0 (HB1Point x) = 1 / x^2 ∧
    HBWeight (HB1Setting Ω a plain) 1 (HB1Point x) = 1 / (x-a)^2 := by
  constructor <;> simp [HBWeight, HB1Setting, HB1Point]

lemma hb1_normal_zero (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool)
    (ha : a ≠ 0) (hΩ : IsOpen Ω) (h0 : HB1Point 0 ∈ Ω) (h1 : HB1Point a ∈ Ω)
    (h : HBPoly 1) (hh : HBDegreeLE 4 h)
    (x : ℝ) (hx : HB1Point x ∈ Ω) (hx0 : x ≠ 0) (hxa : x ≠ a)
    (p : HBPoly 1) (hp : HBIsMinimizer (HB1Setting Ω a plain)
      (HB1ZeroCentralData Ω a plain h) (HB1Point x) p) (j : Fin 5) :
    HB1Coefficients p j + (x^2 / (x-a)^2) * HB1GramAction Ω a plain (HB1Coefficients p) j =
      (x^2 / (x-a)^2) * HB1GramAction Ω a plain (HB1Coefficients h) j := by
  let S := HB1Setting Ω a plain
  have hS := hb1_assumptions Ω a plain ha hΩ h0 h1
  have hn : ∀ i : Fin S.K, HB1Point x ≠ S.nodes i := by
    intro i hi
    fin_cases i
    · exact hx0 (congrFun hi 0)
    · exact hxa (congrFun hi 0)
  have hfit := hb_fit_unique S hS (HB1ZeroCentralData Ω a plain h) hx hn p hp.1
    (hp.2 _ (hb_fit_degree S _ _))
  have he := hb_fit_normal_monomial S hS (HB1ZeroCentralData Ω a plain h) hx hn
    (fun _ => j.val) (by simpa [HBOrder] using Nat.le_of_lt_succ j.isLt)
  rw [← hfit] at he
  rw [Fintype.sum_sigma, Fin.sum_univ_two] at he
  change (∑ s : Fin 5, HBWeight S 0 (HB1Point x) *
    (HBObservation S 0 s p - 0) * HBObservation S 0 s (HB1Monomial j.val)) +
    (∑ s : Fin 5, HBWeight S 1 (HB1Point x) *
    (HBObservation S 1 s p - HBObservation S 1 s h) * HBObservation S 1 s (HB1Monomial j.val)) = 0 at he
  have hw := hb1_weight Ω a x plain
  dsimp only [S] at he
  simp only [sub_zero, mul_assoc, ← Finset.mul_sum, hw.1, hw.2,
    hb1_observation_central Ω a plain _ _ hp.1,
    hb1_observation_central Ω a plain _ _ (hb1_monomial_degree j), hb1_coeff_monomial,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    hb1_gram_residual Ω a plain p h hp.1 hh] at he
  field_simp [hx0, hxa] at he ⊢
  nlinarith only [he]

lemma hb1_gram_cancellation (Ω : Set (HBPoint 1)) (h : HBPoly 1) :
    let g := HB1GramAction Ω 1 false (HB1Coefficients h)
    g 2 + 2 * g 1 + 3 * g 0 - HB1GramAction Ω 1 false g 0 = 0 := by
  dsimp only
  obtain ⟨h00,h01,h02,h03,h04⟩ := hb1_gram_first_row Ω
  conv_rhs => skip
  change _ - (∑ k : Fin 5, HB1Gram Ω 1 false 0 k *
      HB1GramAction Ω 1 false (HB1Coefficients h) k) = 0
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.succ_zero_eq_one]
  rw [show (Fin.succ (1 : Fin 4) : Fin 5) = 2 by rfl, show (Fin.succ (1 : Fin 3)).succ = (3 : Fin 5) by rfl, show (Fin.succ (1 : Fin 2)).succ.succ = (4 : Fin 5) by rfl, h00, h01, h02, h03, h04]
  ring

lemma hb6_exponent_degree (β : HB6Index) : HBOrder (HB6Exponent β) ≤ 6 := β.property

lemma hb6_exponent_injective : Function.Injective HB6Exponent := by
  intro β γ h
  apply Subtype.ext
  funext j
  exact Fin.ext (congrFun h j)

lemma hb6_exponent_exists (β : HBMultiIndex 6) (h : HBOrder β ≤ 6) :
    ∃ b : HB6Index, HB6Exponent b = β := by
  let b : HB6Index := ⟨fun j => ⟨β j, Nat.lt_succ_of_le ((hb_order_coord β j).trans h)⟩, h⟩
  exact ⟨b, rfl⟩

lemma hb_order_add_local {d : ℕ} (β γ : HBMultiIndex d) :
    HBOrder (fun l => β l + γ l) = HBOrder β + HBOrder γ := by
  simp [HBOrder, Finset.sum_add_distrib]

lemma hb6_radial_square_degree : HBDegreeLE 2 (HBRadialSquare 6) :=
  hb_degree_sum _ _ fun j _ => hb_monomial_degree _ _ (hb_radial_index_order j).le

lemma hb6_phi_degree (β : HBMultiIndex 6) (hβ : HBOrder β ≤ 6) :
    HBDegreeLE 6 (HB6Phi β) := by
  unfold HB6Phi
  split_ifs with h0 h1
  · apply hb_degree_sub
    · exact hb_monomial_degree _ _ (by simp [HBOrder])
    · apply hb_degree_smul
      exact fun γ hγ => (hb6_radial_square_degree γ hγ).trans (by decide)
  · apply hb_degree_sub (hb_monomial_degree β _ hβ)
    apply hb_degree_smul
    apply hb_degree_sum
    intro j _
    apply hb_monomial_degree
    rw [hb_order_add_local, hb_radial_index_order, h1]
    decide
  · exact hb_monomial_degree β _ hβ

lemma hb6_phi_low_coeff (β γ : HBMultiIndex 6) (hγ : HBOrder γ ≤ 1) :
    HB6Phi β γ = HBMonomial β γ := by
  classical
  unfold HB6Phi
  have hzero : HBOrder β = 0 → β = 0 := by
    intro h
    funext j
    have := hb_order_coord β j
    simp only [Pi.zero_apply]
    omega
  split_ifs with h0 h1
  · have hr : HBRadialSquare 6 γ = 0 := by
      unfold HBRadialSquare
      rw [Finset.sum_apply']
      apply Finset.sum_eq_zero
      intro j _
      have hne : (fun l => 2 * HBUnitIndex j l) ≠ γ := by
        intro he
        have := hb_radial_index_order j
        rw [he] at this
        omega
      simp [HBMonomial, hne]
    rw [hzero h0]
    simp [HBOne, hr]
    rfl
  · have hr : (∑ j : Fin 6, HBMonomial (fun l => β l + 2 * HBUnitIndex j l)) γ = 0 := by
      rw [Finset.sum_apply']
      apply Finset.sum_eq_zero
      intro j _
      have hne : (fun l => β l + 2 * HBUnitIndex j l) ≠ γ := by
        intro he
        have ho := hb_order_add_local β (fun l => 2 * HBUnitIndex j l)
        rw [he, h1, hb_radial_index_order] at ho
        omega
      simp [HBMonomial, hne]
    rw [Finsupp.sub_apply, Finsupp.smul_apply, hr, smul_zero, sub_zero]
  · rfl

lemma hb6_basis_independent (e : Fin 924 ≃ HB6Index) :
    LinearIndependent ℝ (HB6Basis e) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hc0 (r : Fin 924) (hr : HBOrder (HB6Exponent (e r)) ≤ 1) : c r = 0 := by
    have he := congrArg (fun p : HBPoly 6 => p (HB6Exponent (e r))) hc
    simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply, HB6Basis,
      hb6_phi_low_coeff _ _ hr, HBMonomial, Finsupp.single_apply] at he
    have h (s : Fin 924) : HB6Exponent (e s) = HB6Exponent (e r) ↔ s = r :=
      ⟨fun hh => e.injective (hb6_exponent_injective hh), fun hh => congrArg (fun t => HB6Exponent (e t)) hh⟩
    simp_rw [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at he
    exact he
  intro r
  by_cases hr : HBOrder (HB6Exponent (e r)) ≤ 1
  · exact hc0 r hr
  · have he := congrArg (fun p : HBPoly 6 => p (HB6Exponent (e r))) hc
    simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at he
    have h (s : Fin 924) : c s * HB6Basis e s (HB6Exponent (e r)) = if s = r then c r else 0 := by
      by_cases hs : HBOrder (HB6Exponent (e s)) ≤ 1
      · have hn : s ≠ r := fun h => hr (h ▸ hs)
        rw [hc0 s hs, zero_mul, if_neg hn]
      · have hne : HB6Exponent (e s) = HB6Exponent (e r) ↔ s = r :=
          ⟨fun hh => e.injective (hb6_exponent_injective hh), fun hh => congrArg (fun t => HB6Exponent (e t)) hh⟩
        have h0 : HBOrder (HB6Exponent (e s)) ≠ 0 := by omega
        have h1 : HBOrder (HB6Exponent (e s)) ≠ 1 := by omega
        simp [HB6Basis, HB6Phi, h0, h1, HBMonomial, Finsupp.single_apply, hne, mul_ite]
        split_ifs with hsr
        · rw [hsr]
        · rfl
    simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, if_true] at he
    exact he

lemma hb6_basis_properties (e : Fin 924 ≃ HB6Index) : HB6BasisProperties e := by
  classical
  have hd (s : Fin 924) : HBDegreeLE 6 (HB6Basis e s) :=
    hb6_phi_degree _ (hb6_exponent_degree (e s))
  have hi := hb6_basis_independent e
  refine ⟨hd, hi, ?_⟩
  intro p hp
  let f : (Fin 924 → ℝ) →ₗ[ℝ] (Fin 924 → ℝ) :=
    { toFun := fun c r => (∑ s : Fin 924, c s • HB6Basis e s) (HB6Exponent (e r))
      map_add' := by
        intro c d
        funext j
        simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        funext j
        simp [Pi.smul_apply, smul_smul, Finset.mul_sum, mul_assoc] }
  have hf (c : Fin 924 → ℝ) (r : Fin 924) : f c r = (∑ s : Fin 924, c s • HB6Basis e s) (HB6Exponent (e r)) := by
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
  have hdeg (c : Fin 924 → ℝ) : HBDegreeLE 6 (∑ s : Fin 924, c s • HB6Basis e s) :=
    hb_degree_sum _ _ fun s _ => hb_degree_smul (hd s) _
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hz : ∑ s : Fin 924, c s • HB6Basis e s = 0 := by
      ext β
      by_contra hne
      have h := hdeg c β (by simpa using hne)
      obtain ⟨b, hb⟩ := hb6_exponent_exists β h
      have he := congrFun hc (e.symm b)
      rw [hf] at he
      simp only [Pi.zero_apply] at he
      rw [e.apply_symm_apply, hb] at he
      exact hne (by simpa using he)
    funext r
    exact (Fintype.linearIndependent_iff.mp hi) c hz r
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.mp hinj) (fun r => p (HB6Exponent (e r)))
  refine ⟨c, ?_, ?_⟩
  · ext β
    by_cases hβ : HBOrder β ≤ 6
    · obtain ⟨b, hb⟩ := hb6_exponent_exists β hβ
      have he := congrFun hc (e.symm b)
      rw [hf] at he
      rw [e.apply_symm_apply, hb] at he
      exact he.symm
    · have hp0 : p β = 0 := by by_contra h; exact hβ (hp β h)
      have hc0 : (∑ s : Fin 924, c s • HB6Basis e s) β = 0 := by
        by_contra h
        exact hβ (hdeg c β h)
      rw [hp0, hc0]
  · intro d hd'
    apply hinj
    funext r
    rw [hf, hf]
    rw [← hd']
    rw [← hf]
    exact (congrFun hc r).symm

lemma hb6_length_pos {x a : HBPoint 6} (h : x ≠ a) : 0 < HB6SquaredLength (x-a) := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ a j := by
    by_contra! he
    exact h (funext he)
  unfold HB6SquaredLength
  apply lt_of_lt_of_le (show 0 < ((x-a) j)^2 by
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hj))
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

lemma hb6_length_line (x a : HBPoint 6) (j : Fin 6) (t : ℝ) :
    HB6SquaredLength ((fun l => x l + if l = j then t else 0) - a) =
      HB6SquaredLength (x-a) + 2 * (x j - a j) * t + t^2 := by
  classical
  unfold HB6SquaredLength
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have he : (∑ l ∈ Finset.univ.erase j, ((fun l => x l + if l = j then t else 0) - a) l ^ 2) =
      ∑ l ∈ Finset.univ.erase j, ((x-a) l)^2 := by
    apply Finset.sum_congr rfl
    intro l hl
    simp [Finset.ne_of_mem_erase hl]
  rw [he]
  simp only [Pi.sub_apply, if_true]
  ring

lemma hb6_weight_partial (x a : HBPoint 6) (j : Fin 6) (h : x ≠ a) :
    HBPartial j (HB6PowerWeight a) x =
      -4 * (x j - a j) / (HB6SquaredLength (x-a))^3 := by
  unfold HBPartial HB6PowerWeight
  simp_rw [hb6_length_line]
  let A := HB6SquaredLength (x-a)
  let b := x j - a j
  have hA : A ≠ 0 := (hb6_length_pos h).ne'
  have hd : HasDerivAt (fun t : ℝ => A + 2*b*t + t^2) (2*b) 0 := by
    convert ((hasDerivAt_const (0 : ℝ) A).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (2*b))).add
      ((hasDerivAt_id (0 : ℝ)).pow 2) using 1 <;> simp [Pi.add_apply, Pi.pow_apply, id] <;> try ring
    funext t
    simp [Pi.add_apply, Pi.pow_apply, id]
  have hpow : HasDerivAt (fun t : ℝ => (A + 2*b*t + t^2)^2) (2*A*(2*b)) 0 := by
    convert hd.pow 2 using 1 <;> simp
  have hh := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hpow (by simpa using pow_ne_zero 2 hA)
  change deriv ((fun _ : ℝ => (1 : ℝ)) / fun t => (A + 2*b*t + t^2)^2) 0 = -4*b/A^3
  rw [hh.deriv]
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, zero_sub, one_mul]
  field_simp [hA]
  ring

lemma hb6_weight_second (x a : HBPoint 6) (j : Fin 6) (h : x ≠ a) :
    HBPartial j (HBPartial j (HB6PowerWeight a)) x =
      -4 / (HB6SquaredLength (x-a))^3 +
        24 * (x j-a j)^2 / (HB6SquaredLength (x-a))^4 := by
  classical
  let A := HB6SquaredLength (x-a)
  let b := x j - a j
  have hA : A ≠ 0 := (hb6_length_pos h).ne'
  change deriv (fun t : ℝ => HBPartial j (HB6PowerWeight a) (fun l => x l + if l = j then t else 0)) 0 = _
  have he : (fun t : ℝ => HBPartial j (HB6PowerWeight a)
        (fun l => x l + if l = j then t else 0)) =ᶠ[nhds 0]
      (fun t : ℝ => -4 * (b+t) / (A+2*b*t+t^2)^3) := by
    have hc : Continuous (fun t : ℝ => fun l : Fin 6 => x l + if l = j then t else 0) := by
      apply continuous_pi
      intro l
      split_ifs <;> fun_prop
    have hm : ∀ᶠ t : ℝ in nhds 0, (fun l : Fin 6 => x l + if l = j then t else 0) ≠ a := by
      change (fun t : ℝ => fun l : Fin 6 => x l + if l = j then t else 0) ⁻¹' ({a} : Set (HBPoint 6))ᶜ ∈ nhds 0
      apply hc.continuousAt.preimage_mem_nhds
      have hh : (fun l : Fin 6 => x l + if l = j then (0 : ℝ) else 0) ∈ ({a} : Set (HBPoint 6))ᶜ := by
        simpa using h
      exact isOpen_compl_singleton.mem_nhds hh
    filter_upwards [hm] with t ht
    rw [hb6_weight_partial _ _ _ ht, hb6_length_line]
    simp only [if_pos rfl]
    dsimp [A,b]
    ring
  rw [Filter.EventuallyEq.deriv_eq he]
  have hd : HasDerivAt (fun t : ℝ => A+2*b*t+t^2) (2*b) 0 := by
    convert ((hasDerivAt_const (0 : ℝ) A).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (2*b))).add
      ((hasDerivAt_id (0 : ℝ)).pow 2) using 1 <;> simp [Pi.add_apply, Pi.pow_apply, id] <;> try ring
    funext t
    simp [Pi.add_apply, Pi.pow_apply, id]
  have hpow : HasDerivAt (fun t : ℝ => (A+2*b*t+t^2)^3) (3*A^2*(2*b)) 0 := by
    convert hd.pow 3 using 1 <;> simp
  have hn : HasDerivAt (fun t : ℝ => -4*(b+t)) (-4) 0 := by
    convert ((hasDerivAt_const (0 : ℝ) b).add (hasDerivAt_id (0 : ℝ))).const_mul (-4) using 1 <;> simp [Pi.add_apply, id] <;> ring
  have hh := hn.div hpow (by simpa using pow_ne_zero 3 hA)
  change deriv ((fun t : ℝ => -4*(b+t)) / fun t => (A+2*b*t+t^2)^3) 0 = -4 / A^3 + 24*b^2 / A^4
  rw [hh.deriv]
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  field_simp [hA]
  ring

lemma hb6_weight_harmonic (x a : HBPoint 6) (h : x ≠ a) :
    HBLaplacianFunction (HB6PowerWeight a) x = 0 := by
  unfold HBLaplacianFunction
  simp_rw [hb6_weight_second x a _ h]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  change 6 * (-4 / (HB6SquaredLength (x-a))^3) +
      24 * HB6SquaredLength (x-a) / (HB6SquaredLength (x-a))^4 = 0
  field_simp [(hb6_length_pos h).ne']
  ring

lemma hb_pair_eval_monomial_zero {d : ℕ} (q : HBPoly d) (β : HBMultiIndex d) :
    HBPair q (HBEval (HBMonomial β)) 0 = q β * ∏ j, ((β j).factorial : ℝ) := by
  have he : HBEval (HBMonomial β) = fun x => ∏ j, (x j - (0 : HBPoint d) j)^β j := by
    funext x
    simp [hb_eval_monomial]
  rw [he, hb_pair_centered_monomial]

lemma hb6_dual_separate (e : Fin 924 ≃ HB6Index) (q : HBPoly 6)
    (hq : HBDegreeLE 6 q) (h : ∀ r, HBPair q (HBEval (HB6Basis e r)) 0 = 0) : q = 0 := by
  ext β
  by_contra hn
  have hd := hq β (by simpa using hn)
  obtain ⟨c, hc, _⟩ := (hb6_basis_properties e).2.2 (HBMonomial β) (hb_monomial_degree β 6 hd)
  have he := hb_pair_eval_monomial_zero q β
  rw [hc, ← hb_observation_linear_aux] at he
  simp only [map_sum, map_smul, hb_observation_linear_aux, h, smul_zero, Finset.sum_const_zero] at he
  exact hn (by simpa using (mul_eq_zero.mp he.symm).resolve_right (hb_factorial_ne_zero β))

lemma hb6_dual_eval_unique (e : Fin 924 ≃ HB6Index) (y : Fin 924 → ℝ) :
    ∃! q : HBPoly 6, HBDegreeLE 6 q ∧ ∀ r, HBPair q (HBEval (HB6Basis e r)) 0 = y r := by
  classical
  let f : (Fin 924 → ℝ) →ₗ[ℝ] (Fin 924 → ℝ) :=
    { toFun := fun c r => HBPair (∑ s : Fin 924, c s • HB6Basis e s) (HBEval (HB6Basis e r)) 0
      map_add' := by
        intro c d
        funext r
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ← hb_pair_linear_apply, map_add]
      map_smul' := by
        intro a c
        funext r
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← hb_pair_linear_apply, map_smul, smul_eq_mul, RingHom.id_apply] }
  have hf (c : Fin 924 → ℝ) (r : Fin 924) :
      f c r = HBPair (∑ s : Fin 924, c s • HB6Basis e s) (HBEval (HB6Basis e r)) 0 := by
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
  have hdeg (c : Fin 924 → ℝ) : HBDegreeLE 6 (∑ s : Fin 924, c s • HB6Basis e s) :=
    hb_degree_sum _ _ fun s _ => hb_degree_smul ((hb6_basis_properties e).1 s) _
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hz := hb6_dual_separate e _ (hdeg c) (fun r => by
      rw [← hf]
      exact congrFun hc r)
    funext r
    exact (Fintype.linearIndependent_iff.mp (hb6_basis_independent e)) c hz r
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.mp hinj) y
  refine ⟨∑ s : Fin 924, c s • HB6Basis e s, ⟨hdeg c, fun r => by rw [← hf, hc]⟩, ?_⟩
  rintro q ⟨hq, ho⟩
  obtain ⟨d, hd, _⟩ := (hb6_basis_properties e).2.2 q hq
  have he : f d = y := by
    funext r
    rw [hf, ← hd, ho]
  have hdc := hinj (he.trans hc.symm)
  rw [hd, hdc]

lemma hb6_dual_exists_unique (e : Fin 924 ≃ HB6Index) :
    ∃! qs : Fin 924 → HBPoly 6, HB6DualTuple e qs := by
  classical
  choose q hq hu using fun s : Fin 924 =>
    hb6_dual_eval_unique e (fun r => if s = r then 1 else 0)
  exact ⟨q, ⟨fun s => (hq s).1, fun s => (hq s).2⟩, fun v hv =>
    funext fun s => hu s (v s) ⟨hv.1 s, hv.2 s⟩⟩

lemma hb6_dual_independent (e : Fin 924 ≃ HB6Index) (qs : Fin 924 → HBPoly 6)
    (hq : HB6DualTuple e qs) : LinearIndependent ℝ qs := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc r
  have he := congrArg (hb_pair_linear (HBEval (HB6Basis e r)) 0) hc
  simp only [map_sum, map_smul, map_zero, hb_pair_linear_apply, hq.2, smul_eq_mul] at he
  simpa [mul_ite] using he

lemma hb6_dual_coordinates (e : Fin 924 ≃ HB6Index) (qs : Fin 924 → HBPoly 6)
    (hq : HB6DualTuple e qs) (p : HBPoly 6) (c : Fin 924 → ℝ)
    (hp : p = ∑ s : Fin 924, c s • HB6Basis e s) (r : Fin 924) :
    HBPair (qs r) (HBEval p) 0 = c r := by
  classical
  rw [hp, ← hb_observation_linear_aux]
  simp only [map_sum, map_smul, hb_observation_linear_aux, hq.2, smul_eq_mul]
  simp [mul_ite]

lemma hb_pair_monomial_eval_zero {d : ℕ} (β : HBMultiIndex d) (p : HBPoly d) :
    HBPair (HBMonomial β) (HBEval p) 0 = p β * ∏ j, ((β j).factorial : ℝ) := by
  classical
  rw [← hb_observation_linear_aux, Finsupp.linearCombination_apply, Finsupp.sum]
  have he (γ : HBMultiIndex d) : HBPair (HBMonomial β) (fun x => ∏ j, x j ^ γ j) 0 =
      (HBMonomial β) γ * ∏ j, ((γ j).factorial : ℝ) := by
    rw [← hb_pair_eval_monomial_zero]
    congr 1
    funext x
    exact (hb_eval_monomial γ x).symm
  simp_rw [he, HBMonomial, Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single β]
  · simp [mul_assoc]
  · intro γ _ h
    simp [Ne.symm h]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

lemma hb6_radial_coeff (j : Fin 6) :
    HBRadialSquare 6 (fun l => 2 * HBUnitIndex j l) = 1 := by
  classical
  unfold HBRadialSquare
  rw [Finset.sum_apply', Finset.sum_eq_single j]
  · simp [HBMonomial]
  · intro k _ hk
    have hne : (fun l => 2 * HBUnitIndex k l) ≠ (fun l => 2 * HBUnitIndex j l) := by
      intro h
      have he := congrFun h j
      simp [HBUnitIndex, Ne.symm hk] at he
    simp [HBMonomial, hne]
  · simp

lemma hb6_phi_zero_coefficient (β : HBMultiIndex 6) :
    HB6Phi β 0 = HBMonomial β 0 :=
  hb6_phi_low_coeff β 0 (by simp [HBOrder])

lemma hb6_phi_quadratic_coefficient (β : HBMultiIndex 6) (j : Fin 6) :
    HB6Phi β (fun l => 2 * HBUnitIndex j l) =
      HBMonomial β (fun l => 2 * HBUnitIndex j l) - (2/3 : ℝ) * HBMonomial β 0 := by
  classical
  let γ : HBMultiIndex 6 := fun l => 2 * HBUnitIndex j l
  have hγ : HBOrder γ = 2 := hb_radial_index_order j
  have hne : (0 : HBMultiIndex 6) ≠ γ := by
    intro h
    rw [← h] at hγ
    simp [HBOrder] at hγ
  change HB6Phi β γ = HBMonomial β γ - (2/3 : ℝ) * HBMonomial β 0
  unfold HB6Phi
  split_ifs with h0 h1
  · have hb : β = 0 := by
      funext l
      have := hb_order_coord β l
      simp only [Pi.zero_apply]
      omega
    rw [hb, HBOne, Finsupp.sub_apply, Finsupp.smul_apply, hb6_radial_coeff j]
    simp [HBMonomial, hne]
    change (Finsupp.single (0 : HBMultiIndex 6) (1 : ℝ)) γ = 0
    simp [hne]
  · have hb : β ≠ 0 := by
      intro h
      rw [h] at h1
      simp [HBOrder] at h1
    have hz : (∑ k : Fin 6, HBMonomial (fun l => β l + 2 * HBUnitIndex k l)) γ = 0 := by
      rw [Finset.sum_apply']
      apply Finset.sum_eq_zero
      intro k _
      have hn : (fun l => β l + 2 * HBUnitIndex k l) ≠ γ := by
        intro h
        have he := hb_order_add_local β (fun l => 2 * HBUnitIndex k l)
        rw [h, hγ, h1, hb_radial_index_order] at he
        omega
      simp [HBMonomial, hn]
    rw [Finsupp.sub_apply, Finsupp.smul_apply, hz, smul_zero, sub_zero]
    simp [HBMonomial, hb]
  · have hb : β ≠ 0 := by
      intro h
      apply h0
      simp [h, HBOrder]
    simp [HBMonomial, hb]

lemma hb6_quadratic_dual (e : Fin 924 ≃ HB6Index) (qs : Fin 924 → HBPoly 6)
    (hq : HB6DualTuple e qs) (j : Fin 6) :
    ∃ s : Fin 924, HB6Exponent (e s) = (fun l => 2 * HBUnitIndex j l) ∧
      qs s = (1/2 : ℝ) • HBMonomial (fun l => 2 * HBUnitIndex j l) + (2/3 : ℝ) • HBOne 6 ∧
      ¬ HBHomogeneous (qs s) := by
  classical
  let γ : HBMultiIndex 6 := fun l => 2 * HBUnitIndex j l
  have hγ : HBOrder γ = 2 := hb_radial_index_order j
  have hne : (0 : HBMultiIndex 6) ≠ γ := by
    intro h
    rw [← h] at hγ
    simp [HBOrder] at hγ
  obtain ⟨b,hb⟩ := hb6_exponent_exists γ (by omega)
  let s := e.symm b
  have hs : HB6Exponent (e s) = γ := by
    rw [show s = e.symm b from rfl, e.apply_symm_apply, hb]
  let q := (1/2 : ℝ) • HBMonomial γ + (2/3 : ℝ) • HBOne 6
  have hd : HBDegreeLE 6 q := hb_degree_add
    (hb_degree_smul (hb_monomial_degree γ 6 (by omega)) _)
    (hb_degree_smul (hb_monomial_degree 0 6 (by simp [HBOrder])) _)
  have hfac : (∏ l : Fin 6, ((γ l).factorial : ℝ)) = 2 := by
    rw [Finset.prod_eq_single j]
    · norm_num [γ, HBUnitIndex]
    · intro l _ hl
      simp [γ, HBUnitIndex, hl]
    · simp
  have he (r : Fin 924) : HBPair q (HBEval (HB6Basis e r)) 0 = if s = r then 1 else 0 := by
    rw [show q = (1/2 : ℝ) • HBMonomial γ + (2/3 : ℝ) • HBOne 6 from rfl,
      ← hb_pair_linear_apply, map_add, map_smul, map_smul, hb_pair_linear_apply,
      hb_pair_linear_apply, HBOne, hb_pair_monomial_eval_zero, hb_pair_monomial_eval_zero, hfac]
    simp only [Pi.zero_apply, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, mul_one, smul_eq_mul,
      HB6Basis]
    change (1 / 2 * (HB6Phi (HB6Exponent (e r)) γ * 2) + 2 / 3 * HB6Phi (HB6Exponent (e r)) 0) = _
    rw [show HB6Phi (HB6Exponent (e r)) γ = _ from hb6_phi_quadratic_coefficient _ j, hb6_phi_zero_coefficient]
    change (1 / 2 * ((HBMonomial (HB6Exponent (e r)) γ - 2/3 * HBMonomial (HB6Exponent (e r)) 0) * 2) + 2/3 * HBMonomial (HB6Exponent (e r)) 0) = _
    have hn : HB6Exponent (e r) = γ ↔ s = r := by
      rw [← hs]
      exact ⟨fun h => (e.injective (hb6_exponent_injective h)).symm,
        fun h => congrArg (fun r => HB6Exponent (e r)) h.symm⟩
    simp only [HBMonomial, Finsupp.single_apply, hn]
    split_ifs <;> ring
  obtain ⟨v,hv,hu⟩ := hb6_dual_eval_unique e (fun r => if s = r then 1 else 0)
  have hqeq : qs s = q := (hu (qs s) ⟨hq.1 s, hq.2 s⟩).trans (hu q ⟨hd,he⟩).symm
  refine ⟨s, hs, hqeq, ?_⟩
  rw [hqeq]
  rintro ⟨k,hk⟩
  have hz : (fun _ : Fin 6 => (0 : ℕ)) = (0 : HBMultiIndex 6) := rfl
  have h0 : q 0 ≠ 0 := by norm_num [q, HBOne, HBMonomial, Finsupp.single_apply, Ne.symm hne, hz]
  have h2 : q γ ≠ 0 := by norm_num [q, HBOne, HBMonomial, Finsupp.single_apply, hne, hz]
  have he0 := hk 0 h0
  have he2 := hk γ h2
  simp [HBOrder] at he0
  omega

lemma hb6_degree_coupling (e : Fin 924 ≃ HB6Index) (qs : Fin 924 → HBPoly 6)
    (hq : HB6DualTuple e qs) : HB6ResidualDegreeCoupling e qs := by
  classical
  intro j
  obtain ⟨s,hs,he,hnh⟩ := hb6_quadratic_dual e qs hq j
  let γ : HBMultiIndex 6 := fun l => 2 * HBUnitIndex j l
  have hγ : HBOrder γ = 2 := hb_radial_index_order j
  have hne : (0 : HBMultiIndex 6) ≠ γ := by
    intro h
    rw [← h] at hγ
    simp [HBOrder] at hγ
  have hφ : HB6Basis e s = HBMonomial γ := by
    rw [HB6Basis, hs, HB6Phi, hγ]
    norm_num
    rfl
  change (∑ r : Fin 924, HBPair (qs r) (HBEval (HBOne 6)) 0 * HBPair (qs r) (HBEval (HBMonomial γ)) 0) = _
  simp_rw [← hφ, hq.2, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  change HBPair (qs s) (HBEval (HBMonomial (0 : HBMultiIndex 6))) 0 = _
  rw [hb_pair_eval_monomial_zero, he]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, HBOne, HBMonomial, Finsupp.single_apply,
    Ne.symm hne, if_false, if_true, mul_zero, zero_add, mul_one, Pi.zero_apply,
    Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one]
  have hz : (fun _ : Fin 6 => (0 : ℕ)) = (0 : HBMultiIndex 6) := rfl
  norm_num [hz]
  exact Ne.symm hne

lemma hb6_dual_span (e : Fin 924 ≃ HB6Index) (qs : Fin 924 → HBPoly 6)
    (hq : HB6DualTuple e qs) (p : HBPoly 6) :
    (∃ c : Fin 924 → ℝ, ∑ s, c s • qs s = p) ↔ HBDegreeLE 6 p := by
  classical
  constructor
  · rintro ⟨c,rfl⟩
    exact hb_degree_sum _ _ fun s _ => hb_degree_smul (hq.1 s) _
  · intro hp
    let c : Fin 924 → ℝ := fun s => HBPair p (HBEval (HB6Basis e s)) 0
    refine ⟨c, ?_⟩
    have hd : HBDegreeLE 6 (∑ s, c s • qs s) :=
      hb_degree_sum _ _ fun s _ => hb_degree_smul (hq.1 s) _
    apply sub_eq_zero.mp
    apply hb6_dual_separate e _ (hb_degree_sub hd hp)
    intro r
    rw [← hb_pair_linear_apply, map_sub, map_sum]
    simp only [map_smul, hb_pair_linear_apply, hq.2, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact sub_self _

lemma hb6_obs_central {N : ℕ} (Ω : Set (HBPoint 6)) (a : Fin N → HBPoint 6)
    (qs : Fin 924 → HBPoly 6) (s : Fin 924) (p : HBPoly 6) :
    HBObservation (HB6Setting Ω a qs) 0 s p = HBPair (qs s) (HBEval p) 0 := by
  simp [HBObservation, HB6Setting, HB6Symbols]

lemma hb_pair_one {d : ℕ} (g : HBPoint d → ℝ) (z : HBPoint d) :
    HBPair (HBOne d) g z = g z := by
  rw [← hb_pair_linear_apply]
  change hb_pair_linear g z (Finsupp.single (0 : HBMultiIndex d) 1) = _
  simp only [hb_pair_linear, Finsupp.linearCombination_single, one_smul, HBMultiDerivative, Pi.zero_apply, HBIterate]
  simp

lemma hb6_obs_outer {N : ℕ} (Ω : Set (HBPoint 6)) (a : Fin N → HBPoint 6)
    (qs : Fin 924 → HBPoly 6) (j : Fin N) (p : HBPoly 6) :
    HBObservation (HB6Setting Ω a qs) j.succ (0 : Fin 1) p = HBEval p (a j) := by
  simp [HBObservation, HB6Setting, HB6Symbols, hb_pair_one]

lemma hb6_central_member {N : ℕ} (e : Fin 924 ≃ HB6Index) (Ω : Set (HBPoint 6))
    (a : Fin N → HBPoint 6) (qs : Fin 924 → HBPoly 6)
    (hq : HB6DualTuple e qs) (p : HBPoly 6) :
    HBMember (HB6Setting Ω a qs) 0 p ↔ HBDegreeLE 6 p := by
  rw [← hb6_dual_span e qs hq p]
  simp [HBMember, HBCombine, HB6Setting, HB6Count, HB6Symbols]
  rfl

lemma hb6_central_null {N : ℕ} (e : Fin 924 ≃ HB6Index) (Ω : Set (HBPoint 6))
    (a : Fin N → HBPoint 6) (qs : Fin 924 → HBPoly 6) (hq : HB6DualTuple e qs)
    (p : HBPoly 6) : HBNull (HB6Setting Ω a qs) 0 p ↔ p = 0 := by
  constructor
  · rintro ⟨hp, ho⟩
    obtain ⟨c,hc,_⟩ := (hb6_basis_properties e).2.2 p hp
    have hz (r : Fin 924) : c r = 0 := by
      rw [← hb6_dual_coordinates e qs hq p c hc r, ← hb6_obs_central Ω a qs r]
      exact ho r
    rw [hc]
    simp [hz]
  · rintro rfl
    exact ⟨hb_degree_zero, fun s => by rw [← hb_observation_linear_apply, map_zero]⟩

lemma hb6_central_invariant {N : ℕ} (e : Fin 924 ≃ HB6Index) (Ω : Set (HBPoint 6))
    (a : Fin N → HBPoint 6) (qs : Fin 924 → HBPoly 6) (hq : HB6DualTuple e qs) :
    HBDInvariant (HB6Setting Ω a qs) 0 := by
  intro p hp γ
  exact (hb6_central_member e Ω a qs hq _).mpr
    (hb_multi_symbol_degree γ p ((hb6_central_member e Ω a qs hq p).mp hp))

lemma hb6_assumptions {N : ℕ} (e : Fin 924 ≃ HB6Index) (Ω : Set (HBPoint 6))
    (a : Fin N → HBPoint 6) (qs : Fin 924 → HBPoly 6) (hq : HB6DualTuple e qs)
    (hai : Function.Injective a) (ha0 : ∀ j, a j ≠ 0) (hΩ : IsOpen Ω)
    (h0 : (0 : HBPoint 6) ∈ Ω) (haΩ : ∀ j, a j ∈ Ω) :
    HBAssumptions (HB6Setting Ω a qs) := by
  classical
  refine ⟨by norm_num [HB6Setting], hΩ, ?_, ?_, ?_, by norm_num [HB6Setting],
    by norm_num [HB6Setting], ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h0
    · exact haΩ j
  · intro i j h
    revert h
    refine Fin.cases ?_ (fun k => ?_) i
    · refine Fin.cases ?_ (fun l hl => ?_) j
      · intro h; rfl
      · exact (ha0 l hl.symm).elim
    · refine Fin.cases ?_ (fun l hl => ?_) j
      · intro hl
        exact (ha0 k hl).elim
      · exact congrArg Fin.succ (hai hl)
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro s
      change HBDegreeLE 6 (qs s)
      exact hq.1 s
    · intro s
      change HBDegreeLE 6 (HBOne 6)
      exact hb_monomial_degree (0 : HBMultiIndex 6) 6 (by simp [HBOrder])
  · intro i
    exact ⟨fun r => contDiffOn_const, fun x hx => zero_lt_one⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change LinearIndependent ℝ qs
      exact hb6_dual_independent e qs hq
    · have hne : HBOne 6 ≠ 0 := by simp [HBOne, HBMonomial]
      change LinearIndependent ℝ (fun s : Fin 1 => HB6Symbols qs j.succ s)
      have he : (fun s : Fin 1 => HB6Symbols qs j.succ s) = fun _ : Fin 1 => HBOne 6 := by
        funext s
        simp [HB6Symbols]
      rw [he]
      exact linearIndependent_unique_iff.mpr hne
  · intro p hp ho
    exact (hb6_central_null e Ω a qs hq p).mp ⟨hp, ho 0⟩

lemma hb6_other_unisolvent {N : ℕ} (e : Fin 924 ≃ HB6Index) (Ω : Set (HBPoint 6))
    (a : Fin N → HBPoint 6) (qs : Fin 924 → HBPoly 6)
    (hgp : HB6GeneralPosition e a) : HBOtherUnisolvent (HB6Setting Ω a qs) 0 := by
  classical
  intro p hp ho
  obtain ⟨f,hf⟩ := hgp
  obtain ⟨c,hc,_⟩ := (hb6_basis_properties e).2.2 p hp
  let M : Matrix (Fin 924) (Fin 924) ℝ := fun r s => HBEval (HB6Basis e s) (a (f r))
  have hz : M.mulVec c = 0 := by
    funext r
    have he := ho (f r).succ (Fin.succ_ne_zero _) 0
    have he' : HBEval p (a (f r)) = 0 := (hb6_obs_outer Ω a qs (f r) p).symm.trans he
    rw [hc, ← hb_eval_linear_combination, map_sum] at he'
    simp only [map_smul, hb_eval_linear_combination, smul_eq_mul] at he'
    change ∑ s, HBEval (HB6Basis e s) (a (f r)) * c s = 0
    simpa [mul_comm] using he'
  have hc0 : c = 0 := by
    have he := congrArg (fun v => M⁻¹.mulVec v) hz
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hf),
      Matrix.one_mulVec, Matrix.mulVec_zero] at he
    exact he
  rw [hc, hc0]
  simp

lemma hb6_unit_order (j : Fin 6) : HBOrder (HBUnitIndex j) = 1 := by
  classical
  simp [HBOrder, HBUnitIndex]

lemma hb6_eval_radial_square (a : HBPoint 6) : HBEval (HBRadialSquare 6) a = HB6SquaredLength a := by
  rw [← hb_eval_linear_combination, HBRadialSquare, map_sum]
  simp only [hb_eval_linear_combination, hb_eval_monomial]
  unfold HB6SquaredLength
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_eq_single j]
  · simp [HBUnitIndex]
  · intro l _ hl
    simp [HBUnitIndex, hl]
  · simp

lemma hb6_eval_phi_zero (a : HBPoint 6) :
    HBEval (HB6Phi 0) a = 1 - (2/3 : ℝ) * HB6SquaredLength a := by
  rw [HB6Phi, show HBOrder (0 : HBMultiIndex 6) = 0 by simp [HBOrder], if_pos rfl]
  rw [← hb_eval_linear_combination, map_sub, map_smul, hb_eval_linear_combination,
    hb_eval_linear_combination, hb6_eval_radial_square]
  simp [HBOne, hb_eval_monomial, smul_eq_mul]

lemma hb6_eval_phi_unit (a : HBPoint 6) (j : Fin 6) :
    HBEval (HB6Phi (HBUnitIndex j)) a = a j * (1 - (11/12 : ℝ) * HB6SquaredLength a) := by
  rw [HB6Phi, hb6_unit_order, if_neg (by decide : (1 : ℕ) ≠ 0), if_pos rfl]
  rw [← hb_eval_linear_combination, map_sub, map_smul, map_sum, hb_eval_linear_combination]
  simp only [hb_eval_linear_combination, hb_eval_monomial, pow_add, Finset.prod_mul_distrib,
    smul_eq_mul, ← Finset.mul_sum]
  have h1 : (∏ l : Fin 6, a l ^ HBUnitIndex j l) = a j := by
    rw [Finset.prod_eq_single j]
    · simp [HBUnitIndex]
    · intro l _ hl
      simp [HBUnitIndex, hl]
    · simp
  have h2 (k : Fin 6) : (∏ l : Fin 6, a l ^ (2*HBUnitIndex k l)) = (a k)^2 := by
    rw [Finset.prod_eq_single k]
    · simp [HBUnitIndex]
    · intro l _ hl
      simp [HBUnitIndex, hl]
    · simp
  rw [h1]
  simp_rw [h2]
  unfold HB6SquaredLength
  ring

lemma hb6_eval_phi_quadratic (a : HBPoint 6) (j : Fin 6) :
    HBEval (HB6Phi (fun l => 2 * HBUnitIndex j l)) a = (a j)^2 := by
  rw [HB6Phi, hb_radial_index_order, if_neg (by decide : (2 : ℕ) ≠ 0),
    if_neg (by decide : (2 : ℕ) ≠ 1), hb_eval_monomial]
  rw [Finset.prod_eq_single j]
  · simp [HBUnitIndex]
  · intro l _ hl
    simp [HBUnitIndex, hl]
  · simp

noncomputable def hb6_kernel_poly (e : Fin 924 ≃ HB6Index) (a : HBPoint 6) : HBPoly 6 :=
  ∑ s : Fin 924, HBEval (HB6Basis e s) a • HB6Basis e s

lemma hb6_kernel_poly_eval (e : Fin 924 ≃ HB6Index) (a : HBPoint 6) :
    HBEval (hb6_kernel_poly e a) = fun x => HB6Kernel e x a := by
  funext x
  rw [← hb_eval_linear_combination, hb6_kernel_poly, map_sum]
  simp only [map_smul, hb_eval_linear_combination, smul_eq_mul, HB6Kernel]
  apply Finset.sum_congr rfl
  intro s _
  ring

lemma hb6_kernel_low_coeff (e : Fin 924 ≃ HB6Index) (a : HBPoint 6) (β : HBMultiIndex 6)
    (hβ : HBOrder β ≤ 1) : hb6_kernel_poly e a β = HBEval (HB6Phi β) a := by
  classical
  obtain ⟨b,hb⟩ := hb6_exponent_exists β (hβ.trans (by decide))
  let r := e.symm b
  have hr : HB6Exponent (e r) = β := by rw [show r = e.symm b from rfl, e.apply_symm_apply, hb]
  have hn (s : Fin 924) : HB6Exponent (e s) = β ↔ s = r := by
    rw [← hr]
    exact ⟨fun h => e.injective (hb6_exponent_injective h),
      fun h => congrArg (fun s => HB6Exponent (e s)) h⟩
  unfold hb6_kernel_poly
  simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
  have he (s : Fin 924) : HB6Basis e s β = if s = r then 1 else 0 := by
    rw [HB6Basis, hb6_phi_low_coeff _ _ hβ]
    simp [HBMonomial, Finsupp.single_apply, hn]
  simp_rw [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [HB6Basis, hr]

lemma hb6_kernel_quad_coeff (e : Fin 924 ≃ HB6Index) (a : HBPoint 6) (j : Fin 6) :
    hb6_kernel_poly e a (fun l => 2 * HBUnitIndex j l) =
      (a j)^2 - (2/3 : ℝ) * (1-(2/3 : ℝ)*HB6SquaredLength a) := by
  classical
  let γ : HBMultiIndex 6 := fun l => 2 * HBUnitIndex j l
  have hγ : HBOrder γ = 2 := hb_radial_index_order j
  obtain ⟨b,hb⟩ := hb6_exponent_exists γ (by omega)
  let r := e.symm b
  have hr : HB6Exponent (e r) = γ := by rw [show r = e.symm b from rfl, e.apply_symm_apply, hb]
  have hn (s : Fin 924) : HB6Exponent (e s) = γ ↔ s = r := by
    rw [← hr]
    exact ⟨fun h => e.injective (hb6_exponent_injective h),
      fun h => congrArg (fun s => HB6Exponent (e s)) h⟩
  rw [show (fun l => 2 * HBUnitIndex j l) = γ from rfl]
  unfold hb6_kernel_poly
  simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
  have he (s : Fin 924) : HB6Basis e s γ =
      (if s = r then 1 else 0) - (2/3 : ℝ) * HB6Basis e s 0 := by
    simp only [HB6Basis]
    rw [show HB6Phi (HB6Exponent (e s)) γ = _ from hb6_phi_quadratic_coefficient _ j, hb6_phi_zero_coefficient]
    change HBMonomial (HB6Exponent (e s)) γ - 2/3 * HBMonomial (HB6Exponent (e s)) 0 = _
    simp [HBMonomial, Finsupp.single_apply, hn]
  simp_rw [he, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hsum : (∑ s : Fin 924, HBEval (HB6Basis e s) a * (2/3 * HB6Basis e s 0)) =
      (2/3 : ℝ) * hb6_kernel_poly e a 0 := by
    unfold hb6_kernel_poly
    rw [Finset.sum_apply', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Finsupp.smul_apply, smul_eq_mul]
    ring
  rw [hsum, hb6_kernel_low_coeff _ _ _ (by simp [HBOrder]), hb6_eval_phi_zero, HB6Basis, hr]
  rw [show γ = (fun l => 2 * HBUnitIndex j l) from rfl, hb6_eval_phi_quadratic]
  ring

lemma hb6_pair_partial (j : Fin 6) (g : HBPoint 6 → ℝ) (x : HBPoint 6) :
    HBPair (HBMonomial (HBUnitIndex j)) g x = HBPartial j g x := by
  rw [← hb_pair_linear_apply]
  change hb_pair_linear g x (Finsupp.single (HBUnitIndex j) 1) = _
  simp only [hb_pair_linear, Finsupp.linearCombination_single, one_smul]
  fin_cases j <;> simp [HBMultiDerivative, List.ofFn_succ, HBUnitIndex, HBIterate]

lemma hb6_pair_second_partial (j : Fin 6) (g : HBPoint 6 → ℝ) (x : HBPoint 6) :
    HBPair (HBMonomial (fun l => 2 * HBUnitIndex j l)) g x = HBPartial j (HBPartial j g) x := by
  rw [← hb_pair_linear_apply]
  change hb_pair_linear g x (Finsupp.single (fun l => 2 * HBUnitIndex j l) 1) = _
  simp only [hb_pair_linear, Finsupp.linearCombination_single, one_smul]
  fin_cases j <;> simp [HBMultiDerivative, List.ofFn_succ, HBUnitIndex, HBIterate]

lemma hb6_kernel_zero (e : Fin 924 ≃ HB6Index) (a : HBPoint 6) :
    HB6Kernel e 0 a = 1-(2/3 : ℝ)*HB6SquaredLength a := by
  rw [← show HBEval (hb6_kernel_poly e a) 0 = HB6Kernel e 0 a by
    exact congrFun (hb6_kernel_poly_eval e a) 0]
  have he := hb_pair_monomial_eval_zero (0 : HBMultiIndex 6) (hb6_kernel_poly e a)
  have he' : HBPair (HBMonomial (0 : HBMultiIndex 6)) (HBEval (hb6_kernel_poly e a)) 0 =
      HBEval (hb6_kernel_poly e a) 0 := hb_pair_one _ _
  rw [he'] at he
  simp only [Pi.zero_apply, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, mul_one] at he
  rw [he]
  rw [hb6_kernel_low_coeff _ _ _ (by simp [HBOrder]), hb6_eval_phi_zero]

lemma hb6_kernel_partial (e : Fin 924 ≃ HB6Index) (a : HBPoint 6) (j : Fin 6) :
    HBPartial j (fun x => HB6Kernel e x a) 0 =
      a j * (1-(11/12 : ℝ)*HB6SquaredLength a) := by
  rw [← hb6_kernel_poly_eval, ← hb6_pair_partial, hb_pair_monomial_eval_zero]
  have hfac : ∏ l : Fin 6, ((HBUnitIndex j l).factorial : ℝ) = 1 := by
    apply Finset.prod_eq_one
    intro l _
    by_cases h : l = j <;> simp [HBUnitIndex, h]
  rw [hfac, mul_one, hb6_kernel_low_coeff _ _ _ (hb6_unit_order j).le, hb6_eval_phi_unit]

lemma hb6_kernel_laplacian (e : Fin 924 ≃ HB6Index) (a : HBPoint 6) :
    HBLaplacianFunction (fun x => HB6Kernel e x a) 0 =
      -8 + (22/3 : ℝ)*HB6SquaredLength a := by
  unfold HBLaplacianFunction
  rw [← hb6_kernel_poly_eval]
  simp_rw [← hb6_pair_second_partial, hb_pair_monomial_eval_zero, hb6_kernel_quad_coeff]
  have hfac (j : Fin 6) : ∏ l : Fin 6, (((2 * HBUnitIndex j l).factorial : ℕ) : ℝ) = 2 := by
    rw [Finset.prod_eq_single j]
    · simp [HBUnitIndex]
    · intro l _ hl
      simp [HBUnitIndex, hl]
    · simp
  simp_rw [hfac, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  unfold HB6SquaredLength
  ring

lemma hb_partial_mul_local {d : ℕ} (j : Fin d) (f g : HBPoint d → ℝ) (x : HBPoint d)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    HBPartial j (fun z => f z * g z) x = HBPartial j f x * g x + f x * HBPartial j g x := by
  have hfg : DifferentiableAt ℝ (fun z => f z * g z) x := hf.mul hg
  rw [hb_partial_fderiv _ _ _ hfg, hb_partial_fderiv _ _ _ hf,
    hb_partial_fderiv _ _ _ hg, fderiv_fun_mul hf hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma hb_partial_add_local {d : ℕ} (j : Fin d) (f g : HBPoint d → ℝ) (x : HBPoint d)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    HBPartial j (fun z => f z + g z) x = HBPartial j f x + HBPartial j g x := by
  have hfg : DifferentiableAt ℝ (fun z => f z + g z) x := hf.add hg
  rw [hb_partial_fderiv _ _ _ hfg, hb_partial_fderiv _ _ _ hf,
    hb_partial_fderiv _ _ _ hg, fderiv_fun_add hf hg]
  rfl

lemma hb_partial_second_mul {d : ℕ} (j : Fin d) {U : Set (HBPoint d)} (hU : IsOpen U)
    (f g : HBPoint d → ℝ) (hf : ∀ n : ℕ, ContDiffOn ℝ n f U)
    (hg : ∀ n : ℕ, ContDiffOn ℝ n g U) (x : HBPoint d) (hx : x ∈ U) :
    HBPartial j (HBPartial j (fun z => f z * g z)) x =
      HBPartial j (HBPartial j f) x * g x +
      2 * HBPartial j f x * HBPartial j g x + f x * HBPartial j (HBPartial j g) x := by
  have he : Set.EqOn (HBPartial j (fun z => f z * g z))
      (fun z => HBPartial j f z * g z + f z * HBPartial j g z) U :=
    fun z hz => hb_partial_mul_local j f g z
      (hb_smooth_differentiable hU hf hz) (hb_smooth_differentiable hU hg hz)
  rw [hb_partial_congr hU he j hx]
  have hpf := hb_smooth_differentiable hU (hb_partial_smooth hU hf j) hx
  have hpg := hb_smooth_differentiable hU (hb_partial_smooth hU hg j) hx
  have hdf := hb_smooth_differentiable hU hf hx
  have hdg := hb_smooth_differentiable hU hg hx
  rw [hb_partial_add_local j (fun z => HBPartial j f z * g z) (fun z => f z * HBPartial j g z) x (hpf.mul hdg) (hdf.mul hpg),
    hb_partial_mul_local j (HBPartial j f) g x hpf hdg, hb_partial_mul_local j f (HBPartial j g) x hdf hpg]
  ring

lemma hb6_weight_smooth (a : HBPoint 6) (n : ℕ) :
    ContDiffOn ℝ n (HB6PowerWeight a) ({a} : Set (HBPoint 6))ᶜ := by
  unfold HB6PowerWeight
  apply ContDiffOn.div contDiffOn_const
  · apply ContDiffOn.pow
    unfold HB6SquaredLength
    apply ContDiffOn.sum
    intro j _
    exact ((contDiff_apply ℝ (fun _ : Fin 6 => ℝ) j).sub contDiff_const |>.pow 2).contDiffOn
  · intro x hx
    exact pow_ne_zero 2 (hb6_length_pos (by simpa using hx)).ne'

lemma hb6_kernel_smooth (e : Fin 924 ≃ HB6Index) (a : HBPoint 6) (n : ℕ) :
    ContDiff ℝ n (fun x => HB6Kernel e x a) := by
  rw [← hb6_kernel_poly_eval]
  exact hb_eval_smooth _ _

lemma hb6_weight_zero (a : HBPoint 6) :
    HB6PowerWeight a 0 = 1 / (HB6SquaredLength a)^2 := by
  simp [HB6PowerWeight, HB6SquaredLength, Pi.sub_apply, Pi.zero_apply, neg_sq]

lemma hb6_weight_partial_zero (a : HBPoint 6) (ha : a ≠ 0) (j : Fin 6) :
    HBPartial j (HB6PowerWeight a) 0 = 4 * a j / (HB6SquaredLength a)^3 := by
  rw [hb6_weight_partial 0 a j (Ne.symm ha)]
  simp [HB6SquaredLength, Pi.sub_apply, Pi.zero_apply, neg_sq]

lemma hb6_kernel_product (e : Fin 924 ≃ HB6Index) (a : HBPoint 6) (ha : a ≠ 0) :
    HBLaplacianFunction (fun x => HB6PowerWeight a x * HB6Kernel e x a) 0 =
      (-8+(22/3 : ℝ)*HB6SquaredLength a)/(HB6SquaredLength a)^2 +
      8*(1-(11/12 : ℝ)*HB6SquaredLength a)/(HB6SquaredLength a)^2 := by
  have hA : HB6SquaredLength a ≠ 0 := by
    have h := hb6_length_pos (x := a) (a := 0) ha
    simpa using h.ne'
  have h0 : (0 : HBPoint 6) ∈ ({a} : Set (HBPoint 6))ᶜ := by simpa using Ne.symm ha
  unfold HBLaplacianFunction
  simp_rw [hb_partial_second_mul _ isOpen_compl_singleton _ _ (hb6_weight_smooth a)
    (fun n => (hb6_kernel_smooth e a n).contDiffOn) 0 h0]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [show ∑ j : Fin 6, HBPartial j (HBPartial j (HB6PowerWeight a)) 0 =
      HBLaplacianFunction (HB6PowerWeight a) 0 from rfl,
    hb6_weight_harmonic 0 a (Ne.symm ha), zero_mul, zero_add]
  rw [show ∑ j : Fin 6, HBPartial j (HBPartial j (fun x => HB6Kernel e x a)) 0 =
      HBLaplacianFunction (fun x => HB6Kernel e x a) 0 from rfl, hb6_kernel_laplacian,
    hb6_weight_zero]
  have he (j : Fin 6) : 2 * HBPartial j (HB6PowerWeight a) 0 *
      HBPartial j (fun x => HB6Kernel e x a) 0 =
      (8*(1-(11/12 : ℝ)*HB6SquaredLength a)/(HB6SquaredLength a)^3) * (a j)^2 := by
    rw [hb6_weight_partial_zero a ha, hb6_kernel_partial]
    ring
  simp_rw [he, ← Finset.mul_sum]
  change 8*(1-(11/12 : ℝ)*HB6SquaredLength a)/(HB6SquaredLength a)^3 *
    HB6SquaredLength a + 1/(HB6SquaredLength a)^2 * (-8+(22/3 : ℝ)*HB6SquaredLength a) = _
  field_simp [hA]
  ring

lemma hb6_kernel_identities (e : Fin 924 ≃ HB6Index) (a : HBPoint 6) (ha : a ≠ 0) :
    HB6KernelIdentities e a := by
  unfold HB6KernelIdentities
  refine ⟨hb6_kernel_zero e a, hb6_kernel_partial e a, hb6_kernel_laplacian e a,
      hb6_weight_zero a, hb6_weight_partial_zero a ha, fun x hx => hb6_weight_harmonic x a hx,
      hb6_kernel_product e a ha, ?_⟩
  rw [hb6_kernel_product e a ha]
  ring

lemma hb_fit_normal_general (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S)
    {x : HBPoint S.d} (hx : x ∈ S.Ω) (hn : ∀ i, x ≠ S.nodes i)
    (v : HBPoly S.d) (hv : HBDegreeLE S.m v) :
    ∑ o : HBRow S, HBWeight S o.1 x *
      (HBObservation S o.1 o.2 (hb_fit S y x) - y o.1 o.2) *
      HBObservation S o.1 o.2 v = 0 := by
  classical
  let L : HBPoly S.d →ₗ[ℝ] ℝ :=
    ∑ o : HBRow S, (HBWeight S o.1 x *
      (HBObservation S o.1 o.2 (hb_fit S y x) - y o.1 o.2)) • hb_observation_linear S o.1 o.2
  have hL (p : HBPoly S.d) : L p = ∑ o : HBRow S, HBWeight S o.1 x *
      (HBObservation S o.1 o.2 (hb_fit S y x) - y o.1 o.2) *
      HBObservation S o.1 o.2 p := by
    simp [L, hb_observation_linear_apply, smul_eq_mul]
  rw [← hL v, ← hb_coeff_poly_of_degree v hv, hb_coeff_poly, map_sum]
  apply Finset.sum_eq_zero
  intro β _
  rw [show Finsupp.single β.val (v β.val) = v β.val • HBMonomial β.val by
    simp [HBMonomial, Finsupp.smul_single, smul_eq_mul]]
  rw [map_smul, hL, hb_fit_normal_monomial S ha y hx hn β.val β.property, smul_zero]

lemma hb_fit_eval_at_smooth (S : HBSetting) (ha : HBAssumptions S) (y : HBValues S)
    (z : HBPoint S.d) (n : ℕ) : ContDiffOn ℝ n (fun x => HBEval (hb_fit S y x) z) S.Ω := by
  unfold hb_fit
  simp_rw [hb_eval_coeff_poly]
  exact ContDiffOn.sum fun β _ => (hb_solution_smooth S ha y (Sum.inr β) n).mul contDiffOn_const

lemma hb6_normal_coeff {N : ℕ} (e : Fin 924 ≃ HB6Index) (Ω : Set (HBPoint 6))
    (a : Fin N → HBPoint 6) (qs : Fin 924 → HBPoly 6) (hq : HB6DualTuple e qs)
    (hS : HBAssumptions (HB6Setting Ω a qs)) (y : HBValues (HB6Setting Ω a qs))
    (x : HBPoint 6) (hx : x ∈ Ω) (hn : ∀ i, x ≠ (HB6Setting Ω a qs).nodes i)
    (r : Fin 924) :
    let p := hb_fit (HB6Setting Ω a qs) y x
    HBPair (qs r) (HBEval p) 0 - y 0 r = (HB6SquaredLength x)^2 *
      ∑ j : Fin N, (y j.succ 0 - HBEval p (a j)) *
        HB6PowerWeight (a j) x * HBEval (HB6Basis e r) (a j) := by
  classical
  dsimp only
  let S := HB6Setting Ω a qs
  let p := hb_fit S y x
  have hv := (hb6_basis_properties e).1 r
  have he := hb_fit_normal_general S hS y hx hn (HB6Basis e r) hv
  rw [Fintype.sum_sigma, Fin.sum_univ_succ] at he
  change (∑ s : Fin 924, HBWeight S 0 x * (HBObservation S 0 s p - y 0 s) *
    HBObservation S 0 s (HB6Basis e r)) +
      ∑ j : Fin N, ∑ s : Fin 1, HBWeight S j.succ x * (HBObservation S j.succ s p - y j.succ s) *
        HBObservation S j.succ s (HB6Basis e r) = 0 at he
  have hw0 : HBWeight S 0 x = 1 / (HB6SquaredLength x)^2 := by
    simp [HBWeight, S, HB6Setting, HB6SquaredLength]
  have hw (j : Fin N) : HBWeight S j.succ x = HB6PowerWeight (a j) x := by
    simp [HBWeight, S, HB6Setting, HB6PowerWeight, HB6SquaredLength, Pi.sub_apply]
  rw [show (∑ s : Fin 924, HBWeight S 0 x * (HBObservation S 0 s p - y 0 s) *
    HBObservation S 0 s (HB6Basis e r)) =
      HBWeight S 0 x * (HBPair (qs r) (HBEval p) 0 - y 0 r) by
    simp only [mul_assoc, ← Finset.mul_sum]
    have hobs (s : Fin 924) (v : HBPoly 6) : HBObservation S 0 s v = HBPair (qs s) (HBEval v) 0 :=
      hb6_obs_central Ω a qs s v
    simp_rw [hobs, hq.2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]] at he
  have houter (j : Fin N) : (∑ s : Fin 1, HBWeight S j.succ x *
    (HBObservation S j.succ s p - y j.succ s) *
      HBObservation S j.succ s (HB6Basis e r)) =
      HB6PowerWeight (a j) x * (HBEval p (a j) - y j.succ 0) * HBEval (HB6Basis e r) (a j) := by
    rw [Fin.sum_univ_one, hw]
    have hobs (v : HBPoly 6) : HBObservation S j.succ (0 : Fin 1) v = HBEval v (a j) :=
      hb6_obs_outer Ω a qs j v
    rw [hobs, hobs]
    rfl
  simp_rw [houter, hw0] at he
  have hA : HB6SquaredLength x ≠ 0 := by
    have hx0 : x ≠ 0 := hn 0
    simpa using (hb6_length_pos (x := x) (a := 0) hx0).ne'
  have hsum : (∑ j : Fin N, HB6PowerWeight (a j) x *
      (HBEval p (a j) - y j.succ 0) * HBEval (HB6Basis e r) (a j)) =
      -(∑ j : Fin N, (y j.succ 0 - HBEval p (a j)) * HB6PowerWeight (a j) x *
        HBEval (HB6Basis e r) (a j)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum] at he
  field_simp [hA] at he
  linear_combination he

lemma hb6_fit_eval_identity {N : ℕ} (e : Fin 924 ≃ HB6Index) (Ω : Set (HBPoint 6))
    (a : Fin N → HBPoint 6) (qs : Fin 924 → HBPoly 6) (hq : HB6DualTuple e qs)
    (hS : HBAssumptions (HB6Setting Ω a qs)) (y : HBValues (HB6Setting Ω a qs))
    (x : HBPoint 6) (hx : x ∈ Ω) (hn : ∀ i, x ≠ (HB6Setting Ω a qs).nodes i)
    (z : HBPoint 6) :
    let p := hb_fit (HB6Setting Ω a qs) y x
    let pStar := ∑ s : Fin 924, y 0 s • HB6Basis e s
    HBEval p z - HBEval pStar z = (HB6SquaredLength x)^2 *
      ∑ j : Fin N, (y j.succ 0 - HBEval p (a j)) * HB6PowerWeight (a j) x * HB6Kernel e z (a j) := by
  classical
  dsimp only
  let S := HB6Setting Ω a qs
  let p := hb_fit S y x
  obtain ⟨c,hc,_⟩ := (hb6_basis_properties e).2.2 p (hb_fit_degree S y x)
  have hcc (r : Fin 924) : c r = HBPair (qs r) (HBEval p) 0 :=
    (hb6_dual_coordinates e qs hq p c hc r).symm
  have he (r : Fin 924) : c r - y 0 r = (HB6SquaredLength x)^2 *
      ∑ j : Fin N, (y j.succ 0 - HBEval p (a j)) * HB6PowerWeight (a j) x * HBEval (HB6Basis e r) (a j) := by
    rw [hcc]
    exact hb6_normal_coeff e Ω a qs hq hS y x hx hn r
  change HBEval p z - HBEval (∑ s : Fin 924, y 0 s • HB6Basis e s) z = _
  conv_lhs => rw [hc, ← hb_eval_linear_combination, ← hb_eval_linear_combination, map_sum, map_sum]
  simp only [map_smul, hb_eval_linear_combination, smul_eq_mul, ← Finset.sum_sub_distrib, ← sub_mul, he]
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, HB6Kernel]
  apply congrArg ((HB6SquaredLength x)^2 * ·)
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  change (y j.succ 0 - HBEval p (a j)) * _ * _ = (y j.succ 0 - HBEval p (a j)) * _
  ring

lemma hb6_pair_radial_square (f : HBPoint 6 → ℝ) (x : HBPoint 6) :
    HBPair (HBRadialSquare 6) f x = HBLaplacianFunction f x := by
  rw [← hb_pair_linear_apply, HBRadialSquare, map_sum]
  simp only [hb_pair_linear_apply, hb6_pair_second_partial, HBLaplacianFunction]

lemma hb6_first_correction_laplacian {N : ℕ} (e : Fin 924 ≃ HB6Index)
    (a : Fin N → HBPoint 6) (ha : ∀ j, a j ≠ 0) (v : Fin N → ℝ) :
    HBLaplacianFunction (HB6FirstCorrection e a v) 0 =
      ∑ j : Fin N, v j * HBLaplacianFunction (fun x => HB6PowerWeight (a j) x * HB6Kernel e x (a j)) 0 := by
  classical
  let U : Set (HBPoint 6) := ⋂ j : Fin N, ({a j} : Set (HBPoint 6))ᶜ
  have hU : IsOpen U := isOpen_iInter_of_finite fun _ => isOpen_compl_singleton
  have h0 : (0 : HBPoint 6) ∈ U := by simpa [U] using fun j => (ha j).symm
  have hw (j : Fin N) (n : ℕ) :
      ContDiffOn ℝ n (fun x => HB6PowerWeight (a j) x * HB6Kernel e x (a j)) U :=
    ((hb6_weight_smooth (a j) n).mono (Set.iInter_subset _ j)).mul
      (hb6_kernel_smooth e (a j) n).contDiffOn
  rw [← hb6_pair_radial_square]
  have he : HB6FirstCorrection e a v =
      fun x => ∑ j : Fin N, v j * (HB6PowerWeight (a j) x * HB6Kernel e x (a j)) := by
    funext x
    simp [HB6FirstCorrection, mul_assoc]
  rw [he, hb_pair_sum hU Finset.univ _ (fun j _ n => contDiffOn_const.mul (hw j n)) _ h0]
  apply Finset.sum_congr rfl
  intro j _
  rw [hb_pair_const_mul hU _ (hw j) _ _ _ h0, hb6_pair_radial_square]

lemma hb6_first_correction_zero {N : ℕ} (e : Fin 924 ≃ HB6Index)
    (a : Fin N → HBPoint 6) (ha : ∀ j, a j ≠ 0) (v : Fin N → ℝ) :
    HBLaplacianFunction (HB6FirstCorrection e a v) 0 = 0 := by
  rw [hb6_first_correction_laplacian e a ha v]
  have h (j : Fin N) : HBLaplacianFunction
      (fun x => HB6PowerWeight (a j) x * HB6Kernel e x (a j)) 0 = 0 :=
    (hb6_kernel_identities e (a j) (ha j)).2.2.2.2.2.2.2
  simp [h]

lemma hb6_reproduction {N : ℕ} (e : Fin 924 ≃ HB6Index) (Ω : Set (HBPoint 6))
    (a : Fin N → HBPoint 6) (qs : Fin 924 → HBPoly 6) (hq : HB6DualTuple e qs)
    (hai : Function.Injective a) (ha0 : ∀ j, a j ≠ 0) (hΩ : IsOpen Ω)
    (h0 : (0 : HBPoint 6) ∈ Ω) (haΩ : ∀ j, a j ∈ Ω)
    (y : HBValues (HB6Setting Ω a qs)) (u : HBPoint 6 → ℝ)
    (hu : HBIsSWIMLS (HB6Setting Ω a qs) y u) :
    HBReproduced (HB6Setting Ω a qs) y u 0 HB6RadialSymbol ∧
      ((∀ s : Fin 924, y 0 s = 0) →
        HBPair HB6RadialSymbol u 0 =
          1920 * HBLaplacianFunction (HB6FirstCorrection e a (fun j => y j.succ 0)) 0 ∧
        HBPair HB6RadialSymbol u 0 = 1920 * (∑ j : Fin N, y j.succ 0 *
          HBLaplacianFunction (fun x => HB6PowerWeight (a j) x * HB6Kernel e x (a j)) 0) ∧
        HBPair HB6RadialSymbol u 0 = 0) := by
  classical
  let S := HB6Setting Ω a qs
  have hS := hb6_assumptions e Ω a qs hq hai ha0 hΩ h0 haΩ
  let U : Set (HBPoint 6) := Ω ∩ ⋂ j : Fin N, ({a j} : Set (HBPoint 6))ᶜ
  have hU : IsOpen U := hΩ.inter (isOpen_iInter_of_finite fun _ => isOpen_compl_singleton)
  have hU0 : (0 : HBPoint 6) ∈ U := ⟨h0, by simpa using fun j => (ha0 j).symm⟩
  have hUa (j : Fin N) : U ⊆ ({a j} : Set (HBPoint 6))ᶜ :=
    Set.inter_subset_right.trans (Set.iInter_subset _ j)
  let pStar : HBPoly 6 := ∑ s : Fin 924, y 0 s • HB6Basis e s
  let p := hb_fit S y
  let t : HBPoint 6 → ℝ := fun x => (HB6SquaredLength x)^2
  let v : Fin N → ℝ := fun j => y j.succ 0 - HBEval pStar (a j)
  let F := HB6FirstCorrection e a v
  let R : HBPoint 6 → ℝ := fun x => ∑ j : Fin N,
    (∑ k : Fin N, (y k.succ 0 - HBEval (p x) (a k)) *
      HB6PowerWeight (a k) x * HB6Kernel e (a j) (a k)) *
      HB6PowerWeight (a j) x * HB6Kernel e x (a j)
  have hsF (n : ℕ) : ContDiffOn ℝ n F U := by
    unfold F HB6FirstCorrection
    exact ContDiffOn.sum fun j _ => (contDiffOn_const.mul
      ((hb6_weight_smooth (a j) n).mono (hUa j))).mul (hb6_kernel_smooth e (a j) n).contDiffOn
  have hsR (n : ℕ) : ContDiffOn ℝ n R U := by
    unfold R
    apply ContDiffOn.sum
    intro j _
    apply ContDiffOn.mul _ (hb6_kernel_smooth e (a j) n).contDiffOn
    apply ContDiffOn.mul _ ((hb6_weight_smooth (a j) n).mono (hUa j))
    apply ContDiffOn.sum
    intro k _
    exact ((contDiffOn_const.sub
      ((hb_fit_eval_at_smooth S hS y (a k) n).mono Set.inter_subset_left)).mul
      ((hb6_weight_smooth (a k) n).mono (hUa k))).mul contDiffOn_const
  have hst (n : ℕ) : ContDiffOn ℝ n t U := by
    unfold t HB6SquaredLength
    apply ContDiffOn.pow
    exact ContDiffOn.sum fun j _ => ((contDiff_apply ℝ (fun _ : Fin 6 => ℝ) j).pow 2).contDiffOn
  have he : Set.EqOn u
      (fun x => HBEval pStar x + t x * F x + (t x)^2 * (-R x)) U := by
    let X : Set (HBPoint 6) := ({0} : Set (HBPoint 6))ᶜ
    have hd : Dense X := dense_compl_singleton 0
    have hEq : Set.EqOn u
        (fun x => HBEval pStar x + t x * F x + (t x)^2 * (-R x)) (X ∩ U) := by
      intro x hx
      have hn : ∀ i : Fin (N+1), x ≠ S.nodes i := by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hx.1
        · exact hUa j hx.2
      have hfit : u x = HBEval (p x) x := hb_approximant_eq S hS y u hu hx.2.1
      have hmain := hb6_fit_eval_identity e Ω a qs hq hS y x hx.2.1 hn x
      have hrow (j : Fin N) := hb6_fit_eval_identity e Ω a qs hq hS y x hx.2.1 hn (a j)
      change HBEval (p x) x - HBEval pStar x = t x *
        ∑ j : Fin N, (y j.succ 0 - HBEval (p x) (a j)) * HB6PowerWeight (a j) x * HB6Kernel e x (a j) at hmain
      have hsum : (∑ j : Fin N, (y j.succ 0 - HBEval (p x) (a j)) *
          HB6PowerWeight (a j) x * HB6Kernel e x (a j)) = F x - t x * R x := by
        unfold F HB6FirstCorrection R v
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have hj := hrow j
        change HBEval (p x) (a j) - HBEval pStar (a j) = t x *
          ∑ k : Fin N, (y k.succ 0 - HBEval (p x) (a k)) *
            HB6PowerWeight (a k) x * HB6Kernel e (a j) (a k) at hj
        linear_combination -HB6PowerWeight (a j) x * HB6Kernel e x (a j) * hj
      rw [hsum] at hmain
      rw [hfit]
      linear_combination hmain
    exact hEq.of_subset_closure ((hu.1 0).continuousOn.mono Set.inter_subset_left)
      (((hb_eval_smooth pStar 0).contDiffOn.add ((hst 0).mul (hsF 0))).add
        (((hst 0).pow 2).mul (hsR 0).neg)).continuousOn Set.inter_subset_right
      (by simpa [Set.inter_comm] using hd.open_subset_closure_inter hU)
  have hLap := hb6_radial_laplacians
  have hPair : HBPair HB6RadialSymbol u 0 = HBPair HB6RadialSymbol (HBEval pStar) 0 +
      1920 * HBLaplacianFunction F 0 := by
    rw [hb_pair_congr hU _ he hU0,
      hb_pair_add hU _ _ (fun n => (hb_eval_smooth pStar n).contDiffOn.add ((hst n).mul (hsF n)))
        (fun n => ((hst n).pow 2).mul (hsR n).neg) _ hU0,
      hb_pair_add hU _ _ (fun n => (hb_eval_smooth pStar n).contDiffOn)
        (fun n => (hst n).mul (hsF n)) _ hU0]
    have h1 : HBPair HB6RadialSymbol (fun x => t x * F x) 0 =
        HBPair (HBIterate HBLaplacian 2 HB6RadialSymbol) F 0 := by
      simpa [t, HB6SquaredLength] using hb_pair_radial_iterate hU 2 HB6RadialSymbol F hsF 0 hU0
    have h2 : HBPair HB6RadialSymbol (fun x => (t x)^2 * (-R x)) 0 =
        HBPair (HBIterate HBLaplacian 4 HB6RadialSymbol) (fun x => -R x) 0 := by
      have h := hb_pair_radial_iterate hU 4 HB6RadialSymbol (fun x => -R x)
        (fun n => (hsR n).neg) 0 hU0
      simpa [t, HB6SquaredLength, ← pow_mul] using h
    rw [h1, h2, hLap.1, hLap.2.2, hb_pair_zero, add_zero, ← hb_pair_linear_apply ((1920 : ℝ) • HBRadialSquare 6) F 0,
      map_smul, hb_pair_linear_apply, hb6_pair_radial_square]
    rfl
  have hzero := hb6_first_correction_zero e a ha0 v
  rw [hzero, mul_zero, add_zero] at hPair
  have hobs (s : Fin 924) : HBPair (qs s) (HBEval pStar) 0 = y 0 s :=
    hb6_dual_coordinates e qs hq pStar (y 0) rfl s
  refine ⟨⟨(hb6_central_member e Ω a qs hq _).mpr hb_radial_symbol_degree, ?_⟩, ?_⟩
  · intro c hc
    change HBPair HB6RadialSymbol u 0 = _
    rw [hPair, ← hc, hb_pair_combine S 0 c]
    apply Finset.sum_congr rfl
    intro s _
    exact congrArg (fun z => c s * z) (hobs s)
  · intro hy
    have hpz : pStar = 0 := by simp [pStar, hy]
    have hp : HBPair HB6RadialSymbol u 0 = 0 := by
      rw [hPair, hpz]
      rw [← hb_observation_linear_aux, map_zero]
    rw [hp, hb6_first_correction_zero e a ha0, ← hb6_first_correction_laplacian e a ha0,
      hb6_first_correction_zero e a ha0, mul_zero]
    exact ⟨rfl,rfl,rfl⟩

lemma hb_eval_injective {d : ℕ} : Function.Injective (@HBEval d) := by
  intro p q h
  ext β
  have he := congrArg (fun g => HBPair (HBMonomial β) g 0) h
  rw [hb_pair_monomial_eval_zero, hb_pair_monomial_eval_zero] at he
  exact mul_right_cancel₀ (hb_factorial_ne_zero β) he

lemma hb6_eval_rows_span (e : Fin 924 ≃ HB6Index) :
    Submodule.span ℝ (Set.range (fun a : HBPoint 6 => fun s : Fin 924 =>
      HBEval (HB6Basis e s) a)) = ⊤ := by
  classical
  let V := Set.range (fun a : HBPoint 6 => fun s : Fin 924 => HBEval (HB6Basis e s) a)
  by_contra h
  obtain ⟨L,hL,hker⟩ := (Submodule.span ℝ V).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr h)
  let c : Fin 924 → ℝ := fun s => L (Pi.single s 1)
  have hc (v : Fin 924 → ℝ) : L v = ∑ s : Fin 924, c s * v s := by
    conv_lhs => rw [← LinearMap.sum_single_apply (fun _ : Fin 924 => ℝ) v]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [show Pi.single s (v s) = v s • Pi.single s (1 : ℝ) by
      funext r
      simp [Pi.single_apply]]
    rw [map_smul]
    change v s * c s = c s * v s
    ring
  have hz (a : HBPoint 6) : (∑ s : Fin 924, c s * HBEval (HB6Basis e s) a) = 0 := by
    rw [← hc]
    exact hker (Submodule.subset_span (Set.mem_range_self a))
  have hp : ∑ s : Fin 924, c s • HB6Basis e s = 0 := by
    apply hb_eval_injective
    funext a
    rw [← hb_eval_linear_combination, map_sum]
    simp only [map_smul, hb_eval_linear_combination, smul_eq_mul, HBEval, Finsupp.sum_zero_index]
    exact hz a
  have hc0 (s : Fin 924) := (Fintype.linearIndependent_iff.mp (hb6_basis_independent e)) c hp s
  apply hL
  apply LinearMap.ext
  intro v
  rw [hc]
  simp [hc0]

lemma hb6_invertible_evaluations (e : Fin 924 ≃ HB6Index) :
    ∃ a : Fin 924 → HBPoint 6, Matrix.det (fun r s => HBEval (HB6Basis e s) (a r)) ≠ 0 := by
  classical
  let V := Set.range (fun a : HBPoint 6 => fun s : Fin 924 => HBEval (HB6Basis e s) a)
  have hspan : ⊤ ≤ Submodule.span ℝ V := (hb6_eval_rows_span e).ge
  let B := Module.Basis.ofSpan hspan
  letI := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card ((linearIndepOn_empty ℝ id).extend (Set.empty_subset V)) = 924 := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let E := (Fintype.equivFinOfCardEq hcard).symm
  let C := B.reindex E.symm
  have hmem (r : Fin 924) : C r ∈ V := by
    apply Module.Basis.ofSpan_subset hspan
    exact ⟨E r, by simp [C, B]⟩
  choose a ha using hmem
  refine ⟨a, ?_⟩
  let M : Matrix (Fin 924) (Fin 924) ℝ := fun r s => HBEval (HB6Basis e s) (a r)
  have hm : M.row = C := by
    funext r
    exact ha r
  have hi : LinearIndependent ℝ M.row := by rw [hm]; exact C.linearIndependent
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hi))

lemma hb_dense_polynomial_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (b : E) (hb : f b ≠ 0)
    (hp : ∀ x : E, ∃ p : Polynomial ℝ, ∀ t : ℝ, p.eval t = f (x+t • (b-x))) :
    Dense {x | f x ≠ 0} := by
  classical
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x,hx⟩ := hne
  obtain ⟨p,hp⟩ := hp x
  have hn : p ≠ 0 := by
    intro hz
    have he := hp 1
    apply hb
    simpa [hz] using he.symm
  let R := {t : ℝ | p.IsRoot t}
  have hR : R.Finite := p.finite_setOfPred_isRoot hn
  letI := hR.fintype
  let W : Set ℝ := ⋂ r : R, ({r.val} : Set ℝ)ᶜ
  have hW : Dense W := dense_iInter_of_isOpen (fun _ => isOpen_compl_singleton)
    (fun r => dense_compl_singleton r.val)
  have hc : Continuous (fun t : ℝ => x+t • (b-x)) := by fun_prop
  have hmem : (0 : ℝ) ∈ (fun t : ℝ => x+t • (b-x)) ⁻¹' U := by simpa using hx
  obtain ⟨r,hr,hru⟩ := hW.exists_mem_open (hc.isOpen_preimage _ hU) ⟨0,hmem⟩
  refine ⟨x+r • (b-x), hru, ?_⟩
  change f (x+r • (b-x)) ≠ 0
  rw [← hp]
  intro hz
  have hrr : r ∈ R := hz
  have hne := (Set.mem_iInter.mp hr) ⟨r,hrr⟩
  exact hne rfl

noncomputable def hb_eval_line_poly {d : ℕ} (p : HBPoly d) (x b : HBPoint d) : Polynomial ℝ :=
  p.sum fun β c => Polynomial.C c *
    ∏ j : Fin d, (Polynomial.C (x j) + Polynomial.X * Polynomial.C (b j-x j)) ^ β j

lemma hb_eval_line_poly_eval {d : ℕ} (p : HBPoly d) (x b : HBPoint d) (t : ℝ) :
    (hb_eval_line_poly p x b).eval t = HBEval p (x+t • (b-x)) := by
  classical
  rw [hb_eval_line_poly, HBEval, Finsupp.sum, Finsupp.sum, ← Polynomial.coe_evalRingHom, map_sum]
  apply Finset.sum_congr rfl
  intro β _
  simp only [map_mul, map_prod, map_pow, map_add, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

lemma hb6_general_position_dense (e : Fin 924 ≃ HB6Index) (N : ℕ) (hN : 924 ≤ N) :
    Dense {a : Fin N → HBPoint 6 | Function.Injective a ∧ (∀ j, a j ≠ 0) ∧ HB6GeneralPosition e a} := by
  classical
  obtain ⟨b,hb⟩ := hb6_invertible_evaluations e
  let f := Fin.castLEEmb hN
  let g : (Fin N → HBPoint 6) → ℝ := fun a =>
    Matrix.det (fun r s : Fin 924 => HBEval (HB6Basis e s) (a (f r)))
  let b' : Fin N → HBPoint 6 := fun j => if h : j.val < 924 then b ⟨j.val,h⟩ else 0
  have hb' : g b' ≠ 0 := by
    have he (r : Fin 924) : b' (f r) = b r := by
      simp [b', f, Fin.castLEEmb, r.isLt]
    simpa [g, he] using hb
  have hd : Dense {x | g x ≠ 0} := by
    apply hb_dense_polynomial_line g b' hb'
    intro x
    let M : Matrix (Fin 924) (Fin 924) (Polynomial ℝ) := fun r s =>
      hb_eval_line_poly (HB6Basis e s) (x (f r)) (b' (f r))
    refine ⟨M.det, fun t => ?_⟩
    change (Polynomial.evalRingHom t) M.det = _
    rw [RingHom.map_det]
    congr 1
    funext r s
    exact hb_eval_line_poly_eval _ _ _ _
  have hg : IsOpen {x | g x ≠ 0} := by
    apply isOpen_ne_fun
    · apply Continuous.matrix_det
      apply continuous_matrix
      intro r s
      exact (hb_eval_smooth (HB6Basis e s) 0).continuous.comp (continuous_apply (f r))
    · exact continuous_const
  let D : Fin N → HBPoint 6 := fun j _ => (j.val : ℝ) + 1
  have hD (i : Fin N) : D i 0 ≠ 0 := by
    dsimp [D]
    exact ne_of_gt (by positivity)
  have hD' (i j : Fin N) (hij : i ≠ j) : D i 0 - D j 0 ≠ 0 := by
    intro h
    apply hij
    apply Fin.ext
    dsimp [D] at h
    exact_mod_cast (show (i.val : ℝ) = j.val by linarith)
  let V : Set (Fin N → HBPoint 6) := ⋂ i : Fin N, {x | x i 0 ≠ 0}
  have hV : Dense V := by
    apply dense_iInter_of_isOpen
    · intro i
      exact isOpen_ne_fun ((continuous_apply 0).comp (continuous_apply i)) continuous_const
    · intro i
      apply hb_dense_polynomial_line (fun x : Fin N → HBPoint 6 => x i 0) D (hD i)
      intro x
      refine ⟨Polynomial.C (x i 0) + Polynomial.X * Polynomial.C (D i 0 - x i 0), fun t => ?_⟩
      simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  have hVo : IsOpen V := isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun ((continuous_apply 0).comp (continuous_apply i)) continuous_const
  let W : Set (Fin N → HBPoint 6) := ⋂ ij : {ij : Fin N × Fin N // ij.1 ≠ ij.2},
    {x | x ij.val.1 0 - x ij.val.2 0 ≠ 0}
  have hW : Dense W := by
    apply dense_iInter_of_isOpen
    · intro ij
      exact isOpen_ne_fun (show Continuous (fun x : Fin N → HBPoint 6 => x ij.val.1 0 - x ij.val.2 0) by fun_prop) continuous_const
    · intro ij
      let i := ij.val.1
      let j := ij.val.2
      apply hb_dense_polynomial_line (fun x : Fin N → HBPoint 6 => x i 0 - x j 0) D
        (hD' i j ij.property)
      intro x
      refine ⟨Polynomial.C (x i 0 - x j 0) + Polynomial.X *
        Polynomial.C ((D i 0-x i 0)-(D j 0-x j 0)), fun t => ?_⟩
      simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      ring
  have hh := (hd.inter_of_isOpen_left hV hg).inter_of_isOpen_right hW
    (isOpen_iInter_of_finite fun ij => isOpen_ne_fun
      (show Continuous (fun x : Fin N → HBPoint 6 => x ij.val.1 0 - x ij.val.2 0) by fun_prop) continuous_const)
  apply hh.mono
  intro x hx
  refine ⟨?_, ?_, ⟨f,hx.1.1⟩⟩
  · intro i j he
    by_contra hn
    have hne := Set.mem_iInter.mp hx.2 ⟨(i,j),hn⟩
    exact hne (by rw [he, sub_self])
  · intro j he
    exact (Set.mem_iInter.mp hx.1.2 j) (by rw [he]; rfl)

noncomputable def hb1_gram_linear (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool) :
    (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
  Matrix.mulVecLin (Matrix.of fun j k => HB1Gram Ω a plain j k)

lemma hb1_gram_linear_apply (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool) (v : Fin 5 → ℝ) :
    hb1_gram_linear Ω a plain v = HB1GramAction Ω a plain v := by
  funext j
  simp only [hb1_gram_linear, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, HB1GramAction]

lemma hb1_resolvent_coeff (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool)
    (c g : Fin 5 → ℝ) (t : ℝ)
    (h : ∀ j, c j + t * HB1GramAction Ω a plain c j = t * g j) (j : Fin 5) :
    c j = t*g j - t^2*HB1GramAction Ω a plain g j +
      t^3 * HB1GramAction Ω a plain (HB1GramAction Ω a plain (g - HB1GramAction Ω a plain c)) j := by
  let B := hb1_gram_linear Ω a plain
  have he : c = t • (g - B c) := by
    funext j
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, B, hb1_gram_linear_apply]
    linarith only [h j]
  have hB : B c = t • (B g - B (B c)) := by
    conv_lhs => rw [he]
    rw [map_smul, map_sub]
  have hBB : B (B c) = t • B (B (g - B c)) := by
    conv_lhs => rw [he]
    rw [map_smul, map_smul]
  have hj := congrFun he j
  have hjB := congrFun hB j
  have hjBB := congrFun hBB j
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hj hjB hjBB
  change c j = t*g j - t^2 * B g j + t^3 * B (B (g-B c)) j
  rw [hj,hjB,hjBB]
  ring

lemma hb1_point_coordinate (x : HBPoint 1) : HB1Point (x 0) = x := by
  funext j
  fin_cases j
  rfl

lemma hb1_point_zero : HB1Point 0 = (0 : HBPoint 1) := by funext j; simp [HB1Point]

lemma hb1_eval_coefficients (p : HBPoly 1) (hp : HBDegreeLE 4 p) (x : HBPoint 1) :
    HBEval p x = ∑ j : Fin 5, HB1Coefficients p j * (x 0)^j.val := by
  conv_lhs => rw [hb1_coeff_sum p hp]
  rw [← hb_eval_linear_combination, map_sum]
  simp only [map_smul, hb_eval_linear_combination, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [HB1Monomial, hb_eval_monomial]
  simp

lemma hb1_gram_smooth (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool)
    {U : Set (HBPoint 1)} (c : HBPoint 1 → Fin 5 → ℝ)
    (hc : ∀ j : Fin 5, ∀ n : ℕ, ContDiffOn ℝ n (fun x => c x j) U) (j : Fin 5) (n : ℕ) :
    ContDiffOn ℝ n (fun x => HB1GramAction Ω a plain (c x) j) U := by
  unfold HB1GramAction
  exact ContDiffOn.sum fun k _ => contDiffOn_const.mul (hc k n)

lemma hb1_pair_pow_at_zero (k r : ℕ) :
    HBPair (HB1Monomial r) (fun x : HBPoint 1 => (x 0)^k) 0 =
      if r = k then (k.factorial : ℝ) else 0 := by
  rw [show (fun x : HBPoint 1 => (x 0)^k) = HBEval (HB1Monomial k) by
    funext x; simp [HB1Monomial, hb_eval_monomial]]
  rw [HB1Monomial, hb_pair_monomial_eval_zero, HB1Monomial]
  have he : ((fun _ : Fin 1 => k) = fun _ => r) ↔ r = k := by
    constructor
    · intro h
      exact congrFun h.symm 0
    · rintro rfl
      rfl
  classical
  simp [HBMonomial, Finsupp.single_apply, he]
  split_ifs with h
  · rw [h]
  · rfl

lemma hb1_pair_degree_two_product {U : Set (HBPoint 1)} (hU : IsOpen U)
    (h0 : (0 : HBPoint 1) ∈ U) (g : Fin 5 → ℝ) (a : ℝ) (ha : a ≠ 0)
    (hUa : ∀ x ∈ U, x 0 ≠ a) :
    HBPair (HB1Monomial 2) (fun x => (∑ j : Fin 5, g j * (x 0)^j.val) / (x 0-a)^2) 0 =
      2*(g 2/a^2 + 2*g 1/a^3 + 3*g 0/a^4) := by
  classical
  let w : HBPoint 1 → ℝ := fun x => (4*a-3*x 0)/(a^4*(x 0-a)^2)
  have hs (j : Fin 5) (n : ℕ) : ContDiffOn ℝ n (fun x : HBPoint 1 => g j * (x 0)^j.val / (x 0-a)^2) U := by
    exact ContDiffOn.div (contDiffOn_const.mul ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow _).contDiffOn)
      (((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).sub contDiff_const).pow 2).contDiffOn
      (fun x hx => pow_ne_zero _ (sub_ne_zero.mpr (hUa x hx)))
  have hw (n : ℕ) : ContDiffOn ℝ n w U := by
    apply ContDiffOn.div
    · exact (contDiffOn_const.sub (contDiffOn_const.mul (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contDiffOn))
    · exact contDiffOn_const.mul (((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).sub contDiff_const).pow 2).contDiffOn
    · exact fun x hx => mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ (sub_ne_zero.mpr (hUa x hx)))
  have he : Set.EqOn (fun x : HBPoint 1 => (∑ j : Fin 5, g j * (x 0)^j.val)/(x 0-a)^2)
      (fun x => ∑ j : Fin 5, ((g j/a^2)*(x 0)^j.val + (2*g j/a^3)*(x 0)^(j.val+1) +
        (3*g j/a^4)*(x 0)^(j.val+2)) +
          (x 0)^2 * ((x 0) * w x * (∑ j : Fin 5, g j * (x 0)^j.val))) U := by
    intro x hx
    dsimp only
    rw [Finset.sum_div]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [w]
    rw [pow_add, pow_add]
    field_simp [ha, sub_ne_zero.mpr (hUa x hx)]
    ring
  rw [hb_pair_congr hU _ he h0]
  have hpoly (n : ℕ) : ContDiffOn ℝ n (fun x : HBPoint 1 => ∑ j : Fin 5,
      ((g j/a^2)*(x 0)^j.val + (2*g j/a^3)*(x 0)^(j.val+1) +
        (3*g j/a^4)*(x 0)^(j.val+2))) U := by
    apply ContDiffOn.sum
    intro j _
    exact ((contDiffOn_const.mul ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow _).contDiffOn).add
      (contDiffOn_const.mul ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow _).contDiffOn)).add
      (contDiffOn_const.mul ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow _).contDiffOn)
  have hr (n : ℕ) : ContDiffOn ℝ n (fun x : HBPoint 1 => (x 0) * w x * ∑ j : Fin 5, g j*(x 0)^j.val) U :=
    (((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contDiffOn).mul (hw n)).mul
      (ContDiffOn.sum fun j _ => contDiffOn_const.mul ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow _).contDiffOn)
  rw [hb_pair_add hU _ _ hpoly (fun n => ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow 2).contDiffOn.mul (hr n)) _ h0]
  have hrad : HBPair (HB1Monomial 2) (fun x => (x 0)^2 * ((x 0)*w x*∑ j : Fin 5, g j*(x 0)^j.val)) 0 = 0 := by
    have he := hb_pair_radial_iterate hU 1 (HB1Monomial 2) _ hr 0 h0
    simp only [Fin.sum_univ_one, Pi.zero_apply, sub_zero, pow_one, HBIterate] at he
    rw [he, hb1_laplacian, if_pos (by decide : 2 ≤ 2)]
    norm_num
    rw [← hb_pair_linear_apply, map_smul, hb_pair_linear_apply]
    change (2 : ℝ) • HBPair (HBOne 1) _ 0 = _
    rw [hb_pair_one]
    simp
  rw [hrad, add_zero]
  rw [hb_pair_sum hU Finset.univ _
    (fun j _ n => ((contDiffOn_const.mul ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow _).contDiffOn).add
      (contDiffOn_const.mul ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow _).contDiffOn)).add
      (contDiffOn_const.mul ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow _).contDiffOn)) _ h0]
  have hp (j : Fin 5) :
      HBPair (HB1Monomial 2)
        (fun x : HBPoint 1 => ((g j/a^2)*(x 0)^j.val + (2*g j/a^3)*(x 0)^(j.val+1) +
        (3*g j/a^4)*(x 0)^(j.val+2))) 0 =
        (if (j.val : ℕ) = 2 then 2*(g j/a^2) else 0) +
        (if j.val+1 = 2 then 2*(2*g j/a^3) else 0) +
        (if j.val+2 = 2 then 2*(3*g j/a^4) else 0) := by
    rw [hb_pair_add hU _ _
      (fun n => (contDiffOn_const.mul ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow _).contDiffOn).add
        (contDiffOn_const.mul ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow _).contDiffOn))
      (fun n => contDiffOn_const.mul ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow _).contDiffOn) _ h0,
      hb_pair_add hU _ _ (fun n => contDiffOn_const.mul ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow _).contDiffOn)
        (fun n => contDiffOn_const.mul ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow _).contDiffOn) _ h0]
    rw [hb_pair_const_mul hU _ (fun n => ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow _).contDiffOn) _ _ _ h0,
      hb_pair_const_mul hU _ (fun n => ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow _).contDiffOn) _ _ _ h0,
      hb_pair_const_mul hU _ (fun n => ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow _).contDiffOn) _ _ _ h0]
    simp_rw [hb1_pair_pow_at_zero]
    fin_cases j <;> norm_num <;> ring
  simp only [hp]
  norm_num [Fin.sum_univ_succ]
  ring

lemma hb1_zero_error (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool)
    (ha : a ≠ 0) (hΩ : IsOpen Ω) (h0 : HB1Point 0 ∈ Ω) (h1 : HB1Point a ∈ Ω)
    (h : HBPoly 1) (hh : HBDegreeLE 4 h) (u : HBPoint 1 → ℝ)
    (hu : HBIsSWIMLS (HB1Setting Ω a plain) (HB1ZeroCentralData Ω a plain h) u) :
    let g := HB1GramAction Ω a plain (HB1Coefficients h)
    let Bg := HB1GramAction Ω a plain g
    HBPair (HB1Monomial 4) u 0 =
      24*(g 2/a^2 + 2*g 1/a^3 + 3*g 0/a^4 - Bg 0/a^4) := by
  classical
  dsimp only
  let S := HB1Setting Ω a plain
  let y := HB1ZeroCentralData Ω a plain h
  have hS := hb1_assumptions Ω a plain ha hΩ h0 h1
  let U : Set (HBPoint 1) := Ω ∩ {x | x 0 ≠ a}
  have hU : IsOpen U := hΩ.inter (isOpen_ne_fun (continuous_apply 0) continuous_const)
  have hU0 : (0 : HBPoint 1) ∈ U := ⟨h0, ha.symm⟩
  let g := HB1GramAction Ω a plain (HB1Coefficients h)
  let Bg := HB1GramAction Ω a plain g
  let p := hb_fit S y
  let c (x : HBPoint 1) := HB1Coefficients (p x)
  let B := HB1GramAction Ω a plain
  let r (x : HBPoint 1) := B (B (g - B (c x)))
  let F : HBPoint 1 → ℝ := fun x => (∑ j : Fin 5, g j * (x 0)^j.val)/(x 0-a)^2
  let G : HBPoint 1 → ℝ := fun x => -(∑ j : Fin 5, Bg j * (x 0)^j.val)/(x 0-a)^4
  let R : HBPoint 1 → ℝ := fun x => (∑ j : Fin 5, r x j * (x 0)^j.val)/(x 0-a)^6
  have hsF (n : ℕ) : ContDiffOn ℝ n F U := by
    unfold F
    exact (ContDiffOn.sum fun j _ => contDiffOn_const.mul ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow _).contDiffOn).div
      (((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).sub contDiff_const).pow 2).contDiffOn
      (fun x hx => pow_ne_zero _ (sub_ne_zero.mpr hx.2))
  have hsG (n : ℕ) : ContDiffOn ℝ n G U := by
    unfold G
    exact (ContDiffOn.sum fun j _ => contDiffOn_const.mul ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow _).contDiffOn).neg.div
      (((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).sub contDiff_const).pow 4).contDiffOn
      (fun x hx => pow_ne_zero _ (sub_ne_zero.mpr hx.2))
  have hsc (j : Fin 5) (n : ℕ) : ContDiffOn ℝ n (fun x => c x j) U :=
    (hb_fit_smooth_coeff S hS y (fun _ => j.val) n).mono Set.inter_subset_left
  have hsr (j : Fin 5) (n : ℕ) : ContDiffOn ℝ n (fun x => r x j) U := by
    unfold r B
    apply hb1_gram_smooth
    intro j n
    apply hb1_gram_smooth
    intro j n
    exact contDiffOn_const.sub (hb1_gram_smooth Ω a plain c hsc j n)
  have hsR (n : ℕ) : ContDiffOn ℝ n R U := by
    unfold R
    exact (ContDiffOn.sum fun j _ => (hsr j n).mul ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow _).contDiffOn).div
      (((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).sub contDiff_const).pow 6).contDiffOn
      (fun x hx => pow_ne_zero _ (sub_ne_zero.mpr hx.2))
  have he : Set.EqOn u (fun x => (x 0)^2*F x + (x 0)^4*G x + (x 0)^6*R x) U := by
    let X : Set (HBPoint 1) := ({0} : Set (HBPoint 1))ᶜ
    have hd : Dense X := dense_compl_singleton 0
    have hEq : Set.EqOn u (fun x => (x 0)^2*F x + (x 0)^4*G x + (x 0)^6*R x) (X ∩ U) := by
      intro x hx
      have hx0 : x 0 ≠ 0 := by
        intro he
        apply hx.1
        rw [← hb1_point_coordinate x, he, hb1_point_zero]
        exact Set.mem_singleton 0
      have hxa : x 0 ≠ a := hx.2.2
      have hp : HBIsMinimizer S y x (p x) := by
        have hn : ∀ i, x ≠ S.nodes i := by
          intro i hi
          fin_cases i
          · exact hx.1 hi
          · exact hxa (congrFun hi 0)
        exact ⟨hb_fit_degree S y x, hb_fit_minimizes S hS y hx.2.1 hn⟩
      have hnormal (j : Fin 5) : c x j + ((x 0)^2/(x 0-a)^2)*B (c x) j =
          ((x 0)^2/(x 0-a)^2)*g j := by
        have hxx := hb1_point_coordinate x
        have hp' : HBIsMinimizer S y (HB1Point (x 0)) (p x) := by rwa [hxx]
        exact hb1_normal_zero Ω a plain ha hΩ h0 h1 h hh (x 0) (by rw [hxx]; exact hx.2.1) hx0 hxa (p x) hp' j
      have hcoeff (j : Fin 5) := hb1_resolvent_coeff Ω a plain (c x) g ((x 0)^2/(x 0-a)^2) hnormal j
      have hfit : u x = HBEval (p x) x := hb_approximant_eq S hS y u hu hx.2.1
      rw [hfit, hb1_eval_coefficients _ (hb_fit_degree S y x)]
      change ∑ j : Fin 5, c x j * (x 0)^j.val = _
      simp_rw [hcoeff]
      unfold F G R Bg r B
      rw [neg_div, mul_neg, ← sub_eq_add_neg]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, add_mul, sub_mul,
        Finset.sum_div, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      field_simp [sub_ne_zero.mpr hxa]
    exact hEq.of_subset_closure ((hu.1 0).continuousOn.mono Set.inter_subset_left)
      (((((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow 2).contDiffOn.mul (hsF 0)).add
        (((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow 4).contDiffOn.mul (hsG 0))).add
        (((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow 6).contDiffOn.mul (hsR 0))).continuousOn
      Set.inter_subset_right (by simpa [Set.inter_comm] using hd.open_subset_closure_inter hU)
  have hL := hb1_laplacians
  have hLLL : HBIterate HBLaplacian 3 (HB1Monomial 4) = 0 := by
    change HBLaplacian (HBIterate HBLaplacian 2 (HB1Monomial 4)) = _
    rw [hL.2.2.1, ← hb_laplacian_linear_apply, map_smul, hb_laplacian_linear_apply]
    change (24 : ℝ) • HBLaplacian (HB1Monomial 0) = _
    simp [hb1_laplacian]
  rw [hb_pair_congr hU _ he hU0,
    hb_pair_add hU _ _ (fun n => (((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow 2).contDiffOn.mul (hsF n)).add
      (((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow 4).contDiffOn.mul (hsG n)))
      (fun n => ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow 6).contDiffOn.mul (hsR n)) _ hU0,
    hb_pair_add hU _ _ (fun n => ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow 2).contDiffOn.mul (hsF n))
      (fun n => ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).pow 4).contDiffOn.mul (hsG n)) _ hU0]
  have hF := hb_pair_radial_iterate hU 1 (HB1Monomial 4) F hsF 0 hU0
  have hG := hb_pair_radial_iterate hU 2 (HB1Monomial 4) G hsG 0 hU0
  have hR := hb_pair_radial_iterate hU 3 (HB1Monomial 4) R hsR 0 hU0
  simp only [Fin.sum_univ_one, Pi.zero_apply, sub_zero, ← pow_mul] at hF hG hR
  norm_num at hF hG hR
  rw [hF,hG,hR,hLLL,hb_pair_zero,add_zero, show HBIterate HBLaplacian 1 (HB1Monomial 4) = HBLaplacian (HB1Monomial 4) from rfl, hL.1,hL.2.2.1]
  rw [← hb_pair_linear_apply ((12 : ℝ) • HB1Monomial 2) F 0, map_smul,
    hb_pair_linear_apply, ← hb_pair_linear_apply ((24 : ℝ) • HBOne 1) G 0,
    map_smul, hb_pair_linear_apply, hb_pair_one]
  rw [hb1_pair_degree_two_product hU hU0 g a ha (fun x hx => hx.2)]
  have hG0 : G 0 = -(Bg 0)/a^4 := by
    unfold G
    simp [neg_pow, Even.neg_pow (by decide : Even 4)]
    norm_num [Fin.sum_univ_succ]
  rw [hG0]
  simp only [smul_eq_mul]
  ring

lemma hb1_other_monomial_obs (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool) (s k : Fin 5) :
    HBObservation (HB1Setting Ω a plain) 1 s (HB1Monomial k.val) =
      let L := fun r : Fin 5 => HBPair (HB1Jet r.val) (HBEval (HB1Monomial k.val)) (HB1Point (a-1))
      if plain then L s else if s = 0 then L 0 + L 1 else if s = 1 then L 0 + L 1 + L 2
      else if s = 2 then L 0 else L s := by
  have he (r : Fin 5) := hb1_shift_monomial r k a
  cases plain
  · fin_cases s
    · change HBPair (HB1ShiftedJet 0 + HB1ShiftedJet 1) (HBEval _) (HB1Point a) = _
      rw [← hb_pair_linear_apply, map_add, hb_pair_linear_apply, hb_pair_linear_apply, he, he]
      simp
    · change HBPair (HB1ShiftedJet 0 + HB1ShiftedJet 1 + HB1ShiftedJet 2) (HBEval _) (HB1Point a) = _
      rw [← hb_pair_linear_apply, map_add, map_add, hb_pair_linear_apply, hb_pair_linear_apply,
        hb_pair_linear_apply, he, he, he]
      simp
    · exact he 0
    · exact he 3
    · exact he 4
  · exact he s

lemma hb1_coeff_one (k : Fin 5) :
    HB1Coefficients (HBOne 1) k = if k = 0 then 1 else 0 := by
  exact hb1_coeff_monomial k 0

lemma hb1_gram_action_one (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool) (j : Fin 5) :
    HB1GramAction Ω a plain (HB1Coefficients (HBOne 1)) j = HB1Gram Ω a plain j 0 := by
  classical
  simp [HB1GramAction, hb1_coeff_one, mul_ite]

lemma hb1_gram_symmetric (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool) (j k : Fin 5) :
    HB1Gram Ω a plain j k = HB1Gram Ω a plain k j := by
  unfold HB1Gram
  apply Finset.sum_congr rfl
  intro s _
  ring

lemma hb1_gram_column_zero (Ω : Set (HBPoint 1)) (a : ℝ) (j : Fin 5) :
    HB1Gram Ω a false j 0 =
      3*(a-1)^j.val + 2*(j.val : ℝ)*(a-1)^(j.val-1) +
        ((j.val.descFactorial 2 : ℝ)/2)*(a-1)^(j.val-2) := by
  classical
  unfold HB1Gram
  simp only [hb1_other_monomial_obs, Bool.false_eq_true, if_false, hb1_jet_monomial]
  fin_cases j <;> norm_num [Fin.sum_univ_succ, Nat.descFactorial] <;> ring

lemma hb1_error_formula_calc (Ω : Set (HBPoint 1)) (a : ℝ) (ha : a ≠ 0) :
    let g := HB1GramAction Ω a false (HB1Coefficients (HBOne 1))
    let Bg := HB1GramAction Ω a false g
    24*(g 2/a^2 + 2*g 1/a^3 + 3*g 0/a^4 - Bg 0/a^4) = HB1ErrorFormula a := by
  dsimp only
  simp only [hb1_gram_action_one]
  rw [HB1GramAction]
  have he (k : Fin 5) : HB1Gram Ω a false 0 k * HB1GramAction Ω a false (HB1Coefficients (HBOne 1)) k =
      (HB1Gram Ω a false k 0)^2 := by
    rw [hb1_gram_action_one, hb1_gram_symmetric Ω a false 0 k]
    ring
  simp_rw [he, hb1_gram_column_zero]
  norm_num [Fin.sum_univ_succ, Nat.descFactorial, HB1ErrorFormula]
  field_simp [ha]
  ring

lemma hb1_one_degree : HBDegreeLE 4 (HBOne 1) :=
  hb_monomial_degree (0 : HBMultiIndex 1) 4 (by simp [HBOrder])

lemma hb1_error_at_a (Ω : Set (HBPoint 1)) (a : ℝ) (ha : a ≠ 0) (hΩ : IsOpen Ω)
    (h0 : HB1Point 0 ∈ Ω) (h1 : HB1Point a ∈ Ω) (u : HBPoint 1 → ℝ)
    (hu : HBIsSWIMLS (HB1Setting Ω a false) (HB1ZeroCentralData Ω a false (HBOne 1)) u) :
    HBPair (HB1Monomial 4) u 0 = HB1ErrorFormula a ∧
      (a = 2 → HBPair (HB1Monomial 4) u 0 = -705) := by
  have he := (hb1_zero_error Ω a false ha hΩ h0 h1 (HBOne 1) hb1_one_degree u hu).trans
    (hb1_error_formula_calc Ω a ha)
  refine ⟨he, fun h => ?_⟩
  rw [he,h]
  norm_num [HB1ErrorFormula]

lemma hb1_plain_gram (Ω : Set (HBPoint 1)) (j k : Fin 5) :
    HB1Gram Ω 1 true j k = if j = k then 1 else 0 := by
  classical
  unfold HB1Gram
  have he (s k : Fin 5) : HBObservation (HB1Setting Ω 1 true) 1 s (HB1Monomial k.val) =
      if s = k then 1 else 0 := by
    exact (hb1_shift_one s _ (hb1_monomial_degree k)).trans (hb1_coeff_monomial s k)
  simp_rw [he]
  simp [ite_mul, eq_comm]

lemma hb1_plain_error (Ω : Set (HBPoint 1)) (hΩ : IsOpen Ω)
    (h0 : HB1Point 0 ∈ Ω) (h1 : HB1Point 1 ∈ Ω) (u : HBPoint 1 → ℝ)
    (hu : HBIsSWIMLS (HB1Setting Ω 1 true) (HB1ZeroCentralData Ω 1 true (HBOne 1)) u) :
    HBPair (HB1Monomial 4) u 0 = 48 := by
  rw [hb1_zero_error Ω 1 true one_ne_zero hΩ h0 h1 (HBOne 1) hb1_one_degree u hu]
  have h (v : Fin 5 → ℝ) (r : Fin 5) : HB1GramAction Ω 1 true v r = v r := by
    classical
    simp [HB1GramAction, hb1_plain_gram, ite_mul]
  norm_num [h, hb1_coeff_one]

lemma hb_fit_subtract_polynomial (S : HBSetting) (y : HBValues S) (u : HBPoint S.d → ℝ)
    (hu : HBIsSWIMLS S y u) (p : HBPoly S.d) (hp : HBDegreeLE S.m p) :
    HBIsSWIMLS S (fun i s => y i s - HBObservation S i s p) (fun x => u x-HBEval p x) := by
  refine ⟨fun n => (hu.1 n).sub (hb_eval_smooth p n).contDiffOn, ?_⟩
  intro x hx hn
  obtain ⟨v,hv,hmin,he⟩ := hu.2 x hx hn
  have ho (w : HBPoly S.d) : HBObjective S y x (w+p) =
      HBObjective S (fun i s => y i s-HBObservation S i s p) x w := by
    unfold HBObjective
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    rw [← hb_observation_linear_apply, map_add, hb_observation_linear_apply, hb_observation_linear_apply]
    ring
  refine ⟨v-p, hb_degree_sub hv hp, ?_, ?_⟩
  · intro w hw
    rw [← ho, ← ho, sub_add_cancel]
    exact hmin (w+p) (hb_degree_add hw hp)
  · change u x-HBEval p x = HBEval (v-p) x
    rw [he]
    simp only [← hb_eval_linear_combination, map_sub]

lemma hb_pair_sub_local {d : ℕ} {U : Set (HBPoint d)} (hU : IsOpen U)
    (q : HBPoly d) (g h : HBPoint d → ℝ) (hg : ∀ n : ℕ, ContDiffOn ℝ n g U)
    (hh : ∀ n : ℕ, ContDiffOn ℝ n h U) (z : HBPoint d) (hz : z ∈ U) :
    HBPair q (fun x => g x-h x) z = HBPair q g z - HBPair q h z := by
  rw [show (fun x => g x-h x) = (fun x => g x + (-1 : ℝ)*h x) by funext x; ring]
  rw [hb_pair_add hU _ _ hg (fun n => contDiffOn_const.mul (hh n)) q hz,
    hb_pair_const_mul hU h hh (-1) q z hz]
  ring

lemma hb1_reproduction_one (Ω : Set (HBPoint 1)) (hΩ : IsOpen Ω)
    (h0 : HB1Point 0 ∈ Ω) (h1 : HB1Point 1 ∈ Ω)
    (y : HBValues (HB1Setting Ω 1 false)) (u : HBPoint 1 → ℝ)
    (hu : HBIsSWIMLS (HB1Setting Ω 1 false) y u) :
    HBReproduced (HB1Setting Ω 1 false) y u 0 (HB1Monomial 4) ∧
      HBPair (HB1Monomial 4) u 0 = 24*y 0 (4 : Fin 5) := by
  let S := HB1Setting Ω 1 false
  obtain ⟨p,hp,hpo⟩ := hb1_obs_interp Ω 1 false 0 (y 0)
  obtain ⟨h,hh,hho⟩ := hb1_obs_interp Ω 1 false 1 (fun s => y 1 s-HBObservation S 1 s p)
  have hdata : (fun i s => y i s-HBObservation S i s p) = HB1ZeroCentralData Ω 1 false h := by
    funext i s
    fin_cases i
    · change y 0 s-HBObservation S 0 s p = 0
      rw [hpo s, sub_self]
    · exact (hho s).symm
  have hu' := hb_fit_subtract_polynomial S y u hu p hp
  rw [hdata] at hu'
  have he := hb1_zero_error Ω 1 false one_ne_zero hΩ h0 h1 h hh _ hu'
  dsimp only at he
  have hc := hb1_gram_cancellation Ω h
  norm_num at he
  have hz : HBPair (HB1Monomial 4) (fun x => u x-HBEval p x) 0 = 0 := by
    rw [he]
    dsimp only at hc
    linarith only [hc]
  have hU0 : (0 : HBPoint 1) ∈ Ω := h0
  rw [hb_pair_sub_local hΩ _ _ _ hu.1 (fun n => (hb_eval_smooth p n).contDiffOn) 0 hU0] at hz
  have hpair := sub_eq_zero.mp hz
  refine ⟨⟨(hb1_member_degree Ω 1 false 0 _).mpr (hb1_monomial_degree 4), ?_⟩, ?_⟩
  · intro c hc
    change HBPair (HB1Monomial 4) u 0 = _
    rw [hpair, ← hc, hb_pair_combine S 0 c]
    apply Finset.sum_congr rfl
    intro s _
    exact congrArg (fun z => c s*z) (hpo s)
  · rw [hpair]
    have hpc : HB1Coefficients p 4 = y 0 4 := by
      rw [← hb1_observation_central Ω 1 false 4 p hp]
      exact hpo 4
    rw [HB1Monomial, hb_pair_monomial_eval_zero]
    change HB1Coefficients p 4 * (∏ j : Fin 1, ((4 : ℕ).factorial : ℝ)) = _
    rw [hpc]
    norm_num
    ring

lemma hb1_taylor_remainders (x : ℝ) (hx : x ≠ 1) :
    x^2/(x-1)^2 - x^2*(1+2*x+3*x^2) = x^5*((4-3*x)/(x-1)^2) ∧
    (x^2/(x-1)^2)^2-x^4 = x^5*((4-6*x+4*x^2-x^3)/(x-1)^4) := by
  constructor <;> field_simp [sub_ne_zero.mpr hx] <;> ring

lemma hb1_cancellation_expansion (Ω : Set (HBPoint 1)) (hΩ : IsOpen Ω)
    (h0 : HB1Point 0 ∈ Ω) (h1 : HB1Point 1 ∈ Ω) (h : HBPoly 1) (hh : HBDegreeLE 4 h) :
    HB1CancellationExpansion Ω h := by
  classical
  unfold HB1CancellationExpansion
  dsimp only
  refine ⟨?_, ?_, hb1_gram_cancellation Ω h⟩
  · intro x hx hx0 hx1 p hp j
    exact hb1_normal_zero Ω 1 false one_ne_zero hΩ h0 h1 h hh x hx hx0 hx1 p hp j
  · let S := HB1Setting Ω 1 false
    let y := HB1ZeroCentralData Ω 1 false h
    let p := hb_fit S y
    let B := HB1GramAction Ω 1 false
    let g := B (HB1Coefficients h)
    let Bg := B g
    let r (x : HBPoint 1) := B (B (g-B (HB1Coefficients (p x))))
    let w1 : HBPoint 1 → ℝ := fun x => (4-3*x 0)/(x 0-1)^2
    let w2 : HBPoint 1 → ℝ := fun x => (4-6*x 0+4*(x 0)^2-(x 0)^3)/(x 0-1)^4
    let R (x : HBPoint 1) (j : Fin 5) :=
      w1 x*g j - w2 x*Bg j + (x 0)/(x 0-1)^6 * r x j
    let bound : HBPoint 1 → ℝ := fun x => |w1 x| + ∑ j : Fin 5, |R x j|
    have hS := hb1_assumptions Ω 1 false one_ne_zero hΩ h0 h1
    let U : Set (HBPoint 1) := Ω ∩ {x | x 0 ≠ 1}
    have hU : IsOpen U := hΩ.inter (isOpen_ne_fun (continuous_apply 0) continuous_const)
    have hU0 : (0 : HBPoint 1) ∈ U := ⟨h0, by norm_num⟩
    have hsc (j : Fin 5) (n : ℕ) : ContDiffOn ℝ n (fun x => HB1Coefficients (p x) j) U :=
      (hb_fit_smooth_coeff S hS y (fun _ => j.val) n).mono Set.inter_subset_left
    have hsr (j : Fin 5) (n : ℕ) : ContDiffOn ℝ n (fun x => r x j) U := by
      unfold r B
      apply hb1_gram_smooth
      intro j n
      apply hb1_gram_smooth
      intro k n
      exact contDiffOn_const.sub (hb1_gram_smooth Ω 1 false _ hsc k n)
    have hsw1 : ContinuousOn w1 U := by
      unfold w1
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro x hx
        exact pow_ne_zero _ (sub_ne_zero.mpr hx.2)
    have hsw2 : ContinuousOn w2 U := by
      unfold w2
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro x hx
        exact pow_ne_zero _ (sub_ne_zero.mpr hx.2)
    have hsR (j : Fin 5) : ContinuousOn (fun x => R x j) U := by
      unfold R
      apply ContinuousOn.add ((hsw1.mul continuousOn_const).sub (hsw2.mul continuousOn_const))
      apply ContinuousOn.mul _ (hsr j 0).continuousOn
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro x hx
        exact pow_ne_zero _ (sub_ne_zero.mpr hx.2)
    have hsb : ContinuousOn bound U := by
      unfold bound
      exact hsw1.abs.add (continuousOn_finsetSum _ fun j _ => (hsR j).abs)
    have hb : ContinuousAt bound (0 : HBPoint 1) := hsb.continuousAt (hU.mem_nhds hU0)
    have hpt : Continuous HB1Point := by
      apply continuous_pi
      intro j
      exact continuous_id
    have hbc : ContinuousAt (fun x : ℝ => bound (HB1Point x)) 0 := by
      have hbb : ContinuousAt bound (HB1Point 0) := by rw [hb1_point_zero]; exact hb
      exact hbb.comp (hpt.continuousAt : ContinuousAt HB1Point (0 : ℝ))
    obtain ⟨δ1,hδ1,hclose⟩ := Metric.continuousAt_iff.mp hbc 1 zero_lt_one
    have hopen : IsOpen (HB1Point ⁻¹' Ω) := hΩ.preimage hpt
    obtain ⟨δ2,hδ2,hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
    let δ := min δ1 (min δ2 (1/2 : ℝ))
    let C := bound 0 + 1
    have hδ : 0 < δ := lt_min hδ1 (lt_min hδ2 (by norm_num))
    have hd1 : δ ≤ δ1 := min_le_left _ _
    have hd2 : δ ≤ δ2 := (min_le_right _ _).trans (min_le_left _ _)
    have hd3 : δ ≤ (1/2 : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
    have hC : 0 ≤ C := by
      unfold C bound
      exact add_nonneg (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => abs_nonneg _)) zero_le_one
    refine ⟨C, δ, hC, hδ, hd3.trans_lt (by norm_num), ?_, ?_⟩
    · intro x hx
      exact hball (by simpa [Metric.mem_ball, Real.dist_eq] using hx.trans_le hd2)
    · intro x hx0 hxδ
      have hxΩ : HB1Point x ∈ Ω := hball (by simpa [Metric.mem_ball, Real.dist_eq] using hxδ.trans_le hd2)
      have hxne : x ≠ 0 := by simpa using hx0.ne'
      have hx1 : x ≠ 1 := by
        intro h
        rw [h, abs_one] at hxδ
        linarith
      have hclose' := hclose (x := x) (by simpa [Real.dist_eq] using hxδ.trans_le hd1)
      have hbnd : bound (HB1Point x) ≤ C := by
        rw [Real.dist_eq, abs_lt] at hclose'
        change bound (HB1Point x) ≤ bound 0 + 1
        rw [hb1_point_zero] at hclose'
        linarith [hclose'.2]
      have hb1 : |w1 (HB1Point x)| ≤ C := le_trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg (R (HB1Point x) j))) hbnd
      have hbR (j : Fin 5) : |R (HB1Point x) j| ≤ C := le_trans
        (le_trans (Finset.single_le_sum (fun k _ => abs_nonneg (R (HB1Point x) k)) (Finset.mem_univ j))
          (le_add_of_nonneg_left (abs_nonneg (w1 (HB1Point x))))) hbnd
      obtain ⟨ht,ht2⟩ := hb1_taylor_remainders x hx1
      constructor
      · rw [ht, abs_mul, abs_pow]
        exact (mul_le_mul_of_nonneg_left hb1 (pow_nonneg (abs_nonneg x) _)).trans_eq (mul_comm _ _)
      · intro q hq j
        have hn : ∀ i : Fin S.K, HB1Point x ≠ S.nodes i := by
          intro i hi
          fin_cases i
          · exact hxne (congrFun hi 0)
          · exact hx1 (congrFun hi 0)
        have hfit : q = p (HB1Point x) := hb_fit_unique S hS y hxΩ hn q hq.1 (hq.2 _ (hb_fit_degree S y _))
        have hnormal (k : Fin 5) := hb1_normal_zero Ω 1 false one_ne_zero hΩ h0 h1 h hh x hxΩ hxne hx1 q hq k
        have he := hb1_resolvent_coeff Ω 1 false (HB1Coefficients q) g (x^2/(x-1)^2) hnormal j
        have her : HB1Coefficients q j - (x^2*(1+2*x+3*x^2)*g j-x^4*Bg j) =
            x^5 * R (HB1Point x) j := by
          rw [he]
          have hRval : r (HB1Point x) = HB1GramAction Ω 1 false
              (HB1GramAction Ω 1 false (g-HB1GramAction Ω 1 false (HB1Coefficients q))) := by
            rw [hfit]
          unfold R
          rw [hRval]
          dsimp [w1,w2,HB1Point,Bg,B]
          field_simp [sub_ne_zero.mpr hx1]
          ring
        change |HB1Coefficients q j-(x^2*(1+2*x+3*x^2)*g j-x^4*Bg j)| ≤ _
        rw [her, abs_mul, abs_pow]
        exact (mul_le_mul_of_nonneg_left (hbR j) (pow_nonneg (abs_nonneg x) _)).trans_eq (mul_comm _ _)

lemma hb1_exceptional_one : (1 : ℝ) ∈ HB1Exceptional false := by
  refine ⟨one_ne_zero, ?_⟩
  intro Ω hΩ h0 h1 y u hu
  exact (hb1_reproduction_one Ω hΩ h0 h1 y u hu).1

lemma hb1_zero_data_reproduced_value (Ω : Set (HBPoint 1)) (a : ℝ) (plain : Bool)
    (h : HBPoly 1) (u : HBPoint 1 → ℝ)
    (hr : HBReproduced (HB1Setting Ω a plain) (HB1ZeroCentralData Ω a plain h) u 0 (HB1Monomial 4)) :
    HBPair (HB1Monomial 4) u 0 = 0 := by
  obtain ⟨c,hc⟩ := hr.1
  have he := hr.2 c hc
  simpa [HB1ZeroCentralData, HB1Setting, hb1_point_zero] using he

lemma hb1_not_exceptional_two : (2 : ℝ) ∉ HB1Exceptional false := by
  intro he
  let Ω : Set (HBPoint 1) := Set.univ
  let S := HB1Setting Ω 2 false
  let y := HB1ZeroCentralData Ω 2 false (HBOne 1)
  have hS := hb1_assumptions Ω 2 false (by norm_num) isOpen_univ (Set.mem_univ _) (Set.mem_univ _)
  obtain ⟨u,hu,_⟩ := (hb_fits S hS y).2
  have hr := he.2 Ω isOpen_univ (Set.mem_univ _) (Set.mem_univ _) y u hu
  have hzero := hb1_zero_data_reproduced_value Ω 2 false (HBOne 1) u hr
  have herr := (hb1_error_at_a Ω 2 (by norm_num) isOpen_univ (Set.mem_univ _) (Set.mem_univ _) u hu).2 rfl
  linarith

lemma hb1_not_exceptional_plain : (1 : ℝ) ∉ HB1Exceptional true := by
  intro he
  let Ω : Set (HBPoint 1) := Set.univ
  let S := HB1Setting Ω 1 true
  let y := HB1ZeroCentralData Ω 1 true (HBOne 1)
  have hS := hb1_assumptions Ω 1 true one_ne_zero isOpen_univ (Set.mem_univ _) (Set.mem_univ _)
  obtain ⟨u,hu,_⟩ := (hb_fits S hS y).2
  have hr := he.2 Ω isOpen_univ (Set.mem_univ _) (Set.mem_univ _) y u hu
  have hzero := hb1_zero_data_reproduced_value Ω 1 true (HBOne 1) u hr
  have herr := hb1_plain_error Ω isOpen_univ (Set.mem_univ _) (Set.mem_univ _) u hu
  linarith

lemma hb1_exceptional_subset : HB1Exceptional false ⊂ {a : ℝ | a ≠ 0} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun a ha => ha.1, ?_⟩
  intro he
  apply hb1_not_exceptional_two
  rw [he]
  norm_num

lemma hb1_exceptional_ne : HB1Exceptional false ≠ HB1Exceptional true := by
  intro he
  exact hb1_not_exceptional_plain (he ▸ hb1_exceptional_one)


theorem example_4_20_exceptional_exact_reproduction_through : _root_.part1 :=
  by
    unfold part1
    obtain ⟨hL, hLn, hLL, hLLn⟩ := hb1_laplacians
    refine ⟨hL, hLn, hLL, hLLn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a Ω ha hΩ h0 h1
      dsimp only
      have hS := hb1_assumptions Ω a false ha hΩ h0 h1
      have hT := hb1_assumptions Ω a true ha hΩ h0 h1
      refine ⟨hS, hT, hb1_other_unisolvent Ω a false, hb1_other_unisolvent Ω a true,
        hb1_invariant Ω a false, hb1_null Ω a false, hb1_member_degree Ω a false 0,
        hb1_member_degree Ω a false 1, fun p => (hb1_member_degree Ω a true 1 p).trans
          (hb1_member_degree Ω a false 1 p).symm, fun s p hp => hb1_shift s a p hp,
        hb1_central_gram Ω a false, ?_, fun y => hb_fits _ hT y,
        fun h hh => hb_polynomial_fit _ hS h hh, ?_, ?_⟩
      · intro y
        refine ⟨(hb_fits _ hS y).1, (hb_fits _ hS y).2, hb1_obs_unique Ω a false 0 (y 0),
          hb1_obs_unique Ω a false 1 (y 1), ?_⟩
        intro u hu ha1
        subst a
        exact hb1_reproduction_one Ω hΩ h0 h1 y u hu
      · exact hb1_error_at_a Ω a ha hΩ h0 h1
      · intro ha1
        subst a
        obtain ⟨h00,h01,h02,h03,h04⟩ := hb1_gram_first_row Ω
        exact ⟨hb1_shift_one,h00,h01,h02,h03,h04,hb1_cancellation_expansion Ω hΩ h0 h1,
          hb1_plain_error Ω hΩ h0 h1⟩
    · exact hb1_exceptional_one
    · exact hb1_not_exceptional_two
    · exact hb1_not_exceptional_plain
    · exact ⟨1, hb1_exceptional_one⟩
    · exact hb1_exceptional_subset
    · exact hb1_exceptional_ne


theorem example_4_23_failure_of_generic_necessity_for_nonhomogeneous : _root_.part2 :=
  by
    unfold part2
    obtain ⟨hL,hLn,hLL⟩ := hb6_radial_laplacians
    refine ⟨hb_radial_symbol_degree,hb6_radial_eval,hL,hLn,hLL,hb6_index_card,?_⟩
    intro e
    refine ⟨hb6_basis_properties e, hb6_dual_exists_unique e, hb6_general_position_dense e, ?_, ?_⟩
    · exact hb6_kernel_identities e
    · intro qs hq
      refine ⟨hb6_dual_independent e qs hq, hb6_quadratic_dual e qs hq,
        hb6_dual_coordinates e qs hq, hb6_degree_coupling e qs hq, ?_⟩
      intro N a Ω hai ha0 hΩ h0 haΩ
      dsimp only
      have hS := hb6_assumptions e Ω a qs hq hai ha0 hΩ h0 haΩ
      have hm := hb6_central_member e Ω a qs hq
      have hi := hb6_central_invariant e Ω a qs hq
      have hqmem := (hm HB6RadialSymbol).mpr hb_radial_symbol_degree
      refine ⟨hS, hm, hqmem, hi, hi _ hqmem, hb6_central_null e Ω a qs hq,
        hb6_other_unisolvent e Ω a qs, fun h hh => hb_polynomial_fit _ hS h hh, ?_⟩
      intro y
      exact ⟨(hb_fits _ hS y).1, (hb_fits _ hS y).2,
        hb6_reproduction e Ω a qs hq hai ha0 hΩ h0 haΩ y⟩

