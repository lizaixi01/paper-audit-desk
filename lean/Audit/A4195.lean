import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4195

open scoped Classical
open MeasureTheory

/-- The labels in the paper are shifted by one. A distinguished centre is
    quantified explicitly, so no vertex is chosen in an empty graph. -/
abbrev Net (n : ℕ) := SimpleGraph (Fin n)

noncomputable def deg {V : Type} (G : SimpleGraph V) (x : V) : ℕ :=
  (G.neighborSet x).ncard

def bounded {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ x, (G.neighborSet x).Finite ∧ deg G x ≤ d

def regular {n : ℕ} (G : Net n) (d : ℕ) : Prop :=
  ∀ x, deg G x = d

def graphs (n d : ℕ) : Set (Net n) := {G | regular G d}

noncomputable def chance {A : Type} (s : Set A) (p : A → Prop) : ℝ :=
  ({x ∈ s | p x}.ncard : ℝ) / s.ncard

def largeN (d : ℕ) (p : ℕ → Prop) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, 2 ≤ n → d < n → Even (n*d) → p n

/-- Outside a set of probability little o of n raised to b, along the
    admissible sizes. The sample space must actually be nonempty. -/
def typical (d : ℕ) (b : ℝ) (p : ∀ n, Net n → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → largeN d fun n =>
    (graphs n d).Nonempty ∧
    chance (graphs n d) (fun G => ¬ p n G) ≤ ε * (n : ℝ) ^ b

noncomputable def scale (d : ℕ) : ℝ := Real.sqrt ((d : ℝ) - 1)

noncomputable def semicircle (x : ℝ) : ℝ :=
  Real.sqrt (max 0 (4 - x^2)) / (2 * Real.pi)

noncomputable def sc (z : ℂ) : ℂ :=
  ∫ x : ℝ, (semicircle x : ℂ) / ((x : ℂ) - z)

noncomputable def km (d : ℕ) (z : ℂ) : ℂ :=
  ∫ x : ℝ in Set.Icc (-2 : ℝ) 2,
    ((semicircle x / (1 + 1 / ((d : ℝ) - 1) - x^2 / d) : ℝ) : ℂ) / ((x : ℂ) - z)

noncomputable def rate (d : ℕ) (z : ℂ) : ℝ := ‖sc z‖ / scale d

/-- Equation (B.7), including the square summability condition.
    For bounded degrees, real adjacency is bounded self-adjoint, and the
    upper half plane gives a unique such row also on infinite graphs. -/
def resolventRow {V : Type} (G : SimpleGraph V) (d : ℕ) (z : ℂ)
    (x : V) (f : V → ℂ) : Prop :=
  Summable (fun y => ‖f y‖ ^ 2) ∧ ∀ y,
    (∑' k : G.neighborSet y, f k.val) / (scale d : ℂ) - z * f y =
      if x = y then 1 else 0

noncomputable def green {V : Type} (G : SimpleGraph V) (d : ℕ)
    (z : ℂ) (x : V) : V → ℂ :=
  Classical.epsilon (resolventRow G d z x)

/-- A base vertex v, or a branch number at v and a finite word
    over the d minus one possible subsequent children. -/
abbrev TreeVertex {V : Type} (G : SimpleGraph V) (d : ℕ) (g : V → ℕ) :=
  Σ v : V, Option (Fin (d - g v - deg G v) × List (Fin (d-1)))

def extendTree {V : Type} (G : SimpleGraph V) (d : ℕ)
    (g : V → ℕ) : SimpleGraph (TreeVertex G d g) :=
  SimpleGraph.fromRel fun x y =>
    (∃ v w, G.Adj v w ∧ x = ⟨v, none⟩ ∧ y = ⟨w, none⟩) ∨
    ∃ (v : V) (k : Fin (d - g v - deg G v)),
      (x = ⟨v, none⟩ ∧ y = ⟨v, some (k, [])⟩) ∨
      ∃ (b : Fin (d-1)) (s : List (Fin (d-1))),
        x = ⟨v, some (k, s)⟩ ∧ y = ⟨v, some (k, b :: s)⟩

noncomputable def treeP {V : Type} (G : SimpleGraph V) (d : ℕ)
    (g : V → ℕ) (z : ℂ) (x y : V) : ℂ :=
  green (extendTree G d g) d z ⟨x, none⟩ ⟨y, none⟩

/-- Keep a common ambient vertex type, isolating vertices outside U.
    Statements about a deletion quantify only over surviving vertices. -/
def keep {V : Type} (G : SimpleGraph V) (U : Set V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => x ∈ U ∧ y ∈ U ∧ G.Adj x y

def ballV {V : Type} (G : SimpleGraph V) (x : V) (r : ℕ) : Set V :=
  {y | G.edist x y ≤ r}

def ballG {V : Type} (G : SimpleGraph V) (x : V) (r : ℕ) : SimpleGraph V :=
  keep G (ballV G x r)

def layer {V : Type} (G : SimpleGraph V) (x : V) (r : ℕ) : Set V :=
  {y | G.edist x y = r}

/-- An edge is in a walk of length at most r if either orientation
    connects the two endpoints within the length budget. -/
def localEdges {V : Type} (G : SimpleGraph V) (i j : V) (r : ℕ) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => G.Adj x y ∧ G.edist i x + 1 + G.edist y j ≤ r

noncomputable def localP {V : Type} (G : SimpleGraph V) (d r : ℕ)
    (z : ℂ) (i j : V) : ℂ :=
  treeP (localEdges G i j r) d (fun x => d - deg G x) z i j

def approxOn {V : Type} (G : SimpleGraph V) (d r : ℕ)
    (z : ℂ) (U : Set V) (K : ℝ) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U,
    ‖green G d z i j - localP G d r z i j‖ ≤ K * ‖sc z‖ * rate d z ^ r

noncomputable def logN (n : ℕ) := Real.log (n : ℝ)
noncomputable def baseLog (d : ℕ) (x : ℝ) := Real.logb ((d : ℝ) - 1) x

def away (a : ℝ) (n : ℕ) (z : ℂ) : Prop :=
  (logN n) ^ (1 - a / 2) ≤ ‖z - 2‖ ∧ (logN n) ^ (1 - a / 2) ≤ ‖z + 2‖

def spectral (a : ℝ) (n : ℕ) (z : ℂ) : Prop :=
  0 < z.im ∧ (logN n) ^ (48*a + 1) / (n : ℝ) ≤ z.im ∧ away a n z

def hypotheses (a : ℝ) (w d : ℕ) : Prop :=
  4 < a ∧ 8 ≤ w ∧ ((w : ℝ) + 1) * 2 ^ (2*w + 45) ≤ scale d

noncomputable def empirical {n : ℕ} (G : Net n) (d : ℕ) (z : ℂ) : ℂ :=
  (∑ i, green G d z i i) / (n : ℂ)

/-- Theorem 1.1. The bound and the exceptional event are uniform in z. -/
def claim_1 : Prop :=
  ∀ (a : ℝ) (w d : ℕ), hypotheses a w d →
    ∃ C : ℝ, 0 < C ∧ typical d (8 - (w : ℝ)) fun n G =>
      ∀ z, spectral a n z →
        ‖empirical G d z - km d z‖ ≤ C * logN n ^ (-a)

def eigen {n : ℕ} (G : Net n) (d : ℕ) (t : ℝ) (v : Fin n → ℝ) : Prop :=
  v ≠ 0 ∧ ∀ i, (∑ j, if G.Adj i j then v j else 0) / scale d = t * v i

noncomputable def l2 {n : ℕ} (v : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

/-- Theorem 1.2. -/
def claim_2 : Prop :=
  ∀ (a : ℝ) (w d : ℕ), hypotheses a w d →
    typical d (8 - (w : ℝ)) fun n G =>
      ∀ (t : ℝ) (v : Fin n → ℝ), eigen G d t v → away a n t →
        ∀ i, |v i| ≤ Real.sqrt 2 * logN n ^ (24*a + 1/2) / Real.sqrt n * l2 v

/-- Corollary 1.3. Test vectors and sets are fixed before sampling G.
    Allow their number and all coordinates to vary with the size. -/
def claim_3 : Prop :=
  ∀ (a : ℝ) (w d : ℕ), hypotheses a w d →
    ∀ M : ℕ → ℕ, (∀ n, 0 < M n) →
      (∀ u : ∀ n, Fin (M n) → Fin n → ℝ,
        (∀ n ≥ 2, ∀ m, l2 (u n m) = 1 ∧ ∑ i, u n m i = 0) →
        typical d (8 - (w : ℝ)) fun n G =>
          ∀ (t : ℝ) (v : Fin n → ℝ), eigen G d t v → l2 v = 1 → away a n t →
            ∀ m, |∑ i, u n m i * v i| ≤
              logN n ^ (24*a + 1/2) * (logN n + logN (M n))^2 / Real.sqrt n ∧
              |∑ i, u n m i * (v i)^2| ≤
              logN n ^ (48*a + 1) * (logN n + logN (M n))^2 / n) ∧
      (∀ X : ∀ n, Fin (M n) → Finset (Fin n), ∃ C : ℝ, 0 < C ∧
        typical d (8 - (w : ℝ)) fun n G =>
          ∀ (t : ℝ) (v : Fin n → ℝ), eigen G d t v → l2 v = 1 → away a n t →
            ∀ m, |(∑ i ∈ X n m, v i ^ 2) - ((X n m).card : ℝ) / n| ≤
              C * logN n ^ (48*a + 1) * (logN n + logN (M n))^2 *
                Real.sqrt (X n m).card / n)

/-- Theorem 2.4 uses a floor. -/
def claim_4 : Prop :=
  ∀ (a : ℝ) (w d : ℕ), hypotheses a w d →
    typical d (8 - (w : ℝ)) fun n G =>
      let r := 2 * ⌊a * baseLog d (logN n)⌋₊ + 1
      ∀ z, spectral a n z → approxOn G d r z Set.univ 1

/-- Excess at most w means at most w edges suffice to leave a forest. -/
def fewCycles {V : Type} (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ H : SimpleGraph V, H ≤ G ∧ H.IsAcyclic ∧
    (G.edgeSet \ H.edgeSet).Finite ∧ (G.edgeSet \ H.edgeSet).ncard ≤ w

noncomputable def rad (d n : ℕ) (κ : ℝ) : ℕ := ⌊κ * baseLog d n⌋₊

def shortStructure {n : ℕ} (G : Net n) (w R : ℕ) (δ : ℝ) : Prop :=
  (∀ x, fewCycles (ballG G x R) w) ∧
    (({x | ¬ (ballG G x R).IsAcyclic} : Set (Fin n)).ncard : ℝ) ≤ (n : ℝ) ^ δ

/-- Proposition 4.1. -/
def claim_5 : Prop :=
  ∀ (d w : ℕ) (δ : ℝ), 3 ≤ d → 1 ≤ w → 0 < δ →
    ∀ κ : ℝ, 0 < κ → κ < δ / (2*w + 2) →
      typical d (δ - w) fun n G => shortStructure G w (rad d n κ) δ

/-- Edge names E, with separate orientations also at loops. No finiteness
    or regularity of the multigraph is assumed. -/
def tailV {V E : Type} (ends : E → V × V) (e : E × Bool) : V :=
  if e.2 then (ends e.1).1 else (ends e.1).2

def headV {V E : Type} (ends : E → V × V) (e : E × Bool) : V :=
  if e.2 then (ends e.1).2 else (ends e.1).1

def route {V E : Type} (ends : E → V × V) (x y : V) (p : List (E × Bool)) : Prop :=
  (x :: p.map (headV ends)) = p.map (tailV ends) ++ [y]

/-- The explicit vertex condition preceding Proposition 4.2. -/
def noBack {V E : Type} (ends : E → V × V) (p : List (E × Bool)) : Prop :=
  ∀ (a b : List (E × Bool)) (e f : E × Bool),
    p = a ++ e :: f :: b → tailV ends e ≠ headV ends f

def excessMulti {V E : Type} (ends : E → V × V) (w : ℕ) : Prop :=
  ∃ cut : Finset E, cut.card ≤ w ∧ ∀ e ∉ cut,
    ¬ ∃ p, route ends (ends e).1 (ends e).2 p ∧ ∀ f ∈ p, f.1 ≠ e ∧ f.1 ∉ cut

def atMost {A : Type} (p : A → Prop) (k : ℕ) : Prop :=
  Nonempty ({u // p u} ↪ Fin k)

/-- Proposition 4.2. Subgraphs are specified by their edges, adjoining
    isolated vertices does not affect these counts. -/
def claim_6 : Prop :=
  ∀ (V E : Type) (ends : E → V × V) (w : ℕ), excessMulti ends w →
    ∀ i j : V,
      (∀ L k : ℕ, 1 ≤ k →
        (∃ p, route ends i j p ∧ p.length = L) →
        (∀ p, route ends i j p → L ≤ p.length) →
        atMost (fun p => route ends i j p ∧ noBack ends p ∧ p.length = L + k - 1)
          (2 ^ (w*k))) ∧
      (∀ (H : Set E) (l k : ℕ), 0 < l → 1 ≤ k →
        (∀ p, route ends i j p → p.length ≤ l → ∀ e ∈ p, e.1 ∈ H) →
        atMost (fun p => route ends i j p ∧ noBack ends p ∧ p.length = l + k ∧
          ∃ e ∈ p, e.1 ∉ H) (2 ^ (w*(k+1)+1)))

/-- Parameter choices in Section 3.1. -/
structure Params where
  a : ℝ
  w : ℕ
  d : ℕ
  δ : ℝ
  κ : ℝ

def Params.rangeOK (p : Params) : Prop :=
  4 < p.a ∧ 0 < p.δ ∧ p.δ < 1 / (p.w : ℝ) ∧ 0 < p.κ ∧
    p.κ < p.δ / (2*p.w + 2)

def Params.ok (p : Params) : Prop := p.rangeOK ∧ hypotheses p.a p.w p.d

noncomputable def Params.R (p : Params) (n : ℕ) := rad p.d n p.κ

noncomputable def Params.start (p : Params) (n : ℕ) : ℕ :=
  ⌈p.a * baseLog p.d (logN n)⌉₊

def Params.admits (p : Params) (n l : ℕ) : Prop :=
  p.start n ≤ l ∧ l ≤ 2 * p.start n

def Params.bar (p : Params) {n : ℕ} (G : Net n) : Prop :=
  regular G p.d ∧ shortStructure G p.w (p.R n) p.δ

def boundaryE {V : Type} (G : SimpleGraph V) (T : Set V) : Set (V × V) :=
  {e | G.Adj e.1 e.2 ∧ e.1 ∈ T ∧ e.2 ∉ T}

def outside {V : Type} (G : SimpleGraph V) (T : Set V) : SimpleGraph V :=
  keep G Tᶜ

def eraseInside {V : Type} (G : SimpleGraph V) (T : Set V) : SimpleGraph V :=
  SimpleGraph.fromRel fun i j => G.Adj i j ∧ ¬ (i ∈ T ∧ j ∈ T)

def closeBy {V : Type} (G : SimpleGraph V) (i j : V) (r : ℕ) : Prop :=
  G.edist i j ≤ r

def closeBoundary {n : ℕ} (G : Net n) (o : Fin n) (w R l : ℕ) : Prop :=
  let T := ballV G o l
  let B := boundaryE G T
  let H := outside G T
  ({e ∈ B | ∃ f ∈ B, f ≠ e ∧ closeBy H e.2 f.2 (R/2)}).ncard ≤ 2*w ∧
    ∀ x ∉ T, ({e ∈ B | closeBy H x e.2 (R/2)}).ncard ≤ w+1 ∧
      ({v ∈ layer G o l | closeBy (eraseInside G T) x v (R/2)}).ncard ≤ w+1

/-- Proposition 4.3, with the printed little o condition on the radii. -/
def claim_7 : Prop :=
  ∀ (d w : ℕ) (R l : ℕ → ℕ), 3 ≤ d →
    (∀ ε : ℝ, 0 < ε → largeN d fun n => 0 < R n ∧ (l n : ℝ) ≤ ε * R n) →
    largeN d fun n => ∀ (G : Net n) (o : Fin n),
      regular G d → fewCycles (ballG G o (R n)) w → closeBoundary G o w (R n) (l n)

def componentOf {V : Type} (G : SimpleGraph V) (x : V) : Set V :=
  {y | G.Reachable x y}

def deficitBound {n : ℕ} (B : Net n) (U : Set (Fin n)) (cap : ℕ) : Prop :=
  let D := outside B U
  ∀ x ∉ U, (∑ y ∈ (componentOf D x).toFinset, (deg B y - deg D y)) ≤ cap

/-- Proposition 4.4. B has zero deficit before deleting vertices. -/
def claim_8 : Prop :=
  ∀ (n d w R l : ℕ) (G : Net n) (o : Fin n), 3 ≤ d → regular G d →
    let B := ballG G o R
    let T := ballV G o l
    fewCycles B w →
      deficitBound B T (w+1) ∧ ∀ U ⊆ T, deficitBound B U (w + U.ncard)

def annulusGroups {n : ℕ} (G : Net n) (o : Fin n) (R l : ℕ) :
    Set (Set (Fin n × Fin n)) :=
  let T := ballV G o l
  let B := boundaryE G T
  let D := outside (ballG G o R) T
  (fun e : Fin n × Fin n => {f ∈ B | D.Reachable e.2 f.2}) '' B

/-- Lemma 4.5. Count the non-singleton classes and the edges in their union. -/
def claim_9 : Prop :=
  ∀ (n d w R l : ℕ) (G : Net n) (o : Fin n), 3 ≤ d → regular G d →
    fewCycles (ballG G o R) w → l < R →
      let A := annulusGroups G o R l
      let B := {S ∈ A | 1 < S.ncard}
      B.ncard ≤ w ∧ (⋃₀ B).ncard ≤ 2*w ∧ ∀ S ∈ A, S.ncard ≤ w+1

/-- In a rooted tree the common ancestor has depth
    (dist(o,x) + dist(o,y) - dist(x,y)) / 2. -/
noncomputable def ancestorDepth {V : Type} (G : SimpleGraph V) (o x y : V) : ℕ :=
  (G.dist o x + G.dist o y - G.dist x y) / 2

/-- Proposition 5.1. Both infinite trees, including the root identity. -/
def claim_10 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (V : Type) [Infinite V] (G : SimpleGraph V),
    G.IsTree → bounded G d → ∀ z : ℂ, 0 < z.im →
      let t := -sc z / (scale d : ℂ)
      ((∀ x, deg G x = d) → ∀ x y, green G d z x y = km d z * t ^ G.dist x y) ∧
      (∀ o : V, deg G o = d - 1 → (∀ x, x ≠ o → deg G x = d) →
        (∀ x y, green G d z x y =
          km d z * (1 - t ^ (2 * ancestorDepth G o x y + 2)) * t ^ G.dist x y) ∧
        green G d z o o = sc z)

noncomputable def decay {V : Type} (G : SimpleGraph V) (x y : V) (q : ℝ) : ℝ :=
  if G.Reachable x y then q ^ G.dist x y else 0

def deficitOK {n : ℕ} (G : Net n) (d : ℕ) (g : Fin n → ℕ) : Prop :=
  ∀ x, deg G x + g x ≤ d

def pieceBounds {n : ℕ} (G : Net n) (w : ℕ) (g : Fin n → ℕ) : Prop :=
  ∀ x, fewCycles (keep G (componentOf G x)) w ∧
    (∑ y ∈ (componentOf G x).toFinset, g y) ≤ 8*w

/-- Proposition 5.2. A subgraph inherits g, and the extra isolated
    vertices do not enter either Green entry. -/
def claim_11 : Prop :=
  ∀ (w d n : ℕ), 6 ≤ w → 2 ^ (w+2) ≤ scale d →
    ∀ (G : Net n) (g : Fin n → ℕ), deficitOK G d g → pieceBounds G w g →
      ∀ z : ℂ, 0 < z.im → ∀ i j : Fin n,
        ‖treeP G d g z i j‖ ≤ 2 ^ (w+2) * ‖sc z‖ * decay G i j (rate d z) ∧
        ‖treeP G d g z i i - km d z‖ ≤ ‖sc z‖ / 4 ∧
        ∀ (H : Net n) (l : ℕ), H ≤ G → 0 < l → localEdges G i j l ≤ H →
          ‖treeP G d g z i j - treeP H d g z i j‖ ≤
            2 ^ (2*w+3) * ‖sc z‖ * rate d z ^ (l+1)

noncomputable def normalized {n : ℕ} (G : Net n) (d : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if G.Adj i j then (scale d : ℂ)⁻¹ else 0

noncomputable def effective {n : ℕ} (G : Net n) (d : ℕ) (g : Fin n → ℕ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  normalized G d + Matrix.diagonal fun x =>
    (-sc z * ((d : ℂ) - g x - deg G x) / (scale d : ℂ)) / (scale d : ℂ)

/-- Lemma 5.4. The complex loop weight is normalized once more in H₂. -/
def claim_12 : Prop :=
  ∀ (d n : ℕ), 3 ≤ d → ∀ (G : Net n) (g : Fin n → ℕ), deficitOK G d g →
    ∀ z : ℂ, 0 < z.im →
      let A := effective G d g z - z • (1 : Matrix (Fin n) (Fin n) ℂ)
      IsUnit A ∧ ∀ i j, treeP G d g z i j = A⁻¹ i j

/-- Proposition 6.1. No bound on the number of bad centres is imposed. -/
def claim_13 : Prop :=
  ∀ p : Params, p.rangeOK → 6 ≤ p.w → 2 ^ (p.w+2) ≤ scale p.d →
    largeN p.d fun n => ∀ l, p.admits n l → ∀ G : Net n, regular G p.d →
      (∀ x, fewCycles (ballG G x (p.R n)) p.w) →
      ∀ z : ℂ, 0 < z.im → 2 * (p.d : ℝ) - 1 ≤ ‖z‖ →
        approxOn G p.d (2*l+1) z Set.univ (1/2)

/-- Lemma 6.2 uses the whole exterior of the disk. The finite inverse
    also gives the resolvent there for real z. -/
def claim_14 : Prop :=
  ∀ (d n : ℕ), 3 ≤ d → ∀ G : Net n, bounded G d →
    ∀ z : ℂ, 2 * (d : ℝ) - 1 ≤ ‖z‖ →
      let A := normalized G d - z • (1 : Matrix (Fin n) (Fin n) ℂ)
      IsUnit A ∧ ∀ i j, ‖A⁻¹ i j‖ ≤ 1 / (d : ℝ) ∧
        ‖A⁻¹ i j‖ ≤ decay G i j (scale d)⁻¹

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Draw (n : ℕ) := Edge n → Edge n

/-- The product of independent uniform oriented outside edges is sampled
    by a single uniform draw of a function on the boundary. Off its
    domain the function is fixed to the identity, for a unique encoding. -/
def samples {n : ℕ} (G : Net n) (o : Fin n) (l : ℕ) : Set (Draw n) :=
  let T := ballV G o l
  let B := boundaryE G T
  {s | (∀ i ∈ B, (outside G T).Adj (s i).1 (s i).2) ∧ ∀ i ∉ B, s i = i}

structure Swap (n : ℕ) where
  G : Net n
  o : Fin n
  l : ℕ
  s : Draw n

variable {n : ℕ}

def Swap.T (u : Swap n) := ballV u.G u.o u.l
def Swap.B (u : Swap n) := boundaryE u.G u.T
def Swap.D (u : Swap n) := outside u.G u.T
def Swap.b (u : Swap n) (i : Edge n) := (u.s i).1
def Swap.c (u : Swap n) (i : Edge n) := (u.s i).2
def Swap.valid (u : Swap n) := u.s ∈ samples u.G u.o u.l
noncomputable def Swap.mu (u : Swap n) := u.B.ncard
noncomputable def Swap.r (u : Swap n) := 2*u.l+1

def pairEdge (e : Edge n) (x y : Fin n) : Prop :=
  e = (x,y) ∨ e = (y,x)

def Swap.support (u : Swap n) (i : Edge n) : Set (Fin n) :=
  {i.1, i.2, u.b i, u.c i}

def Swap.W (u : Swap n) : Set (Edge n) :=
  {i ∈ u.B | (u.support i).ncard = 4 ∧
    (∀ x ∈ u.support i, ∀ y ∈ u.support i, u.G.Adj x y ↔
      pairEdge i x y ∨ pairEdge (u.s i) x y) ∧
    ∀ j ∈ u.B, j ≠ i → (u.support i ∩ u.support j).ncard ≤ 1}

noncomputable def Swap.nu (u : Swap n) := u.W.ncard

noncomputable def Swap.aNew (u : Swap n) (i : Edge n) : Fin n :=
  if i ∈ u.W then u.c i else i.2

def Swap.hat (u : Swap n) : Net n :=
  SimpleGraph.fromRel fun x y =>
    u.D.Adj x y ∧ ¬ ∃ i ∈ u.W, pairEdge (u.s i) x y

def Swap.changed (u : Swap n) : Net n :=
  SimpleGraph.fromRel fun x y =>
    (u.G.Adj x y ∧ ¬ ∃ i ∈ u.W, pairEdge i x y ∨ pairEdge (u.s i) x y) ∨
    ∃ i ∈ u.W, (x = i.1 ∧ y = u.c i) ∨ (x = i.2 ∧ y = u.b i)

def Swap.tilde (u : Swap n) : Net n := outside u.changed u.T

/-- Equation (7.1) sends (l,a), (b,c) to (l,c), (a,b), with ordered
    second pair exactly as displayed. Index the new data by (l,c). -/
noncomputable def Swap.nextData (u : Swap n) : Draw n :=
  fun j => if h : ∃ i ∈ u.B, (i.1, u.aNew i) = j then
    let i := h.choose
    if i ∈ u.W then (i.2, u.b i) else u.s i
  else j

noncomputable def Swap.nextSwap (u : Swap n) : Swap n :=
  ⟨u.changed, u.o, u.l, u.nextData⟩

def experiment (d : ℕ) (o : Fin n) (l : ℕ) : Prop :=
  (graphs n d).Nonempty ∧ ∀ G ∈ graphs n d, (samples G o l).Nonempty

noncomputable def joint (d : ℕ) (o : Fin n) (l : ℕ)
    (E : Swap n → Prop) : ℝ :=
  (∑ G ∈ (graphs n d).toFinset, chance (samples G o l) fun s =>
    E ⟨G, o, l, s⟩) / (graphs n d).ncard

def inSpace (d : ℕ) (u : Swap n) : Prop := regular u.G d ∧ u.valid

/-- Proposition 7.2, equality on all events. -/
def claim_15 : Prop :=
  ∀ (N d : ℕ) (o : Fin N) (l : ℕ), experiment d o l →
    ∀ A : Set (Net N), chance (graphs N d) (· ∈ A) =
      joint d o l (fun u => u.G ∈ A)

/-- Proposition 7.3. Preservation of each ball fibre and the involution. -/
def claim_16 : Prop :=
  ∀ (N d : ℕ) (u : Swap N), experiment d u.o u.l → inSpace d u →
    inSpace d u.nextSwap ∧
    ballV u.changed u.o u.l = u.T ∧
    ballG u.changed u.o u.l = ballG u.G u.o u.l ∧
    u.nextSwap.nextSwap = u

/-- Proposition 7.4, preservation of both probability laws. -/
def claim_17 : Prop :=
  ∀ (N d : ℕ) (o : Fin N) (l : ℕ), experiment d o l →
    (∀ A : Set (Swap N), joint d o l (fun u => u.nextSwap ∈ A) =
      joint d o l (· ∈ A)) ∧
    (∀ B : Set (Net N), joint d o l (fun u => u.changed ∈ B) =
      chance (graphs N d) (· ∈ B))

noncomputable def switchedChance (G : Net n) (o : Fin n) (l : ℕ)
    (A : Set (Net n)) : ℝ :=
  chance (samples G o l) fun s => (Swap.mk G o l s).changed ∈ A

/-- Proposition 7.5. -/
def claim_18 : Prop :=
  ∀ (N d : ℕ) (o : Fin N) (l : ℕ), experiment d o l →
    ∀ (A B C D : Set (Net N)), A ⊆ B → B ⊆ C → C ⊆ graphs N d → D ⊆ C →
      ∀ q₀ q₁ q₂ : ℝ, 0 ≤ q₀ → 0 ≤ q₁ → 0 ≤ q₂ →
        chance (graphs N d) (· ∉ C) ≤ q₀ →
        (∀ G ∈ A, switchedChance G o l (C \ B) ≤ q₁) →
        (∀ G ∈ B, switchedChance G o l (C \ D) ≤ q₂) →
        chance (graphs N d) (· ∈ A \ (A ∩ D)) ≤ q₀ + q₁ + q₂

def highDraw (G : Net n) (o : Fin n) (l : ℕ) (bound : ℝ) (P : Swap n → Prop) : Prop :=
  (samples G o l).Nonempty ∧
    chance (samples G o l) (fun s => ¬ P ⟨G, o, l, s⟩) ≤ bound

/-- Proposition 7.6. Strict inequality expressed without truncated subtraction. -/
def claim_19 : Prop :=
  ∀ p : Params, p.ok → ∀ δ : ℝ, 0 < δ →
    (largeN p.d fun N => ∀ (o : Fin N) (l : ℕ), p.admits N l →
      ∀ G ∈ graphs N p.d, (samples G o l).Nonempty ∧
        ∀ i ∈ boundaryE G (ballV G o l), ∀ x ∉ ballV G o l,
          chance (samples G o l) (fun s => (s i).1 = x) =
            chance (samples G o l) (fun s => (s i).2 = x) ∧
          chance (samples G o l) (fun s => (s i).2 = x) ≤ 2 / (N : ℝ)) ∧
    (∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
      largeN p.d fun N => ∀ (o : Fin N) (l : ℕ), p.admits N l →
        ∀ G ∈ graphs N p.d, highDraw G o l (ε * (N : ℝ) ^ (δ - k))
          (fun u => u.mu < u.nu + 3*k))

def Swap.badA (u : Swap n) (R : ℕ) : Set (Edge n) :=
  {i ∈ u.B | ∃ j ∈ u.B, (j ≠ i ∧ closeBy u.D i.2 j.2 (R/2)) ∨
    closeBy u.D i.2 (u.b j) (R/2)}

def Swap.badB (u : Swap n) (R : ℕ) : Set (Edge n) :=
  {i ∈ u.B | ∃ j ∈ u.B, (j ≠ i ∧ closeBy u.D (u.b i) (u.b j) (R/2)) ∨
    closeBy u.D (u.b i) j.2 (R/2)}

def Swap.nearBounds (u : Swap n) (p : Params) : Prop :=
  (u.badA (p.R n)).ncard < 3*p.w ∧ (u.badB (p.R n)).ncard < 2*p.w

def Swap.metricBounds (u : Swap n) (p : Params) : Prop :=
  (∀ x ∉ u.T, ({i ∈ u.B | closeBy u.D x (u.b i) (p.R n/2)}).ncard < p.w) ∧
  u.nearBounds p ∧
  ({i ∈ u.B | ¬ (ballG u.D (u.c i) (p.R n)).IsAcyclic}).ncard < p.w

noncomputable def Params.error (p : Params) (N : ℕ) (ε : ℝ) : ℝ :=
  ε * (N : ℝ) ^ (p.δ - p.w)

/-- Proposition 8.1. -/
def claim_20 : Prop :=
  ∀ p : Params, p.ok → ∀ ε : ℝ, 0 < ε →
    largeN p.d fun N => ∀ (G : Net N) (o : Fin N) (l : ℕ),
      p.admits N l → p.bar G → highDraw G o l (p.error N ε) (fun u => u.metricBounds p)

def Swap.pair (u : Swap n) (i : Edge n) : Set (Fin n) := {i.2, u.b i}

def nearSets {V : Type} (G : SimpleGraph V) (A B : Set V) (m : ℕ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, closeBy G x y m

/-- Proposition 8.2. -/
def claim_21 : Prop :=
  ∀ p : Params, p.ok → largeN p.d fun N => ∀ u : Swap N,
    p.admits N u.l → p.bar u.G → u.valid → u.nearBounds p →
      (∀ i ∈ u.B \ (u.badA (p.R N) ∪ u.badB (p.R N)),
        ∀ j ∈ u.B, j ≠ i → ¬ nearSets u.tilde (u.pair i) (u.pair j) (p.R N/2)) ∧
      ∀ x ∉ u.T, ({i ∈ u.B | nearSets u.tilde {x} (u.pair i) (p.R N/4)}).ncard ≤ 5*p.w

noncomputable def logFloor (N : ℕ) : ℕ := ⌊logN N⌋₊

/-- Section 9 uses d here. Section 16 restates the parameter with d minus one. -/
noncomputable def Params.M (p : Params) (N l : ℕ) : ℝ :=
  (p.d : ℝ) ^ (9*l) * logN N ^ p.δ

noncomputable def etaScale (N : ℕ) (z : ℂ) : ℝ := Real.sqrt (N*z.im)

def plusAt (p : Params) (G : Net n) (o : Fin n) (l : ℕ) (z : ℂ) : Prop :=
  let T := ballV G o l
  p.bar G ∧ approxOn (outside G T) p.d (2*l+1) z Tᶜ (2^10)

def Swap.similar (u : Swap n) (p : Params) (z : ℂ) (x y : Fin n) : Prop :=
  x ∉ u.T ∧ y ∉ u.T ∧ ∃ a b, closeBy u.D x a (4*u.r) ∧ closeBy u.D y b (4*u.r) ∧
    p.M n u.l / etaScale n z ≤ ‖green u.D p.d z a b‖

def Swap.aset (u : Swap n) := Prod.snd '' u.B
def Swap.sites (u : Swap n) := u.aset ∪ u.b '' u.W

/-- Joining all the a vertices first realises the union of components I₁.
    Otherwise this is the graph of the Green function relation on the sites. -/
def Swap.clusters (u : Swap n) (p : Params) (z : ℂ) : Set (Set (Fin n)) :=
  let R := SimpleGraph.fromRel fun x y => x ∈ u.sites ∧ y ∈ u.sites ∧
    (u.similar p z x y ∨ (x ∈ u.aset ∧ y ∈ u.aset))
  componentOf R '' u.sites

def Swap.cell (u : Swap n) (A : Set (Fin n)) : Set (Fin n) :=
  {x | ∃ y ∈ A, closeBy u.D x y (2*u.r)}

def Swap.touches (u : Swap n) (p : Params) (z : ℂ) (x : Fin n) (A : Set (Fin n)) :=
  ∃ y ∈ A, u.similar p z x y

def Swap.merged (u : Swap n) (p : Params) (z : ℂ) : Set (Set (Fin n)) :=
  let C := u.clusters p z
  let R := SimpleGraph.fromRel fun A B => A ∈ C ∧ B ∈ C ∧
    Disjoint A u.aset ∧ Disjoint B u.aset ∧ nearSets u.tilde (u.cell A) (u.cell B) (2*u.r)
  (fun A => ⋃ B ∈ componentOf R A, u.cell B) '' C

def Swap.others (u : Swap n) (i : Edge n) : Set (Fin n) :=
  Prod.snd '' (u.B \ {i}) ∪ u.b '' (u.W \ {i}) ∪ u.c '' (u.W \ {i})

def Swap.isolatedCell (u : Swap n) (p : Params) (z : ℂ) (i : Edge n) : Prop :=
  ∀ C ∈ u.merged p z, u.b i ∈ C →
    Disjoint C u.aset ∧ ¬ nearSets u.tilde C (u.others i) (p.R n / 4)

def Swap.cellInequalities (u : Swap n) (p : Params) (z : ℂ) : Prop :=
  (∀ x ∉ u.T, ({i ∈ u.B | u.similar p z x (u.b i)}).ncard < logFloor n) ∧
  ({i ∈ u.B | ∃ j ∈ u.B, u.similar p z (u.b i) j.2 ∨
    (j ≠ i ∧ u.similar p z (u.b i) (u.b j))}).ncard < logFloor n ∧
  ({i ∈ u.W | ¬ u.isolatedCell p z i}).ncard < logFloor n + 5*p.w

def Swap.singletonAt (u : Swap n) (p : Params) (z : ℂ) (i : Edge n) : Prop :=
  (∀ x ∈ u.sites, x ≠ u.b i → ¬ u.similar p z (u.b i) x) ∧
  (∀ A ∈ u.clusters p z, u.b i ∈ u.cell A →
    Disjoint (u.cell A) (u.aset ∪ u.b '' (u.B \ {i})))

def Swap.cellConsequences (u : Swap n) (p : Params) (z : ℂ) : Prop :=
  ({i ∈ u.B | ¬ u.singletonAt p z i}).ncard ≤ logFloor n ∧
  (∀ x ∉ u.T, ({A ∈ u.clusters p z | u.touches p z x A}).ncard ≤ logFloor n) ∧
  (∀ A ∈ u.clusters p z, ({i ∈ u.B | u.b i ∈ u.cell A}).ncard ≤ logFloor n) ∧
  (∀ C ∈ u.merged p z, ({i ∈ u.W | u.b i ∈ C}).ncard ≤ logFloor n + 5*p.w)

/-- Proposition 9.2. Both the three estimates and their stated consequences. -/
def claim_22 : Prop :=
  ∀ p : Params, p.ok → ∀ ε : ℝ, 0 < ε → largeN p.d fun N =>
    ∀ (G : Net N) (o : Fin N) (l : ℕ) (z : ℂ), p.admits N l → 0 < z.im →
      plusAt p G o l z → highDraw G o l (p.error N ε)
        (fun u => u.cellInequalities p z ∧ u.cellConsequences p z)

/-- Lemma 9.3. -/
def claim_23 : Prop :=
  ∀ p : Params, p.ok → largeN p.d fun N => ∀ (u : Swap N) (z : ℂ),
    p.admits N u.l → 0 < z.im → plusAt p u.G u.o u.l z →
      ∀ x ∉ u.T, ∀ y ∉ u.T, ¬ u.similar p z x y → ¬ closeBy u.D x y (8*u.r)

/-- Lemma 9.4. -/
def claim_24 : Prop :=
  ∀ p : Params, p.ok → largeN p.d fun N => ∀ (G : Net N) (o : Fin N) (l : ℕ) (z : ℂ),
    p.admits N l → 0 < z.im → plusAt p G o l z →
      ∀ x ∉ ballV G o l, ∀ i ∈ boundaryE G (ballV G o l),
        (samples G o l).Nonempty ∧
        chance (samples G o l) (fun s => (Swap.mk G o l s).similar p z (s i).1 x) ≤
          16 * ((p.d : ℝ) - 1) ^ (8*(2*l+1)) / (p.M N l)^2

/-- For results giving their own degree bound use the remaining global
    parameter conventions, and impose that bound explicitly. -/
def Params.localRange (p : Params) := p.rangeOK ∧ 8 ≤ p.w ∧ 3 ≤ p.d

def Params.d10 (p : Params) : Prop :=
  ((p.w : ℝ)+1)^2 * 2 ^ (2*p.w+10) ≤ scale p.d

def removeEstimate (p : Params) (G : Net n) (l : ℕ) (z : ℂ) (U : Set (Fin n)) (K : ℝ) :=
  approxOn (outside G U) p.d (2*l+1) z Uᶜ K

/-- Proposition 10.1. -/
def claim_25 : Prop :=
  ∀ p : Params, p.localRange → p.d10 → largeN p.d fun N =>
    ∀ (G : Net N) (o : Fin N) (l : ℕ) (z : ℂ), p.admits N l → 0 < z.im →
      p.bar G → approxOn G p.d (2*l+1) z Set.univ 1 →
      removeEstimate p G l z (ballV G o l) 2

/-- Proposition 10.2. -/
def claim_26 : Prop :=
  ∀ p : Params, p.localRange → p.d10 → largeN p.d fun N =>
    ∀ (G : Net N) (o : Fin N) (l : ℕ) (z : ℂ), p.admits N l → 0 < z.im →
      p.bar G → approxOn G p.d (2*l+1) z Set.univ 1 →
      ∀ U ⊆ ballV G o l, U.ncard ≤ 2*p.w+2 → removeEstimate p G l z U (3/2)

/-- Parameter smallness in Sections 11 through 15, for arbitrary
    size-dependent choices of the radius and spectral parameter. -/
noncomputable def ratio (p : Params) (sq : Bool) (N l : ℕ) (z : ℂ) : ℝ :=
  if sq then (logFloor N : ℝ)^2 * rate p.d z ^ l
  else (logFloor N : ℝ) * rate p.d z ^ (2*l+1)

def inRegime (p : Params) (sq : Bool) (P : ℕ → ℕ → ℂ → Prop) : Prop :=
  ∀ (L : ℕ → ℕ) (Z : ℕ → ℂ),
    (∀ ε : ℝ, 0 < ε → largeN p.d fun N =>
      p.admits N (L N) → 0 < (Z N).im → ratio p sq N (L N) (Z N) ≤ ε) →
    largeN p.d fun N => p.admits N (L N) → 0 < (Z N).im → P N (L N) (Z N)

def Params.d11 (p : Params) (K : ℝ) :=
  p.d10 ∧ 2^8 * ((p.w : ℝ)+1) * K ≤ scale p.d

def enoughEta (p : Params) (N l : ℕ) (z : ℂ) : Prop :=
  p.M N l * ((p.d : ℝ)-1)^(l+1) ≤ etaScale N z

def etaPower (p : Params) (N l : ℕ) (z : ℂ) (t : ℕ) : Prop :=
  p.M N l ≤ etaScale N z * rate p.d z ^ t

def Swap.eventF (u : Swap n) (p : Params) (z : ℂ) : Prop :=
  u.nu + 3*p.w ≥ u.mu ∧
  closeBoundary u.G u.o p.w (p.R n) u.l ∧ u.metricBounds p ∧ u.cellInequalities p z

def Swap.separated (u : Swap n) (p : Params) (z : ℂ) (x y : Fin n) : Prop :=
  (∃ A ∈ u.clusters p z, ∃ B ∈ u.clusters p z, A ≠ B ∧ x ∈ u.cell A ∧ y ∈ u.cell B) ∨
  (∃ A ∈ u.clusters p z, y ∈ u.cell A ∧ ¬ u.touches p z x A)

def Swap.stable (u : Swap n) (p : Params) (z : ℂ) (K : ℝ) : Prop :=
  approxOn u.hat p.d u.r z u.Tᶜ (2*K) ∧
  (∀ i ∉ u.T, ∀ j ∉ u.T, u.separated p z i j →
    ‖green u.hat p.d z i j‖ ≤ 2 * p.M n u.l / etaScale n z) ∧
  approxOn u.tilde p.d u.r z u.Tᶜ (2^7 * K^3)

/-- Proposition 11.1. F is the specified event, not an arbitrary witness. -/
def claim_27 : Prop :=
  ∀ (p : Params) (K : ℝ), p.localRange → 2 ≤ K → p.d11 K →
    ∀ ε : ℝ, 0 < ε → inRegime p false fun N l z =>
      enoughEta p N l z → ∀ (G : Net N) (o : Fin N), p.bar G →
        removeEstimate p G l z (ballV G o l) K →
        highDraw G o l (p.error N ε) (fun u => u.eventF p z) ∧
        ∀ s ∈ samples G o l, let u := Swap.mk G o l s
        u.eventF p z → p.bar u.changed → u.stable p z K

def Swap.pre11 (u : Swap n) (p : Params) (z : ℂ) (K : ℝ) : Prop :=
  p.bar u.G ∧ u.valid ∧ approxOn u.D p.d u.r z u.Tᶜ K ∧
  u.eventF p z ∧ p.bar u.changed

def Swap.Xone (u : Swap n) (p : Params) (z : ℂ) : Set (Fin n) :=
  {x | ∃ A ∈ u.clusters p z, ¬ Disjoint A u.aset ∧ x ∈ u.cell A}

def Swap.Xtwo (u : Swap n) (p : Params) (z : ℂ) : Set (Fin n) :=
  {x | ∃ A ∈ u.clusters p z, Disjoint A u.aset ∧ x ∈ u.cell A}

def Swap.goodJ (u : Swap n) (p : Params) (z : ℂ) : Set (Edge n) :=
  {k ∈ u.W | u.b k ∈ u.Xtwo p z ∧ u.c k ∈ u.Xtwo p z ∧
    (ballG u.D (u.c k) (p.R n)).IsAcyclic ∧ u.isolatedCell p z k}

def Swap.improved (u : Swap n) (p : Params) (z : ℂ) (K : ℝ) (J : Set (Edge n)) : Prop :=
  let q := rate p.d z
  let H := green u.tilde p.d z
  ∀ k ∈ J,
    (∀ j ∈ u.B \ J, ‖H (u.aNew j) (u.c k)‖ ≤ 2^9*K^4*‖sc z‖*q^(2*u.r+1)) ∧
    (∀ j ∈ J \ {k}, ‖H (u.aNew j) (u.c k)‖ ≤ 2^12*K^5*‖sc z‖*q^(3*u.r+2)) ∧
    ∀ i ∉ u.T, ¬ u.similar p z i (u.b k) → ↑(2*u.r) ≤ u.tilde.edist i k.2 →
      ‖H i (u.c k)‖ ≤ 2^12*K^5*‖sc z‖*q^(2*u.r+1)

/-- Proposition 12.1. Here J is existential, as in the statement. -/
def claim_28 : Prop :=
  ∀ (p : Params) (K : ℝ), p.localRange → 2 ≤ K → p.d11 K →
    inRegime p false fun N l z =>
      enoughEta p N l z → etaPower p N l z (3*(2*l+1)+2) →
      ∀ u : Swap N, u.l = l → u.pre11 p z K →
        ∃ J ⊆ u.W, u.nu ≤ J.ncard + logFloor N + 6*p.w ∧ u.improved p z K J

/-- Lemma 12.2. Here and below J is the set specified in Section 12.1. -/
def claim_29 : Prop :=
  ∀ (p : Params) (K : ℝ), p.localRange → 2 ≤ K → p.d11 K →
    inRegime p false fun N l z =>
      enoughEta p N l z → etaPower p N l z (3*(2*l+1)+2) →
      ∀ u : Swap N, u.l = l → u.pre11 p z K → ∀ k ∈ u.goodJ p z,
        ∀ C ∈ u.merged p z, u.c k ∈ C →
          ¬ nearSets u.tilde {u.c k} u.sites (2*u.r) ∧
          (∀ i ∉ u.T, ¬ nearSets u.tilde {i} C (2*u.r) →
             u.tilde.edist i k.2 ≤ u.hat.edist i k.2 ∧ ↑(2*u.r) ≤ u.tilde.edist i k.2) ∧
          (∀ i ∈ u.Xone p z, ↑(2*u.r) ≤ u.tilde.edist i k.2 →
             ¬ nearSets u.tilde {i} C (2*u.r))

/-- Proposition 12.4. Bound every element in each maximum, without
    assigning a value to a maximum over an empty family. -/
def claim_30 : Prop :=
  ∀ (p : Params) (K : ℝ), p.localRange → 2 ≤ K → p.d11 K →
    inRegime p false fun N l z =>
      enoughEta p N l z → etaPower p N l z (2*(2*l+1)+2) →
      ∀ u : Swap N, u.l = l → u.pre11 p z K → ∀ k ∈ u.goodJ p z,
        ∀ C ∈ u.merged p z, u.c k ∈ C → ∀ i : Fin N,
          ((i ∈ u.Xone p z ∧ ¬ nearSets u.tilde {i} C (2*u.r)) ∨
           (i ∈ u.Xtwo p z ∧ i ∉ C)) →
          ‖green u.tilde p.d z i (u.c k)‖ ≤
            2^9*K^4*‖sc z‖ * rate p.d z ^ (2*u.r+1)

def nearOffDiag (p : Params) (G : Net n) (o : Fin n) (l : ℕ) (z : ℂ) (K : ℝ) :=
  ∀ x : Fin n, x ≠ o →
    ‖green G p.d z o x - localP G p.d (2*l+1) z o x‖ ≤
      ((p.w : ℝ)+1)*2^(2*p.w+14)*K^3*‖sc z‖ * rate p.d z ^ (2*l+2)

/-- Proposition 13.1. -/
def claim_31 : Prop :=
  ∀ (p : Params) (K : ℝ), p.localRange → 2 ≤ K → p.d11 K →
    inRegime p true fun N l z =>
      enoughEta p N l z → etaPower p N l z (3*(2*l+1)+2) →
      ∀ u : Swap N, u.l = l → u.pre11 p z K →
        let H := green u.changed p.d z
        (∀ i j, ‖H i j‖ ≤ ‖H j j‖ ∧ ‖H j j‖ ≤ 2) ∧
          nearOffDiag p u.changed u.o l z K

noncomputable def ballP (G : Net n) (d : ℕ) (z : ℂ) (o : Fin n) (l : ℕ) :=
  treeP (ballG G o (3*(2*l+1))) d (fun _ => 0) z

/-- Lemma 13.3. The index set is the boundary edges; the inner
    endpoint may occur more than once. The half powers are real powers. -/
def claim_32 : Prop :=
  ∀ p : Params, p.ok → largeN p.d fun N =>
    ∀ (H : Net N) (o : Fin N) (l : ℕ) (z : ℂ), regular H p.d → p.admits N l →
      0 < z.im → fewCycles (ballG H o (3*(2*l+1))) p.w →
        let B := (boundaryE H (ballV H o l)).toFinset
        let P := ballP H p.d z o l
        ∀ a ≤ l, ∀ x ∈ layer H o a,
          (∑ i ∈ B, ‖P i.1 x‖) ≤
            ((p.w : ℝ)+1) * 2^(p.w+3) * (a+1) * ‖sc z‖^(l-a+1) *
              ((p.d : ℝ)-1) ^ (((l : ℝ)-a)/2+1) ∧
          ∀ b ≤ a, ∀ y ∈ layer H o b,
            (∑ i ∈ B, ‖P i.1 x‖ * ‖P i.1 y‖) ≤
              ((p.w : ℝ)+1)^2 * 2^(2*p.w+6) * ((a : ℝ)-b+2) /
                (((p.d : ℝ)-1) ^ (((a : ℝ)-b)/2-1)) * ‖sc z‖^(2*l-a-b+2)

/-- Lemma 13.4. Order statistics are compared by counting entries
    at least t, for every real threshold t, with their multiplicities. -/
def claim_33 : Prop :=
  ∀ p : Params, p.ok → largeN p.d fun N =>
    ∀ (G : Net N) (o : Fin N) (l : ℕ) (z : ℂ), regular G p.d → p.admits N l → 0 < z.im →
      let H := ballG G o (3*(2*l+1))
      let q := rate p.d z
      fewCycles H p.w → ∀ a ≤ l, ∀ x ∈ layer G o a, ∀ t : ℝ,
        ({i ∈ layer G o l | t ≤ q ^ H.dist x i}).ncard ≤
          ∑ b ∈ Finset.range (a+1),
            if t ≤ q ^ (l+a-2*b) then 2*(p.w+1)*(p.d-1)^(l-b) else 0

noncomputable def Swap.outerP (u : Swap n) (p : Params) (z : ℂ) :=
  let B := ballG u.changed u.o (3*u.r)
  let D := outside B u.T
  treeP D p.d (fun x => deg B x - deg D x) z

def Swap.outerBounds (u : Swap n) (p : Params) (z : ℂ) (C : ℝ) : Prop :=
  let H := green u.tilde p.d z
  let P := u.outerP p z
  let B := u.B.toFinset
  let s := ‖sc z‖ * rate p.d z ^ u.r
  (∀ j ∉ u.T, closeBy u.changed u.o j (2*u.r) →
    (∑ i ∈ B, ‖H (u.aNew i) j - P (u.aNew i) j‖) ≤ C * logFloor n * s) ∧
  (∀ j ∉ u.T, ¬ closeBy u.changed u.o j (2*u.r) →
    (∑ i ∈ B, ‖H (u.aNew i) j‖) ≤ C * logFloor n * s) ∧
  (∑ i ∈ B, ∑ j ∈ B.erase i,
    ‖H (u.aNew i) (u.aNew j) - P (u.aNew i) (u.aNew j)‖) ≤
      C * (logFloor n : ℝ)^2 * s

/-- Proposition 13.6. The bound C may depend only on w and K. -/
def claim_34 : Prop :=
  ∀ (w : ℕ) (K : ℝ), 2 ≤ K → ∃ C : ℝ, 0 < C ∧
    ∀ p : Params, p.w = w → p.localRange → p.d11 K →
      inRegime p true fun N l z =>
        enoughEta p N l z → etaPower p N l z (3*(2*l+1)+2) →
        ∀ u : Swap N, u.l = l → u.pre11 p z K → u.outerBounds p z C

def arcs {V : Type} (G : SimpleGraph V) : Set (V × V) := {e | G.Adj e.1 e.2}

/-- Q for a subgraph always uses the original Nd denominator. -/
noncomputable def globalQ (H : Net n) (d : ℕ) (z : ℂ) : ℂ :=
  (∑ e ∈ (arcs H).toFinset, green (outside H {e.1}) d z e.2 e.2) / ((n : ℂ)*d)

noncomputable def errorDiag (H : Net n) (d r : ℕ) (z : ℂ) (x : Fin n) : ℂ :=
  green H d z x x - localP H d r z x x

noncomputable def Swap.fluct (u : Swap n) (p : Params) (z : ℂ) : ℝ :=
  logN n ^ (1/2+p.δ) * ‖sc z‖ * rate p.d z ^ u.r / Real.sqrt u.mu

def Swap.concentrates (u : Swap n) (p : Params) (z : ℂ) : Prop :=
  0 < u.mu ∧
  ‖(∑ i ∈ u.B.toFinset, errorDiag u.tilde p.d u.r z (u.aNew i)) / (u.mu : ℂ)
    - (globalQ u.changed p.d z - sc z)‖ ≤ 2 * u.fluct p z

/-- Proposition 14.1. Use the largest subset of F with the asserted property. -/
def claim_35 : Prop :=
  ∀ p : Params, p.localRange → p.d11 (2^10) → ∀ ε : ℝ, 0 < ε →
    inRegime p true fun N l z => etaPower p N l z (3*(2*l+1)+2) →
      ∀ (G : Net N) (o : Fin N), plusAt p G o l z →
        highDraw G o l (p.error N ε) fun u =>
          u.eventF p z ∧ (p.bar u.changed → u.concentrates p z)

/-- Lemma 14.2. Keep track of which vertices survive in each of the four graphs. -/
def claim_36 : Prop :=
  ∀ (p : Params) (K : ℝ), p.localRange → 2 ≤ K → p.d10 →
    largeN p.d fun N => ∀ (u : Swap N) (z : ℂ), p.admits N u.l →
      0 < z.im → p.bar u.G → u.valid →
      ∀ (H : Net N) (U : Set (Fin N)),
        ((U = u.Tᶜ ∧ (H = u.D ∨ H = u.hat ∨ H = u.tilde)) ∨
          (U = Set.univ ∧ H = u.changed)) →
        approxOn H p.d u.r z U K →
        ∀ x ∈ U, approxOn (outside H {x}) p.d u.r z (U \ {x}) (2*K)

def Swap.eventFprime (u : Swap n) (p : Params) (z : ℂ) : Prop :=
  u.eventF p z ∧ 0 < u.mu ∧
  ‖(∑ i ∈ u.B.toFinset, errorDiag (outside u.D {u.b i}) p.d u.r z (u.c i)) /
    (u.mu : ℂ) - (globalQ u.D p.d z - sc z)‖ ≤ u.fluct p z

/-- Lemma 14.3. -/
def claim_37 : Prop :=
  ∀ p : Params, p.ok → ∀ ε : ℝ, 0 < ε → largeN p.d fun N =>
    ∀ (G : Net N) (o : Fin N) (l : ℕ) (z : ℂ), p.admits N l → 0 < z.im →
      plusAt p G o l z → highDraw G o l (p.error N ε) (fun u => u.eventFprime p z)

def Swap.pre14 (u : Swap n) (p : Params) (z : ℂ) : Prop :=
  plusAt p u.G u.o u.l z ∧ u.valid ∧ u.eventF p z ∧ p.bar u.changed

/-- Lemma 14.4. -/
def claim_38 : Prop :=
  ∀ p : Params, p.localRange → p.d11 (2^10) → inRegime p true fun N l z =>
    etaPower p N l z (3*(2*l+1)+2) →
    ∀ u : Swap N, u.l = l → u.pre14 p z →
      ‖globalQ u.D p.d z - globalQ u.changed p.d z‖ ≤
        36 * (p.d : ℝ)^(2*l+2) / (N * z.im)

/-- Lemma 14.5. Sum over all oriented edges, also for infinite graphs.
    A deleted column is zero, as in the resolvent subtraction in the proof. -/
def claim_39 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (d : ℕ), 3 ≤ d → bounded G d →
    ∀ z : ℂ, 0 < z.im →
      (∀ e ∈ arcs G, ‖green G d z e.1 e.2‖ ≤ ‖green G d z e.2 e.2‖ ∧
        ‖green G d z e.2 e.2‖ ≤ 2) →
      ∀ x : V, let f := fun e : arcs G =>
        if e.val.2 = x then (0 : ℝ) else ‖green (outside G {e.val.2}) d z e.val.1 x‖^2
      Summable f ∧ ∑' e, f e ≤ 8 * d / z.im

/-- Lemma 14.6. -/
def claim_40 : Prop :=
  ∀ p : Params, p.localRange → p.d11 (2^10) → inRegime p false fun N l z =>
    etaPower p N l z (2*(2*l+1)) →
    ∀ u : Swap N, u.l = l → u.pre14 p z → ∀ k ∈ u.goodJ p z,
      let x := u.c k
      let B := green (outside u.hat {u.b k}) p.d z x x
      ‖B - green (outside u.D {u.b k}) p.d z x x‖ ≤ 16 * rate p.d z ^ (2*u.r) ∧
      ‖green u.tilde p.d z x x - B‖ ≤ 2^10 * (2^10)^4 * ‖sc z‖ * rate p.d z ^ (2*u.r)

/-- Lemma 14.7. Compare distances to the set, including infinite distances. -/
def claim_41 : Prop :=
  ∀ p : Params, p.localRange → p.d11 (2^10) → inRegime p false fun N l z =>
    enoughEta p N l z →
    ∀ u : Swap N, u.l = l → u.pre14 p z → ∀ k ∈ u.goodJ p z,
      let K : ℝ := 2^10
      let y := u.c k
      (⨅ x : u.sites, u.tilde.edist y x.val) ≤ (⨅ x : u.sites, u.hat.edist y x.val) ∧
      ¬ nearSets u.tilde {y} u.sites (2*u.r) ∧
      ∀ x ∈ u.sites,
        ‖green u.hat p.d z y x‖ ≤ 2*K*‖sc z‖ * rate p.d z ^ u.r ∧
        ‖green u.tilde p.d z y x‖ ≤ 2^7*K^3*‖sc z‖ * rate p.d z ^ u.r ∧
        ‖sc z‖ / 2 ≤ ‖green u.hat p.d z (u.b k) (u.b k)‖

noncomputable def nbMean (G : Net n) (o : Fin n) (d : ℕ) (z : ℂ) : ℂ :=
  (∑ x ∈ (G.neighborSet o).toFinset, green G d z o x) / (d : ℂ)

def strongAt (p : Params) (G : Net n) (o : Fin n) (l : ℕ) (z : ℂ) (K : ℝ) : Prop :=
  let b := (p.d : ℂ) - 1
  let μ := (boundaryE G (ballV G o l)).ncard
  let m := km p.d z
  let t := sc z
  let q := rate p.d z
  let r := 2*l + 1
  let Δ := globalQ G p.d z - t
  let s := logN n ^ (1/2 + p.δ) * ‖t‖ / Real.sqrt ((p.d : ℝ)*((p.d : ℝ)-1)^l)
  ‖errorDiag G p.d r z o - m^2 * t^(2*l) * μ / b^(l+1) * Δ‖ ≤
    2^(2*p.w+10) * K^3 * ‖t‖ * q^(r+1) ∧
  nearOffDiag p G o l z K ∧
  ((ballG G o (p.R n)).IsAcyclic →
    ‖green G p.d z o o - m - m^2 * t^(2*l) * p.d / b * Δ‖ ≤ 4*s*q^r ∧
    ‖nbMean G o p.d z + m*t/(scale p.d : ℂ) -
      (-m^2*t^(2*l-1)*(1+t^2)/(scale p.d : ℂ))*Δ‖ ≤ 16*s*q^(r+1))

/-- Proposition 15.1. Includes both sharper assertions for a tree ball. -/
def claim_42 : Prop :=
  ∀ (p : Params) (K : ℝ), p.localRange → 2 ≤ K → p.d11 K →
    inRegime p true fun N l z =>
      enoughEta p N l z → etaPower p N l z (3*(2*l+1)+2) →
        ∀ u : Swap N, u.l = l → u.pre11 p z K → u.eventFprime p z →
          strongAt p u.changed u.o l z K

def omegaEvent (p : Params) (G : Net n) (l : ℕ) (z : ℂ) : Prop :=
  p.bar G ∧ approxOn G p.d (2*l+1) z Set.univ 1

def improvedAt (p : Params) (G : Net n) (o : Fin n) (l : ℕ) (z : ℂ) : Prop :=
  p.bar G ∧ strongAt p G o l z (2^10)

def dStar (p : Params) (N : ℕ) (z : ℂ) : Prop :=
  spectral p.a N z ∧ ‖z‖ ≤ 2 * p.d

/-- Proposition 16.1. -/
def claim_43 : Prop :=
  ∀ p : Params, p.ok →
    typical p.d (p.δ - p.w) (fun _ G => p.bar G) ∧
    largeN p.d fun N => ∀ l, p.admits N l →
      ∀ z : ℂ, 0 < z.im → 2 * (p.d : ℝ) - 1 ≤ ‖z‖ →
      ∀ G : Net N, p.bar G → approxOn G p.d (2*l+1) z Set.univ (1/2)

/-- Proposition 16.2. The existence of the event is expressed by the
    probability of all draws satisfying the implication. -/
def claim_44 : Prop :=
  ∀ p : Params, p.ok → ∀ ε : ℝ, 0 < ε → largeN p.d fun N =>
    ∀ l, p.admits N l → ∀ z, dStar p N z →
      ∀ (G : Net N) (o : Fin N), omegaEvent p G l z →
        plusAt p G o l z ∧ highDraw G o l (p.error N ε)
          (fun u => p.bar u.changed → plusAt p u.changed o l z)

/-- Proposition 16.3. -/
def claim_45 : Prop :=
  ∀ p : Params, p.ok → ∀ ε : ℝ, 0 < ε → largeN p.d fun N =>
    ∀ l, p.admits N l → ∀ z, dStar p N z →
      ∀ (G : Net N) (o : Fin N), plusAt p G o l z →
        highDraw G o l (p.error N ε)
          (fun u => p.bar u.changed → improvedAt p u.changed o l z)

/-- Proposition 16.4. -/
def claim_46 : Prop :=
  ∀ p : Params, p.ok → ∀ ε : ℝ, 0 < ε → largeN p.d fun N =>
    ∀ l, p.admits N l → ∀ z, dStar p N z → ∀ o : Fin N,
      (graphs N p.d).Nonempty ∧
      chance (graphs N p.d) (fun G => omegaEvent p G l z ∧
        ¬ (omegaEvent p G l z ∧ improvedAt p G o l z)) ≤ p.error N ε

noncomputable def factorQ (p : Params) (l : ℕ) (z : ℂ) : ℂ :=
  ((p.d : ℂ)-2) / ((p.d : ℂ)-1) * km p.d z * sc z ^ (2*l+1)

noncomputable def sqrtPower (d l : ℕ) : ℝ :=
  ((d : ℝ)-1)^(((l : ℝ)+1)/2)

/-- Proposition 16.5. The graph is in the intersection specified in
    the sentence immediately preceding the proposition. -/
def claim_47 : Prop :=
  ∀ p : Params, p.ok → ∃ C : ℝ, 0 < C ∧ largeN p.d fun N =>
    ∀ l, p.admits N l → ∀ z, dStar p N z →
      ∀ G : Net N, (∀ o, improvedAt p G o l z) →
        let Δ := globalQ G p.d z - sc z
        ‖Δ - factorQ p l z * Δ‖ ≤
          C * logN N ^ (1/2+p.δ) * ‖sc z‖ * rate p.d z ^ (2*l+1) / sqrtPower p.d l

noncomputable def epsL (p : Params) (N l : ℕ) : ℝ :=
  logN N ^ (1/2+2*p.δ) / sqrtPower p.d l

noncomputable def jouk (w : ℂ) : ℂ := -(w + w⁻¹)

def diskUp (w : ℂ) := 0 < w.im ∧ ‖w‖ < 1

noncomputable def lambdaT (p : Params) (N l : ℕ) : Set ℂ :=
  sc '' {z : ℂ | 0 < z.im ∧ epsL p N l ≤ ‖1 - factorQ p l z‖}

/-- Proposition 16.6. -/
def claim_48 : Prop :=
  ∀ p : Params, p.ok → ∀ ε : ℝ, 0 < ε → largeN p.d fun N =>
    ∀ l, p.admits N l → ∀ z, dStar p N z →
      (graphs N p.d).Nonempty ∧
      chance (graphs N p.d) (fun G => omegaEvent p G l z ∧ ¬ ∀ o, improvedAt p G o l z) ≤
        ε * (N : ℝ)^(1+p.δ-p.w) ∧
      (z ∈ jouk '' lambdaT p N l → ∀ G : Net N, (∀ o, improvedAt p G o l z) →
        ∀ i j, ‖green G p.d z i j - localP G p.d (2*l+1) z i j‖ ≤
          ((p.w : ℝ)+1) * 2^(2*p.w+44) * ‖sc z‖ * rate p.d z ^ (2*l+2))

noncomputable def polarC (θ t : ℝ) : ℂ := Complex.exp (Complex.I * θ) * t

def domainL (p : Params) (N l : ℕ) (z : ℂ) : Prop :=
  0 < z.im ∧ ‖z‖ ≤ 2*p.d ∧
    ((p.d : ℝ)-1)^(24*l) * logN N / N ≤ z.im ∧
    4*epsL p N l ≤ ‖z-2‖ ∧ 4*epsL p N l ≤ ‖z+2‖

/-- The displayed definition of the tilde domain removes only the cap at angle zero. -/
def domainT (p : Params) (N l : ℕ) : Set ℂ :=
  {w | diskUp w ∧ ¬ ∃ θ t : ℝ, w = polarC θ t ∧ |θ| ≤ epsL p N l ∧
    1 - epsL p N l ≤ t ∧ t < 1}

def excludedSectors (d l : ℕ) (ε : ℝ) (w : ℂ) : Prop :=
  (∃ θ t : ℝ, w = polarC θ t ∧ 0 < θ ∧ θ ≤ ε ∧ 1-ε ≤ t ∧ t < 1) ∨
  (∃ θ t : ℝ, w = polarC (Real.pi+θ) t ∧ -ε ≤ θ ∧ θ < 0 ∧ 1-ε ≤ t ∧ t < 1) ∨
  (∃ k : ℕ, 1 ≤ k ∧ k ≤ l ∧ ∃ θ t : ℝ,
    w = polarC (k*Real.pi/((l : ℝ)+1)+θ) t ∧
    |θ| ≤ 2*Real.pi / ((d : ℝ)*(l+1)) ∧ 0 < t ∧ t < 1)

/-- Lemma 16.7. The radius index may depend on the angle but not on t. -/
def claim_49 : Prop :=
  ∀ p : Params, p.ok → largeN p.d fun N =>
    (∀ l, p.admits N l → ∀ w, diskUp w → w ∉ lambdaT p N l →
      excludedSectors p.d l (epsL p N l) w) ∧
    ∀ θ : ℝ, 0 < θ → θ < Real.pi →
      ∃ l, p.admits N l ∧ ∀ t : ℝ, 0 < t → t < 1 → polarC θ t ∈ domainT p N l →
        polarC θ t ∈ lambdaT p N l

noncomputable def finalM (p : Params) (N l : ℕ) : ℝ :=
  ((p.d : ℝ)-1) ^ (9*l) * logN N ^ p.δ

/-- Lemma 16.8. The two little o conditions are quantified uniformly. -/
def claim_50 : Prop :=
  ∀ p : Params, p.ok → ∀ ε : ℝ, 0 < ε → largeN p.d fun N =>
    ∀ l, p.admits N l →
      (∀ z, domainL p N l z →
        (∀ K : ℝ, K = 2 ∨ K = 2^10 → p.d11 K) ∧
        ratio p true N l z ≤ ε ∧
        0 < etaScale N z * rate p.d z ^ (3*(2*l+1)+2) ∧
        finalM p N l ≤ ε * (etaScale N z * rate p.d z ^ (3*(2*l+1)+2))) ∧
      (∀ z, dStar p N z → domainL p N l z) ∧
      (∀ z, domainL p N l z → z ∈ jouk '' domainT p N l)

/-- A surjection giving a bijection on each open neighbourhood. -/
def graphCover {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (π : W → V) : Prop :=
  Function.Surjective π ∧ ∀ x, Set.BijOn π (H.neighborSet x) (G.neighborSet (π x))

/-- Lemma B.1. No summability hypothesis is inserted into the statement. -/
def claim_51 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (π : W → V),
    bounded G d → bounded H d → graphCover G H π →
    ∀ z : ℂ, 0 < z.im → ∀ i j : V, ∀ x : W, π x = i →
      HasSum (fun y : {y : W // π y = j} => green H d z x y.val) (green G d z i j)

/-- Appendix B.2: the two finite block sizes allow every choice of the subset.
    A and D are the unshifted real diagonal blocks. -/
abbrev SqR (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

noncomputable def cx {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ) :
    Matrix (Fin r) (Fin s) ℂ := M.map Complex.ofReal

noncomputable def blockShift {r s : ℕ} (A : SqR r) (D : SqR s)
    (B : Matrix (Fin s) (Fin r) ℝ) (z : ℂ) :=
  Matrix.fromBlocks (cx A) (cx B).transpose (cx B) (cx D) - z • 1

noncomputable def subShift {s : ℕ} (D : SqR s) (z : ℂ) := cx D - z • 1

noncomputable def printedBlock {r s : ℕ} (A : SqR r) (D : SqR s)
    (B : Matrix (Fin s) (Fin r) ℝ) (z : ℂ) :=
  cx A - (cx B).transpose * (subShift D z)⁻¹ * cx B

/-- Equation (B.3), retaining A exactly as printed in all four blocks. -/
def claim_52 : Prop :=
  ∀ (r s : ℕ) (A : SqR r) (D : SqR s) (B : Matrix (Fin s) (Fin r) ℝ),
    A.IsSymm → D.IsSymm → ∀ z : ℂ, 0 < z.im →
      let F := blockShift A D B z
      let Y := (subShift D z)⁻¹
      let S := printedBlock A D B z
      let C := cx B
      IsUnit F ∧ IsUnit (subShift D z) ∧ IsUnit S ∧
        F⁻¹ = Matrix.fromBlocks S⁻¹ (-(S⁻¹ * C.transpose * Y))
          (-(Y * C * S⁻¹)) (Y + Y * C * S⁻¹ * C.transpose * Y)

/-- Equation (B.4), all three lines as one conjunction. -/
def claim_53 : Prop :=
  ∀ (r s : ℕ) (A : SqR r) (D : SqR s) (B : Matrix (Fin s) (Fin r) ℝ),
    A.IsSymm → D.IsSymm → ∀ z : ℂ, 0 < z.im →
      let F := blockShift A D B z
      let G := F⁻¹
      let Y := (subShift D z)⁻¹
      let S := printedBlock A D B z
      IsUnit F ∧ IsUnit (subShift D z) ∧ IsUnit S ∧ IsUnit G.toBlocks₁₁ ∧
        G.toBlocks₁₁ = S⁻¹ ∧
        G.toBlocks₂₂ - Y = G.toBlocks₂₁ * G.toBlocks₁₁⁻¹ * G.toBlocks₁₂ ∧
        G.toBlocks₁₂ = -(G.toBlocks₁₁ * (cx B).transpose * Y)

/-- Equation (B.6). Rename only the bound dummy on the left. The printed
    free diagonal index j on the right remains independent of the row i. -/
def claim_54 : Prop :=
  ∀ (N : ℕ) (H : SqR N), H.IsSymm → ∀ z : ℂ, 0 < z.im →
    let A := subShift H z
    let G := A⁻¹
    IsUnit A ∧ ∀ i j : Fin N, (∑ k, ‖G i k‖^2) = (G j j).im / z.im

end Audit.A4195
