import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7271

open scoped Classical
open MeasureTheory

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

def resolventRow {V : Type} (G : SimpleGraph V) (d : ℕ) (z : ℂ)
    (x : V) (f : V → ℂ) : Prop :=
  Summable (fun y => ‖f y‖ ^ 2) ∧ ∀ y,
    (∑' k : G.neighborSet y, f k.val) / (scale d : ℂ) - z * f y =
      if x = y then 1 else 0

noncomputable def green {V : Type} (G : SimpleGraph V) (d : ℕ)
    (z : ℂ) (x : V) : V → ℂ :=
  Classical.epsilon (resolventRow G d z x)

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

def keep {V : Type} (G : SimpleGraph V) (U : Set V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => x ∈ U ∧ y ∈ U ∧ G.Adj x y

def ballV {V : Type} (G : SimpleGraph V) (x : V) (r : ℕ) : Set V :=
  {y | G.edist x y ≤ r}

def ballG {V : Type} (G : SimpleGraph V) (x : V) (r : ℕ) : SimpleGraph V :=
  keep G (ballV G x r)

def layer {V : Type} (G : SimpleGraph V) (x : V) (r : ℕ) : Set V :=
  {y | G.edist x y = r}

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


def fewCycles {V : Type} (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ H : SimpleGraph V, H ≤ G ∧ H.IsAcyclic ∧
    (G.edgeSet \ H.edgeSet).Finite ∧ (G.edgeSet \ H.edgeSet).ncard ≤ w

noncomputable def rad (d n : ℕ) (κ : ℝ) : ℕ := ⌊κ * baseLog d n⌋₊

def shortStructure {n : ℕ} (G : Net n) (w R : ℕ) (δ : ℝ) : Prop :=
  (∀ x, fewCycles (ballG G x R) w) ∧
    (({x | ¬ (ballG G x R).IsAcyclic} : Set (Fin n)).ncard : ℝ) ≤ (n : ℝ) ^ δ

def claim_5 : Prop :=
  ∀ (d w : ℕ) (δ : ℝ), 3 ≤ d → 1 ≤ w → 0 < δ →
    ∀ κ : ℝ, 0 < κ → κ < δ / (2*w + 2) →
      typical d (δ - w) fun n G => shortStructure G w (rad d n κ) δ

def tailV {V E : Type} (ends : E → V × V) (e : E × Bool) : V :=
  if e.2 then (ends e.1).1 else (ends e.1).2

def headV {V E : Type} (ends : E → V × V) (e : E × Bool) : V :=
  if e.2 then (ends e.1).2 else (ends e.1).1

def route {V E : Type} (ends : E → V × V) (x y : V) (p : List (E × Bool)) : Prop :=
  (x :: p.map (headV ends)) = p.map (tailV ends) ++ [y]

def noBack {V E : Type} (ends : E → V × V) (p : List (E × Bool)) : Prop :=
  ∀ (a b : List (E × Bool)) (e f : E × Bool),
    p = a ++ e :: f :: b → tailV ends e ≠ headV ends f

def excessMulti {V E : Type} (ends : E → V × V) (w : ℕ) : Prop :=
  ∃ cut : Finset E, cut.card ≤ w ∧ ∀ e ∉ cut,
    ¬ ∃ p, route ends (ends e).1 (ends e).2 p ∧ ∀ f ∈ p, f.1 ≠ e ∧ f.1 ∉ cut

def atMost {A : Type} (p : A → Prop) (k : ℕ) : Prop :=
  Nonempty ({u // p u} ↪ Fin k)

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

def claim_9 : Prop :=
  ∀ (n d w R l : ℕ) (G : Net n) (o : Fin n), 3 ≤ d → regular G d →
    fewCycles (ballG G o R) w → l < R →
      let A := annulusGroups G o R l
      let B := {S ∈ A | 1 < S.ncard}
      B.ncard ≤ w ∧ (⋃₀ B).ncard ≤ 2*w ∧ ∀ S ∈ A, S.ncard ≤ w+1

noncomputable def ancestorDepth {V : Type} (G : SimpleGraph V) (o x y : V) : ℕ :=
  (G.dist o x + G.dist o y - G.dist x y) / 2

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

def claim_12 : Prop :=
  ∀ (d n : ℕ), 3 ≤ d → ∀ (G : Net n) (g : Fin n → ℕ), deficitOK G d g →
    ∀ z : ℂ, 0 < z.im →
      let A := effective G d g z - z • (1 : Matrix (Fin n) (Fin n) ℂ)
      IsUnit A ∧ ∀ i j, treeP G d g z i j = A⁻¹ i j

end Audit.A7271
