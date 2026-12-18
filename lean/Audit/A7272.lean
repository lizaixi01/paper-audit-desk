import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7272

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
noncomputable def decay {V : Type} (G : SimpleGraph V) (x y : V) (q : ℝ) : ℝ :=
  if G.Reachable x y then q ^ G.dist x y else 0
noncomputable def normalized {n : ℕ} (G : Net n) (d : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if G.Adj i j then (scale d : ℂ)⁻¹ else 0
def claim_13 : Prop :=
  ∀ p : Params, p.rangeOK → 6 ≤ p.w → 2 ^ (p.w+2) ≤ scale p.d →
    largeN p.d fun n => ∀ l, p.admits n l → ∀ G : Net n, regular G p.d →
      (∀ x, fewCycles (ballG G x (p.R n)) p.w) →
      ∀ z : ℂ, 0 < z.im → 2 * (p.d : ℝ) - 1 ≤ ‖z‖ →
        approxOn G p.d (2*l+1) z Set.univ (1/2)

def claim_14 : Prop :=
  ∀ (d n : ℕ), 3 ≤ d → ∀ G : Net n, bounded G d →
    ∀ z : ℂ, 2 * (d : ℝ) - 1 ≤ ‖z‖ →
      let A := normalized G d - z • (1 : Matrix (Fin n) (Fin n) ℂ)
      IsUnit A ∧ ∀ i j, ‖A⁻¹ i j‖ ≤ 1 / (d : ℝ) ∧
        ‖A⁻¹ i j‖ ≤ decay G i j (scale d)⁻¹

end Audit.A7272
