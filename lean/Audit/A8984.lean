import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8984

open scoped Classical

noncomputable def scale (d : ℕ) : ℝ := Real.sqrt ((d : ℝ) - 1)

noncomputable def semicircle (x : ℝ) : ℝ := Real.sqrt (max 0 (4 - x ^ 2)) / (2 * Real.pi)

noncomputable def sc (z : ℂ) : ℂ := ∫ x : ℝ, (semicircle x : ℂ) / ((x : ℂ) - z)

noncomputable def km (d : ℕ) (z : ℂ) : ℂ :=
  ∫ x : ℝ in Set.Icc (-2 : ℝ) 2,
    ((semicircle x / (1 + 1 / ((d : ℝ) - 1) - x ^ 2 / d) : ℝ) : ℂ) / ((x : ℂ) - z)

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
  Σ v : V, Option (Fin (d - g v - (G.neighborSet v).ncard) × List (Fin (d - 1)))

noncomputable def deg {V : Type} (G : SimpleGraph V) (x : V) : ℕ := (G.neighborSet x).ncard

def extendTree {V : Type} (G : SimpleGraph V) (d : ℕ)
    (g : V → ℕ) : SimpleGraph (TreeVertex G d g) :=
  SimpleGraph.fromRel fun x y =>
    (∃ v w, G.Adj v w ∧ x = ⟨v, none⟩ ∧ y = ⟨w, none⟩) ∨
    ∃ (v : V) (k : Fin (d - g v - deg G v)),
      (x = ⟨v, none⟩ ∧ y = ⟨v, some (k, [])⟩) ∨
      ∃ (b : Fin (d - 1)) (s : List (Fin (d - 1))),
        x = ⟨v, some (k, s)⟩ ∧ y = ⟨v, some (k, b :: s)⟩

noncomputable def treeP {V : Type} (G : SimpleGraph V) (d : ℕ)
    (g : V → ℕ) (z : ℂ) (x y : V) : ℂ :=
  green (extendTree G d g) d z ⟨x, none⟩ ⟨y, none⟩

def keep {V : Type} (G : SimpleGraph V) (U : Set V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => x ∈ U ∧ y ∈ U ∧ G.Adj x y

def componentOf {V : Type} (G : SimpleGraph V) (x : V) : Set V := {y | G.Reachable x y}

def fewCycles {V : Type} (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ H : SimpleGraph V, H ≤ G ∧ H.IsAcyclic ∧
    (G.edgeSet \ H.edgeSet).Finite ∧ (G.edgeSet \ H.edgeSet).ncard ≤ w

def deficitOK {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (g : Fin n → ℕ) : Prop :=
  ∀ x, deg G x + g x ≤ d

def pieceBounds {n : ℕ} (G : SimpleGraph (Fin n)) (w : ℕ) (g : Fin n → ℕ) : Prop :=
  ∀ x, fewCycles (keep G (componentOf G x)) w ∧
    (∑ y ∈ (componentOf G x).toFinset, g y) ≤ 8 * w

def localEdges {V : Type} (G : SimpleGraph V) (i j : V) (r : ℕ) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => G.Adj x y ∧ G.edist i x + 1 + G.edist y j ≤ r

def claim_1 : Prop :=
  ∀ (w d n : ℕ), 6 ≤ w → 2 ^ (w + 2) ≤ scale d →
    ∀ (G : SimpleGraph (Fin n)) (g : Fin n → ℕ), deficitOK G d g → pieceBounds G w g →
      ∀ z : ℂ, 0 < z.im → ∀ i j : Fin n,
        ‖treeP G d g z i j‖ ≤ 2 ^ (w + 2) * ‖sc z‖ *
          (if G.Reachable i j then rate d z ^ G.dist i j else 0) ∧
        ‖treeP G d g z i i - km d z‖ ≤ ‖sc z‖ / 4 ∧
        ∀ (U : Set (Fin n)) (H : SimpleGraph (Fin n)) (l : ℕ),
          H ≤ G → (∀ x y, H.Adj x y → x ∈ U ∧ y ∈ U) →
          i ∈ U → j ∈ U → 0 < l → localEdges G i j l ≤ H →
          ‖treeP G d g z i j - treeP H d g z i j‖ ≤
            2 ^ (2 * w + 3) * ‖sc z‖ * rate d z ^ (l + 1)

end Audit.A8984
