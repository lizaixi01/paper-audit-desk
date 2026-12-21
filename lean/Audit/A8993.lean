import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8993

open scoped Classical

noncomputable def deg {V : Type} (G : SimpleGraph V) (x : V) : ℕ := (G.neighborSet x).ncard

noncomputable def scale (d : ℕ) : ℝ := Real.sqrt ((d : ℝ) - 1)

noncomputable def semicircle (x : ℝ) : ℝ := Real.sqrt (max 0 (4 - x ^ 2)) / (2 * Real.pi)

noncomputable def sc (z : ℂ) : ℂ := ∫ x : ℝ, (semicircle x : ℂ) / ((x : ℂ) - z)

def deficitOK {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (g : Fin n → ℕ) : Prop :=
  ∀ x, deg G x + g x ≤ d

abbrev TreeVertex {V : Type} (G : SimpleGraph V) (d : ℕ) (g : V → ℕ) :=
  Σ v : V, Option (Fin (d - g v - deg G v) × List (Fin (d - 1)))

def resolventRow {V : Type} (G : SimpleGraph V) (d : ℕ) (z : ℂ)
    (x : V) (f : V → ℂ) : Prop :=
  Summable (fun y => ‖f y‖ ^ 2) ∧ ∀ y,
    (∑' k : G.neighborSet y, f k.val) / (scale d : ℂ) - z * f y =
      if x = y then 1 else 0

noncomputable def green {V : Type} (G : SimpleGraph V) (d : ℕ)
    (z : ℂ) (x : V) : V → ℂ :=
  Classical.epsilon (resolventRow G d z x)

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

noncomputable def normalized {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if G.Adj i j then (scale d : ℂ)⁻¹ else 0

noncomputable def effective {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (g : Fin n → ℕ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  normalized G d + Matrix.diagonal fun x =>
    -sc z * ((d : ℂ) - g x - deg G x) / (scale d : ℂ)

def claim_1 : Prop :=
  ∀ (d n : ℕ), 3 ≤ d → ∀ (G : SimpleGraph (Fin n)) (g : Fin n → ℕ), deficitOK G d g →
    ∀ z : ℂ, 0 < z.im →
      let A := effective G d g z - z • (1 : Matrix (Fin n) (Fin n) ℂ)
      IsUnit A ∧ ∀ i j, treeP G d g z i j = A⁻¹ i j

end Audit.A8993
