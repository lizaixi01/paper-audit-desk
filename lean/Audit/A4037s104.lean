import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s104

abbrev Q104Word (n : ℕ) := Fin n → ZMod 2 × ZMod 2

-- In the basis ω, ω², this pairing equals the GF(4) trace inner product.
def q104Pairing {n : ℕ} (u v : Q104Word n) : ZMod 2 :=
  Finset.sum (Finset.univ : Finset (Fin n)) fun i =>
    (u i).1 * (v i).2 + (u i).2 * (v i).1

def q104Weight {n : ℕ} (u : Q104Word n) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n)).filter fun i => u i ≠ (0, 0)).card

def q104InDual {n : ℕ} (C : Finset (Q104Word n)) (u : Q104Word n) : Prop :=
  ∀ v ∈ C, q104Pairing u v = 0

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 10 →
    ¬ ∃ C : Finset (Q104Word n),
      C.card = 2 ^ (n - 1) ∧
      (fun _ : Fin n => (0, 0)) ∈ C ∧
      (∀ u ∈ C, ∀ v ∈ C,
        (fun i => ((u i).1 + (v i).1, (u i).2 + (v i).2)) ∈ C) ∧
      (∀ u ∈ C, q104InDual C u) ∧
      (∀ u : Q104Word n, q104InDual C u → u ∉ C → 5 ≤ q104Weight u)

end Audit.A4037s104
