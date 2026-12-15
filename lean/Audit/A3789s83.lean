import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3789s83

noncomputable def homNum {V W : Type} (AdjG : V → V → Prop) (AdjH : W → W → Prop) : ℝ :=
  (Nat.card {f : V → W // ∀ u v, AdjG u v → AdjH (f u) (f v)} : ℝ)

def kbAdj (a b : ℕ) : (Fin a ⊕ Fin b) → (Fin a ⊕ Fin b) → Prop :=
  fun x y => (∃ i j, x = Sum.inl i ∧ y = Sum.inr j) ∨ (∃ i j, x = Sum.inr j ∧ y = Sum.inl i)

def degOf {V : Type} [Fintype V] [DecidableEq V] (AdjG : V → V → Prop) [DecidableRel AdjG] (v : V) : ℕ :=
  (Finset.univ.filter fun u => AdjG v u).card

def claim_1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [LinearOrder V]
    (AdjG : V → V → Prop) [DecidableRel AdjG] (AdjH : W → W → Prop),
    (∀ u v, AdjG u v → AdjG v u) →
    (∀ v, ¬ AdjG v v) →
    (∀ x y, AdjH x y → AdjH y x) →
    (∀ a b c, AdjG a b → AdjG b c → AdjG a c → False) →
    homNum AdjG AdjH ≤ ∏ p ∈ Finset.univ.filter (fun p : V × V => AdjG p.1 p.2 ∧ p.1 < p.2),
      (homNum (kbAdj (degOf AdjG p.1) (degOf AdjG p.2)) AdjH) ^
        ((1 : ℝ) / ((degOf AdjG p.1 : ℝ) * (degOf AdjG p.2 : ℝ)))

end Audit.A3789s83
