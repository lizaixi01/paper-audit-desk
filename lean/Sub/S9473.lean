import Mathlib
import Audit.A9027

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9473

open Audit.A9027

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hC : MRD (p := 2) (e := 0) (m := 1) (n := 1) (k := 1) ⊥ := by
    constructor
    · simp
    · intro X hX hX0
      simp at hX
      exact absurd hX hX0
  have hdual := h 2 0 1 1 1 (by norm_num) (by norm_num) (by norm_num) ⊥ hC
  obtain ⟨hdim, _⟩ := hdual
  simp only [Nat.reduceSub, Nat.reduceMul] at hdim
  have htop : delsarteDual (p := 2) (e := 0) (m := 1) (n := 1) ⊥ = ⊤ := by
    apply eq_top_iff.mpr
    intro Y _
    show Y ∈ delsarteDual (p := 2) (e := 0) (m := 1) (n := 1) ⊥
    intro X hX
    simp at hX
    subst hX
    simp [delsarteForm, absTrace]
  rw [htop] at hdim
  have hpos : 0 < Module.finrank (ZMod 2)
      (Matrix (Fin 1) (Fin 1) (GaloisField 2 0)) := by
    exact Module.finrank_pos
  simp at hdim
  omega

end Sub.S9473
