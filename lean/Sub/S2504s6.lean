import Mathlib
import Audit.A2504
import Audit.A2504s6

set_option autoImplicit false

namespace Sub.S2504s6

theorem solution : Audit.A2504.claim_6 ↔ Audit.A2504s6.claim_1 := by
  have hA : ¬ Audit.A2504.claim_6 := Audit.A2504.refute_claim_6
  have hB : ¬ Audit.A2504s6.claim_1 := by
    intro h
    haveI : Fact (1 < 4) := ⟨by decide⟩
    have hcoeff : (((Polynomial.X - 1) + Polynomial.C 2 * (Polynomial.X - 1) :
        Polynomial (ZMod 4)).coeff 1) = 3 := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X_one, Polynomial.coeff_one] <;> decide
    have hlt : (1 : Polynomial (ZMod 4)).natDegree <
        ((Polynomial.X - 1) + Polynomial.C 2 * (Polynomial.X - 1) :
          Polynomial (ZMod 4)).natDegree := by
      rw [Polynomial.natDegree_one]
      have hle1 : 1 ≤ ((Polynomial.X - 1) + Polynomial.C 2 * (Polynomial.X - 1) :
          Polynomial (ZMod 4)).natDegree :=
        Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; decide)
      omega
    have hex : ∃ k m : Polynomial (ZMod 4),
        (1 : Polynomial (ZMod 4)) * m = Polynomial.X ^ 1 - 1 ∧
        m * 1 = ((Polynomial.X - 1) + Polynomial.C 2 * (Polynomial.X - 1)) * k := by
      refine ⟨3, Polynomial.X - 1, by ring, ?_⟩
      have h9 : (9 : Polynomial (ZMod 4)) = 1 := by
        rw [show (9 : Polynomial (ZMod 4)) = Polynomial.C 9 by rfl,
          show (9 : ZMod 4) = 1 by decide, map_one]
      have h2c : Polynomial.C (2 : ZMod 4) = (2 : Polynomial (ZMod 4)) := rfl
      rw [h2c]
      linear_combination -(Polynomial.X - 1) * h9
    have hres := h 1 1 (by decide) (by decide) (by omega) (by omega)
      (Polynomial.X - 1) (Polynomial.X - 1) 1 (Polynomial.X - 1) 1 1 1
      1 1 1 0
      (Polynomial.natDegree_X_sub_C 1)
      (Polynomial.natDegree_X_sub_C 1)
      (Polynomial.natDegree_X_sub_C 1)
      (by simp)
      (dvd_refl _)
      ⟨1, by ring⟩
      (one_dvd _)
      ⟨1, by ring⟩
      (by ring)
      (by ring)
      hlt
      hex
    have hcard2 : Nat.card (Audit.A2504s6.codeSet4 1 1 (Polynomial.X - 1)
        (Polynomial.X - 1) 1 (Polynomial.X - 1) 1) = 2 := by
      have hc := hres.2.2
      norm_num at hc
      exact hc
    haveI : Finite (Audit.A2504s6.codeSet4 1 1 (Polynomial.X - 1)
        (Polynomial.X - 1) 1 (Polynomial.X - 1) 1) :=
      Nat.finite_of_card_ne_zero (by simp [hcard2])
    let emb : Fin 4 → Audit.A2504s6.codeSet4 1 1 (Polynomial.X - 1)
        (Polynomial.X - 1) 1 (Polynomial.X - 1) 1 :=
      fun i => ⟨(Audit.A2504s6.mkq (0 * ((Polynomial.X - 1) +
          Polynomial.C 2 * (Polynomial.X - 1)) + Polynomial.C (i.val : ZMod 4) * 1),
        Audit.A2504s6.mkq (Polynomial.C (i.val : ZMod 4) *
          ((Polynomial.X - 1) + Polynomial.C 2 * 1))),
        ⟨0, Polynomial.C (i.val : ZMod 4), rfl⟩⟩
    have hemb_inj : Function.Injective emb := by
      intro i j hij
      have hfst := congrArg (fun x : Audit.A2504s6.codeSet4 1 1 (Polynomial.X - 1)
          (Polynomial.X - 1) 1 (Polynomial.X - 1) 1 => Audit.A2504.eval1Hom x.1.1) hij
      have hev : ∀ k : Fin 4, Audit.A2504.eval1Hom (Audit.A2504s6.mkq
          (0 * ((Polynomial.X - 1) + Polynomial.C 2 * (Polynomial.X - 1)) +
            Polynomial.C (k.val : ZMod 4) * 1)) = (k.val : ZMod 4) := by
        intro k
        change (Polynomial.evalRingHom (1 : ZMod 4))
          (0 * ((Polynomial.X - 1) + Polynomial.C 2 * (Polynomial.X - 1)) +
            Polynomial.C (k.val : ZMod 4) * 1) = (k.val : ZMod 4)
        simp
      simp only [emb] at hfst
      rw [hev i, hev j] at hfst
      have hval := congrArg ZMod.val hfst
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt,
        Nat.mod_eq_of_lt j.isLt] at hval
      exact Fin.ext hval
    have hle : 4 ≤ Nat.card (Audit.A2504s6.codeSet4 1 1 (Polynomial.X - 1)
        (Polynomial.X - 1) 1 (Polynomial.X - 1) 1) := by
      have hle2 := Nat.card_le_card_of_injective emb hemb_inj
      simpa using hle2
    rw [hcard2] at hle
    omega
  exact ⟨fun h => absurd h hA, fun h => absurd h hB⟩

end Sub.S2504s6
