import Mathlib
import Audit.A2498
import Audit.A2498s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2498s9

theorem solution : Audit.A2498.claim_9 ↔ Audit.A2498s9.claim_1 := by
  have hpoint :
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (a b : Fin n → F)
        (d : DecidablePred (fun c : F => c ≠ 0)),
        ((Fintype.card F - 1) * (Audit.A2498.vecWt a + Audit.A2498.vecWt b) =
          (∑ c ∈ @Finset.filter F (fun c : F => c ≠ 0) d Finset.univ,
            Audit.A2498.vecWt (a + c • b)) +
          Fintype.card F *
            (∑ c ∈ @Finset.filter F (fun c : F => c ≠ 0) d Finset.univ,
              Audit.A2498.vecWt (Audit.A2498.vecInter (c • a) b))) ↔
        ((Fintype.card F - 1) * (Audit.A2498s9.wt a + Audit.A2498s9.wt b) =
          ((Finset.univ : Finset F).erase 0).sum
            (fun c => Audit.A2498s9.wt (fun i => a i + c * b i)) +
          Fintype.card F *
            ((Finset.univ : Finset F).erase 0).sum
              (fun c => Audit.A2498s9.wt (Audit.A2498s9.vecCap (fun i => c * a i) b))) := by
    intro F _ _ _ n a b d
    have hwt : ∀ v : Fin n → F, Audit.A2498.vecWt v = Audit.A2498s9.wt v := by
      intro v
      exact congrArg Finset.card (Finset.ext fun i => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    have hinter : ∀ x y : Fin n → F, Audit.A2498.vecInter x y = Audit.A2498s9.vecCap x y := by
      intro x y
      funext i
      exact congrArg (fun dec => @ite F (x i = y i ∧ x i ≠ 0) dec (x i) 0)
        (Subsingleton.elim _ _)
    have hfilt : @Finset.filter F (fun c : F => c ≠ 0) d Finset.univ =
        (Finset.univ : Finset F).erase 0 := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    have hsmul1 : ∀ c : F, a + c • b = fun i => a i + c * b i := by
      intro c; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsmul2 : ∀ c : F, c • a = fun i => c * a i := by
      intro c; funext i; simp only [Pi.smul_apply, smul_eq_mul]
    rw [hfilt]
    simp only [hwt, hinter, hsmul1, hsmul2]
  constructor
  · intro h q n F _ _ _ _ hq a b
    rw [← hq]
    exact (hpoint F n a b _).mp (h F n a b)
  · intro h F _ _ n a b
    have hpp : IsPrimePow (Fintype.card F) := by
      obtain ⟨p, hp_char⟩ := CharP.exists F
      haveI : CharP F p := hp_char
      obtain ⟨k, hp, hcard⟩ := FiniteField.card F p
      rw [hcard]
      exact hp.isPrimePow.pow k.pos.ne'
    letI : DecidableEq F := Classical.decEq F
    exact (hpoint F n a b _).mpr (h (Fintype.card F) n F hpp rfl a b)

end Sub.S2498s9
