import Audit.A5570
import Audit.A5570s61

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8752

open Audit.A5570 Audit.A5570s61

private theorem same61 {T X : Type} [CompleteBooleanAlgebra T] (a : X → X → T)
    (h : ∀ x, a x x = ⊥) : qStdD a ↔ rigid61 a := by
  let _ := qHey T
  have d (b : T) : QB ⊥ ⊥ b := by
    change ((b ⇨ ⊥) ⇨ ⊥) = b ∧ ((b ⇨ ⊥) ⇨ ⊥) = b
    simp only [himp_eq,bot_sup_eq,compl_compl,and_self]
  have l (b c : T) : bc (⊥ : T) c b = b ⊔ c := by
    change ((c ⇨ ⊥) ⇨ b) = b ⊔ c
    rw [himp_eq,himp_eq,bot_sup_eq,compl_compl]
  have r (b c : T) : DQ.qr (DQ.ql (⊥ : T) b) c = b ⊔ c := by
    change ((b ⇨ ⊥) ⇨ c) = b ⊔ c
    rw [himp_eq,himp_eq,bot_sup_eq,compl_compl,sup_comm]
  constructor
  · rintro ⟨u,_,s,t⟩
    refine ⟨h,u,s,?_,?_⟩
    · intro x y
      simp only [h,bot_sup_eq,compl_compl]
    · intro x y z
      have v := (t x y z).2
      rw [h,l] at v
      simpa only [h,bot_sup_eq,compl_compl] using v
  · rintro ⟨_,u,s,_,t⟩
    refine ⟨u,?_,s,?_⟩
    · intro x y
      rw [h,h]
      exact d _
    · intro x y z
      rw [h,l,r]
      exact ⟨rfl,by simpa only [h,bot_sup_eq,compl_compl] using t x y z⟩

theorem solution : Audit.A5570.claim_61 ↔ Audit.A5570s61.claim_1 :=
  ⟨fun f T _i X a h t => (same61 a h).mp (f T X a h t),
   fun f T X _i a h t => (same61 a h).mpr (f T X a h t)⟩

end Sub.S8752
