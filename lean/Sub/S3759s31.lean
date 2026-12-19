import Mathlib
import Audit.A3759
import Audit.A3759s31

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3759s31

open Finset
open scoped Classical

variable {K J : Type} [Field K] [Fintype J] [DecidableEq J] {k : ℕ} (C : J → Fin k → K)

set_option maxHeartbeats 100000 in
private theorem matching_agrees (I : Finset (Fin k)) (B : Finset J) :
    Audit.A3759.perfect C I B ↔ ∃ f : I ≃ B, ∀ i : I, C (f i).val i.val ≠ 0 := by
  unfold Audit.A3759.perfect Audit.A3759.hasMatch
  constructor
  · rintro ⟨⟨f,hf,hE⟩,hc⟩
    let g : I → B := fun i => ⟨f i,(hE i).1⟩
    have hg : Function.Injective g := fun _ _ h => hf (congrArg Subtype.val h)
    have hcard : Fintype.card I = Fintype.card B :=
      (Fintype.card_coe I).trans (hc.trans (Fintype.card_coe B).symm)
    let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,hcard⟩)
    exact ⟨e,fun i => (hE i).2⟩
  · rintro ⟨f,hf⟩
    exact ⟨⟨fun i => (f i).val,Subtype.val_injective.comp f.injective,fun i => ⟨(f i).property,hf i⟩⟩,
      (Fintype.card_coe I).symm.trans ((Fintype.card_congr f).trans (Fintype.card_coe B))⟩


private theorem space_agrees :
    Audit.A3759.space C univ = Submodule.span K (Set.range C) := by
  unfold Audit.A3759.space
  rw [Finset.coe_univ,Set.image_univ]

private theorem assertions_agree :
    (∀ S : Finset (Fin k), (∃ z ∈ Audit.A3759.space C univ, Audit.A3759.nz z = S) ↔
      ∃ B : Finset J, ∃ I : Finset (Fin k),
        (∀ U ⊆ I, (Audit.A3759.nbr C B U).card > U.card) ∧ S = Audit.A3759.unionN C B \ I) ↔
      Audit.A3759s31.supportFamily C = Audit.A3759s31.reachableSupports C := by
  constructor
  · intro h
    ext S
    have hr := h S
    rw [space_agrees C] at hr
    exact hr
  · intro h S
    have hr : S ∈ Audit.A3759s31.supportFamily C ↔ S ∈ Audit.A3759s31.reachableSupports C :=
      Iff.of_eq (congrArg (fun A : Set (Finset (Fin k)) => S ∈ A) h)
    rw [space_agrees C]
    exact hr

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
theorem solution : Audit.A3759.claim_31 ↔ Audit.A3759s31.claim_1 := by
  unfold Audit.A3759.claim_31 Audit.A3759s31.claim_1
  constructor
  · intro first K _ _ J _ _ k C hsize hgp
    exact (assertions_agree C).mp (first K J (k + Fintype.card J) k C rfl hsize
      (fun I B hm => hgp I B ((matching_agrees C I B).mp hm)))
  · intro second K _ _ J _ _ n k C hn hsize hgp
    rw [hn] at hsize
    exact (assertions_agree C).mpr (second K J k C hsize
      (fun I B hm => hgp I B ((matching_agrees C I B).mpr hm)))

end Sub.S3759s31
