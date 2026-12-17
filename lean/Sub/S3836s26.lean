import Mathlib
import Audit.A3836
import Audit.A3836s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3836s26

open Finset
open scoped Classical

variable {K J : Type} [Field K] [Fintype J] [DecidableEq J] {k : ℕ} (C : J → Fin k → K)

set_option maxHeartbeats 100000 in
private theorem matching_agrees (I : Finset (Fin k)) (B : Finset J) :
    Audit.A3836.perfect C I B ↔ ∃ f : I ≃ B, ∀ i : I, C (f i).val i.val ≠ 0 := by
  unfold Audit.A3836.perfect Audit.A3836.hasMatch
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

private theorem support_agrees (a : J → K) (B : Finset J) :
    Audit.A3836.nz a = B ↔ ∀ j : J, j ∈ B ↔ a j ≠ 0 := by
  unfold Audit.A3836.nz
  constructor
  · intro h j
    rw [← h, Finset.mem_filter, and_iff_right (Finset.mem_univ j)]
  · intro h
    ext j
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ j)]
    exact (h j).symm


private theorem bound_agrees (n m : ℕ) : n + 1 ≤ m ↔ (n : ℤ) ≤ (m : ℤ) - 1 := by
  rw [le_sub_iff_add_le]
  exact Int.ofNat_le.symm

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3836.claim_26 ↔ Audit.A3836s26.claim_1 := by
  unfold Audit.A3836.claim_26 Audit.A3836s26.claim_1
  constructor
  · intro first K _ _ J _ _ k C hG B a erased ha he
    have hvalid : Audit.A3836.graphGP C := fun I T hm => hG I T ((matching_agrees C I T).mp hm)
    have hdel : Audit.A3836.eliminated C erased B := ⟨a,(support_agrees a B).mpr ha,he⟩
    exact (bound_agrees erased.card B.card).mp (first K J k C hvalid erased B hdel)
  · intro second K _ _ J _ _ k C hG erased B hE
    obtain ⟨a,ha,he⟩ := hE
    apply (bound_agrees erased.card B.card).mpr
    exact second K J k C (fun I T hm => hG I T ((matching_agrees C I T).mpr hm))
      B a erased ((support_agrees a B).mp ha) he

end Sub.S3836s26
