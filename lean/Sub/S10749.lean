import Audit.A10731
import Audit.A10731s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10749

open Finset Audit.A10731 Audit.A10731s2
variable {K d : ℕ}

private theorem cnt (M N : ℕ)
    (S : Finset (IABeam (iaConst K d) × IABeam (iaConst K d))) :
    (S.biUnion (iaVars (iaConst K M) (iaConst K N) (iaConst K d))).card =
      (S.image Prod.fst).card * (N - d) + (S.image Prod.snd).card * (M - d) := by
  have hh :
      S.biUnion (iaVars (iaConst K M) (iaConst K N) (iaConst K d)) =
        (iaCoords (iaConst K N) (iaConst K d) (S.image Prod.fst)).disjSum
          (iaCoords (iaConst K M) (iaConst K d) (S.image Prod.snd)) := by
    ext c
    rcases c with ⟨b,i⟩ | ⟨b,i⟩ <;>
      simp [iaVars,iaCoords,Finset.mem_image,eq_comm]
  rw [hh,Finset.card_disjSum]
  unfold iaCoords
  rw [Finset.card_sigma,Finset.card_sigma]
  change (∑ _ ∈ S.image Prod.fst, (univ : Finset (Fin (N - d))).card) +
    (∑ _ ∈ S.image Prod.snd, (univ : Finset (Fin (M - d))).card) = _
  simp [Finset.card_univ, Fintype.card_fin]

private def beamIso (K d : ℕ) : IABeam (iaConst K d) ≃ Beam K d where
  toFun b := (b.1,b.2)
  invFun b := ⟨b.1,b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def pairIso (K d : ℕ) :
    (IABeam (iaConst K d) × IABeam (iaConst K d)) ≃ Eqn K d :=
  Equiv.prodCongr (beamIso K d) (beamIso K d)


private theorem proper_iff (K M N d : ℕ) : iaSymProper K M N d ↔ proper K M N d := by
  let f := pairIso K d
  let b := beamIso K d
  constructor
  · intro h S hs
    have hsub : S.image f.symm ⊆ iaEquations (iaConst K d) := by
      intro z hz
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs e he⟩
    have h0 := h _ hsub
    have hl : (S.image f.symm).image Prod.fst = (S.image Prod.fst).image b.symm := by
      rw [Finset.image_image,Finset.image_image]; rfl
    have hr : (S.image f.symm).image Prod.snd = (S.image Prod.snd).image b.symm := by
      rw [Finset.image_image,Finset.image_image]; rfl
    rw [cnt, hl, hr, card_image_of_injective _ f.symm.injective,
      card_image_of_injective _ b.symm.injective,
      card_image_of_injective _ b.symm.injective] at h0
    exact h0
  · intro h S hs
    have hsub : ∀ e ∈ S.image f, e.1.1 ≠ e.2.1 := by
      intro z hz
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp (hs he)).2
    have h0 := h _ hsub
    have hl : (S.image f).image Prod.fst = (S.image Prod.fst).image b := by
      rw [Finset.image_image,Finset.image_image]; rfl
    have hr : (S.image f).image Prod.snd = (S.image Prod.snd).image b := by
      rw [Finset.image_image,Finset.image_image]; rfl
    rw [hl, hr, card_image_of_injective _ f.injective,card_image_of_injective _ b.injective,
      card_image_of_injective _ b.injective] at h0
    rw [cnt]
    exact h0

theorem solution : Audit.A10731.claim_2 ↔ Audit.A10731s2.claim_1 := by
  constructor
  · intro h K M N d hk hm hn hd hp
    exact h K M N d hk hd (lt_min hm hn) ((proper_iff K M N d).mpr hp)
  · intro h K M N d hk hd hp hi
    have hm : 0 < M := lt_of_lt_of_le hp (min_le_left M N)
    have hn : 0 < N := lt_of_lt_of_le hp (min_le_right M N)
    exact h K M N d hk hm hn hd ((proper_iff K M N d).mp hi)

end Sub.S10749
