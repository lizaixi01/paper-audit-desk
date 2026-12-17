import Mathlib
import Audit.A2606
import Audit.A2606s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2606s3

set_option maxHeartbeats 100000 in
private theorem block_agrees (n t : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) (L : Fin t → Fin t → Fin t) :
    Audit.A2606.blockMat W L = Audit.A2606s3.BlockMatrix (Audit.A2606s3.ExtendedC W) L := by
  ext p q
  let s := L p.1 q.1
  change ((if h : s.val < n then (fun a => W a ⟨s.val,h⟩) else fun _ => 0) p.2) *
    ((if h : s.val < n then (fun b => W b ⟨s.val,h⟩) else fun _ => 0) q.2) =
    (if h : s.val < n then Audit.A2606s3.ColumnOuter W ⟨s.val,h⟩ else 0) p.2 q.2
  by_cases hs : s.val < n
  · rw [dif_pos hs, dif_pos hs] <;> rfl
  · rw [dif_neg hs, dif_neg hs, zero_mul] <;> rfl

private theorem weights_agree {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ) (W : Matrix ι ι ℤ) :
    Audit.A2606.weighIs ι k W ↔ Audit.A2606s3.IsWeighingMatrix k W := by
  unfold Audit.A2606.weighIs Audit.A2606s3.IsWeighingMatrix
  refine and_congr (forall_congr' (fun i => forall_congr' (fun j => ?_))) Iff.rfl
  exact ⟨fun h => h.elim (fun hm => Or.inr (Or.inl hm)) (fun hp => hp.elim (fun hz => Or.inr (Or.inr hz)) Or.inl),
    fun h => h.elim (fun hp => Or.inr (Or.inr hp)) (fun hm => hm.elim Or.inl (fun hz => Or.inr (Or.inl hz)))⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2606.claim_3 ↔ Audit.A2606s3.claim_1 := by
  unfold Audit.A2606.claim_3 Audit.A2606s3.claim_1
  constructor
  · intro first n k t W L hnt hW hL
    have h := first n t k W L hnt ((weights_agree k W).mpr hW.2) hL
    rw [block_agrees, ← pow_two k] at h
    exact ⟨by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin], (weights_agree _ _).mp h⟩
  · intro second n t k W L hnt hW hL
    have h := (second n k t W L hnt ⟨Fintype.card_fin n,(weights_agree k W).mp hW⟩ hL).2
    rw [← block_agrees, pow_two] at h
    exact (weights_agree _ _).mpr h

end Sub.S2606s3
