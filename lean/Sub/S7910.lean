import Mathlib
import Audit.A1859

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7910

open Audit.A1859

-- If the maximum ever reaches the reservation price, the first accepted
-- offer clears that price. Otherwise the final compulsory sale still clears L.
theorem realized {L t x : ℝ} {xs : List ℝ} (hx : x ∈ xs)
    (h : ∀ y ∈ xs, L ≤ y) :
    L ≤ proceeds t xs ∧ (t ≤ x → t ≤ proceeds t xs) := by
  unfold proceeds
  cases eq : xs.find? (qualifiesAt t) with
  | some y =>
    have ok := List.find?_some eq
    exact ⟨h _ (List.mem_of_find?_eq_some eq),fun _ => by simpa [qualifiesAt] using ok⟩
  | none =>
    have last : xs.getLastD 0 ∈ xs := by
      have ne := List.ne_nil_of_mem hx
      rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast ne]
      exact List.getLast_mem ne
    refine ⟨h _ last,fun le => ?_⟩
    exact ((List.find?_eq_none.mp eq x hx) (by simpa [qualifiesAt] using le)).elim

theorem middle {L e g a P : ℝ} (hL : 0 < L) (he : 1 ≤ e) (hg : e ≤ g)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (trade : e = a*g+1-a) (lo : L*e ≤ P) (hi : P < L*g) :
    let t := a*L*g + (1-a)*P/e
    L*e ≤ t ∧ t ≤ P ∧ P ≤ e*t := by
  intro t
  have ep : 0 < e := zero_lt_one.trans_le he
  have gp := ep.trans_le hg
  have scaled : e*t = a*L*g*e + (1-a)*P := by
    unfold t
    field_simp
  have cmp : P ≤ L*g*e :=
    hi.le.trans (le_mul_of_one_le_right (mul_pos hL gp).le he)
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ ep
    linarith [mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr ha'),
      congrArg (fun z => z * L*e) trade]
  · apply le_of_mul_le_mul_left _ ep
    linarith [mul_le_mul_of_nonneg_left lo (mul_nonneg ha gp.le),
      congrArg (fun z => z*P) trade]
  · linarith [mul_le_mul_of_nonneg_left cmp ha]

theorem prove_claim_1 : Audit.A1859.claim_1 := by
  intro L U e g a P x xs hL he hg ha ha' trade hU _ hu peakX valid
  let t := threshold L e g a P
  have ep : 0 < e := zero_lt_one.trans_le he
  have gp := ep.trans_le hg
  have edges := mul_le_mul_of_nonneg_left hg hL.le
  have bounds : L*e ≤ t ∧ t ≤ L*g ∧ (P < L*e ∨ (t ≤ P ∧ P ≤ e*t)) := by
    unfold t threshold
    split
    · exact ⟨le_rfl,edges,Or.inl ‹_›⟩
    · rename_i h
      split
      · rename_i hi
        obtain ⟨low,cap,consistent⟩ := middle hL he hg ha ha' trade (le_of_not_gt h) hi
        exact ⟨low,cap.trans hi.le,Or.inr ⟨cap,consistent⟩⟩
      · rename_i hi
        exact ⟨edges,le_rfl,Or.inr ⟨le_of_not_gt hi,hu.trans_eq (by rw [hU];ring)⟩⟩
  obtain ⟨floor,clears⟩ := realized (t:=t) peakX.1 (fun y hy => (valid y hy).1)
  change x ≤ g*proceeds t xs ∧ (x=P → x ≤ e*proceeds t xs)
  constructor
  · rcases le_or_gt t x with hit|miss
    · calc
        x ≤ U := (valid x peakX.1).2
        _ = g*(L*e) := by rw [hU];ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (bounds.1.trans (clears hit)) gp.le
    · exact (miss.le.trans bounds.2.1).trans ((mul_comm L g).trans_le
        (mul_le_mul_of_nonneg_left floor gp.le))
  · intro correct
    rcases bounds.2.2 with low|⟨hit,cap⟩
    · exact correct.trans_le (low.le.trans ((mul_comm L e).trans_le
        (mul_le_mul_of_nonneg_left floor ep.le)))
    · exact correct.trans_le (cap.trans (mul_le_mul_of_nonneg_left
        (clears (hit.trans_eq correct.symm)) ep.le))

-- The endpoint follows directly from the two design equations at λ=0.
theorem prove_claim_3 : Audit.A1859.claim_3 := by
  intro θ g e _ gp ratio trade
  have eq : e = 1 := by simpa using trade
  rw [eq,eq_div_iff gp.ne',one_mul] at ratio
  exact ⟨eq,ratio⟩

end Sub.S7910
