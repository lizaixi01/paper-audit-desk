import Mathlib
import Audit.A3895
import Audit.A3895s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3895s2

set_option maxHeartbeats 1000000 in
theorem radius_bridge {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    spectralRadius ℂ M < 1 ↔
      ∀ z : ℂ, ((z • (1 : Matrix (Fin d) (Fin d) ℂ)) - M).det = 0 → ‖z‖ < 1 := by
  have hm (z : ℂ) : z ∈ spectrum ℂ M ↔ (z • (1 : Matrix (Fin d) (Fin d) ℂ) - M).det = 0 := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_ne_iff]
  have hf : (spectrum ℂ M).Finite :=
    (Polynomial.finite_setOfPred_isRoot M.charpoly_monic.ne_zero).subset
      (fun _ hz => Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz)
  unfold spectralRadius
  rw [quasispectrum_eq_spectrum_union_zero,
    (hf.union (Set.finite_singleton 0)).ciSup_lt_iff
      ⟨0, Or.inr rfl, by rw [sSup_empty]; exact bot_le⟩]
  simp only [ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_one, coe_nnNorm]
  constructor
  · exact fun h z hz => h z (Or.inl ((hm z).mpr hz))
  · rintro h z (hz | hz)
    · exact h z ((hm z).mp hz)
    · rw [Set.mem_singleton_iff.mp hz, norm_zero]
      exact zero_lt_one

set_option maxHeartbeats 1000000 in
theorem dag_bridge {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (hb : Audit.A3895.ntearsBinary B) :
    Audit.A3895.ntearsDAG B ↔ Audit.A3895s2.directedAcyclic d B := by
  classical
  constructor
  · intro hd
    have hn (i j : Fin d) : 0 ≤ B i j := by
      rcases hb i j with h | h <;> rw [h] <;> norm_num
    let p (j : Fin d) := Finset.univ.filter fun i => ∃ k : ℕ, 1 ≤ k ∧ 0 < (B ^ k) i j
    have hp (i j : Fin d) : i ∈ p j ↔ ∃ k : ℕ, 1 ≤ k ∧ 0 < (B ^ k) i j := by
      simp [p]
    refine ⟨fun i => i.val + d * (p i).card, ?_, ?_⟩
    · intro i j h
      have he := congrArg (fun n : ℕ => n % d) h
      apply Fin.ext
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt,
        Nat.mod_eq_of_lt j.isLt] using he
    · intro i j hij
      have hs : p i ⊆ p j := by
        intro x hx
        obtain ⟨k, hk, hxk⟩ := (hp x i).mp hx
        apply (hp x j).mpr
        refine ⟨k + 1, Nat.succ_pos _, ?_⟩
        rw [pow_succ, Matrix.mul_apply]
        exact lt_of_lt_of_le (mul_pos hxk (show 0 < B i j by rw [hij]; exact zero_lt_one))
          (Finset.single_le_sum (f := fun y => (B ^ k) x y * B y j)
            (fun y _ => mul_nonneg (Matrix.pow_apply_nonneg hn k x y) (hn y j))
            (Finset.mem_univ i))
      have hc : (p i).card < (p j).card := by
        apply Finset.card_lt_card
        refine (Finset.ssubset_iff_of_subset hs).mpr ⟨i, (hp i j).mpr ⟨1, le_rfl, ?_⟩, ?_⟩
        · rw [pow_one, hij]
          exact zero_lt_one
        · intro hi
          obtain ⟨k, hk, hki⟩ := (hp i i).mp hi
          exact (ne_of_gt hki) (hd k hk i)
      have he := Nat.mul_le_mul_left d (show (p i).card + 1 ≤ (p j).card from hc)
      rw [Nat.mul_succ] at he
      change i.val + d * (p i).card < j.val + d * (p j).card
      have hi := i.isLt
      omega
  · rintro ⟨r, _, hr⟩ k hk
    have hz (i j : Fin d) (h : r j ≤ r i) : B i j = 0 :=
      (hb i j).resolve_right fun e => (not_lt_of_ge h) (hr i j e)
    suffices ∀ i j, r j ≤ r i → (B ^ k) i j = 0 from fun i => this i i le_rfl
    induction k, hk using Nat.le_induction with
    | base => rw [pow_one]; exact hz
    | succ k _ ih =>
      intro i j h
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro x _
      rcases le_total (r x) (r i) with hx | hx
      · rw [ih i x hx, zero_mul]
      · rw [hz x j (h.trans hx), mul_zero]

set_option maxHeartbeats 1000000 in
theorem solution : Audit.A3895.claim_2 ↔ Audit.A3895s2.claim_1 := by
  unfold Audit.A3895.claim_2 Audit.A3895s2.claim_1
  refine forall_congr' fun d => forall_congr' fun B => ?_
  have hs : spectralRadius ℂ (B.map (algebraMap ℝ ℂ)) < 1 ↔
      Audit.A3895s2.spectralRadiusBelowOne d B :=
    radius_bridge (B.map (algebraMap ℝ ℂ))
  constructor
  · intro h hb hr
    exact (dag_bridge B hb).symm.trans (h hb (hs.mpr hr))
  · intro h hb hr
    exact (dag_bridge B hb).trans (h hb (hs.mp hr))

end Sub.S3895s2
