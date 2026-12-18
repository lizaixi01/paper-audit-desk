import Audit.A3509
import Audit.A3509s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3509s9

open Polynomial

theorem branches_agree {K : Type} [Field K] (points data : ℕ → K)
    (L s i m : ℕ) (hi : i + s = L) :
    Audit.A3509s9.branchPolynomial points data s i m =
      Audit.A3509.deltaAux L (Audit.A3509.wPoly points) points data s m := by
  induction s generalizing i m with
  | zero => rfl
  | succ s ih =>
    have hn : (i + 1) + s = L := by
      rw [Nat.add_assoc, Nat.add_comm 1 s, hi]
    have hindex : L - s - 1 = i := by
      rw [← hn, Nat.add_sub_cancel, Nat.add_sub_cancel]
    rw [Audit.A3509s9.branchPolynomial, Audit.A3509.deltaAux, hindex, ih (i + 1) m hn,
      ih (i + 1) (m + 2 ^ i) hn]
    rfl

theorem shifted_branch {K : Type} [Field K] (points data : ℕ → K)
    (shift s i m : ℕ) :
    Audit.A3509s9.branchPolynomial points (fun n => data (shift + n)) s i m =
      Audit.A3509s9.branchPolynomial points data s i (shift + m) := by
  induction s generalizing i m with
  | zero => rfl
  | succ s ih =>
    rw [Audit.A3509s9.branchPolynomial, Audit.A3509s9.branchPolynomial,
      ih (i + 1) m, ih (i + 1) (m + 2 ^ i), ← Nat.add_assoc]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3509.claim_9 ↔ Audit.A3509s9.claim_1 := by
  unfold Audit.A3509.claim_9 Audit.A3509s9.claim_1
  constructor
  · intro h K _ _ _ r v hv L i hL hi d m hm
    have he := branches_agree (Audit.A3509.omegaOf v) d L (L-i) i m
      (Nat.add_sub_of_le hi)
    change (Audit.A3509s9.branchPolynomial (Audit.A3509.omegaOf v) d (L-i) i m).degree ≤ _
    rw [he]
    exact (natDegree_le_iff_degree_le).mp (h K r v hv L hL i hi d m)
  · intro h K _ _ _ r v hv L hL i hi d m
    have hb := h K r v hv L i hL hi (fun n => d (m+n)) 0 (pow_pos (Nat.zero_lt_succ 1) i)
    change (Audit.A3509s9.branchPolynomial (Audit.A3509.omegaOf v) (fun n => d (m+n)) (L-i) i 0).degree ≤ _ at hb
    rw [shifted_branch, Nat.add_zero] at hb
    rw [branches_agree (Audit.A3509.omegaOf v) d L (L-i) i m (Nat.add_sub_of_le hi)] at hb
    exact (natDegree_le_iff_degree_le).mpr hb

end Sub.S3509s9
