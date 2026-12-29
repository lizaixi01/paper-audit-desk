import Mathlib
import Audit.A10219
import Audit.A10219s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s16

open Audit.A10219 Audit.A10219s16

private theorem root16 {n : ℕ} (A : RMat n n) (h : A.PosSemidef) (q : ℝ) :
    eigenSchattenNorm q h.isHermitian.eigenvalues = psdRootSchatten A h q := by
  change (∑ i, h.isHermitian.eigenvalues i ^ (q/2)) ^ (1/q) =
    (∑ i, (Real.sqrt (h.isHermitian.eigenvalues i)) ^ q) ^ (q⁻¹)
  rw [one_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul (h.eigenvalues_nonneg i)]
  ring_nf

private theorem zero16 {n : ℕ} (A : RMat n n) (h : A.PosSemidef) (q : ℝ)
    (a : A = 0) (hq : 0 < q) : psdRootSchatten A h q = 0 := by
  simp [psdRootSchatten,schattenList,h.isHermitian.eigenvalues_eq_zero_iff.mpr a,
    Real.zero_rpow hq.ne',Real.zero_rpow (inv_pos.mpr hq).ne']

private def inequality16 {m n r : ℕ} (X : Fin r → RMat m n) (q : ℝ) :=
    ((∑ b : Signs r, (matrixSchatten (rademacherSignedSum X b) q)^q)/(2:ℝ)^r)^(q⁻¹) ≤
      CK * Real.sqrt q * max (khRight X q) (khLeft X q)

private theorem empty16 {m n r : ℕ} (X : Fin r → RMat m n) (q : ℝ) (hq : 2 ≤ q)
    (z : ∀ i, X i = 0) : inequality16 X q := by
  have pos : 0 < q := by linarith
  have a : khRight X q = 0 := zero16 _ _ _ (by simp [z]) pos
  have b : khLeft X q = 0 := zero16 _ _ _ (by simp [z]) pos
  have c (s : Signs r) : matrixSchatten (rademacherSignedSum X s) q = 0 :=
    zero16 _ _ _ (by simp [rademacherSignedSum,z]) pos
  simp [inequality16,c,a,b,Real.zero_rpow pos.ne',Real.zero_rpow (inv_pos.mpr pos).ne']

private theorem rewrite16 {m n r : ℕ} (X : Fin r → RMat m n) (q : ℝ) :
    ((rademacherExpectation r (fun s => (matrixSchattenNorm q (rademacherSignedSum X s))^q))^(1/q) ≤
       CK * Real.sqrt q * max (eigenSchattenNorm q (leftGramEigenvalues X))
       (eigenSchattenNorm q (rightGramEigenvalues X))) ↔ inequality16 X q := by
  have a : eigenSchattenNorm q (leftGramEigenvalues X) = khRight X q :=
    root16 _ (Matrix.posSemidef_sum Finset.univ (fun i _ => Matrix.posSemidef_conjTranspose_mul_self (X i))) _
  have b : eigenSchattenNorm q (rightGramEigenvalues X) = khLeft X q :=
    root16 _ (Matrix.posSemidef_sum Finset.univ (fun i _ => Matrix.posSemidef_self_mul_conjTranspose (X i))) _
  have c (M : RMat m n) : matrixSchattenNorm q M = matrixSchatten M q :=
    root16 _ (Matrix.posSemidef_conjTranspose_mul_self M) _
  simp only [rademacherExpectation,a,b,c,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,one_div,inequality16,div_eq_mul_inv,one_mul,Signs]
  rw [mul_comm ((2:ℝ)^r)⁻¹]

theorem solution : Audit.A10219.claim_16 ↔ Audit.A10219s16.claim_1 := by
  constructor
  · intro h m n r q hq X
    apply (rewrite16 X q).mpr
    by_cases hp : 0 < m ∧ 0 < n ∧ 0 < r
    · exact h m n r X q hp.1 hp.2.1 hp.2.2 hq
    · apply empty16 X q hq
      intro i
      ext j k
      exact (hp ⟨Nat.zero_lt_of_lt j.isLt, Nat.zero_lt_of_lt k.isLt, Nat.zero_lt_of_lt i.isLt⟩).elim
  · intro h m n r X q _ _ _ hq
    exact (rewrite16 X q).mp (h m n r q hq X)

end Sub.S10219s16
