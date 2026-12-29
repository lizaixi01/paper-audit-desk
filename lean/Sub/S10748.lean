import Audit.A10219
import Audit.A10219s17
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10748

open Audit.A10219 Audit.A10219s17 Finset Matrix
variable {n : ℕ}

private def rowBijection (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun d := univ.filter (fun j => d j)
  invFun s := fun j => decide (j ∈ s)
  left_inv d := by funext j; simp
  right_inv s := by ext j; simp

private def arrayBijection (n : ℕ) : (Fin n → Fin n → Bool) ≃ Rows n n :=
  Equiv.piCongrRight (fun _ => rowBijection n)

private theorem mass_formula (p : ℝ) (δ : Fin n → Fin n → Bool) :
    gridMass p (arrayBijection n δ) = paperBernoulliWeight n p δ := by
  unfold gridMass paperBernoulliWeight
  apply Finset.prod_congr rfl
  intro i _
  change rowMass p (univ.filter fun j => δ i j) = _
  have count := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun j => δ i j = true)
  rw [Finset.card_univ,Fintype.card_fin] at count
  have ee : (univ.filter fun j => ¬ δ i j = true).card =
      n - (univ.filter fun j => δ i j = true).card := by omega
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const,ee]
  rfl

private theorem peak_formula (E : RMat n n) (δ : Fin n → Fin n → Bool) :
    peakRow E (arrayBijection n δ) = paperRowMax n E δ := by
  change (⨆ i, sampledRow E (arrayBijection n δ) i) = _
  unfold paperRowMax
  apply iSup_congr
  intro i
  change (∑ j ∈ Finset.univ.filter (fun j => δ i j), E i j ^ 2) = _
  rw [Finset.sum_filter]
  simp [paperRowSum,ite_mul]

private theorem transfer_mean (n q : ℕ) (p : ℝ) (E : RMat n n) :
    paperBernoulliExpectation n p (fun δ => (paperRowMax n E δ) ^ q) =
    gridMean p (fun S => (peakRow E S) ^ q) := by
  apply Fintype.sum_equiv (arrayBijection n)
  intro δ
  dsimp only
  rw [mass_formula,peak_formula E δ]

private theorem max_formula (hn : 0 < n) (E : RMat n n) :
    maxAbs E = paperEntryMaxNorm n E := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have s : {x | ∃ i j, x = |E i j|} = Set.range
      (fun p : Fin n × Fin n => |E p.1 p.2|) := by
    ext x
    exact ⟨fun ⟨i,j,h⟩ => ⟨(i,j),h.symm⟩,fun ⟨p,h⟩ => ⟨p.1,p.2,h.symm⟩⟩
  unfold maxAbs paperEntryMaxNorm
  rw [s]
  change (⨆ p : Fin n × Fin n, |E p.1 p.2|) = _
  apply le_antisymm
  · apply ciSup_le
    intro p
    exact (le_ciSup (Finite.bddAbove_range (fun j => |E p.1 j|)) p.2).trans
      (le_ciSup (Finite.bddAbove_range (fun i => ⨆ j, |E i j|)) p.1)
  · apply ciSup_le
    intro i
    apply ciSup_le
    intro j
    exact le_ciSup (Finite.bddAbove_range (fun p : Fin n × Fin n => |E p.1 p.2|)) (i,j)


private noncomputable def flat17 (n : ℕ) : RMat n 1 :=
  Matrix.of fun _ _ => (Real.sqrt n)⁻¹

private theorem flatOK17 (hn : 0 < n) : frame (flat17 n) := by
  unfold frame
  ext i j
  have ij : i = j := Subsingleton.elim _ _
  simp [flat17,Function.swap,Matrix.mul_apply,Matrix.one_apply,ij,← sq,inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n),hn.ne']

private theorem flatProduct17 (n : ℕ) (i j : Fin n) :
    (flat17 n * (flat17 n)ᵀ) i j = (n : ℝ)⁻¹ := by
  simp [flat17,Function.swap,Matrix.mul_apply,← sq,inv_pow,Real.sq_sqrt (Nat.cast_nonneg n)]

private theorem flatMax17 (hn : 0 < n) :
    maxAbs (flat17 n * (flat17 n)ᵀ) = (n : ℝ)⁻¹ := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [max_formula hn]
  simp [paperEntryMaxNorm, flatProduct17,abs_of_nonneg,inv_nonneg]

private theorem peak_le17 (hn : 0 < n) (E : RMat n n) (S : Rows n n) :
    peakRow E S ≤ (maxAbs E * n)^2 * peakRow (flat17 n * (flat17 n)ᵀ) S := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have le0 (i j : Fin n) : |E i j| ≤ maxAbs E := by
    rw [max_formula hn]
    exact (le_ciSup (Finite.bddAbove_range (fun k => |E i k|)) j).trans
      (le_ciSup (Finite.bddAbove_range (fun a => ⨆ b, |E a b|)) i)
  let B := flat17 n * (flat17 n)ᵀ
  change (⨆ i, sampledRow E S i) ≤ (maxAbs E * n)^2 * (⨆ i, sampledRow B S i)
  apply ciSup_le
  intro i
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_ciSup (Finite.bddAbove_range (sampledRow B S)) i) (sq_nonneg (maxAbs E * n)))
  unfold sampledRow
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hne : (n:ℝ) ≠ 0 := by positivity
  have hj : E i j ^ 2 ≤ maxAbs E ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le0 i j) _
  dsimp only [B]
  rw [flatProduct17,← mul_pow,mul_assoc,mul_inv_cancel₀ hne,mul_one]
  exact hj


private theorem dominate17 (hn : 0 < n) (E : RMat n n) (p : ℝ) (q : ℕ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    gridMean p (fun S => (peakRow E S)^q) ≤
      ((maxAbs E * n)^2)^q *
        gridMean p (fun S => (peakRow (flat17 n * (flat17 n)ᵀ) S)^q) := by
  unfold gridMean
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have pos : 0 ≤ gridMass p S := by
    apply Finset.prod_nonneg
    intro i _
    exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  have pE : 0 ≤ peakRow E S := by
    apply Real.sSup_nonneg
    rintro a ⟨i,rfl⟩
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [mul_pow] using pow_le_pow_left₀ pE (peak_le17 hn E S) q) pos

theorem solution : Audit.A10219.claim_17 ↔ Audit.A10219s17.claim_1 := by
  constructor
  · intro H n m q E hn hm hq hnp hl
    let p := (m:ℝ) / (n*(n:ℝ))
    have hp : paperSampleProbability n m = p := by simp [paperSampleProbability,p,pow_two]
    rw [hp] at hnp hl ⊢
    rw [pow_two] at hm
    have hm0 : 0 < m := by
      by_contra! h
      have hz : m = 0 := by omega
      simp [p,hz] at hnp
      omega
    have hr : (0:ℝ) < n := by positivity
    have hp0 : 0 ≤ p := by unfold p; positivity
    have hp1 : p ≤ 1 := by
      apply (div_le_iff₀ (mul_pos hr hr)).mpr
      rw [one_mul]
      exact_mod_cast hm
    have flat := H n 1 m q (flat17 n) (flat17 n) (by decide) hn
      (flatOK17 hn) (flatOK17 hn) hm0 hm hq hnp hl
    rw [flatMax17 hn] at flat
    let A : RMat n n := Matrix.of E
    change paperBernoulliExpectation n p (fun δ => (paperRowMax n A δ)^q) ≤
      2 * (2 * (n:ℝ) * p * (paperEntryMaxNorm n A)^2)^q
    rw [transfer_mean n q p A, ← max_formula hn A]
    apply le_trans (dominate17 hn A p q hp0 hp1)
    apply le_trans (mul_le_mul_of_nonneg_left flat (by positivity))
    have calcE : (maxAbs A * n)^2 * (2 * (n:ℝ) * p * ((n:ℝ)⁻¹)^2) =
        2 * (n:ℝ) * p * (maxAbs A)^2 := by
      field_simp
    change ((maxAbs A * n)^2)^q * (2 * (2 * (n:ℝ) * p * ((n:ℝ)⁻¹)^2)^q) ≤ _
    rw [mul_left_comm, ← mul_pow, calcE]
  · intro H n r m q U V hr hrn _ _ _ hm p E hq hp hl
    have hn := hr.trans_le hrn
    have he : paperSampleProbability n m = (m:ℝ)/(n*(n:ℝ)) := by
      simp [paperSampleProbability,pow_two]
    have h := H n m q E hn (by simpa only [pow_two] using hm) hq
      (by rwa [he]) (by rwa [he])
    rw [transfer_mean n q _ E, ← max_formula hn E,he] at h
    exact h

end Sub.S10748
