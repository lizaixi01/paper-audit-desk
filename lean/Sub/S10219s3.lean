import Mathlib
import Audit.A10219
import Audit.A10219s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s3

open Audit.A10219 Audit.A10219s3 Matrix

private def mat {n r : ℕ} (u : Fin r → Fin n → ℝ) : RMat n r := Matrix.of fun i k => u k i

private theorem ortho {n r : ℕ} (u : Fin r → Fin n → ℝ) :
    familyOrthonormal n r u ↔ frame (mat u) := by
  unfold familyOrthonormal frame mat
  rw [← Matrix.ext_iff]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Matrix.one_apply]

private theorem bounds {n r : ℕ} (u : Fin r → Fin n → ℝ) (μ : ℝ) (hμ : 0 < μ) :
    (∀ k i, |u k i| ≤ Real.sqrt (μ / n)) ↔ boundedEntries (mat u) μ := by
  unfold boundedEntries mat
  simp only [Real.le_sqrt (abs_nonneg _) (show 0 ≤ μ / n by positivity),sq_abs,Matrix.of_apply]
  exact forall_comm

private theorem size {n r : ℕ} (U : RMat n r) (h : frame U) : r ≤ n := by
  have hr := (Matrix.rank_mul_le_left Uᵀ U).trans (Matrix.rank_le_width Uᵀ)
  unfold frame at h
  rwa [h, Matrix.rank_one, Fintype.card_fin] at hr

private theorem signsFrame {n r : ℕ} (u : Fin r → Fin n → ℝ)
    (hu : familyOrthonormal n r u) (b : Fin r → Bool) :
    frame (mat (fun k i => signValue (b k) * u k i)) := by
  apply (ortho _).mp
  intro k l
  have h := hu k l
  rw [show (∑ i, signValue (b k) * u k i * (signValue (b l) * u l i)) =
      signValue (b k) * signValue (b l) * (∑ i, u k i * u l i) by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)]
  rw [h]
  by_cases e : k = l
  · subst l
    cases h' : b k <;> simp [signValue,h']
  · simp [e]

private theorem lower {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (U V : RMat n r)
    (hu : frame U) (hv : frame V) (x : ℝ) (hx : 0 ≤ x)
    (h : ∀ i j, |(U * Vᵀ) i j| ≤ x * Real.sqrt ((r:ℝ) / (n * (n:ℝ)))) :
    1 ≤ x := by
  unfold frame at hu hv
  let M := U * Vᵀ
  have e : Matrix.trace (Mᵀ * M) = (r:ℝ) := by
    unfold M
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,
        ← Matrix.mul_assoc Uᵀ U,hu, Matrix.one_mul, Matrix.trace_mul_comm, hv]
    simp
  let a := x * Real.sqrt ((r:ℝ) / (n * (n:ℝ)))
  have bound : (r:ℝ) ≤ x ^ 2 * r := by
    calc
      (r:ℝ) = ∑ i, ∑ j, (M j i)^2 := by
        rw [← e]
        simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,sq]
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, a ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h j i) 2
      _ = x^2 * r := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,a,mul_pow,
          Real.sq_sqrt (show 0 ≤ (r:ℝ) / (n * (n:ℝ)) by positivity)]
        have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
        field_simp
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hl : (1:ℝ) ≤ x^2 := (mul_le_mul_iff_left₀ hr').mp (by simpa using bound)
  nlinarith

private theorem event {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (u v : Fin r → Fin n → ℝ) (hu : familyOrthonormal n r u) (hv : familyOrthonormal n r v)
    (C μ β : ℝ) :
    signPr (fun b : Signs r =>
      ∃ x : ℝ, 0 ≤ x ∧ x ≤ C * μ * Real.sqrt ((β+2) * Real.log n) ∧
        ∀ i j, |signedEntry (mat u) (mat v) b i j| ≤ x * Real.sqrt ((r:ℝ) / (n*(n:ℝ)))) =
    (Nat.card {b : Fin r → Bool // satisfiesA1WithBound n r u v C β μ b} : ℝ) / (2:ℝ)^r := by
  classical
  have pr : signPr (satisfiesA1WithBound n r u v C β μ) =
      (Nat.card {b : Fin r → Bool // satisfiesA1WithBound n r u v C β μ b} : ℝ) / (2:ℝ)^r := by
    simp [signPr,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole]
  rw [← pr]
  apply congrArg signPr
  funext b
  apply propext
  constructor
  · rintro ⟨x,hx,hC,h⟩
    refine ⟨x,⟨?_,h⟩,hC⟩
    apply lower hn hr _ _ (signsFrame u hu b) ((ortho v).mp hv) x hx
    intro i j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply,mat,Matrix.of_apply,signValue,
      flipVal,signedEntry] using h i j
  · rintro ⟨x,⟨hx,h⟩,hC⟩
    exact ⟨x,zero_le_one.trans hx,hC,h⟩

theorem solution : Audit.A10219.claim_3 ↔ Audit.A10219s3.claim_1 := by
  constructor
  · rintro ⟨c,C,hc,hC,h⟩
    refine ⟨c,C,hc,hC,?_⟩
    intro β hβ n r hn hr μ hμ u v hu hv bu bv
    have fu := (ortho u).mp hu
    have fv := (ortho v).mp hv
    rw [← event hn hr u v hu hv]
    exact h n r (mat u) (mat v) μ β hr (size _ fu) fu fv hμ
      ((bounds u μ hμ).mp bu) ((bounds v μ hμ).mp bv) hβ
  · rintro ⟨c,C,hc,hC,h⟩
    refine ⟨c,C,hc,hC,?_⟩
    intro n r U V μ β hr hnr hu hv hμ bu bv hβ
    let u := fun k i => U i k
    let v := fun k i => V i k
    have hn := hr.trans_le hnr
    have fu := (ortho u).mpr hu
    have fv := (ortho v).mpr hv
    have a := h β hβ n r hn hr μ hμ u v fu fv ((bounds u μ hμ).mpr bu) ((bounds v μ hμ).mpr bv)
    rw [← event hn hr u v fu fv] at a
    exact a

end Sub.S10219s3
