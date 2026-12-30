import Mathlib
import Audit.A10232
import Audit.A10232s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s5

open Audit.A10232 Audit.A10232s5 Finset Matrix

private theorem bounded_energy {n p : ℕ} (X : Mat n p) (k : ℕ) :
    ∃ d, rip X k d := by
  let D := ∑ i, e2 (X.row i)
  have hd : 0 ≤ D := sum_nonneg fun _ _ => e2nn _
  refine ⟨1+D,by linarith,?_⟩
  intro v _
  constructor
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (e2nn v)) (e2nn _)
  · calc
      _ = ∑ i, ((X *ᵥ v) i)^2 := e2sum _
      _ ≤ ∑ i, e2 (X.row i) * e2 v := by
        apply sum_le_sum
        intro i _
        rw [e2sum,e2sum]
        exact sum_mul_sq_le_sq_mul_sq univ (X.row i) v
      _ = D * e2 v := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (e2nn v)

private theorem rip_attained {n p : ℕ} (X : Mat n p) (k : ℕ) :
    delta X k (sInf {d | rip X k d}) := by
  have hc : IsClosed {d | rip X k d} := by
    simp only [rip,Set.setOf_and,Set.setOf_forall]
    refine IsClosed.inter (isClosed_le continuous_const continuous_id)
      (isClosed_iInter fun v => isClosed_iInter fun _ => IsClosed.inter ?_ ?_)
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le continuous_const (by fun_prop)
  exact hc.isLeast_csInf (bounded_energy X k) ⟨0,fun _ h => h.1⟩

private def l2NormSq {ι : Type} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i, (v i)^2

private theorem l2_squared {ι : Type} [Fintype ι] (v : ι → ℝ) :
    l2Norm v ^ 2 = l2NormSq v := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

private theorem restrict_col {n p : ℕ} (X : Mat n p) {v : V p} {T : Finset (Fin p)}
    (h : onSet v T) {c : ↥T → ℝ} (hc : ∀ i, c i = v i.val) :
    l2NormSq c = e2 v ∧ (submatrixCols X T).mulVec c = X.mulVec v := by
  constructor
  · calc
      l2NormSq c = ∑ i : ↥T, (v i.val)^2 := Finset.sum_congr rfl fun i _ => by rw [hc]
      _ = ∑ i ∈ T, (v i)^2 := Finset.sum_finset_coe (fun i => (v i)^2) T
      _ = ∑ i, (v i)^2 := Finset.sum_subset (subset_univ _) fun i _ hi => by simp [h i hi]
      _ = e2 v := (e2sum v).symm
  · funext i
    calc
      (submatrixCols X T).mulVec c i = ∑ j : ↥T, X i j.val * v j.val :=
        Finset.sum_congr rfl fun j _ => by rw [hc]; rfl
      _ = ∑ j ∈ T, X i j * v j := Finset.sum_finset_coe (fun j => X i j * v j) T
      _ = ∑ j, X i j * v j := Finset.sum_subset (subset_univ _) fun j _ hj => by simp [h j hj]
      _ = X.mulVec v i := rfl

private theorem extend_col {n p : ℕ} (X : Mat n p) {T : Finset (Fin p)} (c : ↥T → ℝ) :
    ∃ v, onSet v T ∧ l2NormSq c = e2 v ∧ (submatrixCols X T).mulVec c = X.mulVec v := by
  let v : V p := fun i => if hi : i ∈ T then c ⟨i,hi⟩ else 0
  have hv : onSet v T := fun i hi => by simp [v,hi]
  exact ⟨v,hv,restrict_col X hv fun i => by simp [v,i.property]⟩

private theorem col_norms {n p : ℕ} (X : Mat n p) :
    (∀ j, l2Norm (fun i => X i j) = 1) ↔ unitCols X := by
  simp only [unitCols,l2Norm,e2sum,Real.sqrt_eq_one]
  rfl

private theorem l2_eq {p : ℕ} (v : V p) : l2Norm v = len v :=
  congrArg Real.sqrt (e2sum v).symm

private theorem rconst {n p : ℕ} (X : Mat n p) (k : ℕ) (hp : 0 < p) (hk : 0 < k) :
    delta X k (restrictedIsometryConst X k) := by
  suffices restrictedIsometryConst X k = sInf {d | rip X k d} by
    rw [this]
    exact rip_attained X k
  unfold restrictedIsometryConst
  apply congrArg sInf
  ext d
  have eq (w : V n) : l2NormSq w = e2 w := (e2sum _).symm
  constructor
  · intro g
    refine ⟨?_,?_⟩
    · let i : Fin p := ⟨0,hp⟩
      have ht := g {i} (by rw [card_singleton]; omega) (fun _ => 1)
      have he := ht.1.trans ht.2
      rw [l2_squared] at he
      have h1 : l2NormSq (fun _ : ↥({i} : Finset (Fin p)) => (1:ℝ)) = 1 := by
        simp [l2NormSq]
      rw [h1] at he
      linarith
    · rintro v ⟨T,ht,hv⟩
      let c := fun i : ↥T => v i.val
      have hw := g T ht c
      obtain ⟨a,b⟩ := restrict_col X hv (c:=c) (fun _ => rfl)
      simp only [l2_squared,a,b,eq] at hw
      exact hw
  · rintro ⟨_,g⟩ T ht c
    obtain ⟨v,hv,a,b⟩ := extend_col X c
    simp only [l2_squared,a,b,eq]
    exact g v ⟨T,ht,hv⟩

private theorem power_inv (S : ℕ) :
    (2 * (S:ℝ)) ^ (-(1/2:ℝ)) = (Real.sqrt (2*S))⁻¹ := by
  rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]

theorem solution : Audit.A10232.claim_5 ↔ Audit.A10232s5.claim_1 := by
  constructor
  · intro h n p S hn hp hs X hu
    intro d b
    have hd : delta X (2*S) d := rconst X _ hp (by omega)
    rw [power_inv, l2_eq, l2_eq]
    by_cases hsp : 2*S ≤ p
    · exact h X S d b hn ((col_norms X).mp hu) hs hsp hd
    · have hb : sparse b (2*S) := by
        refine ⟨univ, ?_, ?_⟩
        · simp; omega
        · intro i hi; simp at hi
      have ha := (hd.1.2 b hb).2
      have hp' := hd.1.1
      calc
        _ ≤ Real.sqrt ((1+d) * e2 b) := Real.sqrt_le_sqrt ha
        _ = Real.sqrt (1+d) * len b := Real.sqrt_mul (by linarith) _
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _))
  · intro h n p X S d b hn hu hs hsp hd
    have hp : 0 < p := by omega
    have eq := (rconst X (2*S) hp (by omega)).unique hd
    have g := h n p S hn hp hs X ((col_norms X).mpr hu) b
    rw [l2_eq, l2_eq, eq, power_inv] at g
    exact g

end Sub.S10232s5
