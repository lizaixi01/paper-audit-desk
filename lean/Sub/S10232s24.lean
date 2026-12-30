import Mathlib
import Audit.A10232
import Audit.A10232s24

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s24

open Audit.A10232 Audit.A10232s24 Finset Matrix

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
    simp only [rip,Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter (isClosed_le continuous_const continuous_id)
      (isClosed_iInter fun v => isClosed_iInter fun _ => IsClosed.inter ?_ ?_)
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le continuous_const (by fun_prop)
  exact hc.isLeast_csInf (bounded_energy X k) ⟨0,fun _ h => h.1⟩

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
    unitNormColumns X ↔ unitCols X := by
  simp only [unitNormColumns,unitCols,l2NormSq,e2sum,Real.sqrt_eq_one]
  rfl

private theorem rconst {n p : ℕ} (X : Mat n p) (k : ℕ) (hp : 0 < p) (hk : 0 < k) :
    delta X k (ric X k) := by
  suffices ric X k = sInf {d | rip X k d} by
    rw [this]
    exact rip_attained X k
  unfold ric
  apply congrArg sInf
  ext d
  have eq (w : V n) : l2NormSq w = e2 w := (e2sum _).symm
  constructor
  · intro g
    refine ⟨?_,?_⟩
    · let i : Fin p := ⟨0,hp⟩
      have ht := g {i} (by rw [card_singleton]; omega) (fun _ => 1)
      have he := ht.1.trans ht.2
      have h1 : l2NormSq (fun _ : ↥({i} : Finset (Fin p)) => (1:ℝ)) = 1 := by
        simp [l2NormSq]
      rw [h1] at he
      linarith
    · rintro v ⟨T,ht,hv⟩
      let c := fun i : ↥T => v i.val
      have hw := g T ht c
      obtain ⟨a,b⟩ := restrict_col X hv (c:=c) (fun _ => rfl)
      simp only [a,b,eq] at hw
      exact hw
  · rintro ⟨_,g⟩ T ht c
    obtain ⟨v,hv,a,b⟩ := extend_col X c
    simp only [a,b,eq]
    exact g v ⟨T,ht,hv⟩


private def duplicate {n p : ℕ} (X : Mat n p) : Mat (n+n) (p+p) :=
  Matrix.of (Fin.append (fun i => Fin.append (X i) (fun _ : Fin p => (0:ℝ)))
    (fun i => Fin.append (fun _ : Fin p => (0:ℝ)) (X i)))

private theorem duplicate_unit {n p : ℕ} {X : Mat n p} (h : unitCols X) :
    unitCols (duplicate X) := by
  intro j
  refine Fin.addCases (m:=p) (n:=p) (fun i => ?_) (fun i => ?_) j
  · rw [e2sum, Fin.sum_univ_add, ← h i, e2sum]
    simp only [Matrix.col,Matrix.transpose_apply,duplicate,Matrix.of_apply,Fin.append_left,Fin.append_right,
      zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero,add_zero]
  · rw [e2sum, Fin.sum_univ_add, ← h i, e2sum]
    simp only [Matrix.col,Matrix.transpose_apply,duplicate,Matrix.of_apply,Fin.append_left,Fin.append_right,
      zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero,zero_add]

private theorem duplicate_mul {n p : ℕ} (X : Mat n p) (x : V (p+p)) :
    duplicate X *ᵥ x = Fin.append (X *ᵥ fun j => x (Fin.castAdd p j))
      (X *ᵥ fun j => x (Fin.natAdd p j)) := by
  funext i
  refine Fin.addCases (m:=n) (n:=n) (fun a => ?_) (fun a => ?_) i
  · simp only [Matrix.mulVec,dotProduct,duplicate,Matrix.of_apply,Fin.append_left]
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,zero_mul,sum_const_zero,add_zero]
  · simp only [Matrix.mulVec,dotProduct,duplicate,Matrix.of_apply,Fin.append_right]
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,zero_mul,sum_const_zero,zero_add]

private theorem sparse_on_coords {m k S : ℕ} {x : V m} (h : sparse x S)
    (f : Fin k → Fin m) (hf : Function.Injective f) : sparse (fun j => x (f j)) S := by
  obtain ⟨T,hT,hx⟩ := h
  let U := univ.filter fun j => f j ∈ T
  refine ⟨U,le_trans ?_ hT, ?_⟩
  · exact card_le_card_of_injOn f (fun j hj => (mem_filter.mp hj).2) hf.injOn
  · intro j hj
    exact hx (f j) (fun h => hj (mem_filter.mpr ⟨mem_univ _, h⟩))

private theorem duplicate_identifiable {n p S : ℕ} {X : Mat n p} (h : identifiable X S) :
    identifiable (duplicate X) S := by
  intro x y hx hy he
  rw [duplicate_mul,duplicate_mul] at he
  have a := h _ _ (sparse_on_coords hx _ (Fin.castAdd_injective p p))
    (sparse_on_coords hy _ (Fin.castAdd_injective p p)) (by
      funext i
      simpa only [Fin.append_left] using congrFun he (Fin.castAdd n i))
  have b := h _ _ (sparse_on_coords hx _ (Fin.natAdd_injective p p))
    (sparse_on_coords hy _ (Fin.natAdd_injective p p)) (by
      funext i
      simpa only [Fin.append_right] using congrFun he (Fin.natAdd n i))
  funext j
  exact Fin.addCases (fun i => congrFun a i) (fun i => congrFun b i) j

private theorem half_energy {p : ℕ} (x : V p) :
    e2 (Fin.append x (fun _ : Fin p => (0:ℝ))) = e2 x := by
  rw [e2sum,Fin.sum_univ_add,e2sum]
  simp only [Fin.append_left,Fin.append_right,zero_pow (by decide : (2:ℕ) ≠ 0),
    sum_const_zero,add_zero]

private theorem restrict_rip {n p k : ℕ} {X : Mat n p} {d : ℝ} (hd : rip (duplicate X) k d) :
    rip X k d := by
  refine ⟨hd.1,?_⟩
  rintro v ⟨T,ht,hv⟩
  let w : V (p+p) := Fin.append v (fun _ => 0)
  have hw : sparse w k := by
    refine ⟨T.image (Fin.castAdd p),le_trans card_image_le ht,?_⟩
    intro j
    refine Fin.addCases (m:=p) (n:=p) (fun i => ?_) (fun i => ?_) j
    · intro hi
      rw [show w (Fin.castAdd p i) = v i from Fin.append_left _ _ _]
      exact hv i (fun h => hi (mem_image_of_mem _ h))
    · intro _
      exact Fin.append_right _ _ _
  have hm : duplicate X *ᵥ w = Fin.append (X *ᵥ v) (fun _ : Fin n => (0:ℝ)) := by
    rw [duplicate_mul]
    simp only [w,Fin.append_left,Fin.append_right]
    change Fin.append (X *ᵥ v) (X *ᵥ (0 : V p)) = Fin.append (X *ᵥ v) (0 : V n)
    rw [Matrix.mulVec_zero]
  have hi := hd.2 w hw
  rw [hm,half_energy (X *ᵥ v),show e2 w = e2 v from half_energy v] at hi
  exact hi

theorem solution : Audit.A10232.claim_24 ↔ Audit.A10232s24.claim_1 := by
  constructor
  · intro h n p S hn hp hs hk X hu hi
    by_cases hwide : 3*S ≤ p
    · obtain ⟨d,hd,hd1⟩ := h X S hn hs hwide ((col_norms X).mp hu) hi
      rw [(rconst X (2*S) hp (by omega)).unique hd]
      exact hd1
    obtain ⟨d,hd,hd1⟩ := h (duplicate X) S (by omega) hs (by omega)
      (duplicate_unit ((col_norms X).mp hu)) (duplicate_identifiable hi)
    exact lt_of_le_of_lt ((rconst X (2*S) hp (by omega)).2 (restrict_rip hd.1)) hd1
  · intro h n p X S hn hs hsp hu hi
    have hp : 0 < p := by omega
    exact ⟨_,rconst X (2*S) hp (by omega),h n p S hn hp hs (by omega) X ((col_norms X).mpr hu) hi⟩

end Sub.S10232s24
