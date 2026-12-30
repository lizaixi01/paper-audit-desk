import Mathlib
import Audit.A10232
import Audit.A10232s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s9

open Audit.A10232 Audit.A10232s9 Finset Matrix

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

private theorem ro_attained {n p : ℕ} (X : Mat n p) (s t : ℕ) :
    theta X s t (sInf {q | ro X s t q}) := by
  have hc : IsClosed {q | ro X s t q} := by
    simp only [ro,Set.setOf_and,Set.setOf_forall]
    refine IsClosed.inter (isClosed_le continuous_const continuous_id) ?_
    repeat' (apply isClosed_iInter; intro)
    exact isClosed_le continuous_const (by fun_prop)
  obtain ⟨d,hd⟩ := bounded_energy X (s+t)
  exact hc.isLeast_csInf ⟨d,restrictedPolar hd⟩ ⟨0,fun _ h => h.1⟩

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

private theorem rconst {n p : ℕ} (X : Mat n p) (k : ℕ) :
    delta X k (restrictedIsometryConstant X k) := by
  suffices restrictedIsometryConstant X k = sInf {d | rip X k d} by
    rw [this]
    exact rip_attained X k
  unfold restrictedIsometryConstant
  apply congrArg sInf
  ext d
  have eq (w : V n) : l2NormSq w = e2 w := (e2sum _).symm
  constructor
  · rintro ⟨h,g⟩
    refine ⟨h,?_⟩
    rintro v ⟨T,ht,hv⟩
    let c := fun i : ↥T => v i.val
    have hw := g T ht c
    obtain ⟨a,b⟩ := restrict_col X hv (c:=c) (fun _ => rfl)
    rwa [a,b,eq] at hw
  · rintro ⟨h,g⟩
    refine ⟨h,fun T ht c => ?_⟩
    obtain ⟨v,hv,a,b⟩ := extend_col X c
    rw [a,b,eq]
    exact g v ⟨T,ht,hv⟩

private theorem oconst {n p : ℕ} (X : Mat n p) (s t : ℕ) :
    theta X s t (restrictedOrthogonalityConstant X s t) := by
  suffices restrictedOrthogonalityConstant X s t = sInf {q | ro X s t q} by
    rw [this]
    exact ro_attained X s t
  unfold restrictedOrthogonalityConstant
  apply congrArg sInf
  ext q
  constructor
  · rintro ⟨h,g⟩
    refine ⟨h,fun T U ht hu htu x y hx hy => ?_⟩
    let c := fun i : ↥T => x i.val
    let d := fun i : ↥U => y i.val
    have hw := g T U htu ht hu c d
    obtain ⟨a,b⟩ := restrict_col X hx (c:=c) (fun _ => rfl)
    obtain ⟨e,f⟩ := restrict_col X hy (c:=d) (fun _ => rfl)
    unfold l2Norm at hw
    rw [a,b,e,f] at hw
    exact hw
  · rintro ⟨h,g⟩
    refine ⟨h,fun T U htu ht hu c d => ?_⟩
    obtain ⟨x,hx,a,b⟩ := extend_col X c
    obtain ⟨y,hy,e,f⟩ := extend_col X d
    unfold l2Norm
    rw [a,b,e,f]
    exact g T U ht hu htu x y hx hy

theorem solution : Audit.A10232.claim_9 ↔ Audit.A10232s9.claim_1 := by
  constructor
  · intro h n p X s t st cap
    by_cases hs : 0 < s
    · exact h X s t _ _ _ hs st cap (rconst _ _) (rconst _ _) (oconst _ _ _)
    obtain rfl : s = 0 := by omega
    have h0 : ro X 0 t 0 := by
      refine ⟨le_rfl,fun T _ ht _ _ x _ hx _ => ?_⟩
      have hz : x = 0 := by
        rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)] at hx
        exact funext fun i => hx i (notMem_empty _)
      simp [hz]
    have eq := (oconst X 0 t).unique (show theta X 0 t 0 from ⟨h0,fun _ h' => h'.1⟩)
    rw [eq,zero_add,sub_self]
    exact ⟨le_rfl,(rconst X t).1.1⟩
  · intro h n p X s t d a q _ st cap hd ha hq
    rw [hd.unique (rconst _ _),ha.unique (rconst _ _),hq.unique (oconst _ _ _)]
    exact h n p X s t st cap

end Sub.S10232s9
