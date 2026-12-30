import Mathlib
import Audit.A10232
import Audit.A10232s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s10

open Audit.A10232 Audit.A10232s10 Finset Matrix

private def subTest {n p : ℕ} (X : Mat n p) (d : ℝ) : Prop :=
  ∀ T : Finset (Fin p), T.card ≤ 1 → ∀ (c : ↥T → ℝ),
    (1-d)*l2NormSq c ≤ l2NormSq ((submatrixCols X T).mulVec c) ∧
    l2NormSq ((submatrixCols X T).mulVec c) ≤ (1+d)*l2NormSq c

private def vecTest {n p : ℕ} (X : Mat n p) (d : ℝ) : Prop :=
  ∀ v : V p, sparse v 1 →
    (1-d)*e2 v ≤ e2 (X.mulVec v) ∧ e2 (X.mulVec v) ≤ (1+d)*e2 v

private theorem norm_eq {p : ℕ} (v : V p) : l2NormSq v = e2 v := by
  simp only [l2NormSq,e2,dotProduct,sq]

private theorem restrict_vec {n p : ℕ} {v : V p} (X : Mat n p) {T : Finset (Fin p)}
    (h : onSet v T) {c : ↥T → ℝ} (hc : ∀ i, c i = v i.val) :
    l2NormSq c = e2 v ∧ l2NormSq ((submatrixCols X T).mulVec c) = e2 (X.mulVec v) := by
  constructor
  · calc
      l2NormSq c = ∑ i : ↥T, (v i.val)^2 := Finset.sum_congr rfl fun i _ => by rw [hc]
      _ = ∑ i ∈ T, (v i)^2 := Finset.sum_finset_coe (fun i => (v i)^2) T
      _ = ∑ i, (v i)^2 := Finset.sum_subset (subset_univ _) fun i _ hi => by simp [h i hi]
      _ = e2 v := norm_eq v
  · have he : (submatrixCols X T).mulVec c = X.mulVec v := by
      funext i
      calc
        (submatrixCols X T).mulVec c i = ∑ j : ↥T, X i j.val * v j.val :=
          Finset.sum_congr rfl fun j _ => by rw [hc]; rfl
        _ = ∑ j ∈ T, X i j * v j := Finset.sum_finset_coe (fun j => X i j * v j) T
        _ = ∑ j, X i j * v j := Finset.sum_subset (subset_univ _) fun j _ hj => by simp [h j hj]
        _ = X.mulVec v i := rfl
    rw [he,norm_eq]

private theorem sub_vec {n p : ℕ} (X : Mat n p) (d : ℝ) :
    subTest X d ↔ vecTest X d := by
  constructor
  · rintro h v ⟨T,ht,hv⟩
    let c := fun i : ↥T => v i.val
    obtain ⟨e1,e2'⟩ := restrict_vec X hv (c:=c) (fun _ => rfl)
    rw [←e1,←e2']
    exact h _ ht c
  · intro h T ht c
    let v : V p := fun i => if hi : i ∈ T then c ⟨i,hi⟩ else 0
    have hv : onSet v T := fun i hi => by simp [v,hi]
    have hc : ∀ i, c i = v i.val := fun i => by simp [v,i.property]
    obtain ⟨e1,e2'⟩ := restrict_vec X hv hc
    rw [e1,e2']
    exact h v ⟨T,ht,hv⟩

private theorem col_iff {n p : ℕ} (X : Mat n p) (d : ℝ) :
    vecTest X d ↔ ∀ i, |e2 (X.col i) - 1| ≤ d := by
  constructor
  · intro h i
    have hs : sparse (Pi.single i 1 : V p) 1 :=
      ⟨{i},by simp,fun j hj => Pi.single_eq_of_ne (by simpa using hj) _⟩
    have w := h _ hs
    have he : e2 (Pi.single i 1 : V p) = 1 := by simp [e2]
    rw [he,mulVec_single] at w
    simp only [MulOpposite.op_one,one_smul,mul_one] at w
    exact abs_le.mpr ⟨by linarith [w.1], by linarith [w.2]⟩
  · rintro h v ⟨T,ht,hv⟩
    rcases (Nat.eq_zero_or_pos T.card) with hz|hp
    · have he : v = 0 := by
        rw [Finset.card_eq_zero.mp hz] at hv
        exact funext fun i => hv i (notMem_empty _)
      simp [he,e2]
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show T.card = 1 by omega)
    have he : v = Pi.single i (v i) := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · rw [hv j (by simpa using hj),Pi.single_eq_of_ne hj]
    have hv2 : e2 v = (v i)^2 := by
      have w : e2 (Pi.single i (v i) : V p) = (v i)^2 := by simp [e2,sq]
      exact (congrArg e2 he).trans w
    have hm : X.mulVec v = (v i) • X.col i := by
      rw [congrArg X.mulVec he,mulVec_single]
      ext j
      exact mul_comm _ _
    have eq : e2 (X.mulVec v) = e2 (X.col i) * (v i)^2 := by
      rw [hm]
      simp only [e2,dotProduct_smul,smul_dotProduct,smul_eq_mul]
      ring
    rw [hv2,eq]
    obtain ⟨a,b⟩ := abs_le.mp (h i)
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _),
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)⟩

private theorem const_ok {n p : ℕ} (X : Mat n p) (hp : 0 < p) :
    delta X 1 (restrictedIsometryConst X 1) := by
  let i0 : Fin p := ⟨0,hp⟩
  let f : Fin p → ℝ := fun i => |e2 (X.col i) - 1|
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ f ⟨i0,mem_univ i0⟩
  have vc : vecTest X (f j) := (col_iff X _).mpr fun i => hj i (mem_univ i)
  have l : IsLeast {a | subTest X a} (f j) :=
    ⟨(sub_vec X _).mpr vc, fun _ h => (col_iff X _).mp ((sub_vec X _).mp h) j⟩
  have e : restrictedIsometryConst X 1 = f j := l.csInf_eq
  rw [e]
  exact ⟨⟨abs_nonneg _,vc⟩,fun _ h => (col_iff X _).mp h.2 j⟩

private theorem len_eq {n p : ℕ} (X : Mat n p) (i : Fin p) :
    l2Norm (Audit.A10232s10.col X i) = len (X.col i) :=
  congrArg Real.sqrt (norm_eq (X.col i))

theorem solution : Audit.A10232.claim_10 ↔ Audit.A10232s10.claim_1 := by
  constructor
  · intro h n p hn hp X
    have hx := const_ok X hp
    constructor
    · intro i
      rw [len_eq]
      exact (h X _ 1 0 0 hn hp one_pos le_rfl hx (by simp)).2 i
    · intro y b lam σ hl hs r hr
      simp only [len_eq] at hr
      exact (h X _ lam σ r hn hp hl hs hx hr).1
  · intro h n p X d lam σ r hn hp hl hs hd hr
    have e := hd.unique (const_ok X hp)
    subst d
    obtain ⟨a,b⟩ := h n p hn hp X
    simp only [len_eq] at a b
    refine ⟨?_,a⟩
    simpa [cap] using b r 0 lam σ hl hs (by simpa using hr)

end Sub.S10232s10
