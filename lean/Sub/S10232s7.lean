import Mathlib
import Audit.A10232
import Audit.A10232s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s7

open Audit.A10232 Audit.A10232s7 Finset Matrix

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

private theorem ro_attained {n p : ℕ} (X : Mat n p) (s t : ℕ) :
    theta X s t (sInf {q | ro X s t q}) := by
  have hc : IsClosed {q | ro X s t q} := by
    simp only [ro,Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter (isClosed_le continuous_const continuous_id) ?_
    repeat' (apply isClosed_iInter; intro)
    exact isClosed_le continuous_const (by fun_prop)
  obtain ⟨d,hd⟩ := bounded_energy X (s+t)
  exact hc.isLeast_csInf ⟨d,restrictedPolar hd⟩ ⟨0,fun _ h => h.1⟩

private def l2NormSq {ι : Type} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i, (v i)^2

private theorem l2_squared {ι : Type} [Fintype ι] (v : ι → ℝ) :
    l2Norm v ^ 2 = l2NormSq v := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

private theorem restrict_col {n p : ℕ} (X : Mat n p) {v : V p} {T : Finset (Fin p)}
    (h : onSet v T) {c : ↥T → ℝ} (hc : ∀ i, c i = v i.val) :
    l2NormSq c = e2 v ∧ submatVec X T c = X.mulVec v := by
  constructor
  · calc
      l2NormSq c = ∑ i : ↥T, (v i.val)^2 := Finset.sum_congr rfl fun i _ => by rw [hc]
      _ = ∑ i ∈ T, (v i)^2 := Finset.sum_finset_coe (fun i => (v i)^2) T
      _ = ∑ i, (v i)^2 := Finset.sum_subset (subset_univ _) fun i _ hi => by simp [h i hi]
      _ = e2 v := (e2sum v).symm
  · funext i
    calc
      submatVec X T c i = ∑ j : ↥T, X i j.val * v j.val :=
        Finset.sum_congr rfl fun j _ => by rw [hc]
      _ = ∑ j ∈ T, X i j * v j := Finset.sum_finset_coe (fun j => X i j * v j) T
      _ = ∑ j, X i j * v j := Finset.sum_subset (subset_univ _) fun j _ hj => by simp [h j hj]
      _ = X.mulVec v i := rfl

private theorem extend_col {n p : ℕ} (X : Mat n p) {T : Finset (Fin p)} (c : ↥T → ℝ) :
    ∃ v, onSet v T ∧ l2NormSq c = e2 v ∧ submatVec X T c = X.mulVec v := by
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
    delta X k (deltaRIC X k) := by
  suffices deltaRIC X k = sInf {d | rip X k d} by
    rw [this]
    exact rip_attained X k
  unfold deltaRIC isRICSet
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


private theorem oconst {n p : ℕ} (X : Mat n p) (s t : ℕ) (hp : 2 ≤ p) (hs : 0 < s) (ht : 0 < t) :
    theta X s t (thetaROC X s t) := by
  suffices thetaROC X s t = sInf {q | ro X s t q} by
    rw [this]
    exact ro_attained X s t
  unfold thetaROC isROCSet
  apply congrArg sInf
  ext q
  constructor
  · intro g
    refine ⟨?_,?_⟩
    · let i : Fin p := ⟨0,by omega⟩
      let j : Fin p := ⟨1,by omega⟩
      have hne : i ≠ j := by intro he; have := congrArg Fin.val he; simp [i,j] at this
      have w := g {i} {j} (by simp [hne]) (by rw [card_singleton]; omega) (by rw [card_singleton]; omega)
        (fun _ => 1) (fun _ => 1)
      simpa [l2Norm] using (abs_nonneg _).trans w
    · intro T U ht hu htu x y hx hy
      let c := fun i : ↥T => x i.val
      let d := fun i : ↥U => y i.val
      have hw := g T U htu ht hu c d
      obtain ⟨a,b⟩ := restrict_col X hx (c:=c) (fun _ => rfl)
      obtain ⟨e,f⟩ := restrict_col X hy (c:=d) (fun _ => rfl)
      change |dotProd (submatVec X T c) (submatVec X U d)| ≤
        q * Real.sqrt (l2NormSq c) * Real.sqrt (l2NormSq d) at hw
      rw [a,b,e,f] at hw
      exact hw
  · rintro ⟨_,g⟩ T U htu ht hu c d
    obtain ⟨x,hx,a,b⟩ := extend_col X c
    obtain ⟨y,hy,e,f⟩ := extend_col X d
    change |dotProd (submatVec X T c) (submatVec X U d)| ≤
      q * Real.sqrt (l2NormSq c) * Real.sqrt (l2NormSq d)
    rw [a,b,e,f]
    exact g T U ht hu htu x y hx hy

private theorem pairing {n p : ℕ} (X : Mat n p) (v : V p) (j : Fin p) :
    dotProd (matVec X v) (colVec X j) = (Xᵀ *ᵥ X *ᵥ v) j := by
  refine sum_congr rfl fun i _ => ?_
  exact mul_comm _ _

theorem solution : Audit.A10232.claim_7 ↔ Audit.A10232s7.claim_1 := by
  constructor
  · intro e n p S hn hs hsp X hu d q hd T ht c hc
    have hw : design X S d q := ⟨hn,hs,by omega,(col_norms X).mp hu,
      rconst X (2*S) (by omega) (by omega), oconst X S (2*S) (by omega) hs (by omega)⟩
    simp only [pairing,l2_eq]
    exact e X S d q T c hw hd ht hc
  · intro e n p X S d q T c hw hd ht hc
    obtain ⟨hn,hs,hsp,hu,hd',hq'⟩ := hw
    have h₁ := (rconst X (2*S) (by omega) (by omega)).unique hd'
    have h₂ := (oconst X S (2*S) (by omega) hs (by omega)).unique hq'
    have a := e n p S hn hs (by omega) X ((col_norms X).mpr hu)
    dsimp only at a
    rw [h₁,h₂] at a
    have w := a hd T ht c hc
    simp only [pairing,l2_eq] at w
    exact w

end Sub.S10232s7
