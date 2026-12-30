import Mathlib
import Audit.A10232
import Audit.A10232s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s4

open Audit.A10232 Audit.A10232s4 Finset Matrix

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



private theorem col_norms {n p : ℕ} (X : Mat n p) :
    (∀ j, l2Norm (fun i => X i j) = 1) ↔ unitCols X := by
  simp only [unitCols,l2Norm,e2sum,Real.sqrt_eq_one]
  rfl

private theorem l2_eq {p : ℕ} (v : V p) : l2Norm v = len v :=
  congrArg Real.sqrt (e2sum v).symm

private theorem sq_len {p : ℕ} (v : V p) : l2Norm v ^ 2 = e2 v := by
  rw [l2_eq, len, Real.sq_sqrt (e2nn _)]

private theorem cut_id {p : ℕ} {v : V p} {T : Idx p} (hv : onSet v T) : restrictVec T v = v := by
  funext i
  by_cases h : i ∈ T
  · simp [restrictVec,h]
  · simp [restrictVec,h,hv i h]

private theorem single_norm {p : ℕ} (j : Fin p) :
    l2Norm (restrictVec {j} (fun _ => 1)) = 1 := by
  simp [l2Norm,restrictVec]

private theorem rconst {n p : ℕ} (X : Mat n p) (k : ℕ) (hp : 0 < p) (hk : 0 < k) :
    delta X k (restrictedIsometryConst X k) := by
  suffices restrictedIsometryConst X k = sInf {d | rip X k d} by
    rw [this]
    exact rip_attained X k
  unfold restrictedIsometryConst
  apply congrArg sInf
  ext d
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · let i : Fin p := ⟨0,hp⟩
      have ht := h {i} (by rw [card_singleton]; omega) (fun _ => 1)
      have e := ht.1.trans ht.2
      rw [single_norm] at e
      linarith
    · rintro v ⟨T,ht,hv⟩
      have e := h T ht v
      simp only [cut_id hv,sq_len] at e
      exact e
  · rintro ⟨_,h⟩ T ht c
    simp only [sq_len]
    exact h (cut c T) ⟨T,ht,on_cut c T⟩

private theorem oconst {n p : ℕ} (X : Mat n p) (s t : ℕ) (hp : 2 ≤ p) (hs : 0 < s) (ht : 0 < t) :
    theta X s t (restrictedOrthogonalityConst X s t) := by
  suffices restrictedOrthogonalityConst X s t = sInf {q | ro X s t q} by
    rw [this]
    exact ro_attained X s t
  unfold restrictedOrthogonalityConst
  apply congrArg sInf
  ext q
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · let i : Fin p := ⟨0,by omega⟩
      let j : Fin p := ⟨1,by omega⟩
      have hne : i ≠ j := by intro he; have := congrArg Fin.val he; simp [i,j] at this
      have w := h {i} {j} (by simp [hne]) (by rw [card_singleton]; omega) (by rw [card_singleton]; omega)
        (fun _ => 1) (fun _ => 1)
      simpa only [single_norm, mul_one] using (abs_nonneg _).trans w
    · intro T U ht hu htu x y hx hy
      have w := h T U htu ht hu x y
      simp only [cut_id hx,cut_id hy,l2_eq] at w
      exact w
  · rintro ⟨_,h⟩ T U htu ht hu c d
    simp only [l2_eq]
    exact h T U ht hu htu (cut c T) (cut d U) (on_cut c T) (on_cut d U)

private theorem top_equiv {p : ℕ} (h : V p) (T U : Idx p) (S : ℕ) :
    topOutside h T U S ↔ U ⊆ univ \ T ∧ U.card = S ∧
      ∀ i ∈ U, ∀ j ∈ (univ \ T) \ U, |h j| ≤ |h i| := by
  simp only [topOutside,Finset.subset_iff,Finset.disjoint_left,mem_sdiff,mem_univ,
    true_and,mem_union,not_or]
  grind

theorem solution : Audit.A10232.claim_4 ↔ Audit.A10232s4.claim_1 := by
  constructor
  · intro e n p hn hp X hu S hs hsp T hT d q hd h U hU hc htop
    have hw : design X S d q := ⟨hn,hs,hsp,(col_norms X).mp hu,
      rconst X (2*S) hp (by omega), oconst X S (2*S) (by omega) hs (by omega)⟩
    have a := e X S d q T U h hw hd hT ((top_equiv h T U S).mpr ⟨hU,hc,htop⟩)
    rw [sq_len, sq_len, l2_eq, l2_eq, ← Real.sqrt_eq_rpow, one_div, inv_mul_eq_div]
    exact a
  · intro e n p X S d q T U h hw hd hT htop
    obtain ⟨hn,hs,hsp,hu,hd',hq'⟩ := hw
    have hp : 0 < p := by omega
    obtain ⟨hU,hc,hg⟩ := (top_equiv h T U S).mp htop
    have h₁ := (rconst X (2*S) hp (by omega)).unique hd'
    have h₂ := (oconst X S (2*S) (by omega) hs (by omega)).unique hq'
    have a := e n p hn hp X ((col_norms X).mpr hu) S hs hsp T hT
    dsimp only at a
    rw [h₁,h₂] at a
    have w := a hd h U hU hc hg
    rw [sq_len,sq_len,l2_eq,l2_eq,← Real.sqrt_eq_rpow,one_div,inv_mul_eq_div] at w
    exact w

end Sub.S10232s4
