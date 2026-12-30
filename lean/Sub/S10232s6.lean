import Mathlib
import Audit.A10232
import Audit.A10232s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s6

open Audit.A10232 Audit.A10232s6 Finset Matrix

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


private theorem cut_mul {n p : ℕ} (X : Mat n p) (c : V p) (T : Idx p) (i : Fin n) :
    (∑ j ∈ T, X i j * c j) = (X *ᵥ cut c T) i := by
  simp [mulVec,dotProduct,cut,apply_ite,←sum_filter]

private theorem cut_e {p : ℕ} (c : V p) (T : Idx p) : (∑ j ∈ T, (c j)^2) = e2 (cut c T) :=
  (e2_cut c T).symm

private theorem cut_id {p : ℕ} {c : V p} {T : Idx p} (hc : onSet c T) : cut c T = c := by
  funext i
  by_cases h : i ∈ T
  · simp [cut,h]
  · simp [cut,h,hc i h]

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
      have ht := h {i} (fun _ => 1) (by rw [card_singleton]; omega)
      have e := ht.1.trans ht.2
      simp only [subL2Sq,sum_singleton,one_pow,mul_one] at e
      linarith
    · rintro v ⟨T,ht,hv⟩
      have h' := h T v ht
      simp only [subMatVec,subL2Sq,cut_mul,cut_e v T,cut_id hv] at h'
      rwa [e2sum (X *ᵥ v)]
  · rintro ⟨_,g⟩ T c ht
    have a := g (cut c T) ⟨T,ht,on_cut c T⟩
    rw [e2sum (X *ᵥ cut c T)] at a
    simpa only [subMatVec,subL2Sq,cut_mul,cut_e c T] using a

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
      have w := h {i} {j} (fun _ => 1) (fun _ => 1)
        (by simp [hne]) (by rw [card_singleton]; omega) (by rw [card_singleton]; omega)
      simpa [subL2Sq] using (abs_nonneg _).trans w
    · intro T U ht hu htu x y hx hy
      have w := h T U x y htu ht hu
      have sub (T : Idx p) (x : V p) : subMatVec X T x = X *ᵥ cut x T := funext (cut_mul X x T)
      simp only [sub, subL2Sq,cut_e,cut_id hx,cut_id hy] at w
      exact w
  · rintro ⟨_,h⟩ T U c d htu ht hu
    have sub (T : Idx p) (x : V p) : subMatVec X T x = X *ᵥ cut x T := funext (cut_mul X x T)
    simp only [sub,subL2Sq,cut_e]
    exact h T U ht hu htu (cut c T) (cut d U) (on_cut c T) (on_cut d U)

private theorem col_norms {n p : ℕ} (X : Mat n p) :
    (∀ j, l2Norm (fun i => X i j) = 1) ↔ unitCols X := by
  simp only [unitCols,l2Norm,e2sum,Real.sqrt_eq_one]
  rfl

private theorem l2_eq {p : ℕ} (v : V p) : l2Norm v = len v :=
  congrArg Real.sqrt (e2sum v).symm


private theorem pairing {n p : ℕ} (X : Mat n p) (v : V p) (j : Fin p) :
    innerProd (matVec X v) (Audit.A10232s6.col X j) = (Xᵀ *ᵥ X *ᵥ v) j := by
  exact sum_congr rfl fun i _ => mul_comm _ _

private theorem restricted_length {p : ℕ} (v : V p) (E : Idx p) :
    (∑ j ∈ E, |v j| ^ 2) ^ ((1:ℝ) / 2) = len (cut v E) := by
  simp only [sq_abs,←Real.sqrt_eq_rpow,cut_e,len]

theorem solution : Audit.A10232.claim_6 ↔ Audit.A10232s6.claim_1 := by
  constructor
  · intro e n p S hn hp hs hsp X hu d q hd T c ht hc
    have hw : design X S d q := ⟨hn,hs,by omega,(col_norms X).mp hu,
      rconst X (2*S) hp (by omega), oconst X S (2*S) (by omega) hs (by omega)⟩
    simp only [pairing,restricted_length,l2_eq,disjoint_comm (a := _) (b := T)]
    exact e X S d q T c hw hd ht hc
  · intro e n p X S d q T c hw hd ht hc
    obtain ⟨hn,hs,hsp,hu,hd',hq'⟩ := hw
    have hp : 0 < p := by omega
    have h₁ := (rconst X (2*S) hp (by omega)).unique hd'
    have h₂ := (oconst X S (2*S) (by omega) hs (by omega)).unique hq'
    have a := e n p S hn hp hs (by omega) X ((col_norms X).mpr hu)
    dsimp only at a
    rw [h₁,h₂] at a
    have w := a hd T c ht hc
    simp only [pairing,restricted_length,l2_eq,disjoint_comm (a := _) (b := T)] at w
    exact w

end Sub.S10232s6
