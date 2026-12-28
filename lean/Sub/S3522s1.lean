import Mathlib
import Audit.A3522
import Audit.A3522s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3522s1

open Audit.A3522 Audit.A3522s1 Filter
open scoped Classical

private theorem size {α : ℝ} (ha : 0 < α) (small : α < 1) (d n : ℕ) :
    HasEquiangularLines d α n ↔ ∃ S : Finset (Fin d → ℝ), claimEquiangular α S ∧ S.card = n := by
  constructor
  · rintro ⟨v,h,p⟩
    have inj : Function.Injective v := by
      intro i j e
      by_contra ne
      have bad := p i j ne
      rw [e,h,abs_one] at bad
      exact small.ne bad.symm
    let f : Fin n ↪ (Fin d → ℝ) := ⟨v,inj⟩
    refine ⟨Finset.univ.map f,⟨?_,?_⟩,by simp⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact h i
    · intro x hx y hy ne
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hy
      exact (abs_eq ha.le).mp (p i j (fun h => ne (congrArg f h)))
  · rintro ⟨S,⟨h,p⟩,rfl⟩
    let f := (Fintype.equivFinOfCardEq (show Fintype.card ↥S = S.card by simp)).symm
    refine ⟨fun i => (f i).val,fun i => h _ (f i).property,?_⟩
    intro i j ne
    exact (abs_eq ha.le).mpr (p _ (f i).property _ (f j).property
      (fun he => ne (f.injective (Subtype.ext he))))

private theorem num {α : ℝ} (ha : 0 < α) (small : α < 1) (d) :
    claimNAlpha α d = maxEquiangular d α := by
  have sup : sSup {r : ℝ | ∃ S : Finset (Fin d → ℝ), claimEquiangular α S ∧ r = (S.card:ℝ)} =
      (maxEquiangular d α:ℝ) := by
    apply IsGreatest.csSup_eq
    constructor
    · obtain ⟨S,hS,card⟩ := (size ha small d _).mp (hasEquiangularLines_maxEquiangular ha small)
      exact ⟨S,hS,by rw [card]⟩
    · rintro _ ⟨S,hS,rfl⟩
      exact Nat.cast_le.mpr (le_maxEquiangular ha small ((size ha small d _).mpr ⟨S,hS,rfl⟩))
  unfold claimNAlpha
  rw [sup]
  simp

private theorem spec {k : ℕ} (G : SimpleGraph (Fin k)) (μ : ℝ) :
    (∃ v, claimAdjEigenvector G μ v) ↔ ∃ i, (adjMatrix_isHermitian G).eigenvalues i = μ := by
  have id (v : Fin k → ℝ) : claimAdjMul G v = (G.adjMatrix ℝ).mulVec v := by
    ext i
    simp [claimAdjMul,SimpleGraph.adjMatrix,Matrix.mulVec,dotProduct,ite_mul]
  change _ ↔ μ ∈ Set.range (adjMatrix_isHermitian G).eigenvalues
  rw [← (adjMatrix_isHermitian G).spectrum_real_eq_range_eigenvalues,
    ← Matrix.spectrum_toLin',← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · rintro ⟨v,ne,e⟩
    rw [id] at e
    exact Module.End.hasEigenvalue_of_hasEigenvector (x:=v) ⟨Module.End.mem_eigenspace_iff.mpr e,ne⟩
  · intro h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    exact ⟨v,hv.2,by rw [id];exact hv.apply_eq_smul⟩

private theorem eqRad {k : ℕ} {lam : ℝ} (pos : 0 < lam) (G : SimpleGraph (Fin k)) :
    claimGraphSpectralRadius G lam ↔ graphSpectralRadius G = lam := by
  have top (hk : 0 < Fintype.card (Fin k)) :
      ∃ i, (adjMatrix_isHermitian G).eigenvalues i = graphSpectralRadius G := by
    let f : Fin (Fintype.card (Fin k)) ≃ Fin k := Fintype.equivOfCardEq (Fintype.card_fin _)
    let i : Fin (Fintype.card (Fin k)) := ⟨0,hk⟩
    refine ⟨f i,?_⟩
    change (adjMatrix_isHermitian G).eigenvalues₀ (f.symm (f i)) = _
    rw [f.symm_apply_apply,graphSpectralRadius,dif_pos hk]
    rfl
  constructor
  · rintro ⟨eig,bound⟩
    obtain ⟨i,hi⟩ := (spec G lam).mp eig
    obtain ⟨v,hv⟩ := (spec G _).mpr (top (Fintype.card_pos_iff.mpr ⟨i⟩))
    exact le_antisymm ((le_abs_self _).trans (bound _ v hv)) (hi ▸ graph_eig_le_spectralRadius G i)
  · intro h
    have hk : 0 < Fintype.card (Fin k) := by
      by_contra no
      rw [graphSpectralRadius,dif_neg no] at h
      exact pos.ne h
    refine ⟨(spec G lam).mpr (h ▸ top hk),?_⟩
    intro μ v hv
    obtain ⟨i,rfl⟩ := (spec G μ).mp ⟨v,hv⟩
    exact (graph_abs_eig_le_spectralRadius G i).trans_eq h

private theorem eqOrder {lam : ℝ} (pos : 0 < lam) :
    claimSpectralRadiusOrder lam = spectralRadiusOrder lam := by
  unfold claimSpectralRadiusOrder spectralRadiusOrder
  simp only [HasGraphWithSpectralRadius,eqRad pos]
  rfl

private theorem floorEq {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    (⌊(k:ℝ) * ((d:ℝ)-1) / ((k:ℝ)-1)⌋ : ℤ) = ((k * (d - 1) / (k - 1) : ℕ) : ℤ) := by
  have one : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have two : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have pos : 0 ≤ (k:ℝ) * ((d:ℝ)-1) / ((k:ℝ)-1) :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr one)) (by linarith)
  rw [← Int.natCast_floor_eq_floor pos]
  have h := Nat.floor_div_eq_div (K:=ℝ) (k * (d - 1)) (k - 1)
  rw [Nat.cast_mul,Nat.cast_sub hd,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one] at h
  rw [h]

theorem solution : Audit.A3522.claim_1 ↔ Audit.A3522s1.claim_1 := by
  constructor
  · intro h α ha small
    let lam := (1-α)/(2*α)
    have pos : 0 < lam := div_pos (sub_pos.mpr small) (by positivity)
    obtain ⟨finite,inf⟩ := h α ha small
    dsimp only
    rw [eqOrder pos]
    constructor
    · intro lt
      obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp lt.ne
      obtain ⟨b,hb⟩ := finite k hk.symm
      refine ⟨k,hk.symm,b,?_⟩
      intro d hd
      rw [num ha small,hb d hd,floorEq (spectralRadiusOrder_ge_two pos hk.symm) (by omega)]
    · intro top
      apply Asymptotics.isLittleO_iff.mpr
      intro ε eps
      obtain ⟨b,hb⟩ := inf top ε eps
      refine eventually_atTop.mpr ⟨b,?_⟩
      intro d hd
      simpa only [num ha small,Real.norm_eq_abs,Nat.abs_cast] using hb d hd
  · intro h α ha small lam k
    have pos : 0 < lam := div_pos (sub_pos.mpr small) (by positivity)
    have hh := h α ha small
    dsimp only at hh
    rw [eqOrder pos] at hh
    constructor
    · intro n hn
      have lt : k < ⊤ := hn.symm ▸ ENat.coe_lt_top n
      obtain ⟨m,hm,b,hb⟩ := hh.1 lt
      have same : m = n := Nat.cast_injective (R:=ℕ∞) (hm.symm.trans hn)
      subst m
      refine ⟨b,?_⟩
      intro d hd
      have e := hb d hd
      rw [num ha small,floorEq (spectralRadiusOrder_ge_two pos hn) (by omega)] at e
      exact_mod_cast e
    · intro top ε eps
      obtain ⟨b,hb⟩ := eventually_atTop.mp (Asymptotics.isLittleO_iff.mp (hh.2 top) eps)
      exact ⟨b,fun d hd => by simpa only [num ha small,Real.norm_eq_abs,Nat.abs_cast] using hb d hd⟩

end Sub.S3522s1
