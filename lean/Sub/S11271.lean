import Audit.A11173
import Audit.A11173s2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11271

open Audit.A11173 Audit.A11173s2 Set InnerProductSpace
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f h : E → ℝ} {df dh : E → E →L[ℝ] ℝ} {L μ : ℝ} {Q : Set E} {X : ℕ → E}

lemma sameRate (hu : μ < L) (D : ℝ) (k : ℕ) : pgRate L μ D k = bound32 L μ D k := by
  by_cases he : μ = 0
  · simp only [pgRate,bound32,he,ite_true]; ring
  · simp [pgRate,bound32,he,not_le.mpr hu]

lemma psiCong {U V : ℕ → E} {k : ℕ} (he : ∀ i < k, U i = V i) :
    daPsi f h df dh L μ U k = daPsi f h df dh L μ V k := by
  funext w
  unfold daPsi
  congr 1
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [he i (Finset.mem_range.mp hi)]

lemma extendPath {K : Set E} {k : ℕ} (hK : IsCompact K) (hs : K ⊆ Q)
    (hx : ∀ j ≤ k, X j ∈ K) (hh : ContinuousOn h Q) (hu : daRun Q f h df dh L μ X) :
    ∃ Y, daRun K f h df dh L μ Y ∧ ∀ i ≤ k, Y i = X i := by
  classical
  have hn : K.Nonempty := ⟨_,hx 0 (Nat.zero_le _)⟩
  have hmin (i : ℕ) (V : ℕ → E) :
      ∃ u ∈ K, IsMinOn (daPsi f h df dh L μ V i) K u := by
    have ch := hh.mono hs
    apply hK.exists_isMinOn hn
    unfold daPsi pgD
    fun_prop
  let step := fun (i : ℕ) (W : ∀ j : ℕ, j < i → E) =>
    if i ≤ k then X i else
      (hmin i (fun j => if h : j < i then W j h else X 0)).choose
  let Y := fun i => Nat.strongRecOn (motive:=fun _ => E) i step
  have hy (i : ℕ) : Y i = step i (fun j _ => Y j) := Nat.strongRecOn_eq step i
  have he (i : ℕ) (hi : i ≤ k) : Y i = X i := by rw [hy]; simp [step,hi]
  have hp (i : ℕ) : Y i ∈ K ∧ IsMinOn (daPsi f h df dh L μ Y i) K (Y i) := by
    by_cases hi : i ≤ k
    · rw [psiCong (V:=X) (fun j hj => he j (hj.le.trans hi)),he i hi]
      exact ⟨hx i hi,fun w hw => hu.2.2 i w (hs hw)⟩
    · let V := fun j => if j < i then Y j else X 0
      have hv : Y i = (hmin i V).choose := by
        rw [hy]
        simp [step,hi,V]
      rw [psiCong (V:=V) (fun j hj => by simp [V,hj]),hv]
      exact (hmin i V).choose_spec
  exact ⟨Y,⟨fun i => (hp i).1,by rw [he 0 (Nat.zero_le _)]; exact hu.2.1,
    fun i _ hw => (hp i).2 hw⟩,he⟩

lemma intoInner (H : Audit.A11173.claim_2) : Audit.A11173s2.claim_1 := by
  intro U _ _ _ S f h F G L μ u _ _ _ ch hd hm hl hr ha hz h0 hs k hk x hx
  let df := fun z => toDualMap ℝ U (F z)
  let dh := fun z => toDualMap ℝ U (G z)
  have hr' : pgRelative (intrinsicInterior ℝ S) f h df dh L μ := by
    intro v hv w hw
    have he := hr v hv w hw
    simp only [gap32] at he
    simp only [pgD,df,dh,toDualMap_apply_apply]
    constructor <;> linarith [he.1,he.2]
  have hu : daRun S f h df dh L μ u := by
    refine ⟨ha,hz,?_⟩
    rintro (_|j) w hw
    · simpa [daPsi] using h0 w hw
    · exact hs j w hw
  obtain ⟨i,hi,hik,hmin,hb⟩ := H U S f h df dh L μ u hm hl ch
    (fun z h => (hd z h).1) (fun z h => (hd z h).2) hr' hu k hk
  have hp := hb x hx
  rw [sameRate hl] at hp
  exact ⟨⟨i,hi,hik,hmin,hp.1⟩,hp.2⟩

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

noncomputable def pullGrad (e : U ≃L[ℝ] E) (d : E → E →L[ℝ] ℝ) (x : U) :=
  (toDual ℝ U).symm ((d (e x)).comp e.toContinuousLinearMap)

lemma pullPair (e : U ≃L[ℝ] E) (d : E → E →L[ℝ] ℝ) (x y : U) :
    ⟪pullGrad e d x, y-x⟫ = d (e x) (e y - e x) := by
  rw [pullGrad,toDual_symm_apply]
  change d (e x) (e (y-x)) = _
  rw [map_sub]

lemma pullDeriv (e : U ≃L[ℝ] E) {S : Set U} (hm : MapsTo e S Q)
    (hf : ∀ x ∈ Q, HasFDerivWithinAt f (df x) Q x) {x : U} (hx : x ∈ S) :
    HasGradientWithinAt (f ∘ e) (pullGrad e df x) S x := by
  change HasFDerivWithinAt (f ∘ e) (toDual ℝ U (pullGrad e df x)) S x
  rw [pullGrad,LinearIsometryEquiv.apply_symm_apply]
  exact (hf _ (hm hx)).comp x e.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt hm

lemma pullPsi (e : U ≃L[ℝ] E) (k : ℕ) (x : U) :
    psi32 (f ∘ e) (h ∘ e) (pullGrad e df) (pullGrad e dh) L μ (e.symm ∘ X) k x =
      daPsi f h df dh L μ X k (e x) := by
  simp only [psi32,daPsi,gap32,pgD,pullPair,Function.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply,weight32,daWeight]

lemma runOnCompact [FiniteDimensional ℝ E] (H : Audit.A11173s2.claim_1)
    (hc : IsCompact Q) (cvf : ConvexOn ℝ Q f) (cvh : ConvexOn ℝ Q h)
    (hf : ∀ z ∈ Q, HasFDerivWithinAt f (df z) Q z)
    (hh : ∀ z ∈ Q, HasFDerivWithinAt h (dh z) Q z)
    (hm : 0 ≤ μ) (hl : μ < L) (hr : pgRelative Q f h df dh L μ)
    (hu : daRun Q f h df dh L μ X) {k : ℕ} (hk : 1 ≤ k) {x : E} (hx : x ∈ Q) :
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ f (X i) - f x ≤ pgRate L μ (h x) k) ∧
      pgRate L μ (h x) k ≤ (L-μ)/k * h x := by
  let U := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : U ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let S := e ⁻¹' Q
  have hs : MapsTo e S Q := fun _ h => h
  have hm' : MapsTo e.symm Q S := fun z hz => show e (e.symm z) ∈ Q by simpa using hz
  have hr' : rel32 S (f ∘ e) (h ∘ e) (pullGrad e df) (pullGrad e dh) L μ := by
    intro v hv w hw
    have hx' := hr (e v) (hs (intrinsicInterior_subset hv)) (e w) (hs (intrinsicInterior_subset hw))
    simp only [pgD] at hx'
    simp only [gap32,pullPair,Function.comp_apply]
    constructor <;> linarith [hx'.1,hx'.2]
  have h0 (v : U) (hv : v ∈ S) : (h ∘ e) ((e.symm ∘ X) 0) ≤ (h ∘ e) v := by
    simpa [daPsi] using hu.2.2 0 (e v) (hs hv)
  have ht (i : ℕ) (v : U) (hv : v ∈ S) :
      psi32 (f ∘ e) (h ∘ e) (pullGrad e df) (pullGrad e dh) L μ (e.symm ∘ X)
        (i+1) ((e.symm ∘ X) (i+1)) ≤
      psi32 (f ∘ e) (h ∘ e) (pullGrad e df) (pullGrad e dh) L μ (e.symm ∘ X) (i+1) v := by
    rw [pullPsi,pullPsi,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
    exact hu.2.2 (i+1) (e v) (hs hv)
  have hp := H U S (f ∘ e) (h ∘ e) (pullGrad e df) (pullGrad e dh) L μ (e.symm ∘ X)
    (hc.isClosed.preimage e.continuous) (cvh.1.linear_preimage e.toLinearEquiv.toLinearMap)
    (cvf.comp_linearMap e.toLinearEquiv.toLinearMap) (cvh.comp_linearMap e.toLinearEquiv.toLinearMap)
    (fun _ hv => ⟨pullDeriv e hs hf hv,pullDeriv e hs hh hv⟩) hm hl hr'
    (fun i => hm' (hu.1 i)) (by simpa using hu.2.1) h0 ht k hk (e.symm x) (hm' hx)
  simp only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply] at hp
  obtain ⟨⟨i,hi,hik,_,hb⟩,hu'⟩ := hp
  rw [sameRate hl]
  exact ⟨⟨i,hi,hik,hb⟩,hu'⟩

lemma fromInner (H : Audit.A11173s2.claim_1) : Audit.A11173.claim_2 := by
  intro E _ _ _ Q f h df dh L μ X hm hl ch hf hh hr hu k hk
  have hcf : ContinuousOn f Q := fun x hx => (hf x hx).continuousWithinAt
  have hch : ContinuousOn h Q := fun x hx => (hh x hx).continuousWithinAt
  have cf : ConvexOn ℝ Q f := by
    apply pgConvex ch.1 hcf df
    intro x hx y hy
    have hd := pgSupport ch (intrinsicInterior_subset hx) (intrinsicInterior_subset hy)
      (hh _ (intrinsicInterior_subset hx))
    have hb := (hr x hx y hy).2
    unfold pgD at hb
    linarith only [hb,mul_nonneg hm (sub_nonneg.mpr hd)]
  have rel := pgExtend ch.1 hf hh hr
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image (Finset.Icc 1 k) (fun i => f (X i))
    ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hk⟩⟩
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj
  refine ⟨j,h1,h2,fun i ha hb => hmin i (Finset.mem_Icc.mpr ⟨ha,hb⟩),?_⟩
  intro x hx
  let A := insert x (Set.range fun i : Fin (k+1) => X i)
  let K := convexHull ℝ A
  have hA : A ⊆ Q := by
    intro z hz
    rcases hz with rfl|⟨i,rfl⟩
    · exact hx
    · exact hu.1 _
  have hs : K ⊆ Q := convexHull_min hA ch.1
  have hck : Convex ℝ K := convex_convexHull ℝ A
  have hfin : A.Finite := (Set.finite_range _).insert x
  have hcp : IsCompact K := hfin.isCompact_convexHull ℝ
  have hX (i : ℕ) (hi : i ≤ k) : X i ∈ K :=
    subset_convexHull ℝ A (Or.inr ⟨⟨i, Nat.lt_succ_of_le hi⟩,rfl⟩)
  have hX' : x ∈ K := subset_convexHull ℝ A (Or.inl rfl)
  obtain ⟨Y,hd,he⟩ := extendPath hcp hs hX hch hu
  have hrK : pgRelative K f h df dh L μ :=
    fun v hv w hw => rel v (hs hv) w (hs hw)
  obtain ⟨⟨i,hi,hik,hb⟩,hrate⟩ := runOnCompact H hcp (cf.subset hs hck) (ch.subset hs hck)
    (fun v hv => (hf v (hs hv)).mono hs) (fun v hv => (hh v (hs hv)).mono hs)
    hm hl hrK hd hk hX'
  rw [he i hik] at hb
  exact ⟨(sub_le_sub_right (hmin i (Finset.mem_Icc.mpr ⟨hi,hik⟩)) (f x)).trans hb,hrate⟩

theorem solution : Audit.A11173.claim_2 ↔ Audit.A11173s2.claim_1 :=
  ⟨intoInner,fromInner⟩

end Sub.S11271
