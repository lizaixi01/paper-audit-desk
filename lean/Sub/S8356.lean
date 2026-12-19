import Mathlib
import Audit.A3588

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8356

open Audit.A3588 MvPolynomial
open scoped Classical Cardinal

-- arXiv 1008.0884v1, Example 5.1.5. Rectangular interpolation handles
-- both the one-variable and the multivariable archimedean bounds.

abbrev BoxPoly (n k : ℕ) := ↥(restrictDegree (Fin n) ℂ k)
abbrev BoxIndex (n k : ℕ) := {a : Fin n →₀ ℕ // ∀ i, a i ≤ k}
abbrev Grid (n k : ℕ) := Fin n → Fin (k+1)

noncomputable def indexGrid (n k : ℕ) : BoxIndex n k ≃ Grid n k where
  toFun a i := ⟨a.val i, Nat.lt_succ_of_le (a.property i)⟩
  invFun b := ⟨Finsupp.equivFunOnFinite.symm (fun i => (b i).val),
    fun i => by simpa using Nat.le_of_lt_succ (b i).isLt⟩
  left_inv a := by
    apply Subtype.ext
    ext i
    simp
  right_inv b := by
    funext i
    apply Fin.ext
    simp

lemma boxMembership {n k : ℕ} (p : grMv n ℂ) :
    p ∈ restrictDegree (Fin n) ℂ k ↔ ∀ i, degreeOf i p ≤ k := by
  rw [mem_restrictDegree]
  exact ⟨fun h i => degreeOf_le_iff.mpr (fun a ha => h a ha i),
    fun h a ha i => degreeOf_le_iff.mp (h i) a ha⟩

noncomputable def evalGrid {n k : ℕ} (t : Fin n → Fin (k+1) → ℂ) :
    BoxPoly n k →ₗ[ℂ] (Grid n k → ℂ) :=
  LinearMap.pi fun j => (aeval (R := ℂ) (fun i => t i (j i))).toLinearMap.comp
    (restrictDegree (Fin n) ℂ k).subtype

lemma gridBijective {n k : ℕ} {t : Fin n → Fin (k+1) → ℂ} (h : ∀ i, Function.Injective (t i)) :
    Function.Bijective (evalGrid t) := by
  have e : Module.finrank ℂ (BoxPoly n k) = Module.finrank ℂ (Grid n k → ℂ) := by
    let B : Module.Basis (Grid n k) ℂ (BoxPoly n k) :=
      (basisRestrictSupport ℂ {a : Fin n →₀ ℕ | ∀ i, a i ≤ k}).reindex (indexGrid n k)
    rw [Module.finrank_eq_card_basis B, Module.finrank_pi]
  suffices inj : Function.Injective (evalGrid t) by
    exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp inj⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  apply Subtype.ext
  let S (i : Fin n) := Finset.univ.image (t i)
  apply eq_zero_of_eval_zero_at_prod_finset p.val S
  · intro i
    have hi := ((boxMembership _).mp p.property) i
    simpa only [S, Finset.card_image_of_injective _ (h i), Finset.card_univ,
      Fintype.card_fin] using Nat.lt_succ_of_le hi
  · intro x hx
    choose f hf using fun i => (Finset.mem_image.mp (hx i)).imp (fun j hj => hj.2)
    have e' : x = fun i => t i (f i) := funext fun i => (hf i).symm
    rw [e']
    exact congrFun hp f

-- The interpolation inverse recovers the whole bounded coefficient array.
-- Its operator norm controls every coefficient independently of the input.
noncomputable def inverseArray {n k : ℕ} {t : Fin n → Fin (k+1) → ℂ}
    (h : ∀ i, Function.Injective (t i)) :
    (Grid n k → ℂ) →L[ℂ] (Grid n k → ℂ) :=
  let E := LinearEquiv.ofBijective (evalGrid t) (gridBijective h)
  LinearMap.toContinuousLinearMap (LinearMap.pi fun i =>
    (lcoeff ℂ ((indexGrid n k).symm i).val).comp
      ((restrictDegree (Fin n) ℂ k).subtype.comp E.symm.toLinearMap))

lemma inverseArray_spec {n k : ℕ} {t : Fin n → Fin (k+1) → ℂ}
    (h : ∀ i, Function.Injective (t i)) (p : BoxPoly n k) (a : BoxIndex n k) :
    inverseArray h (evalGrid t p) (indexGrid n k a) = p.val.coeff a.val := by
  let E := LinearEquiv.ofBijective (evalGrid t) (gridBijective h)
  change (E.symm (E p)).val.coeff ((indexGrid n k).symm (indexGrid n k a)).val = _
  rw [E.symm_apply_apply, Equiv.symm_apply_apply]

lemma degreeMap {n : ℕ} {K : Type} [Field K] [CharZero K] (i : Fin n) (p : grMv n ℤ) :
    degreeOf i (MvPolynomial.map (algebraMap ℤ K) p) = degreeOf i p := by
  unfold degreeOf
  rw [degrees_map_of_injective _ (FaithfulSMul.algebraMap_injective ℤ K)]

lemma coeffBound {n k : ℕ} {t : Fin n → Fin (k+1) → ℂ}
    (h : ∀ i, Function.Injective (t i)) {s : ℝ} (hs : 0 < s)
    (p : grMv n ℤ) (hp : ∀ i, degreeOf i p ≤ k)
    (hv : ∀ j : Grid n k, ‖eval₂ (algebraMap ℤ ℂ) (fun i => t i (j i)) p‖ ≤ s)
    (a : BoxIndex n k) : |(p.coeff a.val : ℝ)| ≤ ‖inverseArray h‖ * s := by
  let P : BoxPoly n k := ⟨MvPolynomial.map (algebraMap ℤ ℂ) p,
    (boxMembership _).mpr (by intro i; rw [degreeMap]; exact hp i)⟩
  have hx : ‖evalGrid t P‖ ≤ s := by
    apply (pi_norm_le_iff_of_nonneg hs.le).mpr
    intro j
    change ‖eval (fun i => t i (j i)) (MvPolynomial.map (algebraMap ℤ ℂ) p)‖ ≤ s
    rw [eval_map]
    exact hv j
  have hz := (norm_le_pi_norm (inverseArray h (evalGrid t P)) (indexGrid n k a)).trans
    (((inverseArray h).le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
  rw [inverseArray_spec] at hz
  simpa only [P, coeff_map, eq_intCast, Complex.norm_intCast] using hz

lemma finiteSamples {n k : ℕ} {t : Fin n → Fin (k+1) → ℂ}
    (h : ∀ i, Function.Injective (t i)) {s : ℝ} (hs : 0 < s) :
    {p : grMv n ℤ | (∀ i, degreeOf i p ≤ k) ∧
      ∀ j : Grid n k, ‖eval₂ (algebraMap ℤ ℂ) (fun i => t i (j i)) p‖ ≤ s}.Finite := by
  let A := {p : grMv n ℤ | (∀ i, degreeOf i p ≤ k) ∧
      ∀ j : Grid n k, ‖eval₂ (algebraMap ℤ ℂ) (fun i => t i (j i)) p‖ ≤ s}
  let B := ⌈‖inverseArray h‖ * s⌉
  have hb (p : A) (a : BoxIndex n k) : p.val.coeff a.val ∈ Set.Icc (-B) B := by
    have e : |(p.val.coeff a.val : ℝ)| ≤ (B : ℝ) :=
      (coeffBound h hs p.val p.property.1 p.property.2 a).trans (Int.le_ceil _)
    have e' := abs_le.mp e
    rw [Set.mem_Icc]
    exact_mod_cast e'
  let tab (p : A) (a : Grid n k) : Set.Icc (-B) B :=
    ⟨p.val.coeff ((indexGrid n k).symm a).val, hb p _⟩
  have outside (p : A) (a : Fin n →₀ ℕ) (ha : ¬∀ i, a i ≤ k) :
      p.val.coeff a = 0 := by
    by_contra hne
    exact ha fun i => degreeOf_le_iff.mp (p.property.1 i) a (mem_support_iff.mpr hne)
  have inj : Function.Injective tab := by
    intro p q eq
    apply Subtype.ext
    apply MvPolynomial.ext
    intro a
    by_cases ha : ∀ i, a i ≤ k
    · have e := congrArg Subtype.val (congrFun eq (indexGrid n k ⟨a,ha⟩))
      simpa only [tab, Equiv.symm_apply_apply] using e
    · rw [outside p a ha, outside q a ha]
  exact Set.finite_coe_iff.mp (Finite.of_injective tab inj)

lemma oneBox {K : Type} [CommRing K] {k : ℕ} {P : grMv 1 K}
    (h : degreeOf 0 P ≤ k) (i : Fin 1) : degreeOf i P ≤ k := by
  rwa [Subsingleton.elim i 0]

lemma interpolateOne {k : ℕ} (t : Fin (k+1) → ℂ) (h : Function.Injective t) :
    grInterp k t := by
  constructor
  · let T : Fin 1 → Fin (k+1) → ℂ := fun _ => t
    have he := gridBijective (t := T) (fun _ => h)
    intro y
    obtain ⟨P, hp⟩ := he.2 (fun j => y (j 0))
    refine ⟨P.val, ⟨(boxMembership _).mp P.property 0, fun i => ?_⟩, ?_⟩
    · exact congrFun hp (fun _ => i)
    · rintro Q ⟨hQ,eq⟩
      let Q' : BoxPoly 1 k := ⟨Q, (boxMembership _).mpr (oneBox hQ)⟩
      suffices Q' = P by exact congrArg Subtype.val this
      apply he.1
      rw [hp]
      funext j
      change eval (fun i => t (j i)) Q = y (j 0)
      have hj : (fun i => t (j i)) = (fun _ : Fin 1 => t (j 0)) :=
        funext fun i => by rw [Subsingleton.elim i 0]
      rw [hj]
      exact eq (j 0)
  · refine ⟨1, by norm_num, ?_⟩
    intro P Q hp hq hne
    obtain ⟨a,ha⟩ : ∃ a, P.coeff a ≠ Q.coeff a := by
      by_contra! e
      exact hne (MvPolynomial.ext P Q e)
    refine ⟨a, ?_, ?_⟩
    · by_cases h : P.coeff a = 0
      · exact degreeOf_le_iff.mp hq a (mem_support_iff.mpr (fun e => ha (h.trans e.symm)))
      · exact degreeOf_le_iff.mp hp a (mem_support_iff.mpr h)
    · rw [← Int.cast_sub, Complex.norm_intCast, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr ha)

lemma oneFinite {k : ℕ} {t : Fin (k+1) → ℂ} (h : Function.Injective t)
    {s : ℝ} (hs : 0 < s) :
    {p : grMv 1 ℤ | degreeOf 0 p ≤ k ∧ ∀ i : Fin (k+1), ‖grPEval (t i) p‖ ≤ s}.Finite := by
  apply (finiteSamples (t := fun _ : Fin 1 => t) (fun _ => h) hs).subset
  rintro p ⟨hp,hv⟩
  refine ⟨oneBox hp, ?_⟩
  intro j
  have e : (fun i => t (j i)) = (fun _ : Fin 1 => t (j 0)) :=
    funext fun i => by rw [Subsingleton.elim i 0]
  rw [e]
  exact hv (j 0)

lemma degreeOnIntegers {n : ℕ} {v : Fin n → grFt n ℚ → ℝ}
    (hv : grDegreeFamily v) (i : Fin n) (p : grMv n ℤ) (k : ℕ) :
    v i (grZm p) ≤ Real.exp k ↔ degreeOf i p ≤ k := by
  rw [grZm, grDegreesBall hv, degreeMap]

lemma sampleEmbedding {n : ℕ} (t : Fin n → ℂ) (ht : AlgebraicIndependent ℚ t) :
    ∃ e : grFt n ℚ →+* ℂ, ∀ p : grMv n ℚ,
      e (grFrac p) = eval₂ (algebraMap ℚ ℂ) t p := by
  let f : grMv n ℚ →+* ℂ := (aeval (R := ℚ) t).toRingHom
  have hf : Function.Injective f := algebraicIndependent_iff_injective_aeval.mp ht
  exact ⟨IsFractionRing.lift hf, fun p => IsFractionRing.lift_algebraMap hf p⟩

lemma sampleValue {n : ℕ} {t : Fin n → ℂ} {e : grFt n ℚ →+* ℂ}
    (h : ∀ p : grMv n ℚ, e (grFrac p) = eval₂ (algebraMap ℚ ℂ) t p) (p : grMv n ℤ) :
    e (grZm p) = eval₂ (algebraMap ℤ ℂ) t p := by
  rw [grZm, h, eval₂_map]
  congr 1

lemma pointNormExists (t : ℂ) (ht : Transcendental ℚ t) :
    ∃ w, grPointNorm t w := by
  have ht' : AlgebraicIndependent ℚ (fun _ : Fin 1 => t) :=
    (algebraicIndependent_singleton_iff 0).mpr ht
  obtain ⟨e,he⟩ := sampleEmbedding _ ht'
  exact ⟨fun x => ‖e x‖, e, fun _ => rfl, he⟩

lemma pointNormValue {t : ℂ} {w : grFt 1 ℚ → ℝ} (h : grPointNorm t w)
    (p : grMv 1 ℤ) : w (grZm p) = ‖grPEval t p‖ := by
  obtain ⟨e,he,ev⟩ := h
  rw [he, sampleValue ev]
  rfl

lemma independentSeq (n : ℕ) :
    ∃ t : Fin n → ℕ → ℂ,
      (∀ i, Function.Injective (t i)) ∧
      ∀ j : Fin n → ℕ, AlgebraicIndependent ℚ (fun i => t i (j i)) := by
  obtain ⟨S,hS⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hc : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  have card : #ℂ = #S := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hS Cardinal.mk_le_aleph0 hc
  have le : #(Fin n × ℕ) ≤ #S := by
    rw [← card]
    exact Cardinal.mk_le_aleph0.trans hc.le
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp le
  have hi := hS.1.comp f f.injective
  refine ⟨fun i j => (f (i,j)).val, ?_, ?_⟩
  · intro i a b eq
    exact (Prod.mk.inj (hi.injective (a₁ := (i,a)) (a₂ := (i,b)) eq)).2
  · intro j
    exact hi.comp (fun i => (i,j i)) fun _ _ h => (Prod.mk.inj h).1

lemma boundedGrid {n : ℕ} {v : Fin n → grFt n ℚ → ℝ}
    (hv : grDegreeFamily v) : grGivenSDE v (Set.range grZm) := by
  obtain ⟨t,ht,ha⟩ := independentSeq n
  choose e he using fun j => sampleEmbedding _ (ha j)
  let W (j : Fin n → ℕ) (x : grFt n ℚ) : ℝ := ‖e j x‖
  refine ⟨Set.range W, Set.countable_range _, ?_, ?_⟩
  · rintro _ ⟨j,rfl⟩
    exact ⟨e j, fun _ => rfl⟩
  intro k
  obtain ⟨m,hm⟩ := exists_nat_ge k
  let J (u : Grid n m) (i : Fin n) := (u i).val
  refine ⟨Finset.univ.image (fun u => W (J u)), ?_, ?_⟩
  · intro w hw
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨J u,rfl⟩
  intro s hs
  let T (i : Fin n) (j : Fin (m+1)) := t i j.val
  have hT : ∀ i, Function.Injective (T i) := fun i => (ht i).comp Fin.val_injective
  apply ((finiteSamples hT hs).image grZm).subset
  rintro x ⟨⟨p,rfl⟩,hdeg,hval⟩
  refine ⟨p,⟨?_,?_⟩,rfl⟩
  · intro i
    exact (degreeOnIntegers hv i p m).mp ((hdeg i).trans (Real.exp_le_exp.mpr hm))
  · intro u
    have h := hval (W (J u)) (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩)
    change ‖e (J u) (grZm p)‖ ≤ s at h
    rw [sampleValue (he (J u))] at h
    exact h

theorem prove_claim_35 : Audit.A3588.claim_35 := by
  constructor
  · obtain ⟨v,hv⟩ := grDegreesExist 1 ℚ
    refine ⟨v,hv,?_,pointNormExists,?_⟩
    · intro k
      refine ⟨fun p => degreeOnIntegers hv 0 p k, ?_⟩
      apply Set.Infinite.mono _ (Set.infinite_range_of_injective (C_injective (Fin 1) ℤ))
      rintro _ ⟨z,rfl⟩
      change degreeOf 0 (C z : grMv 1 ℤ) ≤ k
      rw [degreeOf_C]
      exact Nat.zero_le _
    · intro t hinj ht
      choose w hw using fun i => pointNormExists _ (ht i)
      have hseq (k : ℕ) : Function.Injective (fun i : Fin (k+1) => t i.val) :=
        fun _ _ e => Fin.ext (hinj e)
      refine ⟨w,hw,?_,?_⟩
      · intro k
        exact ⟨interpolateOne _ (hseq k), fun _ hs => oneFinite (hseq k) hs⟩
      · intro k
        obtain ⟨m,hm⟩ := exists_nat_ge k
        refine ⟨m,?_⟩
        intro s hs
        apply ((oneFinite (hseq m) hs).image grZm).subset
        rintro x ⟨⟨p,rfl⟩,hdeg,hval⟩
        refine ⟨p,⟨(degreeOnIntegers hv 0 p m).mp
          (hdeg.trans (Real.exp_le_exp.mpr hm)), ?_⟩,rfl⟩
        intro i
        rw [← pointNormValue (hw i.val)]
        exact hval i
  · intro n _
    obtain ⟨v,hv⟩ := grDegreesExist n ℚ
    exact ⟨v,hv,boundedGrid hv⟩

end Sub.S8356
