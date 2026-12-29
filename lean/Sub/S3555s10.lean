import Mathlib
import Audit.A3555
import Audit.A3555s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3555s10

open Audit.A3555 Audit.A3555s10 MeasureTheory Finset
open scoped Classical
variable {k d : ℕ}

theorem parts_eq (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] (A : Fin k → Set (Fin d → ℝ))
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hu : (⋃ i, A i) = Set.univ) :
    (∀ i, (μ (A i)).toReal = (μ Set.univ).toReal / (k:ℝ)) ↔ ∀ i j, μ (A i) = μ (A j) := by
  constructor
  · intro h i j
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      ((h i).trans (h j).symm)
  · intro h i
    have hsum := measureReal_iUnion_fintype (μ := μ) hd hm
    rw [hu, sum_congr rfl (g := fun _ => μ.real (A i)) (fun j _ => by simp only [measureReal_def, h j i])] at hsum
    have hp : 0 < (k : ℝ) := by exact_mod_cast (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
    rw [eq_div_iff hp.ne']
    simpa [sum_const, nsmul_eq_mul, measureReal_def, mul_comm] using hsum.symm


theorem referenceMeasure (d : ℕ) :
    ∃ μ : Measure (Fin d → ℝ), IsFiniteMeasure μ ∧ Audit.A3555.HyperplaneNull μ ∧
      μ Set.univ ≠ 0 := by
  let B := Metric.ball (0 : Fin d → ℝ) 1
  refine ⟨volume.restrict B,isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne,?_,?_⟩
  · intro f c hf
    let S : AffineSubspace ℝ (Fin d → ℝ) := ⟨{x | f x = c},by
      intro a x y z hx hy hz
      change f x = c at hx
      change f y = c at hy
      change f z = c at hz
      change f (a • (x - y) + z) = c
      simp [hx,hy,hz]⟩
    have hs : S ≠ ⊤ := by
      intro ht
      have hc (x : Fin d → ℝ) : f x = c := by
        change x ∈ S; rw [ht]; exact AffineSubspace.mem_top _ _ _
      exact hf (LinearMap.ext (fun x => by simpa using (hc x).trans (hc 0).symm))
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
      (Measure.addHaar_affineSubspace volume S hs)
  · rw [Measure.restrict_apply_univ]
    exact (Metric.measure_ball_pos volume _ (by norm_num : (0:ℝ)<1)).ne'

theorem orderChoice (A : Fin k → Set (Fin d → ℝ)) (I : Finset (Fin k))
    (e : Fin (d+1) ≃ ↥I) (P : Set (Fin d → ℝ) → Prop) :
    (∀ w : ↥I → (Fin d → ℝ), (∀ i, w i ∈ A i.1) → P (Set.range w)) ↔
    (∀ v : Fin (d+1) → (Fin d → ℝ), (∀ i, v i ∈ A (e i).1) → P (Set.range v)) := by
  constructor
  · intro h v hv
    have hh := h (v ∘ e.symm) (fun i => by simpa using hv (e.symm i))
    rwa [e.symm.surjective.range_comp] at hh
  · intro h w hw
    rw [← e.surjective.range_comp w]
    exact h _ (fun i => hw _)

theorem tupleBridge (q : Fin d → ℝ) (A : Fin k → Set (Fin d → ℝ)) (I : Finset (Fin k))
    (e : Fin (d+1) ≃ ↥I) :
    IsHomogeneousSub q A I ↔ HomogeneousTuple d q k A (fun i => (e i).val) :=
  or_congr (orderChoice A I e (fun S => q ∈ convexHull ℝ S))
    (orderChoice A I e (fun S => q ∉ convexHull ℝ S))

noncomputable def badSets (q : Fin d → ℝ) (A : Fin k → Set (Fin d → ℝ)) :=
  ((univ : Finset (Fin k)).powersetCard (d+1)).filter (fun I => ¬ IsHomogeneousSub q A I)

def badOrder (q : Fin d → ℝ) (A : Fin k → Set (Fin d → ℝ)) :=
  {t : Fin (d+1) → Fin k // Function.Injective t ∧ ¬ HomogeneousTuple d q k A t}

def labelOrder (q : Fin d → ℝ) (A : Fin k → Set (Fin d → ℝ))
    (w : Σ I : ↥(badSets q A), Fin (d+1) ≃ ↥I.val) : badOrder q A :=
  ⟨fun i => (w.2 i).val,Subtype.val_injective.comp w.2.injective,
   mt (tupleBridge q A w.1 w.2).mpr (mem_filter.mp w.1.property).2⟩

theorem eraseOrder (I : Finset (Fin k)) (e : Fin (d+1) ≃ ↥I) :
    univ.image (fun i => (e i).val) = I := by
  ext a; rw [mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩; exact (e i).property
  · intro h; exact ⟨e.symm ⟨a,h⟩, mem_univ _,by simp⟩

theorem labelBij (q : Fin d → ℝ) (A : Fin k → Set (Fin d → ℝ)) :
    Function.Bijective (labelOrder q A) := by
  constructor
  · rintro ⟨I,e⟩ ⟨J,f⟩ he
    have ht : (fun i => (e i).val) = (fun i => (f i).val) := congrArg Subtype.val he
    have hij : I = J := by
      apply Subtype.ext
      exact (eraseOrder _ e).symm.trans (by rw [ht,eraseOrder])
    subst J
    have hef : e = f := Equiv.ext (fun i => Subtype.ext (congrFun ht i))
    subst f; rfl
  · rintro ⟨t,ht,hb⟩
    let I := univ.image t
    have hi : I.card = d+1 := by rw [show I = univ.image t from rfl,card_image_of_injective _ ht]; simp
    let w : Fin (d+1) → ↥I := fun i => ⟨t i,mem_image_of_mem _ (mem_univ _)⟩
    have hinj : Function.Injective w := fun _ _ h => ht (congrArg Subtype.val h)
    let e := Equiv.ofBijective w ((Fintype.bijective_iff_injective_and_card w).mpr
      ⟨hinj,by rw [Fintype.card_fin,Fintype.card_coe,hi]⟩)
    have hi' : I ∈ badSets q A := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,hi⟩,mt (tupleBridge q A I e).mp hb⟩
    exact ⟨⟨⟨I,hi'⟩,e⟩,rfl⟩

theorem orderCount (q : Fin d → ℝ) (A : Fin k → Set (Fin d → ℝ)) :
    Nat.card (badOrder q A) = (d+1).factorial * (badSets q A).card := by
  have h (I : ↥(badSets q A)) : Nat.card (Fin (d+1) ≃ ↥I.val) = (d+1).factorial := by
    have hI := (mem_powersetCard.mp (mem_filter.mp I.property).1).2
    rw [Nat.card_eq_fintype_card,Fintype.card_equiv (equivFinOfCardEq hI).symm,Fintype.card_fin]
  rw [← Nat.card_congr (Equiv.ofBijective _ (labelBij q A)),Nat.card_sigma]
  simp only [h,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,mul_comm]

theorem allCount (d k : ℕ) :
    Nat.card {f : Fin (d+1) → Fin k // Function.Injective f} = (d+1).factorial * k.choose (d+1) := by
  let e : {f : Fin (d+1) → Fin k // Function.Injective f} ≃ (Fin (d+1) ↪ Fin k) :=
    ⟨fun f => ⟨f.val,f.property⟩,fun f => ⟨f,f.injective⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_fin,Nat.descFactorial_eq_factorial_mul_choose]

theorem tupleBound (q : Fin d → ℝ) (A : Fin k → Set (Fin d → ℝ)) (ε : ℝ) :
    ((badSets q A).card : ℝ) ≤ ε * (k.choose (d+1) : ℝ) ↔
    (Nat.card (badOrder q A) : ℝ) ≤ ε *
      (Nat.card {f : Fin (d+1) → Fin k // Function.Injective f} : ℝ) := by
  have hf : (0:ℝ) < (d+1).factorial := by exact_mod_cast Nat.factorial_pos (d+1)
  rw [orderCount,allCount,Nat.cast_mul,Nat.cast_mul,mul_left_comm ε,mul_le_mul_iff_right₀ hf]

theorem solution : Audit.A3555.claim_10 ↔ Audit.A3555s10.claim_1 := by
  constructor
  · intro h d hd ε hε
    obtain ⟨K,hK,t⟩ := h d hd ε hε
    refine ⟨K,by omega,hK,?_⟩
    intro k hk q μ hμ hm
    have posCase (ν : Measure (Fin d → ℝ)) [IsFiniteMeasure ν]
        (hn : Audit.A3555.HyperplaneNull ν) (hpos : ν Set.univ ≠ 0) :
        ∃ A, MeasurableEquipartition d k ν A ∧
          (Nat.card (badOrder q A) : ℝ) ≤ ε *
            (Nat.card {f : Fin (d+1) → Fin k // Function.Injective f} : ℝ) := by
      obtain ⟨A,hs,hdj,hu,he,hb⟩ := t k hk q ν inferInstance hn
      have hp : 0 < (ν Set.univ).toReal := ENNReal.toReal_pos hpos (measure_ne_top _ _)
      have hkir : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      refine ⟨A,⟨hs,?_,?_,?_,(parts_eq ν A hs hdj hu).mp he⟩,(tupleBound q A ε).mp hb⟩
      · intro i hi
        have hh := he i
        rw [hi,measure_empty,ENNReal.toReal_zero] at hh
        exact (div_pos hp hkir).ne hh
      · intro i j hij; exact Set.disjoint_iff_inter_eq_empty.mp (hdj hij)
      · intro x; exact Set.mem_iUnion.mp (by rw [hu]; trivial)
    by_cases hzero : μ Set.univ = 0
    · obtain ⟨ν,hfin,hnull,hpos⟩ := referenceMeasure d
      obtain ⟨A,⟨hs,hn,hdj,hu,_⟩,hb⟩ := posCase ν hnull hpos
      have hem (i) : μ (A i) = 0 := measure_mono_null (Set.subset_univ _) hzero
      exact ⟨A,⟨hs,hn,hdj,hu,fun i j => (hem i).trans (hem j).symm⟩,hb⟩
    · exact posCase μ hm hzero
  · intro h d hd ε hε
    obtain ⟨K,_,hK,t⟩ := h d hd ε hε
    refine ⟨K,hK,?_⟩
    intro k hk q μ hμ hm
    obtain ⟨A,⟨hs,_,hdj,hu,hEq⟩,hb⟩ := t k hk q μ hμ hm
    have hdis : Pairwise (Function.onFun Disjoint A) :=
      fun i j hij => Set.disjoint_iff_inter_eq_empty.mpr (hdj i j hij)
    have hcov : (⋃ i, A i) = Set.univ := Set.eq_univ_of_forall (fun x => Set.mem_iUnion.mpr (hu x))
    exact ⟨A,hs,hdis,hcov,(parts_eq μ A hs hdis hcov).mpr hEq,(tupleBound q A ε).mpr hb⟩

end Sub.S3555s10
