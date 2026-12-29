import Mathlib
import Audit.A3555
import Audit.A3555s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3555s22

open Audit.A3555 Audit.A3555s22 MeasureTheory Finset
open scoped Classical
abbrev PlanePt := Fin 2 → ℝ

-- A nonzero linear functional has affine lines for its nonempty level sets.
theorem line_null (μ : Measure PlanePt) :
    HyperplaneNull μ ↔ ∀ L, AffineLine2 L → μ L = 0 := by
  constructor
  · intro h L hL
    obtain ⟨p,v,hv,rfl⟩ := hL
    let f : PlanePt →ₗ[ℝ] ℝ := v 1 • LinearMap.proj 0 - v 0 • LinearMap.proj 1
    have hf (x : PlanePt) : f x = v 1 * x 0 - v 0 * x 1 := rfl
    have hn : f ≠ 0 := by
      intro he
      have z (x : PlanePt) := (hf x).symm.trans (show f x = 0 by rw [he]; rfl)
      have h₀ := z ![0,1]
      have h₁ := z ![1,0]
      simp at h₀ h₁
      apply hv
      funext i
      fin_cases i <;> simp [h₀,h₁]
    apply measure_mono_null _ (h f (f p) hn)
    rintro x ⟨t,rfl⟩
    change f _ = f p
    simp only [hf,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · intro h f c hf
    by_cases hc : ∃ p, f p = c
    · obtain ⟨p,rfl⟩ := hc
      let a := f ![1,0]
      let b := f ![0,1]
      have hrep (x : PlanePt) : f x = x 0 * a + x 1 * b := by
        have hw : x = x 0 • (![1,0] : PlanePt) + x 1 • (![0,1] : PlanePt) := by
          funext i
          fin_cases i <;> simp
        calc
          _ = f (x 0 • ![1,0] + x 1 • ![0,1]) := congrArg f hw
          _ = _ := by rw [map_add,map_smul,map_smul]; rfl
      have hn : a ≠ 0 ∨ b ≠ 0 := by
        by_contra! hh
        exact hf (LinearMap.ext fun x => by simp [hrep,hh.1,hh.2])
      let v : PlanePt := ![b,-a]
      have hv : v ≠ 0 := by
        intro he
        have h₁ := congrFun he 0
        have h₂ := congrFun he 1
        simp [v] at h₁ h₂
        exact hn.elim (fun h => h h₂) (fun h => h h₁)
      apply measure_mono_null _ (h _ ⟨p,v,hv,rfl⟩)
      intro x hx
      change f x = f p at hx
      rw [hrep,hrep] at hx
      rcases hn with ha|hb
      · refine ⟨(p 1 - x 1) / a, ?_⟩
        funext i
        fin_cases i <;> simp [v] <;> field_simp <;> nlinarith
      · refine ⟨(x 0 - p 0) / b, ?_⟩
        funext i
        fin_cases i <;> simp [v] <;> field_simp <;> nlinarith
    · have hz : {x | f x = c} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => hc ⟨x,hx⟩
      rw [hz, measure_empty]

variable {k : ℕ}
theorem parts_eq (μ : Measure PlanePt) [IsFiniteMeasure μ] (A : Fin k → Set PlanePt)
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

theorem range_three {X : Type} (f : Fin 3 → X) : Set.range f = {f 0,f 1,f 2} := by
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

theorem list_three (A : Fin k → Set PlanePt) (I : Finset (Fin k))
    (e : Fin 3 ≃ ↥I) (P : Set PlanePt → Prop) :
    (∀ w : ↥I → PlanePt, (∀ i, w i ∈ A i.1) → P (Set.range w)) ↔
    (∀ a ∈ A (e 0).1, ∀ b ∈ A (e 1).1, ∀ c ∈ A (e 2).1, P {a,b,c}) := by
  constructor
  · intro h a ha b hb c hc
    let w : Fin 3 → PlanePt := ![a,b,c]
    have hw (i : Fin 3) : w i ∈ A (e i).val := by
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
    have H := h (w ∘ e.symm) (fun i => by simpa using hw (e.symm i))
    rw [e.symm.surjective.range_comp, range_three] at H
    exact H
  · intro h w hw
    rw [← e.surjective.range_comp w, range_three]
    exact h _ (hw _) _ (hw _) _ (hw _)

theorem triple (q : PlanePt) (A : Fin k → Set PlanePt) (I : Finset (Fin k))
    (e : Fin 3 ≃ ↥I) :
    IsHomogeneousSub q A I ↔ HomogeneousTriple2 q (A (e 0).val) (A (e 1).val) (A (e 2).val) :=
  or_congr (list_three A I e (fun S => q ∈ convexHull ℝ S))
    (list_three A I e (fun S => q ∉ convexHull ℝ S))

theorem erase_order (I : Finset (Fin k)) (e : Fin 3 ≃ ↥I) :
    ({(e 0).val,(e 1).val,(e 2).val} : Finset (Fin k)) = I := by
  ext t
  simp only [mem_insert,mem_singleton]
  constructor
  · rintro (rfl|rfl|rfl) <;> exact Subtype.property _
  · intro ht
    obtain ⟨i,hi⟩ := e.surjective ⟨t,ht⟩
    have H := (congrArg Subtype.val hi).symm
    fin_cases i
    · exact Or.inl H
    · exact Or.inr (Or.inl H)
    · exact Or.inr (Or.inr H)

noncomputable def badSets (q : PlanePt) (A : Fin k → Set PlanePt) :=
  ((univ : Finset (Fin k)).powersetCard 3).filter (fun I => ¬ IsHomogeneousSub q A I)

def badOrder (q : PlanePt) (A : Fin k → Set PlanePt) :=
  {t : Fin k × Fin k × Fin k // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    ¬ HomogeneousTriple2 q (A t.1) (A t.2.1) (A t.2.2)}

def labelOrder (q : PlanePt) (A : Fin k → Set PlanePt)
    (w : Σ I : ↥(badSets q A), Fin 3 ≃ ↥I.val) : badOrder q A :=
  ⟨((w.2 0).val,(w.2 1).val,(w.2 2).val), by
    have hi := Subtype.val_injective.comp w.2.injective
    exact ⟨hi.ne (by decide : (0:Fin 3) ≠ 1),hi.ne (by decide : (0:Fin 3) ≠ 2),
      hi.ne (by decide : (1:Fin 3) ≠ 2),mt (triple q A w.1 w.2).mpr (mem_filter.mp w.1.property).2⟩⟩

theorem label_bij (q : PlanePt) (A : Fin k → Set PlanePt) :
    Function.Bijective (labelOrder q A) := by
  constructor
  · rintro ⟨I,e⟩ ⟨J,f⟩ he
    have ht : ((e 0).val,(e 1).val,(e 2).val) = ((f 0).val,(f 1).val,(f 2).val) := congrArg Subtype.val he
    obtain ⟨h₀,h₁,h₂⟩ := Prod.mk.inj ht |>.imp_right Prod.mk.inj
    have hij : I = J := by
      apply Subtype.ext
      exact (erase_order _ e).symm.trans (by rw [h₀,h₁,h₂,erase_order])
    subst J
    have hef : e = f := by
      apply Equiv.ext
      intro i
      apply Subtype.ext
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
    subst f
    rfl
  · rintro ⟨⟨x,y,z⟩,hxy,hxz,hyz,hb⟩
    change x ≠ y at hxy
    change x ≠ z at hxz
    change y ≠ z at hyz
    let I := ({x,y,z} : Finset (Fin k))
    have hi : I.card = 3 := card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩
    let w : Fin 3 → ↥I := ![⟨x,by simp [I]⟩,⟨y,by simp [I]⟩,⟨z,by simp [I]⟩]
    have hs : Function.Surjective w := by
      rintro ⟨a,ha⟩
      simp only [I,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    let e := Equiv.ofBijective w ((Fintype.bijective_iff_surjective_and_card w).mpr
      ⟨hs,by rw [Fintype.card_fin,Fintype.card_coe,hi]⟩)
    have hi' : I ∈ badSets q A := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,hi⟩,mt (triple q A I e).mp hb⟩
    exact ⟨⟨⟨I,hi'⟩,e⟩,rfl⟩

-- Each unordered nonhomogeneous triple admits exactly six orderings.
theorem bad_card (q : PlanePt) (A : Fin k → Set PlanePt) :
    Nat.card (badOrder q A) = 6 * (badSets q A).card := by
  classical
  have h (I : ↥(badSets q A)) : Nat.card (Fin 3 ≃ ↥I.val) = 6 := by
    have hI := (mem_powersetCard.mp (mem_filter.mp I.property).1).2
    rw [Nat.card_eq_fintype_card,Fintype.card_equiv (equivFinOfCardEq hI).symm,Fintype.card_fin]
    decide
  rw [← Nat.card_congr (Equiv.ofBijective _ (label_bij q A)),Nat.card_sigma]
  simp only [h,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,mul_comm]

theorem triple_bound (q : PlanePt) (A : Fin k → Set PlanePt) (ε : ℝ) :
    ((badSets q A).card : ℝ) ≤ ε * (k.choose 3 : ℝ) ↔
    (Nat.card (badOrder q A) : ℝ) ≤ ε * ((k*(k-1)*(k-2) : ℕ) : ℝ) := by
  have hk : k*(k-1)*(k-2) = 6 * k.choose 3 := by
    rw [show 6 = Nat.factorial 3 by decide,← Nat.descFactorial_eq_factorial_mul_choose]
    simp [Nat.descFactorial_succ]
    ring
  rw [bad_card,hk,Nat.cast_mul,Nat.cast_mul]
  push_cast
  rw [mul_left_comm ε, mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<6)]

theorem solution : Audit.A3555.claim_22 ↔ Audit.A3555s22.claim_1 := by
  constructor
  · intro h ε k hε hk μ hm hl q
    letI : IsFiniteMeasure μ := ⟨hm⟩
    obtain ⟨A,hA,hd,hu,he,hb⟩ := h ε hε k hk μ inferInstance ((line_null μ).mpr hl) q
    exact ⟨A,hA,fun i j hij => Set.disjoint_iff_inter_eq_empty.mp (hd hij),hu,
      (parts_eq μ A hA hd hu).mp he,(triple_bound q A ε).mp hb⟩
  · intro h ε hε k hk μ hm hl q
    obtain ⟨A,hA,hd,hu,he,hb⟩ := h ε k hε hk μ (measure_lt_top _ _) ((line_null μ).mp hl) q
    have hp : Pairwise (Function.onFun Disjoint A) :=
      fun i j hij => Set.disjoint_iff_inter_eq_empty.mpr (hd i j hij)
    exact ⟨A,hA,hp,hu,(parts_eq μ A hA hp hu).mpr he,(triple_bound q A ε).mpr hb⟩

end Sub.S3555s22
