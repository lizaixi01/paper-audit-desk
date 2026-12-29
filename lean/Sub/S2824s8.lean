import Mathlib
import Audit.A2824
import Audit.A2824s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2824s8

open Audit.A2824s8

private theorem lipOne {X Y : Type} [MetricSpace X] [MetricSpace Y] (f : X → Y) :
    LipschitzWith 1 f ↔ ∀ x y, dist (f x) (f y) ≤ dist x y := by
  simp only [lipschitzWith_iff_dist_le_mul, NNReal.coe_one, one_mul]

private theorem sameHull {X Y : Type} [MetricSpace X] [MetricSpace Y] (f : X → Y) :
    Audit.A2824.IsInjectiveHull f ↔ IsInjectiveHull f := by
  simp only [Audit.A2824.IsInjectiveHull, Audit.A2824.IsEssentialEmbedding,
    Audit.A2824.IsInjectiveMetric, IsInjectiveHull, IsEssentialEmbedding, IsInjectiveMetric, lipOne]

private def First {X E : Type} [MetricSpace X] [MetricSpace E] (e : X → E) : Prop :=
    (∀ L : E → E, LipschitzWith 1 L → (∀ x, L (e x) = e x) → L = id) ∧
    Audit.A2824.IsInjectiveHull e ∧
    (∀ (Y : Type) [MetricSpace Y] (i : X → Y), Audit.A2824.IsInjectiveHull i →
      ∃! I : E ≃ᵢ Y, ∀ x : X, I (e x) = i x)

private def Second {X E : Type} [MetricSpace X] [MetricSpace E] (e : X → E) : Prop :=
    (∀ L : E → E, (∀ x y, dist (L x) (L y) ≤ dist x y) → (∀ x, L (e x) = e x) → L = id) ∧
    IsInjectiveHull e ∧
    (∀ (Y : Type) [MetricSpace Y] (i : X → Y), IsInjectiveHull i →
      ∃! I : E → Y, Isometry I ∧ Function.Surjective I ∧ I ∘ e = i)

private noncomputable def asIso {E Y : Type} [MetricSpace E] [MetricSpace Y] (f : E → Y)
    (a : Isometry f) (b : Function.Surjective f) : E ≃ᵢ Y :=
  ⟨Equiv.ofBijective f ⟨a.injective,b⟩,a⟩

private theorem form {X E : Type} [MetricSpace X] [MetricSpace E] (e : X → E) :
    First e ↔ Second e := by
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨fun L h => a L ((lipOne L).mpr h), (sameHull e).mp b, ?_⟩
    intro Y _ i hi
    obtain ⟨I,hI,u⟩ := c Y i ((sameHull i).mpr hi)
    refine ⟨I,⟨I.isometry, I.surjective, funext hI⟩,?_⟩
    rintro f ⟨iso,sur,face⟩
    exact congrArg (fun J : E ≃ᵢ Y => (J : E → Y))
      (u (asIso f iso sur) (fun x => congrFun face x))
  · rintro ⟨a,b,c⟩
    refine ⟨fun L h => a L ((lipOne L).mp h), (sameHull e).mpr b, ?_⟩
    intro Y _ i hi
    obtain ⟨f,⟨iso,sur,face⟩,u⟩ := c Y i ((sameHull i).mp hi)
    refine ⟨asIso f iso sur,fun x => congrFun face x,?_⟩
    intro I hI
    exact IsometryEquiv.ext (fun x => congrFun (u I ⟨I.isometry,I.surjective,funext hI⟩) x)

private theorem anyIso {X Y : Type} [MetricSpace X] [MetricSpace Y] [Subsingleton X]
    (f : X → Y) : Isometry f := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [Subsingleton.elim y x,dist_self,dist_self]

private theorem emptyHull {X E : Type} [MetricSpace X] [MetricSpace E]
    [IsEmpty X] [Subsingleton E] (e : X → E) (p : E) : Second e := by
  refine ⟨fun _ _ _ => funext fun _ => Subsingleton.elim _ _,⟨⟨anyIso e,?_⟩,?_⟩,?_⟩
  · exact fun _ _ h _ _ => anyIso h
  · intro B _ S f _
    refine ⟨fun _ => p,?_,fun _ => Subsingleton.elim _ _⟩
    exact fun u v => by simpa using (dist_nonneg (x := u) (y := v))
  · intro Y _ i h
    have h' := h.1.2 Unit (fun _ => ()) (fun x y => by simpa using
      (dist_nonneg (x := x) (y := y))) (anyIso _)
    haveI : Subsingleton Y := ⟨fun _ _ => h'.injective rfl⟩
    let z : (∅ : Set Unit) → Y := fun x => (Set.notMem_empty x.1 x.2).elim
    obtain ⟨g,_,_⟩ := h.2 Unit ∅ z (fun x => (Set.notMem_empty x.1 x.2).elim)
    refine ⟨fun _ => g (),⟨anyIso _,fun _ => ⟨p,Subsingleton.elim _ _⟩,?_⟩,?_⟩
    · exact funext fun _ => Subsingleton.elim _ _
    · exact fun _ _ => funext fun _ => Subsingleton.elim _ _

private theorem compareNonempty (X : Type) [MetricSpace X] [Nonempty X] :
    First (Audit.A2824.embedX X) ↔ Second (canonicalEmbedding X) := by
  let m : MetricSpace (ExtremalFunctions X) :=
    Audit.A2824.instMetricSpaceExtremalSpace (X := X)
  have mEq : m = (inferInstance : MetricSpace (ExtremalFunctions X)) :=
    MetricSpace.ext rfl
  have eEq : (Audit.A2824.embedX X : X → ExtremalFunctions X) = canonicalEmbedding X := by
    funext x
    apply Subtype.ext
    funext y
    exact dist_comm y x
  change @First X (ExtremalFunctions X) _ m (Audit.A2824.embedX X) ↔ _
  rw [mEq,eEq]
  exact form _

theorem solution : Audit.A2824.claim_8 ↔ Audit.A2824s8.claim_1 := by
  constructor
  · intro h X _
    cases isEmpty_or_nonempty X with
    | inr hX =>
      letI := hX
      exact (compareNonempty X).mp (h X)
    | inl hX =>
      letI := hX
      haveI : Subsingleton (ExtremalFunctions X) :=
        ⟨fun _ _ => Subtype.ext (funext fun x => isEmptyElim x)⟩
      have p : ExtremalFunctions X :=
        ⟨fun _ => 0,fun x => isEmptyElim x,fun _ _ _ => funext fun x => isEmptyElim x⟩
      exact emptyHull (canonicalEmbedding X) p
  · intro h X _ _
    exact (compareNonempty X).mpr (h X)

end Sub.S2824s8
