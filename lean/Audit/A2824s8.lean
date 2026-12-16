import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s8

def InD (X : Type) [MetricSpace X] (f : X → ℝ) : Prop :=
  ∀ x y : X, dist x y ≤ f x + f y

def IsExtremal (X : Type) [MetricSpace X] (f : X → ℝ) : Prop :=
  InD X f ∧ ∀ g : X → ℝ, InD X g → (∀ x : X, g x ≤ f x) → g = f

def ExtremalFunctions (X : Type) [MetricSpace X] : Type :=
  {f : X → ℝ // IsExtremal X f}

theorem extremal_nonneg {X : Type} [MetricSpace X] {f : X → ℝ} (hf : IsExtremal X f) (x : X) :
    0 ≤ f x := by
  have h := hf.1 x x
  simp at h
  linarith

theorem extremal_one_lip_le {X : Type} [MetricSpace X] {f : X → ℝ} (hf : IsExtremal X f)
    (x y : X) : f x ≤ dist x y + f y := by
  let g : X → ℝ := fun z => min (f z) (dist z y + f y)
  have hg : InD X g := by
    intro z₁ z₂
    by_cases h1 : f z₁ ≤ dist z₁ y + f y <;> by_cases h2 : f z₂ ≤ dist z₂ y + f y
    · simp only [g, min_eq_left h1, min_eq_left h2]
      exact hf.1 z₁ z₂
    · simp only [g, min_eq_left h1, min_eq_right (le_of_not_ge h2)]
      have htri := dist_triangle z₁ y z₂
      have hcomm := dist_comm y z₂
      have hzy := hf.1 z₁ y
      linarith
    · simp only [g, min_eq_right (le_of_not_ge h1), min_eq_left h2]
      have htri := dist_triangle z₁ y z₂
      have hcomm := dist_comm z₁ y
      have hzy := hf.1 y z₂
      linarith
    · simp only [g, min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)]
      have htri := dist_triangle z₁ y z₂
      have hcomm := dist_comm y z₂
      have hfy := extremal_nonneg hf y
      linarith
  have hle : ∀ z : X, g z ≤ f z := fun z => min_le_left _ _
  have heq : g = f := hf.2 g hg hle
  have hx : f x = g x := congrFun heq.symm x
  rw [hx]
  exact min_le_right _ _

theorem extremal_abs_sub_dist_le {X : Type} [MetricSpace X] {f : X → ℝ} (hf : IsExtremal X f)
    (x y : X) : |f x - dist x y| ≤ f y := by
  rw [abs_le]
  constructor
  · have h := hf.1 x y
    linarith
  · have h := extremal_one_lip_le hf x y
    linarith

theorem extremal_bddAbove {X : Type} [MetricSpace X] (f g : ExtremalFunctions X) :
    BddAbove (Set.range (fun x : X => |f.1 x - g.1 x|)) := by
  by_cases hX : Nonempty X
  · obtain ⟨y⟩ := hX
    refine ⟨f.1 y + g.1 y, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h1 := extremal_abs_sub_dist_le f.2 x y
    have h2 := extremal_abs_sub_dist_le g.2 x y
    have htri := abs_sub_le (f.1 x) (dist x y) (g.1 x)
    rw [abs_sub_comm (dist x y) (g.1 x)] at htri
    linarith
  · rw [Set.range_eq_empty_iff.mpr (not_nonempty_iff.mp hX)]
    exact bddAbove_empty

noncomputable instance {X : Type} [MetricSpace X] : MetricSpace (ExtremalFunctions X) where
  dist f g := sSup (Set.range (fun x : X => |f.1 x - g.1 x|))
  dist_self f := by
    by_cases hX : Nonempty X
    · have hr : Set.range (fun x : X => |f.1 x - f.1 x|) = {0} := by
        ext r
        simp only [sub_self, abs_zero, Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · intro hr; subst hr; exact ⟨hX.some, rfl⟩
      rw [hr, csSup_singleton]
    · haveI := not_nonempty_iff.mp hX
      simp [Set.range_eq_empty]
  dist_comm f g := by
    simp only [abs_sub_comm]
  dist_triangle f g h := by
    by_cases hX : Nonempty X
    · haveI := hX
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨x, rfl⟩
      have h1 : |f.1 x - g.1 x| ≤ sSup (Set.range (fun z : X => |f.1 z - g.1 z|)) :=
        le_csSup (extremal_bddAbove f g) ⟨x, rfl⟩
      have h2 : |g.1 x - h.1 x| ≤ sSup (Set.range (fun z : X => |g.1 z - h.1 z|)) :=
        le_csSup (extremal_bddAbove g h) ⟨x, rfl⟩
      have h3 := abs_sub_le (f.1 x) (g.1 x) (h.1 x)
      linarith
    · haveI := not_nonempty_iff.mp hX
      simp [Set.range_eq_empty]
  eq_of_dist_eq_zero {f g} h := by
    apply Subtype.ext
    funext x
    have hle : |f.1 x - g.1 x| ≤ sSup (Set.range (fun z : X => |f.1 z - g.1 z|)) :=
      le_csSup (extremal_bddAbove f g) ⟨x, rfl⟩
    rw [h] at hle
    have h0 : |f.1 x - g.1 x| = 0 := le_antisymm hle (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)

def canonicalEmbedding (X : Type) [MetricSpace X] : X → ExtremalFunctions X :=
  fun y => ⟨fun x => dist y x, by
    refine ⟨?_, ?_⟩
    · intro x₁ x₂
      exact dist_triangle_left x₁ x₂ y
    · intro g hg hle
      funext x
      have hy0 : g y ≤ 0 := by simpa using hle y
      have hy1 : 0 ≤ g y := by
        have h := hg y y
        simp at h
        linarith
      have hy : g y = 0 := le_antisymm hy0 hy1
      have hgx : dist y x ≤ g x := by
        have h := hg y x
        linarith
      exact le_antisymm (hle x) hgx⟩

def IsInjectiveMetric (X : Type) [MetricSpace X] : Prop :=
  ∀ (B : Type) [MetricSpace B] (A : Set B) (f : A → X),
    (∀ a₁ a₂ : A, dist (f a₁) (f a₂) ≤ dist a₁ a₂) →
    ∃ g : B → X, (∀ b₁ b₂ : B, dist (g b₁) (g b₂) ≤ dist b₁ b₂) ∧ ∀ a : A, g a = f a

def IsEssentialEmbedding {X Y : Type} [MetricSpace X] [MetricSpace Y] (i : X → Y) : Prop :=
  Isometry i ∧
  ∀ (Z : Type) [MetricSpace Z] (h : Y → Z),
    (∀ y₁ y₂ : Y, dist (h y₁) (h y₂) ≤ dist y₁ y₂) →
    Isometry (h ∘ i) →
    Isometry h

def IsInjectiveHull {X Y : Type} [MetricSpace X] [MetricSpace Y] (i : X → Y) : Prop :=
  IsEssentialEmbedding i ∧ IsInjectiveMetric Y

def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X],
    (∀ L : ExtremalFunctions X → ExtremalFunctions X,
      (∀ f g : ExtremalFunctions X, dist (L f) (L g) ≤ dist f g) →
      (∀ x : X, L (canonicalEmbedding X x) = canonicalEmbedding X x) →
      L = id) ∧
    IsInjectiveHull (canonicalEmbedding X) ∧
    (∀ (Y : Type) [MetricSpace Y] (i : X → Y),
      IsInjectiveHull i →
      ∃! I : ExtremalFunctions X → Y,
        Isometry I ∧ Function.Surjective I ∧ I ∘ canonicalEmbedding X = i)

end Audit.A2824s8
