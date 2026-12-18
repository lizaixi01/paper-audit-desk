import Audit.A4765
import Audit.A4765s53

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6832

open scoped Classical

private lemma onTN_unit_iff (W : Audit.A4765.Bin ℝ)
    (T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
    (hclosed : Audit.A4765.closedOp (Set.Icc (0 : ℝ) 1) W)
    (heq : ∀ x y : Set.Icc (0 : ℝ) 1, (T x y).1 = W x.1 y.1) :
    Audit.A4765.onTN Audit.A4765.seg 1 W ↔ Audit.A4765s53.IsTNormUnit T := by
  change Audit.A4765.onTN (Set.Icc (0 : ℝ) 1) 1 W ↔ _
  constructor
  · rintro ⟨⟨_, hmono, hcomm, hassoc, _⟩, _, htop⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      rw [heq]
      exact htop x.1 x.2
    · intro x y z hyz
      rw [heq, heq]
      exact hmono x.1 x.2 y.1 y.2 z.1 z.2 hyz
    · intro x y
      apply Subtype.ext
      rw [heq, heq]
      exact hcomm x.1 x.2 y.1 y.2
    · intro x y z
      apply Subtype.ext
      rw [heq, heq, heq, heq]
      exact hassoc x.1 x.2 y.1 y.2 z.1 z.2
  · rintro ⟨htop, hmono, hcomm, hassoc⟩
    have hinf : ∀ x y : Set.Icc (0 : ℝ) 1, (T x y).1 ≤ x.1 ⊓ y.1 := fun x y => by
      have hx : (T x y).1 ≤ x.1 := by
        calc (T x y).1 ≤ (T x ⟨1, zero_le_one, le_rfl⟩).1 :=
              hmono x y ⟨1, zero_le_one, le_rfl⟩ y.2.2
          _ = (T ⟨1, zero_le_one, le_rfl⟩ x).1 := by rw [hcomm]
          _ = x.1 := by rw [htop]
      have hy : (T x y).1 ≤ y.1 := by
        calc (T x y).1 = (T y x).1 := by rw [hcomm]
          _ ≤ (T y ⟨1, zero_le_one, le_rfl⟩).1 :=
              hmono y x ⟨1, zero_le_one, le_rfl⟩ x.2.2
          _ = (T ⟨1, zero_le_one, le_rfl⟩ y).1 := by rw [hcomm]
          _ = y.1 := by rw [htop]
      exact le_inf hx hy
    refine ⟨⟨hclosed, ?_, ?_, ?_, ?_⟩, ⟨zero_le_one, le_rfl⟩, ?_⟩
    · intro x hx y hy z hz hyz
      rw [← heq ⟨x, hx⟩ ⟨y, hy⟩, ← heq ⟨x, hx⟩ ⟨z, hz⟩]
      exact hmono ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hyz
    · intro x hx y hy
      rw [← heq ⟨x, hx⟩ ⟨y, hy⟩, ← heq ⟨y, hy⟩ ⟨x, hx⟩, hcomm]
    · intro x hx y hy z hz
      have hxy : W x y ∈ Set.Icc (0 : ℝ) 1 := hclosed x hx y hy
      have hyz : W y z ∈ Set.Icc (0 : ℝ) 1 := hclosed y hy z hz
      have h1 : (⟨W x y, hxy⟩ : Set.Icc (0 : ℝ) 1) = T ⟨x, hx⟩ ⟨y, hy⟩ :=
        Subtype.ext (heq ⟨x, hx⟩ ⟨y, hy⟩).symm
      have h2 : (⟨W y z, hyz⟩ : Set.Icc (0 : ℝ) 1) = T ⟨y, hy⟩ ⟨z, hz⟩ :=
        Subtype.ext (heq ⟨y, hy⟩ ⟨z, hz⟩).symm
      rw [← heq ⟨W x y, hxy⟩ ⟨z, hz⟩, ← heq ⟨x, hx⟩ ⟨W y z, hyz⟩, h1, h2, hassoc]
    · intro x hx y hy
      rw [← heq ⟨x, hx⟩ ⟨y, hy⟩]
      exact hinf ⟨x, hx⟩ ⟨y, hy⟩
    · intro x hx
      rw [← heq ⟨1, zero_le_one, le_rfl⟩ ⟨x, hx⟩, htop]

theorem solution : Audit.A4765.claim_53 ↔ Audit.A4765s53.claim_1 := by
  constructor
  · intro h T hT
    let W : Audit.A4765.Bin ℝ := fun x y =>
      if hx : x ∈ Set.Icc (0 : ℝ) 1 then
        if hy : y ∈ Set.Icc (0 : ℝ) 1 then
          (T ⟨x, hx⟩ ⟨y, hy⟩).1
        else 0
      else 0
    have hWeq : ∀ x y : Set.Icc (0 : ℝ) 1, (T x y).1 = W x.1 y.1 := fun x y => by
      simp only [W, x.2, y.2, ↓reduceDIte]
    have hWcl : Audit.A4765.closedOp (Set.Icc (0 : ℝ) 1) W := fun x hx y hy => by
      rw [← hWeq ⟨x, hx⟩ ⟨y, hy⟩]
      exact (T ⟨x, hx⟩ ⟨y, hy⟩).2
    have hWtn : Audit.A4765.onTN Audit.A4765.seg 1 W :=
      (onTN_unit_iff W T hWcl hWeq).mpr hT
    have hcont : ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := (h W hWtn).2
    apply continuous_induced_rng.mpr
    have hfun : (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => (T p.1 p.2).1) =
        (fun p : ℝ × ℝ => W p.1 p.2) ∘
          (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => (p.1.1, p.2.1)) := by
      funext p
      exact hWeq p.1 p.2
    change Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => (T p.1 p.2).1)
    rw [hfun]
    exact hcont.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun p => ⟨p.1.2, p.2.2⟩)
  · intro h W hW
    refine ⟨isCompact_Icc, ?_⟩
    let T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
      fun x y => ⟨W x.1 y.1, hW.1.1 x.1 x.2 y.1 y.2⟩
    have hT : Audit.A4765s53.IsTNormUnit T :=
      (onTN_unit_iff W T hW.1.1 (fun _ _ => rfl)).mp hW
    have hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => T p.1 p.2) :=
      h T hT
    change ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    rw [continuousOn_iff_continuous_restrict]
    let e : ↥(Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) →
        Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 :=
      fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
    have he : Continuous e :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk fun p => p.2.1).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => p.2.2)
    exact continuous_subtype_val.comp (hcont.comp he)

end Sub.S6832
