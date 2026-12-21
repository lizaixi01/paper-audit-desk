import Mathlib
import Audit.A2587
import Audit.A2587s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2587s4

theorem solution : Audit.A2587.claim_4 ↔ Audit.A2587s4.claim_1 := by
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 :=
    fun x => ⟨max 0 (min x 1), le_max_left 0 (min x 1),
      max_le zero_le_one (min_le_right x 1)⟩
  have clamp_val : ∀ {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1), (clamp x).1 = x := by
    intro x hx
    change max 0 (min x 1) = x
    rw [min_eq_left hx.2, max_eq_right hx.1]
  let lift : (Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) → ℝ → ℝ → ℝ :=
    fun G x y => (G (clamp x) (clamp y)).1
  have lift_val : ∀ (G : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
      {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1),
      lift G x y = (G ⟨x, hx⟩ ⟨y, hy⟩).1 := by
    intro G x y hx hy
    have hcx : clamp x = ⟨x, hx⟩ := Subtype.ext (clamp_val hx)
    have hcy : clamp y = ⟨y, hy⟩ := Subtype.ext (clamp_val hy)
    change (G (clamp x) (clamp y)).1 = (G ⟨x, hx⟩ ⟨y, hy⟩).1
    rw [hcx, hcy]
  have mul_mem : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      a * b ∈ Set.Icc (0 : ℝ) 1 := by
    intro a b ha hb
    exact (Audit.A2587s4.unitMul ⟨a, ha⟩ ⟨b, hb⟩).2
  have isTNorm_lift : ∀ (T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1),
      Audit.A2587s4.IsTNorm T → Audit.A2587.IsTNorm (lift T) := by
    intro T hT
    rcases hT with ⟨hsym, hassoc, hmono, hone⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y hx hy
      rw [lift_val T hx hy]
      exact (T ⟨x, hx⟩ ⟨y, hy⟩).2
    · intro x y hx hy
      rw [lift_val T hx hy, lift_val T hy hx]
      exact congrArg Subtype.val (hsym ⟨x, hx⟩ ⟨y, hy⟩)
    · intro x y z hx hy hz
      have hyz : lift T y z ∈ Set.Icc (0 : ℝ) 1 := by
        rw [lift_val T hy hz]; exact (T ⟨y, hy⟩ ⟨z, hz⟩).2
      have hxy : lift T x y ∈ Set.Icc (0 : ℝ) 1 := by
        rw [lift_val T hx hy]; exact (T ⟨x, hx⟩ ⟨y, hy⟩).2
      rw [lift_val T hx hyz, lift_val T hxy hz]
      have h1 : (⟨lift T y z, hyz⟩ : Set.Icc (0 : ℝ) 1) = T ⟨y, hy⟩ ⟨z, hz⟩ :=
        Subtype.ext (lift_val T hy hz)
      have h2 : (⟨lift T x y, hxy⟩ : Set.Icc (0 : ℝ) 1) = T ⟨x, hx⟩ ⟨y, hy⟩ :=
        Subtype.ext (lift_val T hx hy)
      rw [h1, h2]
      exact congrArg Subtype.val (hassoc ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩)
    · intro x y z hx hy hz hyz
      rw [lift_val T hx hy, lift_val T hx hz]
      exact hmono ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hyz
    · intro x hx
      have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      rw [lift_val T hx h1]
      exact congrArg Subtype.val (hone ⟨x, hx⟩)
  have gph_lift : ∀ (T F : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1),
      Audit.A2587s4.IsGenPseudoHomog T F → Audit.A2587.GenPseudoHomog (lift T) (lift F) := by
    intro T F h
    refine ⟨isTNorm_lift T h.1, ?_, ?_⟩
    · intro x y hx hy
      rw [lift_val F hx hy]
      exact (F ⟨x, hx⟩ ⟨y, hy⟩).2
    · intro x y lam hx hy hlam
      have hlx : lam * x ∈ Set.Icc (0 : ℝ) 1 := mul_mem hlam hx
      have hly : lam * y ∈ Set.Icc (0 : ℝ) 1 := mul_mem hlam hy
      have htxy : lift T x y ∈ Set.Icc (0 : ℝ) 1 := by
        rw [lift_val T hx hy]; exact (T ⟨x, hx⟩ ⟨y, hy⟩).2
      rw [lift_val T hlx hly, lift_val F hlam htxy]
      have h1 : (⟨lift T x y, htxy⟩ : Set.Icc (0 : ℝ) 1) = T ⟨x, hx⟩ ⟨y, hy⟩ :=
        Subtype.ext (lift_val T hx hy)
      rw [h1]
      exact congrArg Subtype.val (h.2 ⟨x, hx⟩ ⟨y, hy⟩ ⟨lam, hlam⟩)
  have isTNorm_res : ∀ (T : ℝ → ℝ → ℝ) (hT : Audit.A2587.IsTNorm T),
      Audit.A2587s4.IsTNorm (fun x y : Set.Icc (0 : ℝ) 1 => ⟨T x.1 y.1, hT.1 x.1 y.1 x.2 y.2⟩) := by
    intro T hT
    rcases hT with ⟨hmem, hsym, hassoc, hmono, hone⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      exact Subtype.ext (hsym x.1 y.1 x.2 y.2)
    · intro x y z
      exact Subtype.ext (hassoc x.1 y.1 z.1 x.2 y.2 z.2)
    · intro x y z hyz
      exact hmono x.1 y.1 z.1 x.2 y.2 z.2 hyz
    · intro x
      exact Subtype.ext (hone x.1 x.2)
  have gph_res : ∀ (T F : ℝ → ℝ → ℝ) (h : Audit.A2587.GenPseudoHomog T F),
      Audit.A2587s4.IsGenPseudoHomog
        (fun x y : Set.Icc (0 : ℝ) 1 => ⟨T x.1 y.1, h.1.1 x.1 y.1 x.2 y.2⟩)
        (fun x y : Set.Icc (0 : ℝ) 1 => ⟨F x.1 y.1, h.2.1 x.1 y.1 x.2 y.2⟩) := by
    intro T F h
    refine ⟨isTNorm_res T h.1, ?_⟩
    intro x y lam
    exact Subtype.ext (h.2.2 x.1 y.1 lam.1 x.2 y.2 lam.2)
  constructor
  · intro h4
    constructor
    · intro T F₁ F₂ h1 h2
      have hres := (h4 (lift T) (lift F₁) (gph_lift T F₁ h1)).1
        (lift F₁) (lift F₂) (gph_lift T F₁ h1).2.1 (gph_lift T F₂ h2).2.1
        (gph_lift T F₁ h1).2.2 (gph_lift T F₂ h2).2.2
      funext x y
      exact Subtype.ext (by
        have hx := hres x.1 y.1 x.2 y.2
        rwa [lift_val F₁ x.2 y.2, lift_val F₂ x.2 y.2] at hx)
    · intro T₁ T₂ F h1 h2
      have hres := (h4 (lift T₁) (lift F) (gph_lift T₁ F h1)).2
        (lift T₁) (lift T₂) (isTNorm_lift T₁ h1.1) (isTNorm_lift T₂ h2.1)
        (gph_lift T₁ F h1).2.2 (gph_lift T₂ F h2).2.2
      funext x y
      exact Subtype.ext (by
        have hx := hres x.1 y.1 x.2 y.2
        rwa [lift_val T₁ x.2 y.2, lift_val T₂ x.2 y.2] at hx)
  · intro h1 T F hTF
    constructor
    · intro F₁ F₂ hF1m hF2m hF1e hF2e x y hx hy
      have hg1 : Audit.A2587s4.IsGenPseudoHomog
          (fun a b => ⟨T a.1 b.1, hTF.1.1 a.1 b.1 a.2 b.2⟩)
          (fun a b => ⟨F₁ a.1 b.1, hF1m a.1 b.1 a.2 b.2⟩) :=
        gph_res T F₁ ⟨hTF.1, hF1m, hF1e⟩
      have hg2 : Audit.A2587s4.IsGenPseudoHomog
          (fun a b => ⟨T a.1 b.1, hTF.1.1 a.1 b.1 a.2 b.2⟩)
          (fun a b => ⟨F₂ a.1 b.1, hF2m a.1 b.1 a.2 b.2⟩) :=
        gph_res T F₂ ⟨hTF.1, hF2m, hF2e⟩
      have heq := h1.1 _ _ _ hg1 hg2
      exact congrArg
        (fun G : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 =>
          (G ⟨x, hx⟩ ⟨y, hy⟩).1) heq
    · intro T₁ T₂ hT1 hT2 hT1e hT2e x y hx hy
      have hg1 : Audit.A2587s4.IsGenPseudoHomog
          (fun a b => ⟨T₁ a.1 b.1, hT1.1 a.1 b.1 a.2 b.2⟩)
          (fun a b => ⟨F a.1 b.1, hTF.2.1 a.1 b.1 a.2 b.2⟩) :=
        gph_res T₁ F ⟨hT1, hTF.2.1, hT1e⟩
      have hg2 : Audit.A2587s4.IsGenPseudoHomog
          (fun a b => ⟨T₂ a.1 b.1, hT2.1 a.1 b.1 a.2 b.2⟩)
          (fun a b => ⟨F a.1 b.1, hTF.2.1 a.1 b.1 a.2 b.2⟩) :=
        gph_res T₂ F ⟨hT2, hTF.2.1, hT2e⟩
      have heq := h1.2 _ _ _ hg1 hg2
      exact congrArg
        (fun G : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 =>
          (G ⟨x, hx⟩ ⟨y, hy⟩).1) heq

end Sub.S2587s4
