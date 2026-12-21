import Mathlib
import Audit.A8692

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9251

open Audit.A8692

theorem prove_claim_1 : claim_1 := by
  intro p X hne hclosed hconv x_t g γ hγ
  set z : EuclideanSpace ℝ (Fin p) := x_t - (1 / γ) • g with hz
  have hγ' : γ ≠ 0 := ne_of_gt hγ

  have hφ : ∀ x : EuclideanSpace ℝ (Fin p),
      inner ℝ g (x - x_t) + (γ / 2) * ‖x - x_t‖ ^ 2
        = (γ / 2) * ‖x - z‖ ^ 2 - ‖g‖ ^ 2 / (2 * γ) := by
    intro x
    have hxz : x - z = (x - x_t) + (1 / γ) • g := by
      rw [hz]
      module
    rw [hxz, norm_add_sq_real]
    have hinner : inner ℝ (x - x_t) ((1 / γ) • g)
        = (1 / γ) * inner ℝ g (x - x_t) := by
      rw [inner_smul_right, real_inner_comm (x - x_t) g]
    have hnorm : ‖(1 / γ) • g‖ ^ 2 = (1 / γ) ^ 2 * ‖g‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hγ)]
      ring
    rw [hinner, hnorm]
    field_simp
    ring

  have hsq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a ^ 2 ≤ b ^ 2 ↔ a ≤ b) := by
    intro a b ha hb
    constructor
    · intro h
      by_contra hcon
      have hcon : b < a := lt_of_not_ge hcon
      have hpos : 0 < (a - b) * (a + b) :=
        mul_pos (sub_pos.mpr hcon) (by linarith)
      nlinarith
    · intro h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show (0:ℝ) ≤ a + b by linarith)]
  have hequiv : ∀ y : EuclideanSpace ℝ (Fin p),
      IsMinimizerOn X
          (fun x => inner ℝ g (x - x_t) + (γ / 2) * ‖x - x_t‖ ^ 2) y
        ↔ IsProj X z y := by
    intro y
    constructor
    · rintro ⟨hyX, hy⟩
      refine ⟨hyX, fun x hx => ?_⟩
      have h := hy x hx
      simp only [] at h
      rw [hφ y, hφ x] at h
      have h2 : ‖y - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
        have hγ2 : (0 : ℝ) < γ / 2 := by linarith
        nlinarith [h, hγ2]
      exact (hsq _ _ (norm_nonneg _) (norm_nonneg _)).mp h2
    · rintro ⟨hyX, hy⟩
      refine ⟨hyX, fun x hx => ?_⟩
      have h := hy x hx
      have h2 : ‖y - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 :=
        (hsq _ _ (norm_nonneg _) (norm_nonneg _)).mpr h
      show inner ℝ g (y - x_t) + (γ / 2) * ‖y - x_t‖ ^ 2
          ≤ inner ℝ g (x - x_t) + (γ / 2) * ‖x - x_t‖ ^ 2
      rw [hφ y, hφ x]
      have hγ2 : (0 : ℝ) < γ / 2 := by linarith
      nlinarith [h2, hγ2]

  obtain ⟨v, hvX, hv⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv z
  have hvproj : IsProj X z v := by
    refine ⟨hvX, fun x hx => ?_⟩
    haveI : Nonempty X := hne.to_subtype
    have h := ciInf_le (f := fun w : X => ‖z - (w : EuclideanSpace ℝ (Fin p))‖)
      ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨x, hx⟩
    rw [← hv] at h
    calc ‖v - z‖ = ‖z - v‖ := norm_sub_rev v z
      _ ≤ ‖z - x‖ := h
      _ = ‖x - z‖ := norm_sub_rev z x

  have huniq : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin p),
      IsProj X z y₁ → IsProj X z y₂ → y₁ = y₂ := by
    intro y₁ y₂ h₁ h₂
    have hdist : ‖y₁ - z‖ = ‖y₂ - z‖ :=
      le_antisymm (h₁.2 y₂ h₂.1) (h₂.2 y₁ h₁.1)
    set m : EuclideanSpace ℝ (Fin p) := (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂
      with hm
    have hmX : m ∈ X :=
      hconv h₁.1 h₂.1 (by norm_num) (by norm_num) (by norm_num)
    have hmid : ‖y₁ - z‖ ≤ ‖m - z‖ := h₁.2 m hmX
    have hmz : m - z = (1 / 2 : ℝ) • ((y₁ - z) + (y₂ - z)) := by
      rw [hm]
      module
    have hpara : ‖(y₁ - z) + (y₂ - z)‖ ^ 2
        = 2 * ‖y₁ - z‖ ^ 2 + 2 * ‖y₂ - z‖ ^ 2 - ‖y₁ - y₂‖ ^ 2 := by
      have hsub : (y₁ - z) - (y₂ - z) = y₁ - y₂ := by abel
      have hadd := norm_add_sq_real (y₁ - z) (y₂ - z)
      have hsub' := norm_sub_sq_real (y₁ - z) (y₂ - z)
      rw [hsub] at hsub'
      linarith
    have hmsq : ‖m - z‖ ^ 2
        = ‖y₁ - z‖ ^ 2 - ‖y₁ - y₂‖ ^ 2 / 4 := by
      rw [hmz, norm_smul, Real.norm_eq_abs]
      rw [abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
      rw [mul_pow, hpara, ← hdist]
      ring
    have hle : ‖y₁ - z‖ ^ 2 ≤ ‖m - z‖ ^ 2 :=
      (hsq _ _ (norm_nonneg _) (norm_nonneg _)).mpr hmid
    rw [hmsq] at hle
    have hzero : ‖y₁ - y₂‖ ^ 2 ≤ 0 := by linarith
    have : ‖y₁ - y₂‖ = 0 := by
      have h1 : ‖y₁ - y₂‖ ^ 2 = 0 :=
        le_antisymm hzero (sq_nonneg _)
      exact pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num) |>.mp h1
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  refine ⟨⟨v, hvproj, fun y hy => huniq y v hy hvproj⟩,
    ⟨v, (hequiv v).mpr hvproj,
      fun y hy => huniq y v ((hequiv y).mp hy) hvproj⟩, ?_⟩
  intro x_hat x_tilde hhat htilde
  exact huniq x_hat x_tilde hhat ((hequiv x_tilde).mp htilde)

end Sub.S9251
