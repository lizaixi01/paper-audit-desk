import Mathlib
import Audit.A3450
import Audit.A3450s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s3

open Audit.A3450s3
universe u v

private def statement (X : Type*) [Fintype X] : Prop :=
  ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ μ ν : X → ℝ, (∀ x, 0 ≤ μ x) → (∀ x, 0 ≤ ν x) →
  ∀ n : (X → ℝ) → ℝ, IsNormOn n →
  (∀ φ, dualNorm n φ ≤ η⁻¹ → avgInner (μ - ν) (positivePart φ) ≤ ε) →
  ∀ f, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ μ x) →
  ∃ g : X → ℝ, (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ ν x) ∧ n ((1 + ε)⁻¹ • f - g) ≤ η

private theorem pairing {X : Type*} {Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (f g : X → ℝ) : avgInner (f ∘ e.symm) (g ∘ e.symm) = avgInner f g := by
  unfold avgInner
  rw [Fintype.card_congr e]
  congr 1
  apply Fintype.sum_equiv e.symm
  intro x
  rfl

private theorem dual {X : Type*} {Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (n : (Y → ℝ) → ℝ) (φ : X → ℝ) :
    dualNorm n (φ ∘ e.symm) = dualNorm (fun f => n (f ∘ e.symm)) φ := by
  unfold dualNorm
  congr 1
  ext a
  constructor
  · rintro ⟨v, hv, h⟩
    have ht : (v ∘ e) ∘ e.symm = v := by funext y; simp
    refine ⟨v ∘ e, by change n ((v ∘ e) ∘ e.symm) ≤ 1; rw [ht]; exact hv, ?_⟩
    rw [← pairing e, ht]
    exact h
  · rintro ⟨v, hv, h⟩
    exact ⟨v ∘ e.symm, hv, by rw [pairing]; exact h⟩

private theorem transfer {X : Type*} {Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (h : statement X) : statement Y := by
  intro ε η he ht μ ν hm hn n hN ha f hf hf'
  let m := fun g : X → ℝ => n (g ∘ e.symm)
  have hM : IsNormOn m := by
    refine ⟨fun v => hN.1 _, ?_, fun a v => hN.2.2.1 a (v ∘ e.symm),
      fun v w => hN.2.2.2 (v ∘ e.symm) (w ∘ e.symm)⟩
    intro v
    change n (v ∘ e.symm) = 0 ↔ v = 0
    rw [hN.2.1]
    constructor
    · intro hz
      funext x
      simpa using congrFun hz (e x)
    · rintro rfl
      rfl
  have hb : ∀ φ, dualNorm m φ ≤ η⁻¹ → avgInner (μ ∘ e - ν ∘ e) (positivePart φ) ≤ ε := by
    intro φ hφ
    have hu := ha (φ ∘ e.symm) (by rw [dual]; exact hφ)
    rw [← pairing e]
    have hmn : (μ ∘ e - ν ∘ e) ∘ e.symm = μ - ν := by funext x; simp
    rw [hmn]
    exact hu
  obtain ⟨g, hg, hg', hi⟩ := h ε η he ht (μ ∘ e) (ν ∘ e) (fun x => hm _) (fun x => hn _)
    m hM hb (f ∘ e) (fun x => hf _) (fun x => hf' _)
  refine ⟨g ∘ e.symm, fun x => hg _, ?_, ?_⟩
  · intro x
    simpa using hg' (e.symm x)
  · have hx : ((1 + ε)⁻¹ • (f ∘ e) - g) ∘ e.symm =
        (1 + ε)⁻¹ • f - g ∘ e.symm := by funext x; simp
    rw [← hx]
    exact hi

private theorem narrow : Audit.A3450.claim_3 ↔ ∀ (X : Type) [Fintype X], statement X := by
  constructor
  · intro h X _ ε η he ht μ ν hm hn n hN ha f hf hf'
    let N : Seminorm ℝ (X → ℝ) := Seminorm.of n hN.2.2.2
      (fun a v => by rw [Real.norm_eq_abs]; exact hN.2.2.1 a v)
    obtain ⟨g, hg, hi⟩ := h X ε η he ht μ ν hm hn N (fun v => (hN.2.1 v).mp)
      ha f (fun x => ⟨hf x, hf' x⟩)
    exact ⟨g, fun x => (hg x).1, fun x => (hg x).2, hi⟩
  · intro h X _ ε η he ht μ ν hm hn N hN ha f hf
    have hc : IsNormOn N := by
      refine ⟨apply_nonneg N, fun v => ⟨hN v, ?_⟩, ?_, map_add_le_add N⟩
      · rintro rfl
        exact map_zero N
      · intro a v
        rw [map_smul_eq_mul, Real.norm_eq_abs]
    obtain ⟨g, hg, hg', hi⟩ := h X ε η he ht μ ν hm hn N hc ha f
      (fun x => (hf x).1) (fun x => (hf x).2)
    exact ⟨g, fun x => ⟨hg x, hg' x⟩, hi⟩

theorem solution : Audit.A3450.claim_3 ↔ Audit.A3450s3.claim_1.{u} := by
  rw [narrow]
  constructor
  · intro h Y _
    exact transfer (Fintype.equivFin Y).symm (h _)
  · intro h X _
    exact transfer (Equiv.ulift : ULift.{u} X ≃ X) (h _)

end Sub.S3450s3
