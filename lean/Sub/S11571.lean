import Audit.A11510
import Audit.A11510s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11571

open Matrix Audit.A11510 Audit.A11510s1

private lemma block_iff {n m T : ℕ} (U : Matrix (Fin m) (Fin T) ℝ)
    (X : Matrix (Fin n) (Fin T) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin T) (Fin n) ℝ) :
    fromRows U X * G = fromRows K 1 ↔ feedbackCoefficients U X K G := by
  rw [fromRows_mul, fromRows_ext_iff]
  rfl

/-- Convert the two matrix identities to a pointwise closed-loop update. -/
private lemma pointwise {n m T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin m) (Fin T) ℝ)
    (X : Matrix (Fin n) (Fin T) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin T) (Fin n) ℝ) (hx : X * G = A + B * K) (hu : U * G = K) :
    ∀ v, A *ᵥ v + B *ᵥ (K *ᵥ v) = (X * G) *ᵥ v ∧ K *ᵥ v = (U * G) *ᵥ v := by
  intro v
  rw [hx, hu, add_mulVec, mulVec_mulVec]
  exact ⟨rfl, rfl⟩

-- [REPAIR] SAFE_GENERALIZATION: The second version admits unlinked samples.
-- Transfer both conclusions from the original on every genuine record.
-- Only for data outside that scope, solve the stacked equation columnwise.
private lemma to_samples (h : Audit.A11510.claim_1) : Audit.A11510s1.claim_1 := by
  classical
  intro n m T A B U X₀ X₁ hstep hr K
  by_cases recorded : ∃ (xd : ℕ → Fin n → ℝ) (ud : ℕ → Fin m → ℝ),
      (∀ t : Fin T, xd (t.val + 1) = A *ᵥ xd t.val + B *ᵥ ud t.val) ∧
      U = ctlColumns T ud ∧ X₀ = ctlColumns T xd ∧ X₁ = ctlColumns T (fun k => xd (k+1))
  · obtain ⟨xd, ud, hd, rfl, rfl, rfl⟩ := recorded
    obtain ⟨⟨G,hG⟩, hall⟩ := h n m T A B xd ud hd hr K
    refine ⟨⟨G, (block_iff _ _ _ _).mp hG⟩, fun g hg => ?_⟩
    obtain ⟨hx, hu, _⟩ := hall g ((block_iff _ _ _ _).mpr hg)
    exact ⟨hx, pointwise A B _ _ K g hx hu⟩
  · constructor
    · have hs : Function.Surjective (fromRows U X₀).mulVec :=
        mulVec_surjective_iff_rank_eq_card.mpr (by simp [hr, Nat.add_comm])
      let W := fromRows K (1 : Matrix (Fin n) (Fin n) ℝ)
      choose col hcol using fun j : Fin n => hs (fun i => W i j)
      refine ⟨Matrix.of (fun i j => col j i), (block_iff _ _ _ _).mp ?_⟩
      ext i j
      exact congrFun (hcol j) i
    · intro G hg
      obtain ⟨hu, h0⟩ := hg
      have hx : X₁ * G = A + B * K := by
        rw [hstep, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, h0, hu, Matrix.mul_one]
      exact ⟨hx, pointwise A B U X₁ K G hx hu⟩

private lemma to_record (h : Audit.A11510s1.claim_1) : Audit.A11510.claim_1 := by
  intro n m T A B xd ud hd U X₀ X₁ hr K
  have hstep : X₁ = A * X₀ + B * U := by
    ext i j
    exact congrFun (hd j) i
  obtain ⟨⟨G,hG⟩, hall⟩ := h n m T A B U X₀ X₁ hstep hr K
  refine ⟨⟨G, (block_iff _ _ _ _).mpr hG⟩, fun g hg => ?_⟩
  have hc := (block_iff _ _ _ _).mp hg
  obtain ⟨hx, hupdate⟩ := hall g hc
  refine ⟨hx, hc.1, fun x u => ?_⟩
  constructor
  · rintro ⟨hdyn, hu⟩
    refine ⟨fun k => ?_, fun k => (hu k).trans (hupdate (x k)).2⟩
    rw [hdyn, hu]
    exact (hupdate (x k)).1
  · rintro ⟨hdyn, hu⟩
    have hctrl : ∀ k, u k = K *ᵥ x k := fun k => (hu k).trans (hupdate (x k)).2.symm
    refine ⟨fun k => ?_, hctrl⟩
    rw [hdyn, hctrl]
    exact (hupdate (x k)).1.symm

theorem solution : Audit.A11510.claim_1 ↔ Audit.A11510s1.claim_1 :=
  ⟨to_samples, to_record⟩

end Sub.S11571
