import Mathlib
import Audit.A3490
import Audit.A3490s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3490s10

open scoped Classical BigOperators

theorem solution : Audit.A3490.claim_10 ↔ Audit.A3490s10.claim_1 := by
  have hdot : ∀ {N : ℕ} (x y : Fin N → ZMod 3),
      Audit.A3490.dotF3 x y = Audit.A3490s10.dotProduct x y := by
    intro N x y
    rfl
  have hchar : ∀ t : ZMod 3, Audit.A3490.charF3 t = Audit.A3490s10.e3 t := by
    intro t
    unfold Audit.A3490.charF3 Audit.A3490s10.e3
    by_cases h0 : t = 0
    · simp [h0]
    · by_cases h1 : t = 1
      · simp [h0, h1]
      · simp [h0, h1]
  have hfourier : ∀ {N : ℕ} (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3),
      Audit.A3490.fourierSet A x = Audit.A3490s10.fourierTransform A x := by
    intro N A x
    unfold Audit.A3490.fourierSet Audit.A3490s10.fourierTransform
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [hchar, hdot]
  have hmem_ann : ∀ {N : ℕ} (H : Submodule (ZMod 3) (Fin N → ZMod 3))
      (x : Fin N → ZMod 3),
      (x ∈ Audit.A3490.annihilatorF3 H) ↔
        ∀ h ∈ H, Audit.A3490s10.dotProduct h x = 0 := by
    intro N H x
    exact Iff.rfl
  have hfiber : ∀ {N : ℕ} (A : Finset (Fin N → ZMod 3))
      (H : Submodule (ZMod 3) (Fin N → ZMod 3)) (v : Fin N → ZMod 3),
      Audit.A3490.fiberSet A H v = Audit.A3490s10.fiberSet A H v := by
    intro N A H v
    ext a
    simp only [Audit.A3490.fiberSet, Audit.A3490s10.fiberSet, Finset.mem_filter]
    exact and_congr_right fun _ => hmem_ann H (a - v)
  have htrans : ∀ {N : ℕ} (H V : Submodule (ZMod 3) (Fin N → ZMod 3)),
      (V ⊔ Audit.A3490.annihilatorF3 H = ⊤) ↔
        Audit.A3490s10.transverseToAnnihilator H V := by
    intro N H V
    constructor
    · intro hsup x
      have hx : x ∈ V ⊔ Audit.A3490.annihilatorF3 H := by
        rw [hsup]
        exact Submodule.mem_top
      obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.mp hx
      exact ⟨v, hv, w, (hmem_ann H w).mp hw, hvw⟩
    · intro ht
      rw [eq_top_iff]
      intro x _
      obtain ⟨v, hv, w, hw, hvw⟩ := ht x
      exact Submodule.mem_sup.mpr ⟨v, hv, w, (hmem_ann H w).mpr hw, hvw⟩
  have hcard : ∀ {N : ℕ} (H : Submodule (ZMod 3) (Fin N → ZMod 3)),
      (Fintype.card H : ℝ) =
        ((Finset.univ.filter (· ∈ H)).card : ℝ) := by
    intro N H
    congr 1
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun h _ => (h : Fin N → ZMod 3)) ?_ ?_ ?_
    · intro h _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h.2
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩
  have hfactor : ∀ N : ℕ,
      (3 : ℝ) ^ (-2 * (N : ℤ)) = ((3 : ℝ) ^ (2 * N))⁻¹ := by
    intro N
    rw [show (-2 * (N : ℤ)) = -((2 * N : ℕ) : ℤ) by push_cast; ring]
    simp only [zpow_neg, zpow_natCast]
  have hsumH : ∀ {N : ℕ} (A : Finset (Fin N → ZMod 3))
      (H : Submodule (ZMod 3) (Fin N → ZMod 3)),
      (∑ h : H, ‖Audit.A3490s10.fourierTransform A h‖ ^ 2) =
        ∑ h ∈ Finset.univ.filter (· ∈ H),
          ‖Audit.A3490.fourierSet A h‖ ^ 2 := by
    intro N A H
    refine Finset.sum_bij (fun h _ => (h : Fin N → ZMod 3)) ?_ ?_ ?_ ?_
    · intro h _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h.2
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩
    · intro h _
      rw [hfourier]
  have hsumHne : ∀ {N : ℕ} (A : Finset (Fin N → ZMod 3))
      (H : Submodule (ZMod 3) (Fin N → ZMod 3)),
      (∑ h ∈ Finset.univ.filter (fun h : H => (h : Fin N → ZMod 3) ≠ 0),
          ‖Audit.A3490s10.fourierTransform A h‖ ^ 2) =
        ∑ h ∈ Finset.univ.filter (fun h => h ∈ H ∧ h ≠ 0),
          ‖Audit.A3490.fourierSet A h‖ ^ 2 := by
    intro N A H
    refine Finset.sum_bij (fun h _ => (h : Fin N → ZMod 3)) ?_ ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      exact ⟨h.2, hh⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨⟨b, hb.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hb.2
    · intro h _
      rw [hfourier]
  have hsumV1 : ∀ {N : ℕ} (A : Finset (Fin N → ZMod 3))
      (H V : Submodule (ZMod 3) (Fin N → ZMod 3)),
      (∑ v : V, ((Audit.A3490s10.fiberSet A H v).card : ℝ) ^ 2) =
        ∑ v ∈ Finset.univ.filter (· ∈ V),
          ((Audit.A3490.fiberSet A H v).card : ℝ) ^ 2 := by
    intro N A H V
    refine Finset.sum_bij (fun v _ => (v : Fin N → ZMod 3)) ?_ ?_ ?_ ?_
    · intro v _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact v.2
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩
    · intro v _
      rw [hfiber]
  have hsumV2 : ∀ {N : ℕ} (A : Finset (Fin N → ZMod 3))
      (H V : Submodule (ZMod 3) (Fin N → ZMod 3)),
      (∑ v : V, (((Audit.A3490s10.fiberSet A H v).card : ℝ) -
          ((A.card : ℝ) / (Fintype.card H : ℝ))) ^ 2) =
        ∑ v ∈ Finset.univ.filter (· ∈ V),
          (((Audit.A3490.fiberSet A H v).card : ℝ) -
            ((A.card : ℝ) /
              ((Finset.univ.filter (· ∈ H)).card : ℝ))) ^ 2 := by
    intro N A H V
    refine Finset.sum_bij (fun v _ => (v : Fin N → ZMod 3)) ?_ ?_ ?_ ?_
    · intro v _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact v.2
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩
    · intro v _
      rw [← hfiber, hcard]
  constructor
  · intro h N A H V hdim ht
    have hsup : V ⊔ Audit.A3490.annihilatorF3 H = ⊤ := (htrans H V).mpr ht
    obtain ⟨h1, h2⟩ := h N A H V hdim hsup
    constructor
    · rw [hsumH A H, hfactor N, hsumV1 A H V, hcard H]
      exact h1
    · rw [hsumHne A H, hfactor N, hsumV2 A H V, hcard H]
      exact h2
  · intro h N A H V hdim hsup
    have ht : Audit.A3490s10.transverseToAnnihilator H V :=
      (htrans H V).mp hsup
    obtain ⟨h1, h2⟩ := h N A H V hdim ht
    constructor
    · rw [← hsumH A H, ← hsumV1 A H V, ← hfactor N, ← hcard H]
      exact h1
    · rw [← hsumHne A H, ← hsumV2 A H V, ← hfactor N, ← hcard H]
      exact h2

end Sub.S3490s10
