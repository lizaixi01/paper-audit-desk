import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s9

noncomputable def zStar {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ :=
  ⨅ w ∈ S, ∑ j, c j * w j

noncomputable def suppFn {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ :=
  ⨆ w ∈ S, ∑ j, c j * w j

noncomputable def ellSPOPlus {d : ℕ} (S : Set (Fin d → ℝ))
    (wStar : (Fin d → ℝ) → (Fin d → ℝ)) (cHat c : Fin d → ℝ) : ℝ :=
  suppFn S (fun j => c j - 2 * cHat j) +
    2 * (∑ j, cHat j * wStar c j) - zStar S c

def InSubdiff {d p : ℕ} (f : Matrix (Fin d) (Fin p) ℝ → ℝ)
    (B Ψ : Matrix (Fin d) (Fin p) ℝ) : Prop :=
  ∀ B', f B' ≥ f B + ∑ a, ∑ b, Ψ a b * (B' a b - B a b)

def claim_1 : Prop :=
  ∀ (d p n : ℕ) (S : Set (Fin d → ℝ))
    (_hS_nonempty : S.Nonempty)
    (_hS_compact : IsCompact S)
    (_hS_convex : Convex ℝ S)
    (wStar : (Fin d → ℝ) → (Fin d → ℝ))
    (_hwStar : ∀ c, wStar c ∈ S ∧ ∀ w ∈ S, (∑ j, c j * wStar c j) ≤ ∑ j, c j * w j)
    (Ω : Matrix (Fin d) (Fin p) ℝ → ℝ)
    (_hΩ_convex : ConvexOn ℝ Set.univ Ω)
    (lam : ℝ) (_hlam : 0 ≤ lam)
    (xseq : Fin n → (Fin p → ℝ))
    (cseq : Fin n → (Fin d → ℝ))
    (i : Fin n)
    (B Ψ : Matrix (Fin d) (Fin p) ℝ)
    (hΨ : InSubdiff Ω B Ψ),
    InSubdiff
      (fun B' => ellSPOPlus S wStar (Matrix.mulVec B' (xseq i)) (cseq i) + lam * Ω B')
      B
      (fun a b => 2 * (wStar (cseq i) a -
        wStar (fun j => 2 * Matrix.mulVec B (xseq i) j - cseq i j) a) * xseq i b +
        lam * Ψ a b)

end Audit.A3540s9
