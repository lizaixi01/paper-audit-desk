import Mathlib

set_option autoImplicit false

namespace Audit.A2002s1

noncomputable def orthProjFun {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : (Submodule.span ℝ {u})ᗮ :=
  Submodule.orthogonalProjection ((Submodule.span ℝ {u})ᗮ) x

def IsStrictlyConvexBody (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact S ∧ Convex ℝ S ∧ (interior S).Nonempty ∧
    ∀ x ∈ frontier S, ∀ y ∈ frontier S, x ≠ y → ∀ t : ℝ, 0 < t → t < 1 →
      (1 - t) • x + t • y ∉ frontier S

def claim_1 : Prop :=
  ∀ (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)),
    IsStrictlyConvexBody d S → ‖u‖ = 1 →
    ∀ y : (Submodule.span ℝ {u})ᗮ, y ∈ orthProjFun u '' S →
      (y ∈ interior (orthProjFun u '' S) ↔
        ∃ xa xb : EuclideanSpace ℝ (Fin d), xa ∈ S ∧ xb ∈ S ∧ xa ≠ xb ∧
          orthProjFun u xa = y ∧ orthProjFun u xb = y ∧
          ∀ x : EuclideanSpace ℝ (Fin d), x ∈ S → orthProjFun u x = y → x = xa ∨ x = xb)

end Audit.A2002s1
