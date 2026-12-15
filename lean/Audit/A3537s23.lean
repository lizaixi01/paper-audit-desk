import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3537s23

noncomputable def qideal (F : Type) [Field F] (n : ℕ) (μ : Fˣ) : Ideal (Polynomial F) :=
  Ideal.span {(Polynomial.X : Polynomial F) ^ n - Polynomial.C (μ : F)}

noncomputable def qalg (F : Type) [Field F] (n : ℕ) (μ : Fˣ) : Type :=
  Polynomial F ⧸ qideal F n μ

noncomputable instance (F : Type) [Field F] (n : ℕ) (μ : Fˣ) : CommRing (qalg F n μ) := by
  unfold qalg
  infer_instance

noncomputable instance (F : Type) [Field F] (n : ℕ) (μ : Fˣ) : Algebra F (qalg F n μ) := by
  unfold qalg
  infer_instance

noncomputable def wordOf (F : Type) [Field F] (n : ℕ) (μ : Fˣ) (x : qalg F n μ) : Fin n → F :=
  fun i =>
    ((Quotient.out x : Polynomial F) %
      ((Polynomial.X : Polynomial F) ^ n - Polynomial.C (μ : F))).coeff i

noncomputable def dH (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (μ : Fˣ)
    (x y : qalg F n μ) : ℕ :=
  hammingDist (wordOf F n μ x) (wordOf F n μ y)

noncomputable def isometry (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (μ lam : Fˣ) : Prop :=
  ∃ φ : qalg F n μ ≃ₐ[F] qalg F n lam,
    ∀ x y : qalg F n μ, dH F n lam (φ x) (φ y) = dH F n μ x y

noncomputable def nIsometric (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (lam μ : Fˣ) : Prop :=
  isometry F n μ lam

noncomputable def isoClasses (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) : Set (Set Fˣ) :=
  {S | ∃ lam : Fˣ, S = {μ : Fˣ | nIsometric F n lam μ}}

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Fintype.card F = 16 → (isoClasses F 20).ncard = 3

end Audit.A3537s23
