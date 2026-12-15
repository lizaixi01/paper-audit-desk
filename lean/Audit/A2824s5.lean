import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s5

/-- An inequality of one of the two permitted forms, as an abstract data type. -/
inductive Con (I : Type) where
  | one : ℝ → I → ℝ → Con I
  | two : ℝ → I → ℝ → I → ℝ → Con I

/-- The validity condition |σ| = 1 (and |τ| = 1) on the coefficients. -/
def Con.Valid {I : Type} (c : Con I) : Prop :=
  match c with
  | Con.one σ _ _ => |σ| = 1
  | Con.two σ _ τ _ _ => |σ| = 1 ∧ |τ| = 1

/-- The inequality asserted by a constraint, evaluated at a function x : I → ℝ. -/
def Con.Holds {I : Type} (c : Con I) (x : I → ℝ) : Prop :=
  match c with
  | Con.one σ i C => σ * x i ≤ C
  | Con.two σ i τ j C => σ * x i + τ * x j ≤ C

/-- The vector space l_∞(I): bounded real-valued functions on I. -/
def Linf (I : Type) : Type := {x : I → ℝ | ∃ B : ℝ, ∀ i : I, |x i| ≤ B}

/-- The sup metric on l_∞(I), expressed as a supremum. -/
noncomputable def dInf (I : Type) (u v : Linf I) : ℝ :=
  sSup {r : ℝ | ∃ i : I, r = |u.1 i - v.1 i|}

/-- The set Q cut out of l_∞(I) by a system S of valid inequalities. -/
def Qset (I : Type) (S : Set (Con I)) : Set (Linf I) :=
  {x : Linf I | ∀ c ∈ S, Con.Holds c x.1}

def claim_1 : Prop :=
  ∀ (I : Type) (S : Set (Con I)),
    Nonempty I →
    (∀ c ∈ S, Con.Valid c) →
    (Qset I S).Nonempty →
    ∀ (B : Type) [MetricSpace B] (A : Set B) (f : ↥A → ↥(Qset I S)),
      (∀ a a' : ↥A, dInf I (f a).val (f a').val ≤ dist a a') →
      ∃ F : B → ↥(Qset I S),
        (∀ x : B, ∀ hx : x ∈ A, F x = f ⟨x, hx⟩) ∧
        (∀ x y : B, dInf I (F x).val (F y).val ≤ dist x y)

end Audit.A2824s5
