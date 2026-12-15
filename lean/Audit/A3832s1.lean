import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3832s1

noncomputable def stirlingSecond : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => stirlingSecond n k + (k + 1) * stirlingSecond n (k + 1)

noncomputable def bigF (τ : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m,
    ((Nat.factorial (k - 1) : ℝ) * (stirlingSecond m k : ℝ) * (-1 : ℝ) ^ (m - k) * τ ^ k)

structure EqRelOn (A : Type) where
  r : A → A → Prop
  refl : ∀ a, r a a
  symm : ∀ a b, r a b → r b a
  trans : ∀ a b c, r a b → r b c → r a c

instance (A : Type) : CoeFun (EqRelOn A) (fun _ => A → A → Prop) := ⟨EqRelOn.r⟩

noncomputable def EqRelOn.numClasses {A : Type} [Fintype A] [DecidableEq A] (E : EqRelOn A) : ℕ :=
  letI : DecidableRel E.r := Classical.decRel _
  (Finset.univ.image (fun a => Finset.univ.filter (fun b => E.r a b))).card

noncomputable def EqRelOn.classes {A : Type} [Fintype A] [DecidableEq A] (E : EqRelOn A) : Finset (Finset A) :=
  letI : DecidableRel E.r := Classical.decRel _
  Finset.univ.image (fun a => Finset.univ.filter (fun b => E.r a b))

noncomputable def omegaEq {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
    (E : EqRelOn A) : Finset (A → G) :=
  letI : DecidableRel E.r := Classical.decRel _
  Finset.univ.filter (fun ω =>
    (∀ a b, E.r a b → ω a = ω b) ∧ (∀ a b, ¬ E.r a b → ω a ≠ ω b))

noncomputable def omegaLe {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
    (E : EqRelOn A) : Finset (A → G) :=
  letI : DecidableRel E.r := Classical.decRel _
  Finset.univ.filter (fun ω => ∀ a b, E.r a b → ω a = ω b)

noncomputable def claim_1 : Prop :=
  ∀ (A G : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A)
    (_ : Fintype G) (_ : DecidableEq G) (_ : Nonempty G)
    (τ : ℝ) (_ : 0 ≤ τ) (_ : τ < 1 / 2)
    (P : Finset (EqRelOn A))
    (_ : ∀ E, E ∈ P)
    (f : (A → G) → ℝ),
    ∑ E ∈ P, τ ^ (EqRelOn.numClasses E) * ∑ ω ∈ omegaEq (A := A) (G := G) E, f ω
    =
    ∑ E₁ ∈ P, (∑ ω ∈ omegaLe (A := A) (G := G) E₁, f ω) *
      ∏ C ∈ EqRelOn.classes E₁, bigF τ C.card

end Audit.A3832s1
