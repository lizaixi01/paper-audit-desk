import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s9

abbrev AN (𝔽 : Type) [Field 𝔽] (p : Polynomial 𝔽) : Type :=
  Polynomial 𝔽 ⧸ Ideal.span {p}

def CharOf (A : Type) [AddCommGroup A] : Type :=
  { f : A → ℂ // f 0 = 1 ∧ ∀ x y : A, f (x + y) = f x * f y }

def IsBohrSpace {𝔽 : Type} [Field 𝔽] (p : Polynomial 𝔽) (B : Set (AN 𝔽 p)) : Prop :=
  ∃ Γ : Set (CharOf (AN 𝔽 p)), B = { x | ∀ γ ∈ Γ, γ.1 x = 1 }

def freqSet {𝔽 : Type} [Field 𝔽] (p : Polynomial 𝔽) (B : Set (AN 𝔽 p)) :
    Set (CharOf (AN 𝔽 p)) :=
  { γ | ∀ x ∈ B, γ.1 x = 1 }

noncomputable def rkOf {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] (p : Polynomial 𝔽) (B : Set (AN 𝔽 p)) : ℕ :=
  Nat.log (Fintype.card 𝔽) (Nat.card { γ : CharOf (AN 𝔽 p) // γ ∈ freqSet p B })

noncomputable def dilSet {𝔽 : Type} [Field 𝔽] (p : Polynomial 𝔽) (c : AN 𝔽 p) (B : Set (AN 𝔽 p)) :
    Set (AN 𝔽 p) :=
  (fun x => c * x) '' B

def claim_1 : Prop :=
  ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽],
    (∃ pp kk : ℕ, Nat.Prime pp ∧ Fintype.card 𝔽 = pp ^ kk ∧ Odd (Fintype.card 𝔽)) →
    ∀ (n : ℕ) (p : Polynomial 𝔽), Irreducible p → p.natDegree = n →
    ∀ B : Set (AN 𝔽 p), IsBohrSpace p B →
    ∀ c : AN 𝔽 p, c ≠ 0 →
    IsBohrSpace p (dilSet p c B) ∧ rkOf p (dilSet p c B) = rkOf p B

end Audit.A3491s9
