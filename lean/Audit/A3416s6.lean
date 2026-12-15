import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s6

def dualCode (n : ℕ) (E : Type) [Field E] (C : Submodule E (Fin n → E)) :
    Set (Fin n → E) :=
  {x | ∀ c ∈ C, ∑ i : Fin n, x i * c i = 0}

def IsScalarLinearMDS (n k : ℕ) (E : Type) [Field E]
    (C : Submodule E (Fin n → E)) : Prop :=
  Module.finrank E C = k ∧
    ∀ S : Finset (Fin n), S.card = k →
      Function.Injective (fun x : C => fun i : S => x.1 i.1)

def AchievesCutSet (n k d l : ℕ) (F E : Type) [Field F] [Field E] [Algebra F E]
    (C : Submodule E (Fin n → E)) : Prop :=
  ∀ (i : Fin n) (R : Finset (Fin n)), i ∉ R → R.card = d →
    ∃ P : Finset (Fin n → E), P.card = l ∧
      (∀ x ∈ P, x ∈ dualCode n E C) ∧
      Module.finrank F (Submodule.span F ((fun x : Fin n → E => x i) '' (P : Set (Fin n → E)))) = l ∧
      (∑ j ∈ R, (Module.finrank F (Submodule.span F ((fun x : Fin n → E => x j) '' (P : Set (Fin n → E)))) : ℚ))
        = (d * l : ℚ) / (d + 1 - k : ℚ)

def claim_1 : Prop :=
  ∀ (q l n k d : ℕ) (F E : Type) [Field F] [Field E] [Fintype F] [Fintype E] [Algebra F E],
    (∃ p a : ℕ, p.Prime ∧ 0 < a ∧ q = p ^ a) →
    Fintype.card F = q →
    Fintype.card E = q ^ l →
    Module.finrank F E = l →
    k + 1 ≤ d → d ≤ n - 1 →
    ∀ C : Submodule E (Fin n → E),
      IsScalarLinearMDS n k E C →
      AchievesCutSet n k d l F E C →
      l ≥ ∏ i ∈ Finset.Icc 1 (k - 1), Nat.nth Nat.Prime (i - 1)

end Audit.A3416s6
