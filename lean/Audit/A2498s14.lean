import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2498s14

abbrev GF3 := ZMod 3
abbrev VecGF3 (m : ℕ) := Fin m → GF3
abbrev NonzeroVecGF3 (m : ℕ) := { x : VecGF3 m // x ≠ 0 }

def dotGF3 {m : ℕ} (a b : VecGF3 m) : GF3 :=
  ∑ i : Fin m, a i * b i

noncomputable def zeta3 : ℂ :=
  Complex.exp (((2 : ℂ) * (Real.pi : ℂ) * Complex.I) / (3 : ℂ))

noncomputable def walsh {m : ℕ} (f : VecGF3 m → GF3) (w : VecGF3 m) : ℂ :=
  ∑ x : VecGF3 m, zeta3 ^ ((f x - dotGF3 w x).val)

def codeF {m : ℕ} (f : VecGF3 m → GF3) :
    Finset (NonzeroVecGF3 m → GF3) :=
  Finset.univ.image
    (fun p : GF3 × VecGF3 m =>
      fun x : NonzeroVecGF3 m => p.1 * f x.1 + dotGF3 p.2 x.1)

def Covers {m : ℕ} (c d : NonzeroVecGF3 m → GF3) : Prop :=
  ∀ x : NonzeroVecGF3 m, d x ≠ 0 → c x ≠ 0

def IsMinimalCode {m : ℕ} (f : VecGF3 m → GF3) : Prop :=
  ∀ c ∈ codeF f, ∀ d ∈ codeF f,
    Covers c d → ∃ a : GF3, d = fun x : NonzeroVecGF3 m => a * c x

def HasPrintedParams {m : ℕ} (f : VecGF3 m → GF3) : Prop :=
  Fintype.card (NonzeroVecGF3 m) = 3 ^ m - 1 ∧
    (codeF f).card = 3 ^ (m + 1)

def NotLinearFunctional {m : ℕ} (f : VecGF3 m → GF3) : Prop :=
  ∀ v : VecGF3 m, ∃ x : VecGF3 m, f x ≠ dotGF3 v x

def WalshCondition {m : ℕ} (f : VecGF3 m → GF3) : Prop :=
  ∀ w1 w2 w3 : VecGF3 m,
    w1 ≠ w2 → w1 ≠ w3 → w2 ≠ w3 →
    w1 + w2 + w3 = 0 →
      (walsh f w1).re + (walsh f w2).re -
          2 * (walsh f w3).re ≠ (3 : ℝ) ^ m ∧
      (walsh f w1).re + (walsh f w2).re +
          (walsh f w3).re ≠ (3 : ℝ) ^ m

def claim_1 : Prop :=
  ∀ (m : ℕ), 0 < m →
    ∀ f : VecGF3 m → GF3,
      f 0 = 0 →
      (∃ b : VecGF3 m, f b ≠ 0) →
      NotLinearFunctional f →
        ((IsMinimalCode f ∧ HasPrintedParams f) ↔ WalshCondition f)

end Audit.A2498s14
