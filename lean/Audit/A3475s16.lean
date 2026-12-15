import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s16

def IsPcN {K : Type} [Field K] (F : K → K) (c : K) : Prop :=
  ∀ a : K, Function.Bijective fun x => F (x + a) - c * F x

def IsAPcN {K : Type} [Field K] (F : K → K) (c : K) : Prop :=
  (∀ (a b x y z : K), F (x + a) - c * F x = b → F (y + a) - c * F y = b →
    F (z + a) - c * F z = b → x = y ∨ x = z ∨ y = z) ∧
  (∃ (a b x y : K), x ≠ y ∧ F (x + a) - c * F x = b ∧ F (y + a) - c * F y = b)

def KernelOf {K : Type} [Zero K] (φ : K → K) : Set K :=
  {x | φ x = 0}

def PermutesOn {K : Type} (φ : K → K) (J : Set K) : Prop :=
  Set.BijOn φ J J

def TwoToOneOverSubfield (Fq K : Type) [Field Fq] [Field K] [Algebra Fq K]
    (φ : K → K) : Prop :=
  ∀ t : Fq, ∃ x1 x2 : Fq, x1 ≠ x2 ∧
    φ (algebraMap Fq K x1) = algebraMap Fq K t ∧
    φ (algebraMap Fq K x2) = algebraMap Fq K t ∧
    ∀ x : Fq, φ (algebraMap Fq K x) = algebraMap Fq K t → x = x1 ∨ x = x2

def TheJ (K : Type) [Field K] (q : ℕ) : Set K :=
  {y | ∃ x : K, y = x ^ q - x}

def TheF (Fq K : Type) [Field Fq] [Field K] [Algebra Fq K]
    (p m n d : ℕ) (u : Fq) (φ : K → K) (g : Polynomial K) : K → K :=
  fun x =>
    algebraMap Fq K u * φ x +
      Polynomial.eval (x ^ (p ^ m) - x) g ^ (((p ^ m) ^ n - 1) / d)

def claim_1 : Prop :=
  ∀ (p m n d : ℕ), p.Prime → 0 < m → 0 < n → 0 < d → d ∣ p ^ m - 1 →
  ∀ (Fq : Type) [Field Fq] [Fintype Fq], Nat.card Fq = p ^ m →
  ∀ (K : Type) [Field K] [Fintype K] [Algebra Fq K], Nat.card K = (p ^ m) ^ n →
  ∀ (u : Fq), u ≠ 0 →
  ∀ (c : Fq), c ≠ 1 →
  ∀ (φ : K → K),
    (∀ x y : K, φ (x + y) = φ x + φ y) ∧
    (∀ (a : Fq) (x : K), φ (algebraMap Fq K a * x) = algebraMap Fq K a * φ x) →
  ∀ (g : Polynomial K),
    (IsPcN (TheF Fq K p m n d u φ g) (algebraMap Fq K c) ↔
      (KernelOf φ ∩ Set.range (algebraMap Fq K) = {0} ∧
        PermutesOn φ (TheJ K (p ^ m)))) ∧
    (p ^ m = 2 ^ m → TwoToOneOverSubfield Fq K φ → PermutesOn φ (TheJ K (p ^ m)) →
      IsAPcN (TheF Fq K p m n d u φ g) (algebraMap Fq K c))

end Audit.A3475s16
