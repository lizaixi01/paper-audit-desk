import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7377

open scoped BigOperators
open Finset

abbrev GcBit := ZMod 2
abbrev GcFour := GcBit × GcBit
abbrev GcWord (I : Type*) := I → GcFour

def gcOmega : GcFour := (0, 1)
def gcOmega2 : GcFour := (1, 1)

def gcMul (u v : GcFour) : GcFour :=
  (u.1 * v.1 + u.2 * v.2, u.1 * v.2 + u.2 * v.1 + u.2 * v.2)

def gcTracePair (u v : GcFour) : GcBit := u.1 * v.2 + u.2 * v.1

def gcTraceDot {I : Type*} [Fintype I] (u v : GcWord I) : GcBit :=
  ∑ i, gcTracePair (u i) (v i)

def gcSupport {I : Type*} [Fintype I] (u : GcWord I) : Finset I :=
  Finset.univ.filter fun i => u i ≠ 0

def gcWeight {I : Type*} [Fintype I] (u : GcWord I) : ℕ := (gcSupport u).card

def gcAsSet {X : Type*} (C : Finset X) : Set X := {u | u ∈ C}

def gcAdditive {I : Type*} (C : Set (GcWord I)) : Prop :=
  0 ∈ C ∧ ∀ u ∈ C, ∀ v ∈ C, u + v ∈ C

def gcDual {I : Type*} [Fintype I] (C : Set (GcWord I)) : Set (GcWord I) :=
  {u | ∀ v ∈ C, gcTraceDot u v = 0}

def gcSelfOrth {I : Type*} [Fintype I] (C : Set (GcWord I)) : Prop := C ⊆ gcDual C

def gcMinOf {I : Type*} [Fintype I] (C : Set (GcWord I)) (d : ℕ) : Prop :=
  (∃ u ∈ C, u ≠ 0 ∧ gcWeight u = d) ∧
  ∀ u ∈ C, u ≠ 0 → d ≤ gcWeight u

def gcCodeOn {I : Type*} [Fintype I] (k d : ℕ) (C : Finset (GcWord I)) : Prop :=
  k ≤ Fintype.card I ∧
  gcAdditive (gcAsSet C) ∧ gcSelfOrth (gcAsSet C) ∧ C.card = 2^(Fintype.card I-k) ∧
  (∀ u ∈ gcDual (gcAsSet C), u ∉ C → d ≤ gcWeight u) ∧
  (k = 0 → gcDual (gcAsSet C) = gcAsSet C ∧ gcMinOf (gcAsSet C) d)

abbrev gcBinaryWord (n : ℕ) := Fin n → GcBit

def gcBinaryDot {n : ℕ} (a b : gcBinaryWord n) : GcBit :=
  ∑ i, a i * b i

def gcBinaryWeight {n : ℕ} (a : gcBinaryWord n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => a i ≠ 0).card

def gcBinaryAdditive {n : ℕ} (C : Set (gcBinaryWord n)) : Prop :=
  0 ∈ C ∧ ∀ a ∈ C, ∀ b ∈ C, a + b ∈ C

def gcBinaryDual {n : ℕ} (C : Set (gcBinaryWord n)) : Set (gcBinaryWord n) :=
  {u | ∀ v ∈ C, gcBinaryDot u v = 0}

def gcCSSWord {n : ℕ} (a b : gcBinaryWord n) : GcWord (Fin n) :=
  fun i => gcMul gcOmega (a i, 0) + gcMul gcOmega2 (b i, 0)

def gcCSSSet {n : ℕ} (C D : Set (gcBinaryWord n)) : Set (GcWord (Fin n)) :=
  {u | ∃ a ∈ C, ∃ b ∈ D, u = gcCSSWord a b}

def gcCSSDistance {n : ℕ} (R S : Set (gcBinaryWord n)) (d : ℕ) : Prop :=
  (∀ a ∈ R, d ≤ gcBinaryWeight a) ∧
  (∀ a ∈ S, d ≤ gcBinaryWeight a) ∧
  ∃ a, (a ∈ R ∨ a ∈ S) ∧ gcBinaryWeight a = d

def claim_9 : Prop :=
  ∀ (n k₁ k₂ : ℕ) (C₁ C₂ : Finset (gcBinaryWord n)),
    gcBinaryAdditive (gcAsSet C₁) → gcBinaryAdditive (gcAsSet C₂) → C₁ ⊆ C₂ →
    C₁.card = 2^k₁ → C₂.card = 2^k₂ →
    (gcAsSet C₂ \ gcAsSet C₁).Nonempty →
    (gcBinaryDual (gcAsSet C₁) \ gcBinaryDual (gcAsSet C₂)).Nonempty →
      ∃ (d : ℕ) (C : Finset (GcWord (Fin n))),
        gcAsSet C = gcCSSSet (gcAsSet C₁) (gcBinaryDual (gcAsSet C₂)) ∧
        gcCSSDistance (gcAsSet C₂ \ gcAsSet C₁)
          (gcBinaryDual (gcAsSet C₁) \ gcBinaryDual (gcAsSet C₂)) d ∧ gcCodeOn (k₂-k₁) d C

end Audit.A7377
