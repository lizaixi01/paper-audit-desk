import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3922s29

noncomputable def paperQ (F : Type*) [Field F] [Fintype F] : ℕ := Fintype.card F

noncomputable def paperP (F : Type*) [Field F] [Fintype F] : ℕ := ringChar F

noncomputable def fallingFact (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | (k + 1) => fallingFact x k * (x - (k : ℝ))

noncomputable def binomReal (x : ℝ) (k : ℕ) : ℝ := fallingFact x k / (Nat.factorial k : ℝ)

noncomputable def binomRealInt (x : ℝ) (k : ℤ) : ℝ :=
  if h : 0 ≤ k then binomReal x (Int.toNat k) else 0

noncomputable def floorDivP (F : Type*) [Field F] [Fintype F] (k : ℤ) : ℤ :=
  Int.floor ((k : ℝ) / (paperP F : ℝ))

noncomputable def inPrimeField (F : Type*) [Field F] [Fintype F] (b : F) : Prop :=
  ∃ n : ℤ, (n : F) = b

open Classical in
noncomputable def resP (F : Type*) [Field F] [Fintype F] (b : F) : ℤ :=
  if h : inPrimeField F b then (Classical.choose h) % (paperP F : ℤ) else 0

noncomputable def R1 (F : Type*) [Field F] [Fintype F] (k : ℤ) : ℝ :=
  -((-1 : ℝ) ^ (floorDivP F k)) *
    binomRealInt (((paperQ F / paperP F : ℕ) : ℝ) - 1) (floorDivP F k)

open Classical in
noncomputable def Ssum (F : Type*) [Field F] [Fintype F] (k : ℤ) (b : F) : ℝ :=
  if inPrimeField F b then
    ∑ i ∈ Finset.Icc (0 : ℤ) k,
      (if i % (paperP F : ℤ) = resP F b then R1 F i else 0)
  else 0

noncomputable def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F],
    ∀ (k : ℤ) (b : F),
      Ssum F k b ≤ binomRealInt (((paperQ F / paperP F : ℕ) : ℝ) - 2) (floorDivP F k)

end Audit.A3922s29
