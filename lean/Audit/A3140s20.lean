import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s20

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

noncomputable abbrev K34 := GaloisField 3 4

noncomputable instance : Fintype K34 := Fintype.ofFinite K34

noncomputable instance : DecidableEq K34 := Classical.decEq K34

noncomputable def tr34 (x : K34) : K34 :=
  ∑ i ∈ Finset.range 4, x ^ (3 ^ i)

noncomputable def Q34 (x : K34) : K34 :=
  tr34 (x ^ 10)

def isPrimeStar (y : K34) : Prop :=
  y ≠ 0 ∧ y ^ 3 = y

noncomputable def DQFinset : Finset K34 :=
  Finset.univ.filter (fun x => x ≠ 0 ∧ Q34 x = 0)

noncomputable def codeword (Bar : Finset K34) (b : K34) : Bar → K34 :=
  fun i => tr34 (b * i.val)

noncomputable def wt {Bar : Finset K34} (c : Bar → K34) : ℕ :=
  (Finset.univ.filter (fun i => c i ≠ 0)).card

noncomputable def codeFinset (Bar : Finset K34) : Finset (Bar → K34) :=
  Finset.univ.image (codeword Bar)

noncomputable def codeSubmodule (Bar : Finset K34) : Submodule (ZMod 3) (Bar → K34) :=
  Submodule.span (ZMod 3) (codeFinset Bar : Set (Bar → K34))

def griesmerBound (q d k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (d + q ^ i - 1) / (q ^ i)

noncomputable def claim_1 : Prop :=
  ∃ Bar : Finset K34,
    (∀ z ∈ Bar, z ≠ 0 ∧ Q34 z = 0) ∧
    (∀ x : K34, x ≠ 0 → Q34 x = 0 → ∃ y : K34, isPrimeStar y ∧ ∃ z ∈ Bar, x = y * z) ∧
    (∀ z1 ∈ Bar, ∀ z2 ∈ Bar, z1 ≠ z2 → ∀ y : K34, isPrimeStar y → z1 ≠ y * z2) ∧
    Bar.card = 10 ∧
    Module.finrank (ZMod 3) (codeSubmodule Bar) = 4 ∧
    (∀ c ∈ codeFinset Bar, c ≠ 0 → 6 ≤ wt c) ∧
    (∃ c ∈ codeFinset Bar, wt c = 6) ∧
    (∑ c ∈ codeFinset Bar, (Polynomial.X : Polynomial ℤ) ^ wt c =
      1 + 60 * (Polynomial.X : Polynomial ℤ) ^ 6 + 20 * (Polynomial.X : Polynomial ℤ) ^ 9) ∧
    Bar.card = griesmerBound 3 6 4 ∧
    DQFinset.card = 20 ∧
    Module.finrank (ZMod 3) (codeSubmodule DQFinset) = 4 ∧
    (∀ c ∈ codeFinset DQFinset, c ≠ 0 → 12 ≤ wt c) ∧
    (∃ c ∈ codeFinset DQFinset, wt c = 12) ∧
    (∑ c ∈ codeFinset DQFinset, (Polynomial.X : Polynomial ℤ) ^ wt c =
      1 + 60 * (Polynomial.X : Polynomial ℤ) ^ 12 + 20 * (Polynomial.X : Polynomial ℤ) ^ 18)

end Audit.A3140s20
