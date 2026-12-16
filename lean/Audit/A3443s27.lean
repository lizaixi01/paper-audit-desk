import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s27

instance factPrime7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

abbrev qVal : ℕ := 7

abbrev mVal : ℕ := 3

abbrev rVal : ℕ := qVal ^ mVal

abbrev NVal : ℕ := 3 * (qVal - 1)

abbrev nVal : ℕ := (rVal - 1) / NVal

abbrev K : Type := GaloisField 7 3

abbrev F : Type := ZMod 7

noncomputable def trVal (x : K) : F := Algebra.trace F K x

noncomputable def thetaVal (α : K) : K := α ^ NVal

noncomputable def cwVal (α β : K) : Fin nVal → F :=
  fun i => trVal (β * thetaVal α ^ (i : ℕ))

noncomputable def codeSet (α : K) : Set (Fin nVal → F) := Set.range (cwVal α)

noncomputable def wtVal (c : Fin nVal → F) : ℕ :=
  Set.ncard {i : Fin nVal | c i ≠ 0}

noncomputable def AVal (α : K) (i : ℕ) : ℕ :=
  Set.ncard {c ∈ codeSet α | wtVal c = i}

noncomputable def weightEnum (α : K) : Polynomial ℕ :=
  ∑ i ∈ Finset.range (nVal + 1), Polynomial.C (AVal α i) * Polynomial.X ^ i

def claim_1 : Prop :=
  ∀ α : K, IsPrimitiveRoot α (rVal - 1) →
    nVal = 19 ∧
    (∃ S : Submodule F (Fin nVal → F), (S : Set (Fin nVal → F)) = codeSet α ∧
        Module.finrank F S = mVal) ∧
    (∀ c ∈ codeSet α, c ≠ 0 → 15 ≤ wtVal c) ∧
    (∃ c ∈ codeSet α, wtVal c = 15) ∧
    weightEnum α = 1 + 114 * Polynomial.X ^ 15 + 114 * Polynomial.X ^ 16 +
      114 * Polynomial.X ^ 27

end Audit.A3443s27
