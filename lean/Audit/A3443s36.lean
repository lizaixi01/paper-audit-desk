import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s36

instance factPrime2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

noncomputable instance decEqFour : DecidableEq (GaloisField 2 2) :=
  Classical.decEq _

noncomputable instance decEqr : DecidableEq (GaloisField 2 12) :=
  Classical.decEq _

noncomputable instance fintypeFour : Fintype (GaloisField 2 2) :=
  Fintype.ofFinite _

noncomputable instance fintyper : Fintype (GaloisField 2 12) :=
  Fintype.ofFinite _

noncomputable def trSum (x : GaloisField 2 12) : GaloisField 2 12 :=
  ∑ i ∈ Finset.range 6, x ^ (4 ^ i)

noncomputable def codeword (α : GaloisField 2 12)
    (trFn : GaloisField 2 12 → GaloisField 2 2)
    (β : GaloisField 2 12) : Fin 455 → GaloisField 2 2 :=
  fun i => trFn (β * ((α ^ 9) ^ i.val))

noncomputable def hw (c : Fin 455 → GaloisField 2 2) : ℕ :=
  (Finset.univ.filter (fun i => c i ≠ 0)).card

noncomputable def codeFinset (α : GaloisField 2 12)
    (trFn : GaloisField 2 12 → GaloisField 2 2) :
    Finset (Fin 455 → GaloisField 2 2) :=
  Finset.univ.image (codeword α trFn)

noncomputable def enumerator (α : GaloisField 2 12)
    (trFn : GaloisField 2 12 → GaloisField 2 2) : Polynomial ℤ :=
  ∑ c ∈ codeFinset α trFn, Polynomial.X ^ hw c

noncomputable def claim_1 : Prop :=
  ∃ α : GaloisField 2 12,
  ∃ φ : GaloisField 2 2 →+* GaloisField 2 12,
  ∃ trFn : GaloisField 2 12 → GaloisField 2 2,
    (∀ x : GaloisField 2 12, x ≠ 0 → ∃ k : ℕ, x = α ^ k) ∧
    Function.Injective φ ∧
    (∀ x : GaloisField 2 12, φ (trFn x) = trSum x) ∧
    (codeFinset α trFn).card = 4 ^ 6 ∧
    enumerator α trFn =
      1 + 2730 * Polynomial.X ^ 336 + 1365 * Polynomial.X ^ 352 ∧
    (∀ c ∈ codeFinset α trFn, c ≠ 0 → 336 ≤ hw c) ∧
    (∃ c ∈ codeFinset α trFn, c ≠ 0 ∧ hw c = 336)

end Audit.A3443s36
