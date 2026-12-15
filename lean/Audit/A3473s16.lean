import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s16

instance fact_prime_three : Fact (Nat.Prime 3) :=
  ⟨by norm_num⟩

noncomputable instance fieldFintype : Fintype (GaloisField 3 9) :=
  Fintype.ofFinite _

noncomputable def primUnit : (GaloisField 3 9)ˣ :=
  Classical.choose
    (IsCyclic.exists_generator :
      ∃ x : (GaloisField 3 9)ˣ, ∀ y : (GaloisField 3 9)ˣ,
        y ∈ Subgroup.zpowers x)

noncomputable def pi_element : GaloisField 3 9 :=
  (primUnit : GaloisField 3 9)

noncomputable def codeword_of (a b : GaloisField 3 9) : Fin 19682 → ZMod 3 :=
  fun t =>
    Algebra.trace (ZMod 3) (GaloisField 3 9)
      (a * (-pi_element) ^ t.val +
        b * pi_element ^ (((3 ^ 3 + 1) / 2) * t.val))

noncomputable def codeFinset : Finset (Fin 19682 → ZMod 3) :=
  Finset.univ.image (fun p : GaloisField 3 9 × GaloisField 3 9 =>
    codeword_of p.1 p.2)

def isCode (v : Fin 19682 → ZMod 3) : Prop :=
  v ∈ codeFinset

def hammingWeight (v : Fin 19682 → ZMod 3) : Nat :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

noncomputable def wtCount (i : Nat) : Nat :=
  (codeFinset.filter (fun v => hammingWeight v = i)).card

noncomputable def weightEnumerator : Polynomial ℤ :=
  ∑ v ∈ codeFinset, Polynomial.X ^ hammingWeight v

def claim_1 : Prop :=
  (∀ y : (GaloisField 3 9)ˣ, y ∈ Subgroup.zpowers primUnit) ∧
  (∀ v w : Fin 19682 → ZMod 3, isCode v → isCode w → isCode (v + w)) ∧
  (∀ (c : ZMod 3) (v : Fin 19682 → ZMod 3), isCode v → isCode (c • v)) ∧
  isCode 0 ∧
  codeFinset.card = 3 ^ 18 ∧
  (∀ v : Fin 19682 → ZMod 3, isCode v → v ≠ 0 → 12879 ≤ hammingWeight v) ∧
  (∃ v : Fin 19682 → ZMod 3, isCode v ∧ v ≠ 0 ∧ hammingWeight v = 12879) ∧
  wtCount 0 = 1 ∧
  wtCount 12636 = 7439796 ∧
  wtCount 13122 = 373072310 ∧
  wtCount 13608 = 6908382 ∧
  (∀ i : Nat, i ≠ 0 → i ≠ 12636 → i ≠ 13122 → i ≠ 13608 → wtCount i = 0) ∧
  weightEnumerator =
    1 + (7439796 : Polynomial ℤ) ^ 12636 +
      373072310 * Polynomial.X ^ 13122 +
      6908382 * Polynomial.X ^ 13608

end Audit.A3473s16
