import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3782s8

def twistedPolys (F : Type) [Field F] (k t h : ℕ) (η : F) : Set (Polynomial F) :=
  {f | ∃ a : Fin k → F,
    f = (∑ i : Fin k, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)) +
      Polynomial.C (η * (if hh : h < k then a ⟨h, hh⟩ else 0)) *
        Polynomial.X ^ (k - 1 + t)}

def tgrsCode (F : Type) [Field F] (k n t h : ℕ) (η : F)
    (α v : Fin n → F) : Set (Fin n → F) :=
  {c | ∃ f ∈ twistedPolys F k t h η, ∀ i : Fin n, c i = v i * Polynomial.eval (α i) f}

def dualCode (F : Type) [Field F] (n : ℕ) (C : Set (Fin n → F)) : Set (Fin n → F) :=
  {c | ∀ d ∈ C, ∑ i : Fin n, c i * d i = 0}

def hammingWeight (F : Type) [Zero F] [DecidableEq F] (n : ℕ)
    (c : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => c i ≠ 0)).card

def isMDS (F : Type) [Field F] [Fintype F] [DecidableEq F] (k n : ℕ)
    (C : Set (Fin n → F)) : Prop :=
  (∀ c ∈ C, c ≠ 0 → n + 1 - k ≤ hammingWeight F n c) ∧
  (∃ c ∈ C, c ≠ 0 ∧ hammingWeight F n c = n + 1 - k) ∧
  (∀ c ∈ dualCode F n C, c ≠ 0 → n + 1 - (n - k) ≤ hammingWeight F n c) ∧
  (∃ c ∈ dualCode F n C, c ≠ 0 ∧ hammingWeight F n c = n + 1 - (n - k))

def claim_1 : Prop :=
  ∀ (s m t : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (S : Subfield F) (α v : Fin (2 ^ s) → F) (η : F),
    0 < s → 0 < m → 0 < t → s ∣ m → t ≤ 2 ^ (s - 1) - 2 →
    Nat.card F = 2 ^ m → Nat.card S = 2 ^ s →
    Function.Injective α →
    (∀ x : F, x ∈ S ↔ ∃ i : Fin (2 ^ s), α i = x) →
    (∀ i : Fin (2 ^ s), v i ≠ 0) →
    (∀ i : Fin (2 ^ s),
      v i = ∑ j ∈ Finset.univ.erase i, ((α i - α j) ^ (2 ^ (m - 1)))⁻¹) →
    η ≠ 0 → η ∉ S →
    let C := tgrsCode F (2 ^ (s - 1)) (2 ^ s) t (2 ^ (s - 1) - t) η α v
    C = dualCode F (2 ^ s) C ∧ isMDS F (2 ^ (s - 1)) (2 ^ s) C

end Audit.A3782s8
