import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s17

open Classical in
noncomputable def wt {n : ℕ} (c : Fin n → ZMod 3) : ℕ :=
  (Finset.univ.filter (fun i => c i ≠ 0)).card

noncomputable def minDist {n : ℕ} (D : Submodule (ZMod 3) (Fin n → ZMod 3)) : ℕ :=
  sInf {w : ℕ | ∃ c ∈ D, c ≠ 0 ∧ wt c = w}

noncomputable def cw (m k : ℕ) (π : GaloisField 3 m) (a b : GaloisField 3 m) :
    Fin (3 ^ m - 1) → ZMod 3 :=
  fun t => Algebra.trace (ZMod 3) (GaloisField 3 m)
    (a * (-π) ^ (t : ℕ) + b * π ^ ((3 ^ k + 1) * (t : ℕ) / 2))

noncomputable def codeC (m k : ℕ) (π : GaloisField 3 m) :
    Submodule (ZMod 3) (Fin (3 ^ m - 1) → ZMod 3) :=
  Submodule.span (ZMod 3)
    (Set.range (fun ab : GaloisField 3 m × GaloisField 3 m => cw m k π ab.1 ab.2))

noncomputable def dotF {n : ℕ} (c : Fin n → ZMod 3) :
    (Fin n → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
  ∑ i : Fin n, c i • LinearMap.proj i

noncomputable def dualCode {n : ℕ} (C : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    Submodule (ZMod 3) (Fin n → ZMod 3) :=
  ⨅ c ∈ C, LinearMap.ker (dotF c)

def claim_1 : Prop :=
  ∀ (m k : ℕ), 0 < m → 0 < k →
    Odd (m / Nat.gcd m k) → 3 ≤ m / Nat.gcd m k →
    Even k → Odd (Nat.gcd m k) →
    ∀ π : GaloisField 3 m, IsPrimitiveRoot π (3 ^ m - 1) →
    Module.finrank (ZMod 3) (dualCode (codeC m k π)) = 3 ^ m - 1 - 2 * m ∧
    minDist (dualCode (codeC m k π)) = 4 ∧
    ∀ D : Submodule (ZMod 3) (Fin (3 ^ m - 1) → ZMod 3),
      Module.finrank (ZMod 3) D = 3 ^ m - 1 - 2 * m → minDist D ≤ 4

end Audit.A3473s17
