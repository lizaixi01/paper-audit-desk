import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s7

def IsPlanar {K : Type*} [Field K] (π : K → K) : Prop :=
  ∀ a : K, a ≠ 0 → ∀ b : K, ∃! x : K, π (x + a) - π x = b

def IsListedPlanar {K : Type*} [Field K] [Fintype K] (p m : ℕ) (π : K → K) : Prop :=
  (π = fun x => x ^ 2) ∨
  (∃ k : ℕ, Odd (m / Nat.gcd m k) ∧ π = fun x => x ^ (p ^ k + 1)) ∨
  (p = 3 ∧ Odd m ∧ π = fun x => x ^ 10 - x ^ 6 - x ^ 2) ∨
  (∃ u : K, u ≠ 0 ∧ p = 3 ∧ Odd m ∧ π = fun x => x ^ 10 - u * x ^ 6 - u ^ 2 * x ^ 2) ∨
  (∃ k s : ℕ, ∃ u : K, IsPrimitiveRoot u (Fintype.card K - 1) ∧
    m = 3 * k ∧ Nat.gcd k 3 = 1 ∧ k ≡ s [MOD 3] ∧ s ≠ k ∧ Odd (k / Nat.gcd k s) ∧
    π = fun x => x ^ (p ^ s + 1) - u ^ (p ^ k - 1) * x ^ (p ^ k + p ^ (2 * k + s)))

def IsListedPlanarAB {K : Type*} [Field K] (p m : ℕ) (π : K → K) : Prop :=
  (π = fun x => x ^ 2) ∨
  (∃ k : ℕ, Odd (m / Nat.gcd m k) ∧ π = fun x => x ^ (p ^ k + 1))

open Classical in
noncomputable def quadChar {K : Type*} [Field K] (c : K) : ℤ :=
  if c = 0 then 0 else if ∃ y : K, y ^ 2 = c then 1 else -1

def weightOdd (p m : ℕ) (w : ℤ) : ℤ :=
  if w = 0 then 1
  else if w = ((p : ℤ) - 1) * ((p : ℤ) ^ (m - 2) - (p : ℤ) ^ ((m - 3) / 2)) then
    (((p : ℤ) - 1) / 2) * ((p : ℤ) ^ (m - 1) + (p : ℤ) ^ ((m - 1) / 2))
  else if w = ((p : ℤ) - 1) * (p : ℤ) ^ (m - 2) then (p : ℤ) ^ (m - 1) - 1
  else if w = ((p : ℤ) - 1) * ((p : ℤ) ^ (m - 2) + (p : ℤ) ^ ((m - 3) / 2)) then
    (((p : ℤ) - 1) / 2) * ((p : ℤ) ^ (m - 1) - (p : ℤ) ^ ((m - 1) / 2))
  else 0

def weightEven (p m : ℕ) (ε : ℤ) (w : ℤ) : ℤ :=
  if w = 0 then 1
  else if w = ((p : ℤ) - 1) * (p : ℤ) ^ (m - 2) then
    (p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1
  else if w = ((p : ℤ) - 1) * ((p : ℤ) ^ (m - 2) + ε * (p : ℤ) ^ ((m - 2) / 2)) then
    ((p : ℤ) - 1) * ((p : ℤ) ^ (m - 1) - ε * (p : ℤ) ^ ((m - 2) / 2))
  else 0

def claim_1 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], Odd p → 0 < m →
  ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K] [FiniteDimensional (ZMod p) K],
    Fintype.card K = p ^ m →
    ∀ (π : K → K), IsPlanar π → IsListedPlanar p m π →
    ∀ (c : K), c ≠ 0 →
    let Q : K → ZMod p := fun x => Algebra.trace (ZMod p) K (c * π x)
    let D : Set K := {x | x ≠ 0 ∧ Q x = 0}
    let wt : K → ℕ := fun b => Set.ncard {x : K | x ∈ D ∧ Algebra.trace (ZMod p) K (b * x) ≠ 0}
    let A : ℕ → ℤ := fun w => Set.ncard {b : K | wt b = w}
    (Odd m →
      Set.ncard D = p ^ (m - 1) - 1 ∧
      Function.Injective (fun b : K => (fun x : D => Algebra.trace (ZMod p) K (b * (x : K)))) ∧
      Set.ncard {w : ℕ | w ≠ 0 ∧ A w ≠ 0} = 3 ∧
      ∀ w : ℕ, (A w : ℤ) = weightOdd p m w) ∧
    (Even m →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        Set.ncard D = ((p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1).toNat ∧
        Function.Injective (fun b : K => (fun x : D => Algebra.trace (ZMod p) K (b * (x : K)))) ∧
        Set.ncard {w : ℕ | w ≠ 0 ∧ A w ≠ 0} = 2 ∧
        (∀ w : ℕ, (A w : ℤ) = weightEven p m ε w) ∧
        (IsListedPlanarAB p m π → ε = quadChar c * (-1) ^ (((p - 1) / 2) ^ 2 * (m / 2) + 1)))

end Audit.A3140s7
