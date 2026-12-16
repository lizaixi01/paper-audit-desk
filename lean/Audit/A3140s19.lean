import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s19

def isQuadraticBent {p : ℕ} [Fact (Nat.Prime p)] {K : Type} [Field K] [Algebra (ZMod p) K]
    [Module.Finite (ZMod p) K] [Module.Free (ZMod p) K] (Q : K → ZMod p) : Prop :=
  (∃ B : K →ₗ[ZMod p] K →ₗ[ZMod p] ZMod p,
    (∀ x y : K, B x y = B y x) ∧ ∀ x : K, Q x = B x x) ∧
  ∀ y : K, (∀ x : K, Q (x + y) - Q x - Q y = 0) → y = 0

def dqSet {p : ℕ} {K : Type} [Field K] [DecidableEq K] [Fintype K]
    (Q : K → ZMod p) : Finset K :=
  Finset.univ.filter fun x => x ≠ 0 ∧ Q x = 0

def isDbar {p : ℕ} [Fact (Nat.Prime p)] {K : Type} [Field K] [Algebra (ZMod p) K]
    [DecidableEq K] [Fintype K] (Q : K → ZMod p) (S : Finset K) : Prop :=
  S ⊆ dqSet Q ∧
  (∀ x ∈ dqSet Q, ∃ s ∈ S, ∃ c : ZMod p, c ≠ 0 ∧ x = algebraMap (ZMod p) K c * s) ∧
  ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ c : ZMod p, c ≠ 0 → s ≠ algebraMap (ZMod p) K c * t

noncomputable def codeMap (p : ℕ) {K : Type} [Field K] [Algebra (ZMod p) K]
    [Module.Finite (ZMod p) K] [Module.Free (ZMod p) K] (S : Finset K) :
    K →ₗ[ZMod p] (S → ZMod p) where
  toFun := fun b s => Algebra.trace (ZMod p) K (b * s.1)
  map_add' := by
    intro x y
    funext s
    simp [map_add, add_mul]
  map_smul' := by
    intro c x
    funext s
    have h : (c • x) * (s : K) = c • (x * (s : K)) := by
      rw [Algebra.smul_def, Algebra.smul_def]
      ring
    rw [h]
    simp [map_smul]

noncomputable def codeOfDQbar (p : ℕ) {K : Type} [Field K] [Algebra (ZMod p) K]
    [Module.Finite (ZMod p) K] [Module.Free (ZMod p) K] (S : Finset K) :
    Submodule (ZMod p) (S → ZMod p) :=
  LinearMap.range (codeMap p S)

noncomputable def hammingWeight {p : ℕ} {K : Type} [Field K] {S : Finset K} (c : S → ZMod p) : ℕ :=
  Nat.card {s : S // c s ≠ 0}

noncomputable def weightCount (p : ℕ) {K : Type} [Field K] [Algebra (ZMod p) K]
    [Module.Finite (ZMod p) K] [Module.Free (ZMod p) K] (S : Finset K) (w : ℕ) : ℕ :=
  Nat.card {c : S → ZMod p // c ∈ codeOfDQbar p S ∧ hammingWeight c = w}

def claim_1 : Prop :=
  ∀ (p m : ℕ) [Fact (Nat.Prime p)], Nat.Prime p → Odd p → Even m → 0 < m →
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod p) K] [Module.Finite (ZMod p) K]
    [Module.Free (ZMod p) K],
  Fintype.card K = p ^ m → Module.finrank (ZMod p) K = m →
  ∀ (Q : K → ZMod p), isQuadraticBent Q →
  ∀ (S : Finset K), isDbar Q S →
  ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
  ((dqSet Q).card : ℤ) = (p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 →
  Module.finrank (ZMod p) (codeOfDQbar p S) = m ∧
  ((ε = 1 ∧ S.card = (p ^ (m - 1) - 1) / (p - 1) + p ^ ((m - 2) / 2) ∧
    ∀ w : ℕ, weightCount p S w =
      if w = 0 then 1
      else if w = p ^ (m - 2) then p ^ (m - 1) + (p - 1) * p ^ ((m - 2) / 2) - 1
      else if w = p ^ (m - 2) + p ^ ((m - 2) / 2) then (p - 1) * (p ^ (m - 1) - p ^ ((m - 2) / 2))
      else 0) ∨
   (ε = -1 ∧ S.card = (p ^ (m - 1) - 1) / (p - 1) - p ^ ((m - 2) / 2) ∧
    ∀ w : ℕ, weightCount p S w =
      if w = 0 then 1
      else if w = p ^ (m - 2) then p ^ (m - 1) - (p - 1) * p ^ ((m - 2) / 2) - 1
      else if w = p ^ (m - 2) - p ^ ((m - 2) / 2) then (p - 1) * (p ^ (m - 1) + p ^ ((m - 2) / 2))
      else 0))

end Audit.A3140s19
