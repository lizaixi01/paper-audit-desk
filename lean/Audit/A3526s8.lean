import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s8

def intervalNat (n : ℕ) : Finset ℕ := Finset.Icc 1 n

def kSets (m k : ℕ) : Finset (Finset ℕ) := (intervalNat m).powersetCard k

def matchingNum (G : Finset (Finset ℕ)) : ℕ := by
  classical
  exact Nat.findGreatest (fun t => ∃ M : Finset (Finset ℕ), M ⊆ G ∧ (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧ M.card = t) G.card

def precedes (A B : Finset ℕ) : Prop := A ≠ B ∧ List.Forall₂ (· ≤ ·) (A.sort (· ≤ ·)) (B.sort (· ≤ ·))

def isInitial (G : Finset (Finset ℕ)) (m k : ℕ) : Prop := ∀ F ∈ G, ∀ H ∈ kSets m k, precedes H F → H ∈ G

def shadow (G : Finset (Finset ℕ)) (k : ℕ) : Finset (Finset ℕ) := G.biUnion fun F => F.powersetCard (k - 1)

def iOf (F : Finset ℕ) (s k : ℕ) : ℕ := Nat.findGreatest (fun i => 1 ≤ i ∧ i < k ∧ i + 1 ≤ (F ∩ intervalNat (i * (s + 1) - 1)).card) k

def tailOf (F : Finset ℕ) (s k : ℕ) : Finset ℕ := F \ intervalNat (iOf F s k * (s + 1) - 1)

def subfamily (G : Finset (Finset ℕ)) (s k i : ℕ) : Finset (Finset ℕ) := G.filter fun F => iOf F s k = i

def restrictedShadow (G : Finset (Finset ℕ)) (s k : ℕ) : Finset (Finset ℕ) := G.biUnion fun F => (F.powersetCard (k - 1)).filter fun F' => tailOf F s k ⊆ F'

def claim_1 : Prop := ∀ m k s : ℕ, 0 < k → 0 < s → ∀ G : Finset (Finset ℕ), G ⊆ kSets m k → isInitial G m k → matchingNum (shadow G k) ≤ s → (∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → ((i : ℝ) + 1) / ((i : ℝ) * (s : ℝ)) * ((subfamily G s k i).card : ℝ) ≤ ((restrictedShadow (subfamily G s k i) s k).card : ℝ)) ∧ (∀ i j : ℕ, 1 ≤ i → i ≤ k - 1 → 1 ≤ j → j ≤ k - 1 → i ≠ j → Disjoint (restrictedShadow (subfamily G s k i) s k) (restrictedShadow (subfamily G s k j) s k))

end Audit.A3526s8
