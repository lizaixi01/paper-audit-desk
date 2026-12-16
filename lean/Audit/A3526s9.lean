import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s9

def ivs (m : ℕ) : Finset ℕ := Finset.Icc 1 m

def kSets (m k : ℕ) : Finset (Finset ℕ) := Finset.powersetCard k (ivs m)

def before (A B : Finset ℕ) : Prop :=
  A.card = B.card ∧ A ≠ B ∧ List.Forall₂ (· ≤ ·) (A.sort (· ≤ ·)) (B.sort (· ≤ ·))

def isInitial (m k : ℕ) (G : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ kSets m k, ∀ F ∈ G, before A F → A ∈ G

def matchingLe (fam : Finset (Finset ℕ)) (s : ℕ) : Prop :=
  ∀ M : Finset (Finset ℕ), (∀ A ∈ M, A ∈ fam) →
    (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) → M.card ≤ s

def shadowFam (m k : ℕ) (fam : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (kSets m (k - 1)).filter (fun H => ∃ F ∈ fam, H ⊆ F)

def iOf (s k : ℕ) (F : Finset ℕ) : ℕ :=
  Nat.findGreatest (fun i => i + 1 ≤ (F ∩ ivs (i * (s + 1) - 1)).card) (k - 1)

def tailOf (s k : ℕ) (F : Finset ℕ) : Finset ℕ :=
  F \ ivs ((iOf s k F) * (s + 1) - 1)

def gPlus (s k : ℕ) (G : Finset (Finset ℕ)) (T : Finset ℕ) : Finset (Finset ℕ) :=
  G.filter (fun F => tailOf s k F = T)

def resShadow (m k s : ℕ) (fam : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (shadowFam m k fam).filter (fun H => ∃ F ∈ fam, tailOf s k F ⊆ H ∧ H ⊆ F)

def claim_1 : Prop :=
  ∀ m k s : ℕ, ∀ G : Finset (Finset ℕ), ∀ T T' : Finset ℕ,
    0 < m → 0 < k → 0 < s →
    G ⊆ kSets m k →
    isInitial m k G →
    matchingLe (shadowFam m k G) s →
    T ⊆ ivs m →
    T' ⊆ ivs m →
    T ≠ T' →
    (resShadow m k s (gPlus s k G T)) ∩ (resShadow m k s (gPlus s k G T')) = ∅

end Audit.A3526s9
