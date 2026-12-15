import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s9

def segSet (a : ℕ) : Finset ℕ :=
  Finset.Icc 1 a

def initSeg (i s : ℕ) : Finset ℕ :=
  Finset.Icc 1 (i * (s + 1) - 1)

def chooseSets (m k : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 m).powersetCard k

def precedes (A B : Finset ℕ) : Prop :=
  A ≠ B ∧
  (A.sort (· ≤ ·)).length = (B.sort (· ≤ ·)).length ∧
  ∀ p ∈ List.zip (A.sort (· ≤ ·)) (B.sort (· ≤ ·)), p.1 ≤ p.2

def isInitial (G : Finset (Finset ℕ)) (m k : ℕ) : Prop :=
  ∀ F ∈ G, ∀ H ∈ chooseSets m k, precedes H F → H ∈ G

def shadowFam (G : Finset (Finset ℕ)) (k : ℕ) : Finset (Finset ℕ) :=
  G.biUnion fun F => F.powersetCard (k - 1)

def matchingNumber (G : Finset (Finset ℕ)) : ℕ :=
  Nat.findGreatest
    (fun r => ∃ M ⊆ G, M.card = r ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    G.card

def iOf (F : Finset ℕ) (k s : ℕ) : ℕ :=
  Nat.findGreatest
    (fun i => i + 1 ≤ (F ∩ initSeg i s).card)
    (k - 1)

def tailOf (F : Finset ℕ) (k s : ℕ) : Finset ℕ :=
  F \ initSeg (iOf F k s) s

def famPlus (G : Finset (Finset ℕ)) (k s : ℕ) (T : Finset ℕ) : Finset (Finset ℕ) :=
  G.filter fun F => tailOf F k s = T

def resShadow (G : Finset (Finset ℕ)) (k s : ℕ) : Finset (Finset ℕ) :=
  (shadowFam G k).filter fun Fp =>
    ∃ F ∈ G, tailOf F k s ⊆ Fp ∧ Fp ⊆ F

def claim_1 : Prop :=
  ∀ m k s : ℕ, ∀ G : Finset (Finset ℕ), ∀ T T' : Finset ℕ,
    0 < m → 0 < k → 0 < s →
    G ⊆ chooseSets m k →
    isInitial G m k →
    matchingNumber (shadowFam G k) ≤ s →
    T ⊆ Finset.Icc 1 m →
    T' ⊆ Finset.Icc 1 m →
    T ≠ T' →
    resShadow (famPlus G k s T) k s ∩ resShadow (famPlus G k s T') k s = ∅

end Audit.A3526s9
