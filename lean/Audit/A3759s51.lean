import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s51

noncomputable def pointRank (F : Type) [Field F] (n k : ℕ)
    (C : Fin n → (Fin k → F)) (S : Finset (Fin n)) : ℕ :=
  (Module.rank F (Submodule.span F (C '' (S : Set (Fin n))))).toNat

noncomputable def codeDistance (F : Type) [Field F] (n k : ℕ)
    (C : Fin n → (Fin k → F)) : ℕ :=
  sInf {w : ℕ | ∃ x : Fin k → F, x ≠ 0 ∧
    w = (@Finset.filter (Fin n)
      (fun i : Fin n => (∑ j : Fin k, C i j * x j) ≠ 0)
      (Classical.decPred _) Finset.univ).card}

noncomputable def pointLoc (F : Type) [Field F] (n k : ℕ)
    (C : Fin n → (Fin k → F)) (i : Fin n) : ℕ :=
  sInf {s : ℕ | ∃ R : Finset (Fin n), i ∉ R ∧ R.card = s ∧
    ∃ lam : Fin n → F, C i = ∑ j ∈ R, lam j • C j}

def infoLocality (F : Type) [Field F] (n k : ℕ)
    (C : Fin n → (Fin k → F)) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin n), pointRank F n k C I = k ∧
    ∀ i ∈ I, pointLoc F n k C i ≤ r

def isSystematicCode (F : Type) [Field F] (n k : ℕ)
    (C : Fin n → (Fin k → F)) : Prop :=
  ∃ e : Fin k → Fin n, Function.Injective e ∧
    ∀ i : Fin k, C (e i) = Pi.single i 1

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k d r : ℕ),
    0 < r → 0 < k → r < k → r < d + 3 → r ∣ k →
    ∀ C : Fin n → (Fin k → F),
      pointRank F n k C Finset.univ = k →
      isSystematicCode F n k C →
      codeDistance F n k C = d →
      infoLocality F n k C r →
      n = k + k / r + d - 2 →
      ∃ I Cp Cpp : Finset (Fin n),
        Disjoint I Cp ∧ Disjoint I Cpp ∧ Disjoint Cp Cpp ∧
        I ∪ Cp ∪ Cpp = Finset.univ ∧
        (∀ i ∈ I ∪ Cp, pointLoc F n k C i = r) ∧
        (∀ i ∈ Cpp, r < pointLoc F n k C i)

end Audit.A3759s51
