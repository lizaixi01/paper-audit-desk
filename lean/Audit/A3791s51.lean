import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3791s51

noncomputable def ptRank {F : Type*} [Field F] {n k : ℕ}
    (c : Fin n → (Fin k → F)) (S : Finset (Fin n)) : ℕ :=
  Module.finrank F (Submodule.span F (Set.image c (S : Set (Fin n))))

noncomputable def ptLoc {F : Type*} [Field F] {n k : ℕ}
    (c : Fin n → (Fin k → F)) (i : Fin n) : ℕ :=
  sInf {r : ℕ | ∃ R : Finset (Fin n), i ∉ R ∧ R.card = r ∧
    ∃ mu : Fin n → F, c i = ∑ j ∈ R, mu j • c j}

noncomputable def codeFullRank {F : Type*} [Field F] {n k : ℕ}
    (c : Fin n → (Fin k → F)) : Prop :=
  ptRank c Finset.univ = k

noncomputable def codeDistance {F : Type*} [Field F] {n k : ℕ}
    (c : Fin n → (Fin k → F)) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), ptRank c S ≤ k - 1 → S.card ≤ n - d

noncomputable def infoLocality {F : Type*} [Field F] {n k : ℕ}
    (c : Fin n → (Fin k → F)) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin n), ptRank c I = k ∧ ∀ i ∈ I, ptLoc c i ≤ r

noncomputable def isRDCode {F : Type*} [Field F] {n k : ℕ}
    (c : Fin n → (Fin k → F)) (r d : ℕ) : Prop :=
  codeFullRank c ∧ infoLocality c r ∧ codeDistance c d

noncomputable def isOptimalRDCode {F : Type*} [Field F] {n k : ℕ}
    (c : Fin n → (Fin k → F)) (r d : ℕ) : Prop :=
  isRDCode c r d ∧ n - k = Nat.ceil ((k : ℝ) / (r : ℝ)) + d - 2

def claim_1 : Prop :=
  ∀ (F : Type) (_ : Field F) (_ : Fintype F) (n k r d : ℕ),
    r < d + 3 → r ∣ k →
    ∀ c : Fin n → (Fin k → F), isOptimalRDCode c r d →
      ∃ I C1 C2 : Finset (Fin n),
        I ∪ C1 ∪ C2 = Finset.univ ∧
        Disjoint I C1 ∧ Disjoint I C2 ∧ Disjoint C1 C2 ∧
        (∀ i ∈ I ∪ C1, ptLoc c i = r) ∧
        (∀ i ∈ C2, r < ptLoc c i)

end Audit.A3791s51
