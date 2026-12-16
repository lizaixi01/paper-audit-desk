import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3269s87

noncomputable def assocPoly {F : Type} [Field F] (D : Finset F) (u : F → F) : Polynomial F :=
  @dite (Polynomial F) (∃ P : Polynomial F, P.natDegree ≤ D.card - 1 ∧ ∀ x ∈ D, Polynomial.eval x P = u x) (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => 0)

noncomputable def wordDist {F : Type} [Field F] (D : Finset F) (u : F → F) (P : Polynomial F) : ℕ :=
  (@Finset.filter F (fun x => u x ≠ Polynomial.eval x P) (fun x => Classical.propDecidable _) D).card

noncomputable def codeDist {F : Type} [Field F] (D : Finset F) (u : F → F) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ P : Polynomial F, P.natDegree ≤ k - 1 ∧ m = wordDist D u P}

def isDeepHole {F : Type} [Field F] (D : Finset F) (u : F → F) (k : ℕ) : Prop :=
  codeDist D u k = D.card - k

def claim_1 : Prop :=
  ∀ c : ℕ, ∃ Q0 : ℕ, ∀ (F : Type) [Field F] [Fintype F] (D : Finset F) (k : ℕ) (u : F → F),
    Fintype.card F - D.card = c →
    Q0 < Fintype.card F →
    0 < D.card →
    1 ≤ k →
    k ≤ D.card →
    k + 1 ≤ D.card - 1 →
    2 < k →
    k < Fintype.card F - 3 →
    (assocPoly D u).natDegree = k + 1 →
    ¬ isDeepHole D u k

end Audit.A3269s87
