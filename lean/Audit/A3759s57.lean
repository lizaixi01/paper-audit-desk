import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s57

noncomputable def PaperSupport {k : ℕ} {F : Type*} [Zero F]
    (c : Fin k → F) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i => c i ≠ 0

noncomputable def PaperWeight {k : ℕ} {F : Type*} [Zero F]
    (c : Fin k → F) : ℕ :=
  (PaperSupport c).card

noncomputable def PaperSpanRank {n k : ℕ} {F : Type*} [Field F]
    (c : Fin n → (Fin k → F)) (S : Finset (Fin n)) : ℕ :=
  Module.finrank F (Submodule.span F (c '' (S : Set (Fin n))))

noncomputable def PaperLocality {n k : ℕ} {F : Type*} [Field F]
    (c : Fin n → (Fin k → F)) (i : Fin n) : ℕ :=
  sInf {m : ℕ | ∃ (R : Finset (Fin n)) (a : Fin n → F),
    R.card = m ∧ c i = ∑ j ∈ R, a j • c j}

noncomputable def PaperInformationLocality {n k : ℕ} {F : Type*} [Field F]
    (c : Fin n → (Fin k → F)) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin n),
    Module.finrank F (Submodule.span F (c '' (I : Set (Fin n)))) = k ∧
    ∀ i ∈ I, PaperLocality c i ≤ r

noncomputable def PaperDistance {n k : ℕ} {F : Type*} [Field F]
    (c : Fin n → (Fin k → F)) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), PaperSpanRank c S ≤ k - 1 → S.card ≤ n - d

noncomputable def PaperSystematic {n k : ℕ} {F : Type*} [Field F]
    (c : Fin n → (Fin k → F)) : Prop :=
  ∃ I : Finset (Fin n), I.card = k ∧
    Module.finrank F (Submodule.span F (c '' (I : Set (Fin n)))) = k

noncomputable def PaperCanonical {n k r d : ℕ} {F : Type*} [Field F]
    (c : Fin n → (Fin k → F)) : Prop :=
  ∃ (I Cp Cpp : Finset (Fin n)),
    I.card = k ∧ Cp.card = k / r ∧ Cpp.card = d - 2 ∧
    (∀ x ∈ I, PaperWeight (c x) = 1) ∧
    Module.finrank F (Submodule.span F (c '' (I : Set (Fin n)))) = k ∧
    (∀ x ∈ Cp, PaperWeight (c x) = r) ∧
    (∀ x ∈ Cp, ∀ y ∈ Cp, x ≠ y → Disjoint (PaperSupport (c x)) (PaperSupport (c y))) ∧
    (∀ x ∈ Cpp, PaperWeight (c x) = k) ∧
    I ∪ Cp ∪ Cpp = Finset.univ ∧
    ∀ x ∈ I, ∀ y ∈ Cpp, Disjoint I Cpp ∧ Disjoint Cp Cpp

noncomputable def PaperStrongStatement {n k r d : ℕ} {F : Type*} [Field F]
    (c : Fin n → (Fin k → F)) : Prop :=
  PaperCanonical (n := n) (k := k) (r := r) (d := d) c

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F]
    (n k r d : ℕ) (c : Fin n → (Fin k → F)),
    0 < k → 0 < r → 0 < d →
    r ∣ k → r < k →
    n = k + k / r + d - 2 →
    PaperSystematic c →
    PaperInformationLocality c r →
    PaperDistance c d →
    PaperStrongStatement (n := n) (k := k) (r := r) (d := d) c →
    r < d + 3

end Audit.A3759s57
