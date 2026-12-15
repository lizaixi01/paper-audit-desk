import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3858s9

noncomputable def wt {F : Type*} [Field F] {m : ℕ} (v : Fin m → F) : ℕ :=
  Set.ncard {i : Fin m | v i ≠ 0}

def codeEnc {F : Type*} [Field F] {n k : ℕ} (c : Fin n → (Fin k → F))
    (x : Fin k → F) : Fin n → F :=
  fun i => ∑ j : Fin k, c i j * x j

def codeFullRank {F : Type*} [Field F] {n k : ℕ} (c : Fin n → (Fin k → F)) : Prop :=
  Submodule.span F (Set.range c) = ⊤

noncomputable def codeDistance {F : Type*} [Field F] {n k : ℕ}
    (c : Fin n → (Fin k → F)) (d : ℕ) : Prop :=
  (∀ x : Fin k → F, x ≠ 0 → d ≤ wt (codeEnc c x)) ∧
    ∃ x : Fin k → F, x ≠ 0 ∧ wt (codeEnc c x) = d

def codeLocality {F : Type*} [Field F] {n k : ℕ} (c : Fin n → (Fin k → F)) (r : ℕ) : Prop :=
  ∀ i : Fin n, ∃ R : Finset (Fin n), i ∉ R ∧ R.card ≤ r ∧
    c i ∈ Submodule.span F (Set.range (fun j : (↑R : Set (Fin n)) => c j.val))

noncomputable def claim_1 : Prop :=
  ∀ (n k r d : ℕ), 2 < d → d < r + 3 → r ∣ k → n = k + k / r + d - 2 →
    ∀ (F : Type*) [Field F] [Fintype F],
      ¬ ∃ c : Fin n → (Fin k → F),
        codeFullRank c ∧ codeDistance c d ∧ codeLocality c r

end Audit.A3858s9
