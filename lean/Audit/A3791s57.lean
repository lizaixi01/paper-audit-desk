import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3791s57

noncomputable def wt {k : ℕ} {F : Type} [Field F] (v : Fin k → F) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => v i ≠ 0)).card

noncomputable def supp {k : ℕ} {F : Type} [Field F] (v : Fin k → F) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun i => v i ≠ 0)

def locLE {n k r : ℕ} {F : Type} [Field F] (c : Fin n → (Fin k → F)) (i : Fin n) : Prop :=
  ∃ R : Finset (Fin n), R.card ≤ r ∧ ∃ lam : Fin n → F,
    c i = ∑ j ∈ R, lam j • c j

def infoLoc {n k r : ℕ} {F : Type} [Field F] (c : Fin n → (Fin k → F)) : Prop :=
  ∃ I : Finset (Fin n), I.card = k ∧
    Submodule.span F ((fun i : Fin n => c i) '' (I : Set (Fin n))) = ⊤ ∧
    ∀ i ∈ I, locLE c i (r := r)

def isSystematic {n k : ℕ} {F : Type} [Field F] (c : Fin n → (Fin k → F)) : Prop :=
  ∃ f : Fin k → Fin n, Function.Injective f ∧ ∀ i, c (f i) = Pi.single i 1

def isCanonical {n k d r : ℕ} {F : Type} [Field F] (c : Fin n → (Fin k → F)) : Prop :=
  ∃ I C1 C2 : Finset (Fin n),
    Disjoint I C1 ∧ Disjoint I C2 ∧ Disjoint C1 C2 ∧
    I ∪ C1 ∪ C2 = Finset.univ ∧
    I.card = k ∧ C1.card = k / r ∧ C2.card = d - 2 ∧
    (∃ f : Fin k → Fin n, Function.Injective f ∧ (∀ i, f i ∈ I) ∧
      ∀ i, c (f i) = Pi.single i 1) ∧
    (∃ g : Fin (k / r) → Fin n, Function.Injective g ∧ (∀ t, g t ∈ C1) ∧
      ∀ t, wt (c (g t)) = r) ∧
    (∃ blocks : Fin (k / r) → Finset (Fin k),
      (∀ t t', t ≠ t' → Disjoint (blocks t) (blocks t')) ∧
      (Finset.univ.biUnion blocks) = Finset.univ ∧
      ∀ t, ∃ g : Fin (k / r) → Fin n,
        Function.Injective g ∧ (∀ s, g s ∈ C1) ∧ supp (c (g t)) = blocks t ∧ wt (c (g t)) = r) ∧
    ∀ i ∈ C2, wt (c i) = k

def isNKDC {n k d : ℕ} {F : Type} [Field F] (c : Fin n → (Fin k → F)) : Prop :=
  Submodule.span F (Set.range c) = ⊤ ∧
  ∀ S : Finset (Fin n),
    Module.finrank F (Submodule.span F ((fun i : Fin n => c i) '' (S : Set (Fin n)))) ≤ k - 1 →
    (S.card : ℤ) ≤ (n : ℤ) - d

def strongStatement (F : Type) [Field F] [Fintype F] (n k d r : ℕ) : Prop :=
  ∀ c : Fin n → (Fin k → F),
    isNKDC (d := d) c → isSystematic c → infoLoc (r := r) c → isCanonical (d := d) (r := r) c

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k d r : ℕ),
    r < k → r ∣ k → (n : ℤ) = (k : ℤ) + ((k / r : ℕ) : ℤ) + (d : ℤ) - 2 →
    ((d < r + 3 → strongStatement F n k d r) ∧
      (strongStatement F n k d r → r < d + 3))

end Audit.A3791s57
