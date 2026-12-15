import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3755s51

noncomputable def rankSet {F : Type*} [Field F] {k n : ℕ}
    (c : Fin n → (Fin k → F)) (S : Finset (Fin n)) : ℕ :=
  Module.finrank F (Submodule.span F (c '' (↑S : Set (Fin n))))

noncomputable def loc {F : Type*} [Field F] {k n : ℕ}
    (c : Fin n → (Fin k → F)) (i : Fin n) : ℕ :=
  sInf {r : ℕ | ∃ R : Finset (Fin n), i ∉ R ∧ R.card = r ∧
    ∃ coeff : Fin n → F, c i = ∑ j ∈ R, coeff j • c j}

def hasDistance {F : Type*} [Field F] {k n d : ℕ}
    (c : Fin n → (Fin k → F)) : Prop :=
  ∀ S : Finset (Fin n), rankSet c S ≤ k - 1 → S.card ≤ n - d

def hasInfoLoc {F : Type*} [Field F] {k n r : ℕ}
    (c : Fin n → (Fin k → F)) : Prop :=
  ∃ I : Finset (Fin n), rankSet c I = k ∧ ∀ i ∈ I, loc c i ≤ r

def isSystematic {F : Type*} [Field F] {k n : ℕ}
    (c : Fin n → (Fin k → F)) : Prop :=
  ∀ j : Fin k, ∃ i : Fin n, c i = Pi.single j (1 : F)

def claim_1 : Prop :=
  ∀ (F : Type*) (q n k r d : ℕ) [Field F] [Fintype F],
    Fintype.card F = q →
    ∀ c : Fin n → (Fin k → F),
    Function.Injective c →
    r < d + 3 →
    r ∣ k →
    r < k →
    n = k + k / r + d - 2 →
    isSystematic c →
    hasInfoLoc c (r := r) →
    hasDistance c (d := d) →
    ∃ I C' C'' : Finset (Fin n),
      I ∪ C' ∪ C'' = Finset.univ ∧
      Disjoint I C' ∧ Disjoint C' C'' ∧ Disjoint I C'' ∧
      (∀ i ∈ I ∪ C', loc c i = r) ∧
      (∀ i ∈ C'', loc c i > r)

end Audit.A3755s51
