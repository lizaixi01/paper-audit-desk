import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3755s50

def loc_le {F : Type} [Field F] {k : ℕ}
    (C : Finset (Fin k → F)) (c : Fin k → F) (r : ℕ) : Prop :=
  c ∈ C ∧ ∃ R : Finset (Fin k → F), R ⊆ C ∧ R.card ≤ r ∧
    c ∈ Submodule.span F (R : Set (Fin k → F))

def info_loc {F : Type} [Field F] {k : ℕ}
    (C : Finset (Fin k → F)) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin k → F), I ⊆ C ∧
    Submodule.span F (I : Set (Fin k → F)) = ⊤ ∧
    ∀ c ∈ I, loc_le C c r

def has_dist {F : Type} [Field F] {k n d : ℕ}
    (C : Finset (Fin k → F)) : Prop :=
  C.card = n ∧
    ∀ S : Finset (Fin k → F), S ⊆ C →
      Submodule.span F (S : Set (Fin k → F)) < ⊤ → S.card ≤ n - d

def is_rd_code {F : Type} [Field F] {k n d r : ℕ}
    (C : Finset (Fin k → F)) : Prop :=
  has_dist (n := n) (d := d) C ∧ info_loc C r

def claim_1 : Prop :=
  ∀ (k d r : ℕ) (F : Type) [Field F] [Fintype F],
    ¬ r ∣ k →
    r ≥ 1 →
    d ≥ 2 →
    ∀ (C : Finset (Fin k → F)),
      is_rd_code (n := C.card) (d := d) (r := r) C →
      ∃ (k' : ℕ) (C' : Finset (Fin k' → F)),
        k < k' ∧
        r ∣ k' ∧
        is_rd_code (n := C'.card) (d := d) (r := r) C' ∧
        C'.card - k' = C.card - k

end Audit.A3755s50
