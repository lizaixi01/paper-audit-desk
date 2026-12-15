import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s105

/-- The binary space Ē: vectors written (a|b) with a, b ∈ F_2^n. -/
def E (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

instance (n : ℕ) : AddCommGroup (E n) := inferInstanceAs (AddCommGroup ((Fin n → ZMod 2) × (Fin n → ZMod 2)))

instance (n : ℕ) : Module (ZMod 2) (E n) := inferInstanceAs (Module (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))

/-- The symplectic inner product ((a|b),(a'|b')) = a·b' + a'·b of the paper (Eq. (1)). -/
def ip {n : ℕ} (v w : E n) : ZMod 2 :=
  (∑ i, v.1 i * w.2 i) + ∑ i, w.1 i * v.2 i

/-- The weight of (a|b): the number of coordinates i with a_i = 1 or b_i = 1. -/
def wt {n : ℕ} (v : E n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => v.1 i ≠ 0 ∨ v.2 i ≠ 0).card

/-- A subspace S is contained in its dual S^⊥ (is totally isotropic). -/
def selfOrth {n : ℕ} (S : Submodule (ZMod 2) (E n)) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, ip v w = 0

/-- Membership of a vector w in the dual S^⊥. -/
def inDual {n : ℕ} (S : Submodule (ZMod 2) (E n)) (w : E n) : Prop :=
  ∀ v ∈ S, ip w v = 0

def claim_1 : Prop :=
  ∀ p : ℕ × ℕ × ℕ,
    p ∈ [(7, 0, 4), (15, 4, 5), (15, 7, 4), (16, 8, 4), (19, 3, 3), (22, 14, 4), (25, 0, 10)] →
      ¬ ∃ S : Submodule (ZMod 2) (E p.1),
          Module.finrank (ZMod 2) ↥S = p.1 - p.2.1 ∧
          selfOrth S ∧
          ∀ w : E p.1, inDual S w → w ∉ S → p.2.2 ≤ wt w

end Audit.A3807s105
