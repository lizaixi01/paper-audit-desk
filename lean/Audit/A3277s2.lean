import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3277s2

def f_1 {Z : Type} [AddCommGroup Z] (v : Z × Z × Z) : Z × Z :=
  (v.1 + v.2.1, v.1 + v.2.2)

def f_2 {Z : Type} [AddCommGroup Z] (v : Z × Z × Z) : Z × Z :=
  (v.2.1, v.2.2)

def f_3 {Z : Type} [AddCommGroup Z] (v : Z × Z × Z) : Z × Z :=
  (v.1 + v.2.1, v.2.2)

def claim_1 : Prop :=
  ∀ (Z : Type) [AddCommGroup Z] [DecidableEq Z] (N : ℕ), 0 < N →
  ∀ (A B C : Finset Z), A.card ≤ N → B.card ≤ N → C.card ≤ N →
  ∀ (G : Finset (Z × Z)), G ⊆ A ×ˢ B →
    C = G.image (fun p => p.1 + p.2) →
    ∀ (a_0 b_0 bp_0 a_1 b_1 bp_1 a_2 b_2 bp_2 a_3 b_3 bp_3 : Z),
      a_0 ∈ A ∧ b_0 ∈ B ∧ bp_0 ∈ B ∧ (a_0, b_0) ∈ G ∧ (a_0, bp_0) ∈ G →
      a_1 ∈ A ∧ b_1 ∈ B ∧ bp_1 ∈ B ∧ (a_1, b_1) ∈ G ∧ (a_1, bp_1) ∈ G →
      a_2 ∈ A ∧ b_2 ∈ B ∧ bp_2 ∈ B ∧ (a_2, b_2) ∈ G ∧ (a_2, bp_2) ∈ G →
      a_3 ∈ A ∧ b_3 ∈ B ∧ bp_3 ∈ B ∧ (a_3, b_3) ∈ G ∧ (a_3, bp_3) ∈ G →
      f_1 (a_0, b_0, bp_0) = f_1 (a_1, b_1, bp_1) →
      f_2 (a_1, b_1, bp_1) = f_2 (a_2, b_2, bp_2) →
      f_3 (a_2, b_2, bp_2) = f_3 (a_3, b_3, bp_3) →
      a_0 + b_0 = a_1 + b_1 ∧
      a_0 + bp_0 = a_1 + bp_1 ∧
      b_1 = b_2 ∧
      b_2 = bp_2

end Audit.A3277s2
