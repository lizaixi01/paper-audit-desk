import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2648s4

noncomputable def q_norm (F : Type) [Field F] [Fintype F] (f : Polynomial F) : ℝ :=
  (Fintype.card F : ℝ) ^ f.natDegree

noncomputable def Q_prefix (F : Type) [Field F] (J : ℕ) (p : Fin J → Polynomial F)
    (ν : Fin J → ℕ) (k : ℕ) : Polynomial F :=
  ∏ i : Fin J, if (i : ℕ) < k then (p i) ^ (ν i) else 1

def coset_Q (F : Type) [Field F] (Q : Polynomial F)
    (f : Polynomial F ⧸ Ideal.span {Q}) : Set (Polynomial F) :=
  { h : Polynomial F | Ideal.Quotient.mk (Ideal.span {Q}) h = f }

def arith_prog (F : Type) [Field F] (a d : Polynomial F) : Set (Polynomial F) :=
  { h : Polynomial F | d ∣ h - a }

def B_set (F : Type) [Field F] (n : ℕ) (a d : Fin n → Polynomial F)
    (J : ℕ) (p : Fin J → Polynomial F) (ν : Fin J → ℕ) (Q : Polynomial F)
    (j : Fin J) : Set (Polynomial F ⧸ Ideal.span {Q}) :=
  { fbar : Polynomial F ⧸ Ideal.span {Q} |
    ∃ i : Fin n, d i ∣ Q_prefix F J p ν ((j : ℕ) + 1) ∧
      ¬ (d i ∣ Q_prefix F J p ν (j : ℕ)) ∧
      ∃ f ∈ coset_Q F Q fbar, f ∈ arith_prog F (a i) (d i) }

def fibre_prev (F : Type) [Field F] (J : ℕ) (p : Fin J → Polynomial F)
    (ν : Fin J → ℕ) (Q : Polynomial F) (j : Fin J)
    (fbar : Polynomial F ⧸ Ideal.span {Q}) : Set (Polynomial F ⧸ Ideal.span {Q}) :=
  { gbar : Polynomial F ⧸ Ideal.span {Q} |
    ∃ g ∈ coset_Q F Q gbar, ∃ f ∈ coset_Q F Q fbar,
      Q_prefix F J p ν (j : ℕ) ∣ g - f }

noncomputable def alpha_j (F : Type) [Field F] (n : ℕ) (a d : Fin n → Polynomial F)
    (J : ℕ) (p : Fin J → Polynomial F) (ν : Fin J → ℕ) (Q : Polynomial F)
    (j : Fin J) (fbar : Polynomial F ⧸ Ideal.span {Q}) : ℝ :=
  ((fibre_prev F J p ν Q j fbar ∩ B_set F n a d J p ν Q j).ncard : ℝ) /
    ((fibre_prev F J p ν Q j fbar).ncard : ℝ)

open Classical in
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (a d : Fin n → Polynomial F)
    (J : ℕ) (p : Fin J → Polynomial F) (ν : Fin J → ℕ) (Q : Polynomial F),
    (∀ i : Fin n, (d i).Monic ∧ 0 < (d i).natDegree) →
    (∀ i₁ i₂ : Fin n, i₁ ≤ i₂ → (d i₁).natDegree ≤ (d i₂).natDegree) →
    Q.Monic →
    (∀ i : Fin n, d i ∣ Q) →
    (∀ m : Polynomial F, (∀ i : Fin n, d i ∣ m) → Q ∣ m) →
    (∀ k : Fin J, (p k).Monic ∧ Irreducible (p k) ∧ 0 < ν k) →
    Function.Injective p →
    (∀ k₁ k₂ : Fin J, k₁ ≤ k₂ → (p k₁).natDegree ≤ (p k₂).natDegree) →
    Q = ∏ k : Fin J, (p k) ^ (ν k) →
    ∀ (fbar : Polynomial F ⧸ Ideal.span {Q}) (j : Fin J),
      alpha_j F n a d J p ν Q j fbar ≤
        ∑ r ∈ Finset.Icc 1 (ν j),
          ∑ᶠ g : Polynomial F,
            if g.Monic ∧ g ∣ Q_prefix F J p ν (j : ℕ) then
              ∑ i : Fin n,
                if d i = g * (p j) ^ r then
                  (if coset_Q F Q fbar ⊆ arith_prog F (a i) g then (1 : ℝ) else 0) /
                    (q_norm F (p j)) ^ r
                else 0
            else 0

end Audit.A2648s4
