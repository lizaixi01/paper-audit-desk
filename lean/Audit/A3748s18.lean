import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3748s18

def suppSet {n : ℕ} {F : Type} [Zero F] (v : Fin n → F) : Set (Fin n) :=
  {i | v i ≠ 0}

def kCore {n : ℕ} {F : Type} [Field F] (k : ℕ) (L : Submodule F (Fin n → F)) (S : Finset (Fin n)) : Prop :=
  S.card = k ∧ ∀ v ∈ L, ¬ suppSet v ⊆ ↑S

def mSet {n t : ℕ} (P : Fin (t + 1) → Finset (Fin n)) : Finset (Fin n) :=
  P 0 \ (Finset.univ.filter (fun i : Fin (t + 1) => 1 ≤ i.val)).biUnion P

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k r d q t : ℕ),
    q = Fintype.card F →
    (∃ p e : ℕ, p.Prime ∧ e ≠ 0 ∧ q = p ^ e) →
    q > k * n ^ k →
    2 < d →
    d < r + 3 →
    r < k →
    r ∣ k →
    t * r = k →
    n = k + t + d - 2 →
    ∀ (v : Fin (t + 1) → (Fin n → F)) (L : Submodule F (Fin n → F)) (P : Fin (t + 1) → Finset (Fin n)),
      L = Submodule.span F (Set.range v) →
      (∀ i, ↑(P i) = suppSet (v i)) →
      ((P 0).card : ℤ) = (k : ℤ) - ((t : ℤ) - 1) * ((d : ℤ) - 3) + 1 →
      (∀ i, 1 ≤ i.val → (P i).card = r + 1) →
      (∀ i j, 1 ≤ i.val → 1 ≤ j.val → i ≠ j → Disjoint (P i) (P j)) →
      (∀ i, 1 ≤ i.val → ((P 0 ∩ P i).card : ℤ) = (r : ℤ) - (d : ℤ) + 3) →
      (∀ a ∈ P 0, ∀ b ∈ P 0, v 0 a = v 0 b) →
      (∀ i, 1 ≤ i.val → ∀ a ∈ P i, ∀ b ∈ P i, a ≠ b → v i a ≠ v i b) →
      ((mSet P).card : ℤ) = (k : ℤ) - ((t : ℤ) - 1) * ((d : ℤ) - 3) + 1 - (t : ℤ) * ((r : ℤ) - (d : ℤ) + 3) ∧
      ((mSet P).card : ℤ) = (d : ℤ) - 2 ∧
      ∀ K : Finset (Fin n), K.card = k →
        (kCore k L K ↔
          (∀ i, 1 ≤ i.val → ¬ P i ⊆ K) ∧
          (¬ mSet P ⊆ K ∨
            (mSet P ⊆ K ∧ ∃ i, 1 ≤ i.val ∧
              (((P i ∩ P 0 ∩ K).card : ℤ) < (r : ℤ) - (d : ℤ) + 2 ∨
                (((P i ∩ P 0 ∩ K).card : ℤ) = (r : ℤ) - (d : ℤ) + 2 ∧ ¬ P i \ P 0 ⊆ K)))))

end Audit.A3748s18
