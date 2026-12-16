import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3755s18

open Classical

noncomputable def paperSupp {F : Type*} [Zero F] {n : ℕ} (v : Fin n → F) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i ≠ 0)

noncomputable def paperKCore {F : Type*} [Field F] {n k : ℕ}
    (L : Submodule F (Fin n → F)) (S : Finset (Fin n)) : Prop :=
  S.card = k ∧ ∀ v ∈ L, ¬ (paperSupp v ⊆ S)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k r d t : ℕ),
    0 < n → 0 < k → 0 < r → 0 < d →
    2 < d → d < r + 3 → r < k → r ∣ k →
    (∃ p m : ℕ, p.Prime ∧ 0 < m ∧ Fintype.card F = p ^ m) →
    k * n ^ k < Fintype.card F →
    n = k + k / r + d - 2 →
    t = k / r →
    ∀ (P : ℕ → Finset (Fin n)) (v : ℕ → (Fin n → F)),
      ((P 0).card : ℤ) = (k : ℤ) - ((t : ℤ) - 1) * ((d : ℤ) - 3) + 1 →
      (∀ i ∈ Finset.Icc 1 t, (P i).card = r + 1) →
      (∀ i ∈ Finset.Icc 1 t, ∀ j ∈ Finset.Icc 1 t, i ≠ j → Disjoint (P i) (P j)) →
      (∀ i ∈ Finset.Icc 1 t, ((P 0 ∩ P i).card : ℤ) = (r : ℤ) - (d : ℤ) + 3) →
      (∀ i ∈ Finset.range (t + 1), paperSupp (v i) = P i) →
      (∀ a ∈ P 0, ∀ b ∈ P 0, v 0 a = v 0 b) →
      (∀ i ∈ Finset.Icc 1 t, ∀ a ∈ P i, ∀ b ∈ P i, a ≠ b → v i a ≠ v i b) →
      let L := Submodule.span F (Set.range (fun i : Fin (t + 1) => v i.val));
      let M := P 0 \ (Finset.biUnion (Finset.Icc 1 t) (fun i => P i));
      ∀ K : Finset (Fin n), K.card = k →
        (paperKCore (F := F) (n := n) (k := k) L K ↔
          ((∀ i ∈ Finset.Icc 1 t, ¬ (P i ⊆ K)) ∧
            (¬ (M ⊆ K) ∨
              (M ⊆ K ∧
                ∃ i ∈ Finset.Icc 1 t,
                  ((P i ∩ P 0 ∩ K).card : ℤ) < (r : ℤ) - (d : ℤ) + 2 ∨
                    (((P i ∩ P 0 ∩ K).card : ℤ) = (r : ℤ) - (d : ℤ) + 2 ∧
                      ¬ ((P i \ P 0) ⊆ K))))))

end Audit.A3755s18
