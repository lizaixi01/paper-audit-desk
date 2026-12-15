import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3755s18

noncomputable def suppFinset {F : Type*} [Zero F] {n : ℕ} (v : Fin n → F) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i => v i ≠ 0) (fun i => Classical.propDecidable _) Finset.univ

def IsKCore {F : Type*} [Field F] {n : ℕ} (k : ℕ) (L : Submodule F (Fin n → F)) (S : Finset (Fin n)) : Prop :=
  S.card = k ∧ ∀ v ∈ L, ¬ suppFinset v ⊆ S

def coreM {n t : ℕ} (P0 : Finset (Fin n)) (P : Fin t → Finset (Fin n)) : Finset (Fin n) :=
  P0 \ Finset.univ.biUnion P

noncomputable def claim_1 : Prop :=
  ∀ (n k t r d q : ℕ) (F : Type) [Field F] [Fintype F],
    Fintype.card F = q →
    2 < d →
    d < r + 3 →
    r < k →
    t * r = k →
    ∀ (P0 : Finset (Fin n)) (P : Fin t → Finset (Fin n)) (v : Fin (t + 1) → (Fin n → F)),
      (P0.card : ℤ) = (k : ℤ) - ((t : ℤ) - 1) * ((d : ℤ) - 3) + 1 →
      (∀ i, (P i).card = r) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      (∀ i, ((P i ∩ P0).card : ℤ) = (r : ℤ) - (d : ℤ) + 3) →
      suppFinset (v 0) = P0 →
      (∀ i : Fin t, suppFinset (v i.succ) = P i) →
      (∃ a : F, a ≠ 0 ∧ ∀ i ∈ P0, v 0 i = a) →
      (∀ (i : Fin t) (x y : Fin n), x ∈ P i → y ∈ P i → x ≠ y → v i.succ x ≠ v i.succ y) →
      ((coreM P0 P).card : ℤ) = (k : ℤ) - ((t : ℤ) - 1) * ((d : ℤ) - 3) + 1 - (t : ℤ) * ((r : ℤ) - (d : ℤ) + 3) ∧
      ((coreM P0 P).card : ℤ) = (d : ℤ) - 2 ∧
      ∀ K : Finset (Fin n), K.card = k →
        (IsKCore k (Submodule.span F (Set.range v)) K ↔
          (∀ i, ¬ P i ⊆ K) ∧
          ((¬ coreM P0 P ⊆ K) ∨
           (coreM P0 P ⊆ K ∧ ∃ i, (((P i ∩ P0 ∩ K).card : ℤ) < (r : ℤ) - (d : ℤ) + 2 ∨
            (((P i ∩ P0 ∩ K).card : ℤ) = (r : ℤ) - (d : ℤ) + 2 ∧ ¬ (P i \ P0) ⊆ K)))))

end Audit.A3755s18
