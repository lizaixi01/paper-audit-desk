import Audit.A4123
import Audit.A4123s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8669

open Audit.A4123 Finset
private def pt22 (n : ℕ) : Fin n ↪ ℕ :=
  ⟨fun x => x.val + 1, fun _ _ h => Fin.ext (Nat.add_right_cancel h)⟩

private def fam22 (n : ℕ) : Finset (Fin n) ↪ Finset ℕ :=
  ⟨map (pt22 n), map_injective _⟩

def up {n : ℕ} (F : Finset (Finset (Fin n))) := F.map (fam22 n)

theorem up_card25 {n : ℕ} (F : Finset (Finset (Fin n))) : (up F).card = F.card :=
  card_map _

private theorem lift22 {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (s : Finset β) (h : ∀ x ∈ s, ∃ y, e y = x) :
    ∃ t : Finset α, t.map e = s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, map_empty _⟩
  | @insert a s _ ih =>
    obtain ⟨x, rfl⟩ := h a (mem_insert_self _ _)
    obtain ⟨t, rfl⟩ := ih (fun y hy => h y (mem_insert_of_mem hy))
    exact ⟨insert x t, map_insert _ _ _⟩

theorem up_onto25 {n k : ℕ} (F : Finset (Finset ℕ)) (h : uniformFam n k F) :
    ∃ G : Finset (Finset (Fin n)), up G = F := by
  apply lift22 (fam22 n)
  intro A ha
  apply lift22 (pt22 n)
  intro x hx
  have h1 := mem_Icc.mp ((mem_powersetCard.mp (h ha)).1 hx)
  refine ⟨⟨x-1, by omega⟩, ?_⟩
  change x - 1 + 1 = x
  omega

theorem up_uniform25 {n k : ℕ} (F : Finset (Finset (Fin n))) :
    uniformFam n k (up F) ↔ ∀ X ∈ F, X.card = k := by
  constructor
  · intro h X hx
    have h' := (mem_powersetCard.mp (h (mem_map_of_mem (fam22 n) hx))).2
    exact (card_map (pt22 n) (s := X)).symm.trans h'
  · intro h A ha
    obtain ⟨X,hx,rfl⟩ := mem_map.mp ha
    apply mem_powersetCard.mpr
    refine ⟨?_, (card_map (pt22 n) (s := X)).trans (h X hx)⟩
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hy
    exact mem_Icc.mpr ⟨Nat.succ_pos i.val,i.isLt⟩

private theorem meet25 {n : ℕ} (F : Finset (Finset (Fin n))) :
    meetsFam (up F) ↔ ∀ X ∈ F, ∀ Y ∈ F, (X ∩ Y).Nonempty := by
  have transfer (X Y : Finset (Fin n)) :
      ¬ Disjoint (fam22 n X) (fam22 n Y) ↔ (X ∩ Y).Nonempty := by
    change ¬ Disjoint (X.map (pt22 n)) (Y.map (pt22 n)) ↔ _
    rw [not_disjoint_iff_nonempty_inter, ← map_inter, map_nonempty]
  constructor
  · intro h X hX Y hY
    exact (transfer X Y).mp (h (mem_map_of_mem _ hX) (mem_map_of_mem _ hY))
  · intro h A hA B hB
    obtain ⟨X,hX,rfl⟩ := mem_map.mp hA
    obtain ⟨Y,hY,rfl⟩ := mem_map.mp hB
    exact (transfer X Y).mpr (h X hX Y hY)

-- Equivalence holds for any cardinality predicate, independent of the EKR bound.
private theorem transfer25 (n k : ℕ) (P : ℕ → Prop) :
    (∀ F, uniformFam n k F → meetsFam F → P F.card) ↔
    (∀ G : Finset (Finset (Fin n)), (∀ A ∈ G, A.card = k) →
      (∀ X ∈ G, ∀ Y ∈ G, (X ∩ Y).Nonempty) → P G.card) := by
  constructor
  · intro h G hu hm
    rw [← up_card25 G]
    exact h _ ((up_uniform25 G).mpr hu) ((meet25 G).mpr hm)
  · intro h F hu hm
    obtain ⟨G,rfl⟩ := up_onto25 F hu
    rw [up_card25]
    exact h G ((up_uniform25 G).mp hu) ((meet25 G).mp hm)

theorem solution : Audit.A4123.claim_1 ↔ Audit.A4123s1.claim_1 := by
  constructor
  · intro H n k _ hk hn
    exact (transfer25 n k (fun d => d ≤ (n-1).choose (k-1))).mp (H n k hk hn)
  · intro H n k hk hn
    exact (transfer25 n k (fun d => d ≤ (n-1).choose (k-1))).mpr (H n k (by omega) hk hn)

end Sub.S8669
