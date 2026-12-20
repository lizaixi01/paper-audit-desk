import Audit.A4123
import Audit.A4123s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8600

open Audit.A4123 Finset
private def pt22 (n : ℕ) : Fin n ↪ ℕ :=
  ⟨fun x => x.val + 1, fun _ _ h => Fin.ext (Nat.add_right_cancel h)⟩

private def fam22 (n : ℕ) : Finset (Fin n) ↪ Finset ℕ :=
  ⟨map (pt22 n), map_injective _⟩

def up {n : ℕ} (F : Finset (Finset (Fin n))) := F.map (fam22 n)

theorem up_card {n : ℕ} (F : Finset (Finset (Fin n))) : (up F).card = F.card :=
  card_map _

theorem up_ne {n : ℕ} (F : Finset (Finset (Fin n))) : (up F).Nonempty ↔ F.Nonempty :=
  map_nonempty

private theorem lift22 {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (s : Finset β) (h : ∀ x ∈ s, ∃ y, e y = x) :
    ∃ t : Finset α, t.map e = s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, map_empty _⟩
  | @insert a s _ ih =>
    obtain ⟨x, rfl⟩ := h a (mem_insert_self _ _)
    obtain ⟨t, rfl⟩ := ih (fun y hy => h y (mem_insert_of_mem hy))
    exact ⟨insert x t, map_insert _ _ _⟩

theorem up_onto {n k : ℕ} (F : Finset (Finset ℕ)) (h : uniformFam n k F) :
    ∃ G : Finset (Finset (Fin n)), up G = F := by
  apply lift22 (fam22 n)
  intro A ha
  apply lift22 (pt22 n)
  intro x hx
  have h1 := mem_Icc.mp ((mem_powersetCard.mp (h ha)).1 hx)
  refine ⟨⟨x-1, by omega⟩, ?_⟩
  change x - 1 + 1 = x
  omega

theorem up_uniform {n k : ℕ} (F : Finset (Finset (Fin n))) :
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

theorem up_cross {n : ℕ} (F G : Finset (Finset (Fin n))) :
    crossX (up F) (up G) ↔ ∀ X ∈ F, ∀ Y ∈ G, (X ∩ Y).Nonempty := by
  unfold crossX up
  simp only [forall_mem_map, not_disjoint_iff_nonempty_inter]
  change (∀ X ∈ F, ∀ Y ∈ G, (X.map (pt22 n) ∩ Y.map (pt22 n)).Nonempty) ↔ _
  simp only [← map_inter, map_nonempty]


private theorem positive10 {n t : ℕ} {k : Fin (t+2) → ℕ}
    {A : Fin (t+2) → Finset (Finset (Fin n))}
    (he : ∀ i, (A i).Nonempty)
    (hu : ∀ i, ∀ X ∈ A i, X.card = k i)
    (hx : ∀ i j, i ≠ j → ∀ X ∈ A i, ∀ Y ∈ A j, (X ∩ Y).Nonempty)
    (i : Fin (t+2)) : 0 < k i := by
  have other : ∃ j, i ≠ j := by
    by_cases h : i = 0
    · exact ⟨1, h.symm ▸ Fin.zero_ne_one⟩
    · exact ⟨0, h⟩
  obtain ⟨j,hj⟩ := other
  obtain ⟨X,hX⟩ := he i
  obtain ⟨Y,hY⟩ := he j
  obtain ⟨a,ha⟩ := hx i j hj X hX Y hY
  rw [← hu i X hX]
  exact card_pos.mpr ⟨a, (mem_inter.mp ha).1⟩

theorem solution : Audit.A4123.claim_10 ↔ Audit.A4123s10.claim_1 := by
  constructor
  · intro H n t ht k A
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' ht
    dsimp only
    intro he hu hx ho hn
    have h := H n s k (fun {_ _} hij => ho _ _ hij) (positive10 he hu hx) hn
      (fun i => up (A i)) ⟨fun i => (up_uniform _).mpr (hu i),
        fun i j hij => (up_cross _ _).mpr (hx i j hij)⟩
      (fun i => (up_ne _).mpr (he i))
    simp only [up_card] at h
    exact h
  · intro H n t k ho _ hn A hu he
    choose G hG using fun i => up_onto (A i) (hu.1 i)
    have h := H n (t+2) (Nat.le_add_left 2 t) k G
      (fun i => (up_ne _).mp (by rw [hG]; exact he i))
      (fun i => (up_uniform _).mp (by rw [hG]; exact hu.1 i))
      (fun i j hij => (up_cross _ _).mp (by rw [hG,hG]; exact hu.2 i j hij))
      (fun _ _ hij => ho hij) hn
    have hc (i) : (G i).card = (A i).card := by rw [← up_card, hG]
    simp only [hc] at h
    exact h

end Sub.S8600
