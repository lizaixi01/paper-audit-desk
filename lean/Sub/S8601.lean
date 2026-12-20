import Audit.A4123
import Audit.A4123s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8601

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


private theorem up_q {n : ℕ} (q : ℕ) (F G : Finset (Finset (Fin n))) :
    qCross5 q (up F) (up G) ↔ ∀ X ∈ F, ∀ Y ∈ G, q ≤ (X ∩ Y).card := by
  unfold qCross5 up
  simp only [forall_mem_map]
  change (∀ X ∈ F, ∀ Y ∈ G, q ≤ (X.map (pt22 n) ∩ Y.map (pt22 n)).card) ↔ _
  simp only [← map_inter, card_map]

theorem solution : Audit.A4123.claim_16 ↔ Audit.A4123s16.claim_1 := by
  constructor
  · intro H n k l q hn hk hl hq hb hp hc A B ha hB hu hv hi
    have b := H n k l q hn hk hl hq hb hp hc (up A) (up B)
      ((up_uniform A).mpr hu) ((up_uniform B).mpr hv)
      ((up_ne A).mpr ha) ((up_ne B).mpr hB) ((up_q q A B).mpr hi)
    rw [up_card, up_card] at b
    exact b
  · intro H n k l q hn hk hl hq hb hp hc A B hu hv ha hB hi
    obtain ⟨F,rfl⟩ := up_onto A hu
    obtain ⟨G,rfl⟩ := up_onto B hv
    rw [up_card, up_card]
    exact H n k l q hn hk hl hq hb hp hc F G ((up_ne F).mp ha) ((up_ne G).mp hB)
      ((up_uniform F).mp hu) ((up_uniform G).mp hv) ((up_q q F G).mp hi)

end Sub.S8601
