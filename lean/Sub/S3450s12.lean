import Mathlib
import Audit.A3450
import Audit.A3450s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s12

open Finset

private abbrev forget {k : ℕ} {X : Type} :
    {s : Fin k → X // Function.Injective s} ↪ (Fin k → X) :=
  Function.Embedding.subtype Function.Injective

private theorem constantCount {k r : ℕ} (hk : 0 < k) {X : Type}
    [Fintype X] [DecidableEq X] (T : Finset {s : Fin k → X // Function.Injective s})
    (c : X → Fin r) :
    ((T.map forget).filter (fun s => ∃ i : Fin r, ∀ j : Fin k, c (s j) = i)).card =
    (T.filter (fun s => ∀ i j : Fin k, c (s.1 i) = c (s.1 j))).card := by
  rw [filter_map, card_map]
  congr 1
  apply filter_congr
  intro s _
  constructor
  · rintro ⟨a, h⟩ i j
    exact (h i).trans (h j).symm
  · intro h
    exact ⟨c (s.val ⟨0,hk⟩), fun j => h j ⟨0,hk⟩⟩

private theorem mean {k r : ℕ} {X : Type}
    (T : Finset {s : Fin k → X // Function.Injective s}) (g : Fin r → X → ℝ) :
    Audit.A3450.avg (T.map forget) (fun s => ∑ i, ∏ j, g i (s j)) =
    (∑ s ∈ T, ∑ i, ∏ j, g i (s.1 j)) / (T.card : ℝ) := by
  rw [Audit.A3450.avg, card_map, sum_map, div_eq_mul_inv, mul_comm]
  rfl

theorem solution : Audit.A3450.claim_12 ↔ Audit.A3450s12.claim_1 := by
  constructor
  · intro h k r hk hr β hb X _ _ T hn hc g hg hp
    rw [← mean]
    refine h k r hk hr β hb X (T.map forget) hn.map ?_ ?_ g hg hp
    · intro s hs
      obtain ⟨t, _, rfl⟩ := mem_map.mp hs
      exact t.property
    · intro c
      rw [card_map, constantCount hk]
      exact hc c
  · intro h k r hk hr β hb X _ _ S hn hi hc g hg hp
    classical
    let T := S.subtype Function.Injective
    have he : T.map forget = S :=
      (subtype_map Function.Injective).trans (filter_eq_self.mpr hi)
    have ht : T.Nonempty := by
      rw [← he, map_nonempty] at hn
      exact hn
    rw [← he, mean]
    refine h k r hk hr β hb X T ht ?_ g hg hp
    intro c
    have hc' := hc c
    rw [← he, card_map, constantCount hk] at hc'
    exact hc'

end Sub.S3450s12
