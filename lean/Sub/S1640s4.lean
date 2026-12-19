import Mathlib
import Audit.A1640
import Audit.A1640s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1640s4

open scoped Classical

set_option maxHeartbeats 100000 in
theorem total_le {n : ℕ} {S B : Finset (Fin n)} (h : (Audit.A1640.schubertMatroid n S).indep B) : B.card ≤ S.card := by
  cases n with
  | zero => rw [Finset.eq_empty_of_isEmpty B, Finset.eq_empty_of_isEmpty S]
  | succ n =>
    have hx := h (0 : Fin (n+1))
    change (B.filter (fun y => 0 ≤ y)).card ≤ (S.filter (fun y => 0 ≤ y)).card at hx
    rw [Finset.filter_true_of_mem (fun _ _ => Fin.zero_le _), Finset.filter_true_of_mem (fun _ _ => Fin.zero_le _)] at hx
    exact hx

set_option maxHeartbeats 100000 in
theorem basis_size {n : ℕ} {S B : Finset (Fin n)} (h : Audit.A1640.isBasis (Audit.A1640.schubertMatroid n S) B) : B.card = S.card := by
  apply le_antisymm (total_le h.1)
  by_contra! hlt
  have hS : (Audit.A1640.schubertMatroid n S).indep S := fun _ => le_rfl
  obtain ⟨j, hj, hind⟩ := (Audit.A1640.schubertMatroid n S).exchange h.1 hS hlt
  have heq := h.2 (insert j B) hind (Finset.subset_insert _ _)
  exact (Finset.mem_sdiff.mp hj).2 (heq ▸ Finset.mem_insert_self j B)

set_option maxHeartbeats 100000 in
theorem tail_card {n k : ℕ} (T : Finset (Fin n)) (h : T.card = k) (x : Fin n) :
    (T.filter (fun y => x ≤ y)).card =
      (Finset.univ.filter (fun i : Fin k => x ≤ T.orderEmbOfFin h i)).card := by
  calc
    _ = ((Finset.univ.map (T.orderEmbOfFin h).toEmbedding).filter (fun y => x ≤ y)).card :=
      congrArg (fun U : Finset (Fin n) => (U.filter (fun y => x ≤ y)).card) (T.map_orderEmbOfFin_univ h).symm
    _ = _ := by rw [Finset.filter_map, Finset.card_map]; rfl

set_option maxHeartbeats 100000 in
theorem order_tail {n : ℕ} (B S : Finset (Fin n)) (h : B.card = S.card) :
    (∀ x : Fin n, (B.filter (fun y => x ≤ y)).card ≤ (S.filter (fun y => x ≤ y)).card) ↔
      (∀ i : Fin S.card, B.orderEmbOfFin h i ≤ S.orderEmbOfFin rfl i) := by
  constructor
  · intro ht j
    by_contra! hj
    let eB := B.orderEmbOfFin h
    let eS := S.orderEmbOfFin rfl
    let P := Finset.univ.filter (fun i : Fin S.card => eB j ≤ eS i)
    let Q := Finset.univ.filter (fun i : Fin S.card => eB j ≤ eB i)
    have hsub : P ⊆ Q := by
      intro i hi
      have hi' : eB j ≤ eS i := (Finset.mem_filter.mp hi).2
      have hji : j ≤ i := by
        by_contra! hij
        have hle := eS.monotone hij.le
        exact (not_le_of_gt hj) (hi'.trans hle)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eB.monotone hji⟩
    have hlt : P ⊂ Q := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, by
      intro he
      have hmem : j ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      have hmem' : j ∈ P := he.symm ▸ hmem
      exact (not_le_of_gt hj) (Finset.mem_filter.mp hmem').2⟩
    have hc := ht (eB j)
    rw [tail_card B h, tail_card S rfl] at hc
    exact (not_lt_of_ge hc) (Finset.card_lt_card hlt)
  · intro hp x
    rw [tail_card B h, tail_card S rfl]
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans (hp i)⟩

set_option maxHeartbeats 100000 in
theorem basis_eq {n : ℕ} (B S : Finset (Fin n)) :
    Audit.A1640.isBasis (Audit.A1640.schubertMatroid n S) B ↔ B ∈ Audit.A1640s4.schubertBases n S := by
  constructor
  · intro h
    have hc := basis_size h
    exact ⟨hc, fun h' => (order_tail B S h').mp h.1⟩
  · rintro ⟨hc, ho⟩
    have hi : (Audit.A1640.schubertMatroid n S).indep B := (order_tail B S hc).mpr (ho hc)
    refine ⟨hi, ?_⟩
    intro I hind hsub
    exact (Finset.eq_of_subset_of_card_le hsub ((total_le hind).trans (le_of_eq hc.symm))).symm

set_option maxHeartbeats 100000 in
theorem poly_eq (n : ℕ) (S : Finset (Fin n)) : Audit.A1640.matroidPolytope (Audit.A1640.schubertMatroid n S) = Audit.A1640s4.schubertPolytope n S := by
  unfold Audit.A1640.matroidPolytope Audit.A1640s4.schubertPolytope
  congr 1
  ext x
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact ⟨B, (basis_eq B S).mp hB, rfl⟩
  · rintro ⟨B, hB, rfl⟩
    exact ⟨B, (basis_eq B S).mpr hB, rfl⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A1640.claim_4 ↔ Audit.A1640s4.claim_1 := by
  unfold Audit.A1640.claim_4 Audit.A1640s4.claim_1
  constructor
  · intro h n S
    rw [← poly_eq]
    simpa only [Nat.cast_add, Nat.cast_one] using h n S
  · intro h n S
    rw [poly_eq]
    simpa only [Nat.cast_add, Nat.cast_one] using h n S

end Sub.S1640s4
