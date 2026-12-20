import Audit.A4299
import Audit.A4299s38

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8674

open Finset SimpleGraph Audit.A4299
theorem edges25 {n : ℕ} (N : Fin n → Finset (Fin n)) (A B : Finset (Fin n)) :
    ((A ×ˢ B).filter fun p => p.2 ∈ N p.1).card = ∑ v ∈ A, (N v ∩ B).card := by
  rw [card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter, ← card_eq_sum_ones]
  congr 1
  ext x
  simp only [mem_filter, mem_inter, and_comm]

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {n : ℕ}

omit [Nonempty V] [DecidableEq V] in
theorem mapNb (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n)
    (N : Fin n → Finset (Fin n)) (h : ∀ v w, G.Adj v w ↔ e w ∈ N (e v)) (v : V) :
    N (e v) = (G.neighborFinset v).map e.toEmbedding := by
  ext x
  obtain ⟨w,rfl⟩ := e.surjective x
  rw [mem_map_equiv, Equiv.symm_apply_apply, mem_neighborFinset, h]

omit [Nonempty V] in
theorem mapRest (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n)
    (N : Fin n → Finset (Fin n)) (h : ∀ v w, G.Adj v w ↔ e w ∈ N (e v)) (v : V) :
    univ \ insert (e v) (N (e v)) = (others G v).map e.toEmbedding := by
  ext x
  obtain ⟨w,rfl⟩ := e.surjective x
  rw [mem_map_equiv, Equiv.symm_apply_apply]
  simp only [others, mem_sdiff, mem_univ, mem_insert, Equiv.apply_eq_iff_eq,
    mem_erase, mem_neighborFinset, ← h, true_and, and_true, not_or]

omit [Nonempty V] in theorem mapCN (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n)
    (N : Fin n → Finset (Fin n)) (h : ∀ v w, G.Adj v w ↔ e w ∈ N (e v)) (i j : V) :
    (N (e i) ∩ N (e j)).card = cn G i j := by
  rw [mapNb G e N h, mapNb G e N h, ← map_inter, card_map, inter_comm, inter_card]


omit [Nonempty V] in theorem avoid25 (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n)
    (N : Fin n → Finset (Fin n)) (h : ∀ v w, G.Adj v w ↔ e w ∈ N (e v))
    {k l : ℕ} (hkl : k ≤ l) :
    avoids G k l ↔ (∀ v w, w ∈ N v → (N v ∩ N w).card ≤ k) ∧
      (∀ v w, v ≠ w → (N v ∩ N w).card ≤ l) := by
  rw [avoids_iff G hkl]
  constructor
  · intro bound
    constructor
    · intro v w
      obtain ⟨i,rfl⟩ := e.surjective v
      obtain ⟨j,rfl⟩ := e.surjective w
      intro hw
      have a := (h i j).mpr hw
      have b := bound i j a.ne
      rw [Audit.A4299.target, ite_eq_left a] at b
      rw [mapCN G e N h i j]
      exact b
    · intro v w
      obtain ⟨i,rfl⟩ := e.surjective v
      obtain ⟨j,rfl⟩ := e.surjective w
      intro hij
      rw [mapCN G e N h i j]
      apply (bound i j (fun he => hij (congrArg e he))).trans
      unfold Audit.A4299.target
      split
      · exact hkl
      · exact le_rfl
  · rintro ⟨adjBound,allBound⟩ i j hij
    rw [← mapCN G e N h i j, Audit.A4299.target]
    split
    · exact adjBound (e i) (e j) ((h i j).mp ‹G.Adj i j›)
    · exact allBound (e i) (e j) (fun he => hij (e.injective he))


omit [Nonempty V] in theorem vertex25 (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n)
    (N : Fin n → Finset (Fin n)) (h : ∀ v w, G.Adj v w ↔ e w ∈ N (e v))
    (k l : ℕ) (u : V) : 
    let A := N (e u)
    let B := Finset.univ \ insert (e u) A
    let edgeN := ((A ×ˢ B).filter fun p => p.2 ∈ N p.1).card
    let outCount := ∑ v ∈ A, (N v ∩ B).card
    -- Retain the printed index set A in the third sum.
    let inCount := ∑ v ∈ A, (N v ∩ A).card
    (∑ v ∈ A, (((N v).card : ℤ) - k - 1)) ≤ (outCount : ℤ) ∧
    outCount = edgeN ∧ edgeN = inCount ∧
    (inCount : ℤ) ≤ ((n : ℤ) - (N (e u)).card - 1) * l ↔
    let A := G.neighborFinset u
    let B := others G u
    (∑ v ∈ A, ((G.degree v:ℝ) - k - 1)) ≤ ∑ v ∈ A, ((G.neighborFinset v ∩ B).card:ℝ) ∧
    (∑ v ∈ A, ((G.neighborFinset v ∩ B).card:ℝ)) = between G A B ∧
    between G A B = ∑ v ∈ A, ((G.neighborFinset v ∩ A).card:ℝ) ∧
    (∑ v ∈ A, ((G.neighborFinset v ∩ A).card:ℝ)) ≤
      ((Fintype.card V:ℝ) - G.degree u - 1) * l := by
  dsimp only
  rw [edges25, and_iff_right rfl, ← (between_split G u).1, and_iff_right rfl]
  have ce : Fintype.card V = n := (Fintype.card_congr e).trans (Fintype.card_fin _)
  rw [mapRest G e N h, mapNb G e N h]
  simp only [sum_map, Equiv.toEmbedding_apply, mapNb G e N h]
  simp only [← map_inter, card_map, card_neighborFinset_eq_degree, ce]
  simp only [← Int.cast_le (R := ℝ), Int.cast_sum, Int.cast_sub, Int.cast_natCast,
    Int.cast_one, Int.cast_mul, Nat.cast_sum, ← Nat.cast_inj (R := ℝ)]

theorem solution : Audit.A4299.claim_38 ↔ Audit.A4299s38.claim_1 := by
  constructor
  · intro H m k l hkl N irr sym hk hl u
    let : Nonempty (Fin m) := ⟨u⟩
    let G : SimpleGraph (Fin m) := {
      Adj := fun i j => j ∈ N i
      symm := ⟨fun i j a => (sym i j).mp a⟩
      loopless := ⟨irr⟩ }
    let : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (j ∈ N i))
    let e := Equiv.refl (Fin m)
    have h : ∀ v w, G.Adj v w ↔ e w ∈ N (e v) := fun _ _ => Iff.rfl
    exact (vertex25 G e N h k l u).mpr
      (H _ G k l hkl ((avoid25 G e N h hkl).mpr ⟨hk,hl⟩) u)
  · intro H W instW ne de G dec k l hkl ha u
    let e := Fintype.equivFin W
    let N := fun i => (G.neighborFinset (e.symm i)).map e.toEmbedding
    have h : ∀ v w, G.Adj v w ↔ e w ∈ N (e v) := by
      intro v w
      simp only [N, Equiv.symm_apply_apply, mem_map_equiv, mem_neighborFinset]
    have hi : ∀ v, v ∉ N v := by
      intro v
      obtain ⟨x,rfl⟩ := e.surjective v
      rw [← h]
      exact G.loopless.irrefl _
    have hs : ∀ v w, w ∈ N v ↔ v ∈ N w := by
      intro v w
      obtain ⟨x,rfl⟩ := e.surjective v
      obtain ⟨y,rfl⟩ := e.surjective w
      rw [← h, ← h]
      exact ⟨fun a => a.symm, fun a => a.symm⟩
    obtain ⟨hk,hl⟩ := (avoid25 G e N h hkl).mp ha
    exact (vertex25 G e N h k l u).mp
      (H _ k l hkl N hi hs hk hl (e u))

end Sub.S8674
