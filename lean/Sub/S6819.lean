import Audit.A4259
import Audit.A4259s34

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6819

open Audit.A4259.GowersHypergraphReadback

private lemma energy_eq_sum_card {V A B : Type} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (p : V → A) (q : V → B) :
    partitionsEnergy p q =
      ∑ a : A, ∑ b : B,
        ((cell q b).card : ℝ) / (Fintype.card V : ℝ) *
          ((((cell p a ∩ cell q b).card : ℝ) / ((cell q b).card : ℝ)) ^ 2) := by
  unfold partitionsEnergy partitionEnergy weight
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hden : meanOn (cell q b) (fun x => if p x = a then 1 else 0) =
      ((cell p a ∩ cell q b).card : ℝ) / ((cell q b).card : ℝ) := by
    simpa [densityInCell] using densityInCell_eq_card p q a b
  rw [hden]

private lemma part_unique {U : Type} [DecidableEq U] {r : ℕ}
    {X : Fin r → Finset U} (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (X i) (X j))
    {i j : Fin r} {u : U} (hi : u ∈ X i) (hj : u ∈ X j) : i = j := by
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj i j hne) hi hj

private lemma cell_eq_part {U : Type} [Fintype U] [DecidableEq U] {r : ℕ}
    {X : Fin r → Finset U} (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (X i) (X j))
    (p : U → Fin r) (hp : ∀ u : U, u ∈ X (p u)) (i : Fin r) :
    cell p i = X i := by
  ext u
  rw [cell, Finset.mem_filter]
  constructor
  · rintro ⟨_, rfl⟩
    exact hp u
  · intro hu
    exact ⟨Finset.mem_univ u, part_unique hdisj (hp u) hu⟩

private lemma part_card_sum {U : Type} [Fintype U] [DecidableEq U] {s : ℕ}
    {Y : Fin s → Finset U} (hdisj : ∀ i j : Fin s, i ≠ j → Disjoint (Y i) (Y j))
    (hun : Finset.univ.biUnion Y = Finset.univ) :
    ∑ j : Fin s, (Y j).card = Fintype.card U := by
  have h := Finset.card_biUnion (s := (Finset.univ : Finset (Fin s))) (t := Y)
    (fun i _ j _ hij => hdisj i j hij)
  rw [hun, Finset.card_univ] at h
  exact h.symm

theorem solution : Audit.A4259.claim_34 ↔ Audit.A4259s34.claim_1 := by
  constructor
  · intro h U instU instDec hU r s X Y hX hY hYne
    have hmemX : ∀ u : U, ∃ i : Fin r, u ∈ X i := fun u => by
      have : u ∈ Finset.univ.biUnion X := by rw [hX.2]; exact Finset.mem_univ u
      simpa [Finset.mem_biUnion] using this
    have hmemY : ∀ u : U, ∃ j : Fin s, u ∈ Y j := fun u => by
      have : u ∈ Finset.univ.biUnion Y := by rw [hY.2]; exact Finset.mem_univ u
      simpa [Finset.mem_biUnion] using this
    let p : U → Fin r := fun u => Classical.choose (hmemX u)
    let q : U → Fin s := fun u => Classical.choose (hmemY u)
    have hp : ∀ u, u ∈ X (p u) := fun u => Classical.choose_spec (hmemX u)
    have hq : ∀ u, u ∈ Y (q u) := fun u => Classical.choose_spec (hmemY u)
    have hcellX : ∀ i, cell p i = X i := cell_eq_part hX.1 p hp
    have hcellY : ∀ j, cell q j = Y j := cell_eq_part hY.1 q hq
    have hres := @h U (Fin r) (Fin s) instU _ _ _ _ hU p q
    have hE : partitionsEnergy p q =
        ∑ i : Fin r, ∑ j : Fin s,
          ((Y j).card : ℝ) / (Fintype.card U : ℝ) *
            ((((X i ∩ Y j).card : ℝ) / ((Y j).card : ℝ)) ^ 2) := by
      rw [energy_eq_sum_card]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hcellX i, hcellY j]
    refine ⟨?_, ?_, ?_⟩
    · change (∑ i : Fin r, ∑ j : Fin s,
          ((Y j).card : ℝ) / (Fintype.card U : ℝ) *
            ((((X i ∩ Y j).card : ℝ) / ((Y j).card : ℝ)) ^ 2)) ≤ 1
      rw [← hE]
      exact hres.2
    · have hsum : (∑ j : Fin s, ((Y j).card : ℝ)) = (Fintype.card U : ℝ) := by
        exact_mod_cast part_card_sum hY.1 hY.2
      have hpos : (Fintype.card U : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      rw [← Finset.sum_div, hsum, div_self hpos]
    · intro idxX idxY hidxX hidxY
      have hp_eq : idxX = p := funext fun u => part_unique hX.1 (hidxX u) (hp u)
      have hq_eq : idxY = q := funext fun u => part_unique hY.1 (hidxY u) (hq u)
      subst hp_eq
      subst hq_eq
      change (∑ i : Fin r, ∑ j : Fin s,
          ((Y j).card : ℝ) / (Fintype.card U : ℝ) *
            ((((X i ∩ Y j).card : ℝ) / ((Y j).card : ℝ)) ^ 2)) = _
      rw [← hE, hres.1]
      unfold mean meanOn
      simp only [Finset.card_univ, one_div]
      rw [div_eq_inv_mul]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [densityInCell_eq_card, hcellX (p u), hcellY (q u)]
  · intro h V A B instV instA instDecA instB instDecB hV p q
    classical
    let eA : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
    let B' := { b : B // (cell q b).Nonempty }
    let eB' : Fin (Fintype.card B') ≃ B' := (Fintype.equivFin B').symm
    let X : Fin (Fintype.card A) → Finset V := fun i => cell p (eA i)
    let Y : Fin (Fintype.card B') → Finset V := fun j => cell q (eB' j).1
    have hX_disj : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro v hi hj
      simp only [X, cell, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hij (eA.injective (hi.symm.trans hj))
    have hX_un : Finset.univ.biUnion X = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, X, cell, Finset.mem_filter]
      exact ⟨eA.symm (p v), by simp⟩
    have hY_disj : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro v hi hj
      simp only [Y, cell, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hij (eB'.injective (Subtype.ext (hi.symm.trans hj)))
    have hY_un : Finset.univ.biUnion Y = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, Y, cell, Finset.mem_filter]
      refine ⟨eB'.symm ⟨q v, ⟨v, by simp [cell]⟩⟩, by simp⟩
    have hY_ne : ∀ j, (Y j).Nonempty := fun j => (eB' j).2
    have hres := h V hV (Fintype.card A) (Fintype.card B') X Y ⟨hX_disj, hX_un⟩ ⟨hY_disj, hY_un⟩ hY_ne
    have hE : partitionsEnergy p q =
        ∑ i : Fin (Fintype.card A), ∑ j : Fin (Fintype.card B'),
          ((Y j).card : ℝ) / (Fintype.card V : ℝ) *
            ((((X i ∩ Y j).card : ℝ) / ((Y j).card : ℝ)) ^ 2) := by
      rw [energy_eq_sum_card]
      calc
        ∑ a : A, ∑ b : B,
            ((cell q b).card : ℝ) / (Fintype.card V : ℝ) *
              ((((cell p a ∩ cell q b).card : ℝ) / ((cell q b).card : ℝ)) ^ 2)
            = ∑ i : Fin (Fintype.card A), ∑ b : B,
                ((cell q b).card : ℝ) / (Fintype.card V : ℝ) *
                  ((((X i ∩ cell q b).card : ℝ) / ((cell q b).card : ℝ)) ^ 2) := by
                exact (Equiv.sum_comp eA _).symm
        _ = ∑ i : Fin (Fintype.card A), ∑ j : Fin (Fintype.card B'),
              ((Y j).card : ℝ) / (Fintype.card V : ℝ) *
                ((((X i ∩ Y j).card : ℝ) / ((Y j).card : ℝ)) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hsub : ∑ b : B,
                ((cell q b).card : ℝ) / (Fintype.card V : ℝ) *
                  ((((X i ∩ cell q b).card : ℝ) / ((cell q b).card : ℝ)) ^ 2) =
                ∑ b : B',
                  ((cell q b.1).card : ℝ) / (Fintype.card V : ℝ) *
                    ((((X i ∩ cell q b.1).card : ℝ) / ((cell q b.1).card : ℝ)) ^ 2) := by
              have hfilt : ∑ b ∈ Finset.univ.filter (fun b : B => (cell q b).Nonempty),
                  ((cell q b).card : ℝ) / (Fintype.card V : ℝ) *
                    ((((X i ∩ cell q b).card : ℝ) / ((cell q b).card : ℝ)) ^ 2) =
                  ∑ b : B,
                    ((cell q b).card : ℝ) / (Fintype.card V : ℝ) *
                      ((((X i ∩ cell q b).card : ℝ) / ((cell q b).card : ℝ)) ^ 2) := by
                refine Finset.sum_filter_of_ne fun b _ hb => ?_
                by_contra hne
                rw [Finset.not_nonempty_iff_eq_empty] at hne
                exact hb (by simp [hne])
              rw [← hfilt]
              exact Finset.sum_subtype (Finset.univ.filter fun b : B => (cell q b).Nonempty)
                (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) _
            rw [hsub]
            exact (Equiv.sum_comp eB' _).symm
    refine ⟨?_, ?_⟩
    · let idxX : V → Fin (Fintype.card A) := fun v => eA.symm (p v)
      let idxY : V → Fin (Fintype.card B') := fun v => eB'.symm ⟨q v, ⟨v, by simp [cell]⟩⟩
      have hidxX : ∀ v, v ∈ X (idxX v) := fun v => by
        change v ∈ cell p (eA (eA.symm (p v)))
        rw [Equiv.apply_symm_apply, cell, Finset.mem_filter]
        exact ⟨Finset.mem_univ v, rfl⟩
      have hidxY : ∀ v, v ∈ Y (idxY v) := fun v => by
        change v ∈ cell q (eB' (eB'.symm ⟨q v, ⟨v, by simp [cell]⟩⟩)).1
        rw [Equiv.apply_symm_apply, cell, Finset.mem_filter]
        exact ⟨Finset.mem_univ v, rfl⟩
      have hX_eq : ∀ v, X (idxX v) = cell p (p v) := fun v => by
        simp only [X, idxX, Equiv.apply_symm_apply]
      have hY_eq : ∀ v, Y (idxY v) = cell q (q v) := fun v => by
        simp only [Y, idxY, Equiv.apply_symm_apply]
      have heq := hres.2.2 idxX idxY hidxX hidxY
      rw [hE]
      refine heq.trans ?_
      unfold mean meanOn
      simp only [Finset.card_univ, one_div]
      rw [div_eq_inv_mul]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [densityInCell_eq_card, hX_eq v, hY_eq v]
    · rw [hE]; exact hres.1

end Sub.S6819
