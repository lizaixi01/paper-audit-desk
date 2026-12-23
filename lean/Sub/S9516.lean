import Mathlib
import Audit.A9084

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9516

open scoped BigOperators

private lemma pointsOnLine_split (S : Finset (Audit.A9084.Vec 3)) (p : Audit.A9084.Poly3)
    (l : Audit.A9084.GeoLine 3) :
    Audit.A9084.pointsOnLine S l =
      Audit.A9084.pointsOnLine (Audit.A9084.surfacePoints p S) l +
      Audit.A9084.pointsOnLine (S \ Audit.A9084.surfacePoints p S) l := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := S.filter fun x => x ∈ l.val)
    (p := fun x => MvPolynomial.eval x p = 0)
  have h1 : ((S.filter fun x => x ∈ l.val).filter
        fun x => MvPolynomial.eval x p = 0).card =
      Audit.A9084.pointsOnLine (Audit.A9084.surfacePoints p S) l := by
    unfold Audit.A9084.pointsOnLine Audit.A9084.surfacePoints
    congr 1
    ext x
    simp only [Finset.mem_filter]
    tauto
  have h2 : ((S.filter fun x => x ∈ l.val).filter
        fun x => ¬ MvPolynomial.eval x p = 0).card =
      Audit.A9084.pointsOnLine (S \ Audit.A9084.surfacePoints p S) l := by
    unfold Audit.A9084.pointsOnLine Audit.A9084.surfacePoints
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hxS, hxl⟩, hQ⟩
      exact ⟨⟨hxS, fun h => hQ h.2⟩, hxl⟩
    · rintro ⟨⟨hxS, hnot⟩, hxl⟩
      exact ⟨⟨hxS, hxl⟩, fun h => hnot ⟨hxS, h⟩⟩
  have h3 : (S.filter fun x => x ∈ l.val).card = Audit.A9084.pointsOnLine S l := rfl
  rw [h1, h2, h3] at h
  exact h.symm

private noncomputable def linesThroughFinset (A : Finset (Audit.A9084.GeoLine 3))
    (x : Audit.A9084.Vec 3) : Finset (Audit.A9084.GeoLine 3) := by
  classical
  exact A.filter fun l => x ∈ l.val

private lemma incidence_swap (NS : Finset (Audit.A9084.GeoLine 3)) (B : Finset (Audit.A9084.Vec 3)) :
    (∑ l ∈ NS, (Audit.A9084.pointsOnLine B l : ℝ)) =
      ∑ x ∈ B, ((linesThroughFinset NS x).card : ℝ) := by
  classical
  calc
    (∑ l ∈ NS, (Audit.A9084.pointsOnLine B l : ℝ))
        = ∑ l ∈ NS, ∑ x ∈ B, (if x ∈ l.val then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl ?_
            intro l hl
            unfold Audit.A9084.pointsOnLine
            exact (Finset.sum_boole (R := ℝ) (fun x => x ∈ l.val) B).symm
    _ = ∑ x ∈ B, ∑ l ∈ NS, (if x ∈ l.val then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ x ∈ B, ((linesThroughFinset NS x).card : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            unfold linesThroughFinset
            exact Finset.sum_boole (R := ℝ) (fun l => x ∈ l.val) NS

-- [REPAIR] NON_DEGENERACY: Added explicit positivity guards `0 < L.card` and
-- `0 < S.card`, which the paper assumes implicitly when dividing by L and
-- averaging over the finite point set S; they exclude only undefined degenerate
-- cases and preserve the printed Lemma 4.11 conclusion.
-- [REPAIR] GENERALIZATION: The paper's algebraic surface Z is represented by
-- an arbitrary polynomial `p : Poly3` (its zero set). The proof only needs the
-- stated line/point incidence properties and works without a separate degree
-- or nonzero-polynomial hypothesis, so this is a conservative generalization.
theorem prove_claim_10 : Audit.A9084.claim_10 := by
  classical
  intro L S p k hL hS hk hx hgood hbad hns
  let G : Finset (Audit.A9084.GeoLine 3) := L.filter (fun l =>
      (1 / 100 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) ≤
        (Audit.A9084.pointsOnLine S l : ℝ))
  let NS : Finset (Audit.A9084.GeoLine 3) := G.filter (fun l => l ∉ Audit.A9084.surfaceLines p L)
  let B : Finset (Audit.A9084.Vec 3) := S \ Audit.A9084.surfacePoints p S
  have hGcard : (L.card : ℝ) / 100 ≤ (G.card : ℝ) := by
    simpa [G] using hgood
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have hLpos : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast hL
  have hk0 : (0 : ℝ) < (k : ℝ) := by
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hlower : ∀ l ∈ NS,
      ((1 / 100 : ℝ) - 1 / 100000000) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ)
        ≤ (Audit.A9084.pointsOnLine B l : ℝ) := by
    intro l hl
    have hlG : l ∈ G := (Finset.mem_filter.mp hl).1
    have hlnot : l ∉ Audit.A9084.surfaceLines p L := (Finset.mem_filter.mp hl).2
    have hlL : l ∈ L := by
      have hmem : l ∈ L.filter (fun l =>
          (1 / 100 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) ≤
            (Audit.A9084.pointsOnLine S l : ℝ)) := hlG
      exact (Finset.mem_filter.mp hmem).1
    have hge : (1 / 100 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) ≤
        (Audit.A9084.pointsOnLine S l : ℝ) := by
      have hmem : l ∈ L.filter (fun l =>
          (1 / 100 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) ≤
            (Audit.A9084.pointsOnLine S l : ℝ)) := hlG
      exact (Finset.mem_filter.mp hmem).2
    have hlt : (Audit.A9084.pointsOnLine (Audit.A9084.surfacePoints p S) l : ℝ) <
        (1 / 100000000 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) := hns l hlL hlnot
    have hsplit : (Audit.A9084.pointsOnLine S l : ℝ) =
        (Audit.A9084.pointsOnLine (Audit.A9084.surfacePoints p S) l : ℝ) +
          (Audit.A9084.pointsOnLine B l : ℝ) := by
      have hs := pointsOnLine_split S p l
      change Audit.A9084.pointsOnLine S l =
          Audit.A9084.pointsOnLine (Audit.A9084.surfacePoints p S) l +
          Audit.A9084.pointsOnLine (S \ Audit.A9084.surfacePoints p S) l at hs
      rw [hs]
      push_cast
      ring
    have hgoal_eq : ((1 / 100 : ℝ) - 1 / 100000000) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) =
        (1 / 100 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) -
        (1 / 100000000 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) := by ring
    rw [hgoal_eq]
    linarith
  have hsubB : B ⊆ S := by
    intro x hx
    exact (Finset.mem_sdiff.mp hx).1
  have hupper_pt : ∀ x ∈ B,
      ((NS.filter fun l => x ∈ l.val).card : ℝ) ≤ 2 * (k : ℝ) := by
    intro x hxB
    have hxS : x ∈ S := hsubB hxB
    have hx2 : Audit.A9084.linesThrough L x ≤ 2 * k := (hx x hxS).2
    have hcard_le : (NS.filter fun l => x ∈ l.val).card ≤
        (L.filter fun l => x ∈ l.val).card := by
      apply Finset.card_le_card
      intro l hl
      simp only [Finset.mem_filter] at hl ⊢
      refine ⟨?_, hl.2⟩
      have hlNS : l ∈ NS := hl.1
      have hlG : l ∈ G := (Finset.mem_filter.mp hlNS).1
      have hmem : l ∈ L.filter (fun l =>
          (1 / 100 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) ≤
            (Audit.A9084.pointsOnLine S l : ℝ)) := hlG
      exact (Finset.mem_filter.mp hmem).1
    have hnat : (NS.filter fun l => x ∈ l.val).card ≤ 2 * k := le_trans hcard_le hx2
    have hreal : ((NS.filter fun l => x ∈ l.val).card : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have h2k : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    linarith
  have hU : (∑ l ∈ NS, (Audit.A9084.pointsOnLine B l : ℝ)) ≤
      (2 * (k : ℝ)) * (B.card : ℝ) := by
    rw [incidence_swap NS B]
    calc
      (∑ x ∈ B, ((NS.filter fun l => x ∈ l.val).card : ℝ))
          ≤ ∑ x ∈ B, (2 * (k : ℝ)) := by
              refine Finset.sum_le_sum ?_
              intro x hx
              exact hupper_pt x hx
      _ = (B.card : ℝ) * (2 * (k : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * (k : ℝ)) * (B.card : ℝ) := by ring
  have hBcard : (B.card : ℝ) ≤ (1 / 100000000 : ℝ) * (S.card : ℝ) := by
    simpa [B] using hbad
  have hDnonneg : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
  have hcomb : (NS.card : ℝ) *
      (((1 / 100 : ℝ) - 1 / 100000000) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ))
      ≤ (2 * (k : ℝ)) * ((1 / 100000000 : ℝ) * (S.card : ℝ)) := by
    have hLsum : (NS.card : ℝ) *
        (((1 / 100 : ℝ) - 1 / 100000000) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ))
        ≤ ∑ l ∈ NS, (Audit.A9084.pointsOnLine B l : ℝ) := by
      calc
        (NS.card : ℝ) *
            (((1 / 100 : ℝ) - 1 / 100000000) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ))
            = ∑ l ∈ NS, (((1 / 100 : ℝ) - 1 / 100000000) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ l ∈ NS, (Audit.A9084.pointsOnLine B l : ℝ) := by
                refine Finset.sum_le_sum ?_
                intro l hl
                exact hlower l hl
    have hupB : (2 * (k : ℝ)) * (B.card : ℝ) ≤
        (2 * (k : ℝ)) * ((1 / 100000000 : ℝ) * (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hBcard hDnonneg
    exact le_trans hLsum (le_trans hU hupB)
  have hmulL := mul_le_mul_of_nonneg_right hcomb (le_of_lt hLpos)
  have h1 : (NS.card : ℝ) *
      (((1 / 100 : ℝ) - 1 / 100000000) * (S.card : ℝ) * (k : ℝ))
      ≤ (2 * (k : ℝ)) * ((1 / 100000000 : ℝ) * (S.card : ℝ)) * (L.card : ℝ) := by
    have heq : (NS.card : ℝ) *
        (((1 / 100 : ℝ) - 1 / 100000000) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ)) *
          (L.card : ℝ) =
        (NS.card : ℝ) *
          (((1 / 100 : ℝ) - 1 / 100000000) * (S.card : ℝ) * (k : ℝ)) := by
      rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hLpos)]
    rw [heq] at hmulL
    exact hmulL
  have hPpos : (0 : ℝ) < (S.card : ℝ) * (k : ℝ) := mul_pos hSpos hk0
  have h1' : ((NS.card : ℝ) * ((1 / 100 : ℝ) - 1 / 100000000)) *
      ((S.card : ℝ) * (k : ℝ)) ≤
      ((2 * (1 / 100000000 : ℝ)) * (L.card : ℝ)) * ((S.card : ℝ) * (k : ℝ)) := by
    have htmp := h1
    nlinarith [htmp]
  have h2 : (NS.card : ℝ) * ((1 / 100 : ℝ) - 1 / 100000000) ≤
      (2 * (1 / 100000000 : ℝ)) * (L.card : ℝ) :=
    (mul_le_mul_iff_of_pos_right hPpos).mp h1'
  have hNS200 : (NS.card : ℝ) ≤ (L.card : ℝ) / 200 := by
    nlinarith [h2, hLpos]
  let G' : Finset (Audit.A9084.GeoLine 3) :=
    G.filter (fun l => l ∈ Audit.A9084.surfaceLines p L)
  have hcard_split : G.card = G'.card + NS.card := by
    have hc := Finset.card_filter_add_card_filter_not (s := G)
      (p := fun l => l ∈ Audit.A9084.surfaceLines p L)
    simpa [G', NS] using hc.symm
  have hG'sub : G' ⊆ Audit.A9084.surfaceLines p L := by
    intro l hl
    exact (Finset.mem_filter.mp hl).2
  have hG'le : G'.card ≤ (Audit.A9084.surfaceLines p L).card := Finset.card_le_card hG'sub
  have hGle_nat : G.card ≤ (Audit.A9084.surfaceLines p L).card + NS.card := by
    rw [hcard_split]
    exact Nat.add_le_add_right hG'le NS.card
  have hGle : (G.card : ℝ) ≤
      ((Audit.A9084.surfaceLines p L).card : ℝ) + (NS.card : ℝ) := by
    exact_mod_cast hGle_nat
  have hfinal : (L.card : ℝ) / 200 ≤ ((Audit.A9084.surfaceLines p L).card : ℝ) := by
    linarith [hGcard, hGle, hNS200]
  exact hfinal

end Sub.S9516
