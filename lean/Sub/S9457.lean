import Mathlib
import Audit.A9084

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9457

open Audit.A9084

theorem auxIncidence {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (xs : Finset X) (ys : Finset Y) (P : X → Y → Prop)
    [∀ x y, Decidable (P x y)] :
    (∑ x ∈ xs, ((ys.filter fun y => P x y).card : ℝ)) =
      ∑ y ∈ ys, ((xs.filter fun x => P x y).card : ℝ) := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.sum_comm

theorem prove_claim_11 : claim_11 := by
  intro L S p k hL hS hk hlines hsmall hthin
  classical
  set SZ := surfacePoints p S with hSZdef
  set LZ := surfaceLines p L with hLZdef
  set bad := SZ.filter (fun x => ¬ 3 ≤ linesThrough LZ x) with hbaddef
  have hSZsub : SZ ⊆ S := by
    intro x hx
    simp [hSZdef, surfacePoints] at hx
    exact hx.1
  have hLZsub : LZ ⊆ L := by
    intro l hl
    simp [hLZdef, surfaceLines] at hl
    exact hl.1
  have hprime : primeSurfacePoints p L S = SZ.filter (fun x => 3 ≤ linesThrough LZ x) := by
    simp [primeSurfacePoints, hSZdef, hLZdef]
  have hsplit : ((S \ primeSurfacePoints p L S).card : ℝ) ≤
      ((S \ SZ).card : ℝ) + (bad.card : ℝ) := by
    have hsub : S \ primeSurfacePoints p L S ⊆ (S \ SZ) ∪ bad := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      by_cases hxSZ : x ∈ SZ
      · apply Finset.mem_union.mpr
        right
        rw [hbaddef, Finset.mem_filter]
        refine ⟨hxSZ, ?_⟩
        intro h3
        apply hx.2
        rw [hprime, Finset.mem_filter]
        exact ⟨hxSZ, h3⟩
      · apply Finset.mem_union.mpr
        left
        rw [Finset.mem_sdiff]
        exact ⟨hx.1, hxSZ⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (S \ SZ) bad
    have h3 : (S \ primeSurfacePoints p L S).card ≤ (S \ SZ).card + bad.card :=
      le_trans h1 h2
    exact_mod_cast h3
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hLc : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast hL
  have hSc : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  -- lower bound on incidences from bad points
  have hlow : (bad.card : ℝ) * ((k : ℝ) - 2) ≤
      ∑ x ∈ bad, (((L \ LZ).filter fun l => x ∈ l.val).card : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro x hx
    rw [hbaddef, Finset.mem_filter] at hx
    have hxS : x ∈ S := hSZsub hx.1
    have hkx : k ≤ linesThrough L x := (hlines x hxS).1
    have hlt : linesThrough LZ x ≤ 2 := by omega
    have hpart : linesThrough L x ≤ linesThrough LZ x +
        ((L \ LZ).filter fun l => x ∈ l.val).card := by
      have hsub : L.filter (fun l => x ∈ l.val) ⊆
          (LZ.filter fun l => x ∈ l.val) ∪ ((L \ LZ).filter fun l => x ∈ l.val) := by
        intro l hl
        rw [Finset.mem_filter] at hl
        by_cases hlZ : l ∈ LZ
        · apply Finset.mem_union.mpr
          left
          rw [Finset.mem_filter]
          exact ⟨hlZ, hl.2⟩
        · apply Finset.mem_union.mpr
          right
          rw [Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨⟨hl.1, hlZ⟩, hl.2⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (LZ.filter fun l => x ∈ l.val)
        ((L \ LZ).filter fun l => x ∈ l.val)
      simp only [linesThrough]
      exact le_trans h1 h2
    have hcast : (k : ℝ) ≤ 2 + (((L \ LZ).filter fun l => x ∈ l.val).card : ℝ) := by
      have h : k ≤ 2 + ((L \ LZ).filter fun l => x ∈ l.val).card :=
        le_trans hkx (by omega)
      exact_mod_cast h
    linarith
  -- upper bound on incidences from non-surface lines
  have hhigh : (∑ x ∈ bad, (((L \ LZ).filter fun l => x ∈ l.val).card : ℝ)) ≤
      (1 / 100000000 : ℝ) * (S.card : ℝ) * (k : ℝ) := by
    rw [auxIncidence bad (L \ LZ) (fun x l => x ∈ l.val)]
    have hterm : ∀ l ∈ L \ LZ, ((bad.filter fun x => x ∈ l.val).card : ℝ) ≤
        (1 / 100000000 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) := by
      intro l hl
      rw [Finset.mem_sdiff] at hl
      have hle : (bad.filter fun x => x ∈ l.val).card ≤ pointsOnLine SZ l := by
        simp only [pointsOnLine]
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨(Finset.mem_filter.mp hx.1).1, hx.2⟩
      have hlt := hthin l hl.1 hl.2
      have hcast : ((bad.filter fun x => x ∈ l.val).card : ℝ) ≤
          (pointsOnLine SZ l : ℝ) := by exact_mod_cast hle
      linarith [hlt.le]
    calc (∑ l ∈ L \ LZ, ((bad.filter fun x => x ∈ l.val).card : ℝ))
        ≤ ∑ _l ∈ L \ LZ, (1 / 100000000 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((L \ LZ).card : ℝ) *
            ((1 / 100000000 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L.card : ℝ) *
            ((1 / 100000000 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Finset.card_le_card (Finset.sdiff_subset)
      _ = (1 / 100000000 : ℝ) * (S.card : ℝ) * (k : ℝ) := by
          field_simp
  have hbad : (bad.card : ℝ) ≤ (3 / 100000000 : ℝ) * (S.card : ℝ) := by
    have h := le_trans hlow hhigh
    have hbadnn : (0 : ℝ) ≤ (bad.card : ℝ) := by positivity
    nlinarith [h, hkR, hSc, hbadnn,
      mul_nonneg hbadnn (show (0 : ℝ) ≤ (k : ℝ) - 3 by linarith)]
  have hsmall' : ((S \ SZ).card : ℝ) ≤ (1 / 100000000 : ℝ) * (S.card : ℝ) := hsmall
  linarith [hsplit, hbad, hsmall', hSc]

end Sub.S9457
