import Mathlib
import Audit.A9084

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9458

open Audit.A9084

theorem auxIncidence {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (xs : Finset X) (ys : Finset Y) (P : X → Y → Prop)
    [∀ x y, Decidable (P x y)] :
    (∑ x ∈ xs, ((ys.filter fun y => P x y).card : ℝ)) =
      ∑ y ∈ ys, ((xs.filter fun x => P x y).card : ℝ) := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.sum_comm

theorem prove_claim_13 : claim_13 := by
  intro L S p k hL hS hk hlines hrich hsmall hthin
  classical
  set SZ := surfacePoints p S with hSZdef
  set LZ := surfaceLines p L with hLZdef
  set PR := primeSurfacePoints p L S with hPRdef
  set PL := primeLines p L S k with hPLdef
  set rich := L.filter (fun l =>
    (1 / 100 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) ≤ (pointsOnLine S l : ℝ)) with hrichdef
  set badL := rich \ PL with hbadLdef
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hLc : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast hL
  have hSc : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have hPRsub : PR ⊆ S := by
    intro x hx
    simp [hPRdef, primeSurfacePoints, surfacePoints] at hx
    exact hx.1.1
  have hPRsubSZ : PR ⊆ SZ := by
    intro x hx
    simp [hPRdef, primeSurfacePoints, hSZdef] at hx ⊢
    exact hx.1
  have hPLsub : PL ⊆ LZ := by
    intro l hl
    simp [hPLdef, primeLines, hLZdef] at hl
    exact hl.1
  -- each bad rich line carries many points of S \ PR
  have hterm : ∀ l ∈ badL,
      (1 / 200 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) ≤
        (((S \ PR).filter fun x => x ∈ l.val).card : ℝ) := by
    intro l hl
    rw [hbadLdef, Finset.mem_sdiff] at hl
    have hlrich : l ∈ rich := hl.1
    have hlPL : l ∉ PL := hl.2
    rw [hrichdef, Finset.mem_filter] at hlrich
    have hlL : l ∈ L := hlrich.1
    have hrichl := hlrich.2
    have hpart : (pointsOnLine S l : ℝ) ≤ (pointsOnLine PR l : ℝ) +
        (((S \ PR).filter fun x => x ∈ l.val).card : ℝ) := by
      have hsub : S.filter (fun x => x ∈ l.val) ⊆
          (PR.filter fun x => x ∈ l.val) ∪ ((S \ PR).filter fun x => x ∈ l.val) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        by_cases hxPR : x ∈ PR
        · apply Finset.mem_union.mpr
          left
          rw [Finset.mem_filter]
          exact ⟨hxPR, hx.2⟩
        · apply Finset.mem_union.mpr
          right
          rw [Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨⟨hx.1, hxPR⟩, hx.2⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (PR.filter fun x => x ∈ l.val)
        ((S \ PR).filter fun x => x ∈ l.val)
      have h3 : (S.filter fun x => x ∈ l.val).card ≤
          (PR.filter fun x => x ∈ l.val).card +
            ((S \ PR).filter fun x => x ∈ l.val).card := le_trans h1 h2
      simp only [pointsOnLine]
      exact_mod_cast h3
    have hPRlt : (pointsOnLine PR l : ℝ) <
        (1 / 200 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) + 0 := by
      by_cases hlZ : l ∈ LZ
      · have : ¬ (1 / 200 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) ≤
            (pointsOnLine PR l : ℝ) := by
          intro hle
          apply hlPL
          rw [hPLdef, primeLines, Finset.mem_filter]
          exact ⟨hlZ, hle⟩
        push_neg at this
        simpa using this
      · have hlt := hthin l hlL hlZ
        have hle : pointsOnLine PR l ≤ pointsOnLine SZ l := by
          simp only [pointsOnLine]
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hPRsubSZ hx.1, hx.2⟩
        have hcast : (pointsOnLine PR l : ℝ) ≤ (pointsOnLine SZ l : ℝ) := by
          exact_mod_cast hle
        have hpos : (0 : ℝ) < (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) := by positivity
        have hSZ : (pointsOnLine SZ l : ℝ) =
            (pointsOnLine (surfacePoints p S) l : ℝ) := rfl
        rw [hSZ] at hcast
        have hmono : (1 / 100000000 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) ≤
            (1 / 200 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) := by
          have heq1 : (1 / 100000000 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) =
              (1 / 100000000 : ℝ) * ((S.card : ℝ) * (k : ℝ) / (L.card : ℝ)) := by ring
          have heq2 : (1 / 200 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) =
              (1 / 200 : ℝ) * ((S.card : ℝ) * (k : ℝ) / (L.card : ℝ)) := by ring
          rw [heq1, heq2]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          norm_num
        linarith [hlt, hcast, hmono]
    have hrel : (1 / 100 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) =
        2 * ((1 / 200 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ)) := by ring
    linarith [hrichl, hpart, hPRlt, hrel]
  -- incidence upper bound
  have hhigh : (∑ l ∈ badL, (((S \ PR).filter fun x => x ∈ l.val).card : ℝ)) ≤
      2 * (k : ℝ) * ((1 / 10000000 : ℝ) * (S.card : ℝ)) := by
    have hswap := auxIncidence badL (S \ PR) (fun l x => x ∈ l.val)
    rw [hswap]
    calc (∑ x ∈ S \ PR, ((badL.filter fun l => x ∈ l.val).card : ℝ))
        ≤ ∑ _x ∈ S \ PR, 2 * (k : ℝ) := by
          apply Finset.sum_le_sum
          intro x hx
          rw [Finset.mem_sdiff] at hx
          have hle : (badL.filter fun l => x ∈ l.val).card ≤ linesThrough L x := by
            simp only [linesThrough]
            apply Finset.card_le_card
            intro l hl
            rw [Finset.mem_filter] at hl ⊢
            have hlrich : l ∈ rich := (Finset.mem_sdiff.mp hl.1).1
            rw [hrichdef, Finset.mem_filter] at hlrich
            exact ⟨hlrich.1, hl.2⟩
          have hcast : ((badL.filter fun l => x ∈ l.val).card : ℝ) ≤
              (linesThrough L x : ℝ) := by exact_mod_cast hle
          have h2k : linesThrough L x ≤ 2 * k := (hlines x hx.1).2
          have hcast2 : (linesThrough L x : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h2k
          linarith
      _ = ((S \ PR).card : ℝ) * (2 * (k : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((1 / 10000000 : ℝ) * (S.card : ℝ)) * (2 * (k : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact hsmall
      _ = 2 * (k : ℝ) * ((1 / 10000000 : ℝ) * (S.card : ℝ)) := by ring
  have hlow : (badL.card : ℝ) *
        ((1 / 200 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ)) ≤
      ∑ l ∈ badL, (((S \ PR).filter fun x => x ∈ l.val).card : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hterm
  have hbadL : (badL.card : ℝ) ≤ (4 / 100000 : ℝ) * (L.card : ℝ) := by
    have h := le_trans hlow hhigh
    have hpos : (0 : ℝ) < (S.card : ℝ) * (k : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right h hLc.le
    rw [mul_assoc, div_mul_cancel₀ _ hLc.ne'] at hmul
    have h : (badL.card : ℝ) * ((1 / 200 : ℝ) * (S.card : ℝ) * (k : ℝ)) ≤
        2 * (k : ℝ) * ((1 / 10000000 : ℝ) * (S.card : ℝ)) * (L.card : ℝ) := hmul
    have h2 : (badL.card : ℝ) * ((1 / 200 : ℝ) * ((S.card : ℝ) * (k : ℝ))) ≤
        ((4 / 100000 : ℝ) * (L.card : ℝ)) * ((1 / 200 : ℝ) * ((S.card : ℝ) * (k : ℝ))) := by
      nlinarith [h]
    have h3 : (0 : ℝ) < (1 / 200 : ℝ) * ((S.card : ℝ) * (k : ℝ)) := by positivity
    exact le_of_mul_le_mul_right h2 h3
  have hrichcard : (rich.card : ℝ) ≤ (PL.card : ℝ) + (badL.card : ℝ) := by
    have hsub : rich ⊆ PL ∪ badL := by
      intro l hl
      by_cases hlPL : l ∈ PL
      · exact Finset.mem_union.mpr (Or.inl hlPL)
      · apply Finset.mem_union.mpr
        right
        rw [hbadLdef, Finset.mem_sdiff]
        exact ⟨hl, hlPL⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le PL badL
    have h3 : rich.card ≤ PL.card + badL.card := le_trans h1 h2
    exact_mod_cast h3
  have hrich' : (L.card : ℝ) / 100 ≤ (rich.card : ℝ) := hrich
  have hPL : (L.card : ℝ) / 200 ≤ (PL.card : ℝ) := by
    linarith [hrichcard, hbadL, hrich', hLc]
  exact hPL

end Sub.S9458
