import Mathlib
import Audit.A4456

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7959

open Audit.A4456 Finset
open scoped Classical
variable {Y : Type} [MetricSpace Y]

def Pack (Y : Type) [MetricSpace Y] (b r : ℝ) : Prop :=
  ∃ n : ℕ, r^(-b) ≤ (n:ℝ) ∧ ∃ z : Fin n → Y, ∀ i j, i ≠ j → 2*r ≤ dist (z i) (z j)

-- Grow a separated set until its doubled balls cover or the requested
-- size is met. No total boundedness or finite maximal packing is assumed.
theorem greedy {r b : ℝ} (hr : 0 < r) (no : ¬ Pack Y b r) :
    ∃ S : Finset Y, (∀ x : Y, ∃ y ∈ S, dist x y < 2*r) ∧ (S.card:ℝ) < r^(-b) := by
  by_contra missed
  let N := ⌈r^(-b)⌉₊
  have grow (n : ℕ) (hn : n ≤ N) :
      ∃ S : Finset Y, S.card=n ∧ ∀ x ∈ S, ∀ y ∈ S, x≠y → 2*r ≤ dist x y := by
    induction n with
    | zero => exact ⟨∅,by simp⟩
    | succ n ih =>
      obtain ⟨S,hS,space⟩ := ih (Nat.le_of_succ_le hn)
      have small : (S.card:ℝ) < r^(-b) := Nat.lt_ceil.mp (hS.trans_lt hn)
      have fail : ¬∀ x : Y, ∃ y ∈ S, dist x y < 2*r :=
        fun h => missed ⟨S,h,small⟩
      push Not at fail
      obtain ⟨x,hx⟩ := fail
      have fresh : x ∉ S := fun mem => (by simpa using hx x mem : 2*r ≤ 0).not_gt (by positivity)
      refine ⟨insert x S,by rw [card_insert_of_notMem fresh,hS],?_⟩
      intro a ha c hc ne
      rcases mem_insert.mp ha with rfl|ha'
      · exact hx c ((mem_insert.mp hc).resolve_left ne.symm)
      rcases mem_insert.mp hc with rfl|hc'
      · rw [dist_comm];exact hx a ha'
      exact space a ha' c hc' ne
  obtain ⟨S,hS,space⟩ := grow N le_rfl
  let e := S.equivFin.symm
  apply no
  refine ⟨S.card,by rw [hS];exact Nat.le_ceil _,fun i => (e i).val,?_⟩
  exact fun i j ne => space _ (e i).property _ (e j).property
    (fun h => ne (e.injective (Subtype.ext h)))

def coverOn (Y : Type) [MetricSpace Y] (scales : Set ℝ) (b : ℝ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ r ∈ scales, 0<r → ∃ S : Finset Y,
    (∀ x : Y, ∃ y ∈ S, dist x y < r) ∧ (S.card:ℝ) ≤ C*r^(-b)

-- This argument works for arbitrary sets of test scales, including the
-- usual bounded range 0 < r ≤ 1. At large scales we retain any preexisting
-- covering estimate; the exponent improvement comes from the small scales.
theorem scalePacking [Nonempty Y] {b r₀ : ℝ} {scales : Set ℝ}
    (dim : b < sInf {d | coverOn Y scales d}) (hr : 0<r₀) :
    ∃ r, 0<r ∧ r<r₀ ∧ Pack Y b r := by
  rcases lt_or_ge b 0 with neg|pos
  · let r := min (1:ℝ) (r₀/2)
    have rp : 0<r := by unfold r;positivity
    have le : r ≤ 1 := min_le_left _ _
    refine ⟨r,rp,(min_le_right _ _).trans_lt (by linarith),1,?_,
      fun _ => Classical.arbitrary Y,fun i j ne => (ne (Subsingleton.elim i j)).elim⟩
    simpa only [Nat.cast_one] using Real.rpow_le_one rp.le le (neg_nonneg.mpr neg.le)
  let A := {d | coverOn Y scales d}
  have above : 0 < sInf A := pos.trans_lt dim
  have bounded : BddBelow A := by
    by_contra h
    exact above.ne' (Real.sInf_of_not_bddBelow h)
  have someBound : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,Real.sInf_empty] at above
    exact lt_irrefl _ above
  obtain ⟨d,hd⟩ := someBound
  have lt := dim.trans_le (csInf_le bounded hd)
  obtain ⟨c,hc,old⟩ := hd
  by_contra fail
  apply dim.not_ge
  apply csInf_le bounded
  let C := max ((1/2:ℝ)^(-b)) (c*r₀^(b-d))
  have cp : 0<C := lt_of_lt_of_le (by positivity : 0<(1/2:ℝ)^(-b)) (le_max_left _ _)
  refine ⟨C,cp,?_⟩
  intro t ht tp
  rcases lt_or_ge t r₀ with small|large
  · have half : 0 < t/2 := by positivity
    have no : ¬Pack Y b (t/2) := fun h => fail ⟨_,half,by linarith,h⟩
    obtain ⟨S,net,size⟩ := greedy half no
    rw [show 2*(t/2)=t by ring] at net
    refine ⟨S,net,size.le.trans ?_⟩
    rw [show t/2 = (1/2)*t by ring,Real.mul_rpow (by norm_num) tp.le]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · obtain ⟨S,net,size⟩ := old t ht tp
    refine ⟨S,net,size.trans ?_⟩
    have eq : t^(-d) = t^(b-d)*t^(-b) := by rw [←Real.rpow_add tp];ring_nf
    rw [eq,←mul_assoc]
    have le := Real.rpow_le_rpow_of_nonpos hr large (sub_nonpos.mpr lt.le)
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left le hc.le).trans
      (le_max_right _ _)) (by positivity)

theorem disjointBalls {r : ℝ} {n : ℕ} {z : Fin n → Y}
    (sep : ∀ i j, i ≠ j → 2*r ≤ dist (z i) (z j)) {i j : Fin n} (ne : i ≠ j) :
    Disjoint (Metric.ball (z i) r) (Metric.ball (z j) r) := by
  apply Set.disjoint_left.mpr
  intro x h k
  rw [Metric.mem_ball,dist_comm] at h
  rw [Metric.mem_ball] at k
  linarith [sep i j ne,dist_triangle (z i) x (z j)]

theorem prove_claim_8 : Audit.A4456.claim_8 := by
  intro Y _ _ d b r₀ dim lt hr
  subst d
  exact scalePacking (scales:=Set.univ) (by simpa [CoveringDimension,coverOn,CoveringAtMost] using lt) hr

end Sub.S7959
