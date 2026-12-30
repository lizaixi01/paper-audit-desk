import Audit.A9084
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Squarefree.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11299

open Audit.A9084
open scoped Classical

private abbrev J := Fin 3
private abbrev Space3 := Vec 3

private noncomputable def e (i : J) : Space3 := Pi.basisFun ℝ J i

private noncomputable def anchor {m : ℕ} (i : J) (w : Fin 2 → Fin m) : Space3 :=
  i.insertNth (α := fun _ => ℝ) 0 (fun j => ((w j).val : ℝ))

private noncomputable def axis {m : ℕ} (i : J) (w : Fin 2 → Fin m) : GeoLine 3 :=
  ⟨AffineSubspace.mk' (anchor i w) (Submodule.span ℝ {e i}), by
    rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton ((Pi.basisFun ℝ J).ne_zero i)⟩

private noncomputable def grid (m : ℕ) : Finset (GeoLine 3) :=
  Finset.univ.image (fun z : J × (Fin 2 → Fin m) => axis z.1 z.2)

private noncomputable def point {m : ℕ} (w : J → Fin m) : Space3 :=
  fun i => ((w i).val : ℝ)

private theorem line_count (m : ℕ) : (grid m).card ≤ 3*m^2 := by
  unfold grid
  refine Finset.card_image_le.trans ?_
  simp [J]

private theorem point_in_grid {m : ℕ} (w : J → Fin m) : point w ∈ jointSet (grid m) := by
  let row (i : J) := fun j : Fin 2 => w (i.succAbove j)
  refine ⟨fun i => axis i (row i), ?_, ?_, e, ?_, (Pi.basisFun ℝ J).linearIndependent⟩
  · intro i
    exact Finset.mem_image.mpr ⟨(i,row i), Finset.mem_univ _,rfl⟩
  · intro i
    apply AffineSubspace.mem_mk'.mpr
    apply Submodule.mem_span_singleton.mpr
    refine ⟨point w i,?_⟩
    ext j
    by_cases a : j = i
    · subst j
      simp [anchor,e, Pi.basisFun_apply]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq a
    simp [e, Pi.basisFun_apply,anchor,a,row,point]
  intro i
  simp only [axis,AffineSubspace.direction_mk']
  exact Submodule.subset_span (Set.mem_singleton _)

private theorem grid_in_points {m : ℕ} {x : Space3} (a : x ∈ jointSet (grid m)) :
    ∃ w : J → Fin m, point w = x := by
  obtain ⟨ls,hin,hx,vs,hdir,hlin⟩ := a
  have spans : Submodule.span ℝ (Set.range vs) = ⊤ :=
    hlin.span_eq_top_of_card_eq_finrank (by simp [Vec])
  have reach (j : J) : ∃ b : Fin m, (b.val : ℝ) = x j := by
    by_contra failed
    have le : Submodule.span ℝ (Set.range vs) ≤ Submodule.span ℝ {e j} := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨⟨k,w⟩,_,hk⟩ := Finset.mem_image.mp (hin i)
      change axis k w = ls i at hk
      by_cases same : j=k
      · have h := hdir i
        rw [← hk, ← same] at h
        simp only [axis,AffineSubspace.direction_mk'] at h
        exact h
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq same
      have h := hx i
      rw [← hk] at h
      obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp (AffineSubspace.mem_mk'.mp h)
      have h0 := congrFun hz (k.succAbove l)
      simp [anchor,e,Pi.basisFun_apply,same] at h0
      exact (failed ⟨w l, by linarith⟩).elim
    rw [spans] at le
    have bound := Submodule.finrank_mono le
    have ne : e j ≠ 0 := (Pi.basisFun ℝ J).ne_zero j
    rw [finrank_span_singleton ne] at bound
    norm_num [Vec,J] at bound
  choose f hf using reach
  exact ⟨f,funext hf⟩

private theorem joints_count (m : ℕ) : (jointSet (grid m)).ncard = m ^ 3 := by
  have eq : jointSet (grid m) = Set.range (@point m) := by
    ext x
    constructor
    · exact fun h => grid_in_points h
    · rintro ⟨w,rfl⟩
      exact point_in_grid w
  have inj : Function.Injective (@point m) := by
    intro w y h
    funext i
    apply Fin.ext
    have e : ((w i).val : ℝ) = ((y i).val : ℝ) := congrFun h i
    exact_mod_cast e
  rw [eq, Set.ncard_range_of_injective inj, Nat.card_fun]
  simp [J]

private theorem grid_obstruction (C : ℝ) (hC : 0 < C) (m : ℕ)
    (hm : 81 * C^3 < (m:ℝ)) :
    C * ((grid m).card : ℝ) ^ ((4:ℝ)/3) < (m:ℝ)^3 := by
  have pos : (0:ℝ) < m := (show (0:ℝ) < 81 * C^3 by positivity).trans hm
  have b : ((grid m).card : ℝ) ≤ 3*(m:ℝ)^2 := by exact_mod_cast line_count m
  by_contra! reverse
  have q := reverse.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) b (show (0:ℝ) ≤ 4/3 by norm_num)) hC.le)
  have z := pow_le_pow_left₀ (by positivity) q 3
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
    show (4:ℝ)/3 * ↑(3:ℕ) = (↑(4:ℕ):ℝ) by norm_num, Real.rpow_natCast] at z
  linarith only [z, mul_lt_mul_of_pos_right hm (show (0:ℝ)<(m:ℝ)^8 by positivity)]

theorem solution : ¬ Audit.A9084.claim_2 := by
  intro allN
  obtain ⟨C,hC,bound⟩ := allN 3 le_rfl
  obtain ⟨m,hm⟩ := exists_nat_gt (81 * C^3)
  have upper := bound (grid m)
  rw [joints_count, Nat.cast_pow] at upper
  norm_num at upper
  exact (grid_obstruction C hC m hm).not_ge upper

end Sub.S11299
