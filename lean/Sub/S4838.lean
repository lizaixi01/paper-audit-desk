import Audit.A4427
import Audit.A4427s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4838

open Finset
open scoped Classical
open Audit.A4427

theorem matching_samples {r R : ℕ} (P : (Fin r → Fin R) → Prop) :
    ((injSamples r R).filter P).card =
      (univ.filter (fun f : Fin r ↪ Fin R => P f)).card := by
  symm
  refine card_bij (fun f _ => ⇑f) ?_ ?_ ?_
  · intro f h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, f.injective⟩,(mem_filter.mp h).2⟩
  · intro f _ g _ e
    exact DFunLike.coe_injective e
  intro g j
  obtain ⟨h,p⟩ := mem_filter.mp j
  exact ⟨⟨g,(mem_filter.mp h).2⟩,mem_filter.mpr ⟨mem_univ _,p⟩,rfl⟩

theorem sample_count (r R : ℕ) : (injSamples r R).card = Fintype.card (Fin r ↪ Fin R) := by
  simpa using matching_samples (r:=r) (R:=R) (fun _ => True)

theorem event_identity {R r : ℕ} (c : Fin R → ℝ) {hi lo : ℝ}
    (a : IsGreatest (Set.range c) hi) (b : IsLeast (Set.range c) lo) (δ : ℝ) :
    (probInj r R (fun f => δ ≤ |(∑ i, c (f i)) - r * meanOf R c|) ≤
      2 * Real.exp (-(δ^2) / (2 * r * varianceOf R c + δ * spreadOf R c))) ↔
    (let μ := (∑ j, c j) / R
     let V := (∑ j, (c j - μ)^2) / R
     let bad := univ.filter (fun u : Fin r ↪ Fin R => δ ≤ |(∑ i, c (u i)) - r * μ|)
     (bad.card : ℝ) / Fintype.card (Fin r ↪ Fin R) ≤
       2 * Real.exp (-(δ^2) / (2 * r * V + δ * (hi - lo)))) := by
  have hμ : meanOf R c = (∑ j, c j) / R := by rw [meanOf,div_eq_mul_inv,mul_comm]
  have hv : varianceOf R c = (∑ j, (c j - (∑ t, c t) / R)^2) / R := by
    unfold varianceOf
    simp only [hμ]
    rw [mul_comm,← div_eq_mul_inv]
  unfold probInj spreadOf
  rw [sample_count,matching_samples,a.csSup_eq,b.csInf_eq,hμ,hv]

theorem solution : Audit.A4427.claim_11 ↔ Audit.A4427s11.claim_1 := by
  constructor
  · intro h R r _ hr c hi lo u v δ d
    apply (event_identity c u v δ).mp
    by_cases k : 0 < r
    · exact h R r c k hr δ d
    obtain rfl := Nat.eq_zero_of_not_pos k
    have null : ∀ f : Fin 0 → Fin R, ¬ δ ≤ |(∑ i, c (f i)) - (0:ℕ) * meanOf R c| := by
      intro f
      simpa using d
    unfold probInj
    rw [filter_false_of_mem (fun f _ => null f)]
    simp only [card_empty,Nat.cast_zero,zero_div]
    positivity
  intro h R r c i j δ d
  have hR := lt_of_lt_of_le i j
  have non : (univ : Finset (Fin R)).Nonempty := ⟨⟨0,hR⟩,mem_univ _⟩
  obtain ⟨x,_,u⟩ := exists_max_image univ c non
  obtain ⟨y,_,v⟩ := exists_min_image univ c non
  have a : IsGreatest (Set.range c) (c x) := ⟨⟨x,rfl⟩,by rintro _ ⟨z,rfl⟩;exact u z (mem_univ z)⟩
  have b : IsLeast (Set.range c) (c y) := ⟨⟨y,rfl⟩,by rintro _ ⟨z,rfl⟩;exact v z (mem_univ z)⟩
  exact (event_identity c a b δ).mpr (h R r hR j c _ _ a b δ d)

end Sub.S4838
