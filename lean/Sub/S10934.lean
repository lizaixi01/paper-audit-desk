import Audit.A3307
import Audit.A3307s56
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.PNat.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10934

open Audit.A3307s56 Topology Filter
open scoped Classical

private def toFamily (q : Ultrafilter ℕ) : Set (Set ℕ) := q.toFilter.sets

private theorem paper_of (q : Ultrafilter ℕ) : IsPaperUltrafilter (toFamily q) := by
  exact ⟨⟨Set.univ, q.toFilter.univ_sets⟩,fun _ _ => q.toFilter.inter_sets,
    fun _ _ he h => q.toFilter.sets_of_superset h he,
    fun _ => Ultrafilter.compl_notMem_iff.symm⟩

private theorem paper_onto (p : Set (Set ℕ)) (hp : IsPaperUltrafilter p) :
    ∃ q, toFamily q = p := by
  rcases hp with ⟨⟨s,hs⟩,hi,hu,hc⟩
  let l : Filter ℕ := ⟨p,hu s _ (Set.subset_univ s) hs,fun {_ _} hx hxy => hu _ _ hxy hx,
      fun {_ _} => hi _ _⟩
  exact ⟨Ultrafilter.ofComplNotMemIff l (fun u => (hc u).symm),rfl⟩

private theorem convEq (q : Ultrafilter ℕ) (g : ℕ → ℂ) (z : ℂ) :
    UltraConverges (toFamily q) g z ↔ Tendsto g q.toFilter (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  simp only [dist_eq_norm]
  rfl

private theorem limEq (q : Ultrafilter ℕ) (g : ℕ → ℂ) (z : ℂ)
    (b : ∃ C : ℝ, ∀ i, ‖g i‖ ≤ C) :
    ultraLimit (toFamily q) g = z ↔ Tendsto g q.toFilter (𝓝 z) := by
  obtain ⟨C,hC⟩ := b
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:ℂ) C).ultrafilter_le_nhds' (q.map g)
    (by change {i | g i ∈ Metric.closedBall (0:ℂ) C} ∈ q
        exact Eventually.of_forall fun i => by simpa [Metric.mem_closedBall] using hC i)
  have hu : ∃ w : ℂ, UltraConverges (toFamily q) g w := ⟨x,(convEq q g x).mpr hx⟩
  have ct := (convEq q g _).mp (Classical.choose_spec hu)
  unfold ultraLimit
  simp only [dite_eq_left hu]
  exact ⟨fun e => e ▸ ct, fun h => tendsto_nhds_unique ct h⟩

private def asLimits : Prop :=
  (∀ f : ℕ → ℂ, (∃ C : ℝ, ∀ n, ‖f n‖ ≤ C) →
   ∀ m n : ℕ, Tendsto (fun k => f (n+k)) (pure m : Ultrafilter ℕ).toFilter (𝓝 (f (n+m)))) ∧
  ∀ (A : Set ℕ) (p : Ultrafilter ℕ) (n : ℕ),
    Tendsto (fun m => if n+m ∈ A then (1:ℂ) else 0) p.toFilter
      (𝓝 (if {m | n+m ∈ A} ∈ p then (1:ℂ) else 0))

private theorem evalShift (A : Set ℕ) (p : Ultrafilter ℕ) (n : ℕ) :
    indicatorFn (setSubUltra A (toFamily p)) n =
        rightShiftUltra (indicatorFn A) (toFamily p) n ↔
    Tendsto (fun m => if n+m ∈ A then (1:ℂ) else 0) p.toFilter
      (𝓝 (if {m | n+m ∈ A} ∈ p then (1:ℂ) else 0)) := by
  have h : ∃ C : ℝ, ∀ i : ℕ, ‖indicatorFn A (n+i)‖ ≤ C := by
    refine ⟨1,fun i => ?_⟩
    by_cases H : n+i ∈ A <;> simp [indicatorFn,H]
  rw [eq_comm]
  unfold rightShiftUltra
  rw [limEq p _ _ h]
  have Aeq : shiftSet A n = {m | n + m ∈ A} := by
    ext m
    simp [shiftSet,add_comm]
  simp only [indicatorFn, setSubUltra,Set.mem_ofPred_eq,Aeq]
  rfl

private theorem passNat : Audit.A3307s56.claim_1 ↔ asLimits := by
  constructor
  · rintro ⟨h,g⟩
    constructor
    · rintro f ⟨C,hC⟩ m n
      apply (limEq (pure m) (fun k => f (n+k)) (f (n+m)) ⟨C,fun i => hC _⟩).mp
      exact congrFun (h f ⟨C,(norm_nonneg _).trans (hC 0),hC⟩ m) n
    · intro A p n
      exact (evalShift A p n).mp (congrFun (g A _ (paper_of p)) n)
  · rintro ⟨h,g⟩
    constructor
    · rintro f ⟨C,_,hC⟩ m
      funext n
      exact (limEq (pure m) (fun k => f (n+k)) (f (n+m)) ⟨C,fun i => hC _⟩).mpr
        (h f ⟨C,hC⟩ m n)
    · intro A q hq
      obtain ⟨p,rfl⟩ := paper_onto q hq
      exact funext fun n => (evalShift A p n).mpr (g A p n)

private def jNat : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm
private def plusTwo (u : ℕ) : ℕ+ := ⟨u+2,by omega⟩
private def minusTwo (i : ℕ+) : ℕ := i.val - 2
private theorem tor (n k : ℕ) : jNat n + jNat k = plusTwo (n+k) := by
  apply Subtype.ext
  change n + 1 + (k + 1) = n + k + 2
  omega
private theorem back (u : ℕ) : minusTwo (plusTwo u) = u := Nat.add_sub_cancel _ _

private theorem shiftLift (F : ℕ+ → ℂ) (n m : ℕ) :
    Tendsto (fun k : ℕ+ => F (jNat n + k)) (pure (jNat m) : Ultrafilter ℕ+).toFilter
      (𝓝 (F (jNat n+jNat m))) ↔
    Tendsto (fun k : ℕ => F (plusTwo (n+k))) (pure m : Ultrafilter ℕ).toFilter
      (𝓝 (F (plusTwo (n+m)))) := by
  rw [← Ultrafilter.map_pure jNat m,Ultrafilter.coe_map,tendsto_map'_iff]
  simp only [Function.comp_def,tor]

private theorem indLift (S : Set ℕ+) (p : Ultrafilter ℕ) (n : ℕ) :
    Tendsto (fun i => if jNat n+i ∈ S then (1:ℂ) else 0) (p.map jNat).toFilter
      (𝓝 (if {i | jNat n+i ∈ S} ∈ p.map jNat then (1:ℂ) else 0)) ↔
    Tendsto (fun k => if plusTwo (n+k) ∈ S then (1:ℂ) else 0) p.toFilter
      (𝓝 (if {k | plusTwo (n+k) ∈ S} ∈ p then (1:ℂ) else 0)) := by
  have hpre : jNat ⁻¹' {i | jNat n+i ∈ S} = {k | plusTwo (n+k) ∈ S} := by
    ext k
    simp [tor]
  rw [Ultrafilter.coe_map,tendsto_map'_iff]
  simp only [Function.comp_def,tor,Ultrafilter.mem_map,hpre]

theorem solution : Audit.A3307.claim_56 ↔ Audit.A3307s56.claim_1 := by
  rw [passNat]
  constructor
  · rintro ⟨h,g⟩
    constructor
    · rintro f ⟨C,hC⟩ m n
      let F : ℕ+ → ℂ := f ∘ minusTwo
      have hu := (shiftLift F n m).mp (h F ⟨C,fun i => hC _⟩ _ _)
      simpa only [F,Function.comp_apply,back] using hu
    · intro A p n
      let S := minusTwo ⁻¹' A
      have hu := (indLift S p n).mp (g S _ _)
      simpa only [S,Set.mem_preimage,back] using hu
  · rintro ⟨h,g⟩
    constructor
    · rintro F ⟨C,hC⟩ m n
      obtain ⟨j,rfl⟩ := jNat.surjective m
      obtain ⟨i,rfl⟩ := jNat.surjective n
      exact (shiftLift F i j).mpr (h (F ∘ plusTwo) ⟨C,fun i => hC _⟩ j i)
    · intro S p n
      obtain ⟨i,rfl⟩ := jNat.surjective n
      let q := p.map jNat.symm
      have he : q.map jNat = p := by
        simp [q,Ultrafilter.map_map]
      have ht := (indLift S q i).mpr (g (plusTwo ⁻¹' S) q i)
      rwa [he] at ht

end Sub.S10934
