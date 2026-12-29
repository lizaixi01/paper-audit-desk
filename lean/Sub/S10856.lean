import Audit.A10644
import Audit.A10644s2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10856

open Audit.A10644 Audit.A10644s2
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {T : ℕ} {X : Set E} {f : ℕ → E → ℝ} {g : ℕ → E → E} {x u z : ℕ → E}
variable {μ L γ h : ℝ}

private def advance {B : Type} (v : ℕ → B) (i : ℕ) := v (i+1)
private def delayOne {B : Type} (v : ℕ → B) (i : ℕ) := v (i-1)

private theorem shiftRun :
    (0 < T ∧ ogdSteps T X f g x u z μ L h γ ∧ 0 ≤ 1 - h*μ/γ) ↔
    ogdRun T X (advance f) (advance g) (advance x) (advance u) (advance z) μ L γ h := by
  constructor
  · rintro ⟨n,⟨c,a,m,l,k,b,s,t,step⟩,r⟩
    refine ⟨n,c,a,m,l,k,b,s,t,r,?_⟩
    intro i hi
    obtain ⟨der,str,lip,um,umin,xm,zm,proj,up⟩ := step (i+1) (by omega) hi
    refine ⟨xm,um,umin,?_,zm,proj,up⟩
    intro y hy
    refine ⟨der y hy,fun v hv => ⟨str v hv y hy,?_⟩⟩
    rw [norm_sub_rev y v]
    exact lip v hv y hy
  · rintro ⟨n,c,a,m,l,k,b,s,t,r,step⟩
    refine ⟨n,⟨c,a,m,l,k,b,s,t,?_⟩,r⟩
    rintro (_|i) lo hi
    · omega
    obtain ⟨xm,um,umin,Q,zm,proj,up⟩ := step i hi
    refine ⟨fun v hv => (Q v hv).1,fun v hv y hy => ((Q y hy).2 v hv).1,?_,um,umin,xm,zm,proj,up⟩
    intro v hv y hy
    rw [norm_sub_rev v y]
    exact ((Q y hy).2 v hv).2

private theorem onRounds (T : ℕ) (φ : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 T, φ j = ∑ t ∈ Finset.range T, φ (t+1) := by
  refine Finset.sum_bij' (fun j _ => j-1) (fun t _ => t+1) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [Finset.mem_range, Finset.mem_Icc]; intros; try omega
  congr 1; omega

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem onVariation (T : ℕ) (u : ℕ → E) :
    variation T u = variationOGD T (advance u) := by
  unfold variation variationOGD advance
  refine Finset.sum_bij' (fun j _ => j-2) (fun t _ => t+2) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [Finset.mem_range, Finset.mem_Icc]; intros; try omega
  congr 3 <;> omega

private theorem rho_lt {a b c : ℝ} (p : 0 < a) (q : 0 < b) (r : 0 < c) :
    Real.sqrt (1 - a*b/c) < 1 := by
  apply (Real.sqrt_lt' zero_lt_one).mpr
  simpa using sub_lt_self (1 : ℝ) (div_pos (mul_pos p q) r)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem statements (T : ℕ) (n : 0 < T) (f : ℕ → E → ℝ) (x u : ℕ → E) (ρ G : ℝ) :
    ((∑ j ∈ Finset.Icc 1 T, f j (x j)) - (∑ j ∈ Finset.Icc 1 T, f j (u j)) ≤
        G * ((‖x 1 - u 1‖ - ρ * ‖x T - u T‖) / (1-ρ)) * variation T u + G * (1/(1-ρ))) ↔
    ((∑ t ∈ Finset.range T, advance f t (advance x t)) -
        (∑ t ∈ Finset.range T, advance f t (advance u t)) ≤
        G * coeffOne T (advance x) (advance u) ρ * variationOGD T (advance u) + G * coeffTwo ρ) := by
  rw [onRounds,onRounds,onVariation]
  simp only [coeffOne,coeffTwo,advance, Nat.sub_add_cancel n]

theorem solution : Audit.A10644.claim_2 ↔ Audit.A10644s2.claim_1 := by
  constructor
  · intro s K a b d t S F G X U Z m l step k r M n p lo _ hr hp bd
    have e : 0 ≤ 1-step*m/k := hr ▸ sq_nonneg r
    have hc := shiftRun.mp ⟨n,p,e⟩
    have y := s K t S (advance F) (advance G) (advance X) (advance U) (advance Z) m l k step M hc hp
      (fun j hj => bd (j+1) (by omega) hj)
    have w : Real.sqrt (1-step*m/k) = r := by rw [← hr,Real.sqrt_sq lo]
    dsimp only at y
    rw [w] at y
    exact (statements t n F X U r M).mpr y
  · intro s K a b d complete t S F G X U Z m l k step M p hp bd
    obtain ⟨n,r,q⟩ := (shiftRun (T := t) (X := S) (f := delayOne F) (g := delayOne G)
      (x := delayOne X) (u := delayOne U) (z := delayOne Z) (μ := m) (L := l) (h := step) (γ := k)).mpr p
    have v := rho_lt p.2.2.2.2.2.2.2.1 p.2.2.2.1 p.2.2.2.2.2.1
    have y := s K t S (delayOne F) (delayOne G) (delayOne X) (delayOne U) (delayOne Z)
      m l step k _ M n r (Real.sqrt_nonneg _) v (Real.sq_sqrt q) hp
      (fun j lo hi => bd (j-1) (by omega))
    exact (statements t n (delayOne F) (delayOne X) (delayOne U) _ M).mp y

end Sub.S10856
