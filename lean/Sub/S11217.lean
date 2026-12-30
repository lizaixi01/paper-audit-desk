import Audit.A11188
import Audit.A11188s2
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11217

open Audit.A11188 Audit.A11188s2
open Finset Filter Set
open scoped RealInnerProductSpace Topology
variable {d : ℕ} {g h : Vec1 d → ℝ} {G : Vec1 d → Vec1 d} {L : ℝ} {S : Set (Vec1 d)}
theorem chain166 (hg : ∀ x, HasGradientAt g (G x) x) (x u : Vec1 d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => g (x + s • u)) ⟪G (x + t • u), u⟫ t := by
  have h : HasDerivAt (fun s : ℝ => x + s • u) u t := by
    simpa using (((hasDerivAt_id' t).smul_const u).const_add x)
  exact (hg _).hasFDerivAt.comp_hasDerivAt t h

theorem low166 (hc : ConvexOn ℝ Set.univ g) (hg : ∀ x, HasGradientAt g (G x) x)
    (x w : Vec1 d) : g x + ⟪G x, w-x⟫ ≤ g w := by
  let u := w-x
  have c : ConvexOn ℝ Set.univ (fun t : ℝ => g (x + t • u)) := by
    refine ⟨convex_univ,?_⟩
    intro s _ t _ a b ha hb he
    have e : a • (x + s • u) + b • (x + t • u) = x + (a • s + b • t) • u := by
      rw [smul_add,smul_add,add_add_add_comm,←add_smul,he,one_smul,
        smul_smul,smul_smul,←add_smul]
      rfl
    have q := hc.2 (Set.mem_univ (x+s•u)) (Set.mem_univ (x+t•u)) ha hb he
    rw [e] at q
    exact q
  have p := c.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one
    (chain166 hg x u 0)
  simp [slope_def_field,u] at p
  linarith


theorem cv166 (P : PGData (Vec1 d)) : ConvexOn ℝ Set.univ P.g := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb he
  let z := a • x + b • y
  have hu := mul_le_mul_of_nonneg_left (P.support z x) ha
  have hv := mul_le_mul_of_nonneg_left (P.support z y) hb
  have w : a * ⟪P.G z,x-z⟫ + b * ⟪P.G z,y-z⟫ = 0 := by
    rw [←real_inner_smul_right,←real_inner_smul_right,←inner_add_right,smul_sub,smul_sub,
      sub_add_sub_comm,←add_smul,he,one_smul]
    change ⟪P.G z,z-z⟫ = 0
    simp
  change P.g z ≤ a * P.g x + b * P.g y
  linarith only [w,hu,hv,congrArg (fun r : ℝ => r * P.g z) he]

theorem step166 (P : PGData (Vec1 d)) (x v e : Vec1 d) (ε : ℝ) :
    P.step x e v ε ↔ step1 P.C P.h P.G P.L x v e ε := by
  constructor
  · intro h
    refine ⟨?_,h⟩
    obtain ⟨hv,_,_,hm,he⟩ := h
    linarith only [hm v hv, he]
  · exact fun h => h.2

theorem extrap167 (x : ℕ → Vec1 d) (i : ℕ) : look2 x i = pg_y x i := by
  by_cases h : i = 0
  · simp [h,look2,pg_y]
  · simp [h,look2,pg_y]

theorem weights167 (L : ℝ) (ε : ℕ → ℝ) (k : ℕ) :
    B2 L ε k = ∑ i ∈ range k, ((i:ℝ)+1)^2 * (ε (i+1)/L) := by
  unfold B2
  apply sum_congr rfl
  intro i _
  ring

theorem solution : Audit.A11188.claim_2 ↔ Audit.A11188s2.claim_1 := by
  constructor
  · intro H d S g h G L w x e ε pos hc hg hl _ cv lc hw opt st k hk
    let P : PGData (Vec1 d) := ⟨g,G,h,S,L,w,pos,hg,hl,low166 hc hg,cv,lc,hw,opt⟩
    refine ⟨?_,?_⟩
    · have m := (st (k-1)).2.1
      rwa [Nat.sub_add_cancel hk] at m
    rw [weights167]
    refine H d P x e ε ?_ k hk
    intro i
    rw [←extrap167]
    exact (step166 P _ _ _ _).mpr (st i)
  · intro H d P x e ε st k hk
    have c (i) : step1 P.C P.h P.G P.L (look2 x i) (x (i+1)) (e (i+1)) (ε (i+1)) := by
      rw [extrap167]
      exact (step166 P _ _ _ _).mp (st i)
    have r := (H d P.C P.g P.h P.G P.L P.u x e ε P.pos (cv166 P) P.grad P.lip
      ⟨P.u,P.feasible⟩ P.convex P.lsc P.feasible P.minimum c k hk).2
    rw [weights167] at r
    exact r

end Sub.S11217
