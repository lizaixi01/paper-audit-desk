import Audit.A3307
import Audit.A3307s45
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Filter.Cofinite

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9998

open Filter Audit.A3307 Audit.A3307s45
open scoped Topology ComplexConjugate Classical

theorem freeCriterion {α : Type} (u : Ultrafilter α) :
    noAtom u ↔ ∀ a, u ≠ pure a := by
  constructor
  · rintro hu a rfl
    have hm : ({a} : Set α)ᶜ ∈ (pure a : Ultrafilter α) :=
      hu (Set.finite_singleton a).compl_mem_cofinite
    exact (Ultrafilter.mem_pure.mp hm) (Set.mem_singleton a)
  · intro h
    rcases u.le_cofinite_or_eq_pure with hc | ⟨a,he⟩
    · exact hc
    · exact (h a he).elim

theorem twoSame {G : Type} [Group G] (F : Window G) :
    twoWin F ↔ Audit.A3307s45.IsTwoSidedFolner F := by
  simp only [twoWin, Audit.A3307s45.IsTwoSidedFolner, stableShifts, gapSet, Finset.symmDiff_def,
    Finset.union_comm, forall_and]

theorem ulConst {G : Type} (p : Ultrafilter G) (f : G → ℂ) (v : ℂ)
    (h : ∀ᶠ g in p.toFilter, f g = v) : Audit.A3307s45.ultraLim p f = v := by
  have hlim : Tendsto f p.toFilter (𝓝 v) := tendsto_const_nhds.congr' (EventuallyEq.symm h)
  unfold Audit.A3307s45.ultraLim
  have hE : ∃ z, Tendsto f (p : Filter G) (𝓝 z) := ⟨v,hlim⟩
  rw [dite_eq_left hE]
  exact tendsto_nhds_unique (Classical.choose_spec hE) hlim

theorem rowPoint {G : Type} [Group G] (A : Set G) (p : Ultrafilter G)
    (g b : G) : Audit.A3307s45.rshift g (Audit.A3307s45.ind A) b * conj (Audit.A3307s45.rshiftUltra p (Audit.A3307s45.ind A) b) =
      Audit.A3307s45.ind {x : G | x * g ∈ A ∧ {c : G | x*c ∈ A} ∈ p} b := by
  by_cases h : {c : G | b*c ∈ A} ∈ p
  · have hp : Audit.A3307s45.rshiftUltra p (Audit.A3307s45.ind A) b = 1 := by
      apply ulConst
      exact Eventually.mono (show ∀ᶠ c in p.toFilter, b*c ∈ A from h)
        (fun c hc => ite_eq_left hc)
    simp [hp, Audit.A3307s45.rshift, Audit.A3307s45.ind, h]
  · have hp : Audit.A3307s45.rshiftUltra p (Audit.A3307s45.ind A) b = 0 := by
      apply ulConst
      exact Eventually.mono (show ∀ᶠ c in p.toFilter, b*c ∉ A from
        Ultrafilter.compl_mem_iff_notMem.mpr h) (fun c hc => ite_eq_right hc)
    simp [hp, Audit.A3307s45.ind, h]

theorem avgIdentity {G : Type} (F : Finset G) (A : Set G) (f h : G → ℂ)
    (hf : ∀ b, f b * conj (h b) = Audit.A3307s45.ind A b) :
    (∑ b ∈ F, f b * conj (h b)) / (F.card : ℂ) = (proportion A F : ℂ) := by
  simp only [hf, Audit.A3307s45.ind, proportion, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [← Finset.sum_filter]
  simp

theorem densityToInner {G : Type} {F : Window G} (A : Set G) (f h : G → ℂ)
    (hf : ∀ b, f b * conj (h b) = Audit.A3307s45.ind A b) {d : ℝ} (hd : densAt F A d) :
    Audit.A3307s45.HasInnerProd F f h d := by
  unfold Audit.A3307s45.HasInnerProd
  simp only [avgIdentity _ A _ _ hf]
  exact (Complex.continuous_ofReal.tendsto _).comp hd

theorem innerToDensity {G : Type} {F : Window G} (A : Set G) (f h : G → ℂ)
    (hf : ∀ b, f b * conj (h b) = Audit.A3307s45.ind A b) {z : ℂ} (hz : Audit.A3307s45.HasInnerProd F f h z) :
    densAt F A z.re := by
  unfold Audit.A3307s45.HasInnerProd at hz
  simp only [avgIdentity _ A _ _ hf] at hz
  exact (Complex.continuous_re.tendsto _).comp hz

theorem solution : Audit.A3307.claim_45 ↔ Audit.A3307s45.claim_1 := by
  constructor
  · rintro h G _ _ _ A F hF ⟨a,ha⟩ ε he
    obtain ⟨H,p,d,L,⟨σ,hσ,rfl⟩,hp,hA,hd,hL,hb⟩ :=
      h G A F ((twoSame F).mpr hF) a ha ε he
    refine ⟨σ,p,hσ,(freeCriterion p).mp hp,fun g => (d g : ℂ),L,a,?_,?_,?_,hb⟩
    · intro g
      exact densityToInner _ _ _ (rowPoint A p g) (hd g)
    · exact (Complex.continuous_ofReal.tendsto _).comp hL
    · exact densityToInner A _ _ (by intro b; simp [Audit.A3307s45.ind, apply_ite]) hA
  · intro h G ig cg A F hF a ha ε he
    have h2 := (twoSame F).mp hF
    obtain ⟨σ,p,hσ,hp,z,L,b,hz,hL,hb,hε⟩ :=
      h G ⟨F,h2⟩ A F h2 ⟨a,ha⟩ ε he
    have hA : densAt (F ∘ σ) A a := by
      have ha' : densAt F A a := ha
      unfold densAt at ha'
      exact ha'.comp hσ.tendsto_atTop
    have hB : densAt (F ∘ σ) A b :=
      innerToDensity A _ _ (by intro g; simp [Audit.A3307s45.ind, apply_ite]) hb
    have hba : b = a := tendsto_nhds_unique hB hA
    refine ⟨F ∘ σ,p,fun g => (z g).re,L,⟨σ,hσ,rfl⟩,(freeCriterion p).mpr hp,hA,?_,?_,?_⟩
    · intro g
      exact innerToDensity _ _ _ (rowPoint A p g) (hz g)
    · exact (Complex.continuous_re.tendsto _).comp hL
    · rwa [← hba]

end Sub.S9998
