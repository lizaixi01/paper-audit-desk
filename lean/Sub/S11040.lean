import Audit.A9224
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Cycle.Concrete

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11040

/- Scope: arXiv cs/0405020v1, Section 14, item 3 on p.109 and pp.110-112.
This concerns the stated quantifier over labelled subgraphs that can occur in
the full-cycle model H (degree four). The witness is a single
ordinary labelled edge traversed once, k = 1 and order = -1. See pp.42-44
and Definitions 5.13-5.16. The expected number of injective placements is
at least n-1. Even dividing by 2 for unordered vertex sets would still give
linear growth. Yet r = 1 allows only a constant term and O(1/n) error.
This witness is outside a restriction to pruned graphs or to nonnegative
order. It makes no assertion against the main spectral theorem.
-/
open Audit.A9224.Friedman0405020PolynomialReadback (coefficientNorm)
open Audit.A9224.Friedman0405020LateReadback (outgoing)
open Audit.A9224 Audit.A9224.Friedman0405020TangleReadback
open Audit.A9224.Friedman0405020LateReadback Audit.A9224.Friedman0405020WalkReadback Finset
open scoped Classical
variable {n : ℕ}

private theorem scales (c C b : ℝ) (hc : 0 < c) (near : Bool) :
    ∃ n : ℕ, 3 ≤ n ∧ (if near then Odd n else Even n) ∧
      (1:ℝ) ≤ n/c ∧ C + b + 1 < n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max c (C+b+1))
  let n := 2*(m+2) + if near then 1 else 0
  have h : m ≤ n := by unfold n;omega
  have hn := lt_of_lt_of_le hm (Nat.cast_le.mpr h)
  obtain ⟨j,k⟩ := max_lt_iff.mp hn
  refine ⟨n,by unfold n;omega,?_,(le_div_iff₀ hc).mpr (by simpa using j.le),k⟩
  cases near
  · exact ⟨m+2,by simp [n,two_mul]⟩
  · exact ⟨m+2,by simp [n]⟩

private theorem contradict_linear (n : ℕ) (hn : 3 ≤ n) (C b y : ℝ)
    (hp : 0 < C) (hc : C + b + 1 < n) (hy : (n:ℝ)-1 ≤ y)
    (hb : |y-b| ≤ C/n) : False := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h2 := hb.trans (div_le_self hp.le h1)
  linarith [(abs_le.mp h2).2]

private theorem mean_lower {α : Type} (S : Finset α) (f : α → ℝ)
    (e : S.Nonempty) (a : ℝ) (hf : ∀ p ∈ S, a ≤ f p) :
    a ≤ (∑ p ∈ S, f p) / S.card := by
  have h := card_pos.mpr e
  rw [le_div_iff₀ (by positivity)]
  have hh := sum_le_sum hf
  simpa only [sum_const,nsmul_eq_mul,mul_comm a] using hh

private def twoVerts (p : Equiv.Perm (Fin n)) (x : Fin n) (h : p x ≠ x) : Fin 2 ↪ Fin n where
  toFun i := if i = 0 then x else p x
  inj' := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [h,h.symm] at he)

private def directedEdge : Form 2 2 1 := ⟨fun _ => 0,fun _ => 1,fun _ => (0,false)⟩
private def crossEdge : FormWalk 2 1 1 := (id,fun _ => (0,false))

private theorem is_form : directedEdge.isForm := by
  refine ⟨?_,1,crossEdge,?_,?_⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩ e
    have u := Subsingleton.elim i j
    subst j
    fin_cases i; cases b <;> cases c <;> first | rfl | (revert e;decide)
  · refine ⟨rfl,fun i => ?_,⟨id,strictMono_id,fun v => ⟨rfl,fun i h => ?_⟩⟩,
      id,strictMono_id,fun e => ⟨?_,fun i _ => ?_⟩⟩
    · fin_cases i;exact ⟨rfl,rfl⟩
    · exact le_of_eq (Eq.symm h)
    · fin_cases e;rfl
    · exact le_of_eq (Subsingleton.elim _ _)
  · unfold walkProbability
    apply prod_pos
    intro j _
    apply div_pos _ (by positivity)
    apply Nat.cast_pos.mpr
    refine card_pos.mpr ⟨Equiv.swap 0 1,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro i _
    fin_cases i
    decide

private theorem singleCycle (hn : 2 ≤ n) : ∃ q : Equiv.Perm (Fin n), isFullCycle q := by
  have hc := Equiv.Perm.card_of_cycleType_singleton (α:=Fin n) hn (by simp)
  rw [Fintype.card_fin,Nat.choose_self,mul_one] at hc
  obtain ⟨p,hp⟩ := card_pos.mp (hc.symm ▸ Nat.factorial_pos (n-1))
  have typ := (mem_filter.mp hp).2
  have one : p.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp (by simp [typ])
  have whole : p.support = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [← Equiv.Perm.sum_cycleType,typ]
    simp
  have no (a) := Equiv.Perm.mem_support.mp (show a ∈ p.support by rw [whole];simp)
  exact ⟨p,fun a b => one.exists_pow_eq (no a) (no b)⟩

private theorem fixed_free (hn : 2 ≤ n) {p : Equiv.Perm (Fin n)} (h : isFullCycle p) :
    ∀ i, p i ≠ i := by
  intro i hi
  have e (j : Fin n) : j = i := by
    obtain ⟨k,rfl⟩ := h i j
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,hi]
  have q := (e ⟨0,by omega⟩).trans (e ⟨1,hn⟩).symm
  exact Nat.zero_ne_one (congrArg Fin.val q)

private def edgeMap (p : Fin 2 → Equiv.Perm (Fin n))
    (hp : ∀ i, p 0 i ≠ i) (x : Fin n) :
    LabelInclusion (Form.tagged directedEdge) (taggedPermutationGraph p) where
  vertices := twoVerts (p 0) x (hp x)
  arcs := ⟨fun e => ((0,x),e.2),fun i j h =>
    Prod.ext (Subsingleton.elim _ _) (congrArg (fun z : (Fin 2 × Fin n) × Bool => z.2) h)⟩
  source_comm := by
    rintro ⟨i,b⟩
    cases b <;> rfl
  opposite_comm _ := rfl
  label_comm := by
    rintro ⟨i,b⟩
    cases b <;> rfl

private theorem cycle_growth (hn : 3 ≤ n) :
    (n:ℝ) ≤ cycleFormExpected directedEdge n := by
  unfold cycleFormExpected
  apply mean_lower
  · obtain ⟨q,hq⟩ := singleCycle (show 2 ≤ n by omega)
    exact ⟨fun _ => q,mem_filter.mpr ⟨mem_univ _,fun _ => hq⟩⟩
  · intro p hp
    have no := fixed_free (by omega : 2 ≤ n) ((mem_filter.mp hp).2 0)
    let I := LabelInclusion (Form.tagged directedEdge) (taggedPermutationGraph p)
    let _ : Finite I := Finite.of_injective (fun g : I => (g.vertices,g.arcs))
      (by rintro ⟨u,v,_,_,_⟩ ⟨u',v',_,_,_⟩ e; simp only [Prod.mk.injEq] at e
          obtain ⟨rfl,rfl⟩ := e; rfl)
    have inj : Function.Injective (edgeMap p no) := by
      intro x y h
      exact congrArg (fun z : I => z.vertices 0) h
    have g : n ≤ Nat.card I := by
      simpa only [Nat.card_fin] using Nat.card_le_card_of_injective (edgeMap p no) inj
    exact Nat.cast_le.mpr g

theorem solution : ¬ Audit.A9224.claim_91 := by
  intro H
  obtain ⟨C,c,hC,hc,p,h⟩ := H 1 one_pos
  obtain ⟨P,_,hP⟩ := h 2 (by decide) (Form.tagged directedEdge).toPairedGraph.order
  let b := MvPolynomial.eval (fun j => (formMultiplicity directedEdge j : ℝ)) (P 0)
  obtain ⟨n,hn,_,hc',hb⟩ := scales c C b hc false
  have g := cycle_growth hn
  have pos : 0 < cycleFormExpected directedEdge n := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have err := hP n 1 2 1 (by omega) one_pos (by omega) le_rfl
    (by simpa using hc') directedEdge is_form rfl pos
  apply contradict_linear n hn C b (cycleFormExpected directedEdge n) hC hb (by linarith)
  simpa only [Fintype.sum_unique, show (default : Fin 1) = 0 by rfl,Fin.val_zero,
    pow_zero,div_one,Nat.cast_one,one_pow,mul_one,pow_one,b] using err

end Sub.S11040
