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
namespace Sub.S11041

/- Scope: arXiv cs/0405020v1, Section 14, item 3 on p.109 and pp.110-112.
This concerns the stated quantifier over labelled subgraphs that can occur in
the perfect matching model I (degree three, even n). The witness is a single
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

private def unitSegment : GeneralTaggedGraph (Fin 3 ⊕ Fin 3) (Fin 2) (Fin 2) where
  source := id
  opposite := Fin.rev
  opposite_involutive := Fin.rev_involutive
  label _ := Sum.inl 0

private theorem segment_edges :
    Nat.card (Quotient unitSegment.toPairedGraph.edgePairSetoid) ≤ 1 := by
  let q := Quotient.mk unitSegment.toPairedGraph.edgePairSetoid
  have e : Function.Surjective (fun _ : Fin 1 => q 0) := by
    intro x
    obtain ⟨i,rfl⟩ := Quotient.mk_surjective x
    refine ⟨0,Quotient.sound ?_⟩
    change i = 0 ∨ i = Fin.rev (0 : Fin 2)
    fin_cases i <;> decide
  simpa using Nat.card_le_card_of_surjective _ e

private def segmentMap (p : Fin 3 → Equiv.Perm (Fin n))
    (hp : ∀ j, Function.Involutive (p j)) (x : Fin n) (hx : p 0 x ≠ x) :
    GeneralInclusion unitSegment (matchTaggedGraph p hp) where
  vertices := twoVerts (p 0) x hx
  arcs := ⟨fun e => (0,twoVerts (p 0) x hx e),fun i j h =>
    (twoVerts (p 0) x hx).injective (congrArg Prod.snd h)⟩
  source_comm _ := rfl
  opposite_comm e := by
    change ((0:Fin 3),twoVerts (p 0) x hx (Fin.rev e)) = (0,p 0 (twoVerts (p 0) x hx e))
    fin_cases e
    · rfl
    · change ((0:Fin 3),x) = (0,p 0 (p 0 x))
      rw [hp 0 x]
  label_comm e := by
    change Sum.inl 0 = (if p 0 (twoVerts (p 0) x hx e) = twoVerts (p 0) x hx e then
      Sum.inr (0:Fin 3) else Sum.inl (0:Fin 3))
    refine (ite_eq_right ?_).symm
    fin_cases e
    · exact hx
    · change p 0 (p 0 x) ≠ p 0 x
      rw [hp 0 x];exact hx.symm

private theorem segments (p : Fin 3 → Equiv.Perm (Fin n))
    (hp : ∀ j, Function.Involutive (p j))
    (hs : ∀ x y, p 0 x = x → p 0 y = y → x = y) :
    (n:ℝ)-1 ≤ (Nat.card (GeneralInclusion unitSegment (matchTaggedGraph p hp)) : ℝ) := by
  let I := GeneralInclusion unitSegment (matchTaggedGraph p hp)
  let _ : Finite I := Finite.of_injective (fun g : I => (g.vertices,g.arcs))
    (by rintro ⟨u,v,_,_,_⟩ ⟨u',v',_,_,_⟩ e; simp only [Prod.mk.injEq] at e
        obtain ⟨rfl,rfl⟩ := e; rfl)
  let U := univ.filter fun x => p 0 x = x
  have cu : U.card ≤ 1 := card_le_one.mpr (fun x hx y hy =>
    hs x y (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  let W := univ.filter fun x => ¬p 0 x = x
  have wt : U.card + W.card = n := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_filter_add_card_filter_not (s:=(univ : Finset (Fin n))) (fun x => p 0 x = x))
  let f := fun w : W => segmentMap p hp w.val (mem_filter.mp w.property).2
  have fg : Function.Injective f := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : I => z.vertices 0) h)
  have c : W.card ≤ Nat.card I := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective f fg
  have nt : n ≤ Nat.card I + 1 := by omega
  exact sub_le_iff_le_add.mpr (by exact_mod_cast nt)

private theorem reverse_matching (near : Bool) (hn : if near then Odd n else Even n) :
    if near then ∃! x : Fin n, Fin.rev x = x else ∀ x : Fin n, Fin.rev x ≠ x := by
  split at hn <;> rename_i h
  · rw [ite_eq_left h]
    obtain ⟨k,hk⟩ := hn
    refine ⟨⟨k,by omega⟩,?_,?_⟩
    · apply Fin.ext
      rw [Fin.val_rev]
      simp only
      omega
    · intro y e
      have h1 := congrArg Fin.val e
      rw [Fin.val_rev] at h1
      exact Fin.ext (show y.val = k by omega)
  · rw [ite_eq_right h]
    obtain ⟨k,hk⟩ := hn
    intro y e
    have h1 := congrArg Fin.val e
    rw [Fin.val_rev] at h1
    omega

private theorem match_growth (near : Bool) (hn : if near then Odd n else Even n) :
    (n:ℝ)-1 ≤ matchingFormExpected unitSegment near n := by
  unfold matchingFormExpected
  apply mean_lower
  · refine ⟨fun _ => Fin.revPerm,mem_filter.mpr ⟨mem_univ _,fun _ => Fin.rev_involutive,?_⟩⟩
    have q := reverse_matching near hn
    cases near <;> exact fun _ => q
  · intro p hp
    obtain ⟨h,q⟩ := (mem_filter.mp hp).2
    rw [dite_eq_left h]
    apply segments p h
    intro x y hx hy
    split at q
    · exact ExistsUnique.unique (q 0) hx hy
    · exact (q 0 x hx).elim

private theorem impossible (near : Bool) : ¬ section14MatchingExpansion near := by
  intro H
  obtain ⟨C,c,hC,hc,p,h⟩ := H 1 one_pos
  obtain ⟨P,_,hP⟩ := h 3 (by decide) unitSegment.toPairedGraph.order
  let b := MvPolynomial.eval (fun j => (generalFormMultiplicity unitSegment j : ℝ)) (P 0)
  obtain ⟨n,hn,he,hc',hb⟩ := scales c C b hc near
  have g := match_growth near he
  have pos : 0 < matchingFormExpected unitSegment near n := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have err := hP n 1 2 2 (by omega) one_pos (by omega)
    (by simpa using hc') he unitSegment rfl segment_edges pos
  apply contradict_linear n hn C b _ hC hb g
  simpa only [Fintype.sum_unique, show (default : Fin 1) = 0 by rfl,Fin.val_zero,
    pow_zero,div_one,Nat.cast_one,one_pow,mul_one,pow_one,b] using err

theorem solution : ¬ Audit.A9224.claim_92 := impossible false

end Sub.S11041
