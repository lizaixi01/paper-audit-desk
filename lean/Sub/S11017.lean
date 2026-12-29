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
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11017

/- Scope: arXiv cs/0405020v1, p. 31. This concerns ONLY the explicit
edge-deletion condition printed in Definition 3.12 and formalised in claim_25.
The third edge below joins two core vertices. It is not a branch attached
at one vertex as in Fig. 1 and on p. 32, nor a relative universal cover.
Thus this gives no counterexample to the intended tree-extension theorem
or to its continuation in real d. -/
-- Preserve the first polynomial declaration required by the registered imports.
open Audit.A9224.Friedman0405020PolynomialReadback (coefficientNorm)
open Audit.A9224 Audit.A9224.Friedman0405020TangleReadback
  Audit.A9224.Friedman0405020LateReadback
open scoped ENNReal Matrix

private def two : PairedGraph (Fin 2) (Fin 4) where
  source := ![0,1,0,1]
  opposite := ![1,0,3,2]
  opposite_involutive := by intro e; fin_cases e <;> rfl

private def revV : Fin 2 → Fin 2 := ![1,0]

private def three : PairedGraph (Fin 2) (Fin 2 × Fin 3) where
  source := Prod.fst
  opposite e := (revV e.1,e.2)
  opposite_involutive := by rintro ⟨x,i⟩; fin_cases x <;> rfl

private def into3 : Fin 4 ↪ (Fin 2 × Fin 3) :=
  ⟨![(0,0),(1,0),(0,1),(1,1)], by
    intro i j; fin_cases i <;> fin_cases j <;> decide⟩

private theorem twoCon : two.connected := by
  refine ⟨0,fun v => ?_⟩
  fin_cases v
  · exact .refl
  · exact .single ⟨0,rfl,rfl⟩

private theorem boundDeg (x : Fin 2) : (outgoing two x).card ≤ 3 := by
  classical
  have h : outgoing two x ⊆ (if x = 0 then ({0,2} : Finset (Fin 4)) else {1,3}) := by
    intro i hi
    simp only [outgoing,Finset.mem_filter,Finset.mem_univ,true_and] at hi
    subst x
    fin_cases i <;> decide
  apply (Finset.card_le_card h).trans
  split <;> decide

private theorem tripleReg : undirectedRegular three 3 := by
  intro v
  let iso : {e : Fin 2 × Fin 3 // three.source e = v} ≃ Fin 3 :=
    ⟨fun i => i.1.2, fun j => ⟨(v,j),rfl⟩, by
      rintro ⟨⟨w,j⟩,h⟩
      change w = v at h
      subst w
      rfl, by intro; rfl⟩
  exact ⟨inferInstance, (Nat.card_congr iso).trans (Nat.card_fin _)⟩

private theorem lastOnly (e : Fin 2 × Fin 3) (h : e ∉ Set.range into3) : e.2 = 2 := by
  rcases e with ⟨x,i⟩
  fin_cases x <;> fin_cases i
  · exact (h ⟨0,rfl⟩).elim
  · exact (h ⟨2,rfl⟩).elim
  · rfl
  · exact (h ⟨1,rfl⟩).elim
  · exact (h ⟨3,rfl⟩).elim
  · rfl

private theorem completeByEdge : isTreeCompletion 3 two three := by
  refine ⟨⟨0,fun v => ?_⟩,tripleReg,Function.Embedding.refl _,into3,?_,?_,?_⟩
  · fin_cases v
    · exact .refl
    · exact .single ⟨(0,0),rfl,rfl⟩
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
  · intro v es h
    rcases h with ⟨hne,hw,hr,_⟩
    rcases es with _|⟨a,_|⟨b,es⟩⟩
    · exact hne rfl
    · rw [DirectedVLG.isWalk,DirectedVLG.isWalk] at hw
      have eq : revV a.val.1 = a.val.1 := hw.2.trans hw.1
      have no : ∀ i : Fin 2, revV i ≠ i := by decide
      exact no _ eq
    · have ab := (List.isChain_cons_cons.mp hr).1
      apply ab.2
      apply Subtype.ext
      exact Prod.ext ab.1 ((lastOnly _ a.property.1).trans (lastOnly _ b.property.1).symm)

private def mate : Fin 4 → Fin 4 := ![3,2,1,0]

private theorem stepTwo (f : Fin 4 → ℂ) (i : Fin 4) :
    (two.nonbacktracking *ᵥ f) i = f (mate i) := by
  have row (j : Fin 4) :
      two.nonbacktracking i j = if j = mate i then 1 else 0 := by
    unfold PairedGraph.nonbacktracking
    have hh : (two.target i = two.source j ∧ two.opposite i ≠ j) ↔ j = mate i := by
      fin_cases i <;> fin_cases j <;> decide
    simp only [hh]
  simp [Matrix.mulVec, dotProduct, row]

private theorem smallRho : two.irredRadius ≤ Real.sqrt (3-1) := by
  apply csSup_le
  · exact ⟨0,Set.mem_insert _ _⟩
  rintro r (rfl | ⟨z,f,hf,he,rfl⟩)
  · exact Real.sqrt_nonneg _
  obtain ⟨i,hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra! h
    exact hf (funext h)
  have step (j) : f (mate j) = z * f j := by
    rw [← stepTwo f j,he]; rfl
  have inv : mate (mate i) = i := by fin_cases i <;> rfl
  have hc : z^2 = 1 := by
    apply mul_right_cancel₀ hi
    rw [sq,mul_assoc,← step,← step,inv,one_mul]
  have h' := congrArg norm hc
  rw [norm_pow,norm_one] at h'
  have hn := Real.sq_sqrt (show (0:ℝ) ≤ 3-1 by norm_num)
  nlinarith [Real.sqrt_nonneg (3-1)]

private theorem nine :
    9 ≤ (graphAsVLG three).walkCount 0 0 2 := by
  let H := graphAsVLG three
  let go : Fin 3 × Fin 3 → {es : List (Fin 2 × Fin 3) //
      H.isWalk 0 es 0 ∧ (es.map H.length).sum = 2} :=
    fun p => ⟨[(0,p.1),(1,p.2)],⟨⟨rfl,rfl,rfl⟩,rfl⟩⟩
  have inj : Function.Injective go := by
    rintro ⟨i,j⟩ ⟨r,s⟩ e
    have t : ([(0,i),(1,j)] : List (Fin 2 × Fin 3)) = [(0,r),(1,s)] := congrArg Subtype.val e
    simpa using t
  have h := tsum_comp_le_tsum_of_injective inj (fun _ => (1 : ℝ≥0∞))
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at h
  refine le_trans ?_ h
  norm_num

theorem solution : ¬ Audit.A9224.claim_25 := by
  intro h
  have ⟨he,_⟩ := h.1 3 2 4 two (by decide) twoCon boundDeg _ _ three completeByEdge
  have eq := he.mpr smallRho
  let H := graphAsVLG three
  have hp : (9:ℝ≥0∞) ^ ((1:ℝ)/2) ≤ H.perron := by
    apply le_iSup_of_le (0:Fin 2)
    apply le_iSup_of_le (⟨2,by decide⟩:ℕ+)
    norm_num only [PNat.mk_coe,Nat.cast_ofNat]
    exact ENNReal.rpow_le_rpow nine (by norm_num)
  have nt : H.perron ≠ ∞ := by
    intro ht
    change H.perron.toReal = _ at eq
    rw [ht,ENNReal.toReal_top] at eq
    norm_num at eq
  have lower := ENNReal.toReal_mono nt hp
  rw [← ENNReal.toReal_rpow,← Real.sqrt_eq_rpow] at lower
  change _ ≤ (graphAsVLG three).perron.toReal at lower
  rw [eq] at lower
  norm_num at lower
  have hl := pow_le_pow_left₀ (Real.sqrt_nonneg _) lower 2
  rw [Real.sq_sqrt (by norm_num),mul_pow,Real.sq_sqrt (by norm_num)] at hl
  norm_num at hl

end Sub.S11017
