import Mathlib
import Audit.A7326

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8156

open Audit.A7326

-- K₂,₂ is a four-cycle.  The first coordinate specifies a bipartition class.
private abbrev Square := Bool × Bool

private def squareGraph : SimpleGraph Square :=
  SimpleGraph.fromRel fun u v => u.1 ≠ v.1

private lemma across {u v : Square} : squareGraph.Adj u v ↔ u.1 ≠ v.1 := by
  rw [squareGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact Ne.symm h
  · intro h
    exact ⟨fun he => h (congrArg Prod.fst he),Or.inl h⟩

private lemma separated {u v : Square} (huv : u ≠ v) (he : u.1 = v.1) :
    noWalkUpTo squareGraph u v 1 := by
  rintro L hL ⟨p,rfl⟩
  rcases Nat.eq_zero_or_pos p.length with h | h
  · exact huv (SimpleGraph.Walk.eq_of_length_eq_zero (p := p) h)
  · exact across.mp (SimpleGraph.Walk.adj_of_length_eq_one (p := p) (by omega)) he

private def threeColors (u : Square) : Fin 3 :=
  if u.1 then (if u.2 then 2 else 1) else 0

private def twoColors (u : Square) : Fin 2 := if u.1 then 1 else 0

-- Both colorings also use all the colors, as in the paper's definition.
private lemma uses_all :
    Function.Surjective threeColors ∧ Function.Surjective twoColors := by
  unfold Function.Surjective threeColors twoColors
  decide

private lemma three_suffice : HasPackingColoring squareGraph (packingSeq 1 1) 3 := by
  refine ⟨threeColors, ?_⟩
  intro i u v huv hu hv
  have hp : ∀ a b : Square, a ≠ b → threeColors a = threeColors b →
      a.1 = b.1 ∧ threeColors a = 0 := by decide
  obtain ⟨he,hz⟩ := hp u v huv (hu.trans hv.symm)
  rw [←hu,hz]
  exact separated huv he

private lemma two_suffice : HasPackingColoring squareGraph (packingSeq 1 3) 2 := by
  refine ⟨twoColors, ?_⟩
  intro i u v huv hu hv
  have hp : ∀ a b : Square, twoColors a = twoColors b → a.1 = b.1 := by decide
  have h : packingSeq 1 3 (i.val+1) = 1 := by fin_cases i <;> rfl
  rw [h]
  exact separated huv (hp u v (hu.trans hv.symm))

private lemma need_three (k : ℕ) (hk : k < 3) :
    ¬ HasPackingColoring squareGraph (packingSeq 1 1) k := by
  rintro ⟨c,h⟩
  have different (u v : Square) (e : u.1 ≠ v.1) : (c u).val ≠ (c v).val := by
    intro he
    have a := across.mpr e
    exact h (c v) u v a.ne (Fin.ext he) rfl 1 (by simp [packingSeq]) ⟨a.toWalk,rfl⟩
  have zero (b : Bool) : (c (b,false)).val = 0 := by
    let u : Square := (b,false)
    let v : Square := (b,true)
    let w : Square := (!b,false)
    have huw : u.1 ≠ w.1 := by cases b <;> decide
    have hvw : v.1 ≠ w.1 := by cases b <;> decide
    have h1 := different u w huw
    have h2 := different v w hvw
    have he : c v = c u := Fin.ext (by omega)
    change (c u).val = 0
    by_contra hn
    apply h (c u) u v (by simp [u,v]) rfl he 2
    · simp only [packingSeq,Nat.add_sub_cancel,Nat.div_one]
      omega
    · exact ⟨.cons (across.mpr huw) (across.mpr hvw).symm.toWalk,rfl⟩
  exact different (false,false) (true,false) (by decide) ((zero false).trans (zero true).symm)

theorem refute_claim_1 : ¬ Audit.A7326.claim_1 := by
  intro h
  have h3 : PackingChromaticEq squareGraph (packingSeq 1 1) 3 :=
    ⟨three_suffice,need_three⟩
  exact (h Square squareGraph 1 3 1 3 (by decide) (by decide) h3 le_rfl).2 2
    (by decide) two_suffice

end Sub.S8156
