import Audit.A9839
import Audit.A9839s1
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10004

open Finset Audit.A9839 Audit.A9839s1
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

noncomputable def indexing (u : W ≃ V) : (V → Bool) ≃ Finset W where
  toFun a := univ.filter (fun x => a (u x) = true)
  invFun s := fun x => decide (u.symm x ∈ s)
  left_inv a := by
    funext v
    simp
  right_inv s := by
    ext x
    simp

theorem selected (u : W ≃ V) (a : V → Bool) (x : W) :
    x ∈ indexing u a ↔ a (u x) = true := by
  simp [indexing]

theorem weightNumber (u : W ≃ V) (a : V → Bool) : Audit.A9839.wtN a = (indexing u a).card := by
  unfold Audit.A9839.wtN
  rw [← Equiv.sum_comp u (fun v => (a v).toNat)]
  change _ = (univ.filter (fun x => a (u x) = true)).card
  have eq : (univ.filter fun x => a (u x) = true).card =
      ∑ x : W, if a (u x) = true then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [eq]
  apply Finset.sum_congr rfl
  intro i _
  cases a (u i) <;> rfl

theorem stablePair (G : SimpleGraph V) (e : W → W → Bool) (u : W ≃ V)
    (he : ∀ i j, e i j = true ↔ G.Adj (u i) (u j)) (a : V → Bool) :
    Audit.A9839.Stable G a ↔ Audit.A9839s1.stable e (indexing u a) := by
  constructor
  · intro h x hx y hy
    exact Bool.eq_false_iff.mpr fun ht =>
      h _ _ ((he _ _).mp ht) ((selected u a x).mp hx) ((selected u a y).mp hy)
  · intro h i j hij hi hj
    obtain ⟨x,rfl⟩ := u.surjective i
    obtain ⟨y,rfl⟩ := u.surjective j
    have hz := h x ((selected u a x).mpr hi) y ((selected u a y).mpr hj)
    exact Bool.eq_false_iff.mp hz ((he _ _).mpr hij)

theorem polyWeight (G : SimpleGraph V) (e : W → W → Bool) (u : W ≃ V)
    (he : ∀ i j, e i j = true ↔ G.Adj (u i) (u j)) (x : ℝ) :
    Audit.A9839.poly G x = Audit.A9839s1.weight e x := by
  unfold Audit.A9839.poly Audit.A9839s1.weight Audit.A9839s1.setsOf
  rw [Finset.sum_filter,Finset.powerset_univ]
  refine Fintype.sum_equiv (indexing u) _ _ fun a => ?_
  rw [weightNumber u a]
  simp only [stablePair G e u he a]

theorem degTransport (G : SimpleGraph V) (e : W → W → Bool) (u : W ≃ V)
    (he : ∀ i j, e i j = true ↔ G.Adj (u i) (u j)) (i : W) :
    Audit.A9839.deg G (u i) = (univ.filter fun j => e i j = true).card := by
  unfold Audit.A9839.deg
  rw [← Equiv.sum_comp u (fun v => if G.Adj (u i) v then (1 : ℕ) else 0)]
  have eq : (univ.filter fun j => e i j = true).card =
      ∑ j : W, if e i j = true then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [eq]
  simp only [he]

theorem edgeless (G : SimpleGraph V) (h : Audit.A9839.Reg G 0) (x : ℝ) :
    Audit.A9839.poly G x = (1+x)^Fintype.card V := by
  let e := fun i j : V => decide (G.Adj i j)
  have he (i j : V) : e i j = true ↔ G.Adj ((Equiv.refl V) i) ((Equiv.refl V) j) :=
    decide_eq_true_iff
  have hz (i j : V) : e i j = false := by
    apply Bool.eq_false_iff.mpr
    intro ha
    have hp : 0 < (univ.filter fun v => e i v = true).card :=
      Finset.card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    rw [← degTransport G e (Equiv.refl V) he i, h] at hp
    exact (lt_irrefl _ hp)
  rw [polyWeight G e (Equiv.refl V) he]
  have all : Audit.A9839s1.setsOf e = (univ : Finset V).powerset := by
    apply Finset.filter_true_of_mem
    exact fun _ _ i _ j _ => hz i j
  unfold Audit.A9839s1.weight
  rw [all]
  simpa using (Finset.prod_one_add (f := fun _ : V => x) univ).symm

theorem solution : Audit.A9839.claim_1 ↔ Audit.A9839s1.claim_1 := by
  constructor
  · rintro h N d hd e hl hs hr ⟨c,hc⟩ x hx
    let G : SimpleGraph (Fin N) :=
      { Adj := fun i j => e i j = true
        symm := ⟨fun i j hij => (hs j i).trans hij⟩
        loopless := ⟨fun i hij => Bool.eq_false_iff.mp (hl i) hij⟩ }
    have he (i j : Fin N) : e i j = true ↔ G.Adj i j := Iff.rfl
    have hg : Audit.A9839.Reg G d := fun i => (degTransport G e (Equiv.refl _) he i).trans (hr i)
    have hb := (h _ G ⟨c,hc⟩ d hg x hx).2 hd
    rw [polyWeight G e (Equiv.refl _) he,Fintype.card_fin] at hb
    exact hb
  · rintro h V fv G ⟨c,hc⟩ d hd z hz
    constructor
    · rintro rfl
      exact edgeless G hd z
    intro hpos
    let u := (Fintype.equivFin V).symm
    let e := fun i j => decide (G.Adj (u i) (u j))
    have he (i j) : e i j = true ↔ G.Adj (u i) (u j) := decide_eq_true_iff
    rw [polyWeight G e u he]
    refine h _ d hpos e ?_ ?_ ?_ ⟨c ∘ u,fun i j hij => hc _ _ ((he i j).mp hij)⟩ z hz
    · exact fun i => Bool.eq_false_iff.mpr (fun hh => G.loopless.irrefl _ ((he i i).mp hh))
    · intro i j
      simp [e,G.adj_comm]
    · exact fun i => (degTransport G e u he i).symm.trans (hd _)

end Sub.S10004
