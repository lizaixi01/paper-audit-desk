import Mathlib
import Audit.A3613
import Audit.A3613s24

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3613s24

open Audit.A3613 Audit.A3613s24
open scoped Classical
open Finset

private theorem counts {V W : Type} [Fintype V] [DecidableEq W]
    (e : V ≃ W) (c : V → Bool) (x : V → Bool) (s : Finset W)
    (hs : ∀ v, e v ∈ s ↔ x v = true) (b : Bool) (p : W → Prop)
    [DecidablePred p] (hc : ∀ v, p (e v) ↔ c v = b) :
    (s.filter p).card = sideSize c x b := by
  have he : s.filter p = (univ.filter (fun v => c v = b ∧ x v = true)).image e := by
    ext w
    obtain ⟨v,rfl⟩ := e.surjective w
    simp [hs, hc, and_comm]
  rw [he, card_image_of_injective _ e.injective, sideSize]
  have h₀ := (sum_boole (R := ℕ) (fun v => c v = b ∧ x v = true) (univ : Finset V)).symm
  rw [Nat.cast_id] at h₀
  rw [h₀]
  apply sum_congr rfl
  intro v _
  by_cases h : c v = b <;> cases hx : x v <;> simp [h,hx]

private theorem positive {V W : Type} [Fintype V] [DecidableEq W]
    (G : SimpleGraph V) (c : V → Bool) (A : W → W → Prop) (p q : W → Prop)
    [DecidablePred p] [DecidablePred q]
    (e : V ≃ W)
    (ha : ∀ u v, G.Adj u v ↔ A (e u) (e v))
    (hp : ∀ v, p (e v) ↔ c v = false) (hq : ∀ v, q (e v) ↔ c v = true) :
    0 < bicoeff G c 3 3 ↔ ∃ s : Finset W, IsIndependent A s ∧
      (s.filter p).card = 3 ∧ (s.filter q).card = 3 := by
  have ind (x : V → Bool) (s : Finset W) (hs : ∀ v, e v ∈ s ↔ x v = true) :
      Stable G x ↔ IsIndependent A s := by
    constructor
    · intro h a ha' b hb _ hab
      obtain ⟨u,rfl⟩ := e.surjective a
      obtain ⟨v,rfl⟩ := e.surjective b
      exact h u v ((ha u v).mpr hab) ((hs u).mp ha') ((hs v).mp hb)
    · intro h u v huv hu hv
      exact h (e u) ((hs u).mpr hu) (e v) ((hs v).mpr hv)
        (e.injective.ne huv.ne) ((ha u v).mp huv)
  rw [bicoeff, card_pos]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨_,hx⟩ := mem_filter.mp hx
    let s := (univ.filter fun v => x v = true).image e
    have hs (v : V) : e v ∈ s ↔ x v = true := by simp [s]
    exact ⟨s, (ind x s hs).mp hx.1, (counts e c x s hs false p hp).trans hx.2.1,
      (counts e c x s hs true q hq).trans hx.2.2⟩
  · rintro ⟨s,hi,hp',hq'⟩
    let x (v : V) := decide (e v ∈ s)
    have hs (v : V) : e v ∈ s ↔ x v = true := by simp [x]
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, (ind x s hs).mpr hi,
      (counts e c x s hs false p hp).symm.trans hp',
      (counts e c x s hs true q hq).symm.trans hq'⟩⟩

private def coords (n : ℕ) : Fin n ⊕ Fin n ≃ Fin n × Fin 2 where
  toFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  invFun p := if p.2 = 0 then .inl p.1 else .inr p.1
  left_inv u := by cases u <;> simp
  right_inv := by rintro ⟨i,j⟩; fin_cases j <;> rfl

private def tG := copies 2 (cover tri)
private def tC := copySide 2 (lr (Fin 3) (Fin 3))
private def uG := copies 3 (completeB 2)
private def uC := copySide 3 (lr (Fin 2) (Fin 2))

private theorem transfer : Audit.A3613s24.claim_1 ↔
    0 < bicoeff tG tC 3 3 ∧ bicoeff uG uC 3 3 = 0 := by
  unfold Audit.A3613s24.claim_1
  apply and_congr
  · symm
    refine positive _ _ _ _ _
      (Equiv.prodCongr (Equiv.refl (Fin 2)) (coords 3)) ?_ ?_ ?_
    · rintro ⟨i,a⟩ ⟨j,b⟩
      cases a <;> cases b <;>
        simp [tG, copies, cover, crossG, tri, AdjCopies, AdjDoubleK3, AdjK3, coords, ne_comm]
    · rintro ⟨i,a⟩; cases a <;> simp [tC, copySide, lr, coords]
    · rintro ⟨i,a⟩; cases a <;> simp [tC, copySide, lr, coords]
  · rw [show ∀ n : ℕ, n = 0 ↔ ¬ 0 < n from fun _ => by omega]
    apply not_congr
    symm
    refine positive _ _ _ _ _
      (Equiv.prodCongr (Equiv.refl (Fin 3)) ((coords 2).trans (Equiv.prodComm _ _))) ?_ ?_ ?_
    · rintro ⟨i,a⟩ ⟨j,b⟩
      cases a <;> cases b <;>
        simp [uG, copies, completeB, crossG, AdjCopies, AdjK22, coords]
    · rintro ⟨i,a⟩; cases a <;> simp [uC, copySide, lr, coords]
    · rintro ⟨i,a⟩; cases a <;> simp [uC, copySide, lr, coords]

private abbrev Half := Fin 3 ⊕ Fin 3
private abbrev Choice := Fin 2 × Half → Bool

private def size (y : Half → Bool) (b : Bool) : ℕ :=
  if b then ∑ j : Fin 3, (y (.inr j)).toNat else ∑ j : Fin 3, (y (.inl j)).toNat

private def column (x : Choice) (i : Fin 2) := fun v : Half => x (i,v)

private theorem splitSizes (x : Choice) (b : Bool) :
    sideSize tC x b = size (column x 0) b + size (column x 1) b := by
  unfold sideSize
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_sum_type, Fintype.sum_sum_type]
  cases b <;> simp [size, column, tC, copySide, lr]

private def allowed (y : Half → Bool) :=
  ∀ i j : Fin 3, i ≠ j → y (.inl i) = true → y (.inr j) = true → False

private theorem splitAdj (x : Choice) :
    Stable tG x ↔ ∀ i, allowed (column x i) := by
  constructor
  · intro h i j k hjk
    exact h (i,.inl j) (i,.inr k) ⟨rfl,by simpa [cover, crossG, tri] using hjk⟩
  · rintro hall ⟨i,a⟩ ⟨j,b⟩ ⟨hij,h⟩ ha hb
    change i = j at hij
    subst j
    cases a with
    | inl a =>
      cases b with
      | inl b => exact h
      | inr b => exact hall i a b (by simpa [cover,crossG,tri] using h) ha hb
    | inr a =>
      cases b with
      | inl b => exact hall i b a (by simpa [cover,crossG,tri] using h) hb ha
      | inr b => exact h

private def full (b : Bool) : Half → Bool := Sum.elim (fun _ => b) (fun _ => !b)
private theorem localChoice (y : Half → Bool) (h : allowed y) :
    (y = full true ∧ size y false = 3 ∧ size y true = 0) ∨
    (y = full false ∧ size y false = 0 ∧ size y true = 3) ∨
    size y false + size y true < 3 := by
  unfold allowed at h
  revert h y
  decide

private noncomputable def validChoices : Finset Choice :=
  univ.filter fun x => Stable tG x ∧ sideSize tC x false = 3 ∧ sideSize tC x true = 3

private theorem alt (x : Choice) :
    x ∈ validChoices ↔
    (∀ i, allowed (column x i)) ∧
    size (column x 0) false + size (column x 1) false = 3 ∧
    size (column x 0) true + size (column x 1) true = 3 := by
  simp only [validChoices, mem_filter, mem_univ, true_and, splitAdj, splitSizes]

private theorem patternOf (x : Choice) (hx : x ∈ validChoices) :
    ∃ b : Bool, column x 0 = full b ∧ column x 1 = full (!b) := by
  obtain ⟨h,l,r⟩ := (alt x).mp hx
  rcases localChoice _ (h 0) with ⟨a,_,_⟩ | ⟨a,_,_⟩ | a <;>
    rcases localChoice _ (h 1) with ⟨b,_,_⟩ | ⟨b,_,_⟩ | b <;>
      first | exact ⟨true,a,b⟩ | exact ⟨false,a,b⟩ | omega

private theorem forced (x y : Choice) (u : column x 0 = column y 0)
    (v : column x 1 = column y 1) : x = y := by
  funext ⟨i,a⟩
  fin_cases i
  · exact congrFun u a
  · exact congrFun v a

private theorem two (hx : 0 < bicoeff tG tC 3 3) :
    bicoeff tG tC 3 3 = 2 := by
  have e : bicoeff tG tC 3 3 = validChoices.card := by
    unfold bicoeff validChoices
    apply congrArg Finset.card
    ext x
    simp only [mem_filter, mem_univ, true_and]
  rw [e] at hx ⊢
  obtain ⟨x,hx⟩ := card_pos.mp hx
  obtain ⟨b,u,v⟩ := patternOf x hx
  let y : Choice := fun p => x (1-p.1,p.2)
  have p : column y 0 = column x 1 := rfl
  have q : column y 1 = column x 0 := rfl
  have hxy : x ≠ y := by
    intro h
    have hb : full b = full (!b) := u.symm.trans
      ((congrArg (fun z => column z 0) h).trans (p.trans v))
    have e := congrFun hb (.inl 0)
    change b = !b at e
    cases b <;> contradiction
  have hy : y ∈ validChoices := by
    obtain ⟨hs,hl,hr⟩ := (alt x).mp hx
    rw [alt,p,q]
    exact ⟨fun i => hs (1-i), (Nat.add_comm _ _).trans hl, (Nat.add_comm _ _).trans hr⟩
  apply card_eq_two.mpr
  refine ⟨x,y,hxy,?_⟩
  ext z
  rw [mem_insert, mem_singleton]
  constructor
  · intro hz
    obtain ⟨c,a,d⟩ := patternOf z hz
    by_cases eq : c = b
    · subst c
      exact Or.inl (forced z x (a.trans u.symm) (d.trans v.symm))
    · have ne : c = !b := by cases c <;> cases b <;> first | rfl | contradiction
      subst c
      rw [Bool.not_not] at d
      exact Or.inr (forced z y (a.trans (p.trans v).symm) (d.trans (q.trans u).symm))
  · rintro (rfl|rfl)
    · exact hx
    · exact hy

private theorem regular : Reg (cover tri) 2 := by
  intro v
  unfold deg
  rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
  cases v with
  | inl v => fin_cases v <;> norm_num [cover,crossG,tri]
  | inr v => fin_cases v <;> norm_num [cover,crossG,tri]

private theorem sides : Bip (cover tri) (lr _ _) := by
  intro u v
  cases u <;> cases v <;> simp [cover,crossG,lr]

theorem solution : Audit.A3613.claim_24 ↔ Audit.A3613s24.claim_1 := by
  rw [transfer]
  constructor
  · intro h
    have u : bicoeff tG tC 3 3 = 2 := h.2.2.1
    exact ⟨by omega, h.2.2.2.1⟩
  · rintro ⟨h,k⟩
    refine ⟨regular, sides, two h, k, ?_⟩
    intro u
    have bound := u _ (cover tri) _ sides 2 (by decide) regular 3 3
    rw [show Fintype.card (Fin 3 ⊕ Fin 3) / 2 = 3 by decide] at bound
    change bicoeff tG tC 3 3 ≤ bicoeff uG uC 3 3 at bound
    exact h.not_ge (bound.trans (le_of_eq k))

end Sub.S3613s24
