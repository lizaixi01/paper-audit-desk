import Mathlib
import Audit.A3277
import Audit.A3277s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3277s5

open Audit.A3277
open scoped Classical
universe u v w z

private def paths {n : ℕ} (X : Type u) (A : Fin n → Type v) (f : ∀ i, X → A i) :=
  {x : Fin (n+1) → X // ∀ i : Fin n, f i (x i.castSucc) = f i (x i.succ)}

private theorem tailCondition {n : ℕ} (X : Type) (A : Fin (n+1) → Type)
    (f : ∀ i, X → A i) (x : Fin (n+1) → X) :
    x ∈ printedChainSet X A f ↔
      ∀ i : Fin n, f i.succ (x i.castSucc) = f i.succ (x i.succ) := by
  constructor
  · rintro ⟨v,rfl⟩ i
    exact v.property i.succ
  · intro h
    let y : Fin (n+2) → X := Fin.cons (x 0) x
    have hy : ∀ i : Fin (n+1), f i (y i.castSucc) = f i (y i.succ) := by
      intro i
      cases i using Fin.cases with
      | zero => simp [y]
      | succ j =>
        change f j.succ (y (j.castSucc.succ)) = f j.succ (y j.succ.succ)
        simpa only [y,Fin.cons_succ] using h j
    refine ⟨⟨y,hy⟩,?_⟩
    funext i
    change y i.succ = x i
    simp [y]

private theorem tailCount {n : ℕ} (X : Type) (A : Fin (n+1) → Type)
    (f : ∀ i, X → A i) :
    printedChainCount X A f = Nat.card (paths X (fun i : Fin n => A i.succ)
      (fun i => f i.succ)) := by
  unfold printedChainCount paths
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (tailCondition X A f))

private def valid {n : ℕ} (X : Type u) (A : Fin n → Type v) (f : ∀ i, X → A i) : Prop :=
  (Nat.card X) ^ (n+1) ≤ Nat.card (paths X A f) * ∏ i, Nat.card (A i)

private theorem lower {n : ℕ} {X : Type u} {A : Fin n → Type v}
    {Y : Type w} {B : Fin n → Type z} (e : Y ≃ X) (d : ∀ i, B i ≃ A i)
    (f : ∀ i, X → A i) :
    valid Y B (fun i y => (d i).symm (f i (e y))) ↔ valid X A f := by
  have hc : Nat.card (paths Y B (fun i y => (d i).symm (f i (e y)))) =
      Nat.card (paths X A f) := by
    unfold paths
    apply Nat.card_congr
    refine Equiv.subtypeEquiv ((Equiv.refl _).arrowCongr e) ?_
    intro y
    exact forall_congr' fun i => (d i).symm.injective.eq_iff
  have hp : (∏ i, Nat.card (B i)) = ∏ i, Nat.card (A i) :=
    Finset.prod_congr rfl fun i _ => Nat.card_congr (d i)
  unfold valid
  rw [Nat.card_congr e, hc, hp]

private theorem standard (h : Audit.A3277.claim_5) {n : ℕ} (X : Type)
    (A : Fin n → Type) [Finite X] [∀ i, Finite (A i)] (f : ∀ i, X → A i) :
    valid X A f := by
  rcases isEmpty_or_nonempty X with he | hx
  · simp [valid, Nat.card_of_isEmpty]
  let B : Fin (n+1) → Type := Fin.cons Unit A
  let g : ∀ i, X → B i := Fin.cons (α := fun i => X → B i) (fun _ => ()) f
  letI (i : Fin (n+1)) : Finite (B i) := by
    cases i using Fin.cases with
    | zero => exact inferInstanceAs (Finite Unit)
    | succ j => exact inferInstanceAs (Finite (A j))
  have hp : ∀ i, 0 < Nat.card (A i) := by
    intro i
    letI : Nonempty (A i) := hx.map (f i)
    exact Nat.card_pos
  have H := h n X B g hp
  rw [tailCount] at H
  have ht : 0 < ∏ i, (Nat.card (A i) : ℚ) :=
    Finset.prod_pos (fun i _ => by exact_mod_cast hp i)
  have hh := (div_le_iff₀ ht).mp H
  change (Nat.card X : ℚ) ^ (n+1) ≤
      (Nat.card (paths X A f) : ℚ) * ∏ i, (Nat.card (A i) : ℚ) at hh
  unfold valid
  exact_mod_cast hh

private theorem forward (h : Audit.A3277.claim_5) : Audit.A3277s5.claim_1.{u,v} := by
  intro n X _ A _ f
  let e := (equivShrink.{0} X).symm
  let d := fun i => (equivShrink.{0} (A i)).symm
  have H := (lower e d f).mp (standard h _ _ _)
  unfold valid at H
  simp only [Nat.card_eq_fintype_card] at H
  exact H

private theorem fromSecond (h : Audit.A3277s5.claim_1.{u,v}) {n : ℕ}
    (X : Type u) (A : Fin n → Type v) [Finite X] [∀ i, Finite (A i)]
    (f : ∀ i, X → A i) : valid X A f := by
  letI : Fintype X := Fintype.ofFinite _
  letI : ∀ i, Fintype (A i) := fun i => Fintype.ofFinite _
  unfold valid
  simp only [Nat.card_eq_fintype_card]
  exact h n _ _ f

private theorem backward (h : Audit.A3277s5.claim_1.{u,v}) : Audit.A3277.claim_5 := by
  intro n X A _ _ f hp
  let B := fun i : Fin n => A i.succ
  let g : ∀ i, X → B i := fun i => f i.succ
  let d := fun i => Equiv.ulift.{v} (α := B i)
  let e := Equiv.ulift.{u} (α := X)
  have H := (lower e d g).mp (fromSecond h _ _ _)
  rw [tailCount]
  have ht : 0 < ∏ i : Fin n, (Nat.card (A i.succ) : ℚ) :=
    Finset.prod_pos (fun i _ => by exact_mod_cast hp i)
  apply (div_le_iff₀ ht).mpr
  unfold valid at H
  exact_mod_cast H

theorem solution : Audit.A3277.claim_5 ↔ Audit.A3277s5.claim_1 := ⟨forward,backward⟩

end Sub.S3277s5
