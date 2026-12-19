import Mathlib
import Audit.A4765
import Audit.A4765s40

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7531

open Audit.A4765

theorem touching_order {L : Type} [CompleteLattice L] {a b : ℕ → L} {n : ℕ}
    (h : ∀ i < n, a i ≤ b i) (eq : ∀ i, i+1 < n → b i = a (i+1)) :
    ∀ i j : ℕ, i < j → j < n → b i ≤ a j := by
  intro i j lt hj
  induction j with
  | zero => omega
  | succ j ih =>
    rw [← eq j hj]
    rcases (show i ≤ j by omega).eq_or_lt with he|hl
    · subst j; exact le_rfl
    · exact (ih hl (by omega)).trans (h j (by omega))

theorem two_intervals (h : Audit.A4765.claim_40) {L : Type} [CompleteLattice L]
    (u x : L) : u ≤ x ∨ x ≤ u := by
  by_cases hu : u = ⊥
  · exact Or.inl (hu.le.trans bot_le)
  by_cases ht : u = ⊤
  · exact Or.inr (le_top.trans ht.ge)
  let P : Bands L := {
    n := 1
    a := fun i => if i = 0 then ⊥ else u
    b := fun i => if i = 0 then u else ⊤
    R := fun _ _ _ => ⊥
    f := fun _ => id
    U := fun _ _ => ⊥ }
  have strict : ∀ i ≤ P.n, P.a i < P.b i := by
    intro i hi
    change i ≤ 1 at hi
    interval_cases i
    · exact bot_lt_iff_ne_bot.mpr hu
    · exact lt_top_iff_ne_top.mpr ht
  have touch : P.touching := by
    refine ⟨rfl,rfl,?_⟩
    intro i hi
    change i < 1 at hi
    have : i = 0 := by omega
    subst i
    rfl
  obtain ⟨i,hi,lo,up⟩ := (h L P strict touch).1 x
  change i ≤ 1 at hi
  interval_cases i
  · exact Or.inr up
  · exact Or.inl lo

theorem solution : Audit.A4765.claim_40 ↔ Audit.A4765s40.claim_1 := by
  constructor
  · intro h L inst n hn a b hb ha0 htop eq
    have chain := touching_order hb eq
    have cover : ∀ x : L, ∃ i < n, x ∈ Set.Icc (a i) (b i) := by
      intro x
      have ex : ∃ j : ℕ, j < n ∧ x ≤ b j :=
        ⟨n-1, by omega, htop.symm ▸ le_top⟩
      classical
      let i := Nat.find ex
      have hi : i < n ∧ x ≤ b i := Nat.find_spec ex
      refine ⟨i,hi.1,?_,hi.2⟩
      by_cases hz : i = 0
      · rw [hz,ha0]; exact bot_le
      have he : b (i-1) = a i := by
        rw [eq (i-1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ i)]
      rw [← he]
      apply (two_intervals h (b (i-1)) x).resolve_right
      intro hx
      have : i ≤ i-1 := Nat.find_min' ex ⟨by omega,hx⟩
      omega
    refine ⟨cover, ?_, ?_⟩
    · intro i j hij hj
      rcases (chain i j hij hj).eq_or_lt with he|hl
      · exact Or.inr he
      · exact Or.inl (Set.disjoint_left.mpr fun x hx hy => hl.not_ge (hy.1.trans hx.2))
    · intro x y
      constructor
      · intro hxy
        obtain ⟨i,hi,xi⟩ := cover x
        obtain ⟨j,hj,yj⟩ := cover y
        rcases lt_or_ge i j with lt|ge
        · exact Or.inr ⟨i,j,lt,hj,xi.2,yj.1⟩
        · have hy : y ≤ b i := by
            rcases ge.eq_or_lt with he|lt
            · subst j;exact yj.2
            · exact yj.2.trans ((chain j i lt hi).trans (hb i hi))
          exact Or.inl ⟨i,hi,xi,⟨xi.1.trans hxy,hy⟩,hxy⟩
      · rintro (⟨_,_,_,_,h⟩|⟨i,j,lt,hj,hx,hy⟩)
        · exact h
        · exact hx.trans ((chain i j lt hj).trans hy)
  · intro h L inst P positive touch
    have hb : ∀ i < P.n+1, P.a i ≤ P.b i := fun i hi => (positive i (by omega)).le
    have eq : ∀ i, i+1 < P.n+1 → P.b i = P.a (i+1) := fun i hi => touch.2.2 i (by omega)
    have cov := (h L (P.n+1) (by omega) P.a P.b hb touch.1 touch.2.1 eq).1
    refine ⟨?_, ?_⟩
    · intro x
      obtain ⟨i,hi,hi'⟩ := cov x
      exact ⟨i,by omega,hi'⟩
    · intro i _ j hj lt x hx y hy
      exact hx.2.trans ((touching_order hb eq i j lt (by omega)).trans hy.1)

end Sub.S7531
