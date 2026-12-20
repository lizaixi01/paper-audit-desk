import Mathlib
import Audit.A4765
import Audit.A4765s40

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4765s40

-- Revalidation of the structural proof in Sub.S7531 originally submitted by Cicardo4657.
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

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4765.claim_40 ↔ Audit.A4765s40.claim_1 := by
  constructor
  · intro h L _ n a b hab ha hb ht x i
    exact ⟨two_intervals h x (a i),two_intervals h x (b i)⟩
  · intro h L _ P positive touch
    have total (u x : L) : u ≤ x ∨ x ≤ u := by
      let a : Fin 2 → L := ![⊥,u]
      let b : Fin 2 → L := ![u,⊤]
      have hab : ∀ i, a i ≤ b i := by
        intro i
        fin_cases i
        · exact bot_le
        · exact le_top
      have ht : ∀ i : Fin 1, b i.castSucc = a i.succ := by
        intro i
        fin_cases i
        rfl
      exact (h L 1 a b hab rfl rfl ht x 0).2.symm
    have hb : ∀ i < P.n+1, P.a i ≤ P.b i := fun i hi => (positive i (by omega)).le
    have eq : ∀ i, i+1 < P.n+1 → P.b i = P.a (i+1) := fun i hi => touch.2.2 i (by omega)
    refine ⟨?_,?_⟩
    · intro x
      have ex : ∃ j : ℕ, j ≤ P.n ∧ x ≤ P.b j := ⟨P.n,le_rfl,touch.2.1.symm ▸ le_top⟩
      classical
      let i := Nat.find ex
      have hi := Nat.find_spec ex
      refine ⟨i,hi.1,?_,hi.2⟩
      by_cases hz : i=0
      · rw [hz,touch.1]
        exact bot_le
      have he : P.b (i-1) = P.a i := by
        rw [eq (i-1) (by omega),Nat.sub_add_cancel (by omega : 1 ≤ i)]
      rw [← he]
      apply (total (P.b (i-1)) x).resolve_right
      intro hx
      have hh := Nat.find_min' ex ⟨by omega,hx⟩
      omega
    · intro i _ j hj lt x hx y hy
      exact hx.2.trans ((touching_order hb eq i j lt (by omega)).trans hy.1)

end Sub.S4765s40
