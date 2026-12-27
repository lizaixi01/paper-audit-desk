import Audit.A3636
import Audit.A3636s9
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10143

open Audit.A3636 Audit.A3636s9
open scoped Classical

noncomputable def val9 (G : PaperSignedGraph) : Matrix G.V G.V ℝ :=
  Matrix.of fun u v => if h : G.adj u v then (G.sign u v h : ℝ) else 0

theorem graph9 (G : PaperSignedGraph) : rdGraph (val9 G) := by
  constructor
  · intro x
    simp [val9,G.adj_irrefl x]
  · intro x y
    by_cases h : G.adj x y
    · simp only [val9, Matrix.of_apply, dite_eq_left h, dite_eq_left (G.adj_symm x y h)]
      exact congrArg Int.cast (G.sign_symm x y h)
    · have h' : ¬ G.adj y x := fun hx => h (G.adj_symm _ _ hx)
      simp [val9,h,h']
  · intro x y
    by_cases h : G.adj x y
    · rcases G.sign_values x y h with h'|h' <;> simp [val9, h,h',rdPM]
    · simp [val9,h]

theorem nonzero9 (G : PaperSignedGraph) (x y : G.V) (h : G.adj x y) :
    val9 G x y ≠ 0 := by
  rcases G.sign_values x y h with he|he <;> simp [val9,h,he]

def down9 {n : ℕ} (b : BetaVec n) (i : Fin n) : Bool := decide (b.val i = 1)

theorem dnEdge9 {n : ℕ} {s : Fin n → PaperSignedGraph} {b : BetaVec n}
    {u v : ∀ i, (s i).V} (he : NepsEdge n s b u v) :
    rdEdge (X := fun i => (s i).V) (fun i => val9 (s i)) (down9 b) u v := by
  intro i
  rcases he.2 i with ⟨h,e⟩ | ⟨h,e⟩
  · simpa [down9,h] using e
  · simpa [down9,h] using nonzero9 (s i) _ _ e

noncomputable def graphOf9 {V : Type} [Fintype V] (A : Matrix V V ℝ) (h : rdGraph A) :
    PaperSignedGraph where
  V := V
  finiteV := inferInstance
  adj x y := A x y ≠ 0
  adj_symm x y hx := (h.sym x y) ▸ hx
  adj_irrefl x := not_not.mpr (h.diag x)
  sign x y _ := if A x y = 1 then 1 else -1
  sign_symm x y _ := by rw [h.sym x y]
  sign_values x y _ := by split <;> simp

def up9 {I : Type} {n : ℕ} (e : Fin n ≃ I) (b : I → Bool) : BetaVec n :=
  ⟨fun i => if b (e i) then 1 else 0,by intro i; cases h : b (e i) <;> simp [h]⟩

theorem solution : Audit.A3636.claim_9 ↔ Audit.A3636s9.claim_1 := by
  constructor
  · intro H n s b b' hd u v hedge
    have hne : down9 b ≠ down9 b' := by
      intro he
      apply hd
      apply Subtype.ext
      funext i
      have hi := congrFun he i
      rcases b.property i with x|x <;> rcases b'.property i with y|y <;>
        simp [down9,x,y] at hi ⊢
    have : Nonempty (Fin n) := by
      by_contra he
      apply hne
      funext i
      exact (he ⟨i⟩).elim
    let : ∀ i, Fintype (s i).V := fun i => (s i).finiteV
    let : ∀ i, Nonempty (s i).V := fun i => ⟨u i⟩
    exact H (Fin n) (fun i => (s i).V) (fun i => val9 (s i))
      (fun i => graph9 (s i)) _ _ hne u v ⟨dnEdge9 hedge.1,dnEdge9 hedge.2⟩
  · intro H I fi ni X fx nx P hp b d hne u v hedge
    let n := Fintype.card I
    let e : Fin n ≃ I := (Fintype.equivFin I).symm
    let s := fun i => graphOf9 (P (e i)) (hp (e i))
    let U : ∀ i, (s i).V := fun i => u (e i)
    let V : ∀ i, (s i).V := fun i => v (e i)
    have hne' : up9 e b ≠ up9 e d := by
      intro h
      apply hne
      funext j
      obtain ⟨i,rfl⟩ := e.surjective j
      have hi := congrFun (congrArg Subtype.val h) i
      cases hx : b (e i) <;> cases hy : d (e i) <;> simp [up9,hx,hy] at hi ⊢
    have huv : U ≠ V := by
      intro h
      have hall (a : I → Bool) (hE : rdEdge P a u v) (j : I) : a j = false := by
        obtain ⟨i,rfl⟩ := e.surjective j
        have he : u (e i) = v (e i) := congrFun h i
        have hj := hE (e i)
        cases hh : a (e i) <;> simp [hh,he,(hp (e i)).diag] at hj ⊢
      exact hne (funext fun j => (hall b hedge.1 j).trans (hall d hedge.2 j).symm)
    have lift (a : I → Bool) (h : rdEdge P a u v) : NepsEdge n s (up9 e a) U V := by
      refine ⟨huv,?_⟩
      intro i
      have hi := h (e i)
      cases hh : a (e i)
      · exact Or.inl ⟨by simp [up9,hh],by change u (e i) = v (e i); simpa [hh] using hi⟩
      · exact Or.inr ⟨by simp [up9,hh],by change P (e i) (u (e i)) (v (e i)) ≠ 0; simpa [hh] using hi⟩
    exact H n s _ _ hne' U V ⟨lift b hedge.1,lift d hedge.2⟩

end Sub.S10143
