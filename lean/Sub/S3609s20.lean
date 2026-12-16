import Mathlib
import Audit.A3609
import Audit.A3609s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3609s20

private lemma avg_bool_coord {α : Type} [Fintype α] [DecidableEq α]
    (e : α) (g : Bool → ℝ) :
    (∑ f : α → Bool, g (f e)) / (Fintype.card (α → Bool) : ℝ) =
      (g true + g false) / 2 := by
  let split : (α → Bool) ≃ Bool × ({x : α // x ≠ e} → Bool) :=
    { toFun := fun f => (f e, fun x => f x.1)
      invFun := fun p x => if h : x = e then p.1 else p.2 ⟨x, h⟩
      left_inv := fun f => by
        ext x
        by_cases h : x = e <;> simp [h]
      right_inv := fun p => by
        rcases p with ⟨b, f⟩
        ext1
        · simp
        · ext x
          simp [x.2] }
  have hsum : (∑ f : α → Bool, g (f e)) =
      (Fintype.card ({x : α // x ≠ e} → Bool) : ℝ) * (g true + g false) := by
    rw [Fintype.sum_equiv split (fun f => g (f e)) (fun p => g p.1) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_const, nsmul_eq_mul, mul_add]
  have hcard : (Fintype.card (α → Bool) : ℝ) =
      2 * (Fintype.card ({x : α // x ≠ e} → Bool) : ℝ) := by
    have hc := Fintype.card_congr split
    rw [Fintype.card_prod, Fintype.card_bool] at hc
    exact_mod_cast hc
  have hpos : (Fintype.card ({x : α // x ≠ e} → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := {x : α // x ≠ e} → Bool)).ne'
  rw [hsum, hcard]
  field_simp [hpos]

private lemma lhs_eq (n : ℕ) (i j : Fin n) (hij : i < j) (k : ℕ) :
    Finset.expect Finset.univ (fun w : Audit.A3609.Toss n => Audit.A3609.adjT w i j ^ (2 * k)) =
      Audit.A3609s20.Ex n (fun ω => (Audit.A3609s20.a n ω i j) ^ (2 * k)) := by
  let g : Bool → ℝ := fun b => (if b then (1 : ℝ) else 0) ^ (2 * k)
  have h1 : Finset.expect Finset.univ
        (fun w : Audit.A3609.Toss n => Audit.A3609.adjT w i j ^ (2 * k)) =
      (g true + g false) / 2 := by
    have hpt : ∀ w : Audit.A3609.Toss n,
        Audit.A3609.adjT w i j ^ (2 * k) = g (w ⟨(i, j), hij⟩) := by
      intro w
      classical
      dsimp only [g]
      congr 1
      unfold Audit.A3609.adjT Audit.A3609.adjacency
      rw [SimpleGraph.adjMatrix_apply]
      by_cases hw : w ⟨(i, j), hij⟩ = true <;>
        simp [Audit.A3609.graphOf, Audit.A3609.linked, hij, hw]
    simp_rw [hpt]
    simp only [Finset.expect_univ, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast,
      inv_mul_eq_div]
    exact avg_bool_coord (α := Audit.A3609.Up n) ⟨(i, j), hij⟩ g
  have h2 : Audit.A3609s20.Ex n (fun ω => (Audit.A3609s20.a n ω i j) ^ (2 * k)) =
      (g true + g false) / 2 := by
    unfold Audit.A3609s20.Ex
    have hpt : ∀ ω : Audit.A3609s20.Ωn n,
        (Audit.A3609s20.a n ω i j) ^ (2 * k) = g (ω i j) := by
      intro ω
      simp only [g, Audit.A3609s20.a, hij, ↓reduceIte]
    simp_rw [hpt]
    let e : (Fin n × Fin n → Bool) ≃ Audit.A3609s20.Ωn n := Equiv.curry (Fin n) (Fin n) Bool
    rw [← Fintype.sum_equiv e (fun ω => g (ω (i, j))) (fun ω => g (ω i j)) (fun _ => rfl)]
    rw [← Fintype.card_congr e]
    exact avg_bool_coord (i, j) g
  exact h1.trans h2.symm

theorem solution : Audit.A3609.claim_20 ↔ Audit.A3609s20.claim_1 := by
  unfold Audit.A3609.claim_20 Audit.A3609s20.claim_1
  refine forall_congr' fun n => forall_congr' fun i => forall_congr' fun j => ?_
  refine imp_congr_right fun hij => forall_congr' fun k => imp_congr_right fun _ => ?_
  rw [lhs_eq n i j hij k]

end Sub.S3609s20
