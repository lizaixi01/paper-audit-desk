import Mathlib
import Audit.A7540

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9344

open Finset Audit.A7540
open scoped Classical

def appAux {α : Type} {m n : ℕ} (a : Fin m → α) (b : Fin n → α) :
    Fin (m + n) → α :=
  fun i => Sum.elim a b (finSumFinEquiv.symm i)

lemma appAux_castAdd {α : Type} {m n : ℕ} (a : Fin m → α) (b : Fin n → α)
    (k : Fin m) : appAux a b (Fin.castAdd n k) = a k := by
  unfold appAux
  simp

lemma appAux_natAdd {α : Type} {m n : ℕ} (a : Fin m → α) (b : Fin n → α)
    (k : Fin n) : appAux a b (Fin.natAdd m k) = b k := by
  unfold appAux
  simp

lemma appAux_split {α : Type} {m n : ℕ} (x : Fin (m + n) → α) :
    appAux (x ∘ Fin.castAdd n) (x ∘ Fin.natAdd m) = x := by
  funext i
  unfold appAux
  rcases h : finSumFinEquiv.symm i with k | k
  · have hi : i = Fin.castAdd n k := by
      have := finSumFinEquiv.symm_apply_eq.mp h
      simpa using this
    simp [hi]
  · have hi : i = Fin.natAdd m k := by
      have := finSumFinEquiv.symm_apply_eq.mp h
      simpa using this
    simp [hi]

lemma sum_appAux {α : Type} [Fintype α] {m n : ℕ} (φ : (Fin (m + n) → α) → ℝ) :
    ∑ x, φ x = ∑ a, ∑ b, φ (appAux a b) := by
  let e : (Fin m → α) × (Fin n → α) ≃ (Fin (m + n) → α) :=
    { toFun := fun z => appAux z.1 z.2
      invFun := fun x => (x ∘ Fin.castAdd n, x ∘ Fin.natAdd m)
      left_inv := by
        rintro ⟨a, b⟩
        ext k <;> simp [appAux_castAdd, appAux_natAdd]
      right_inv := by
        intro x
        exact appAux_split x }
  rw [← Equiv.sum_comp e φ, Fintype.sum_prod_type]
  rfl

lemma appAux_hit {m n : ℕ} (a : Fin m → Fin 3) (b : Fin n → Fin 3)
    (j : Fin 3) :
    appAux (hit a j) (hit b j) = hit (appAux a b) j := by
  funext i
  unfold appAux hit
  rcases h : finSumFinEquiv.symm i with k | k <;> simp [h]

lemma clusterP_ne_zero : clusterP ≠ 0 := by
  unfold clusterP
  exact div_ne_zero (Real.log_pos (by norm_num)).ne'
    (Real.log_pos (by norm_num)).ne'

lemma lp_slice {m n : ℕ} (f : Cube (m + n) → ℝ) :
    lp clusterP (fun a => lp clusterP (fun b => f (appAux a b))) =
      lp clusterP f := by
  unfold Audit.A7540.lp
  congr 1
  rw [sum_appAux (fun x => |f x| ^ clusterP)]
  apply sum_congr rfl
  intro a _
  have hnn : (0 : ℝ) ≤ ∑ b, |f (appAux a b)| ^ clusterP :=
    sum_nonneg fun b _ => Real.rpow_nonneg (abs_nonneg _) _
  have hF : (0 : ℝ) ≤ (∑ b, |f (appAux a b)| ^ clusterP) ^ (1 / clusterP) :=
    Real.rpow_nonneg hnn _
  rw [abs_of_nonneg hF, ← Real.rpow_mul hnn, one_div,
    inv_mul_cancel₀ clusterP_ne_zero, Real.rpow_one]

theorem prove_claim_3 : Audit.A7540.claim_3 := by
  intro m n _hm _hn hboundm hboundn f g h
  calc triConv f g h
      = ∑ a, ∑ b, f (hit (appAux a b) 0) * g (hit (appAux a b) 1) *
          h (hit (appAux a b) 2) := by
        unfold triConv
        exact sum_appAux _
    _ = ∑ a, triConv (fun b => f (appAux (hit a 0) b))
          (fun b => g (appAux (hit a 1) b))
          (fun b => h (appAux (hit a 2) b)) := by
        apply sum_congr rfl
        intro a _
        unfold triConv
        apply sum_congr rfl
        intro b _
        rw [← appAux_hit, ← appAux_hit, ← appAux_hit]
    _ ≤ ∑ a, lp clusterP (fun b => f (appAux (hit a 0) b)) *
          lp clusterP (fun b => g (appAux (hit a 1) b)) *
          lp clusterP (fun b => h (appAux (hit a 2) b)) :=
        sum_le_sum fun a _ => hboundn _ _ _
    _ = triConv (fun a => lp clusterP (fun b => f (appAux a b)))
          (fun a => lp clusterP (fun b => g (appAux a b)))
          (fun a => lp clusterP (fun b => h (appAux a b))) := rfl
    _ ≤ lp clusterP (fun a => lp clusterP (fun b => f (appAux a b))) *
          lp clusterP (fun a => lp clusterP (fun b => g (appAux a b))) *
          lp clusterP (fun a => lp clusterP (fun b => h (appAux a b))) :=
        hboundm _ _ _
    _ = lp clusterP f * lp clusterP g * lp clusterP h := by
        rw [lp_slice, lp_slice, lp_slice]

end Sub.S9344
