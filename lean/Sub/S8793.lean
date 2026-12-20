import Audit.A7578
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8793

open Audit.A7578

private theorem optimum {X : Type} {m : ℕ} (F : X → Fin m → ℝ) (x : X)
    (hx : efficient F x) (a r : Fin m → ℝ) (t : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hne : r ≠ 0)
    (hit : ∀ i, a i + t * r i = F x i) : psMin F a r x t := by
  refine ⟨fun i => (hit i).ge, ?_⟩
  intro y s hy
  by_contra! h
  obtain ⟨j,hj⟩ : ∃ j, 0 < r j := by
    by_contra! hn
    exact hne (funext fun i => le_antisymm (hn i) (hr i))
  apply hx
  refine ⟨y, fun i => (hy i).trans ?_, j, (hy j).trans_lt ?_⟩
  · rw [← hit i]
    exact add_le_add_right (mul_le_mul_of_nonneg_right h.le (hr i)) _
  · rw [← hit j]
    exact add_lt_add_right (mul_lt_mul_of_pos_right h hj) _

theorem prove_claim_1 : Audit.A7578.claim_1 := by
  intro n m _ hm l u F x
  constructor
  · intro hx r hr hne
    exact optimum F x hx (F x) r 0 hr hne (by simp)
  · rintro a r t ⟨ht,ho⟩ ⟨y,hy⟩
    let gap (i : Fin m) := (F x i - F y i) / (|r i| + 1)
    have hn : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,Finset.mem_univ _⟩
    let δ := Finset.univ.inf' hn gap
    have hd : 0 < δ := by
      unfold δ
      rw [Finset.lt_inf'_iff]
      intro i _
      exact div_pos (sub_pos.mpr (hy i)) (by positivity)
    have hs : t ≤ t - δ := by
      apply ho y
      intro i
      have h1 : δ * (|r i| + 1) ≤ F x i - F y i :=
        (le_div_iff₀ (by positivity : 0 < |r i| + 1)).mp (Finset.inf'_le gap (Finset.mem_univ i))
      have h2 := mul_le_mul_of_nonneg_left (le_abs_self (r i)) hd.le
      linarith [ht i]
    linarith

theorem prove_claim_2 : Audit.A7578.claim_2 := by
  intro n m _ _ l u F x hx z k _ r hr hn
  let t := ((∑ i, z i * F x i) - k) / (∑ i, z i * r i)
  let a := fun i => F x i - t * r i
  have hne : r ≠ 0 := by
    intro h
    subst r
    simp at hn
  refine ⟨a,t,?_,optimum F x hx a r t hr hne (fun i => sub_add_cancel _ _)⟩
  calc
    _ = ∑ i, (z i * F x i - t * (z i * r i)) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [a]
      ring
    _ = k := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp [t]
      rw [div_mul_cancel₀ _ hn]
      ring

end Sub.S8793
