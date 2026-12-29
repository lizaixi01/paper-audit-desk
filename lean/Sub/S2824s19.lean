import Mathlib
import Audit.A2824
import Audit.A2824s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2824s19

open Audit.A2824 Audit.A2824s19

private theorem halves (r : Cardinal.{0}) (k : ℕ) :
    (∃ n : ℕ, Cardinal.toENat r = (n : ENat) ∧ (n : ℝ) ≤ (k : ℝ) / 2) ↔
      2 * r ≤ (k : Cardinal) := by
  constructor
  · rintro ⟨n,u,v⟩
    rw [Cardinal.toENat_eq_natCast] at u
    rw [u]
    have w : (2:ℝ)*n ≤ (k:ℝ) := by linarith
    have a : 2*n ≤ k := by exact_mod_cast w
    exact_mod_cast a
  · intro h
    have hr : r ≤ 2*r := by rw [two_mul]; exact le_self_add
    obtain ⟨n,v⟩ := Cardinal.lt_aleph0.mp ((hr.trans h).trans_lt Cardinal.natCast_lt_aleph0)
    refine ⟨n,Cardinal.toENat_eq_natCast.mpr v,?_⟩
    rw [v] at h
    have u : 2*n ≤ k := by exact_mod_cast h
    have w : (2:ℝ)*n ≤ (k:ℝ) := by exact_mod_cast u
    linarith

private theorem direction {X : Type} [MetricSpace X] (f : X → ℝ) :
    dirSpace (edgeSetOf f) = dirH (edgeSet f) := by
  ext u
  rfl

theorem solution : Audit.A2824.claim_19 ↔ Audit.A2824s19.claim_1 := by
  constructor
  · rintro h X _ m k A ⟨f,p,q,rfl⟩
    rw [direction,← halves]
    apply h X m _ _ ⟨f,⟨p,q⟩,rfl⟩
    intro I x y s
    exact k I x y (fun i j e => s e)
  · rintro h X _ m k A ⟨f,⟨p,q⟩,rfl⟩
    unfold edgeRank
    rw [halves,← direction]
    apply h X m _ _ ⟨f,p,q,rfl⟩
    intro I x y s
    exact k I x y (fun {i j} e => s i j e)

end Sub.S2824s19
