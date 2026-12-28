import Mathlib
import Audit.A3619
import Audit.A3619s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3619s10

open Audit.A3619s10

private noncomputable def L (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] Vec n :=
  WithLp.linearEquiv 2 ℝ (Vec n)

private theorem normL {n} (u : EuclideanSpace ℝ (Fin n)) : sqNorm (L n u) = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [sqNorm,Real.norm_eq_abs]
  rfl

private theorem normR {n} (v : Vec n) : ‖(L n).symm v‖ ^ 2 = sqNorm v := by
  rw [← normL,LinearEquiv.apply_symm_apply]

theorem solution : Audit.A3619.claim_10 ↔ Audit.A3619s10.claim_1 := by
  constructor
  · intro h m n _ _ X _ _ _ _ a ha x _ _ z _ k
    let Y : Fin m → Set (EuclideanSpace ℝ (Fin n)) := fun _ => Set.univ
    have eq := h n m Y (fun _ => Set.univ_nonempty) (fun _ => isClosed_univ)
      (fun _ => convex_univ) a (fun r j => (L n).symm (x j r))
      (fun r i => (L n).symm (wVector a x r i))
      (by intros; simp [wVector,map_sum,map_smul]) ha.1 ha.2.1 ha.2.2
      ((L n).symm z) (fun _ => trivial) k
    simpa only [← map_sub,normR] using eq
  · intro h n m X _ _ _ a x w defw hn hr hc z _ k
    by_cases hm : m = 0
    · subst m
      simp
    by_cases hd : n = 0
    · subst n
      simp [Subsingleton.elim (w k) (x k)]
    let Y : Fin m → Set (Vec n) := fun _ => Set.univ
    let b := fun (_ : ℕ) => a k
    let t : ℕ → Fin m → Vec n :=
      Nat.rec (fun i => L n (x k i)) (fun _ v i => ∑ j, a k i j • v j)
    let xs := fun i r => t r i
    have mem : InCommon Y (L n z) := fun _ => trivial
    have step (i r) : IsMetricProjection (Y i) (wVector b xs r i) (xs i (r+1)) := by
      refine ⟨trivial,fun q _ => ?_⟩
      change sqNorm (xs i (r+1) - xs i (r+1)) ≤ _
      rw [sub_self]
      simp only [sqNorm, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have eq := h m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hd) Y
      (fun _ => Set.univ_nonempty) (fun _ => isClosed_univ) (fun _ => convex_univ)
      ⟨L n z,mem⟩ b ⟨fun _ => hn k,fun _ => hr k,fun _ => hc k⟩ xs
      (fun _ _ => trivial) step _ mem 0
    have hw (i) : wVector b xs 0 i = L n (w k i) := by
      rw [defw,map_sum]
      simp only [map_smul]
      rfl
    have hx (i) : xs i 0 = L n (x k i) := rfl
    simpa only [hw,hx,← map_sub,normL] using eq

end Sub.S3619s10
