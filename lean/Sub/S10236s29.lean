import Mathlib
import Audit.A10236
import Audit.A10236s29

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s29

open Audit.A10236 Audit.A10236s29

private theorem lower29 {n : ℕ} (hn : 0 < n) (p : ℕ) :
    sisWork n p 0 = 2*(n*p) := by
  unfold sisWork
  simp only [Finset.range_zero,Finset.sum_empty,add_zero]
  rw [← Nat.mul_succ,show (n + (n-1)).succ = 2*n by omega]
  ring

private theorem upper29 {n d : ℕ} (hn : 0 < n) (p : ℕ) (hd : d ≤ n) :
    sisWork n p d ≤ 3 * (n*p) := by
  have a : ∑ i ∈ Finset.range d, (p-i-1) ≤ n*p := by
    calc
      _ ≤ ∑ _i ∈ Finset.range d, p := Finset.sum_le_sum fun i _ => by omega
      _ = d*p := by simp
      _ ≤ _ := Nat.mul_le_mul_right p hd
  have b := lower29 hn p
  simp only [sisWork,Finset.range_zero,Finset.sum_empty,add_zero] at b
  unfold sisWork
  omega

private theorem screen29 (n : ℕ) {γ : ℝ} (hγ : γ < 1) : screenedSize n γ ≤ n := by
  exact Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])

theorem solution : Audit.A10236.claim_29 ↔ Audit.A10236s29.claim_1 := by
  constructor
  · rintro ⟨C,N,hC,h⟩ γ _ hγ
    refine ⟨C,N+1,hC,by omega,?_⟩
    intro n p hn hp d _
    have hnp : n < (n+1)*p := by
      have : (n+1)*1 ≤ (n+1)*p := Nat.mul_le_mul_left _ (by omega)
      omega
    have e := h n ((n+1)*p) 0 (by omega) hnp (by omega)
    rw [lower29 (by omega),show 2*(n*((n+1)*p)) = (n+1)*(2*(n*p)) by ring,
      show C*n*((n+1)*p) = (n+1)*(C*(n*p)) by ring] at e
    refine le_trans ?_ (Nat.le_of_mul_le_mul_left e (by omega))
    have k : d ≤ n := screen29 n hγ
    unfold sisCost matVecCost topSelectionCost
    nlinarith [Nat.mul_le_mul_left p k]
  · intro h
    obtain ⟨C,N,hC,hN,a⟩ := h (1/2) (by norm_num) (by norm_num)
    refine ⟨3*C,N,by positivity,?_⟩
    intro n p d hn hp hd
    have e := a n p hn (by omega) (le_trans (screen29 n (by norm_num : (1:ℝ)/2 < 1)) hp.le)
    have lo : n*p ≤ sisCost n p (screenedSize n (1/2)) := by
      unfold sisCost matVecCost
      rw [Nat.mul_comm n p]
      exact Nat.le_add_right _ _
    calc
      _ ≤ 3*(n*p) := upper29 (by omega) p hd
      _ ≤ 3*(C*(n*p)) := Nat.mul_le_mul_left 3 (lo.trans e)
      _ = _ := by ring

end Sub.S10236s29
