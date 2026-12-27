import Audit.A9830
import Audit.A9830s1
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10079

open Finset Polynomial Audit.A9830

noncomputable def wave (d : ℕ) : ℂ := (1/3) * ∑ j ∈ range 3, omegaL ^ (d*j)
noncomputable def residue (d : ℕ) : ℂ := if d % 3 = 0 then 1 else 0

theorem coeffRead (N d : ℕ) (hd : d ≤ N) (a b : ℕ → ℂ)
    (h : ∀ x : ℂ, ∑ i ∈ range (N+1), a i * x^i = ∑ i ∈ range (N+1), b i * x^i) :
    a d = b d := by
  have q : (∑ i ∈ range (N+1), C (a i) * X^i : ℂ[X]) =
      ∑ i ∈ range (N+1), C (b i) * X^i := by
    apply Polynomial.funext
    intro x
    simpa only [eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C] using h x
  have he := congrArg (fun p : ℂ[X] => p.coeff d) q
  simpa [finsetSum_coeff,coeff_C_mul_X_pow,hd] using he

theorem transformWave (N w : ℕ) (x : ℂ) :
    (1/3 : ℂ) * ∑ j ∈ range 3, omegaL^(w*j) * (1+omegaL^j*x)^N =
    ∑ i ∈ range (N+1), (wave (i+w) * (N.choose i : ℂ)) * x^i := by
  simp only [add_comm (1:ℂ),add_pow,one_pow,mul_one,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [wave,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow,← pow_mul,add_mul,pow_add,Nat.mul_comm j i]
  ring

theorem pickResidue (N w b K : ℕ) (hb : b < 3) (hp : (b+w)%3 = 0)
    (hk : ∀ k : ℕ, k < K ↔ 3*k+b ≤ N) (x : ℂ) :
    ∑ k ∈ range K, (N.choose (3*k+b) : ℂ) * x^(3*k+b) =
    ∑ i ∈ range (N+1), (residue (i+w) * (N.choose i : ℂ)) * x^i := by
  simp only [residue,ite_mul,zero_mul,one_mul,← Finset.sum_filter]
  apply Finset.sum_nbij' (fun k => 3*k+b) (fun i => i/3)
  · intro k h
    have hk' := (hk k).mp (mem_range.mp h)
    simp only [mem_filter,mem_range]
    omega
  · intro i h
    simp only [mem_filter,mem_range] at h
    rw [mem_range,hk]
    omega
  · intro k _
    omega
  · intro i h
    simp only [mem_filter,mem_range] at h
    omega
  · intro _ _
    rfl
theorem readWave (h : Audit.A9830s1.claim_1) (d : ℕ) : wave d = residue d := by
  have eqn : ∀ x : ℂ, ∑ i ∈ range (3*d+1), wave (i+0) * ((3*d).choose i : ℂ) * x^i =
      ∑ i ∈ range (3*d+1), residue (i+0) * ((3*d).choose i : ℂ) * x^i := by
    intro x
    rw [← transformWave, ← pickResidue _ _ 0 (d+1) (by decide) (by decide) (by intro k; omega)]
    simpa only [zero_mul,pow_zero,one_mul,Nat.add_zero,omegaL,D3L,
      mul_comm Complex.I (Real.sqrt 3 : ℂ)] using (h d x).symm
  have hc : ((3*d).choose d : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show d ≤ 3*d by omega)).ne'
  exact mul_right_cancel₀ hc (coeffRead (3*d) d (by omega)
    (fun i => wave (i+0) * ((3*d).choose i : ℂ)) (fun i => residue (i+0) * ((3*d).choose i : ℂ)) eqn)

theorem variant (h : Audit.A9830s1.claim_1) (N w b K : ℕ) (hb : b < 3)
    (hp : (b+w)%3 = 0) (hk : ∀ k : ℕ, k < K ↔ 3*k+b ≤ N) (x : ℂ) :
    ∑ k ∈ range K, (N.choose (3*k+b) : ℂ) * x^(3*k+b) =
    (1/3 : ℂ) * ∑ j ∈ range 3, omegaL^(w*j) * (1+omegaL^j*x)^N := by
  rw [transformWave,pickResidue N w b K hb hp hk]
  simp only [readWave h]

theorem solution : Audit.A9830.claim_1 ↔ Audit.A9830s1.claim_1 := by
  constructor
  · intro h n x
    simpa only [omegaL,D3L,mul_comm Complex.I (Real.sqrt 3 : ℂ)] using (h n x).1
  · intro h n x
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [omegaL,D3L,mul_comm Complex.I (Real.sqrt 3 : ℂ)] using h n x
    · simpa only [Nat.zero_mul,Nat.one_mul,Nat.add_zero,pow_zero,one_mul] using
        variant h (3*n+1) 0 0 (n+1) (by decide) (by decide) (by intro k; omega) x
    · simpa only [Nat.zero_mul,Nat.one_mul,Nat.add_zero,pow_zero,one_mul] using
        variant h (3*n+1) 2 1 (n+1) (by decide) (by decide) (by intro k; omega) x
    · simpa only [Nat.zero_mul,Nat.one_mul,Nat.add_zero,pow_zero,one_mul] using
        variant h (3*n+1) 1 2 n (by decide) (by decide) (by intro k; omega) x
    · simpa only [Nat.zero_mul,Nat.one_mul,Nat.add_zero,pow_zero,one_mul] using
        variant h (3*n+2) 0 0 (n+1) (by decide) (by decide) (by intro k; omega) x
    · simpa only [Nat.zero_mul,Nat.one_mul,Nat.add_zero,pow_zero,one_mul] using
        variant h (3*n+2) 2 1 (n+1) (by decide) (by decide) (by intro k; omega) x
    · simpa only [Nat.zero_mul,Nat.one_mul,Nat.add_zero,pow_zero,one_mul] using
        variant h (3*n+2) 1 2 (n+1) (by decide) (by decide) (by intro k; omega) x

end Sub.S10079
