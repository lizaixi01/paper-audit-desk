import Mathlib
import Audit.A6003

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8534

open Audit.A6003

-- The bracket of sl2 on the first three coordinates, zero elsewhere.
def brS53 (x y : Fin 10 → ZMod 13) : Fin 10 → ZMod 13 := fun i =>
  if i = 0 then x 1 * y 2 - x 2 * y 1
  else if i = 1 then 2 * (x 0 * y 1 - x 1 * y 0)
  else if i = 2 then 2 * (x 2 * y 0 - x 0 * y 2)
  else 0

-- Vanishing on and below the d-th subdiagonal band.
def van53 (d : ℕ) (M : Matrix (Fin 11) (Fin 11) (ZMod 13)) : Prop :=
  ∀ i j : Fin 11, j.val < i.val + d → M i j = 0

theorem van53_mul {a b : ℕ} {A B : Matrix (Fin 11) (Fin 11) (ZMod 13)}
    (hA : van53 a A) (hB : van53 b B) : van53 (a + b) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k.val < i.val + a
  · rw [hA i k hk]
    simp
  · have hjk : j.val < k.val + b := by omega
    rw [hB k j hjk]
    simp

theorem van53_comm {a b : ℕ} {A B : Matrix (Fin 11) (Fin 11) (ZMod 13)}
    (hA : van53 a A) (hB : van53 b B) : van53 (a + b) (A * B - B * A) := by
  intro i j hij
  have h1 : (A * B) i j = 0 := van53_mul hA hB i j hij
  have h2 : (B * A) i j = 0 := by
    have := van53_mul hB hA i j (by omega)
    exact this
  simp [Matrix.sub_apply, h1, h2]

theorem prove_claim_7 : claim_7 := by
  refine ⟨13, by norm_num, by norm_num, brS53, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    ext i
    fin_cases i <;> simp [brS53] <;> ring
  · intro x y z
    ext i
    fin_cases i <;> simp [brS53, Pi.add_apply] <;> ring
  · intro x x' y
    ext i
    fin_cases i <;> simp [brS53, Pi.add_apply] <;> ring
  · intro x y y'
    ext i
    fin_cases i <;> simp [brS53, Pi.add_apply] <;> ring
  · intro c x y
    ext i
    fin_cases i <;> simp [brS53, Pi.smul_apply] <;> ring
  · intro c x y
    ext i
    fin_cases i <;> simp [brS53, Pi.smul_apply] <;> ring
  · rintro ⟨ρ, hstrict, hadd, hsmul, hbr, hinj⟩
    have hρ0 : ρ 0 = 0 := by
      have h := hadd 0 0
      rw [add_zero] at h
      exact add_eq_left.mp h.symm
    set e0 : Fin 10 → ZMod 13 := Pi.single 0 1 with he0
    set e1 : Fin 10 → ZMod 13 := Pi.single 1 1 with he1
    set e2 : Fin 10 → ZMod 13 := Pi.single 2 1 with he2
    have hbr01 : brS53 e0 e1 = (2 : ZMod 13) • e1 := by
      ext i
      fin_cases i <;> simp [brS53, he0, he1, Pi.single_apply]
    have hbr12 : brS53 e1 e2 = e0 := by
      ext i
      fin_cases i <;> simp [brS53, he0, he1, he2, Pi.single_apply]
    have hHE : ρ e0 * ρ e1 - ρ e1 * ρ e0 = (2 : ZMod 13) • ρ e1 := by
      have h := hbr e0 e1
      rw [hbr01, hsmul] at h
      exact h.symm
    have hvanH : van53 1 (ρ e0) := by
      intro i j hij
      apply hstrict e0 i j
      intro hlt
      have : i.val < j.val := hlt
      omega
    have hvanE : van53 1 (ρ e1) := by
      intro i j hij
      apply hstrict e1 i j
      intro hlt
      have : i.val < j.val := hlt
      omega
    have hiter : ∀ n : ℕ, van53 (1 + n) ((2 : ZMod 13) ^ n • ρ e1) := by
      intro n
      induction n with
      | zero =>
        simpa using hvanE
      | succ n ih =>
        have hcomm := van53_comm hvanH ih
        have heq : ρ e0 * ((2 : ZMod 13) ^ n • ρ e1)
            - ((2 : ZMod 13) ^ n • ρ e1) * ρ e0
            = (2 : ZMod 13) ^ (n + 1) • ρ e1 := by
          rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hHE, smul_smul]
          congr 1
          ring
        rw [heq] at hcomm
        have hidx : 1 + (1 + n) = 1 + (n + 1) := by omega
        rw [hidx] at hcomm
        exact hcomm
    have hzero : (2 : ZMod 13) ^ 10 • ρ e1 = 0 := by
      ext i j
      have h := hiter 10 i j (by have hj := j.2; omega)
      simpa using h
    have hE : ρ e1 = 0 := by
      have h2 : (2 : ZMod 13) ≠ 0 := by
        have hcast : ((2 : ℕ) : ZMod 13) ≠ 0 := by
          rw [ne_eq, ZMod.natCast_eq_zero_iff]
          norm_num
        exact hcast
      haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
      have hpow : (2 : ZMod 13) ^ 10 ≠ 0 := pow_ne_zero 10 h2
      exact (smul_eq_zero.mp hzero).resolve_left hpow
    have hH : ρ e0 = 0 := by
      have h := hbr e1 e2
      rw [hbr12, hE] at h
      simpa using h
    have heq0 : e0 = 0 := hinj (by rw [hH, hρ0])
    have hcoord := congrFun heq0 0
    simp [he0, Pi.single_apply] at hcoord
    haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    exact one_ne_zero hcoord

end Sub.S8534
