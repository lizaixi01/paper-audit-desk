import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11137

open Finset

-- A direct comparison of the two coefficients via the Catalan series.
noncomputable def mkC (n : ℕ) : ℝ := (catalan n : ℝ) * (3/16:ℝ)^n

theorem mkNonneg : 0 ≤ mkC := by
  intro n
  change 0 ≤ (catalan n : ℝ) * (3/16:ℝ)^n
  positivity

theorem mkDom : mkC ≤ fun n => (3/4:ℝ)^n := by
  intro n
  have h : catalan n ≤ 4^n := by
    calc
      _ ≤ (n+1)*catalan n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      _ = n.centralBinom := succ_mul_catalan_eq_centralBinom _
      _ ≤ _ := Nat.centralBinom_le_four_pow _
  calc
    mkC n ≤ (4:ℝ)^n * (3/16:ℝ)^n := mul_le_mul_of_nonneg_right (by exact_mod_cast h)
      (by positivity)
    _ = (3/4:ℝ)^n := by rw [←mul_pow];norm_num

theorem mkSummable : Summable mkC :=
  Summable.of_nonneg_of_le mkNonneg mkDom
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem mkConv (n : ℕ) :
    mkC (n+1) = (3/16:ℝ) * ∑ i ∈ range (n+1), mkC i * mkC (n-i) := by
  unfold mkC
  rw [catalan_succ,← Fin.sum_univ_eq_sum_range (fun i => (catalan i:ℝ) * (3/16:ℝ)^i *
    ((catalan (n-i):ℝ) * (3/16:ℝ)^(n-i))) (n+1),Nat.cast_sum,Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  have pow : (3/16:ℝ)^i.val * (3/16:ℝ)^(n-i.val) = (3/16:ℝ)^n := by
    rw [←pow_add,Nat.add_sub_of_le (by omega)]
  rw [Nat.cast_mul,pow_succ,← pow]
  ring

theorem mkTotal : (∑' n, mkC n) = 4/3 := by
  have hg : Summable fun i : ℕ => (3/4:ℝ)^i :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have gap : mkC 1 < (3/4:ℝ)^1 := by norm_num [mkC,catalan_one]
  have lt := Summable.tsum_lt_tsum (i:=1) mkDom gap mkSummable hg
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)] at lt
  have sq := mkSummable.tsum_mul_tsum_eq_tsum_sum_range mkSummable
    (mkSummable.mul_of_nonneg mkSummable mkNonneg mkNonneg)
  have v := mkSummable.tsum_eq_zero_add
  simp_rw [mkConv] at v
  rw [tsum_mul_left,←sq,show mkC 0 = 1 by norm_num [mkC,catalan_zero]] at v
  have z : ((∑' n, mkC n)-4) * ((∑' n, mkC n)-4/3) = 0 := by nlinarith [v]
  rcases mul_eq_zero.mp z with g|g
  · norm_num at lt; linarith
  exact sub_eq_zero.mp g

-- i ranges from 2 to m inclusive in the coefficient of the finite sum.
noncomputable def mkF (i : ℕ) : ℝ :=
  ((2*i-2).factorial : ℝ) / ((i-1).factorial * (i.factorial:ℝ) * 2^(2*i-1)) *
    (3/4:ℝ)^i

noncomputable def mkTerm (m k : ℕ) : ℝ :=
  ((2*k+2*m-1).factorial : ℝ) / ((k+m-1).factorial * ((k+m+1).factorial:ℝ)) *
    (3/16:ℝ)^k

noncomputable def mkB (m : ℕ) : ℝ :=
  if m=0 then 1 else if m=1 then -(1/3) else
    (-1:ℝ)^m * 4^(m-1) / 3^m * (1 - 8 * ∑ i ∈ Icc 2 m, mkF i)

noncomputable def mkBeta (m : ℕ) : ℝ :=
  if m=0 then 1 else if m=1 then -(1/3) else
    3 * (-1:ℝ)^m / 2^(2*m+1) * ∑' k, mkTerm m k

def claim_1 : Prop := ∀ m : ℕ, mkB m = mkBeta m

theorem mkFac (n : ℕ) :
    (catalan n : ℝ) * n.factorial * (n+1).factorial = (2*n).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (n:=2*n) (k:=n) (by omega)
  rw [show 2*n-n=n by omega,←Nat.centralBinom_eq_two_mul_choose,
    ←succ_mul_catalan_eq_centralBinom] at h
  have z : catalan n * n.factorial * (n+1).factorial = (2*n).factorial := by
    rw [Nat.factorial_succ,←h];ring
  exact_mod_cast z

theorem mkHalf (n : ℕ) (hn : 1 ≤ n) :
    ((2*n-1).factorial : ℝ) / ((n-1).factorial * ((n+1).factorial:ℝ)) =
      (catalan n:ℝ) / 2 := by
  have a := mkFac n
  have x : n.factorial = n * (n-1).factorial := by
    simpa [Nat.sub_add_cancel hn] using Nat.factorial_succ (n-1)
  have y : (2*n).factorial = (2*n) * (2*n-1).factorial := by
    simpa [Nat.sub_add_cancel (show 1 ≤ 2*n by omega)] using Nat.factorial_succ (2*n-1)
  rw [x,y] at a
  push_cast at a
  apply (div_eq_iff (by positivity)).mpr
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by positivity)
  linarith

theorem mkCoeff (j : ℕ) : 8 * mkF (j+1) = 3 * mkC j := by
  unfold mkF mkC
  rw [show 2*(j+1)-2 = 2*j by omega, Nat.add_sub_cancel,
    show 2*(j+1)-1 = 2*j+1 by omega,← mkFac j,pow_succ,pow_mul,
    pow_succ (3/4:ℝ),show (3/16:ℝ) = (3/4)/2^2 by norm_num,div_pow (3/4:ℝ) (2^2)]
  field_simp
  ring

theorem mkPartial (m : ℕ) (hm : 2 ≤ m) :
    1 - 8 * ∑ i ∈ Icc 2 m, mkF i = 3 * ∑' k, mkC (k+m) := by
  have shift : (∑ i ∈ Icc 2 m, mkF i) = ∑ j ∈ Ico 1 m, mkF (j+1) := by
    symm
    apply sum_bij (fun j _ => j+1)
    · intro j hj;rw [mem_Ico] at hj; rw [mem_Icc];omega
    · intro a _ b _ e;omega
    · intro i hi;rw [mem_Icc] at hi;exact ⟨i-1,mem_Ico.mpr (by omega),by omega⟩
    · intros; rfl
  rw [shift,Finset.mul_sum]
  simp_rw [mkCoeff]
  rw [←Finset.mul_sum, Finset.sum_Ico_eq_sub mkC (show 1 ≤ m by omega),sum_range_one,
    show mkC 0 = 1 by norm_num [mkC,catalan_zero]]
  have h := mkSummable.sum_add_tsum_nat_add m
  rw [mkTotal] at h
  linarith

theorem mkTail (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    mkC (k+m) = (2 * (3 / 16 : ℝ)^m) * mkTerm m k := by
  unfold mkC mkTerm
  rw [show 2*k+2*m-1 = 2*(k+m)-1 by omega,mkHalf _ (by omega),pow_add]
  ring

theorem mkConverges (m : ℕ) (hm : 2 ≤ m) : Summable (mkTerm m) := by
  have z : Summable (fun k => mkC (k+m)) := (summable_nat_add_iff m).mpr mkSummable
  exact (z.div_const (2 * (3 / 16 : ℝ)^m)).congr fun k => by
    rw [mkTail m hm]
    field_simp

theorem prove_claim_1 : claim_1 := by
  intro m
  by_cases h0 : m=0
  · simp [h0,mkB,mkBeta]
  by_cases h1 : m=1
  · simp [h1,mkB,mkBeta]
  have hm : 2 ≤ m := by omega
  simp only [mkB,mkBeta,h0,h1,ite_false]
  rw [mkPartial m hm]
  simp_rw [mkTail m hm]
  rw [tsum_mul_left, pow_succ (2:ℝ),pow_mul, show (2:ℝ)^2=4 by norm_num,
    show (3/16:ℝ) = 3/(4*4) by norm_num,div_pow,mul_pow (4:ℝ) 4 m]
  have v : (4:ℝ)^m = 4^(m-1)*4 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  field_simp
  rw [v]
  ring

end Audit.A11137
