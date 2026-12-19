import Mathlib
import Audit.A2367

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8252

open Audit.A2367

open Finset
variable {s k M n : ℕ}

-- Multiplication by 1/(1-q^M), written entirely on coefficients.
def extendBy (M : ℕ) (f : ℕ → ℤ) (n : ℕ) :=
  ∑ c∈range (n/M+1), f (n-c*M)

theorem asSum (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum=∑ j∈range n, f j := by
  simpa only [List.toFinset_range] using (List.sum_toFinset f (List.nodup_range (n:=n))).symm

theorem coeffStep (f : ℕ → ℤ) (pos : 0 < M) (n : ℕ) :
    extendBy M f n = f n + if M≤n then extendBy M f (n-M) else 0 := by
  unfold extendBy
  rw [sum_range_succ',zero_mul,Nat.sub_zero,add_comm]
  split
  · rename_i le
    rw [Nat.div_eq_sub_div pos le]
    exact congrArg (f n + ·) (sum_congr rfl
      (fun i _ => by rw [Nat.succ_mul,add_comm (i*M),Nat.sub_sub]))
  · rename_i lt
    rw [Nat.div_eq_of_lt (by omega)]
    simp

theorem oneColor (f : ℕ → ℤ) (pos : 0 < M) (n b : ℕ) (hb : b ∈ range (n/M+1)) :
    (∑ g∈range (n/M+1), if (b+g)*M ≤ n then f (n-(b+g)*M) else 0) =
      extendBy M f (n-b*M) := by
  have sub : range ((n-b*M)/M+1) ⊆ range (n/M+1) :=
    range_mono (Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le _ _)))
  have low : b*M ≤ n := (Nat.le_div_iff_mul_le pos).mp (Nat.le_of_lt_succ (mem_range.mp hb))
  refine (sum_subset sub ?_).symm.trans ?_
  · intro g _ notin
    have big : n-b*M < g*M := by
      by_contra! fail
      exact notin (mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le pos).mpr fail)))
    rw [ite_eq_right (by rw [add_mul];omega)]
  · apply sum_congr rfl
    intro g hg
    have ok := (Nat.le_div_iff_mul_le pos).mp (Nat.le_of_lt_succ (mem_range.mp hg))
    rw [add_mul,ite_eq_left (by omega),Nat.sub_sub]

theorem oddExpand (k : ℕ) (le : s ≤ M+1) (odd : (M+1)%2=1) :
    coloredWeight s k (M+1)=
    extendBy (M+1) (extendBy (M+1) (coloredWeight s k M)) := by
  funext n
  rw [coloredWeight]
  simp only [le.not_gt,ite_false,odd,ite_true,true_or,and_true,one_mul,asSum]
  exact sum_congr rfl (fun b hb => oneColor _ (Nat.succ_pos M) n b hb)

theorem prevDelta (k : ℕ) (less : M < s) (n) :
    coloredWeight s k M n=if n=0 then 1 else 0 := by
  induction M with
  | zero => rfl
  | succ M ih => rw [coloredWeight];simpa only [ite_eq_left less] using ih (by omega)

-- The two available colors at an unrestricted even size have opposite
-- signs and are distinct within each color. Their joint factor is
-- (1+q^v)(1-q^v)=1-q^(2v).
theorem evenExpand (k : ℕ) (le : s ≤ M+1) (even : (M+1)%2=0) (n : ℕ) :
    coloredWeight s k (M+1) n =
    if s+2*k-1 ≤ M+1 then
      coloredWeight s k M n -
        if 2*(M+1) ≤ n then coloredWeight s k M (n-2*(M+1)) else 0
    else coloredWeight s k M n +
        if M+1 ≤ n then coloredWeight s k M (n-(M+1)) else 0 := by
  rw [coloredWeight]
  by_cases allow : s+2*k-1 ≤ M+1 <;>
    simp [even,le.not_gt,allow,List.range_succ]
  split_ifs <;> ring

structure Positive (s M : ℕ) (f : ℕ → ℤ) : Prop where
  nonneg : ∀ n, 0 ≤ f n
  strict : s=1 → ∀ n, 0 < f n
  grows : ∀ n, M≤n → f (n-M) ≤ f n

theorem extendPos (pos : 0 < M) (f : ℕ → ℤ)
    (nn : ∀ n, 0 ≤ f n) (pp : s=1 → ∀ n, 0 < f n) :
    Positive s M (extendBy M f) := by
  have major (n) : f n ≤ extendBy M f n := by
    have h := single_le_sum (f:=fun c => f (n-c*M)) (s:=range (n/M+1))
      (fun _ _ => nn _) (show 0∈range (n/M+1) by simp)
    rw [zero_mul,Nat.sub_zero] at h
    exact h
  refine ⟨fun n => (nn n).trans (major n),fun e n => (pp e n).trans_le (major n),?_⟩
  intro n le
  conv_rhs => rw [coeffStep f pos n,ite_eq_left le]
  exact le_add_of_nonneg_left (nn n)

theorem startOdd (k : ℕ) (odd : s%2=1) : Positive s s (coloredWeight s k s) := by
  cases s with
  | zero => norm_num at odd
  | succ j =>
    rw [oddExpand k le_rfl odd]
    have nn (n : ℕ) : 0 ≤ coloredWeight (j+1) k j n := by
      rw [prevDelta k (Nat.lt_succ_self j)]
      split <;> norm_num
    apply extendPos (Nat.succ_pos _)
    · exact fun _ => sum_nonneg fun _ _ => nn _
    · intro e n
      have z : j=0 := by omega
      subst j
      have h := single_le_sum (s:=range (n/1+1))
        (f:=fun c => coloredWeight 1 k 0 (n-c*1)) (fun _ _ => nn _)
        (show n∈range (n/1+1) by simp)
      refine lt_of_lt_of_le ?_ h
      simp [coloredWeight]

-- Pair each negative factor at the even size M+1 with one
-- geometric progression from each adjacent odd size. In coefficient
-- form, the subtraction at 2*(M+1) is absorbed by the contribution
-- at (M+2)+M. The other odd progression remains available.
theorem advance (k : ℕ) (le : s ≤ M) (odd : M%2=1)
    (h : Positive s M (coloredWeight s k M)) :
    Positive s (M+2) (coloredWeight s k (M+2)) := by
  have major (n : ℕ) :
      coloredWeight s k M n ≤ extendBy (M+2) (coloredWeight s k (M+1)) n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [coeffStep _ (show 0 < M+2 by omega),
        evenExpand k (show s ≤ M+1 by omega) (by omega)]
      have aux : coloredWeight s k M (n-(M+2)) ≤
          extendBy (M+2) (coloredWeight s k (M+1)) (n-(M+2)) ∨ n < M+2 := by
        by_cases high : M+2≤n
        · exact Or.inl (ih _ (by omega))
        · exact Or.inr (by omega)
      have soft := h.nonneg (n-(M+2))
      have green := h.nonneg (n-(M+1))
      by_cases large : 2*(M+1)≤n
      · have cancel : coloredWeight s k M (n-2*(M+1)) ≤ coloredWeight s k M (n-(M+2)) := by
          rw [show n-2*(M+1)=n-(M+2)-M by omega]
          exact h.grows _ (by omega)
        split_ifs <;> omega
      · split_ifs <;> omega
  rw [oddExpand k (show s ≤ M+2 by omega) (by omega)]
  exact extendPos (by omega) _ (fun n => (h.nonneg n).trans (major n))
    (fun e n => (h.strict e n).trans_le (major n))

theorem allOdd (k : ℕ) (small : s%2=1) (odd : M%2=1) (le : s ≤ M) :
    Positive s M (coloredWeight s k M) := by
  have steps (j : ℕ) : Positive s (s+2*j) (coloredWeight s k (s+2*j)) := by
    induction j with
    | zero => simpa using startOdd k small
    | succ j ih =>
      rw [show s+2*(j+1)=s+2*j+2 by omega]
      exact advance k (by omega) (by omega) ih
  simpa only [show s+2*((M-s)/2)=M by omega] using steps ((M-s)/2)

theorem termBound (k : ℕ) (small : s%2=1) (le : s ≤ M) (short : n < M) :
    0 ≤ coloredWeight s k M n ∧ (s=1 → 0 < coloredWeight s k M n) := by
  by_cases odd : M%2=1
  · have h := allOdd k small odd le
    exact ⟨h.nonneg _,fun e => h.strict e _⟩
  cases M with
  | zero => omega
  | succ j =>
    have h := allOdd k small (show j%2=1 by omega) (by omega)
    rw [evenExpand k le (by omega)]
    have a : ¬2*(j+1)≤n := by omega
    have b : ¬j+1≤n := by omega
    simp only [ite_eq_right a,ite_eq_right b,add_zero,sub_zero,ite_self]
    exact ⟨h.nonneg _,fun e => h.strict e _⟩

theorem prove_claim_1 : Audit.A2367.claim_1 := by
  intro k m n _ pm le
  let L := (((List.range (n/m)).map (·+1)).filter (fun s => s%2==1))
  let f := fun s => coloredWeight s k n (n-m*s)
  have pos : 0 < n/m := (Nat.le_div_iff_mul_le pm).mpr (by simpa using le)
  have first : 1∈L := List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨0,List.mem_range.mpr pos,rfl⟩,by decide⟩
  have nonneg (z : ℤ) (hz : z∈L.map f) : 0 ≤ z := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
    obtain ⟨mem,odd⟩ := List.mem_filter.mp hs
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    have a : i+1 ≤ n := (List.mem_range.mp hi).trans_le (Nat.div_le_self _ _)
    have b : n-m*(i+1) < n := Nat.sub_lt (lt_of_lt_of_le pm le) (by positivity)
    exact (termBound k (beq_iff_eq.mp odd) a b).1
  have one : 0 < f 1 := (termBound k (s:=1) (by decide) (pm.trans le)
    (show n-m*1 < n by omega)).2 rfl
  exact one.trans_le (List.single_le_sum nonneg _ (List.mem_map.mpr ⟨1,first,rfl⟩))

end Sub.S8252
