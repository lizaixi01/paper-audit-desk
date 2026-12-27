import Mathlib
import Audit.A2567
import Audit.A2567s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2567s7

open Audit.A2567s7
open Audit.A2567

theorem seq_succ (a d k : ℕ) :
    arithSeq a d (k + 1) = a :: arithSeq (a+d) d k := by
  unfold arithSeq
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [zero_mul, add_zero, Function.comp_def, Nat.succ_mul]
  congr 1
  apply List.map_congr_left
  intro i hi
  omega

theorem reps (a d k n : ℕ) (ha : 0 < a) :
    repCount2204 (arithSeq a d k) n ≠ 0 ↔
      ∃ c : Fin k → ℕ, ∑ j : Fin k, c j * (a + j.val * d) = n := by
  induction k generalizing a n with
  | zero =>
    simp only [arithSeq, List.range_zero, List.map_nil, repCount2204, Finset.univ_eq_empty,
      Finset.sum_empty]
    by_cases h : n = 0
    · exact iff_of_true (by simp [h]) ⟨fun _ => 0,h.symm⟩
    · simp [h,Ne.symm h]
  | succ k ih =>
    rw [seq_succ, repCount2204, if_neg (Nat.ne_of_gt ha)]
    rw [Ne, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    push Not
    have rel (j : Fin k) : a + j.succ.val * d = a + d + j.val * d := by
      rw [Fin.val_succ, Nat.succ_mul]
      omega
    constructor
    · rintro ⟨x,hx,h⟩
      have hx' := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
      have le := (Nat.le_div_iff_mul_le ha).mp hx'
      obtain ⟨c,hc⟩ := (ih (a+d) (n-a*x) (by omega)).mp h
      refine ⟨Fin.cons x c,?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, zero_mul, add_zero, rel, hc]
      rw [Nat.mul_comm a x]
      omega
    · rintro ⟨c,hc⟩
      rw [Fin.sum_univ_succ] at hc
      simp only [Fin.val_zero,zero_mul,add_zero,rel] at hc
      refine ⟨c 0,Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ha).mpr ?_)),?_⟩
      · omega
      · apply (ih (a+d) _ (by omega)).mpr
        refine ⟨fun j => c j.succ,?_⟩
        rw [Nat.mul_comm a (c 0), ← hc, Nat.add_sub_cancel_left]

theorem euler_cast (n m : ℕ) :
    (eulerian n m : ℂ) =
      ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * (Nat.choose (n + 1) j : ℂ) *
        ((m - j + 1 : ℕ) : ℂ) ^ n := by
  unfold eulerian
  push_cast
  rfl

theorem wr (a d k μ : ℕ) (z : ℂ) (ha : 0 < a) :
    sylvWeightedPowerSum (arithSeq a d k) z μ = weightedSylvester z μ a d k := by
  have hh : nrSet (arithSeq a d k) = NRAP a d k := by
    ext n
    have r : repCount2204 (arithSeq a d k) n ≠ 0 ↔ RepAP a d k n := reps a d k n ha
    simp only [nrSet, NRAP, Set.mem_setOf_eq, ← r, not_not]
  unfold sylvWeightedPowerSum weightedSylvester
  rw [hh]

theorem er (n m : ℕ) : (eulerian n m : ℂ) = (eulI n m : ℂ) := by
  rw [euler_cast]
  unfold eulI
  push_cast
  apply Finset.sum_congr rfl
  intro t ht
  have htm := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  rw [Nat.cast_sub htm]
  ring

theorem ap_min (a d k i : ℕ) (ha : 0 < a) (hk : 2 ≤ k)
    (hc : Nat.gcd a d = 1) (hi : 1 ≤ i) (hi' : i < a) :
    0 < mAP a d k i ∧ mAP a d k i % a = i ∧ RepAP a d k (mAP a d k i) ∧
    ∀ x, 0 < x → x % a = i → RepAP a d k x → mAP a d k i ≤ x := by
  let f : Fin a → Fin a := fun x => ⟨(a+d) * x.val % a,Nat.mod_lt _ ha⟩
  have hf : Function.Injective f := by
    intro x y he
    have eq : (a+d) * x.val ≡ (a+d) * y.val [MOD a] := congrArg Fin.val he
    have g : Nat.gcd a (a+d) = 1 := by rw [Nat.add_comm a d, Nat.gcd_add_self_right, hc]
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime g eq).eq_of_lt_of_lt x.isLt y.isLt)
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hf ⟨i,hi'⟩
  let p : Fin k := ⟨1,hk⟩
  let S := {n : ℕ | 0 < n ∧ n % a = i % a ∧ RepAP a d k n}
  have hne : S.Nonempty := by
    have hm : (a+d) * j.val % a = i := congrArg Fin.val hj
    have hpos : 0 < (a+d) * j.val := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,Nat.zero_mod] at hm
      omega
    refine ⟨(a+d)*j.val,hpos,hm.trans (Nat.mod_eq_of_lt hi').symm,?_⟩
    refine ⟨fun x => if x = p then j.val else 0,?_⟩
    rw [Finset.sum_eq_single p]
    · simp [p,Nat.mul_comm]
    · intro b _ hb
      simp [hb]
    · simp
  obtain ⟨hp,hm,hr⟩ := Nat.sInf_mem hne
  exact ⟨hp,hm.trans (Nat.mod_eq_of_lt hi'),hr,
    fun x hx hx' hr' => Nat.sInf_le (s:=S) ⟨hx,hx'.trans (Nat.mod_eq_of_lt hi').symm,hr'⟩⟩

theorem head_eq (a d k : ℕ) (hk : 2 ≤ k) : (arithSeq a d k).head! = a := by
  cases k with
  | zero => omega
  | succ k => rw [seq_succ, List.head!_cons]

theorem choose_min (a d k : ℕ) (ha : 0 < a) (hk : 2 ≤ k)
    (hc : Nat.gcd a d = 1) :
    IsMinRes (arithSeq a d k) (fun i => if i = 0 then 0 else mAP a d k i) := by
  refine ⟨by simp,?_⟩
  intro i hi hi'
  rw [head_eq a d k hk] at hi'
  obtain ⟨hp,hm,hr,hl⟩ := ap_min a d k i ha hk hc hi hi'
  simp only [head_eq a d k hk, if_neg (show i ≠ 0 by omega)]
  exact ⟨hp,hm,(reps _ _ _ _ ha).mpr hr,
    fun x hx hx' hr' => hl x hx hx' ((reps _ _ _ _ ha).mp hr')⟩

theorem min_eq {a d k : ℕ} (ha : 0 < a) (hk : 2 ≤ k)
    (hc : Nat.gcd a d = 1) {m : ℕ → ℕ} (h : IsMinRes (arithSeq a d k) m)
    (i : ℕ) (hi : i ∈ Finset.Icc 1 (a - 1)) : m i = mAP a d k i := by
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hp,hm,hr,hl⟩ := ap_min a d k i ha hk hc h1 (by omega)
  unfold IsMinRes at h
  rw [head_eq a d k hk] at h
  obtain ⟨hp',hm',hr',hl'⟩ := h.2 i h1 (by omega)
  exact le_antisymm (hl' _ hp hm ((reps _ _ _ _ ha).mpr hr))
    (hl _ hp' hm' ((reps _ _ _ _ ha).mp hr'))

theorem sum1 {a d k : ℕ} (ha : 0 < a) (hk : 2 ≤ k) (hc : Nat.gcd a d = 1)
    {m : ℕ → ℕ} (h : IsMinRes (arithSeq a d k) m) (r : ℕ) (z : ℂ) :
    (∑ i ∈ Finset.Icc 1 (a-1), ((m i : ℂ)^r - (i : ℂ)^r) * z^(m i)) =
    ∑ i ∈ Finset.Icc 1 (a-1), ((mAP a d k i : ℂ)^r - (i : ℂ)^r) * z^(mAP a d k i) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [min_eq ha hk hc h i hi]

theorem sum2 {a d k : ℕ} (ha : 0 < a) (hk : 2 ≤ k) (hc : Nat.gcd a d = 1)
    {m : ℕ → ℕ} (h : IsMinRes (arithSeq a d k) m) (r : ℕ) (z : ℂ) :
    (∑ i ∈ Finset.Icc 1 (a-1), (m i : ℂ)^r * z^(m i)) =
    ∑ i ∈ Finset.Icc 1 (a-1), (mAP a d k i : ℂ)^r * z^(mAP a d k i) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [min_eq ha hk hc h i hi]

theorem solution : Audit.A2567.claim_7 ↔ Audit.A2567s7.claim_1 := by
  constructor
  · intro h a d k μ z ha hd hk hc hk' hk'' hz hz' he hμ
    have hm := choose_min a d k ha hk' hc
    have r := h a d k _ z μ ha hd hc hk' hk'' hm hz hz' he hμ
    simp only [wr a d k μ z ha, er, sum1 ha hk' hc hm, sum2 ha hk' hc hm] at r
    exact r
  · intro h a d k m z μ ha hd hc hk hk' hm hz hz' he hμ
    simp only [wr a d k μ z ha, er, sum1 ha hk hc hm, sum2 ha hk hc hm]
    exact h a d k μ z ha hd (by omega) hc hk hk' hz hz' he hμ

end Sub.S2567s7
