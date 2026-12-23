import Audit.A8702
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9182

open Audit.A8702 Function
theorem stepMono36 {n : ℕ} {f : ChainMap n} (hf : Monotone f)
    (k : ℕ) : Monotone (f^[k]) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih => exact ih.comp hf

-- If no equality has occurred yet, all the earlier steps strictly
-- increase, or all strictly decrease. A chain of size n cannot fit n steps.
theorem stable36 {n : ℕ} {f : ChainMap n} (hf : Monotone f)
    (i : Fin n) : f (f^[n] i) = f^[n] i := by
  by_contra bad
  have ne (k : ℕ) (hk : k < n) : f^[k+1] i ≠ f^[k] i := by
    intro e
    apply bad
    rw [iterate_succ_apply'] at e
    have eq : f^[n] i = f^[k] i := by
      calc
        _ = f^[(n-k)+k] i := by rw [Nat.sub_add_cancel hk.le]
        _ = _ := by rw [iterate_add_apply, iterate_fixed e]
    rw [eq, e]
  rcases le_total i (f i) with hl|hr
  · have up (k : ℕ) (hk : k ≤ n) : k ≤ (f^[k] i).val := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have h : f^[k] i < f^[k+1] i :=
          lt_of_le_of_ne (stepMono36 hf k hl) (ne k hk).symm
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (Fin.lt_def.mp h))
    exact (Nat.not_le.mpr (f^[n] i).isLt) (up n le_rfl)
  · have down (k : ℕ) (hk : k ≤ n) : (f^[k] i).val + k < n := by
      induction k with
      | zero => exact i.isLt
      | succ k ih =>
        have h : f^[k+1] i < f^[k] i :=
          lt_of_le_of_ne (stepMono36 hf k hr) (ne k hk)
        have hv := Fin.lt_def.mp h
        have hp := ih (by omega)
        omega
    have := down n le_rfl
    omega

theorem prove_claim_1 : Audit.A8702.claim_1 := by
  intro n hn f h
  have hf : Monotone f := (Finset.mem_filter.mp h).2
  have absorb (i : Fin n) (k : ℕ) : f^[n] (f^[k] i) = f^[n] i := by
    rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, iterate_fixed (stable36 hf i)]
  have meet (i j : Fin n) : joined f i j ↔ f^[n] i = f^[n] j := by
    constructor
    · rintro ⟨r,s,_,_,e⟩
      exact (absorb i r).symm.trans ((congrArg (f^[n]) e).trans (absorb j s))
    · exact fun e => ⟨n,n,hn,hn,e⟩
  refine ⟨?_,?_,?_⟩
  · intro i
    have hi := stable36 hf i
    refine ⟨f^[n] i,⟨(meet _ _).mpr (iterate_fixed hi n).symm,hi⟩,?_⟩
    rintro j ⟨hj,hfix⟩
    exact (iterate_fixed hfix n).symm.trans ((meet _ _).mp hj).symm
  · intro i r hr he
    have eq : f^[n] i = i := by
      calc
        _ = f^[n+(r*n-n)] i := by rw [iterate_add_apply, absorb]
        _ = i := by
          have hnr : n ≤ r*n := by simpa using Nat.mul_le_mul_right n hr
          rw [show n+(r*n-n) = r*n by omega, iterate_mul, iterate_fixed he]
    have hh := stable36 hf i
    rwa [eq] at hh
  · intro i a b c ha hc hab hbc
    apply (meet i b).mpr
    exact le_antisymm (((meet i a).mp ha).le.trans (stepMono36 hf n hab))
      ((stepMono36 hf n hbc).trans ((meet i c).mp hc).ge)

open Audit.A8702
abbrev Seq26 (n : ℕ) := {f : ℕ → ℕ // (∀ i, n ≤ i → f i = 0) ∧ (∀ i, i < n → f i ≤ i) ∧ (∀ i j, i ≤ j → j < n → f i ≤ f j)}
private def paste26 {n : ℕ} (j : Fin (n+1)) (a : Seq26 j.val) (b : Seq26 (n-j.val)) :
    Seq26 (n+1) := by
  let f := fun i : ℕ => if n < i then 0 else if i = 0 then 0 else
    if i ≤ j.val then a.val (i-1) else j.val + 1 + b.val (i-(j.val+1))
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i hi
    exact ite_eq_left (by omega)
  · intro i hi
    unfold f
    rw [ite_eq_right (by omega : ¬ n < i)]
    split
    · omega
    split
    · exact le_trans (a.property.2.1 (i-1) (by omega)) (by omega)
    · have := b.property.2.1 (i-(j.val+1)) (by omega)
      omega
  · intro i k hik hk
    unfold f
    rw [ite_eq_right (by omega : ¬ n < i), ite_eq_right (by omega : ¬ n < k)]
    by_cases h : i = 0
    · rw [ite_eq_left h]
      exact Nat.zero_le _
    rw [ite_eq_right h,ite_eq_right (by omega : k ≠ 0)]
    by_cases hi : i ≤ j.val
    · rw [ite_eq_left hi]
      split
      · exact a.property.2.2 _ _ (by omega) (by omega)
      · have := a.property.2.1 (i-1) (by omega)
        omega
    · rw [ite_eq_right hi,ite_eq_right (by omega : ¬ k ≤ j.val)]
      exact Nat.add_le_add_left (b.property.2.2 _ _ (by omega) (by omega)) _

private theorem paste26Left {n : ℕ} (j : Fin (n+1)) (a : Seq26 j.val)
    (b : Seq26 (n-j.val)) (i : ℕ) (hi : i < j.val) :
    (paste26 j a b).val (i+1) = a.val i := by
  change (if n < i+1 then 0 else if i+1 = 0 then 0 else if i+1 ≤ j.val then _ else _) = _
  rw [ite_eq_right (by omega : ¬ n < i+1), ite_eq_right (by omega : i+1 ≠ 0), ite_eq_left (show i+1 ≤ j.val from hi), Nat.add_sub_cancel]

private theorem paste26Right {n : ℕ} (j : Fin (n+1)) (a : Seq26 j.val)
    (b : Seq26 (n-j.val)) (i : ℕ) (hi : i < n-j.val) :
    (paste26 j a b).val (j.val+1+i) = j.val + 1 + b.val i := by
  change (if n < j.val+1+i then 0 else if j.val+1+i = 0 then 0 else if j.val+1+i ≤ j.val then _ else _) = _
  rw [ite_eq_right (by omega : ¬ n < j.val+1+i), ite_eq_right (by omega : j.val+1+i ≠ 0),
    ite_eq_right (by omega : ¬ j.val+1+i ≤ j.val), Nat.add_sub_cancel_left]

private theorem paste26Le {n : ℕ} (j k : Fin (n+1))
    (a : Seq26 j.val) (b : Seq26 (n-j.val))
    (c : Seq26 k.val) (d : Seq26 (n-k.val))
    (h : paste26 j a b = paste26 k c d) : k.val ≤ j.val := by
  by_contra hn
  have e := congrArg (fun f : Seq26 (n+1) => f.val (j.val+1)) h
  change (paste26 j a b).val (j.val+1) = (paste26 k c d).val (j.val+1) at e
  have z := paste26Right j a b 0 (by omega)
  change (paste26 j a b).val (j.val+1) = j.val+1+b.val 0 at z
  rw [z,paste26Left k c d j.val (by omega)] at e
  have := c.property.2.1 j.val (by omega)
  omega

private def pack26 (n : ℕ) :
    (Σ j : Fin (n+1), Seq26 j.val × Seq26 (n-j.val)) → Seq26 (n+1) :=
  fun u => paste26 u.1 u.2.1 u.2.2

private theorem inj26 (n : ℕ) : Function.Injective (pack26 n) := by
  rintro ⟨j,a,b⟩ ⟨k,c,d⟩ h
  change paste26 j a b = paste26 k c d at h
  have e : j = k := Fin.ext (Nat.le_antisymm (paste26Le k j c d a b h.symm)
    (paste26Le j k a b c d h))
  subst k
  have ha : a = c := by
    apply Subtype.ext
    funext i
    by_cases hi : i < j.val
    · rw [← paste26Left j a b i hi, ← paste26Left j c d i hi, h]
    · rw [a.property.1 i (by omega),c.property.1 i (by omega)]
  have hb : b = d := by
    apply Subtype.ext
    funext i
    by_cases hi : i < n-j.val
    · have ht := paste26Right j a b i hi
      rw [h,paste26Right j c d i hi] at ht
      exact Nat.add_left_cancel ht.symm
    · rw [b.property.1 i (by omega),d.property.1 i (by omega)]
  subst c
  subst d
  rfl

private theorem surj26 (n : ℕ) : Function.Surjective (pack26 n) := by
  classical
  intro f
  let P := fun j : ℕ => j = n ∨ f.val (j+1) = j+1
  have hex : ∃ j, P j := ⟨n,Or.inl rfl⟩
  let j : Fin (n+1) := ⟨Nat.find hex, Nat.lt_succ_of_le (Nat.find_min' hex (Or.inl rfl))⟩
  have first : P j.val := Nat.find_spec hex
  have pre (i : ℕ) (hi : i < j.val) : f.val (i+1) ≤ i := by
    have hp : ¬ P i := Nat.find_min hex hi
    have hn : f.val (i+1) ≠ i+1 := fun e => hp (Or.inr e)
    have := f.property.2.1 (i+1) (by omega)
    omega
  let a : Seq26 j.val := ⟨fun i => if i < j.val then f.val (i+1) else 0, by
    refine ⟨fun i hi => ite_eq_right (by omega),?_,?_⟩
    · intro i hi
      simp only [ite_eq_left hi]
      exact pre i hi
    · intro i k hik hk
      simp only [ite_eq_left (by omega : i < j.val),ite_eq_left hk]
      exact f.property.2.2 _ _ (by omega) (by omega)⟩
  let b : Seq26 (n-j.val) := ⟨fun i => if i < n-j.val then f.val (j.val+1+i) - (j.val+1) else 0, by
    refine ⟨fun i hi => ite_eq_right (by omega),?_,?_⟩
    · intro i hi
      simp only [ite_eq_left hi]
      have := f.property.2.1 (j.val+1+i) (by omega)
      omega
    · intro i k hik hk
      simp only [ite_eq_left (by omega : i < n-j.val),ite_eq_left hk]
      exact Nat.sub_le_sub_right (f.property.2.2 _ _ (by omega) (by omega)) _⟩
  refine ⟨⟨j,a,b⟩,?_⟩
  change paste26 j a b = f
  apply Subtype.ext
  funext i
  by_cases hout : n < i
  · rw [(paste26 j a b).property.1 i hout,f.property.1 i hout]
  by_cases hz : i = 0
  · have := (paste26 j a b).property.2.1 i (by omega)
    have := f.property.2.1 i (by omega)
    omega
  by_cases hi : i ≤ j.val
  · have e := paste26Left j a b (i-1) (by omega)
    rw [show i-1+1=i by omega] at e
    rw [e]
    change (if i-1 < j.val then f.val (i-1+1) else 0) = _
    rw [ite_eq_left (by omega : i-1 < j.val),show i-1+1=i by omega]
  · have e := paste26Right j a b (i-(j.val+1)) (by omega)
    have add : j.val+1+(i-(j.val+1))=i := by omega
    rw [add] at e
    rw [e]
    change j.val+1+(if i-(j.val+1) < n-j.val then f.val (j.val+1+(i-(j.val+1))) - (j.val+1) else 0) = _
    rw [ite_eq_left (by omega : i-(j.val+1) < n-j.val),add]
    have hfix : f.val (j.val+1) = j.val+1 := first.resolve_left (by omega)
    have := f.property.2.2 (j.val+1) i (by omega) (by omega)
    omega

noncomputable def split26 (n : ℕ) :
    Seq26 (n+1) ≃ Σ j : Fin (n+1), Seq26 j.val × Seq26 (n-j.val) :=
  (Equiv.ofBijective (pack26 n) ⟨inj26 n, surj26 n⟩).symm

private noncomputable def toMap26 (n : ℕ) :
    Seq26 n ≃ {f // f ∈ allC n} where
  toFun s := by
    let f : ChainMap n := fun i => ⟨s.val i.val, lt_of_le_of_lt (s.property.2.1 i i.isLt) i.isLt⟩
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩⟩
    · intro i j hij
      exact s.property.2.2 i j hij j.isLt
    · intro i
      exact s.property.2.1 i i.isLt
  invFun f := by
    let s := fun i : ℕ => if h : i < n then (f.val ⟨i,h⟩).val else 0
    have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp f.property).1).2
    have hl := (Finset.mem_filter.mp f.property).2
    refine ⟨s, ?_, ?_, ?_⟩
    · intro i h
      simp [s, Nat.not_lt.mpr h]
    · intro i h
      simp only [s, dite_eq_left h]
      exact hl ⟨i,h⟩
    · intro i j h hj
      have hi := lt_of_le_of_lt h hj
      simp only [s, dite_eq_left hi, dite_eq_left hj]
      exact hm (show (⟨i,hi⟩ : Fin n) ≤ ⟨j,hj⟩ from h)
  left_inv s := by
    apply Subtype.ext
    funext i
    change (if _ : i < n then s.val i else 0) = s.val i
    by_cases h : i < n
    · simp [h]
    · simp [h, s.property.1 i (Nat.le_of_not_gt h)]
  right_inv f := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (if h : i.val < n then (f.val ⟨i.val,h⟩).val else 0) = _
    simp [i.isLt]

private noncomputable instance ft26 (n : ℕ) : Fintype (Seq26 n) :=
  Fintype.ofEquiv _ (toMap26 n).symm

private theorem count26 (n : ℕ) : Fintype.card (Seq26 n) = catalan n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [catalan_zero]
      refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ => 0, fun _ _ => rfl,
        fun i _ => Nat.zero_le i, fun _ _ _ _ => le_rfl⟩, ?_⟩
      intro s
      exact Subtype.ext (funext fun i => s.property.1 i (Nat.zero_le i))
    | succ n =>
      rw [Fintype.card_congr (split26 n), Fintype.card_sigma, catalan_succ]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.card_prod, ih i.val i.isLt, ih (n - i.val) (by omega)]

theorem prove_claim_6 : Audit.A8702.claim_6 := by
  intro n _
  rw [← Fintype.card_coe, ← Fintype.card_congr (toMap26 n), count26, catalan_eq_centralBinom_div]
  rfl

open Audit.A8702

theorem single36 (n : ℕ) : num26 allC (n+1) 1 = (allC n).card := by
  classical
  let rise : ChainMap n → ChainMap (n+1) := fun f =>
    Fin.cases (0 : Fin (n+1)) (fun i => (f i).castSucc)
  have rise0 (f : ChainMap n) : rise f 0 = 0 := by simp [rise]
  have riseS (f : ChainMap n) (i : Fin n) : rise f i.succ = (f i).castSucc := by
    simp [rise]
  unfold num26
  symm
  refine Finset.card_bij (fun f _ => rise f) ?_ ?_ ?_
  · intro f hf
    obtain ⟨ho, hle⟩ := Finset.mem_filter.mp hf
    have hm : Monotone f := (Finset.mem_filter.mp ho).2
    have strict (i : Fin n) : rise f i.succ < i.succ := by
      rw [riseS]
      exact Nat.lt_succ_of_le (Fin.le_def.mp (hle i))
    have mono : Monotone (rise f) := by
      intro i j
      induction i using Fin.cases with
      | zero =>
        intro _
        rw [rise0]
        exact Fin.zero_le _
      | succ i =>
        induction j using Fin.cases with
        | zero => intro hij; exact (Nat.not_succ_le_zero i.val (Fin.le_def.mp hij)).elim
        | succ j =>
          intro hij
          rw [riseS, riseS]
          exact Fin.le_def.mp (hm (Fin.le_def.mpr (Nat.le_of_succ_le_succ (Fin.le_def.mp hij)) : i ≤ j))
    have reg (i : Fin (n+1)) : rise f i ≤ i := by
      induction i using Fin.cases with
      | zero => exact (rise0 f).le
      | succ i => exact (strict i).le
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, mono⟩, reg⟩, ?_⟩
    have fix : (Finset.univ.filter (fun i => rise f i = i)) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      induction i using Fin.cases with
      | zero => exact ⟨fun _ => rfl, fun _ => rise0 f⟩
      | succ i => exact ⟨fun h => ((strict i).ne h).elim, fun h => (Fin.succ_ne_zero i h).elim⟩
    unfold fixedCount
    rw [fix, Finset.card_singleton]
  · intro f _ g _ h
    funext i
    have e := congrFun h i.succ
    rw [riseS, riseS] at e
    exact Fin.ext (congrArg (fun a : Fin (n+1) => a.val) e)
  · intro g hg
    obtain ⟨hC, hfix⟩ := Finset.mem_filter.mp hg
    obtain ⟨ho, hle⟩ := Finset.mem_filter.mp hC
    have hm : Monotone g := (Finset.mem_filter.mp ho).2
    have g0 : g 0 = 0 := le_antisymm (hle 0) (Fin.zero_le _)
    have strict (i : Fin n) : g i.succ < i.succ := by
      apply lt_of_le_of_ne (hle _)
      intro e
      unfold fixedCount at hfix
      have eq := Finset.card_le_one.mp hfix.le i.succ
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩) 0
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, g0⟩)
      exact Fin.succ_ne_zero i eq
    let f : ChainMap n := fun i => ⟨(g i.succ).val,
      lt_of_le_of_lt (Nat.le_of_lt_succ (Fin.lt_def.mp (strict i))) i.isLt⟩
    have mono : Monotone f := by
      intro i j hij
      exact Fin.le_def.mpr (Fin.le_def.mp (hm (Fin.le_def.mpr (Nat.succ_le_succ (Fin.le_def.mp hij)) : i.succ ≤ j.succ)))
    have reg (i : Fin n) : f i ≤ i := by
      exact Nat.le_of_lt_succ (Fin.lt_def.mp (strict i))
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, mono⟩, reg⟩, ?_⟩
    funext i
    induction i using Fin.cases with
    | zero => exact (rise0 f).trans g0.symm
    | succ i =>
      rw [riseS]
      exact Fin.ext rfl
open Audit.A8702 Filter Topology

theorem cardAll36 (n : ℕ) : (allC n).card = cat26 n := by
  cases n with
  | zero =>
    rw [← Fintype.card_coe, ← Fintype.card_congr (toMap26 0), count26, catalan_zero]
    rfl
  | succ n => exact prove_claim_6 _ (Nat.succ_pos n)

theorem catId36 (n : ℕ) : (n+1) * cat26 n = Nat.centralBinom n := by
  have eq : cat26 n = catalan n := by rw [catalan_eq_centralBinom_div]; rfl
  rw [eq, succ_mul_catalan_eq_centralBinom]

theorem ratio36 (n : ℕ) (hn : 1 ≤ n) :
    prob26 allC n 1 = (cat26 (n-1) : ℝ) / cat26 n ∧
    prob26 allC n 1 = ((n : ℝ)+1) / (2*(2*n-1)) := by
  obtain _ | k := n
  · omega
  have pos : 0 < cat26 (k+1) := by
    have h := Nat.centralBinom_pos (k+1)
    rw [← catId36] at h
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, Nat.mul_zero] at h
    exact (Nat.lt_irrefl 0) h
  have rel := Nat.succ_mul_centralBinom_succ k
  rw [← catId36, ← catId36] at rel
  have eq : (k+1+1) * cat26 (k+1) = (2*(2*k+1)) * cat26 k := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
    exact rel.trans (by rw [Nat.succ_eq_add_one]; ring)
  have eq' : ((k : ℝ)+1+1) * cat26 (k+1) = (2*(2*(k:ℝ)+1)) * cat26 k := by
    exact_mod_cast eq
  rw [prob26, single36, cardAll36, cardAll36, Nat.add_sub_cancel]
  refine ⟨rfl, ?_⟩
  rw [Nat.cast_add, Nat.cast_one]
  apply (div_eq_div_iff (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])).mpr
  linarith only [eq']

theorem prove_claim_7 : Audit.A8702.claim_7 := by
  constructor
  · intro n hn
    obtain ⟨a,b⟩ := ratio36 n hn
    refine ⟨a,b,?_⟩
    rw [(ratio36 (n+1) (by omega)).2, b, Nat.cast_add, Nat.cast_one]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  · have h : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have t : Tendsto (fun n : ℕ => (1 + 1/(n:ℝ)) / (2 * (2 - 1/(n:ℝ))))
        atTop (𝓝 ((1 + (0:ℝ)) / (2 * (2 - 0)))) :=
      (tendsto_const_nhds.add h).div
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub h)) (by norm_num)
    rw [show (1 + (0:ℝ)) / (2 * (2 - 0)) = 1 / 4 by norm_num] at t
    apply t.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [(ratio36 n hn).2]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (0:ℝ) < n := by linarith
    have hi : 1 / (n:ℝ) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
    apply (div_eq_div_iff (by linarith) (by linarith)).mpr
    field_simp

open Audit.A8702

-- At n = 5 the formula in (3.13) gives 1/3 and 8/21.
-- The displayed lower integer is 1 and cannot be a mode.
theorem refute_claim_12 : ¬ Audit.A8702.claim_12 := by
  intro h
  have hm := (h.2.1 5 (by decide)).1.2.2 2 (by decide) (by decide)
  have hs : 3 = Nat.sqrt (1+2*5) := Nat.eq_sqrt.mpr (by decide)
  rw [show lowerMode 5 = 1 by unfold lowerMode; rw [← hs]] at hm
  rw [h.1 5 2 (by decide) (by decide), h.1 5 1 (by decide) (by decide)] at hm
  norm_num [falling26, Finset.prod_range_succ] at hm

end Sub.S9182
