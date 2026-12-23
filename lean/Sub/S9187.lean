import Audit.A8702
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9187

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

open Audit.A8702

noncomputable def fx36 {n : ℕ} (s : Seq26 n) := fixedCount ((toMap26 n s).val)

theorem pasteFix36 {n : ℕ} (j : Fin (n+1)) (a : Seq26 j.val) (b : Seq26 (n-j.val)) :
    fx36 (paste26 j a b) = 1 + fx36 b := by
  let F := fun {k : ℕ} (s : Seq26 k) =>
    Finset.univ.filter (fun i : Fin k => (toMap26 k s).val i = i)
  have fixed {k : ℕ} (s : Seq26 k) (i : Fin k) : i ∈ F s ↔ s.val i.val = i.val := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  have hz : (0 : Fin (n+1)) ∈ F (paste26 j a b) := by
    apply (fixed _ _).mpr
    change (paste26 j a b).val 0 = 0
    exact Nat.eq_zero_of_le_zero ((paste26 j a b).property.2.1 0 (Nat.zero_lt_succ _))
  let jump (i : Fin (n-j.val)) : Fin (n+1) := ⟨j.val + 1 + i.val, by omega⟩
  change (F (paste26 j a b)).card = 1 + (F b).card
  rw [← Finset.card_erase_add_one hz, Nat.add_comm 1]
  congr 1
  symm
  refine Finset.card_bij (fun i _ => jump i) ?_ ?_ ?_
  · intro i hi
    refine Finset.mem_erase.mpr ⟨?_, (fixed _ _).mpr ?_⟩
    · intro e
      have h : j.val + 1 + i.val = 0 := congrArg Fin.val e
      omega
    · change (paste26 j a b).val (j.val + 1 + i.val) = j.val + 1 + i.val
      rw [paste26Right j a b i.val i.isLt, (fixed b i).mp hi]
  · intro i _ k _ eq
    have h : j.val + 1 + i.val = j.val + 1 + k.val := congrArg Fin.val eq
    exact Fin.ext (Nat.add_left_cancel h)
  · intro k hk
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hk
    have hpos : k.val ≠ 0 := fun e => hne (Fin.ext e)
    have h := (fixed _ _).mp hmem
    have hb : j.val < k.val := by
      by_contra bad
      have he := paste26Left j a b (k.val - 1) (by omega)
      rw [show k.val - 1 + 1 = k.val by omega, h] at he
      have := a.property.2.1 (k.val - 1) (by omega)
      omega
    let i : Fin (n-j.val) := ⟨k.val - (j.val + 1), by omega⟩
    have hi : j.val + 1 + i.val = k.val := by dsimp [i]; omega
    refine ⟨i, (fixed _ _).mpr ?_, Fin.ext hi⟩
    have he := paste26Right j a b i.val i.isLt
    rw [hi,h] at he
    exact Nat.add_left_cancel (he.symm.trans hi.symm)
noncomputable def S36 (n : ℕ) := ∑ s : Seq26 n, fx36 s

theorem rec36 (n : ℕ) : S36 (n+1) =
    ∑ i : Fin (n+1), catalan i.val * (catalan (n-i.val) + S36 (n-i.val)) := by
  calc
    S36 (n+1) = ∑ u : (Σ j : Fin (n+1), Seq26 j.val × Seq26 (n-j.val)),
        (1 + fx36 u.2.2) := by
      unfold S36
      symm
      refine Fintype.sum_equiv (split26 n).symm _ _ ?_
      rintro ⟨j,a,b⟩
      exact (pasteFix36 j a b).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_prod_type]
      change (∑ _a : Seq26 i.val, ∑ b : Seq26 (n-i.val), (1 + fx36 b)) = _
      unfold S36
      rw [Finset.sum_const, Finset.card_univ, count26, smul_eq_mul,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, count26,
        smul_eq_mul, mul_one]
open Audit.A8702

theorem closed36 (n : ℕ) : catalan n + S36 n = catalan (n+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have hz : S36 0 = 0 := by
        unfold S36
        apply Finset.sum_eq_zero
        intro s _
        simp [fx36, fixedCount]
      rw [hz, Nat.add_zero, catalan_zero, catalan_one]
    | succ n =>
      have h := catalan_succ (n+1)
      rw [Fin.sum_univ_castSucc] at h
      simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, catalan_zero, Nat.mul_one] at h
      rw [rec36 n, h, Nat.add_comm (catalan (n+1))]
      apply congrArg (fun t => t + catalan (n+1))
      apply Finset.sum_congr rfl
      intro i _
      rw [ih (n-i.val) (by omega), show n+1-i.val = n-i.val+1 by omega]
open Audit.A8702

theorem prove_claim_8 : Audit.A8702.claim_8 := by
  intro n _
  have card : (allC n).card = catalan n := by
    rw [← Fintype.card_coe, ← Fintype.card_congr (toMap26 n), count26]
  have total : (∑ f ∈ allC n, fixedCount f) = S36 n := by
    calc
      _ = ∑ f : {f // f ∈ allC n}, fixedCount f.val :=
        (Finset.sum_attach (allC n) (fun f => fixedCount f)).symm
      _ = _ := (Fintype.sum_equiv (toMap26 n) (fun s => fx36 s)
        (fun f => fixedCount f.val) (fun _ => rfl)).symm
  have pos : 0 < catalan n := by
    have h := Nat.centralBinom_pos n
    rw [← succ_mul_catalan_eq_centralBinom] at h
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, Nat.mul_zero] at h
    exact (Nat.lt_irrefl 0) h
  have rel := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at rel
  have eq : (n+1+1) * catalan (n+1) = (2*(2*n+1)) * catalan n := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
    exact rel.trans (by rw [Nat.succ_eq_add_one]; ring)
  rw [← closed36 n] at eq
  have eq' : ((n : ℝ)+1+1) * ((catalan n : ℝ) + S36 n) =
      (2*(2*(n:ℝ)+1)) * catalan n := by exact_mod_cast eq
  unfold meanComp avg26
  rw [← Nat.cast_sum, total, card]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  linarith only [eq']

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

open Audit.A8702

noncomputable def D36 (n k : ℕ) : ℕ :=
  ∑ s : Seq26 n, if fx36 s = k then 1 else 0

theorem drec36 (n k : ℕ) : D36 (n+1) (k+1) =
    ∑ j : Fin (n+1), catalan j.val * D36 (n-j.val) k := by
  calc
    D36 (n+1) (k+1) = ∑ u : (Σ j : Fin (n+1), Seq26 j.val × Seq26 (n-j.val)),
        (if fx36 u.2.2 = k then (1 : ℕ) else 0) := by
      unfold D36
      symm
      refine Fintype.sum_equiv (split26 n).symm _ _ ?_
      rintro ⟨j,a,b⟩
      change (if fx36 b = k then (1 : ℕ) else 0) =
        (if fx36 (paste26 j a b) = k+1 then 1 else 0)
      simp only [pasteFix36, show 1 + fx36 b = k+1 ↔ fx36 b = k by omega]
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_prod_type]
      change (∑ _a : Seq26 i.val, D36 (n-i.val) k) = _
      rw [Finset.sum_const, Finset.card_univ, count26, smul_eq_mul]

theorem deq36 (n k : ℕ) : D36 n k = num26 allC n k := by
  calc
    D36 n k = ∑ f : {f // f ∈ allC n}, (if fixedCount f.val = k then (1 : ℕ) else 0) := by
      unfold D36
      exact Fintype.sum_equiv (toMap26 n) _ _ (fun _ => rfl)
    _ = num26 allC n k := by
      unfold num26
      rw [Finset.card_filter, Finset.univ_eq_attach]
      exact Finset.sum_attach (allC n) (fun f => if fixedCount f = k then (1 : ℕ) else 0)

open Audit.A8702

theorem fixedEmpty36 (f : ChainMap 0) : fixedCount f = 0 := by
  unfold fixedCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro i
  exact Fin.elim0 i

theorem zeroD36 (n : ℕ) : D36 n 0 = if n = 0 then 1 else 0 := by
  rw [deq36]
  unfold num26
  cases n with
  | zero =>
    rw [Finset.filter_eq_self.mpr (show ∀ f ∈ allC 0, fixedCount f = 0 from fun f _ => fixedEmpty36 f)]
    rw [← Fintype.card_coe, ← Fintype.card_congr (toMap26 0), count26, catalan_zero]
    rfl
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n)]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro f h
    obtain ⟨hf,h0⟩ := Finset.mem_filter.mp h
    have e : f 0 = 0 := le_antisymm ((Finset.mem_filter.mp hf).2 0) (Fin.zero_le _)
    have pos : 0 < fixedCount f := Finset.card_pos.mpr
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩⟩
    exact pos.ne' h0

theorem emptyD36 (k : ℕ) : D36 0 (k+1) = 0 := by
  rw [deq36]
  unfold num26
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro f h
  exact Nat.succ_ne_zero k ((Finset.mem_filter.mp h).2.symm.trans (fixedEmpty36 f))

theorem oneD36 (n : ℕ) : D36 (n+1) 1 = catalan n := by
  rw [deq36, single36, ← Fintype.card_coe, ← Fintype.card_congr (toMap26 n), count26]

theorem drop36 (n k : ℕ) :
    D36 (n+1+1) (k+1+1) = ∑ j : Fin (n+1), catalan j.val * D36 (n-j.val+1) (k+1) := by
  rw [drec36 (n+1) (k+1), Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Nat.sub_self, emptyD36, mul_zero, add_zero, Fin.val_castSucc]
  apply Finset.sum_congr rfl
  intro i _
  rw [show n + 1 - i.val = n - i.val + 1 by omega]

theorem firstRow36 (k : ℕ) : D36 1 (k+1+1) = 0 := by
  change D36 (0+1) (k+1+1) = 0
  rw [drec36 0 (k+1)]
  apply Finset.sum_eq_zero
  intro i _
  rw [Nat.zero_sub, emptyD36, mul_zero]

theorem diff36 (n k : ℕ) : D36 (n+1) (k+2) + D36 n k = D36 (n+1) (k+1) := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero =>
      rw [firstRow36 0, zeroD36, oneD36, catalan_zero, ite_eq_left rfl, zero_add]
    | succ n =>
      rw [drop36 n 0, zeroD36, oneD36 (n+1), catalan_succ n]
      rw [ite_eq_right (Nat.succ_ne_zero n), add_zero]
      apply Finset.sum_congr rfl
      intro i _
      rw [oneD36]
  | succ k ih =>
    cases n with
    | zero =>
      rw [firstRow36 (k+1), emptyD36, firstRow36 k, add_zero]
    | succ n =>
      rw [drop36 n (k+1), drec36 n k, drop36 n k, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Nat.mul_add]
      exact congrArg (fun z => catalan i.val * z) (ih (n-i.val))

noncomputable def F36 (n k : ℕ) : ℝ :=
  (k : ℝ) / (2*(n:ℝ)-k) * (Nat.choose (2*n-k) n : ℝ)

theorem fdiff36 (n k : ℕ) (hk : k+2 ≤ n+1) :
    F36 (n+1) (k+2) + F36 n k = F36 (n+1) (k+1) := by
  have hd : 0 < 2 * (n : ℝ) - k := by
    apply sub_pos.mpr
    exact_mod_cast (show k < 2*n by omega)
  have he : (2 * (n : ℝ) - k + 1) * ((2*n-k).choose n : ℝ) =
      (((2*n-k).choose n : ℝ) + ((2*n-k).choose (n+1) : ℝ)) * ((n : ℝ)+1) := by
    have h := Nat.add_one_mul_choose_eq (2*n-k) n
    rw [Nat.choose_succ_succ'] at h
    have hh := congrArg (fun x : ℕ => (x : ℝ)) h
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_sub (show k ≤ 2*n by omega)] using hh
  unfold F36
  rw [show 2*(n+1)-(k+2) = 2*n-k by omega,
      show 2*(n+1)-(k+1) = 2*n-k+1 by omega, Nat.choose_succ_succ' (2*n-k) n]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [show 2*((n : ℝ)+1)-((k : ℝ)+2) = 2*n-k by ring,
      show 2*((n : ℝ)+1)-((k : ℝ)+1) = 2*n-k+1 by ring]
  have hd' : 0 < 2 * (n : ℝ) - k + 1 := by linarith
  field_simp
  linear_combination -2 * he

open Audit.A8702
theorem fone36 (n : ℕ) : F36 (n+1) 1 = catalan n := by
  have h := Nat.add_one_mul_choose_eq (2*n) n
  rw [show (2*n).choose n = (n+1)*catalan n from
    (succ_mul_catalan_eq_centralBinom n).symm] at h
  have h' : (2*n+1)*catalan n = (2*n+1).choose (n+1) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n)
    rw [← h, Nat.succ_eq_add_one]
    ring
  unfold F36
  rw [show 2*(n+1)-1 = 2*n+1 by omega, ← h']
  push_cast
  rw [show 2*((n:ℝ)+1)-1 = 2*n+1 by ring]
  field_simp

theorem dformula36 (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) : (D36 n k : ℝ) = F36 n k := by
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    cases k with
    | zero => simp [zeroD36, hn.ne', F36]
    | succ k =>
      cases n with
      | zero => omega
      | succ n =>
        cases k with
        | zero => rw [oneD36, fone36]
        | succ k =>
          have h : (D36 (n+1) (k+2) : ℝ) + D36 n k = D36 (n+1) (k+1) := by
            exact_mod_cast diff36 n k
          rw [ih k (by omega) n (by omega) (by omega),
            ih (k+1) (by omega) (n+1) (by omega) (by omega)] at h
          exact add_right_cancel (h.trans (fdiff36 n k hk).symm)

theorem prove_claim_9 : Audit.A8702.claim_9 := by
  intro n k h hk
  rw [← deq36]
  exact dformula36 n k (by omega) hk

theorem sizeAux36 : Audit.A8702.claim_6 := by
  intro n _
  rw [← Fintype.card_coe, ← Fintype.card_congr (toMap26 n), count26, catalan_eq_centralBinom_div]
  rfl

open Audit.A8702 Filter Topology

theorem cardAll36 (n : ℕ) : (allC n).card = cat26 n := by
  cases n with
  | zero =>
    rw [← Fintype.card_coe, ← Fintype.card_congr (toMap26 0), count26, catalan_zero]
    rfl
  | succ n => exact sizeAux36 _ (Nat.succ_pos n)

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

theorem ratioAux36 : Audit.A8702.claim_7 := by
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

theorem prstep36 (n k : ℕ) (hk : 1 ≤ k) (h : k < n) :
    prob26 allC n (k+1) * (k:ℝ) * (2*(n:ℝ)-k-1) =
      prob26 allC n k * ((k:ℝ)+1) * ((n:ℝ)-k) := by
  have he : ((2*n-(k+1)).choose n : ℝ) * (2*(n:ℝ)-k) =
      ((2*n-k).choose n : ℝ) * ((n:ℝ)-k) := by
    have t := Nat.choose_mul_succ_eq (2*n-(k+1)) n
    rw [show 2*n-(k+1)+1 = 2*n-k by omega, show 2*n-k-n = n-k by omega] at t
    have hh := congrArg (fun x : ℕ => (x : ℝ)) t
    simpa only [Nat.cast_mul, Nat.cast_sub (show k ≤ 2*n by omega),
      Nat.cast_sub h.le, Nat.cast_ofNat] using hh
  have hp : (k:ℝ) + 1 < 2 * (n:ℝ) := by
    exact_mod_cast (show k + 1 < 2*n by omega)
  have hd : 2*(n:ℝ)-k ≠ 0 := by linarith
  have hs : 2*(n:ℝ)-k-1 ≠ 0 := by linarith
  have hr : (num26 allC n (k+1) : ℝ) * (k:ℝ) * (2*(n:ℝ)-k-1) =
      (num26 allC n k : ℝ) * ((k:ℝ)+1) * ((n:ℝ)-k) := by
    rw [prove_claim_9 n (k+1) (by omega) h, prove_claim_9 n k hk h.le,
      Nat.cast_add, Nat.cast_one, show 2*(n:ℝ)-((k:ℝ)+1) = 2*(n:ℝ)-k-1 by ring]
    calc
      _ = (((k:ℝ)+1) / (2*(n:ℝ)-k-1) * (2*(n:ℝ)-k-1)) * k *
          ((2*n-(k+1)).choose n : ℝ) := by ring
      _ = ((k:ℝ)+1) * k * ((2*n-(k+1)).choose n : ℝ) := by rw [div_mul_cancel₀ _ hs]
      _ = ((k:ℝ)+1) * ((k:ℝ) / (2*(n:ℝ)-k) * (2*(n:ℝ)-k)) *
          ((2*n-(k+1)).choose n : ℝ) := by rw [div_mul_cancel₀ _ hd]
      _ = ((k:ℝ)+1) * ((k:ℝ) / (2*(n:ℝ)-k)) * (((2*n-k).choose n : ℝ) * ((n:ℝ)-k)) := by
        rw [← he]
        ring
      _ = _ := by ring
  unfold prob26
  simp only [div_mul_eq_mul_div, hr]

open Audit.A8702

theorem start36 (n : ℕ) (hn : 2 < n) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 3 → mass26 k < prob26 allC n k) ∧
    (4 ≤ n → prob26 allC n 4 < mass26 4) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have hp : 0 < 2 * (2 * (n:ℝ) - 1) := by linarith
  have h1 := (eq_div_iff hp.ne').mp (ratioAux36.1 n (by omega)).2.1
  have h2 := prstep36 n 1 (by decide) (by omega)
  have h3 := prstep36 n 2 (by decide) hn
  norm_num at h2 h3
  have same : prob26 allC n 2 = prob26 allC n 1 := by
    apply mul_right_cancel₀ (show 2 * (n:ℝ) - 2 ≠ 0 by linarith)
    linarith only [h2]
  rw [same] at h3
  let d := 2 * (2 * (n:ℝ) - 3) * (2 * (2 * (n:ℝ) - 1))
  have hd : 0 < d :=
    mul_pos (mul_pos (by norm_num) (by linarith)) hp
  have p3 : prob26 allC n 3 * d = 3 * ((n:ℝ) - 2) * ((n:ℝ) + 1) := by
    dsimp only [d]
    linarith only [congrArg (fun x : ℝ => x * (2 * (2 * (n:ℝ) - 1))) h3,
      congrArg (fun x : ℝ => x * 3 * ((n:ℝ) - 2)) h1]
  constructor
  · have first : (1:ℝ) / 4 < prob26 allC n 1 := by
      refine lt_of_mul_lt_mul_right ?_ hp.le
      linarith only [h1]
    intro k hk hk'
    interval_cases k
    · norm_num [mass26]
      linarith only [first]
    · rw [same]
      norm_num [mass26]
      linarith only [first]
    · refine lt_of_mul_lt_mul_right ?_ hd.le
      norm_num [mass26]
      dsimp only [d] at p3 ⊢
      linarith only [p3, hn']
  · intro h4
    have hs := prstep36 n 3 (by decide) (by omega)
    norm_num at hs
    have p4 : prob26 allC n 4 * d = 2 * ((n:ℝ) + 1) * ((n:ℝ) - 3) := by
      apply mul_right_cancel₀ (show (n:ℝ) - 2 ≠ 0 by linarith)
      linarith only [congrArg (fun x : ℝ => x * d) hs,
        congrArg (fun x : ℝ => x * ((n:ℝ) - 3)) p3]
    refine lt_of_mul_lt_mul_right ?_ hd.le
    norm_num [mass26]
    dsimp only [d] at p4 ⊢
    linarith only [p4]

open Audit.A8702
theorem prove_claim_11 : Audit.A8702.claim_11 := by
  intro n hn
  refine ⟨(start36 n hn).1, ?_⟩
  intro k hk
  by_cases hkn : n < k
  · have hem : (allC n).filter (fun f => fixedCount f = k) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      have hh : fixedCount f ≤ n := by
        unfold fixedCount
        exact (Finset.card_filter_le _ _).trans (by simp)
      exact (not_le_of_gt hkn) ((Finset.mem_filter.mp hf).2 ▸ hh)
    unfold prob26 num26 mass26
    rw [hem, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  have le : k ≤ n := le_of_not_gt hkn
  clear hkn
  induction k, hk using Nat.le_induction with
  | base => exact (start36 n hn).2 le
  | succ k hk ih =>
    have lt : k < n := le
    have h := ih lt.le
    have eq := prstep36 n k (by omega) lt
    have p : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    have l : (k : ℝ) < n := by exact_mod_cast lt
    have z : 0 < 2*(n : ℝ)-k-1 := by linarith
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (k:ℝ) * (2*(n:ℝ)-k-1) by positivity)
    rw [← mul_assoc,eq]
    have h' := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right h (show 0 < (k:ℝ)+1 by positivity)) (sub_pos.mpr l)
    apply h'.trans
    unfold mass26
    rw [pow_succ (2:ℝ) (k+1), Nat.cast_add, Nat.cast_one]
    field_simp
    nlinarith

end Sub.S9187
