import Audit.A8702
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9189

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

theorem idem36 (n : ℕ) (hn : 1 ≤ n) : idem26 n = 2^(n-1) := by
  classical
  let z : Fin n := ⟨0, hn⟩
  have bot (x : Fin n) : z ≤ x := Nat.zero_le x.val
  let U : Finset (Fin n) := Finset.univ.erase z
  let seg (s : Finset (Fin n)) (x : Fin n) := (insert z s).filter (fun y => y ≤ x)
  have nonempty (s : Finset (Fin n)) (x : Fin n) : (seg s x).Nonempty :=
    ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, bot x⟩⟩
  let floorMap (s : Finset (Fin n)) : ChainMap n := fun x =>
    (seg s x).max' (nonempty s x)
  have spec (s : Finset (Fin n)) (x : Fin n) :
      floorMap s x ∈ insert z s ∧ floorMap s x ≤ x :=
    Finset.mem_filter.mp ((seg s x).max'_mem (nonempty s x))
  have bound (s : Finset (Fin n)) (x y : Fin n) (hy : y ∈ insert z s) (h : y ≤ x) :
      y ≤ floorMap s x :=
    (seg s x).le_max' y (Finset.mem_filter.mpr ⟨hy, h⟩)
  have fix (s : Finset (Fin n)) (x : Fin n) : floorMap s x = x ↔ x ∈ insert z s := by
    constructor
    · intro h
      exact h ▸ (spec s x).1
    · intro hx
      exact le_antisymm (spec s x).2 (bound s x x hx le_rfl)
  have mono (s : Finset (Fin n)) : Monotone (floorMap s) := by
    intro x y h
    exact bound s y _ (spec s x).1 ((spec s x).2.trans h)
  have decode (s : Finset (Fin n)) (hs : s ∈ U.powerset) (x : Fin n) :
      x ∈ s ↔ x ≠ z ∧ floorMap s x = x := by
    constructor
    · intro hx
      exact ⟨(Finset.mem_erase.mp (Finset.mem_powerset.mp hs hx)).1,
        (fix s x).mpr (Finset.mem_insert_of_mem hx)⟩
    · rintro ⟨hx,h⟩
      exact (Finset.mem_insert.mp ((fix s x).mp h)).resolve_left hx
  have count : U.powerset.card = 2^(n-1) := by
    rw [Finset.card_powerset]
    unfold U
    rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
  unfold idem26
  rw [← count]
  symm
  refine Finset.card_bij (fun s _ => floorMap s) ?_ ?_ ?_
  · intro s _
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, mono s⟩, fun x => (spec s x).2⟩, ?_⟩
    intro x
    exact (fix s _).mpr (spec s x).1
  · intro s hs t ht eq
    ext x
    rw [decode s hs x, decode t ht x, eq]
  · intro f hf
    obtain ⟨hc, hi⟩ := Finset.mem_filter.mp hf
    obtain ⟨ho, hr⟩ := Finset.mem_filter.mp hc
    have hm : Monotone f := (Finset.mem_filter.mp ho).2
    let s := U.filter (fun x => f x = x)
    refine ⟨s, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    funext x
    have fx : f x ∈ insert z s := by
      by_cases hz : f x = z
      · exact Finset.mem_insert.mpr (Or.inl hz)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hz, Finset.mem_univ _⟩, hi x⟩))
    apply le_antisymm _ (bound s x (f x) fx (hr x))
    rcases Finset.mem_insert.mp (spec s x).1 with h | h
    · rw [h]
      exact bot _
    · exact (Finset.mem_filter.mp h).2.ge.trans (hm (spec s x).2)
theorem wallis36 (n : ℕ) : Real.Wallis.W n =
    ((4:ℝ)^n)^2 / ((2*(n:ℝ)+1) * (Nat.centralBinom n : ℝ)^2) := by
  have hfac : (Nat.factorial (2*n) : ℝ) =
      (Nat.centralBinom n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial n n).symm
  have hpow : (2:ℝ)^(4*n) = ((4:ℝ)^n)^2 := by
    rw [pow_mul (2:ℝ) 4 n, ← pow_mul (4:ℝ) n 2, Nat.mul_comm n 2, pow_mul (4:ℝ) 2 n]
    norm_num
  have hpos : 0 < (Nat.centralBinom n : ℝ) := by exact_mod_cast Nat.centralBinom_pos n
  rw [Real.Wallis.W_eq_factorial_ratio]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [hfac, hpow]
  ring
open Filter Topology

theorem climit36 : Tendsto (fun n : ℕ =>
    (4:ℝ)^n / ((Nat.centralBinom n : ℝ) * Real.sqrt (Real.pi*n))) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have t : Tendsto (fun n : ℕ => Real.Wallis.W n * (2 + 1 / (n:ℝ)) / Real.pi)
      atTop (𝓝 (Real.pi / 2 * (2 + 0) / Real.pi)) :=
    (Real.Wallis.tendsto_W_nhds_pi_div_two.mul (tendsto_const_nhds.add h)).div_const _
  rw [add_zero, div_mul_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0), div_self Real.pi_ne_zero] at t
  have ts := t.sqrt
  rw [Real.sqrt_one] at ts
  apply ts.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc : (0:ℝ) < Nat.centralBinom n := by exact_mod_cast Nat.centralBinom_pos n
  have hp := Real.pi_pos
  have ratio : 2 + 1 / (n:ℝ) = (2 * n + 1) / (n:ℝ) := by
    rw [add_div, mul_div_cancel_right₀ _ hn'.ne']
  have he : Real.Wallis.W n * (2 + 1 / (n:ℝ)) / Real.pi =
      ((4:ℝ)^n / ((Nat.centralBinom n : ℝ) * Real.sqrt (Real.pi*n)))^2 := by
    rw [wallis36, ratio, div_pow, mul_pow, Real.sq_sqrt (mul_pos hp hn').le]
    field_simp
  rw [he, Real.sqrt_sq (by positivity)]
open Audit.A8702 Filter Topology
theorem prove_claim_14 : Audit.A8702.claim_14 := by
  refine ⟨idem36, climit36.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : (allC n).card = catalan n := by
    rw [← Fintype.card_coe, ← Fintype.card_congr (toMap26 n), count26]
  have hb : (0 : ℝ) < Nat.centralBinom n := by exact_mod_cast Nat.centralBinom_pos n
  have hc : (0 : ℝ) < catalan n := by
    rw [← succ_mul_catalan_eq_centralBinom, Nat.cast_mul] at hb
    exact pos_of_mul_pos_right hb (by positivity)
  have he : (Nat.centralBinom n : ℝ) = (n+1:ℝ)*catalan n := by
    rw [← succ_mul_catalan_eq_centralBinom, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hs : 0 < Real.sqrt (Real.pi * n) := by positivity
  have ht : (2:ℝ)^(n-1) * 2^(n+1) = 4^n := by
    rw [← pow_add, show n-1+(n+1) = 2*n by omega, pow_mul]
    norm_num
  rw [idem36 n hn,ha,he,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  nlinarith only [ht]

end Sub.S9189
