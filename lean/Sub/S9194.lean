import Audit.A8702
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Data.Sym.Card
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Central
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9194

open Audit.A8702

theorem ocount36 (n : ℕ) : (allO n).card = Nat.multichoose n n := by
  let encode : ↥(allO n) → Sym (Fin n) n := fun f =>
    ⟨↑(List.ofFn f.val), by simp⟩
  have sorted (f : ↥(allO n)) : (List.ofFn f.val).SortedLE := by
    have hf : Monotone f.val := (Finset.mem_filter.mp f.property).2
    exact hf.sortedLE_ofFn
  have inj : Function.Injective encode := by
    intro f g he
    have eq : (List.ofFn f.val : Multiset (Fin n)) = ↑(List.ofFn g.val) :=
      congrArg Sym.toMultiset he
    exact Subtype.ext (List.ofFn_injective
      (List.Perm.eq_of_sortedLE (sorted f) (sorted g) (Multiset.coe_eq_coe.mp eq)))
  have surj : Function.Surjective encode := by
    intro s
    let l := (s : Multiset (Fin n)).sort (· ≤ ·)
    have hl : l.length = n :=
      (Multiset.length_sort (s := (s : Multiset (Fin n))) (· ≤ ·)).trans s.property
    let f : Fin n → Fin n := fun i => l.get (Fin.cast hl.symm i)
    have hf : List.ofFn f = l :=
      (List.ofFn_congr hl l.get).symm.trans (List.ofFn_get l)
    have mon : Monotone f := by
      apply List.sortedLE_ofFn_iff.mp
      rw [hf]
      exact (Multiset.pairwise_sort _ _).sortedLE
    refine ⟨⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mon⟩⟩, ?_⟩
    apply Sym.ext
    change (List.ofFn f : Multiset (Fin n)) = (s : Multiset (Fin n))
    rw [hf]
    exact Multiset.sort_eq _ _
  rw [← Sym.card_sym_fin_eq_multichoose, ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.ofBijective encode ⟨inj, surj⟩)

abbrev Mono36 (n : ℕ) := {f : Fin n → Fin (n+1) // Monotone f}

theorem sort36 (n : ℕ) : Nat.card (Mono36 n) = Nat.centralBinom n := by
  let encode : Mono36 n → Sym (Fin (n+1)) n := fun f =>
    ⟨↑(List.ofFn f.val), by simp⟩
  have sorted (f : Mono36 n) : (List.ofFn f.val).SortedLE := by
    have hf : Monotone f.val := f.property
    exact hf.sortedLE_ofFn
  have inj : Function.Injective encode := by
    intro f g he
    have eq : (List.ofFn f.val : Multiset (Fin (n+1))) = ↑(List.ofFn g.val) :=
      congrArg Sym.toMultiset he
    exact Subtype.ext (List.ofFn_injective
      (List.Perm.eq_of_sortedLE (sorted f) (sorted g) (Multiset.coe_eq_coe.mp eq)))
  have surj : Function.Surjective encode := by
    intro s
    let l := (s : Multiset (Fin (n+1))).sort (· ≤ ·)
    have hl : l.length = n :=
      (Multiset.length_sort (s := (s : Multiset (Fin (n+1)))) (· ≤ ·)).trans s.property
    let f : Fin n → Fin (n+1) := fun i => l.get (Fin.cast hl.symm i)
    have hf : List.ofFn f = l :=
      (List.ofFn_congr hl l.get).symm.trans (List.ofFn_get l)
    have mon : Monotone f := by
      apply List.sortedLE_ofFn_iff.mp
      rw [hf]
      exact (Multiset.pairwise_sort _ _).sortedLE
    refine ⟨⟨f, mon⟩, ?_⟩
    apply Sym.ext
    change (List.ofFn f : Multiset (Fin (n+1))) = (s : Multiset (Fin (n+1)))
    rw [hf]
    exact Multiset.sort_eq _ _
  rw [Nat.card_congr (Equiv.ofBijective encode ⟨inj, surj⟩), Nat.card_eq_fintype_card,
    Sym.card_sym_fin_eq_multichoose, Nat.multichoose_eq, Nat.centralBinom_eq_two_mul_choose,
    show n + 1 + n - 1 = 2 * n by omega]

open Audit.A8702

noncomputable def mark36 {n : ℕ} (j : Fin (n+1)) :
    {f : ChainMap (n+1) // Monotone f ∧ f j = j} ≃ Mono36 j.val × Mono36 (n-j.val) := by
  let L : Fin j.val → Fin (n+1) := fun i => ⟨i.val, by omega⟩
  let R : Fin (n-j.val) → Fin (n+1) := fun i => ⟨j.val+1+i.val, by omega⟩
  have ll (i : Fin j.val) : L i < j := i.isLt
  have rr (i : Fin (n-j.val)) : j < R i := by
    change j.val < j.val+1+i.val
    omega
  let cut (f : {f : ChainMap (n+1) // Monotone f ∧ f j = j}) :
      Mono36 j.val × Mono36 (n-j.val) := by
    have le (i : Fin j.val) : (f.val (L i)).val < j.val+1 := by
      have h := f.property.1 (ll i).le
      rw [f.property.2] at h
      exact Nat.lt_succ_of_le (Fin.le_def.mp h)
    have re (i : Fin (n-j.val)) : (f.val (R i)).val - j.val < n-j.val+1 := by omega
    refine (⟨fun i => ⟨(f.val (L i)).val, le i⟩, ?_⟩,
      ⟨fun i => ⟨(f.val (R i)).val - j.val, re i⟩, ?_⟩)
    · intro i k h
      exact f.property.1 (show L i ≤ L k from h)
    · intro i k h
      have hr : R i ≤ R k := Nat.add_le_add_left (Fin.le_def.mp h) _
      exact Nat.sub_le_sub_right (Fin.le_def.mp (f.property.1 hr)) _
  let val (p : Mono36 j.val × Mono36 (n-j.val)) (x : Fin (n+1)) : ℕ :=
    if h : x.val < j.val then (p.1.val ⟨x.val,h⟩).val
    else if h : j.val < x.val then
      j.val + (p.2.val ⟨x.val-(j.val+1), by omega⟩).val
    else j.val
  have bound (p : Mono36 j.val × Mono36 (n-j.val)) (x : Fin (n+1)) : val p x < n+1 := by
    unfold val
    split
    · omega
    split <;> omega
  have mid (p : Mono36 j.val × Mono36 (n-j.val)) : val p j = j.val := by
    simp [val]
  have mono (p : Mono36 j.val × Mono36 (n-j.val)) : Monotone (val p) := by
    intro x y hxy
    unfold val
    split
    · split
      · exact Fin.le_def.mp (p.1.property (show (⟨x.val, by omega⟩ : Fin j.val) ≤
          ⟨y.val, by omega⟩ from hxy))
      · split <;> omega
    · split
      · split
        · omega
        · split
          · apply Nat.add_le_add_left
            exact Fin.le_def.mp (p.2.property (show
              (⟨x.val-(j.val+1), by omega⟩ : Fin (n-j.val)) ≤
              ⟨y.val-(j.val+1), by omega⟩ from Nat.sub_le_sub_right (Fin.le_def.mp hxy) _))
          · omega
      · split
        · omega
        · split <;> omega
  let join (p : Mono36 j.val × Mono36 (n-j.val)) :
      {f : ChainMap (n+1) // Monotone f ∧ f j = j} :=
    ⟨fun x => ⟨val p x, bound p x⟩, fun _ _ h => mono p h, Fin.ext (mid p)⟩
  refine ⟨cut, join, ?_, ?_⟩
  · intro f
    apply Subtype.ext
    funext x
    apply Fin.ext
    change val (cut f) x = (f.val x).val
    unfold val
    split
    · rename_i hx
      exact congrArg (fun t => (f.val t).val) (show L ⟨x.val,hx⟩ = x from Fin.ext rfl)
    · split
      · rename_i hx
        let i : Fin (n-j.val) := ⟨x.val-(j.val+1), by omega⟩
        have eq : R i = x := by
          apply Fin.ext
          change j.val+1+(x.val-(j.val+1)) = x.val
          omega
        have low := f.property.1 (show j ≤ x by omega)
        rw [f.property.2] at low
        change j.val + ((f.val (R i)).val - j.val) = (f.val x).val
        rw [eq, Nat.add_sub_of_le (Fin.le_def.mp low)]
      · have eq : x = j := by omega
        rw [eq, f.property.2]
  · intro p
    apply Prod.ext
    · apply Subtype.ext
      funext i
      apply Fin.ext
      change val p (L i) = (p.1.val i).val
      unfold val
      rw [dite_eq_left (Fin.lt_def.mp (ll i))]
    · apply Subtype.ext
      funext i
      apply Fin.ext
      change val p (R i) - j.val = (p.2.val i).val
      unfold val
      rw [dite_eq_right (not_lt_of_ge (Fin.lt_def.mp (rr i)).le),
        dite_eq_left (Fin.lt_def.mp (rr i)), Nat.add_sub_cancel_left]
      apply congrArg (fun t => (p.2.val t).val)
      apply Fin.ext
      exact Nat.add_sub_cancel_left _ _

theorem convolution36 (n : ℕ) :
    ∑ i : Fin (n+1), Nat.centralBinom i.val * Nat.centralBinom (n-i.val) = 4^n := by
  let c := fun t i : ℕ => Nat.centralBinom i * Nat.centralBinom (t-i)
  let s := fun t : ℕ => ∑ i ∈ Finset.range (t+1), c t i
  let w := fun t : ℕ => ∑ i ∈ Finset.range (t+1), i * c t i
  have sym36 (t : ℕ) : t * s t = 2 * w t := by
    have refl36 : (∑ i ∈ Finset.range (t+1), (t-i) * c t i) = w t := by
      unfold w
      rw [← Finset.sum_range_reflect (fun i => i * c t i) (t+1)]
      apply Finset.sum_congr rfl
      intro i hi
      have le : i ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      dsimp only [c]
      rw [Nat.add_sub_cancel, Nat.sub_sub_self le, Nat.mul_comm (Nat.centralBinom i)]
    rw [two_mul]
    refine Eq.trans (b := w t + ∑ i ∈ Finset.range (t+1), (t-i) * c t i) ?_
      (congrArg (w t + ·) refl36)
    unfold s w
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  have step36 (t : ℕ) : w (t+1) = 4 * w t + 2 * s t := by
    unfold w s
    rw [Finset.sum_range_succ', Nat.zero_mul, Nat.add_zero, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [c]
    rw [Nat.add_sub_add_right, ← Nat.mul_assoc, Nat.succ_mul_centralBinom_succ]
    ring
  change (∑ i : Fin (n+1), c n i.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  change s n = 4 ^ n
  induction n with
  | zero => simp [s, c]
  | succ n ih =>
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
    calc
      (n+1) * s (n+1) = 2 * (4 * w n + 2 * s n) := by rw [sym36, step36]
      _ = 4 * (2 * w n) + 4 * s n := by ring
      _ = (n+1) * 4^(n+1) := by rw [← sym36, ih, pow_succ]; ring

open Audit.A8702
theorem sumFix36 (n : ℕ) : (∑ f ∈ allO (n+1), fixedCount f) = 4^n := by
  classical
  have one (i : Fin (n+1)) :
      ((allO (n+1)).filter (fun f => f i = i)).card =
        Nat.centralBinom i.val * Nat.centralBinom (n-i.val) := by
    have eq : {f : ChainMap (n+1) | f ∈ (allO (n+1)).filter (fun f => f i = i)} =
        {f : ChainMap (n+1) | Monotone f ∧ f i = i} := by
      ext f
      simp [allO]
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    change Nat.card {f : ChainMap (n+1) | f ∈ (allO (n+1)).filter (fun f => f i = i)} = _
    rw [eq]
    change Nat.card {f : ChainMap (n+1) // Monotone f ∧ f i = i} = _
    rw [Nat.card_congr (mark36 i),Nat.card_prod,sort36,sort36]
  unfold fixedCount
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, ← convolution36 n]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Finset.card_filter] using one i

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

theorem wbound36 (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ (4:ℝ)^n / Nat.centralBinom n - Real.sqrt (n * Real.pi) ∧
    (4:ℝ)^n / Nat.centralBinom n - Real.sqrt (n * Real.pi) ≤
      Real.pi / Real.sqrt (n * Real.pi) := by
  let a : ℝ := (4:ℝ)^n / Nat.centralBinom n
  let b := Real.sqrt (n * Real.pi)
  have nc : (0:ℝ) < Nat.centralBinom n := by exact_mod_cast Nat.centralBinom_pos n
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hb2 : b^2 = n * Real.pi := Real.sq_sqrt (by positivity)
  have hd : 0 < 2*(n:ℝ)+1 := by positivity
  have hw : Real.Wallis.W n = a^2 / (2*(n:ℝ)+1) := by
    unfold a
    rw [wallis36, div_pow, div_mul_eq_div_div_swap]
  have lo : b^2 ≤ a^2 := by
    apply (div_le_div_iff_of_pos_right hd).mp
    rw [← hw, hb2]
    apply le_trans _ (Real.Wallis.le_W n)
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ hd (by positivity)).mpr
    linarith only [Real.pi_pos]
  have hi := Real.Wallis.W_le n
  rw [hw, div_le_iff₀ hd] at hi
  have diff : 0 ≤ a - b := by
    apply le_of_not_gt
    intro h
    linarith only [lo, mul_pos (sub_pos.mpr (sub_neg.mp h)) (add_pos hb ha)]
  refine ⟨diff, (le_div_iff₀ hb).mpr ?_⟩
  change (a - b) * b ≤ Real.pi
  linarith only [hi, hb2, Real.pi_pos, mul_nonneg diff ha.le]

open Audit.A8702 Filter Topology

theorem prove_claim_4 : Audit.A8702.claim_4 := by
  have first : ∀ n : ℕ, 1 ≤ n → meanComp allO n =
      (4 : ℝ)^(n-1) / (Nat.choose (2*n-1) (n-1) : ℝ) := by
    intro n hn
    cases n with
    | zero => omega
    | succ m =>
      unfold meanComp avg26
      rw [← Nat.cast_sum, sumFix36, ocount36, Nat.multichoose_eq,
        show m.succ + m.succ - 1 = 2*m+1 by omega,
        show 2*m.succ - 1 = 2*m+1 by omega, Nat.choose_symm_half]
      norm_num
  have scaled (n : ℕ) (hn : 1 ≤ n) : meanComp allO n =
      ((4:ℝ)^n / (Nat.centralBinom n : ℝ)) / 2 := by
    rw [first n hn]
    cases n with
    | zero => omega
    | succ m =>
      have eq : Nat.centralBinom (m+1) = 2 * Nat.choose (2*m+1) m := by
        rw [Nat.centralBinom_eq_two_mul_choose, show 2*(m+1) = 2*m+1+1 by omega,
          Nat.choose_succ_succ', Nat.choose_symm_half, two_mul  ((2*m+1).choose m)]
      have hp : 0 < (Nat.choose (2*m+1) m : ℝ) := by
        exact_mod_cast (Nat.choose_pos (by omega : m ≤ 2*m+1))
      rw [show m.succ - 1 = m by omega, show 2*m.succ - 1 = 2*m+1 by omega, eq,
        Nat.cast_mul, Nat.cast_ofNat, pow_succ]
      field_simp
      norm_num
  refine ⟨first, ?_⟩
  have ht : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)*Real.pi)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos)
  have hz : Tendsto (fun n : ℕ => Real.pi / Real.sqrt ((n:ℝ)*Real.pi)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [scaled n hn]
    linarith only [(wbound36 n hn).1]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [scaled n hn]
    linarith only [(wbound36 n hn).1, (wbound36 n hn).2]

open Audit.A8702

theorem hit36 (n : ℕ) (s : Finset (Fin n)) :
    ((allO n).filter (fun f => s ⊆ Finset.univ.image f)).card =
    Nat.multichoose n (n-s.card) := by
  let T := (allO n).filter (fun f => s ⊆ Finset.univ.image f)
  let vals := fun f : ChainMap n => (List.ofFn f : Multiset (Fin n))
  have contains (f : ChainMap n) : s.val ≤ vals f ↔ s ⊆ Finset.univ.image f := by
    rw [Multiset.le_iff_subset s.nodup]
    have mem (x : Fin n) : x ∈ vals f ↔ x ∈ Finset.univ.image f := by
      simp [vals, List.mem_ofFn]
    exact ⟨fun h ⦃x⦄ hx => (mem x).mp (h hx), fun h ⦃x⦄ hx => (mem x).mpr (h hx)⟩
  have has (f : ↥T) : s.val ≤ vals f.val :=
    (contains f.val).mpr (Finset.mem_filter.mp f.property).2
  let encode : ↥T → Sym (Fin n) (n-s.card) := fun f =>
    ⟨vals f.val - s.val, by rw [Multiset.card_sub (has f)]; simp [vals]⟩
  have sorted (f : ↥T) : (List.ofFn f.val).SortedLE := by
    have hf : Monotone f.val :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp f.property).1).2
    exact hf.sortedLE_ofFn
  have inj : Function.Injective encode := by
    intro f g he
    have hsub : vals f.val - s.val = vals g.val - s.val := congrArg Sym.toMultiset he
    have eq : vals f.val = vals g.val := by
      rw [← Multiset.sub_add_cancel (has f), ← Multiset.sub_add_cancel (has g), hsub]
    exact Subtype.ext (List.ofFn_injective
      (List.Perm.eq_of_sortedLE (sorted f) (sorted g) (Multiset.coe_eq_coe.mp eq)))
  have surj : Function.Surjective encode := by
    intro t
    let v := (t : Multiset (Fin n)) + s.val
    have hcard : v.card = n := by
      have hs : s.card ≤ n := by simpa using Finset.card_le_univ s
      change ((t : Multiset (Fin n)) + s.val).card = n
      rw [Multiset.card_add, show (t : Multiset (Fin n)).card = n-s.card from t.property]
      exact Nat.sub_add_cancel hs
    let l := v.sort (· ≤ ·)
    have hl : l.length = n := (Multiset.length_sort (s := v) (· ≤ ·)).trans hcard
    let f : Fin n → Fin n := fun i => l.get (Fin.cast hl.symm i)
    have hf : List.ofFn f = l :=
      (List.ofFn_congr hl l.get).symm.trans (List.ofFn_get l)
    have mon : Monotone f := by
      apply List.sortedLE_ofFn_iff.mp
      rw [hf]
      exact (Multiset.pairwise_sort _ _).sortedLE
    have hv : vals f = v := by
      unfold vals
      rw [hf]
      exact Multiset.sort_eq _ _
    have hs : s.val ≤ vals f := by
      rw [hv, Multiset.le_iff_subset s.nodup]
      exact fun ⦃_⦄ hx => Multiset.mem_add.mpr (Or.inr hx)
    have ht : f ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, mon⟩, (contains f).mp hs⟩
    refine ⟨⟨f, ht⟩, ?_⟩
    apply Sym.ext
    change vals f - s.val = (t : Multiset (Fin n))
    rw [hv]
    exact Multiset.add_sub_cancel_right
  rw [← Sym.card_sym_fin_eq_multichoose, ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.ofBijective encode ⟨inj, surj⟩)

open Audit.A8702

theorem rankChoose36 (n k : ℕ) :
    (∑ f ∈ allO n, (mapRank f).choose k) = n.choose k * Nat.multichoose n (n-k) := by
  let T := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  have count (f : ChainMap n) : (mapRank f).choose k =
      ∑ s ∈ T, if s ⊆ Finset.univ.image f then (1 : ℕ) else 0 := by
    have eq : T.filter (fun s => s ⊆ Finset.univ.image f) =
        Finset.powersetCard k (Finset.univ.image f) := by
      ext s
      simp only [T, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, and_comm]
    unfold mapRank
    rw [← Finset.card_filter, eq, Finset.card_powersetCard]
  calc
    _ = ∑ f ∈ allO n, ∑ s ∈ T, if s ⊆ Finset.univ.image f then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl (fun f _ => count f)
    _ = ∑ s ∈ T, Nat.multichoose n (n-k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s hs
      rw [← Finset.card_filter, hit36, (Finset.mem_powersetCard.mp hs).2]
    _ = _ := by
      rw [Finset.sum_const, smul_eq_mul]
      simp only [T, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem rank36 (n : ℕ) :
    (∑ f ∈ allO n, mapRank f) = n * Nat.multichoose n (n-1) := by
  simpa only [Nat.choose_one_right] using rankChoose36 n 1

theorem rankPair36 (n : ℕ) :
    (∑ f ∈ allO n, mapRank f * (mapRank f - 1)) = n*(n-1) * Nat.multichoose n (n-2) := by
  have two (x : ℕ) : x * (x-1) = 2 * x.choose 2 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose x 2
    rw [Nat.factorial_two, Nat.descFactorial_succ x 1, Nat.descFactorial_one,
      Nat.mul_comm (x-1)] at h
    exact h
  simp only [two]
  rw [← Finset.mul_sum, rankChoose36, Nat.mul_assoc]

theorem factOne36 (n : ℕ) (hn : 1 ≤ n) :
    (2*n-1) * Nat.multichoose n (n-1) = n * Nat.multichoose n n := by
  have h := Nat.add_one_mul_choose_eq (n+(n-1)-1) (n-1)
  rw [show n+(n-1)-1+1 = 2*n-1 by omega, Nat.sub_add_cancel hn] at h
  rw [Nat.multichoose_eq, Nat.multichoose_eq, show n+n-1 = 2*n-1 by omega,
    h, Nat.mul_comm ((2*n-1).choose n) n]

theorem factTwo36 (n : ℕ) (hn : 2 ≤ n) :
    2 * Nat.multichoose n (n-2) = Nat.multichoose n (n-1) := by
  have h := Nat.choose_succ_succ' (n+(n-2)-1) (n-2)
  rw [show n+(n-2)-1+1 = n+(n-1)-1 by omega,
    show n-2+1 = n-1 by omega,
    Nat.choose_symm_of_eq_add (show n+(n-2)-1 = (n-1)+(n-2) by omega)] at h
  rw [Nat.multichoose_eq, Nat.multichoose_eq, h, two_mul]

open Audit.A8702

theorem prove_claim_2 : Audit.A8702.claim_2 := by
  intro n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0:ℝ) < 2*n-1 := by linarith
  have hc : (0:ℝ) < (allO n).card := by
    have p : 0 < (allO n).card := by
      refine Finset.card_pos.mpr ⟨id, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, monotone_id⟩
    exact_mod_cast p
  have hA : (2*n-1) * (∑ f ∈ allO n, mapRank f) = n^2 * (allO n).card := by
    rw [rank36, ocount36, mul_left_comm, factOne36 n hn]
    ring
  have hB : 2 * (∑ f ∈ allO n, mapRank f * (mapRank f - 1)) =
      (n-1) * (∑ f ∈ allO n, mapRank f) := by
    rw [rankPair36, rank36]
    by_cases h : 2 ≤ n
    · rw [← factTwo36 n h]
      ring
    · have he : n = 1 := by omega
      rw [he]
      simp
  let u := (n:ℝ)^2 / (2*n-1)
  have h1 : (∑ f ∈ allO n, (mapRank f : ℝ)) = u * (allO n).card := by
    have a := congrArg (fun k : ℕ => (k:ℝ)) hA
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2*n), Nat.cast_mul,
      Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at a
    dsimp only [u]
    rw [div_mul_eq_mul_div, eq_div_iff hd.ne']
    exact (mul_comm _ _).trans a
  have h2 : (∑ f ∈ allO n, (mapRank f : ℝ) * ((mapRank f : ℝ)-1)) =
      ((n:ℝ)-1) * (u * (allO n).card) / 2 := by
    have b := congrArg (fun k : ℕ => (k:ℝ)) hB
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hn,
      Nat.cast_one, Nat.cast_sum, Nat.cast_sum, h1] at b
    have castpair (f : ChainMap n) :
        ((mapRank f * (mapRank f - 1) : ℕ) : ℝ) =
          (mapRank f : ℝ) * ((mapRank f : ℝ)-1) := by
      by_cases hp : 1 ≤ mapRank f
      · rw [Nat.cast_mul, Nat.cast_sub hp, Nat.cast_one]
      · simp [show mapRank f = 0 by omega]
    simp only [castpair] at b
    exact (eq_div_iff (two_ne_zero : (2:ℝ) ≠ 0)).mpr ((mul_comm _ _).trans b)
  have hm : avg26 (allO n) (fun f => (mapRank f : ℝ)) = u := by
    unfold avg26
    rw [h1, mul_div_cancel_right₀ _ hc.ne']
  refine ⟨hm, ?_⟩
  rw [hm]
  have hv : avg26 (allO n) (fun f => ((mapRank f : ℝ)-u)^2) =
      ((n:ℝ)-1)/2 * (n:ℝ)^2 / (2*n-1)^2 := by
    have expand (f : ChainMap n) :
        ((mapRank f : ℝ)-u)^2 = (mapRank f : ℝ) * ((mapRank f : ℝ)-1)
          + (1-2*u) * (mapRank f : ℝ) + u^2 := by ring
    unfold avg26
    simp only [expand, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, h1, h2]
    have hu : u * (2*(n:ℝ)-1) = (n:ℝ)^2 := div_mul_cancel₀ _ hd.ne'
    apply (div_eq_iff hc.ne').mpr
    conv_rhs => rw [div_mul_eq_mul_div]
    apply (eq_div_iff (pow_ne_zero 2 hd.ne')).mpr
    calc
      _ = ((n+1:ℝ)/2 * (u * (2*n-1)) * (2*n-1) - (u * (2*n-1))^2) * (allO n).card := by ring
      _ = _ := by rw [hu]; ring
  rw [hv, Real.sqrt_div (mul_nonneg (by linarith : 0 ≤ ((n:ℝ)-1)/2) (sq_nonneg (n:ℝ))), Real.sqrt_mul (by linarith : 0 ≤ ((n:ℝ)-1)/2),
    Real.sqrt_sq (Nat.cast_nonneg n), Real.sqrt_sq hd.le]

end Sub.S9194
