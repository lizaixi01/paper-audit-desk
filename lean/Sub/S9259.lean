import Audit.A8702
import Mathlib.Data.Sym.Card
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9259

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

open Filter Topology

noncomputable def K37 (n r t : ℕ) : ℝ :=
  ((Nat.multichoose r t : ℝ) * Nat.multichoose (n-r) (n-t)) / Nat.multichoose n n

theorem ratioK37 (a b : ℕ) :
    Tendsto (fun n : ℕ => ((n-a : ℕ) : ℝ) / ((2*n-b : ℕ) : ℝ))
      atTop (𝓝 (1/2)) := by
  have h (c : ℕ) : Tendsto (fun n : ℕ => (c:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have l : Tendsto (fun n : ℕ => (1 - (a:ℝ) / n) / (2 - (b:ℝ) / n))
      atTop (𝓝 ((1-0)/(2-0))) :=
    (tendsto_const_nhds.sub (h a)).div (tendsto_const_nhds.sub (h b)) (by norm_num)
  rw [sub_zero, sub_zero] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop (a+b)] with n hn
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Nat.cast_sub (by omega : a ≤ n), Nat.cast_sub (by omega : b ≤ 2*n),
    Nat.cast_mul, Nat.cast_ofNat]
  conv_rhs => rw [← div_div_div_cancel_right₀ hn', sub_div, div_self hn', sub_div (2*(n:ℝ)) (b:ℝ) n,
    mul_div_cancel_right₀ _ hn']

noncomputable def remK37 (n r t : ℕ) : ℝ :=
  (Nat.multichoose (n-r) (n-t) : ℝ) / Nat.multichoose n n

theorem combineK37 {x y D a b : ℕ} (hb : 0 < b) (h : y*b = x*a) :
    (x:ℝ) / D * ((a:ℝ) / b) = (y:ℝ) / D := by
  have h' : (0:ℝ) < b := by exact_mod_cast hb
  rw [div_mul_div_comm, ← Nat.cast_mul, ← h, Nat.cast_mul]
  exact mul_div_mul_right _ _ h'.ne'

theorem limitRemK37 (r t : ℕ) :
    Tendsto (fun n => remK37 n r t) atTop (𝓝 (1 / (2:ℝ)^(r+t))) := by
  induction t with
  | zero =>
    induction r with
    | zero =>
      simp only [Nat.zero_add, pow_zero, div_one]
      apply (tendsto_const_nhds (x := (1:ℝ))).congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hp : (0:ℝ) < Nat.multichoose n n := by
        rw [Nat.multichoose_eq]
        exact_mod_cast Nat.choose_pos (by omega : n ≤ n+n-1)
      simp only [remK37, Nat.sub_zero, div_self hp.ne']
    | succ r ih =>
      have l := ih.mul (ratioK37 (r+1) (r+1))
      rw [show r.succ + 0 = (r+0)+1 by omega, pow_succ, ← one_mul (1:ℝ), ← div_mul_div_comm]
      apply l.congr'
      filter_upwards [eventually_gt_atTop (r+1)] with n hn
      refine combineK37 (by omega) ?_
      rw [Nat.multichoose_eq, Nat.multichoose_eq, Nat.sub_zero]
      have e := Nat.choose_mul_succ_eq (n-r.succ+n-1) n
      rw [show n-r.succ+n-1+1 = 2*n-(r+1) by omega,
        show 2*n-(r+1)-n = n-(r+1) by omega] at e
      rw [show n-r+n-1 = 2*n-(r+1) by omega]
      exact e
  | succ t ih =>
    have l := ih.mul (ratioK37 t (r+t+1))
    rw [show r+t.succ = (r+t)+1 by omega, pow_succ, ← one_mul (1:ℝ), ← div_mul_div_comm]
    apply l.congr'
    filter_upwards [eventually_gt_atTop (r+t+1)] with n hn
    refine combineK37 (by omega) ?_
    rw [Nat.multichoose_eq, Nat.multichoose_eq]
    have e := Nat.add_one_mul_choose_eq (n-r+(n-t.succ)-1) (n-t.succ)
    rw [show n-r+(n-t.succ)-1+1 = 2*n-(r+t+1) by omega,
      show n-t.succ+1 = n-t by omega] at e
    rw [show n-r+(n-t)-1 = 2*n-(r+t+1) by omega, Nat.mul_comm _ (2*n-(r+t+1))]
    exact e

theorem kLim37 (r t : ℕ) :
    Tendsto (fun n => K37 n r t) atTop (𝓝 ((Nat.multichoose r t : ℝ) / 2^(r+t))) := by
  simpa only [K37, remK37, ← mul_div_assoc, mul_one] using
    (limitRemK37 r t).const_mul (Nat.multichoose r t : ℝ)

open Audit.A8702 Filter Topology
open scoped Classical
noncomputable def choices37 (k n : ℕ) : Finset (Fin k → ChainMap n) :=
  Finset.univ.filter (fun g => ∀ i, g i ∈ allO n)
def comp37 {k n : ℕ} (g : Fin k → ChainMap n) : ChainMap n :=
  (List.ofFn g).foldl (fun acc h => h ∘ acc) (id : ChainMap n)
def pre37 {n : ℕ} (f : ChainMap n) (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => f i ∈ S)
noncomputable def miss37 (k n : ℕ) (S : Finset (Fin n)) : ℝ :=
  avg26 (choices37 k n) (fun g => if pre37 (comp37 g) S = ∅ then 1 else 0)
noncomputable def P37 : ℕ → ℕ → ℕ → ℝ
  | 0, _, r => if r = 0 then 1 else 0
  | k+1, n, r => ∑ t ∈ Finset.range (n+1), K37 n r t * P37 k n t

open Audit.A8702

theorem lift37 {α : Type} (p : α → Prop) (a : Multiset α) (k : ℕ)
    (hs : ∀ x ∈ a, p x) (hk : a.card = k) :
    ∃ b : Sym {x // p x} k, (b : Multiset {x // p x}).map Subtype.val = a := by
  let g : {x // x ∈ a} → {x // p x} := fun x => ⟨x.val,hs _ x.property⟩
  refine ⟨⟨a.attach.map g, by simp [hk]⟩, ?_⟩
  change (a.attach.map g).map Subtype.val = a
  rw [Multiset.map_map]
  exact Multiset.attach_map_val a

theorem fib37 (n t : ℕ) (S : Finset (Fin n)) (ht : t ≤ n) :
    ((allO n).filter (fun f => (Finset.univ.filter (fun i => f i ∈ S)).card = t)).card =
      Nat.multichoose S.card t * Nat.multichoose (n-S.card) (n-t) := by
  classical
  let p := fun i : Fin n => i ∈ S
  let q := fun i : Fin n => ¬ p i
  let T := (allO n).filter (fun f => (Finset.univ.filter (fun i => f i ∈ S)).card = t)
  let M := {v : Multiset (Fin n) // v.card = n ∧ (v.filter p).card = t}
  have freq (f : ChainMap n) :
      ((List.ofFn f : Multiset (Fin n)).filter p).card =
        (Finset.univ.filter (fun i => f i ∈ S)).card := by
    rw [← Fin.univ_val_map, Multiset.filter_map, Multiset.card_map]
    rfl
  let enc : ↥T → M := fun f =>
    ⟨↑(List.ofFn f.val), by simp, (freq f.val).trans (Finset.mem_filter.mp f.property).2⟩
  have sorted (f : ↥T) : (List.ofFn f.val).SortedLE := by
    have hf : Monotone f.val :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp f.property).1).2
    exact hf.sortedLE_ofFn
  have einj : Function.Injective enc := by
    intro f g he
    have eq : (List.ofFn f.val : Multiset (Fin n)) = ↑(List.ofFn g.val) :=
      congrArg Subtype.val he
    exact Subtype.ext (List.ofFn_injective
      (List.Perm.eq_of_sortedLE (sorted f) (sorted g) (Multiset.coe_eq_coe.mp eq)))
  have esurj : Function.Surjective enc := by
    intro v
    let l := v.val.sort (· ≤ ·)
    have hl : l.length = n := (Multiset.length_sort (s := v.val) (· ≤ ·)).trans v.property.1
    let f : Fin n → Fin n := fun i => l.get (Fin.cast hl.symm i)
    have hf : List.ofFn f = l :=
      (List.ofFn_congr hl l.get).symm.trans (List.ofFn_get l)
    have mon : Monotone f := by
      apply List.sortedLE_ofFn_iff.mp
      rw [hf]
      exact (Multiset.pairwise_sort _ _).sortedLE
    have hv : (List.ofFn f : Multiset (Fin n)) = v.val := by
      rw [hf]
      exact Multiset.sort_eq _ _
    have ht' : f ∈ T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, mon⟩, ?_⟩
      rw [← freq, hv]
      exact v.property.2
    exact ⟨⟨f,ht'⟩, Subtype.ext hv⟩
  let X := Sym {x // p x} t
  let Y := Sym {x // q x} (n-t)
  let A := fun x : X => (x : Multiset {i // p i}).map Subtype.val
  let B := fun y : Y => (y : Multiset {i // q i}).map Subtype.val
  have ha (x : X) : ∀ i ∈ A x, p i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hi
    exact j.property
  have hb (y : Y) : ∀ i ∈ B y, ¬p i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hi
    exact j.property
  have fa (x : X) (y : Y) : (A x + B y).filter p = A x := by
    rw [Multiset.filter_add, (Multiset.filter_eq_self (p := p)).mpr (ha x),
      (Multiset.filter_eq_nil (p := p)).mpr (hb y), add_zero]
  have fb (x : X) (y : Y) : (A x + B y).filter q = B y := by
    have h : ∀ i ∈ A x, ¬q i := fun i hi hh => hh (ha x i hi)
    rw [Multiset.filter_add, (Multiset.filter_eq_nil (p := q)).mpr h,
      (Multiset.filter_eq_self (p := q)).mpr (hb y), zero_add]
  have ca (x : X) : (A x).card = t := (Multiset.card_map _ _).trans x.property
  have cb (y : Y) : (B y).card = n-t := (Multiset.card_map _ _).trans y.property
  let join : X × Y → M := fun z => ⟨A z.1 + B z.2, by
    rw [Multiset.card_add, ca, cb, Nat.add_sub_of_le ht], by rw [fa, ca]⟩
  have ji : Function.Injective join := by
    intro u v he
    have e : A u.1 + B u.2 = A v.1 + B v.2 := congrArg Subtype.val he
    apply Prod.ext
    · have eq := congrArg (Multiset.filter p) e
      rw [fa, fa] at eq
      exact Sym.ext (Multiset.map_injective Subtype.val_injective eq)
    · have eq := congrArg (Multiset.filter q) e
      rw [fb, fb] at eq
      exact Sym.ext (Multiset.map_injective Subtype.val_injective eq)
  have js : Function.Surjective join := by
    intro v
    have split : v.val.filter p + v.val.filter q = v.val := Multiset.filter_add_not p _
    have hc := congrArg Multiset.card split
    rw [Multiset.card_add, v.property.1, v.property.2] at hc
    obtain ⟨x,hx⟩ := lift37 p (v.val.filter p) t
      (fun _ h => (Multiset.mem_filter.mp h).2) v.property.2
    obtain ⟨y,hy⟩ := lift37 q (v.val.filter q) (n-t)
      (fun _ h => (Multiset.mem_filter.mp h).2) (by omega)
    refine ⟨(x,y), Subtype.ext ?_⟩
    change A x + B y = v.val
    exact (congrArg₂ (· + ·) hx hy).trans split
  have cp : Fintype.card {x // p x} = S.card := Fintype.card_coe S
  have cq : Fintype.card {x // q x} = n-S.card := by
    rw [show Fintype.card {x // q x} = _ from Fintype.card_subtype_compl p,
      Fintype.card_fin, cp]
  let e := (Equiv.ofBijective enc ⟨einj,esurj⟩).trans (Equiv.ofBijective join ⟨ji,js⟩).symm
  change T.card = _
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod]
  unfold X Y
  rw [Sym.card_sym_eq_multichoose, Sym.card_sym_eq_multichoose, cp, cq]

open Audit.A8702

theorem group37 (n : ℕ) (S : Finset (Fin n)) (u : ℕ → ℝ) :
    avg26 (allO n) (fun f => u (pre37 f S).card) =
      ∑ t ∈ Finset.range (n+1), K37 n S.card t * u t := by
  have maps : ∀ f ∈ allO n, (pre37 f S).card ∈ Finset.range (n+1) := by
    intro f _
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (pre37 f S))
  unfold avg26
  rw [← Finset.sum_fiberwise_of_maps_to' (g := fun f => (pre37 f S).card) maps u,
    ocount36, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  have h := fib37 n t S (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
  unfold pre37 K37
  rw [Finset.sum_const, nsmul_eq_mul, h, Nat.cast_mul, div_mul_eq_mul_div]

theorem kernelSum37 (n r : ℕ) (hr : r ≤ n) :
    ∑ t ∈ Finset.range (n+1), K37 n r t = 1 := by
  obtain ⟨S, _, hs⟩ := Finset.exists_subset_card_eq
    (show r ≤ (Finset.univ : Finset (Fin n)).card by simpa using hr)
  have pos : 0 < (allO n).card :=
    Finset.card_pos.mpr ⟨id, Finset.mem_filter.mpr ⟨Finset.mem_univ _, monotone_id⟩⟩
  have hp : (0 : ℝ) < (allO n).card := by exact_mod_cast pos
  have eq := group37 n S (fun _ => 1)
  simpa only [hs, mul_one, avg26, Finset.sum_const, nsmul_eq_mul, div_self hp.ne'] using eq.symm

open Audit.A8702

theorem missStep37 (k n : ℕ) (S : Finset (Fin n)) :
    miss37 (k+1) n S = avg26 (allO n) (fun f => miss37 k n (pre37 f S)) := by
  classical
  let E : (ChainMap n × (Fin k → ChainMap n)) ≃ (Fin (k+1) → ChainMap n) :=
    Fin.snocEquiv (fun _ : Fin (k+1) => ChainMap n)
  have last (f : ChainMap n) (g : Fin k → ChainMap n) :
      E (f,g) (Fin.last k) = f := by simp [E]
  have init (f : ChainMap n) (g : Fin k → ChainMap n) (i : Fin k) :
      E (f,g) i.castSucc = g i := by simp [E]
  have eq : choices37 (k+1) n =
      ((allO n) ×ˢ (choices37 k n)).map E.toEmbedding := by
    ext h
    obtain ⟨⟨f,g⟩,rfl⟩ := E.surjective h
    rw [Finset.mem_map]
    constructor
    · intro hh
      have hall := (Finset.mem_filter.mp hh).2
      refine ⟨(f,g), Finset.mem_product.mpr ⟨?_, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
      · rw [← last f g]
        exact hall _
      · intro i
        change g i ∈ allO n
        rw [← init f g i]
        exact hall _
    · rintro ⟨p,hp,h⟩
      have he : p = (f,g) := E.injective h
      subst p
      obtain ⟨hf,hg⟩ := Finset.mem_product.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro i
      induction i using Fin.lastCases with
      | last => rw [last]; exact hf
      | cast i => rw [init]; exact (Finset.mem_filter.mp hg).2 i
  have pre (f : ChainMap n) (g : Fin k → ChainMap n) :
      pre37 (comp37 (E (f,g))) S = pre37 (comp37 g) (pre37 f S) := by
    have comp : comp37 (E (f,g)) = f ∘ comp37 g := by
      unfold comp37
      rw [List.ofFn_succ']
      simp only [init, last, List.concat_eq_append, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    rw [comp]
    ext i
    simp only [pre37, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  unfold miss37 avg26
  rw [eq, Finset.sum_map, Finset.sum_product, Finset.card_map, Finset.card_product,
    Nat.cast_mul, ← Finset.sum_div]
  simp only [Equiv.toEmbedding_apply, pre, div_eq_mul_inv, mul_inv_rev, mul_assoc]

open Audit.A8702 Filter Topology
theorem missEq37 (k n : ℕ) (S : Finset (Fin n)) : miss37 k n S = P37 k n S.card := by
  induction k generalizing S with
  | zero =>
    have hz (g : Fin 0 → ChainMap n) : pre37 (comp37 g) S = S := by
      ext i
      simp [pre37, comp37]
    have h : choices37 0 n = Finset.univ := by
      ext g
      simp [choices37]
    simp [miss37,avg26,h,hz,P37]
  | succ k ih =>
    rw [missStep37,P37]
    simp_rw [ih]
    exact group37 n S (P37 k n)

theorem pBounds37 (k n r : ℕ) (h : r ≤ n) : P37 k n r ∈ Set.Icc (0:ℝ) 1 := by
  induction k generalizing r with
  | zero => rw [P37]; split <;> simp
  | succ k ih =>
    rw [P37]
    constructor
    · apply Finset.sum_nonneg
      intro t ht
      exact mul_nonneg (by unfold K37; positivity) (ih t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))).1
    · apply le_trans _ (kernelSum37 n r h).le
      apply Finset.sum_le_sum
      intro t ht
      exact mul_le_of_le_one_right (by unfold K37; positivity)
        (ih t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))).2

theorem series37 (r : ℕ) (x : ℝ) (hx : 0 ≤ x) (hl : x ≤ 1) :
    HasSum (fun t : ℕ => ((Nat.multichoose r t : ℝ) / 2^(r+t)) * x^t)
      ((1 / (2-x))^r) := by
  cases r with
  | zero =>
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.multichoose_zero_succ,
      Nat.multichoose_zero_right, Nat.cast_zero, Nat.cast_one, Nat.zero_add, pow_zero,
      div_one, mul_one, zero_div, zero_mul, sub_self]
    exact hasSum_zero
  | succ r =>
    have h : ‖x / 2‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ x / 2)]
      linarith
    have eq : (fun t : ℕ => ((Nat.multichoose (r+1) t : ℝ) / 2^(r+1+t)) * x^t) =
        (fun t : ℕ => (1 / (2:ℝ)^(r+1)) * (((t+r).choose r : ℝ) * (x/2)^t)) := by
      funext t
      rw [Nat.multichoose_eq, show r+1+t-1 = t+r by omega, Nat.choose_symm_add,
        pow_add, div_pow]
      ring
    have total : (1 / (2-x))^(r+1) =
        (1 / (2:ℝ)^(r+1)) * (1 / (1-x/2)^(r+1)) := by
      rw [div_pow, one_pow, div_mul_div_comm, one_mul, ← mul_pow,
        show 2 * (1 - x/2) = 2-x by ring]
    rw [eq, total]
    exact (hasSum_choose_mul_geometric_of_norm_lt_one r h).mul_left _

open Filter Topology

theorem lower37 (u : ℕ → ℕ → ℝ) (v z : ℕ → ℝ) (a : ℝ)
    (hu : ∀ᶠ n in atTop, (∀ t, 0 ≤ u n t) ∧ HasSum (u n) (z n))
    (lh : ∀ t, Tendsto (fun n => u n t) atTop (𝓝 (v t)))
    (hv : HasSum v a) (b : ℝ) (hb : b < a) : ∀ᶠ n in atTop, b < z n := by
  have hv' : Tendsto (fun s : Finset ℕ => ∑ t ∈ s, v t) atTop (𝓝 a) := hv
  obtain ⟨s,hs⟩ := (hv'.eventually (lt_mem_nhds hb)).exists
  have limit : Tendsto (fun n => ∑ t ∈ s, u n t) atTop (𝓝 (∑ t ∈ s, v t)) :=
    tendsto_finsetSum s fun t _ => lh t
  filter_upwards [hu, limit.eventually (lt_mem_nhds hs)] with n hn h
  exact lt_of_lt_of_le h (sum_le_hasSum s (fun i _ => hn.1 i) hn.2)

theorem expect37 (w f : ℕ → ℕ → ℝ) (p g : ℕ → ℝ) (a : ℝ)
    (hw : ∀ᶠ n in atTop, (∀ t, 0 ≤ w n t) ∧ HasSum (w n) 1)
    (hf : ∀ n t, f n t ∈ Set.Icc (0:ℝ) 1)
    (lw : ∀ t, Tendsto (fun n => w n t) atTop (𝓝 (p t)))
    (lf : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t)))
    (hp : HasSum p 1) (ha : HasSum (fun t => p t * g t) a) :
    Tendsto (fun n => ∑' t, w n t * f n t) atTop (𝓝 a) := by
  let u := fun n t => w n t * f n t
  let z := fun n => ∑' t, u n t
  have hu : ∀ᶠ n in atTop, (∀ t, 0 ≤ u n t) ∧ HasSum (u n) (z n) := by
    filter_upwards [hw] with n hn
    have h0 : ∀ t, 0 ≤ u n t := fun t => mul_nonneg (hn.1 t) (hf n t).1
    have h1 : ∀ t, u n t ≤ w n t :=
      fun t => mul_le_of_le_one_right (hn.1 t) (hf n t).2
    exact ⟨h0, (Summable.of_nonneg_of_le h0 h1 hn.2.summable).hasSum⟩
  have lu (t : ℕ) : Tendsto (fun n => u n t) atTop (𝓝 (p t * g t)) :=
    (lw t).mul (lf t)
  refine tendsto_order.mpr ⟨lower37 u _ z a hu lu ha, ?_⟩
  intro b hb
  have hc : ∀ᶠ n in atTop, (∀ t, 0 ≤ w n t - u n t) ∧
      HasSum (fun t => w n t - u n t) (1 - z n) := by
    filter_upwards [hw, hu] with n hn h
    exact ⟨fun t => sub_nonneg.mpr (mul_le_of_le_one_right (hn.1 t) (hf n t).2),
      hn.2.sub h.2⟩
  have h := lower37 (fun n t => w n t - u n t) (fun t => p t - p t * g t)
    (fun n => 1 - z n) (1 - a) hc (fun t => (lw t).sub (lu t)) (hp.sub ha)
    (1 - b) (sub_lt_sub_left hb 1)
  filter_upwards [h] with n hn
  change 1 - b < 1 - z n at hn
  change z n < b
  linarith only [hn]

open Audit.A8702
theorem tuple37 (k n : ℕ) (hn : 1 ≤ n) : tupleMean k n = 1 - P37 k n 1 := by
  classical
  let C := choices37 k n
  let h := fun (g : Fin k → ChainMap n) (y : Fin n) =>
    if pre37 (comp37 g) {y} = ∅ then (1 : ℝ) else 0
  have pos : 0 < (C.card : ℝ) := by
    have ne : C.Nonempty := by
      refine ⟨fun _ => id, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => ?_⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, monotone_id⟩
    exact_mod_cast ne.card_pos
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hr (g : Fin k → ChainMap n) :
      (mapRank (comp37 g) : ℝ) = ∑ y : Fin n, (1 - h g y) := by
    let A := Finset.univ.image (comp37 g)
    have ha : (Finset.univ.filter (fun y => y ∈ A)) = A := by ext; simp
    change (A.card : ℝ) = _
    calc
      _ = ∑ y : Fin n, if y ∈ A then (1 : ℝ) else 0 := by rw [Finset.sum_boole, ha]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro y _
        have he : pre37 (comp37 g) {y} = ∅ ↔ y ∉ A := by
          simp [pre37, Finset.eq_empty_iff_forall_notMem, A]
        by_cases hy : y ∈ A <;> simp [h, he, hy]
  have col (y : Fin n) : (∑ g ∈ C, (1 - h g y)) / (C.card : ℝ) = 1 - P37 k n 1 := by
    have hy : (∑ g ∈ C, h g y) / (C.card : ℝ) = P37 k n 1 := by
      have he := missEq37 k n {y}
      rw [Finset.card_singleton] at he
      exact he
    rw [Finset.sum_sub_distrib, sub_div, hy, Finset.sum_const, nsmul_eq_mul, mul_one,
      div_self pos.ne']
  change (∑ g ∈ C, (mapRank (comp37 g) : ℝ) / n) / (C.card : ℝ) = _
  simp_rw [hr]
  rw [← Finset.sum_div, div_right_comm, Finset.sum_comm, Finset.sum_div]
  simp_rw [col]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ np.ne']

open Audit.A8702 Filter Topology
theorem pl37 (k r : ℕ) : Tendsto (fun n => P37 k n r) atTop
    (𝓝 (((k:ℝ)/(1+k))^r)) := by
  induction k generalizing r with
  | zero =>
    cases r <;> simp [P37]
  | succ k ih =>
    let w := fun n t => if t ≤ n then K37 n r t else 0
    let f := fun n t => if t ≤ n then P37 k n t else 0
    let x : ℝ := (k:ℝ)/(1+k)
    have h1 : x ≤ 1 := by
      unfold x
      rw [div_le_iff₀ (by positivity)]
      linarith
    have ex := expect37 w f (fun t => (Nat.multichoose r t : ℝ) / 2^(r+t))
      (fun t => x^t) ((1/(2-x))^r)
      (by
        filter_upwards [eventually_ge_atTop r] with n hn
        refine ⟨fun t => ?_, ?_⟩
        · unfold w K37
          split <;> positivity
        · have eq : ∑ t ∈ Finset.range (n+1), w n t = 1 := by
            refine Eq.trans (Finset.sum_congr rfl ?_) (kernelSum37 n r hn)
            intro t ht
            exact ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
          rw [← eq]
          apply hasSum_sum_of_ne_finset_zero
          intro t ht
          simp [w,show ¬t ≤ n by simpa [Finset.mem_range,Nat.lt_succ_iff] using ht]
          ) (by
        intro n t
        unfold f
        split
        · exact pBounds37 k n t (by assumption)
        · simp) (by
        intro t
        apply (kLim37 r t).congr'
        filter_upwards [eventually_ge_atTop t] with n hn
        simp [w,hn]) (by
        intro t
        apply (ih t).congr'
        filter_upwards [eventually_ge_atTop t] with n hn
        simp [f,hn]) (by simpa [show (2:ℝ)-1=1 by norm_num] using series37 r 1 zero_le_one le_rfl)
      (series37 r x (by unfold x; positivity) h1)
    have he : ((k+1:ℕ):ℝ)/(1+((k+1:ℕ):ℝ)) = 1/(2-x) := by
      unfold x
      push_cast
      have hd : 0 < 2 - (k:ℝ)/(1+k) := by change 0 < 2 - x; linarith
      apply (div_eq_div_iff (by positivity) hd.ne').mpr
      field_simp
      ring
    rw [he]
    apply ex.congr'
    apply Eventually.of_forall
    intro n
    change (∑' t, w n t * f n t) = P37 (k+1) n r
    rw [P37,tsum_eq_sum (s := Finset.range (n+1)) (by
      intro t ht
      simp [w,show ¬t ≤ n by simpa [Finset.mem_range,Nat.lt_succ_iff] using ht])]
    apply Finset.sum_congr rfl
    intro t ht
    simp [w,f,Nat.le_of_lt_succ (Finset.mem_range.mp ht)]

theorem prove_claim_3 : Audit.A8702.claim_3 := by
  intro k _
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub (pl37 k 1)
  rw [pow_one, show 1 - (k:ℝ)/(1+k) = 1/(1+k) by field_simp; ring] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (tuple37 k n hn).symm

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



open Audit.A8702

theorem shape36 {n : ℕ} (f : ChainMap (n+1)) (hm : Monotone f) (hf : fixedCount f = 1) :
    ∃ j, f j = j ∧ (∀ i, i < j → i < f i) ∧ (∀ i, j < i → f i < i) := by
  unfold fixedCount at hf
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hf
  have unique (i : Fin (n+1)) : f i = i ↔ i = j := by
    have this := Finset.ext_iff.mp hj i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using this
  have endpt (i : Fin (n+1)) : f^[n+1] i = j := (unique _).mp (stable36 hm i)
  refine ⟨j, (unique j).mpr rfl, ?_, ?_⟩
  · intro i hij
    by_contra h
    have hi := le_of_not_gt h
    have lower (m : ℕ) : f^[m] i ≤ i := by
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact (hm ih).trans hi
    exact hij.not_ge ((endpt i) ▸ lower (n+1))
  · intro i hji
    by_contra h
    have hi := le_of_not_gt h
    have upper (m : ℕ) : i ≤ f^[m] i := by
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact hi.trans (hm ih)
    exact hji.not_ge ((endpt i) ▸ upper (n+1))

open Audit.A8702

def join36 {n : ℕ} (j : Fin (n+1)) (a : Seq26 j.val) (b : Seq26 (n-j.val)) :
    ChainMap (n+1) := fun i =>
  ⟨if i.val < j.val then j.val - a.val (j.val-1-i.val)
   else if i.val = j.val then j.val else j.val + b.val (i.val-j.val-1), by
    split
    · omega
    split
    · omega
    have := b.property.2.1 (i.val-j.val-1) (by omega)
    omega⟩

theorem joinOk36 {n : ℕ} (j : Fin (n+1)) (a : Seq26 j.val) (b : Seq26 (n-j.val)) :
    Monotone (join36 j a b) ∧ ∀ i, join36 j a b i = i ↔ i = j := by
  constructor
  · intro i k hik
    change (join36 j a b i).val ≤ (join36 j a b k).val
    dsimp only [join36]
    by_cases hk : k.val < j.val
    · have hi : i.val < j.val := by omega
      have h := a.property.2.2 (j.val-1-k.val) (j.val-1-i.val) (by omega) (by omega)
      rw [ite_eq_left hi, ite_eq_left hk]
      omega
    by_cases hi : j.val < i.val
    · have h := b.property.2.2 (i.val-j.val-1) (k.val-j.val-1) (by omega) (by omega)
      rw [ite_eq_right (not_lt_of_ge hi.le), ite_eq_right hi.ne',
        ite_eq_right hk, ite_eq_right (by omega : k.val ≠ j.val)]
      omega
    split_ifs <;> omega
  · intro i
    rw [Fin.ext_iff, Fin.ext_iff]
    dsimp only [join36]
    split
    · have := a.property.2.1 (j.val-1-i.val) (by omega)
      omega
    split
    · omega
    have := b.property.2.1 (i.val-j.val-1) (by omega)
    omega

open Audit.A8702

theorem back36 {n : ℕ} (f : ChainMap (n+1)) (hm : Monotone f)
    (j : Fin (n+1)) (hj : f j = j) (hl : ∀ i, i < j → i < f i)
    (hr : ∀ i, j < i → f i < i) :
    ∃ (a : Seq26 j.val) (b : Seq26 (n-j.val)), join36 j a b = f := by
  let g : ℕ → ℕ := fun i => if hi : i < n+1 then (f ⟨i,hi⟩).val else 0
  have gm (i k : ℕ) (hi : i ≤ k) (hk : k ≤ n) : g i ≤ g k := by
    dsimp only [g]
    rw [dite_eq_left (by omega : i < n+1), dite_eq_left (by omega : k < n+1)]
    exact Fin.le_def.mp (hm (show (⟨i,by omega⟩ : Fin (n+1)) ≤ ⟨k,by omega⟩ from hi))
  have gl (i : ℕ) (hi : i < j.val) : i < g i := by
    dsimp only [g]
    rw [dite_eq_left (by omega : i < n+1)]
    exact hl ⟨i,by omega⟩ hi
  have gr (i : ℕ) (hi : j.val < i) (hi' : i ≤ n) : g i < i := by
    dsimp only [g]
    rw [dite_eq_left (by omega : i < n+1)]
    exact hr ⟨i,by omega⟩ hi
  let A := fun t : ℕ => if t < j.val then j.val - g (j.val-1-t) else 0
  let B := fun t : ℕ => if t < n-j.val then g (j.val+t+1) - j.val else 0
  have sa : (∀ i, j.val ≤ i → A i = 0) ∧ (∀ i, i < j.val → A i ≤ i) ∧
      (∀ i k, i ≤ k → k < j.val → A i ≤ A k) := by
    refine ⟨fun i hi => ite_eq_right (not_lt.mpr hi), ?_, ?_⟩
    · intro i hi
      dsimp only [A]
      rw [ite_eq_left hi]
      have := gl (j.val-1-i) (by omega)
      omega
    · intro i k h hk
      dsimp only [A]
      rw [ite_eq_left (h.trans_lt hk), ite_eq_left hk]
      exact Nat.sub_le_sub_left (gm (j.val-1-k) (j.val-1-i) (by omega) (by omega)) _
  have sb : (∀ i, n-j.val ≤ i → B i = 0) ∧ (∀ i, i < n-j.val → B i ≤ i) ∧
      (∀ i k, i ≤ k → k < n-j.val → B i ≤ B k) := by
    refine ⟨fun i hi => ite_eq_right (not_lt.mpr hi), ?_, ?_⟩
    · intro i hi
      dsimp only [B]
      rw [ite_eq_left hi]
      have := gr (j.val+i+1) (by omega) (by omega)
      omega
    · intro i k h hk
      dsimp only [B]
      rw [ite_eq_left (h.trans_lt hk), ite_eq_left hk]
      exact Nat.sub_le_sub_right (gm (j.val+i+1) (j.val+k+1) (by omega) (by omega)) _
  refine ⟨⟨A, sa⟩, ⟨B, sb⟩, ?_⟩
  funext i
  apply Fin.ext
  change (if i.val < j.val then j.val - A (j.val-1-i.val)
    else if i.val = j.val then j.val else j.val + B (i.val-j.val-1)) = (f i).val
  have gi : g i.val = (f i).val := by
    dsimp only [g]
    rw [dite_eq_left i.isLt]
  rcases lt_trichotomy i.val j.val with l|e|r
  · rw [ite_eq_left l]
    dsimp only [A]
    rw [ite_eq_left (by omega : j.val-1-i.val < j.val),
      show j.val-1-(j.val-1-i.val) = i.val by omega, gi]
    have le := Fin.le_def.mp ((hm (show i ≤ j from l.le)).trans hj.le)
    omega
  · rw [ite_eq_right (not_lt.mpr e.ge), ite_eq_left e]
    have eq : i = j := Fin.ext e
    rw [eq, hj]
  · rw [ite_eq_right (not_lt.mpr r.le), ite_eq_right r.ne']
    dsimp only [B]
    rw [ite_eq_left (by omega : i.val-j.val-1 < n-j.val),
      show j.val+(i.val-j.val-1)+1 = i.val by omega, gi]
    have le := Fin.le_def.mp (hj.ge.trans (hm (show j ≤ i from r.le)))
    omega

open Audit.A8702
theorem ucount36 (n : ℕ) : num26 allO (n+1) 1 = catalan (n+1) := by
  let T := (allO (n+1)).filter (fun f => fixedCount f = 1)
  let B := Σ j : Fin (n+1), Seq26 j.val × Seq26 (n-j.val)
  let J : B → {f // f ∈ T} := fun ⟨j,a,b⟩ => by
    obtain ⟨hm,hf⟩ := joinOk36 j a b
    refine ⟨join36 j a b, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩,?_⟩⟩
    have e : Finset.univ.filter (fun i => join36 j a b i = i) = {j} := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,hf,Finset.mem_singleton]
    unfold fixedCount
    rw [e,Finset.card_singleton]
  have inj : Function.Injective J := by
    rintro ⟨j,a,b⟩ ⟨l,c,d⟩ h
    have e : join36 j a b = join36 l c d := congrArg Subtype.val h
    have ej : j = l := (joinOk36 l c d).2 j |>.mp (e ▸ ((joinOk36 j a b).2 j).mpr rfl)
    subst l
    have ea : a = c := by
      apply Subtype.ext
      funext t
      by_cases ht : t < j.val
      · let i : Fin (n+1) := ⟨j.val-1-t,by omega⟩
        have ei := congrArg (fun f : ChainMap (n+1) => (f i).val) e
        change (join36 j a b i).val = (join36 j c d i).val at ei
        have hi : i.val < j.val := by dsimp [i]; omega
        have et : j.val-1-i.val = t := by dsimp [i]; omega
        simp only [join36,ite_eq_left hi,et] at ei
        have := a.property.2.1 t ht
        have := c.property.2.1 t ht
        omega
      · rw [a.property.1 t (le_of_not_gt ht), c.property.1 t (le_of_not_gt ht)]
    have eb : b = d := by
      apply Subtype.ext
      funext t
      by_cases ht : t < n-j.val
      · let i : Fin (n+1) := ⟨j.val+1+t,by omega⟩
        have hi : j.val < i.val := by dsimp [i]; omega
        have et : i.val-j.val-1 = t := by dsimp [i]; omega
        have ei := congrArg (fun f : ChainMap (n+1) => (f i).val) e
        change (join36 j a b i).val = (join36 j c d i).val at ei
        simp only [join36,ite_eq_right (not_lt_of_ge hi.le),ite_eq_right hi.ne',et] at ei
        omega
      · rw [b.property.1 t (le_of_not_gt ht), d.property.1 t (le_of_not_gt ht)]
    subst c
    subst d
    rfl
  have sur : Function.Surjective J := by
    rintro ⟨f,hf⟩
    obtain ⟨h,hc⟩ := Finset.mem_filter.mp hf
    have hm := (Finset.mem_filter.mp h).2
    obtain ⟨j,hj,hl,hr⟩ := shape36 f hm hc
    obtain ⟨a,b,e⟩ := back36 f hm j hj hl hr
    exact ⟨⟨j,a,b⟩,Subtype.ext e⟩
  change T.card = _
  rw [← Fintype.card_coe, ← Fintype.card_congr (Equiv.ofBijective J ⟨inj,sur⟩),
    ← Fintype.card_congr (split26 n), count26]

open Audit.A8702

theorem cut36 {n : ℕ} (f : ChainMap (n+1)) (hm : Monotone f) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ n+1 ∧ (∀ i, (f i).val < t ↔ i.val < t) ∧
      ((Finset.univ.filter (fun i => f i = i ∧ i.val < t)).card = 1) := by
  let e : ChainMap (n+1) := f^[n+1]
  let j := e 0
  have mono : Monotone e := stepMono36 hm (n+1)
  have fixed : f j = j := stable36 hm 0
  let S := Finset.univ.filter (fun i => e i = j)
  have mem (i : Fin (n+1)) : i ∈ S ↔ e i = j := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have ne : S.Nonempty := ⟨0, (mem 0).mpr rfl⟩
  let b := S.max' ne
  have eb : e b = j := (mem b).mp (S.max'_mem ne)
  have pref (i : Fin (n+1)) : i.val < b.val+1 ↔ e i = j := by
    constructor
    · intro hi
      have hib : i ≤ b := Nat.le_of_lt_succ hi
      exact le_antisymm ((mono hib).trans eb.le) (mono (Fin.zero_le i))
    · intro hi
      exact Nat.lt_succ_of_le (Fin.le_def.mp (S.le_max' i ((mem i).mpr hi)))
  have step (i : Fin (n+1)) : e (f i) = e i := by
    change f^[n+1+1] i = f^[n+1] i
    rw [Function.iterate_succ_apply']
    exact stable36 hm i
  refine ⟨b.val+1, Nat.succ_pos _, b.isLt, ?_, ?_⟩
  · intro i
    rw [pref, pref, step]
  · apply Finset.card_eq_one.mpr
    refine ⟨j, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, pref]
    constructor
    · rintro ⟨hi, he⟩
      exact (Function.iterate_fixed hi (n+1)).symm.trans he
    · rintro rfl
      exact ⟨fixed, Function.iterate_fixed fixed (n+1)⟩

open Audit.A8702 Function

theorem noFix36 (n : ℕ) : num26 allO (n+1) 0 = 0 := by
  unfold num26
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f h
  obtain ⟨hf, he⟩ := Finset.mem_filter.mp h
  have hm : Monotone f := (Finset.mem_filter.mp hf).2
  have hp : 0 < fixedCount f := Finset.card_pos.mpr
    ⟨f^[n+1] 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, stable36 hm 0⟩⟩
  exact hp.ne' he

theorem cutUniq36 {n : ℕ} (f : ChainMap n) (hm : Monotone f) (s t : ℕ)
    (hs : s ≤ n) (ht : t ≤ n)
    (fs : ∀ i, (f i).val < s ↔ i.val < s) (ft : ∀ i, (f i).val < t ↔ i.val < t)
    (cs : (Finset.univ.filter (fun i => f i = i ∧ i.val < s)).card = 1)
    (ct : (Finset.univ.filter (fun i => f i = i ∧ i.val < t)).card = 1) : s = t := by
  let F := fun k : ℕ => Finset.univ.filter (fun i => f i = i ∧ i.val < k)
  have strict (a b : ℕ) (lt : a < b) (hb : b ≤ n)
      (fa : ∀ i, (f i).val < a ↔ i.val < a) (fb : ∀ i, (f i).val < b ↔ i.val < b) :
      (F a).card < (F b).card := by
    let j : Fin n := ⟨a, lt_of_lt_of_le lt hb⟩
    have bounds (k : ℕ) : ¬ (f^[k] j).val < a ∧ (f^[k] j).val < b := by
      induction k with
      | zero => exact ⟨lt_irrefl a, lt⟩
      | succ k ih =>
        rw [iterate_succ_apply', fa, fb]
        exact ih
    apply Finset.card_lt_card
    constructor
    · intro i hi
      obtain ⟨hu, he, ha⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hu, he, ha.trans lt⟩
    · intro sub
      have hj : f^[n] j ∈ F b :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, stable36 hm j, (bounds n).2⟩
      exact (bounds n).1 (Finset.mem_filter.mp (sub hj)).2.2
  change (F s).card = 1 at cs
  change (F t).card = 1 at ct
  rcases lt_trichotomy s t with h | h | h
  · have := strict s t h ht fs ft
    omega
  · exact h
  · have := strict t s h hs ft fs
    omega

open Audit.A8702

def append36 {n : ℕ} (t : ℕ) (ht : t ≤ n) (a : ChainMap t) (b : ChainMap (n-t)) :
    ChainMap n := fun i =>
  if h : i.val < t then
    ⟨(a ⟨i.val,h⟩).val, Nat.lt_of_lt_of_le (Fin.isLt _) ht⟩
  else
    let j : Fin (n-t) := ⟨i.val - t, by omega⟩
    ⟨t + (b j).val, by have := (b j).isLt; omega⟩

theorem appOk36 {n t : ℕ} (ht : t ≤ n) (a : ChainMap t) (b : ChainMap (n-t)) :
    (Monotone (append36 t ht a b) ↔ Monotone a ∧ Monotone b) ∧
    fixedCount (append36 t ht a b) = fixedCount a + fixedCount b ∧
    (∀ i, ((append36 t ht a b) i).val < t ↔ i.val < t) ∧
    (Finset.univ.filter (fun i => append36 t ht a b i = i ∧ i.val < t)).card =
      fixedCount a := by
  let f := append36 t ht a b
  let L : Fin t → Fin n := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩
  let R : Fin (n-t) → Fin n := fun i => ⟨t + i.val, by omega⟩
  have lv (i : Fin t) : (L i).val = i.val := rfl
  have rv (i : Fin (n-t)) : (R i).val = t + i.val := rfl
  have fl (i : Fin t) : f (L i) = L (a i) := by
    change append36 t ht a b (L i) = _
    rw [append36, dite_eq_left (show (L i).val < t from i.isLt)]
  have fr (i : Fin (n-t)) : f (R i) = R (b i) := by
    change append36 t ht a b (R i) = _
    rw [append36, dite_eq_right (show ¬(R i).val < t by rw [rv]; omega)]
    have hj : (⟨(R i).val - t, by rw [rv]; omega⟩ : Fin (n-t)) = i :=
      Fin.ext (Nat.add_sub_cancel_left _ _)
    apply Fin.ext
    change t + (b ⟨(R i).val - t, by rw [rv]; omega⟩).val = t + (b i).val
    rw [hj]
  have split (i : Fin n) : (∃ j, i = L j) ∨ (∃ j, i = R j) := by
    by_cases h : i.val < t
    · exact Or.inl ⟨⟨i.val,h⟩,rfl⟩
    · refine Or.inr ⟨⟨i.val - t,by omega⟩,Fin.ext ?_⟩
      rw [rv]
      exact (Nat.add_sub_of_le (by omega : t ≤ i.val)).symm
  have ll (i j : Fin t) : L i ≤ L j ↔ i ≤ j := Iff.rfl
  have rr (i j : Fin (n-t)) : R i ≤ R j ↔ i ≤ j := by
    change t + i.val ≤ t + j.val ↔ i.val ≤ j.val
    omega
  have lr (i : Fin t) (j : Fin (n-t)) : L i < R j := by
    change i.val < t + j.val
    omega
  have il : Function.Injective L := by
    intro i j e
    exact Fin.ext ((lv i).symm.trans ((congrArg Fin.val e).trans (lv j)))
  have ir : Function.Injective R := fun _ _ e =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  have ca : (Finset.univ.filter (fun i => f i = i ∧ i.val < t)).card =
      fixedCount a := by
    symm
    unfold fixedCount
    refine Finset.card_bij (fun i _ => L i) ?_ (fun _ _ _ _ e => il e) ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (fl i).trans (congrArg L (Finset.mem_filter.mp hi).2), i.isLt⟩
    · intro i hi
      obtain ⟨_, hfi, hlt⟩ := Finset.mem_filter.mp hi
      rcases split i with ⟨j,rfl⟩|⟨j,rfl⟩
      · exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,il ((fl j).symm.trans hfi)⟩,rfl⟩
      · rw [rv] at hlt
        omega
  have cb : (Finset.univ.filter (fun i => f i = i ∧ ¬i.val < t)).card =
      fixedCount b := by
    symm
    unfold fixedCount
    refine Finset.card_bij (fun i _ => R i) ?_ (fun _ _ _ _ e => ir e) ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (fr i).trans (congrArg R (Finset.mem_filter.mp hi).2), by rw [rv]; omega⟩
    · intro i hi
      obtain ⟨_, hfi, hlt⟩ := Finset.mem_filter.mp hi
      rcases split i with ⟨j,rfl⟩|⟨j,rfl⟩
      · exact (hlt j.isLt).elim
      · exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ir ((fr j).symm.trans hfi)⟩,rfl⟩
  refine ⟨?_, ?_, ?_, ca⟩
  · change Monotone f ↔ _
    constructor
    · intro h
      constructor
      · intro i j hij
        have e := h ((ll i j).mpr hij)
        rw [fl, fl] at e
        exact (ll _ _).mp e
      · intro i j hij
        have e := h ((rr i j).mpr hij)
        rw [fr, fr] at e
        exact (rr _ _).mp e
    · rintro ⟨ha,hb⟩ i j hij
      rcases split i with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases split j with ⟨v,rfl⟩|⟨v,rfl⟩
      · rw [fl, fl]
        exact (ll _ _).mpr (ha ((ll _ _).mp hij))
      · rw [fl, fr]
        exact (lr _ _).le
      · exact (not_le_of_gt (lr v u) hij).elim
      · rw [fr, fr]
        exact (rr _ _).mpr (hb ((rr _ _).mp hij))
  · have e := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun i => f i = i)) (fun i => i.val < t)
    rw [Finset.filter_filter, Finset.filter_filter, ca, cb] at e
    exact e.symm
  · change ∀ i, (f i).val < t ↔ i.val < t
    intro i
    rcases split i with ⟨u,rfl⟩|⟨u,rfl⟩
    · rw [fl]
      exact iff_of_true (a u).isLt u.isLt
    · rw [fr,rv,rv]
      omega

open Audit.A8702

theorem uncat36 {n t : ℕ} (ht : t ≤ n) (f : ChainMap n)
    (hf : ∀ i, (f i).val < t ↔ i.val < t) :
    ∃ (a : ChainMap t) (b : ChainMap (n-t)), append36 t ht a b = f := by
  let a : ChainMap t := fun i =>
    ⟨(f ⟨i.val, lt_of_lt_of_le i.isLt ht⟩).val, (hf _).mpr i.isLt⟩
  let b : ChainMap (n-t) := fun i =>
    ⟨(f ⟨t+i.val, by omega⟩).val - t, by
      have hi : i.val < n - t := i.isLt
      have h := (f ⟨t+i.val, by omega⟩).isLt
      omega⟩
  refine ⟨a,b,?_⟩
  funext i
  apply Fin.ext
  unfold append36
  split
  · rfl
  · rename_i hi
    have left : t ≤ (f i).val := le_of_not_gt fun h => hi ((hf i).mp h)
    change t + ((f ⟨t+(i.val-t), by omega⟩).val - t) = (f i).val
    have eq : (⟨t+(i.val-t), by omega⟩ : Fin n) = i := Fin.ext (Nat.add_sub_of_le (le_of_not_gt hi))
    rw [eq, Nat.add_sub_of_le left]

theorem injApp36 {n t : ℕ} (ht : t ≤ n) (a c : ChainMap t) (b d : ChainMap (n-t))
    (he : append36 t ht a b = append36 t ht c d) : a = c ∧ b = d := by
  constructor
  · funext i
    have e := congrArg Fin.val (congrFun he ⟨i.val, lt_of_lt_of_le i.isLt ht⟩)
    simp only [append36, dite_eq_left i.isLt] at e
    exact Fin.ext e
  · funext i
    have e := congrArg Fin.val (congrFun he ⟨t+i.val, by omega⟩)
    have h : ¬t+i.val < t := by omega
    simp only [append36, dite_eq_right h] at e
    have eq : (⟨t+i.val-t, by omega⟩ : Fin (n-t)) = i := Fin.ext (Nat.add_sub_cancel_left t i.val)
    rw [eq] at e
    exact Fin.ext (Nat.add_left_cancel e)

open Audit.A8702
noncomputable def layer36 (n k : ℕ) := (allO n).filter fun f => fixedCount f = k
theorem countRec36 (n k : ℕ) : num26 allO (n+1) (k+1) =
    ∑ i : Fin (n+1), catalan (i.val+1) * num26 allO (n-i.val) k := by
  classical
  let B := Σ i : Fin (n+1), ↥(layer36 (i.val+1) 1) × ↥(layer36 (n+1-(i.val+1)) k)
  let J : B → ↥(layer36 (n+1) (k+1)) := fun ⟨i,a,b⟩ => by
    have ha := Finset.mem_filter.mp a.property
    have hb := Finset.mem_filter.mp b.property
    have h := appOk36 (show i.val+1 ≤ n+1 from i.isLt) a.val b.val
    refine ⟨append36 (i.val+1) i.isLt a.val b.val, Finset.mem_filter.mpr ⟨?_,?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1.mpr
        ⟨(Finset.mem_filter.mp ha.1).2,(Finset.mem_filter.mp hb.1).2⟩⟩
    · rw [h.2.1,ha.2,hb.2, Nat.add_comm]
  have inj : Function.Injective J := by
    rintro ⟨i,a,b⟩ ⟨j,c,d⟩ he
    have e : append36 (i.val+1) i.isLt a.val b.val = append36 (j.val+1) j.isLt c.val d.val :=
      congrArg Subtype.val he
    have ei : i = j := by
      have hi := appOk36 (show i.val+1 ≤ n+1 from i.isLt) a.val b.val
      have hj := appOk36 (show j.val+1 ≤ n+1 from j.isLt) c.val d.val
      have ha := Finset.mem_filter.mp a.property
      have hb := Finset.mem_filter.mp b.property
      have hc := Finset.mem_filter.mp c.property
      have hm := hi.1.mpr ⟨(Finset.mem_filter.mp ha.1).2,(Finset.mem_filter.mp hb.1).2⟩
      have h := cutUniq36 _ hm (i.val+1) (j.val+1) i.isLt j.isLt hi.2.2.1
        (by rw [e]; exact hj.2.2.1) (hi.2.2.2.trans ha.2)
        (by rw [e]; exact hj.2.2.2.trans hc.2)
      exact Fin.ext (Nat.succ.inj h)
    subst j
    obtain ⟨h₁,h₂⟩ := injApp36 (show i.val+1 ≤ n+1 from i.isLt) a.val c.val b.val d.val e
    have : a = c := Subtype.ext h₁
    have : b = d := Subtype.ext h₂
    subst c
    subst d
    rfl
  have sur : Function.Surjective J := by
    rintro ⟨f,hf⟩
    obtain ⟨ho,hk⟩ := Finset.mem_filter.mp hf
    have hm := (Finset.mem_filter.mp ho).2
    obtain ⟨t,hp,ht,hs,hc⟩ := cut36 f hm
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨a,b,rfl⟩ := uncat36 ht f hs
      obtain ⟨h,hcount,_,hl⟩ := appOk36 ht a b
      have ha : fixedCount a = 1 := hl.symm.trans hc
      have hb : fixedCount b = k := by omega
      exact ⟨⟨⟨t,ht⟩,⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(h.mp hm).1⟩,ha⟩⟩,⟨b,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(h.mp hm).2⟩,hb⟩⟩⟩,Subtype.ext rfl⟩
  change (layer36 (n+1) (k+1)).card = _
  rw [← Fintype.card_coe, ← Fintype.card_congr (Equiv.ofBijective J ⟨inj,sur⟩)]
  unfold B
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Nat.add_sub_add_right]
  exact congrArg (fun x => x * num26 allO (n-i.val) k) (ucount36 i.val)

open Audit.A8702

theorem countRange36 (n k : ℕ) :
    num26 allO (n+1) (k+1) = ∑ i ∈ Finset.range (n+1),
      catalan (i+1) * num26 allO (n-i) k := by
  rw [countRec36]
  exact Fin.sum_univ_eq_sum_range (fun i => catalan (i+1) * num26 allO (n-i) k) (n+1)

theorem zeroRow36 (k : ℕ) : num26 allO 0 (k+1) = 0 := by
  unfold num26
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro f hf
  have h := (Finset.mem_filter.mp hf).2
  simp [fixedCount] at h

theorem recShift36 (k n : ℕ) : num26 allO (n+1) (k+1) =
    num26 allO n (k+2) + 2 * num26 allO n (k+1) + num26 allO n k := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero =>
      rw [countRange36 0 0, zeroRow36 1, zeroRow36 0]
      simp [catalan_succ]
    | succ n =>
      change num26 allO (n+1+1) 1 =
        num26 allO (n+1) 2 + 2 * num26 allO (n+1) 1 + num26 allO (n+1) 0
      rw [ucount36, ucount36, noFix36, countRange36 n 1]
      have hcat : catalan (n+1+1) = ∑ i ∈ Finset.range (n+1+1),
          catalan i * catalan (n+1-i) := by
        rw [catalan_succ (n+1)]
        exact Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (n+1-i)) (n+1+1)
      rw [hcat, Finset.sum_range_succ', Finset.sum_range_succ _ n,
        Finset.sum_range_succ (fun i => catalan (i+1) * num26 allO (n-i) 1) n]
      have eq : (∑ i ∈ Finset.range n, catalan (i+1) * catalan (n+1-(i+1))) =
          ∑ i ∈ Finset.range n, catalan (i+1) * num26 allO (n-i) 1 := by
        apply Finset.sum_congr rfl
        intro i hi
        have lt := Finset.mem_range.mp hi
        rw [Nat.add_sub_add_right, show n-i = (n-i-1)+1 by omega, ucount36]
      rw [eq, Nat.sub_self, Nat.sub_self, zeroRow36 0, Nat.sub_zero, catalan_zero]
      ring
  | succ k ih =>
    cases n with
    | zero =>
      rw [countRange36 0 (k+1), Finset.sum_range_succ]
      simp [zeroRow36]
    | succ n =>
      rw [countRange36 (n+1) (k+1), Finset.sum_range_succ, Nat.sub_self,
        zeroRow36, mul_zero, add_zero, countRange36 n (k+2), countRange36 n (k+1),
        countRange36 n k, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have lt := Finset.mem_range.mp hi
      rw [show n+1-i = (n-i)+1 by omega, ih]
      ring

theorem prove_claim_13 : Audit.A8702.claim_13 := by
  intro n k hk _
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  change (num26 allO n (j+2) : ℤ) =
    (num26 allO (n+1) (j+1) : ℤ) - 2 * (num26 allO n (j+1) : ℤ) - (num26 allO n j : ℤ)
  rw [recShift36 j n]
  omega

end Sub.S9259
