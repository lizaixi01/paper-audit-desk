import Audit.A8702
import Mathlib.Data.Sym.Card
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.List.OfFn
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
namespace Sub.S9191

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
open Audit.A8702

theorem prove_claim_5 : Audit.A8702.claim_5 := by
  intro n hn
  obtain _ | n := n
  · omega
  have hc : Nat.centralBinom (n+1) = 2 * Nat.multichoose (n+1) (n+1) := by
    rw [Nat.multichoose_eq, show n+1+(n+1)-1 = n+1+n by omega,
      Nat.centralBinom_eq_two_mul_choose, two_mul (n+1), ← Nat.add_assoc,
      Nat.choose_succ_succ' (n+1+n) n, Nat.choose_symm_add (a := n+1) (b := n), two_mul]
  have hp : 0 < Nat.multichoose (n+1) (n+1) := by
    rw [Nat.multichoose_eq]
    exact Nat.choose_pos (by omega)
  have hr : catalan (n+1) * ((n+1)+1) = 2 * Nat.multichoose (n+1) (n+1) := by
    rw [Nat.mul_comm, succ_mul_catalan_eq_centralBinom, hc]
  rw [prob26, ucount36, ocount36]
  have hpos : (0:ℝ) < Nat.multichoose (n+1) (n+1) := by exact_mod_cast hp
  apply (div_eq_div_iff hpos.ne' (by positivity)).mpr
  exact_mod_cast hr

end Sub.S9191
