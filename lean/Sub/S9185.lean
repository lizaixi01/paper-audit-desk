import Audit.A8663
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9185

open Audit.A8663

theorem delCons36 {q : ℕ} (a : Fin q) (l : List (Fin q)) :
    delSet (a :: l) = insert l ((delSet l).image (List.cons a)) := by
  ext x
  simp only [delSet, List.length_cons, Finset.mem_insert, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨i,hi,he⟩
    cases i with
    | zero => exact Or.inl he.symm
    | succ i =>
      exact Or.inr ⟨l.eraseIdx i, ⟨i, Nat.lt_of_succ_lt_succ hi, rfl⟩, he⟩
  · rintro (rfl | ⟨_, ⟨i,hi,rfl⟩, rfl⟩)
    · exact ⟨0, Nat.succ_pos _, rfl⟩
    · exact ⟨i+1, Nat.succ_lt_succ hi, rfl⟩

theorem delCard36 {q : ℕ} (y : List (Fin q)) : (delSet y).card = runs y := by
  induction y with
  | nil => simp [delSet, runs]
  | cons a l ih =>
    cases l with
    | nil => simp [delCons36, runs, show delSet ([] : List (Fin q)) = ∅ by simp [delSet]]
    | cons b l =>
      have inj : Function.Injective (List.cons a) := fun _ _ he => (List.cons.inj he).2
      rw [delCons36, runs]
      by_cases eq : a = b
      · subst b
        have mem : a :: l ∈ (delSet (a :: l)).image (List.cons a) := by
          exact Finset.mem_image.mpr ⟨l, Finset.mem_image.mpr
            ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩, rfl⟩
        rw [Finset.insert_eq_of_mem mem, Finset.card_image_of_injective _ inj, ih,
          ite_eq_left rfl, zero_add]
      · have nm : b :: l ∉ (delSet (b :: l)).image (List.cons a) := by
          intro hm
          obtain ⟨_, _, he⟩ := Finset.mem_image.mp hm
          exact eq (List.cons.inj he).1
        rw [Finset.card_insert_of_notMem nm, Finset.card_image_of_injective _ inj,
          ih, ite_eq_right eq, Nat.add_comm]

open Audit.A8663

theorem delRuns36 {q : ℕ} (y x : List (Fin q)) (hx : x ∈ delSet y) : runs x ≤ runs y := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  clear hx
  induction y generalizing i with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil =>
      cases i with
      | zero => exact Nat.zero_le _
      | succ i => simp
    | cons b t =>
      cases i with
      | zero =>
        change runs (b :: t) ≤ runs (a :: b :: t)
        change runs (b :: t) ≤ (if a = b then 0 else 1) + runs (b :: t)
        exact Nat.le_add_left _ _
      | succ i =>
        cases i with
        | zero =>
          change runs (a :: t) ≤ runs (a :: b :: t)
          cases t with
          | nil =>
            simp only [runs]
            omega
          | cons c t =>
            change (if a = c then 0 else 1) + runs (c :: t) ≤
              (if a = b then 0 else 1) + ((if b = c then 0 else 1) + runs (c :: t))
            by_cases h : a = b
            · subst b
              simp
            · rw [ite_eq_right h]
              split <;> omega
        | succ i =>
          change runs (a :: b :: t.eraseIdx i) ≤ runs (a :: b :: t)
          change (if a = b then 0 else 1) + runs (b :: t.eraseIdx i) ≤
            (if a = b then 0 else 1) + runs (b :: t)
          exact Nat.add_le_add (Nat.le_refl _) (ih (i + 1))

theorem posRuns36 {q : ℕ} (x : List (Fin q)) (hx : 0 < x.length) : 0 < runs x := by
  induction x with
  | nil => simp at hx
  | cons a t ih =>
    cases t with
    | nil => exact Nat.zero_lt_one
    | cons b l =>
      rw [runs]
      exact lt_of_lt_of_le (ih (by simp)) (Nat.le_add_left _ _)

open Audit.A8663

theorem len36 {q m : ℕ} (y : List (Fin q)) : y ∈ listsOfLen q m ↔ y.length = m := by
  induction m generalizing y with
  | zero => simp [listsOfLen]
  | succ m ih =>
    cases y with
    | nil => simp [listsOfLen]
    | cons b z =>
      rw [listsOfLen, List.length_cons, Nat.succ.injEq]
      constructor
      · intro h
        obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp h
        obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp ha
        cases eq
        exact (ih _).mp hw
      · intro h
        exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_image.mpr
          ⟨z, (ih z).mpr h, rfl⟩⟩

theorem step36 {q : ℕ} (m : ℕ) (f : ℕ → ℚ) :
    (∑ y ∈ listsOfLen q (m+2), f (runs y)) =
      ∑ y ∈ listsOfLen q (m+1), (f (runs y) + ((q : ℚ)-1) * f (runs y+1)) := by
  have dis : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin q)) : Set (Fin q))
      (fun a => (listsOfLen q (m+1)).image (fun y => a :: y)) := by
    intro a _ b _ hne
    apply Finset.disjoint_left.mpr
    intro y ha hb
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w,_,eq⟩ := Finset.mem_image.mp hb
    cases eq
    exact hne rfl
  rw [listsOfLen, Finset.sum_biUnion dis]
  calc
    _ = ∑ a : Fin q, ∑ y ∈ listsOfLen q (m+1), f (runs (a :: y)) := by
      refine Finset.sum_congr rfl ?_
      intro a _
      apply Finset.sum_image
      intro x _ y _ he
      exact (List.cons.inj he).2
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro y hy
      cases y with
      | nil =>
        have impossible := (len36 _).mp hy
        simp at impossible
      | cons b z =>
        let r := runs (b :: z)
        calc
          _ = ∑ a : Fin q, ((if a = b then f r - f (r+1) else 0) + f (r+1)) := by
            refine Finset.sum_congr rfl ?_
            intro a _
            rw [runs]
            by_cases h : a = b
            · simp [h, r]
            · simp [h, r, Nat.add_comm]
          _ = _ := by
            rw [Finset.sum_add_distrib]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp only [r]
            ring

open Audit.A8663

theorem weights36 {q : ℕ} (m : ℕ) (f : ℕ → ℚ) :
    (∑ y ∈ listsOfLen q (m+1), f (runs y)) =
      ∑ i ∈ Finset.range (m+1), (q : ℚ) * ((q : ℚ)-1)^i * (m.choose i : ℚ) * f (i+1) := by
  induction m generalizing f with
  | zero =>
    have h : listsOfLen q 1 = Finset.univ.image (fun x : Fin q => [x]) := by
      ext y
      simp [listsOfLen]
      exact exists_congr fun _ => eq_comm
    rw [h, Finset.sum_image]
    · simp [runs]
    · intro a _ b _ e
      exact (List.cons.inj e).1
  | succ m ih =>
    rw [step36 m f, ih (fun j => f j + ((q : ℚ)-1) * f (j+1))]
    let a := fun (n i : ℕ) =>
      (q : ℚ) * ((q : ℚ)-1)^i * (n.choose i : ℚ) * f (i+1)
    let b := fun i : ℕ =>
      (q : ℚ) * ((q : ℚ)-1)^i * (m.choose i : ℚ) * (((q : ℚ)-1) * f (i+1+1))
    have rec36 (i : ℕ) : a (m+1) (i+1) = b i + a m (i+1) := by
      dsimp only [a, b]
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
    have first : a (m+1) 0 = a m 0 := by simp [a]
    have last : a m (m+1) = 0 := by simp [a]
    simp only [mul_add, Finset.sum_add_distrib]
    change (∑ i ∈ Finset.range (m+1), a m i) + (∑ i ∈ Finset.range (m+1), b i) =
      ∑ i ∈ Finset.range (m+1+1), a (m+1) i
    have shift : (∑ i ∈ Finset.range (m+1), a m (i+1)) + a m 0 =
        ∑ i ∈ Finset.range (m+1), a m i := by
      calc
        _ = ∑ i ∈ Finset.range (m+1+1), a m i := (Finset.sum_range_succ' _ _).symm
        _ = _ := by rw [Finset.sum_range_succ, last, add_zero]
    symm
    rw [Finset.sum_range_succ', first]
    simp only [rec36, Finset.sum_add_distrib]
    rw [add_assoc, shift, add_comm]

theorem total36 (q m : ℕ) (hq : 2 ≤ q) :
    (∑ i ∈ Finset.range (m+1), (q : ℚ) * ((q : ℚ)-1)^i * (m.choose i : ℚ) *
      (1 / ((i+1 : ℕ) : ℚ))) =
    ((q : ℚ)^(m+2) - q) / (((q : ℚ)-1) * ((m+2 : ℕ) - 1 : ℚ)) := by
  have hp : 1 < (q : ℚ) := by exact_mod_cast (show 1 < q by omega)
  have hm : ((m+2 : ℕ) - 1 : ℚ) = ((m+1 : ℕ) : ℚ) := by push_cast; ring
  rw [hm]
  apply (eq_div_iff (mul_ne_zero (sub_pos.mpr hp).ne' (by positivity))).mpr
  rw [Finset.sum_mul]
  have hb := add_pow ((q : ℚ)-1) 1 (m+1)
  rw [sub_add_cancel, Finset.sum_range_succ'] at hb
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one] at hb
  calc
    _ = (q : ℚ) * ∑ i ∈ Finset.range (m+1),
        ((q : ℚ)-1)^(i+1) * ((m+1).choose (i+1) : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hc : (((m+1 : ℕ) : ℚ) * (m.choose i : ℚ)) / ((i+1 : ℕ) : ℚ) =
          ((m+1).choose (i+1) : ℚ) := by
        apply (div_eq_iff (by positivity)).mpr
        exact_mod_cast Nat.add_one_mul_choose_eq m i
      rw [← hc, pow_succ]
      ring
    _ = _ := by rw [eq_sub_iff_add_eq.mpr hb.symm, pow_succ (q : ℚ) (m+1)]; ring

open Audit.A8663
theorem prove_claim_1 : Audit.A8663.claim_1 := by
  intro q n hq hn C hlen hd
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  let w := fun x : List (Fin q) => (1 : ℚ) / runs x
  have len (y) (hy : y ∈ C) (x) (hx : x ∈ delSet y) : x.length = m+1 := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_range.mp hi
    rw [List.length_eraseIdx_of_lt hi', hlen y hy]
    omega
  have one (y) (hy : y ∈ C) : (1 : ℚ) ≤ ∑ x ∈ delSet y, w x := by
    have hp : (0 : ℚ) < runs y := by
      exact_mod_cast posRuns36 y (by rw [hlen y hy]; omega)
    calc
      (1 : ℚ) = ∑ _x ∈ delSet y, (1 : ℚ) / runs y := by
        rw [Finset.sum_const, delCard36, nsmul_eq_mul, mul_one_div, div_self hp.ne']
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        exact one_div_le_one_div_of_le (by exact_mod_cast posRuns36 x (by rw [len y hy x hx]; omega))
          (by exact_mod_cast delRuns36 y x hx)
  have sub : C.biUnion delSet ⊆ listsOfLen q (m+1) := by
    intro x hx
    obtain ⟨y,hy,hx⟩ := Finset.mem_biUnion.mp hx
    exact (len36 x).mpr (len y hy x hx)
  have dis : Set.PairwiseDisjoint (↑C : Set (List (Fin q))) delSet :=
    fun y hy z hz ne => hd y hy z hz ne
  calc
    (C.card : ℚ) = ∑ _y ∈ C, (1 : ℚ) := by simp
    _ ≤ ∑ y ∈ C, ∑ x ∈ delSet y, w x := Finset.sum_le_sum one
    _ = ∑ x ∈ C.biUnion delSet, w x := (Finset.sum_biUnion dis).symm
    _ ≤ ∑ x ∈ listsOfLen q (m+1), w x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg sub
      intro x _ _
      unfold w
      positivity
    _ = _ := (weights36 (q := q) m (fun i => 1 / (i : ℚ))).trans (total36 q m hq)

end Sub.S9185
