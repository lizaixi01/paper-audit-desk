import Mathlib
import Audit.A7454

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9238

open Audit.A7454
open scoped BigOperators

def w528prev {A : Type} [DecidableEq A] {n : ℕ} (x : Fin n → A) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => j < i ∧ x j = x i)).card

lemma w528_update_self {A : Type} [DecidableEq A] (na : A → ℕ) (a : A) (v : ℕ) :
    Function.update na a v a = v := by
  simp [Function.update]

lemma w528_update_ne {A : Type} [DecidableEq A] (na : A → ℕ) {a b : A} (v : ℕ)
    (h : b ≠ a) : Function.update na a v b = na b := by
  simp [Function.update, h]

lemma w528_prod_range_sub_factorial (m : ℕ) :
    ∏ k ∈ Finset.range m, (m - k) = Nat.factorial m := by
  have h : ∏ k ∈ Finset.range m, (m - k)
      = ∏ k ∈ Finset.range m, ((m - 1 - k) + 1) := by
    apply Finset.prod_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    omega
  rw [h, Finset.prod_range_reflect (fun j => j + 1) m,
    Finset.prod_range_add_one_eq_factorial]

lemma w528_mem_typeSet {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {na : A → ℕ}
    {x : Fin n → A} :
    x ∈ typeSet n na ↔
      ∀ a, (Finset.univ.filter (fun i : Fin n => x i = a)).card = na a := by
  simp [typeSet]

lemma w528_prev_lt {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {na : A → ℕ}
    {x : Fin n → A} (hx : x ∈ typeSet n na) (i : Fin n) :
    w528prev x i < na (x i) := by
  have hsub : Finset.univ.filter (fun j : Fin n => j < i ∧ x j = x i)
      ⊂ Finset.univ.filter (fun j : Fin n => x j = x i) := by
    constructor
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.2
    · intro hle
      have hi : i ∈ Finset.univ.filter (fun j : Fin n => x j = x i) := by
        simp
      have := hle hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact lt_irrefl i this.1
  have hcard := Finset.card_lt_card hsub
  rw [w528_mem_typeSet.mp hx (x i)] at hcard
  exact hcard

lemma w528_prev_lt_of_lt {A : Type} [DecidableEq A] {n : ℕ} {x : Fin n → A}
    {i j : Fin n} (hij : i < j) (hxij : x i = x j) :
    w528prev x i < w528prev x j := by
  apply Finset.card_lt_card
  constructor
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨lt_trans hk.1 hij, by rw [hk.2, hxij]⟩
  · intro hle
    have hi : i ∈ Finset.univ.filter (fun k : Fin n => k < j ∧ x k = x j) := by
      simp [hij, hxij]
    have := hle hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact lt_irrefl i this.1

lemma w528_prev_inj {A : Type} [DecidableEq A] {n : ℕ} {x : Fin n → A} {a : A}
    {i j : Fin n} (hi : x i = a) (hj : x j = a)
    (h : w528prev x i = w528prev x j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have := w528_prev_lt_of_lt (x := x) hlt (by rw [hi, hj])
    omega
  · exact heq
  · have := w528_prev_lt_of_lt (x := x) hgt (by rw [hj, hi])
    omega

lemma w528_numerator {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {na : A → ℕ}
    {x : Fin n → A} (hx : x ∈ typeSet n na) :
    ∏ i : Fin n, (na (x i) - w528prev x i) = ∏ a, Nat.factorial (na a) := by
  rw [← Finset.prod_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset A))
    (g := x) (fun i _ => Finset.mem_univ (x i))
    (fun i => na (x i) - w528prev x i)]
  apply Finset.prod_congr rfl
  intro a _
  have hterm : ∏ i ∈ Finset.univ.filter (fun i : Fin n => x i = a),
        (na (x i) - w528prev x i)
      = ∏ i ∈ Finset.univ.filter (fun i : Fin n => x i = a),
        (na a - w528prev x i) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hi]
  rw [hterm, ← w528_prod_range_sub_factorial (na a)]
  have hcard : (Finset.univ.filter (fun i : Fin n => x i = a)).card = na a :=
    w528_mem_typeSet.mp hx a
  have himage : (Finset.univ.filter (fun i : Fin n => x i = a)).image (w528prev x)
      = Finset.range (na a) := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      obtain ⟨i, hi, rfl⟩ := hk
      simp only [Finset.mem_range]
      have := w528_prev_lt hx i
      rw [hi] at this
      exact this
    · have hinj : Set.InjOn (w528prev x)
          (Finset.univ.filter (fun i : Fin n => x i = a)) := by
        intro i hi j hj h
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        exact w528_prev_inj hi hj h
      rw [Finset.card_range, ← hcard, Finset.card_image_of_injOn hinj]
  apply Finset.prod_bij (fun i _ => w528prev x i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_range]
    have := w528_prev_lt hx i
    rw [hi] at this
    exact this
  · intro i hi j hj h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact w528_prev_inj hi hj h
  · intro k hk
    rw [← himage] at hk
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨i, hi, hik⟩ := hk
    exact ⟨i, by simp [hi], hik⟩
  · intro i _
    rfl

lemma w528_drawProb_eq {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {na : A → ℕ}
    {x : Fin n → A} (hx : x ∈ typeSet n na) :
    drawProb na x = (∏ a, (Nat.factorial (na a) : ℝ)) / (Nat.factorial n : ℝ) := by
  unfold drawProb
  rw [Finset.prod_div_distrib]
  congr 1
  · rw [← Nat.cast_prod, ← Nat.cast_prod]
    congr 1
    exact w528_numerator hx
  · rw [← Nat.cast_prod]
    congr 1
    rw [Fin.prod_univ_eq_prod_range (fun k => n - k) n]
    exact w528_prod_range_sub_factorial n

lemma w528_count_cons {A : Type} [DecidableEq A] {m : ℕ} (a b : A) (y : Fin m → A) :
    (Finset.univ.filter (fun i : Fin (m + 1) => (Fin.cons a y : Fin (m + 1) → A) i = b)).card
      = (if a = b then 1 else 0)
        + (Finset.univ.filter (fun i : Fin m => y i = b)).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma w528_prev_cons {A : Type} [DecidableEq A] {m : ℕ} (a : A) (y : Fin m → A)
    (i : Fin m) :
    w528prev (Fin.cons a y : Fin (m + 1) → A) i.succ
      = (if a = y i then 1 else 0) + w528prev y i := by
  unfold w528prev
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  congr 1
  · simp [Fin.cons_zero, Fin.cons_succ]
  · apply Finset.sum_congr rfl
    intro j _
    simp [Fin.cons_succ, Fin.succ_lt_succ_iff]

lemma w528_drawProb_cons {A : Type} [Fintype A] [DecidableEq A] {m : ℕ}
    (na : A → ℕ) (a : A) (y : Fin m → A) :
    drawProb na (Fin.cons a y : Fin (m + 1) → A)
      = (na a : ℝ) / (m + 1 : ℝ)
        * drawProb (Function.update na a (na a - 1)) y := by
  unfold drawProb
  rw [Fin.prod_univ_succ]
  have h0 : (Finset.univ.filter
        (fun j : Fin (m + 1) => j < 0 ∧ (Fin.cons a y : Fin (m + 1) → A) j = (Fin.cons a y : Fin (m + 1) → A) 0)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    simp
  rw [h0]
  simp only [Fin.cons_zero, Nat.sub_zero, Fin.val_zero, Nat.sub_zero]
  congr 1
  · norm_cast
  · apply Finset.prod_congr rfl
    intro i _
    rw [Fin.cons_succ]
    have hprev : (Finset.univ.filter
          (fun j : Fin (m + 1) => j < i.succ ∧ (Fin.cons a y : Fin (m + 1) → A) j = y i)).card
        = (if a = y i then 1 else 0) + w528prev y i := by
      have h := w528_prev_cons a y i
      unfold w528prev at h
      rw [Fin.cons_succ] at h
      exact h
    rw [hprev]
    have hnum : na (y i) - ((if a = y i then 1 else 0) + w528prev y i)
        = Function.update na a (na a - 1) (y i) - w528prev y i := by
      by_cases h : a = y i
      · simp only [h, if_true]
        rw [← h, w528_update_self na a (na a - 1)]
        omega
      · simp only [h, if_false, zero_add]
        rw [w528_update_ne na (na a - 1) (Ne.symm h)]
    rw [hnum]
    have hden : m + 1 - (i.succ : ℕ) = m - (i : ℕ) := by
      simp [Fin.val_succ]
    rw [hden]
    rfl

lemma w528_sum_drawProb {A : Type} [Fintype A] [DecidableEq A] :
    ∀ (n : ℕ) (na : A → ℕ), ∑ a, na a = n →
      ∑ x ∈ typeSet n na, drawProb na x = 1 := by
  intro n
  induction n with
  | zero =>
    intro na hna
    have hna0 : ∀ a, na a = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg
        (s := (Finset.univ : Finset A)) (f := na)
        (fun a _ => Nat.zero_le _)).mp hna
      intro a
      exact h a (Finset.mem_univ a)
    have htype : typeSet 0 na = {fun i => (Nat.not_lt_zero i.val i.isLt).elim} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      constructor
      · rw [w528_mem_typeSet]
        intro a
        rw [hna0 a]
        simp
      · intro x _
        funext i
        exact (Nat.not_lt_zero i.val i.isLt).elim
    rw [htype, Finset.sum_singleton]
    simp [drawProb]
  | succ m ih =>
    intro na hna
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := typeSet (m + 1) na) (t := (Finset.univ : Finset A))
      (g := fun x => x 0) (fun x _ => Finset.mem_univ (x 0))
      (fun x => drawProb na x)]
    have hinner : ∀ a : A,
        ∑ x ∈ (typeSet (m + 1) na).filter (fun x => x 0 = a), drawProb na x
          = (na a : ℝ) / (m + 1 : ℝ) := by
      intro a
      by_cases ha : na a = 0
      · have hempty : (typeSet (m + 1) na).filter (fun x => x 0 = a) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx hx0
          have hcount := w528_mem_typeSet.mp hx a
          rw [ha] at hcount
          have hpos : 0 < (Finset.univ.filter
              (fun i : Fin (m + 1) => x i = a)).card := by
            rw [Finset.card_pos]
            exact ⟨0, by simp [hx0]⟩
          omega
        rw [hempty, Finset.sum_empty, ha]
        simp
      · have ha' : 0 < na a := Nat.pos_of_ne_zero ha
        set na' := Function.update na a (na a - 1) with hna'def
        have hsum' : ∑ b, na' b = m := by
          have h1 := Finset.add_sum_erase Finset.univ na (Finset.mem_univ a)
          have h2 := Finset.add_sum_erase Finset.univ na' (Finset.mem_univ a)
          have herase : ∑ b ∈ Finset.univ.erase a, na' b
              = ∑ b ∈ Finset.univ.erase a, na b := by
            apply Finset.sum_congr rfl
            intro b hb
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
            rw [hna'def, w528_update_ne na (na a - 1) hb]
          have hna'a : na' a = na a - 1 := by
            rw [hna'def, w528_update_self na a (na a - 1)]
          omega
        have hbij : ∑ x ∈ (typeSet (m + 1) na).filter (fun x => x 0 = a),
              drawProb na x
            = ∑ y ∈ typeSet m na',
              (na a : ℝ) / (m + 1 : ℝ) * drawProb na' y := by
          apply Finset.sum_bij' (fun x _ => Fin.tail x) (fun y _ => (Fin.cons a y : Fin (m + 1) → A))
          · intro x hx
            obtain ⟨hxmem, hx0⟩ := Finset.mem_filter.mp hx
            rw [w528_mem_typeSet] at hxmem ⊢
            intro b
            have hcount := hxmem b
            have hcons : x = (Fin.cons a (Fin.tail x) : Fin (m + 1) → A) := by
              have h := Fin.cons_self_tail x
              rw [hx0] at h
              exact h.symm
            rw [hcons, w528_count_cons] at hcount
            by_cases hb : a = b
            · subst hb
              simp only [if_true] at hcount
              rw [hna'def, w528_update_self na a (na a - 1)]
              omega
            · simp only [hb, if_false, zero_add] at hcount
              rw [hna'def, w528_update_ne na (na a - 1) (Ne.symm hb)]
              exact hcount
          · intro y hy
            apply Finset.mem_filter.mpr
            constructor
            · rw [w528_mem_typeSet] at hy ⊢
              intro b
              rw [w528_count_cons, hy b]
              by_cases hb : a = b
              · subst hb
                simp only [if_true]
                rw [hna'def, w528_update_self na a (na a - 1)]
                omega
              · simp only [hb, if_false, zero_add]
                rw [hna'def, w528_update_ne na (na a - 1) (Ne.symm hb)]
            · simp [Fin.cons_zero]
          · intro x hx
            have h := Fin.cons_self_tail x
            rw [(Finset.mem_filter.mp hx).2] at h
            exact h
          · intro y _
            exact Fin.tail_cons (α := fun _ : Fin (m + 1) => A) a y
          · intro x hx
            have hcons : x = (Fin.cons a (Fin.tail x) : Fin (m + 1) → A) := by
              have h := Fin.cons_self_tail x
              rw [(Finset.mem_filter.mp hx).2] at h
              exact h.symm
            rw [hcons, w528_drawProb_cons, hna'def]
            simp only [Fin.tail_cons]
        rw [hbij, ← Finset.mul_sum, ih na' hsum', mul_one]
    rw [Finset.sum_congr rfl (fun a _ => hinner a), ← Finset.sum_div]
    have hcast : (∑ a, (na a : ℝ)) = (m + 1 : ℝ) := by
      rw [← Nat.cast_sum, hna]
      push_cast
      ring
    rw [hcast]
    exact div_self (by positivity)

theorem prove_claim_2 : claim_2 := by
  intro A _ _ n na _ hna
  have hsum1 := w528_sum_drawProb n na hna
  have hcard_mul : ((typeSet n na).card : ℝ)
      * ((∏ a, (Nat.factorial (na a) : ℝ)) / (Nat.factorial n : ℝ)) = 1 := by
    have h : ∑ x ∈ typeSet n na, (∏ a, (Nat.factorial (na a) : ℝ)) / (Nat.factorial n : ℝ) = 1 := by
      rw [← hsum1]
      apply Finset.sum_congr rfl
      intro x hx
      exact (w528_drawProb_eq hx).symm
    rwa [Finset.sum_const, nsmul_eq_mul] at h
  have hcard_pos : (typeSet n na).card > 0 := by
    rcases Nat.eq_zero_or_pos (typeSet n na).card with h | h
    · rw [h] at hcard_mul
      simp at hcard_mul
    · exact h
  constructor
  · intro x hx
    rw [w528_drawProb_eq hx]
    apply eq_one_div_of_mul_eq_one_left
    rw [mul_comm]
    exact hcard_mul
  · exact hcard_pos

end Sub.S9238
