import Mathlib
import Audit.A7465

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9336

open Finset
open Audit.A7465

theorem cycNext_val_mod {k : ℕ} (j : Fin k) :
    (cycNext j).val = (j.val + 1) % k := by
  unfold cycNext
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · have hj : j.val + 1 = k := by have := j.isLt; omega
    simp [hj]

theorem cycNext_inj {k : ℕ} : Function.Injective (cycNext (k := k)) := by
  intro a b h
  apply Fin.ext
  have hv := congrArg Fin.val h
  rw [cycNext_val_mod, cycNext_val_mod] at hv
  have ha := a.isLt
  have hb := b.isLt
  by_cases h1 : a.val + 1 < k <;> by_cases h2 : b.val + 1 < k
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
    omega
  · have hb_eq : b.val + 1 = k := by omega
    rw [Nat.mod_eq_of_lt h1, hb_eq, Nat.mod_self] at hv
    omega
  · have ha_eq : a.val + 1 = k := by omega
    rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv
    omega
  · omega

theorem exists_cycNext_eq {k : ℕ} (hk : 0 < k) (j' : Fin k) :
    ∃ j : Fin k, cycNext j = j' := by
  by_cases h0 : j'.val = 0
  · refine ⟨⟨k - 1, by omega⟩, ?_⟩
    apply Fin.ext
    rw [cycNext_val_mod]
    have : (k - 1 + 1) % k = 0 := by
      rw [Nat.sub_add_cancel hk, Nat.mod_self]
    rw [this, h0]
  · refine ⟨⟨j'.val - 1, by have := j'.isLt; omega⟩, ?_⟩
    apply Fin.ext
    rw [cycNext_val_mod]
    have h1 : j'.val - 1 + 1 = j'.val := by omega
    rw [h1, Nat.mod_eq_of_lt j'.isLt]

theorem cycle_prod_zero_aux : ∀ k : ℕ, 1 ≤ k → ∀ (n : ℕ) (K : Type) [Field K]
    (A : Fin n → Fin n → K), 1 ≤ n → IsNil A → k ≤ n →
    ∀ i : Fin k → Fin n, Function.Injective i →
      ∏ j : Fin k, A (i j) (i (cycNext j)) = 0 := by
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ih hk n K _ A hn hnil hkn i hi
  by_contra hprod
  have hedge : ∀ j : Fin k, A (i j) (i (cycNext j)) ≠ 0 := by
    intro j hj
    exact hprod (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  have hentry : ∀ j j' : Fin k, j' ≠ cycNext j → A (i j) (i j') = 0 := by
    intro j j' hjj
    by_cases hk1 : k = 1
    · exfalso
      apply hjj
      apply Fin.ext
      have h1 := j.isLt
      have h2 := j'.isLt
      have e1 : j.val = 0 := by omega
      have e2 : j'.val = 0 := by omega
      rw [e2, cycNext_val_mod, e1, hk1]
    · set d : ℕ := if j'.val ≤ j.val then j.val - j'.val
        else j.val + k - j'.val with hddef
      have hd_lt : d < k := by
        rw [hddef]
        split_ifs <;> have := j.isLt <;> have := j'.isLt <;> omega
      have hL_lt : d + 1 < k := by
        by_contra hle
        push_neg at hle
        have hd_eq : d = k - 1 := by omega
        apply hjj
        apply Fin.ext
        rw [cycNext_val_mod]
        have hj1 := j.isLt
        have hj2 := j'.isLt
        rw [hddef] at hd_eq
        split_ifs at hd_eq with hcond
        · have hj_eq : j.val = k - 1 := by omega
          have hj'_eq : j'.val = 0 := by omega
          rw [hj'_eq, hj_eq]
          have hkk : k - 1 + 1 = k := by omega
          rw [hkk, Nat.mod_self]
        · have hj'_eq : j'.val = j.val + 1 := by omega
          rw [hj'_eq, Nat.mod_eq_of_lt (by omega)]
      set L : ℕ := d + 1 with hLdef
      have hs_val : ∀ t : Fin L, (⟨if j'.val + t.val < k then j'.val + t.val
          else j'.val + t.val - k, by
            have ht := t.isLt
            have hj2 := j'.isLt
            split_ifs <;> omega⟩ : Fin k).val =
          if j'.val + t.val < k then j'.val + t.val
          else j'.val + t.val - k := fun t => rfl
      set s : Fin L → Fin k := fun t =>
        ⟨if j'.val + t.val < k then j'.val + t.val
          else j'.val + t.val - k, by
            have ht := t.isLt
            have hj2 := j'.isLt
            split_ifs <;> omega⟩ with hsdef
      have hs_inj : Function.Injective s := by
        intro t1 t2 h
        apply Fin.ext
        have hv := congrArg Fin.val h
        rw [hsdef] at hv
        change (if j'.val + t1.val < k then j'.val + t1.val
            else j'.val + t1.val - k) =
          (if j'.val + t2.val < k then j'.val + t2.val
            else j'.val + t2.val - k) at hv
        have ht1 := t1.isLt
        have ht2 := t2.isLt
        split_ifs at hv <;> omega
      have hs_last : s ⟨d, by omega⟩ = j := by
        apply Fin.ext
        rw [hsdef]
        change (if j'.val + d < k then j'.val + d else j'.val + d - k) = j.val
        have hj1 := j.isLt
        have hj2 := j'.isLt
        by_cases hcond : j'.val ≤ j.val
        · have hd : d = j.val - j'.val := by rw [hddef, if_pos hcond]
          rw [hd]
          split_ifs <;> omega
        · have hd : d = j.val + k - j'.val := by rw [hddef, if_neg hcond]
          rw [hd]
          split_ifs <;> omega
      have hs_zero : s ⟨0, by omega⟩ = j' := by
        apply Fin.ext
        rw [hsdef]
        change (if j'.val + 0 < k then j'.val + 0 else j'.val + 0 - k) = j'.val
        have hj2 := j'.isLt
        split_ifs <;> omega
      have hprodL := ih L hL_lt (by omega) n K A hn hnil (by omega)
        (fun t => i (s t)) (hi.comp hs_inj)
      rw [Finset.prod_eq_zero_iff] at hprodL
      obtain ⟨t, _, ht0⟩ := hprodL
      have ht_last : t = ⟨d, by omega⟩ := by
        by_contra hne
        have ht_lt : t.val < d := by
          have := t.isLt
          have : t.val ≠ d := by
            intro he
            exact hne (Fin.ext he)
          omega
        have hcyc : cycNext t = ⟨t.val + 1, by omega⟩ := by
          apply Fin.ext
          rw [cycNext_val_mod]
          exact Nat.mod_eq_of_lt (by omega)
        have hs_val_mod : ∀ u : Fin L, (s u).val = (j'.val + u.val) % k := by
          intro u
          rw [hsdef]
          change (if j'.val + u.val < k then j'.val + u.val
              else j'.val + u.val - k) = (j'.val + u.val) % k
          have hu := u.isLt
          have hj2 := j'.isLt
          split_ifs with hcond
          · exact (Nat.mod_eq_of_lt hcond).symm
          · rw [Nat.mod_eq_sub_mod (by omega : k ≤ j'.val + u.val),
              Nat.mod_eq_of_lt (by omega)]
        have hs_cyc : s (cycNext t) = cycNext (s t) := by
          apply Fin.ext
          rw [hcyc, hs_val_mod, cycNext_val_mod, hs_val_mod]
          exact (Nat.mod_add_mod (j'.val + t.val) k 1).symm
        rw [hs_cyc] at ht0
        exact hedge (s t) ht0
      subst ht_last
      have hcyc_last : cycNext (⟨d, by omega⟩ : Fin L) = ⟨0, by omega⟩ := by
        apply Fin.ext
        rw [cycNext_val_mod]
        simp [hLdef]
      rw [hcyc_last, hs_last, hs_zero] at ht0
      exact ht0
  set x : Fin n → K := fun v => ∑ j : Fin k, if i j = v then 1 else 0 with hxdef
  have hx_cycle : ∀ j : Fin k, x (i j) = 1 := by
    intro j
    rw [hxdef]
    simp only []
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]
    · intro j' _ hj'
      rw [if_neg]
      intro he
      exact hj' (hi he)
    · simp
  have hx_out : ∀ v : Fin n, v ∉ Set.range i → x v = 0 := by
    intro v hv
    rw [hxdef]
    simp only []
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro he
    exact hv ⟨j, he⟩
  set y : ℕ → (Fin n → K) := fun m => (fun v => emul A v x)^[m] x with hydef
  have hy_ne : ∀ m : ℕ, ∀ j : Fin k, y m (i j) ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro j
      rw [hydef]
      simp only [Function.iterate_zero, id_eq]
      rw [hx_cycle j]
      exact one_ne_zero
    | succ m ihy =>
      intro j'
      have hstep : y (m + 1) (i j') =
          ∑ j : Fin k, y m (i j) * A (i j) (i j') := by
        have h1 : y (m + 1) = emul A (y m) x := by
          rw [hydef]
          exact Function.iterate_succ_apply' _ _ _
        rw [h1]
        simp only [emul]
        have h2 : (∑ v : Fin n, y m v * x v * A v (i j')) =
            ∑ v ∈ Finset.image i Finset.univ, y m v * x v * A v (i j') := by
          apply Eq.symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro v _ hv
          have hv' : v ∉ Set.range i := by
            intro hr
            obtain ⟨j, hj⟩ := hr
            exact hv (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
          rw [hx_out v hv']
          ring
        rw [h2, Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro j _
          rw [hx_cycle j]
          ring
        · intro a _ b _ hab
          exact hi hab
      rw [hstep]
      obtain ⟨j0, hj0⟩ := exists_cycNext_eq hk j'
      rw [Finset.sum_eq_single j0]
      · rw [← hj0]
        exact mul_ne_zero (ihy j0) (hedge j0)
      · intro j _ hjne
        have hne : j' ≠ cycNext j := by
          intro he
          apply hjne
          apply cycNext_inj
          rw [hj0, he]
        rw [hentry j j' hne]
        ring
      · simp
  obtain ⟨m, hmpos, hm⟩ := hnil x
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hfold : ∀ t : ℕ, ∀ init : Fin n → K,
      (List.replicate t x).foldl (fun a b => emul A a b) init =
        (fun v => emul A v x)^[t] init := by
    intro t
    induction t with
    | zero => intro init; rfl
    | succ t iht =>
      intro init
      rw [List.replicate_succ, List.foldl_cons, iht]
      exact (Function.iterate_succ_apply _ _ _).symm
  have hright : rightProd A (List.replicate (m' + 1) x) = y m' := by
    rw [List.replicate_succ]
    show (List.replicate m' x).foldl (fun a b => emul A a b) x = y m'
    rw [hfold, hydef]
  rw [hright] at hm
  exact hy_ne m' ⟨0, hk⟩ (by rw [hm]; rfl)

theorem claimOneAux : Audit.A7465.claim_1 := by
  intro n K _ A hn hnil k hk hkn i hi
  exact cycle_prod_zero_aux k hk n K A hn hnil hkn i hi

theorem foldl_pos_aux {n : ℕ} {K : Type} [Field K] (A : Fin n → Fin n → K)
    (σ : Equiv.Perm (Fin n))
    (hA : ∀ i j : Fin n, j.val ≤ i.val → A (σ i) (σ j) = 0) :
    ∀ (l : List (Fin n → K)) (a : Fin n → K) (t : ℕ),
      (∀ k : Fin n, a k ≠ 0 → t ≤ (σ.symm k).val) →
      ∀ k : Fin n, l.foldl (fun u v => emul A u v) a k ≠ 0 →
        t + l.length ≤ (σ.symm k).val := by
  intro l
  induction l with
  | nil =>
    intro a t ha k hk
    simp only [List.foldl_nil, List.length_nil, add_zero]
    exact ha k hk
  | cons b xs ih =>
    intro a t ha k hk
    rw [List.foldl_cons] at hk
    have hstep : ∀ m : Fin n, emul A a b m ≠ 0 → t + 1 ≤ (σ.symm m).val := by
      intro m hm
      have hsum : (∑ i : Fin n, a i * b i * A i m) ≠ 0 := hm
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
      have hai : a i ≠ 0 := fun h => hi (by rw [h]; ring)
      have hAim : A i m ≠ 0 := fun h => hi (by rw [h]; ring)
      have hlt : (σ.symm i).val < (σ.symm m).val := by
        by_contra hle
        push_neg at hle
        apply hAim
        have h := hA (σ.symm i) (σ.symm m) hle
        rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
      have := ha i hai
      omega
    have h := ih (emul A a b) (t + 1) hstep k hk
    simp only [List.length_cons]
    omega

theorem upper_to_right_aux {n : ℕ} {K : Type} [Field K] (A : Fin n → Fin n → K)
    (h : IsUpperTri A) : RightNilpotent A := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨n + 1, by omega, ?_⟩
  intro l hl
  cases l with
  | nil => simp at hl
  | cons x xs =>
    have hxs : xs.length = n := by
      simp only [List.length_cons] at hl
      omega
    show xs.foldl (fun u v => emul A u v) x = 0
    funext k
    by_contra hk
    have h := foldl_pos_aux A σ hσ xs x 0 (fun m _ => Nat.zero_le _) k hk
    rw [hxs, zero_add] at h
    have := (σ.symm k).isLt
    omega

theorem right_to_nil_aux {n : ℕ} {K : Type} [Field K] (A : Fin n → Fin n → K)
    (h : RightNilpotent A) : IsNil A := by
  obtain ⟨s, hs, hprod⟩ := h
  intro x
  exact ⟨s, hs, hprod (List.replicate s x) (by simp)⟩

theorem walk_of_reflTransGen {n : ℕ} {r : Fin n → Fin n → Prop} {a b : Fin n}
    (h : Relation.ReflTransGen r a b) :
    ∃ L : ℕ, ∃ v : ℕ → Fin n, v 0 = a ∧ v L = b ∧
      ∀ t : ℕ, t < L → r (v t) (v (t + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun t ht => by omega⟩
  | tail hpath hedge ih =>
    rename_i b c
    obtain ⟨L, v, hv0, hvL, hedge'⟩ := ih
    refine ⟨L + 1, fun t => if t ≤ L then v t else c, ?_, ?_, ?_⟩
    · simp [hv0]
    · simp
    · intro t ht
      by_cases htL : t < L
      · show r (if t ≤ L then v t else c) (if t + 1 ≤ L then v (t + 1) else c)
        have e1 : (if t ≤ L then v t else c) = v t := if_pos htL.le
        have e2 : (if t + 1 ≤ L then v (t + 1) else c) = v (t + 1) := if_pos htL
        rw [e1, e2]
        exact hedge' t htL
      · have ht_eq : t = L := by omega
        rw [ht_eq]
        show r (if L ≤ L then v L else c) (if L + 1 ≤ L then v (L + 1) else c)
        have e1 : (if L ≤ L then v L else c) = v L := if_pos le_rfl
        have e2 : (if L + 1 ≤ L then v (L + 1) else c) = c := if_neg (by omega)
        rw [e1, e2, hvL]
        exact hedge

theorem cycle_of_closed_walk {n : ℕ} {r : Fin n → Fin n → Prop} :
    ∀ L : ℕ, 1 ≤ L → ∀ v : ℕ → Fin n,
      (∀ t : ℕ, t < L → r (v t) (v (t + 1))) → v L = v 0 →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ i : Fin k → Fin n,
        Function.Injective i ∧ ∀ j : Fin k, r (i j) (i (cycNext j)) := by
  intro L
  refine Nat.strong_induction_on L (fun L ih hL v hedge hclosed => ?_)
  by_cases hinj : ∀ a b : ℕ, a < L → b < L → v a = v b → a = b
  · refine ⟨L, hL, ?_, fun j => v j.val, ?_, ?_⟩
    · have h := Fintype.card_le_of_injective (fun j : Fin L => v j.val)
        (fun x y hxy => Fin.ext (hinj x.val y.val x.isLt y.isLt hxy))
      simpa using h
    · intro x y hxy
      exact Fin.ext (hinj x.val y.val x.isLt y.isLt hxy)
    · intro j
      show r (v j.val) (v (cycNext j).val)
      have hj := j.isLt
      by_cases hj1 : j.val + 1 < L
      · have e : v (cycNext j).val = v (j.val + 1) := by
          rw [cycNext_val_mod, Nat.mod_eq_of_lt hj1]
        rw [e]
        exact hedge j.val hj
      · have hj_eq : j.val + 1 = L := by omega
        have e : v (cycNext j).val = v 0 := by
          rw [cycNext_val_mod, hj_eq, Nat.mod_self]
        rw [e]
        have h := hedge j.val hj
        rw [hj_eq, hclosed] at h
        exact h
  · push_neg at hinj
    obtain ⟨a, b, ha, hb, hvab, hne⟩ := hinj
    wlog hab : a < b generalizing a b with H
    · exact H b a hb ha hvab.symm (Ne.symm hne) (by omega)
    have hlt : b - a < L := by omega
    refine ih (b - a) hlt (by omega) (fun t => v (a + t)) ?_ ?_
    · intro t ht
      show r (v (a + t)) (v (a + (t + 1)))
      have e : a + (t + 1) = a + t + 1 := by ring
      rw [e]
      exact hedge (a + t) (by omega)
    · show v (a + (b - a)) = v (a + 0)
      have e : a + (b - a) = b := by omega
      rw [e, ← hvab]
      simp

theorem no_cycle_aux {n : ℕ} {K : Type} [Field K] (A : Fin n → Fin n → K)
    (hn : 1 ≤ n) (hnil : IsNil A) {a b : Fin n}
    (hpath : Relation.ReflTransGen (fun i j => A i j ≠ 0) a b)
    (hedge : A b a ≠ 0) : False := by
  obtain ⟨L, v, hv0, hvL, hedge'⟩ := walk_of_reflTransGen hpath
  obtain ⟨k, hk1, hkn, i, hi, hcycle⟩ := cycle_of_closed_walk (r := fun i j => A i j ≠ 0) (L + 1) (by omega)
    (fun t => if t ≤ L then v t else a) (by
      intro t ht
      by_cases htL : t < L
      · show A (if t ≤ L then v t else a) (if t + 1 ≤ L then v (t + 1) else a) ≠ 0
        have e1 : (if t ≤ L then v t else a) = v t := if_pos htL.le
        have e2 : (if t + 1 ≤ L then v (t + 1) else a) = v (t + 1) := if_pos htL
        rw [e1, e2]
        exact hedge' t htL
      · have ht_eq : t = L := by omega
        rw [ht_eq]
        show A (if L ≤ L then v L else a) (if L + 1 ≤ L then v (L + 1) else a) ≠ 0
        have e1 : (if L ≤ L then v L else a) = v L := if_pos le_rfl
        have e2 : (if L + 1 ≤ L then v (L + 1) else a) = a := if_neg (by omega)
        rw [e1, e2, hvL]
        exact hedge) (by simp [hv0])
  have hprod := claimOneAux n K A hn hnil k hk1 hkn i hi
  rw [Finset.prod_eq_zero_iff] at hprod
  obtain ⟨j, -, hj⟩ := hprod
  exact hcycle j hj

theorem nil_to_upper_aux {n : ℕ} {K : Type} [Field K] (A : Fin n → Fin n → K)
    (hn : 1 ≤ n) (hnil : IsNil A) : IsUpperTri A := by
  classical
  let r : Fin n → Fin n → Prop := fun i j => A i j ≠ 0
  let f : Fin n → ℕ := fun v =>
    (Finset.univ.filter (fun u => Relation.ReflTransGen r u v)).card
  have hedge_lt : ∀ i j : Fin n, A i j ≠ 0 → f i < f j := by
    intro i j hij
    show (Finset.univ.filter (fun u => Relation.ReflTransGen r u i)).card <
      (Finset.univ.filter (fun u => Relation.ReflTransGen r u j)).card
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff]
    refine ⟨j, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hpath
      exact no_cycle_aux A hn hnil hpath hij
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rcases hu with rfl | hu
      · exact Relation.ReflTransGen.refl
      · exact hu.trans (Relation.ReflTransGen.single hij)
  refine ⟨Tuple.sort f, ?_⟩
  intro i j hji
  by_contra hne
  have h1 := hedge_lt (Tuple.sort f i) (Tuple.sort f j) hne
  have h2 := Tuple.monotone_sort f (show j ≤ i from hji)
  simp only [Function.comp_apply] at h2
  omega

theorem prove_claim_2 : Audit.A7465.claim_2 := by
  intro n K _ A hn
  constructor
  · constructor
    · exact upper_to_right_aux A
    · intro h
      exact nil_to_upper_aux A hn (right_to_nil_aux A h)
  · constructor
    · exact right_to_nil_aux A
    · intro h
      exact upper_to_right_aux A (nil_to_upper_aux A hn h)

end Sub.S9336
