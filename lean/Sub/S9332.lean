import Mathlib
import Audit.A7465

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9332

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

theorem prove_claim_1 : Audit.A7465.claim_1 := by
  intro n K _ A hn hnil k hk hkn i hi
  exact cycle_prod_zero_aux k hk n K A hn hnil hkn i hi

end Sub.S9332
