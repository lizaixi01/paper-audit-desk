import Mathlib
import Audit.A2992

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9179

open Audit.A2992
open Finset

def w483_add (a b : Fin 4) : Fin 4 :=
  match a.val, b.val with
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0
  | _, _ => 0

def w483_mul (a b : Fin 4) : Fin 4 :=
  match a.val, b.val with
  | 0, _ => 0
  | _, 0 => 0
  | 1, _ => b
  | _, 1 => a
  | 2, 2 => 3 | 2, 3 => 1
  | 3, 2 => 1 | 3, 3 => 2
  | _, _ => 0

def w483_chi (a : Fin 4) : ℂ := if a = 2 ∨ a = 3 then -1 else 1

def w483_E (a b : Fin 4) : Fin 5 → Fin 4 :=
  ![b, a, w483_add a b, w483_add a (w483_mul 2 b), w483_add a (w483_mul 3 b)]

noncomputable def w483_U : QEncoder 4 5 1 1 := fun i z x =>
  if x = w483_E (w483_add (z 0) (i 0)) (x 0)
  then (1/2) * w483_chi (w483_mul (x 0) (i 0)) else 0

lemma w483_add_cancel : ∀ z i j : Fin 4,
    w483_add z i = w483_add z j → i = j := by decide

lemma w483_add_eq_zero : ∀ a b : Fin 4, w483_add a b = 0 → a = b := by decide

lemma w483_add_comm : ∀ a b : Fin 4, w483_add a b = w483_add b a := by decide

lemma w483_add_self : ∀ a : Fin 4, w483_add a a = 0 := by decide

lemma w483_add_add_self : ∀ a i : Fin 4,
    w483_add (w483_add a i) i = a := by decide

lemma w483_chi_star (t : Fin 4) : star (w483_chi t) = w483_chi t := by
  unfold w483_chi; split <;> simp

lemma w483_chi_sq (t : Fin 4) : w483_chi t * w483_chi t = 1 := by
  fin_cases t <;> norm_num [w483_chi]

lemma w483_chi_mul_add (b i j : Fin 4) :
    w483_chi (w483_mul b i) * w483_chi (w483_mul b j)
      = w483_chi (w483_mul b (w483_add i j)) := by
  fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [w483_chi, w483_mul, w483_add]

lemma w483_chi_sum (t : Fin 4) :
    ∑ b : Fin 4, w483_chi (w483_mul b t) = if t = 0 then 4 else 0 := by
  fin_cases t <;>
    norm_num [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, w483_chi, w483_mul]

lemma w483_E_zero (a b : Fin 4) : w483_E a b 0 = b := by simp [w483_E]

lemma w483_E_one (a b : Fin 4) : w483_E a b 1 = a := by simp [w483_E]

lemma w483_E_mds : ∀ r s : Fin 5, r ≠ s → ∀ a b a' b' : Fin 4,
    w483_E a b r = w483_E a' b' r → w483_E a b s = w483_E a' b' s →
    a = a' ∧ b = b' := by
  intro r s hrs
  fin_cases r <;> fin_cases s <;> simp_all <;> decide

lemma w483_eq_of_zero {u v : Fin 1 → Fin 4} (h : u 0 = v 0) : u = v := by
  funext r; fin_cases r; exact h

lemma w483_U_mul (i z : Fin 1 → Fin 4) (x : Fin 5 → Fin 4)
    (j z' : Fin 1 → Fin 4) (y : Fin 5 → Fin 4) :
    star (w483_U i z x) * w483_U j z' y =
      if x = w483_E (w483_add (z 0) (i 0)) (x 0)
          ∧ y = w483_E (w483_add (z' 0) (j 0)) (y 0)
      then (1/4) * w483_chi (w483_mul (x 0) (i 0))
            * w483_chi (w483_mul (y 0) (j 0)) else 0 := by
  unfold w483_U
  by_cases hx : x = w483_E (w483_add (z 0) (i 0)) (x 0) <;>
    by_cases hy : y = w483_E (w483_add (z' 0) (j 0)) (y 0)
  · rw [if_pos hx, if_pos hy, if_pos ⟨hx, hy⟩]
    simp only [star_mul, w483_chi_star]
    norm_num
    ring
  · rw [if_pos hx, if_neg hy, if_neg (fun h => hy h.2), mul_zero]
  · rw [if_neg hx, if_pos hy, if_neg (fun h => hx h.1), star_zero, zero_mul]
  · rw [if_neg hx, if_neg hy, if_neg (fun h => hx h.1), star_zero, zero_mul]

lemma w483_collapse (a : Fin 4) (P : (Fin 5 → Fin 4) → Prop) [DecidablePred P]
    (F : (Fin 5 → Fin 4) → ℂ) :
    ∑ x, (if x = w483_E a (x 0) ∧ P x then F x else 0)
      = ∑ b, (if P (w483_E a b) then F (w483_E a b) else 0) := by
  have h1 : ∀ x : Fin 5 → Fin 4,
      (if x = w483_E a (x 0) ∧ P x then F x else 0)
        = if x = w483_E a (x 0) then (if P x then F x else 0) else 0 := by
    intro x
    by_cases hx : x = w483_E a (x 0) <;> by_cases hP : P x
    · rw [if_pos ⟨hx, hP⟩, if_pos hx, if_pos hP]
    · rw [if_neg (fun h => hP h.2), if_pos hx, if_neg hP]
    · rw [if_neg (fun h => hx h.1), if_neg hx]
    · rw [if_neg (fun h => hx h.1), if_neg hx]
  rw [Finset.sum_congr rfl (fun x _ => h1 x), ← Finset.sum_filter]
  have hset : Finset.univ.filter (fun x : Fin 5 → Fin 4 => x = w483_E a (x 0))
      = Finset.univ.image (w483_E a) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact ⟨x 0, h.symm⟩
    · rintro ⟨b, rfl⟩; rw [w483_E_zero]
  rw [hset, Finset.sum_image]
  intro b _ b' _ h
  have := congrFun h 0
  rwa [w483_E_zero, w483_E_zero] at this

lemma w483_iso : qIso w483_U := by
  intro i z j z'
  rw [Finset.sum_congr rfl (fun x _ => w483_U_mul i z x j z' x)]
  rw [w483_collapse (w483_add (z 0) (i 0))
    (fun x => x = w483_E (w483_add (z' 0) (j 0)) (x 0))
    (fun x => (1/4) * w483_chi (w483_mul (x 0) (i 0))
      * w483_chi (w483_mul (x 0) (j 0)))]
  have hterm : ∀ b : Fin 4,
      (if w483_E (w483_add (z 0) (i 0)) b
            = w483_E (w483_add (z' 0) (j 0)) ((w483_E (w483_add (z 0) (i 0)) b) 0)
        then (1/4) * w483_chi (w483_mul ((w483_E (w483_add (z 0) (i 0)) b) 0) (i 0))
          * w483_chi (w483_mul ((w483_E (w483_add (z 0) (i 0)) b) 0) (j 0))
        else 0)
      = if w483_add (z 0) (i 0) = w483_add (z' 0) (j 0)
        then (1/4) * w483_chi (w483_mul b (i 0)) * w483_chi (w483_mul b (j 0))
        else 0 := by
    intro b
    rw [w483_E_zero]
    by_cases h : w483_add (z 0) (i 0) = w483_add (z' 0) (j 0)
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg]
      intro he
      apply h
      have := congrFun he 1
      rwa [w483_E_one, w483_E_one] at this
  rw [Finset.sum_congr rfl (fun b _ => hterm b)]
  by_cases hadd : w483_add (z 0) (i 0) = w483_add (z' 0) (j 0)
  · rw [Finset.sum_congr rfl (fun b _ => if_pos hadd)]
    have hsum : ∑ b : Fin 4, (1/4) * w483_chi (w483_mul b (i 0))
          * w483_chi (w483_mul b (j 0))
        = (1/4) * ∑ b : Fin 4, w483_chi (w483_mul b (w483_add (i 0) (j 0))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [← w483_chi_mul_add]; ring
    rw [hsum, w483_chi_sum]
    by_cases hi : i = j
    · subst hi
      have hz : z = z' := w483_eq_of_zero (w483_add_cancel _ _ _
        (calc w483_add (i 0) (z 0) = w483_add (z 0) (i 0) := w483_add_comm _ _
          _ = w483_add (z' 0) (i 0) := hadd
          _ = w483_add (i 0) (z' 0) := w483_add_comm _ _))
      subst hz
      simp [w483_add_self]
    · have hne : w483_add (i 0) (j 0) ≠ 0 := by
        intro h0
        exact hi (w483_eq_of_zero (w483_add_eq_zero _ _ h0))
      simp [hi, hne]
  · rw [Finset.sum_congr rfl (fun b _ => if_neg hadd)]
    simp only [Finset.sum_const_zero]
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact hadd rfl

lemma w483_detect (S : Finset (Fin 5)) (hS : S.card < 4) :
    qDetect w483_U S := by
  intro α β

  have hcard : 1 < Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨r, s, hr, hs, hrs⟩ := Finset.one_lt_card_iff.mp hcard
  have hr : r ∉ S := Finset.mem_compl.mp hr
  have hs : s ∉ S := Finset.mem_compl.mp hs
  refine ⟨∑ a : Fin 4, ∑ b : Fin 4,
    if (∀ t ∈ S, w483_E a b t = α t) ∧ (∀ t ∈ S, w483_E a b t = β t)
    then (1/4 : ℂ) else 0, ?_, fun h => by norm_num at h⟩
  intro i j

  have hcomp : qCompressed w483_U S α β i j
      = ∑ z : Fin 1 → Fin 4, ∑ b₁ : Fin 4, ∑ b₂ : Fin 4,
        if ((∀ t ∈ S, w483_E (w483_add (z 0) (i 0)) b₁ t = α t
              ∧ w483_E (w483_add (z 0) (j 0)) b₂ t = β t)
            ∧ ∀ t ∉ S, w483_E (w483_add (z 0) (i 0)) b₁ t
              = w483_E (w483_add (z 0) (j 0)) b₂ t)
        then (1/4) * w483_chi (w483_mul b₁ (i 0))
          * w483_chi (w483_mul b₂ (j 0)) else 0 := by
    unfold qCompressed
    apply Finset.sum_congr rfl
    intro z _
    have step1 : ∀ x : Fin 5 → Fin 4,
        (∑ y, if (∀ t ∈ S, x t = α t ∧ y t = β t) ∧ (∀ t ∉ S, x t = y t)
          then star (w483_U i z x) * w483_U j z y else 0)
        = if x = w483_E (w483_add (z 0) (i 0)) (x 0)
            ∧ True then
            ∑ b₂ : Fin 4,
              if ((∀ t ∈ S, x t = α t
                    ∧ w483_E (w483_add (z 0) (j 0)) b₂ t = β t)
                  ∧ ∀ t ∉ S, x t = w483_E (w483_add (z 0) (j 0)) b₂ t)
              then (1/4) * w483_chi (w483_mul (x 0) (i 0))
                * w483_chi (w483_mul b₂ (j 0)) else 0
          else 0 := by
      intro x
      by_cases hx : x = w483_E (w483_add (z 0) (i 0)) (x 0)
      · rw [if_pos ⟨hx, trivial⟩]
        have hpt : ∀ y : Fin 5 → Fin 4,
            (if (∀ t ∈ S, x t = α t ∧ y t = β t) ∧ (∀ t ∉ S, x t = y t)
              then star (w483_U i z x) * w483_U j z y else 0)
            = if y = w483_E (w483_add (z 0) (j 0)) (y 0)
                ∧ ((∀ t ∈ S, x t = α t ∧ y t = β t)
                    ∧ ∀ t ∉ S, x t = y t)
              then (1/4) * w483_chi (w483_mul (x 0) (i 0))
                * w483_chi (w483_mul (y 0) (j 0)) else 0 := by
          intro y
          rw [w483_U_mul i z x j z y]
          by_cases hy : y = w483_E (w483_add (z 0) (j 0)) (y 0) <;>
            by_cases hc : (∀ t ∈ S, x t = α t ∧ y t = β t)
              ∧ ∀ t ∉ S, x t = y t
          · rw [if_pos hc, if_pos ⟨hx, hy⟩, if_pos ⟨hy, hc⟩]
          · rw [if_neg hc, if_neg (fun h => hc h.2)]
          · rw [if_pos hc, if_neg (fun h => hy h.2), if_neg (fun h => hy h.1)]
          · rw [if_neg hc, if_neg (fun h => hc h.2)]
        rw [Finset.sum_congr rfl (fun y _ => hpt y),
          w483_collapse (w483_add (z 0) (j 0))
            (fun y => (∀ t ∈ S, x t = α t ∧ y t = β t)
              ∧ ∀ t ∉ S, x t = y t)
            (fun y => (1/4) * w483_chi (w483_mul (x 0) (i 0))
              * w483_chi (w483_mul (y 0) (j 0)))]
        apply Finset.sum_congr rfl
        intro b₂ _
        rw [w483_E_zero]
      · rw [if_neg (fun h => hx h.1)]
        apply Finset.sum_eq_zero
        intro y _
        rw [w483_U_mul i z x j z y]
        by_cases hc : (∀ t ∈ S, x t = α t ∧ y t = β t)
            ∧ ∀ t ∉ S, x t = y t
        · rw [if_pos hc, if_neg (fun h => hx h.1)]
        · rw [if_neg hc]
    rw [Finset.sum_congr rfl (fun x _ => step1 x),
      w483_collapse (w483_add (z 0) (i 0)) (fun _ => True)
        (fun x => ∑ b₂ : Fin 4,
          if ((∀ t ∈ S, x t = α t
                ∧ w483_E (w483_add (z 0) (j 0)) b₂ t = β t)
              ∧ ∀ t ∉ S, x t = w483_E (w483_add (z 0) (j 0)) b₂ t)
          then (1/4) * w483_chi (w483_mul (x 0) (i 0))
            * w483_chi (w483_mul b₂ (j 0)) else 0)]
    apply Finset.sum_congr rfl
    intro b₁ _
    rw [if_pos trivial, w483_E_zero]
  rw [hcomp]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]

    have hterm : ∀ z : Fin 1 → Fin 4, ∀ b₁ b₂ : Fin 4,
        (if ((∀ t ∈ S, w483_E (w483_add (z 0) (i 0)) b₁ t = α t
              ∧ w483_E (w483_add (z 0) (i 0)) b₂ t = β t)
            ∧ ∀ t ∉ S, w483_E (w483_add (z 0) (i 0)) b₁ t
              = w483_E (w483_add (z 0) (i 0)) b₂ t)
        then (1/4) * w483_chi (w483_mul b₁ (i 0))
          * w483_chi (w483_mul b₂ (i 0)) else 0)
        = if b₁ = b₂ ∧ (∀ t ∈ S, w483_E (w483_add (z 0) (i 0)) b₁ t = α t)
            ∧ (∀ t ∈ S, w483_E (w483_add (z 0) (i 0)) b₁ t = β t)
          then (1/4 : ℂ) else 0 := by
      intro z b₁ b₂
      by_cases hc : (∀ t ∈ S, w483_E (w483_add (z 0) (i 0)) b₁ t = α t
            ∧ w483_E (w483_add (z 0) (i 0)) b₂ t = β t)
          ∧ ∀ t ∉ S, w483_E (w483_add (z 0) (i 0)) b₁ t
            = w483_E (w483_add (z 0) (i 0)) b₂ t
      · have hb : b₁ = b₂ :=
          (w483_E_mds r s hrs _ _ _ _ (hc.2 r hr) (hc.2 s hs)).2
        subst hb
        rw [if_pos hc, if_pos ⟨rfl, fun t ht => (hc.1 t ht).1,
          fun t ht => (hc.1 t ht).2⟩]
        have := w483_chi_sq (w483_mul b₁ (i 0))
        linear_combination (1/4 : ℂ) * this
      · rw [if_neg hc, if_neg]
        rintro ⟨rfl, hα, hβ⟩
        exact hc ⟨fun t ht => ⟨hα t ht, hβ t ht⟩, fun t _ => rfl⟩
    rw [Finset.sum_congr rfl (fun z _ =>
      Finset.sum_congr rfl (fun b₁ _ =>
        Finset.sum_congr rfl (fun b₂ _ => hterm z b₁ b₂)))]

    have hcollapse : ∀ z : Fin 1 → Fin 4,
        (∑ b₁ : Fin 4, ∑ b₂ : Fin 4,
          if b₁ = b₂ ∧ (∀ t ∈ S, w483_E (w483_add (z 0) (i 0)) b₁ t = α t)
              ∧ (∀ t ∈ S, w483_E (w483_add (z 0) (i 0)) b₁ t = β t)
          then (1/4 : ℂ) else 0)
        = ∑ b : Fin 4,
          if (∀ t ∈ S, w483_E (w483_add (z 0) (i 0)) b t = α t)
              ∧ (∀ t ∈ S, w483_E (w483_add (z 0) (i 0)) b t = β t)
          then (1/4 : ℂ) else 0 := by
      intro z
      apply Finset.sum_congr rfl
      intro b₁ _
      rw [Finset.sum_eq_single b₁]
      · by_cases hc : (∀ t ∈ S, w483_E (w483_add (z 0) (i 0)) b₁ t = α t)
            ∧ ∀ t ∈ S, w483_E (w483_add (z 0) (i 0)) b₁ t = β t <;>
          simp [hc]
      · intro b₂ _ hb
        rw [if_neg (fun h => hb h.1.symm)]
      · simp
    rw [Finset.sum_congr rfl (fun z _ => hcollapse z)]

    exact Fintype.sum_bijective (fun z : Fin 1 → Fin 4 => w483_add (z 0) (i 0))
      (Function.bijective_iff_has_inverse.mpr
        ⟨fun a _ => w483_add a (i 0),
          fun z => w483_eq_of_zero (w483_add_add_self _ _),
          fun a => w483_add_add_self _ _⟩)
      _ _ (fun z => rfl)
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro z _
    apply Finset.sum_eq_zero
    intro b₁ _
    apply Finset.sum_eq_zero
    intro b₂ _
    by_cases hc : (∀ t ∈ S, w483_E (w483_add (z 0) (i 0)) b₁ t = α t
          ∧ w483_E (w483_add (z 0) (j 0)) b₂ t = β t)
        ∧ ∀ t ∉ S, w483_E (w483_add (z 0) (i 0)) b₁ t
          = w483_E (w483_add (z 0) (j 0)) b₂ t
    · exfalso
      have h := (w483_E_mds r s hrs _ _ _ _ (hc.2 r hr) (hc.2 s hs)).1
      exact hij (w483_eq_of_zero (w483_add_cancel _ _ _ h))
    · rw [if_neg hc]

theorem w483_not_claim3 : ¬ claim_3 := by
  intro h
  have hEA : EAQECC 4 5 1 4 1 := by
    refine ⟨⟨2, 2, (by norm_num : Nat.Prime 2).prime, by norm_num, by norm_num⟩, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    exact ⟨by norm_num, w483_U, w483_iso, fun S hS => w483_detect S hS⟩
  have hbound := h 4 5 1 4 1 ⟨2, 2, (by norm_num : Nat.Prime 2).prime, by norm_num, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) hEA
  norm_num at hbound

theorem refute_claim_3 : ¬ (∀ (q n k d c : ℕ), IsPrimePow q → 0 < n → 0 ≤ c → c ≤ n-1 →
    EAQECC q n k d c → (n:ℤ) + c - k ≥ 2*((d:ℤ)-1)) :=
  w483_not_claim3

end Sub.S9179
