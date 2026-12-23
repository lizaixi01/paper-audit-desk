import Mathlib
import Audit.A8767

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9237

open Audit.A8767

def w527Model {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] :
    CQLModel S A where
  reward := fun _ _ => 0
  trans := fun x _ t => if t = x then 1 else 0
  trans_nonneg := by
    intro x a t
    split <;> norm_num
  trans_sum := by
    intro x a
    simp

lemma w527_bellman {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (π : S → A → ℝ) (γ : ℝ) (q : S → A → ℝ) (s : S) (a : A) :
    CQLBellman w527Model π γ q s a = γ * CQLExpectation (π s) (q s) := by
  simp [CQLBellman, w527Model]

lemma w527_exact_zero {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (π : S → A → ℝ) (γ : ℝ) (n : ℕ) :
    CQLExactIter w527Model π γ (fun _ _ => 0) n = fun _ _ => 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s a
    show CQLBellman w527Model π γ
      (CQLExactIter w527Model π γ (fun _ _ => 0) n) s a = 0
    rw [w527_bellman, ih]
    simp [CQLExpectation]

lemma w527_nu_one {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (π0 : A → ℝ) (β ν : S → A → ℝ) (x : S) (a : A) :
    CQLNuIter w527Model (fun _ => π0) β ν (1 / 2) 1 (fun _ _ => 0) 1 x a =
      -((π0 a - ν x a) / β x a) := by
  simp [CQLNuIter, CQLBellman, CQLExpectation, w527Model]

theorem prove_claim_1 : claim_1 := by
  classical
  intro S A _ _ _ _ β ν hβ hβpos hν h
  
  
  
  have key : ∀ (s : S) (π0 : A → ℝ), CQLPolicy π0 →
      0 ≤ ∑ a, π0 a * ((π0 a - ν s a) / β s a) := by
    intro s π0 hπ0
    set c : ℝ := ∑ a, π0 a * ((π0 a - ν s a) / β s a) with hc
    have hle := h w527Model (fun _ => π0) (fun _ _ => 0) (1 / 2) 1 1
      (fun _ => hπ0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) s
    have hexp1 : CQLExpectation π0
        (CQLNuIter w527Model (fun _ => π0) β ν (1 / 2) 1 (fun _ _ => 0) 1 s)
        = -c := by
      rw [hc]
      simp only [CQLExpectation]
      have hterm : (∑ x, π0 x *
            CQLNuIter w527Model (fun _ => π0) β ν (1 / 2) 1
              (fun _ _ => 0) 1 s x)
          = ∑ x, -(π0 x * ((π0 x - ν s x) / β s x)) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [w527_nu_one]
        ring
      rw [hterm, Finset.sum_neg_distrib]
    have hnu2 : ∀ a, CQLNuIter w527Model (fun _ => π0) β ν (1 / 2) 1
        (fun _ _ => 0) 2 s a =
        (1 / 2) * (-c) - (π0 a - ν s a) / β s a := by
      intro a
      show CQLBellman w527Model (fun _ => π0) (1 / 2)
          (CQLNuIter w527Model (fun _ => π0) β ν (1 / 2) 1 (fun _ _ => 0) 1)
          s a - 1 * ((π0 a - ν s a) / β s a) = _
      rw [show CQLBellman w527Model (fun _ => π0) (1 / 2)
          (CQLNuIter w527Model (fun _ => π0) β ν (1 / 2) 1 (fun _ _ => 0) 1)
          s a = (1 / 2) * CQLExpectation π0
            (CQLNuIter w527Model (fun _ => π0) β ν (1 / 2) 1
              (fun _ _ => 0) 1 s) from by
        exact w527_bellman _ _ _ _ _]
      rw [hexp1]
      ring
    have hexp2 : CQLExpectation π0
        (CQLNuIter w527Model (fun _ => π0) β ν (1 / 2) 1 (fun _ _ => 0) 2 s)
        = -(3 / 2) * c := by
      have hsum : ∑ a, π0 a * ((1 / 2) * (-c) - (π0 a - ν s a) / β s a)
          = (∑ a, π0 a) * ((1 / 2) * (-c)) - c := by
        rw [hc, Finset.sum_mul]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro a _
        ring
      simp only [CQLExpectation]
      rw [Finset.sum_congr rfl (fun a _ => by rw [hnu2 a])]
      rw [hsum, hπ0.2]
      ring
    have hexact : CQLExpectation π0
        (CQLExactIter w527Model (fun _ => π0) (1 / 2) (fun _ _ => 0) 2 s)
        = 0 := by
      rw [w527_exact_zero]
      simp [CQLExpectation]
    rw [hexp2, hexact] at hle
    linarith
  
  funext s a
  have hνs := hν s
  have hβs := hβ s
  set π0 : A → ℝ := fun b => (ν s b + β s b) / 2 with hπ0def
  have hπ0 : CQLPolicy π0 := by
    constructor
    · intro b
      have h1 : 0 ≤ ν s b := hνs.1 b
      have h2 : 0 < β s b := hβpos s b
      simp only [hπ0def]
      positivity
    · have hsum : ∑ b, π0 b = (∑ b, (ν s b + β s b)) / 2 := by
        rw [Finset.sum_div]
      rw [hsum, Finset.sum_add_distrib, hνs.2, hβs.2]
      norm_num
  have hkey := key s π0 hπ0
  
  have hterm : ∀ b, π0 b * ((π0 b - ν s b) / β s b)
      = (β s b - (ν s b) ^ 2 / β s b) / 4 := by
    intro b
    have hb : β s b ≠ 0 := ne_of_gt (hβpos s b)
    simp only [hπ0def]
    field_simp
    ring
  have hsum_id : ∑ b, π0 b * ((π0 b - ν s b) / β s b)
      = (1 - ∑ b, (ν s b) ^ 2 / β s b) / 4 := by
    rw [Finset.sum_congr rfl (fun b _ => hterm b), ← Finset.sum_div,
      Finset.sum_sub_distrib, hβs.2]
  rw [hsum_id] at hkey
  have hle1 : ∑ b, (ν s b) ^ 2 / β s b ≤ 1 := by linarith
  
  have hsq_term : ∀ b, (ν s b - β s b) ^ 2 / β s b
      = (ν s b) ^ 2 / β s b - 2 * ν s b + β s b := by
    intro b
    have hb : β s b ≠ 0 := ne_of_gt (hβpos s b)
    field_simp
    ring
  have hsq_sum : ∑ b, (ν s b - β s b) ^ 2 / β s b
      = (∑ b, (ν s b) ^ 2 / β s b) - 1 := by
    rw [Finset.sum_congr rfl (fun b _ => hsq_term b),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hνs.2, hβs.2]
    ring
  have hsq_nonneg : ∀ b ∈ Finset.univ, 0 ≤ (ν s b - β s b) ^ 2 / β s b := by
    intro b _
    exact div_nonneg (sq_nonneg _) (le_of_lt (hβpos s b))
  have hsq_eq_zero : ∑ b, (ν s b - β s b) ^ 2 / β s b = 0 := by
    have h1 : 0 ≤ ∑ b, (ν s b - β s b) ^ 2 / β s b :=
      Finset.sum_nonneg hsq_nonneg
    rw [hsq_sum] at h1 ⊢
    linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hsq_nonneg).mp hsq_eq_zero
  have ha := hall a (Finset.mem_univ a)
  have hb : β s a ≠ 0 := ne_of_gt (hβpos s a)
  have hsq0 : (ν s a - β s a) ^ 2 = 0 := by
    exact (div_eq_zero_iff).mp ha |>.resolve_right hb
  have : ν s a - β s a = 0 :=
    pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num) |>.mp hsq0
  linarith

end Sub.S9237
