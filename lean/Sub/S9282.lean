import Mathlib
import Audit.A2498

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9282

open Finset Polynomial Audit.A2498
lemma aux548_cases3 (s : ZMod 3) : s = 0 ∨ s = 1 ∨ s = 2 := by decide +revert
lemma aux548_two_mul_add (a b : ZMod 3) (h : 2 * a + b = 0) : a = b := by
  revert a b; decide
lemma aux548_one_ne : (1 : ZMod 3) ≠ 0 := by decide
lemma aux548_two_ne : (2 : ZMod 3) ≠ 0 := by decide
lemma aux548_two_mul_ne {s : ZMod 3} (hs : s ≠ 0) : 2 * s ≠ 0 := by
  rcases aux548_cases3 s with rfl | rfl | rfl
  · exact absurd rfl hs
  · decide
  · decide
lemma aux548_add_self_ne {s : ZMod 3} (hs : s ≠ 0) : s + s ≠ 0 := by
  rcases aux548_cases3 s with rfl | rfl | rfl
  · exact absurd rfl hs
  · decide
  · decide
lemma aux548_cases_sum {α β : ZMod 3} (hα : α ≠ 0) (hβ : β ≠ 0) :
    α + β = 0 ∨ α + 2 * β = 0 := by
  rcases aux548_cases3 α with rfl | rfl | rfl <;>
    rcases aux548_cases3 β with rfl | rfl | rfl <;>
    first | exact absurd rfl hα | exact absurd rfl hβ | decide
lemma aux548_eq_of_add_two_mul {α β : ZMod 3} (h : α + 2 * β = 0) : α = β := by
  rcases aux548_cases3 α with rfl | rfl | rfl <;>
    rcases aux548_cases3 β with rfl | rfl | rfl <;> revert h <;> decide
lemma aux548_inj {m : ℕ} (f : (Fin m → ZMod 3) → ZMod 3) (hf0 : f 0 = 0)
    (hnon : ∀ w : Fin m → ZMod 3, ∃ x : Fin m → ZMod 3, f x ≠ dotProd3 w x) :
    Function.Injective (ternaryCodeMap f) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro A hA
  rw [LinearMap.mem_ker] at hA
  obtain ⟨u, v⟩ := A
  have heval : ∀ x : Fin m → ZMod 3, x ≠ 0 → u * f x + dotProd3 v x = 0 := by
    intro x hx
    have h := congrFun hA ⟨x, hx⟩
    simpa [ternaryCodeMap] using h
  by_cases hu : u = 0
  · subst hu
    simp only [zero_mul, zero_add] at heval
    have hv : v = 0 := by
      funext j
      have hne : (Pi.single j (1 : ZMod 3) : Fin m → ZMod 3) ≠ 0 := by
        intro h
        have h2 := congrFun h j
        simp at h2
      have h := heval (Pi.single j (1 : ZMod 3) : Fin m → ZMod 3) hne
      have hdot : dotProd3 v (Pi.single j (1 : ZMod 3) : Fin m → ZMod 3) = v j := by
        unfold dotProd3
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          rw [Pi.single_eq_of_ne hij]; simp
        · simp
      rw [hdot] at h
      rw [h]; rfl
    simp [hv]
  · rcases aux548_cases3 u with rfl | rfl | rfl
    · exact absurd rfl hu
    · obtain ⟨x, hx⟩ := hnon (-v)
      exfalso; apply hx
      by_cases hx0 : x = 0
      · subst hx0; simp [hf0, dotProd3]
      · have h := heval x hx0
        rw [one_mul] at h
        have hdot : dotProd3 (-v) x = -dotProd3 v x := by
          unfold dotProd3
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          simp [neg_mul]
        rw [hdot]
        exact eq_neg_of_add_eq_zero_left h
    · obtain ⟨x, hx⟩ := hnon v
      exfalso; apply hx
      by_cases hx0 : x = 0
      · subst hx0; simp [hf0, dotProd3]
      · exact aux548_two_mul_add (f x) (dotProd3 v x) (heval x hx0)
lemma aux548_wt {m : ℕ} (hm : 0 < m) (f : (Fin m → ZMod 3) → ZMod 3) (hf0 : f 0 = 0)
    (hnon : ∀ w : Fin m → ZMod 3, ∃ x : Fin m → ZMod 3, f x ≠ dotProd3 w x)
    (u : ZMod 3) (v : Fin m → ZMod 3) :
    (subWt (ternaryCodeMap f (u, v)) : ℝ)
      = if u = 0 then (if v = 0 then 0 else 2 * (3 : ℝ) ^ (m - 1))
        else 2 * (3 : ℝ) ^ (m - 1) - (2 / 3) * (walsh3 f (-(u • v))).re := by
  have h13 := (prove_claim_13 m hm f hf0 hnon).2 u v
  have h3m : (3 : ℝ) ^ m = 3 * (3 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ]
    ring
  rcases aux548_cases3 u with rfl | rfl | rfl
  · by_cases hv : v = 0
    · simp [hv] at h13 ⊢; exact h13
    · simp [hv] at h13 ⊢
      rw [h13, h3m]; ring
  · have h1 : -((1 : ZMod 3) • v) = -v := by simp
    rw [h1, if_neg (show (1 : ZMod 3) ≠ 0 by decide)]
    simp at h13
    linarith
  · have h2 : -((2 : ZMod 3) • v) = v := by
      funext j
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      grind
    rw [h2]
    simp only [if_neg (show (2 : ZMod 3) ≠ 0 by decide),
      if_neg (show (2 : ZMod 3) ≠ 1 by decide)] at h13 ⊢
    linarith
lemma aux548_covers_iff {ι : Type} [Fintype ι] (a b : ι → ZMod 3) :
    (∀ i, b i ≠ 0 → a i ≠ 0) ↔
      subWt (a + b) + subWt (a + (2 : ZMod 3) • b) + subWt b = 2 * subWt a := by
  classical
  have hwt : ∀ v : ι → ZMod 3, (subWt v : ℤ) = ∑ i, if v i ≠ 0 then 1 else 0 := by
    intro v
    unfold subWt
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : v i ≠ 0 <;> simp [hi]
  have hcoord : ∀ i : ι,
      (if (a + b) i ≠ 0 then (1 : ℤ) else 0)
        + (if (a + (2 : ZMod 3) • b) i ≠ 0 then (1 : ℤ) else 0)
        + (if b i ≠ 0 then (1 : ℤ) else 0)
        - 2 * (if a i ≠ 0 then (1 : ℤ) else 0)
      = if b i ≠ 0 ∧ a i = 0 then 3 else 0 := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hall : ∀ x y : ZMod 3,
        (if x + y ≠ 0 then (1 : ℤ) else 0) + (if x + (2 : ZMod 3) • y ≠ 0 then (1 : ℤ) else 0)
          + (if y ≠ 0 then (1 : ℤ) else 0) - 2 * (if x ≠ 0 then (1 : ℤ) else 0)
        = if y ≠ 0 ∧ x = 0 then 3 else 0 := by decide
    exact hall (a i) (b i)
  have hsum : (subWt (a + b) : ℤ) + subWt (a + (2 : ZMod 3) • b) + subWt b - 2 * subWt a
      = 3 * (Finset.univ.filter (fun i => b i ≠ 0 ∧ a i = 0)).card := by
    rw [hwt, hwt, hwt, hwt, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (fun i _ => hcoord i), ← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  constructor
  · intro hcov
    have hempty : Finset.univ.filter (fun i => b i ≠ 0 ∧ a i = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _
      simp only [not_and]
      intro hb
      exact fun ha => hcov i hb ha
    rw [hempty] at hsum
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero] at hsum
    have h2 : (subWt (a + b) : ℤ) + subWt (a + (2 : ZMod 3) • b) + subWt b = 2 * subWt a := by
      linarith
    exact_mod_cast h2
  · intro heq i hb
    by_contra ha
    have ha0 : a i = 0 := ha
    have hmem : i ∈ Finset.univ.filter (fun i => b i ≠ 0 ∧ a i = 0) := by
      simp [hb, ha0]
    have hcard : 0 < (Finset.univ.filter (fun i => b i ≠ 0 ∧ a i = 0)).card :=
      Finset.card_pos.mpr ⟨i, hmem⟩
    have heq2 : (subWt (a + b) : ℤ) + subWt (a + (2 : ZMod 3) • b) + subWt b - 2 * subWt a = 0 := by
      have h3 : (subWt (a + b) : ℤ) + subWt (a + (2 : ZMod 3) • b) + subWt b = 2 * subWt a := by
        exact_mod_cast heq
      linarith
    rw [hsum] at heq2
    have : (0 : ℤ) < 3 * (Finset.univ.filter (fun i => b i ≠ 0 ∧ a i = 0)).card := by
      positivity
    linarith
lemma aux548_ne_of_sub {m : ℕ} {x y z : Fin m → ZMod 3} (h : x - y = z) (hz : z ≠ 0) :
    x ≠ y := by
  intro hxy
  apply hz
  rw [← h, hxy, sub_self]
theorem prove_claim_14 : claim_14 := by
  intro m hm f hf0 hnon
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hinj := aux548_inj f hf0 hnon
  have hK : (0 : ℝ) < 2 * (3 : ℝ) ^ (m - 1) := by positivity
  have h3m : (3 : ℝ) ^ m = 3 * (3 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ]; ring
  have hbad : (∃ u ∈ ternaryCode f, ∃ v ∈ ternaryCode f,
        (∀ x, v x ≠ 0 → u x ≠ 0) ∧ ∀ c : ZMod 3, v ≠ c • u)
      ↔ ∃ w1 w2 w3 : Fin m → ZMod 3, w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧ w1 + w2 + w3 = 0 ∧
        ((walsh3 f w1).re + (walsh3 f w2).re - 2 * (walsh3 f w3).re = (3 : ℝ) ^ m
          ∨ (walsh3 f w1).re + (walsh3 f w2).re + (walsh3 f w3).re = (3 : ℝ) ^ m) := by
    constructor
    · rintro ⟨u, hu, v, hv, hcov, hnot⟩
      obtain ⟨A, rfl⟩ := hu
      obtain ⟨B, rfl⟩ := hv
      obtain ⟨α, p⟩ := A
      obtain ⟨β, q⟩ := B
      have hA0 : (α, p) ≠ 0 := by
        intro h
        apply hnot 0
        funext x
        by_cases hvx : ternaryCodeMap f (β, q) x = 0
        · simp [hvx]
        · exfalso
          exact hcov x hvx (by rw [h]; simp)
      have hBne : ∀ c : ZMod 3, (β, q) ≠ c • (α, p) := by
        intro c hc
        apply hnot c
        have h2 : ternaryCodeMap f (β, q) = ternaryCodeMap f (c • (α, p)) := by rw [hc]
        rwa [map_smul] at h2
      have hwt_eq : subWt (ternaryCodeMap f (α, p) + ternaryCodeMap f (β, q))
          + subWt (ternaryCodeMap f (α, p) + (2 : ZMod 3) • ternaryCodeMap f (β, q))
          + subWt (ternaryCodeMap f (β, q))
          = 2 * subWt (ternaryCodeMap f (α, p)) :=
        (aux548_covers_iff _ _).mp hcov
      have hcomb1 : ternaryCodeMap f (α, p) + ternaryCodeMap f (β, q)
          = ternaryCodeMap f (α + β, p + q) := by
        rw [← map_add]; rfl
      have hcomb2 : ternaryCodeMap f (α, p) + (2 : ZMod 3) • ternaryCodeMap f (β, q)
          = ternaryCodeMap f (α + 2 * β, p + (2 : ZMod 3) • q) := by
        rw [← map_smul, ← map_add]
        congr 1
      rw [hcomb1, hcomb2] at hwt_eq
      have hreal : (subWt (ternaryCodeMap f (α + β, p + q)) : ℝ)
          + subWt (ternaryCodeMap f (α + 2 * β, p + (2 : ZMod 3) • q))
          + subWt (ternaryCodeMap f (β, q))
          = 2 * subWt (ternaryCodeMap f (α, p)) := by
        exact_mod_cast hwt_eq
      rw [aux548_wt hm f hf0 hnon, aux548_wt hm f hf0 hnon, aux548_wt hm f hf0 hnon,
        aux548_wt hm f hf0 hnon] at hreal
      by_cases hα : α = 0
      · by_cases hβ : β = 0
        · subst hα; subst hβ
          have hp : p ≠ 0 := by
            intro h; apply hA0; simp [h]
          have hq : q ≠ 0 := by
            intro h; exact hBne 0 (by simp [h])
          have hpq : p + q ≠ 0 := by
            intro h
            apply hBne 2
            have hq2 : q = (2 : ZMod 3) • p := by
              funext j
              have hj := congrFun h j
              simp only [Pi.add_apply, Pi.zero_apply] at hj
              simp only [Pi.smul_apply, smul_eq_mul]
              have hneg : q j = -(p j) := eq_neg_of_add_eq_zero_right hj
              rw [hneg]; grind
            simp [hq2]
          have hpq2 : p + (2 : ZMod 3) • q ≠ 0 := by
            intro h
            apply hBne 1
            have hq1 : q = p := by
              funext j
              have hj := congrFun h j
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
              have hj2 : 2 * q j + p j = 0 := by
                rw [add_comm] at hj; exact hj
              exact aux548_two_mul_add (q j) (p j) hj2
            simp [hq1]
          simp only [mul_zero, add_zero, if_true, if_neg hp, if_neg hq,
            if_neg hpq, if_neg hpq2] at hreal
          have hpos : (0 : ℝ) < (3 : ℝ) ^ (m - 1) := by positivity
          linarith [hreal, hpos]
        · subst hα
          have hp : p ≠ 0 := by
            intro h; apply hA0; simp [h]
          have h2β : 2 * β ≠ 0 := aux548_two_mul_ne hβ
          simp only [zero_add, if_true, if_neg hp, if_neg hβ, if_neg h2β] at hreal
          refine ⟨-(β • (p + q)), -((2 * β) • (p + (2 : ZMod 3) • q)), -(β • q), ?_, ?_, ?_, ?_, Or.inr ?_⟩
          · apply aux548_ne_of_sub (z := β • p)
            · funext j <;> simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> grind
            · exact smul_ne_zero hβ hp
          · apply aux548_ne_of_sub (z := -(β • p))
            · funext j <;> simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> grind
            · exact neg_ne_zero.mpr (smul_ne_zero hβ hp)
          · apply aux548_ne_of_sub (z := -((2 * β) • p))
            · funext j <;> simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> grind
            · exact neg_ne_zero.mpr (smul_ne_zero h2β hp)
          · funext j <;> simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;> grind
          · rw [h3m]; linarith
      · by_cases hβ : β = 0
        · subst hβ
          have hq : q ≠ 0 := by
            intro h; exact hBne 0 (by simp [h])
          simp only [add_zero, mul_zero, if_true, if_neg hq, if_neg hα] at hreal
          refine ⟨-(α • (p + q)), -(α • (p + (2 : ZMod 3) • q)), -(α • p), ?_, ?_, ?_, ?_, Or.inl ?_⟩
          · apply aux548_ne_of_sub (z := α • q)
            · funext j <;> simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> grind
            · exact smul_ne_zero hα hq
          · apply aux548_ne_of_sub (z := -(α • q))
            · funext j <;> simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> grind
            · exact neg_ne_zero.mpr (smul_ne_zero hα hq)
          · apply aux548_ne_of_sub (z := -((2 * α) • q))
            · funext j <;> simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> grind
            · have h2α : 2 * α ≠ 0 := aux548_two_mul_ne hα
              exact neg_ne_zero.mpr (smul_ne_zero h2α hq)
          · funext j <;> simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;> grind
          · rw [h3m]; linarith
        · have hcases : α + β = 0 ∨ α + 2 * β = 0 := aux548_cases_sum hα hβ
          rcases hcases with hsum | hsum
          · have hαeq : α = -β := eq_neg_of_add_eq_zero_left hsum
            subst hαeq
            have hpq : p + q ≠ 0 := by
              intro h
              apply hBne (-1)
              have hq2 : q = -p := eq_neg_of_add_eq_zero_right h
              apply Prod.ext
              · simp
              · simp [hq2]
            have hβ2 : -β + 2 * β = β := by ring
            simp only [hsum, if_true, if_neg hpq, if_neg hβ, if_neg (neg_ne_zero.mpr hβ),
              hβ2] at hreal
            refine ⟨-(β • (p + (2 : ZMod 3) • q)), -(β • q), -((-β) • p), ?_, ?_, ?_, ?_, Or.inl ?_⟩
            · apply aux548_ne_of_sub (z := -(β • (p + q)))
              · funext j <;> simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> grind
              · exact neg_ne_zero.mpr (smul_ne_zero hβ hpq)
            · apply aux548_ne_of_sub (z := -((2 * β) • (p + q)))
              · funext j <;> simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> grind
              · have h2β : 2 * β ≠ 0 := aux548_two_mul_ne hβ
                exact neg_ne_zero.mpr (smul_ne_zero h2β hpq)
            · apply aux548_ne_of_sub (z := -(β • (p + q)))
              · funext j <;> simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> grind
              · exact neg_ne_zero.mpr (smul_ne_zero hβ hpq)
            · funext j <;> simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;> grind
            · rw [h3m]; linarith
          · have hαeq : α = β := aux548_eq_of_add_two_mul hsum
            rw [hαeq] at hreal
            have hpq : p + (2 : ZMod 3) • q ≠ 0 := by
              intro h
              apply hBne 1
              have hqp : q = p := by
                funext j
                have hj := congrFun h j
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
                have hj2 : 2 * q j + p j = 0 := by
                  rw [add_comm] at hj; exact hj
                exact aux548_two_mul_add (q j) (p j) hj2
              simp [hqp, hαeq]
            have hββ : β + β ≠ 0 := aux548_add_self_ne hβ
            have hsum2 : β + 2 * β = 0 := by nth_rewrite 1 [← hαeq]; exact hsum
            simp only [hsum2, if_true, if_neg hpq, if_neg hβ, if_neg hββ] at hreal
            refine ⟨-((β + β) • (p + q)), -(β • q), -(β • p), ?_, ?_, ?_, ?_, Or.inl ?_⟩
            · apply aux548_ne_of_sub (z := β • (p + (2 : ZMod 3) • q))
              · funext j <;> simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> grind
              · exact smul_ne_zero hβ hpq
            · apply aux548_ne_of_sub (z := (2 * β) • (p + (2 : ZMod 3) • q))
              · funext j <;> simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> grind
              · have h2β : 2 * β ≠ 0 := aux548_two_mul_ne hβ
                exact smul_ne_zero h2β hpq
            · apply aux548_ne_of_sub (z := β • (p + (2 : ZMod 3) • q))
              · funext j <;> simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> grind
              · exact smul_ne_zero hβ hpq
            · funext j <;> simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;> grind
            · rw [h3m]; linarith
    · rintro ⟨w1, w2, w3, h12, h13, h23, hsum, heq⟩
      have hw1 : w1 = -(w2 + w3) := by
        have h : w1 + (w2 + w3) = 0 := by rw [← add_assoc]; exact hsum
        exact eq_neg_of_add_eq_zero_left h
      have hdiff : w2 - w3 ≠ 0 := sub_ne_zero.mpr h23
      rcases heq with heq | heq
      · refine ⟨ternaryCodeMap f (1, -w3), ⟨(1, -w3), rfl⟩,
          ternaryCodeMap f (0, w2 - w3), ⟨(0, w2 - w3), rfl⟩, ?_, ?_⟩
        · rw [aux548_covers_iff]
          have hcomb1 : ternaryCodeMap f (1, -w3) + ternaryCodeMap f (0, w2 - w3)
              = ternaryCodeMap f (1, w2 - (2 : ZMod 3) • w3) := by
            rw [← map_add]
            congr 1
            apply Prod.ext
            · simp
            · funext j <;> simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] <;> grind
          have hcomb2 : ternaryCodeMap f (1, -w3) + (2 : ZMod 3) • ternaryCodeMap f (0, w2 - w3)
              = ternaryCodeMap f (1, (2 : ZMod 3) • w2 - (3 : ZMod 3) • w3) := by
            rw [← map_smul, ← map_add]
            congr 1
            apply Prod.ext
            · simp
            · funext j <;> simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] <;> grind
          rw [hcomb1, hcomb2]
          have hreal : (subWt (ternaryCodeMap f (1, w2 - (2 : ZMod 3) • w3)) : ℝ)
              + subWt (ternaryCodeMap f (1, (2 : ZMod 3) • w2 - (3 : ZMod 3) • w3))
              + subWt (ternaryCodeMap f (0, w2 - w3))
              = 2 * subWt (ternaryCodeMap f (1, -w3)) := by
            rw [aux548_wt hm f hf0 hnon, aux548_wt hm f hf0 hnon, aux548_wt hm f hf0 hnon,
              aux548_wt hm f hf0 hnon]
            have e1 : -((1 : ZMod 3) • (w2 - (2 : ZMod 3) • w3)) = w1 := by
              rw [hw1]
              funext j <;> simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> grind
            have e2 : -((1 : ZMod 3) • ((2 : ZMod 3) • w2 - (3 : ZMod 3) • w3)) = w2 := by
              funext j <;> simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> grind
            have e3 : -((1 : ZMod 3) • (-w3)) = w3 := by simp
            simp only [if_neg aux548_one_ne, if_true, if_neg hdiff,
              e1, e2, e3]
            rw [h3m] at heq
            linarith
          exact_mod_cast hreal
        · intro c hc
          have h2 : ((0 : ZMod 3), w2 - w3) = c • ((1 : ZMod 3), -w3) := by
            apply hinj
            rw [map_smul]
            exact hc
          have hc0 : c = 0 := by
            have h3 := congrArg Prod.fst h2
            simp at h3
            exact h3.symm
          subst hc0
          simp at h2
          exact hdiff h2
      · refine ⟨ternaryCodeMap f (0, w2 - w3), ⟨(0, w2 - w3), rfl⟩,
          ternaryCodeMap f (1, -w3), ⟨(1, -w3), rfl⟩, ?_, ?_⟩
        · rw [aux548_covers_iff]
          have hcomb1 : ternaryCodeMap f (0, w2 - w3) + ternaryCodeMap f (1, -w3)
              = ternaryCodeMap f (1, w2 - (2 : ZMod 3) • w3) := by
            rw [← map_add]
            congr 1
            apply Prod.ext
            · simp
            · funext j <;> simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] <;> grind
          have hcomb2 : ternaryCodeMap f (0, w2 - w3) + (2 : ZMod 3) • ternaryCodeMap f (1, -w3)
              = ternaryCodeMap f (2, w2 - (3 : ZMod 3) • w3) := by
            rw [← map_smul, ← map_add]
            congr 1
            apply Prod.ext
            · simp
            · funext j <;> simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] <;> grind
          rw [hcomb1, hcomb2]
          have hreal : (subWt (ternaryCodeMap f (1, w2 - (2 : ZMod 3) • w3)) : ℝ)
              + subWt (ternaryCodeMap f (2, w2 - (3 : ZMod 3) • w3))
              + subWt (ternaryCodeMap f (1, -w3))
              = 2 * subWt (ternaryCodeMap f (0, w2 - w3)) := by
            rw [aux548_wt hm f hf0 hnon, aux548_wt hm f hf0 hnon, aux548_wt hm f hf0 hnon,
              aux548_wt hm f hf0 hnon]
            have e1 : -((1 : ZMod 3) • (w2 - (2 : ZMod 3) • w3)) = w1 := by
              rw [hw1]
              funext j <;> simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> grind
            have e2 : -((2 : ZMod 3) • (w2 - (3 : ZMod 3) • w3)) = w2 := by
              funext j <;> simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> grind
            have e3 : -((1 : ZMod 3) • (-w3)) = w3 := by simp
            simp only [if_neg aux548_one_ne,
              if_neg aux548_two_ne, if_true, if_neg hdiff, e1, e2, e3]
            rw [h3m] at heq
            linarith
          exact_mod_cast hreal
        · intro c hc
          have h2 : ((1 : ZMod 3), -w3) = c • ((0 : ZMod 3), w2 - w3) := by
            apply hinj
            rw [map_smul]
            exact hc
          have h3 := congrArg Prod.fst h2
          simp at h3
  constructor
  · intro hmin w1 w2 w3 h12 h13 h23 hsum
    constructor
    · intro heq
      obtain ⟨u, hu, v, hv, hcov, hnot⟩ := hbad.mpr ⟨w1, w2, w3, h12, h13, h23, hsum, Or.inl heq⟩
      obtain ⟨c, hc⟩ := hmin u hu v hv hcov
      exact hnot c hc
    · intro heq
      obtain ⟨u, hu, v, hv, hcov, hnot⟩ := hbad.mpr ⟨w1, w2, w3, h12, h13, h23, hsum, Or.inr heq⟩
      obtain ⟨c, hc⟩ := hmin u hu v hv hcov
      exact hnot c hc
  · intro hrhs u hu v hv hcov
    by_contra hnot
    push_neg at hnot
    obtain ⟨w1, w2, w3, h12, h13, h23, hsum, heq⟩ := hbad.mp ⟨u, hu, v, hv, hcov, hnot⟩
    rcases heq with heq | heq
    · exact (hrhs w1 w2 w3 h12 h13 h23 hsum).1 heq
    · exact (hrhs w1 w2 w3 h12 h13 h23 hsum).2 heq

end Sub.S9282
