import Mathlib
import Audit.A6942

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8063

open Finset
open Audit.A6942

lemma sp_sum_binom {α : Type*} [DecidableEq α] (X : Finset α) (x y : ℝ) :
    ∑ V ∈ X.powerset, x ^ V.card * y ^ (X.card - V.card) = (x + y) ^ X.card := by
  classical
  rw [Finset.sum_powerset_apply_card (f := fun m => x ^ m * y ^ (X.card - m)), add_pow]
  refine Finset.sum_congr rfl ?_
  intro m hm
  rw [nsmul_eq_mul]
  ring

lemma sp_sum_w0 {α : Type*} [DecidableEq α] (X : Finset α) (p : ℝ) :
    ∑ V ∈ X.powerset, p ^ V.card * (1 - p) ^ (X.card - V.card) = 1 := by
  rw [sp_sum_binom, show p + (1 - p) = 1 by ring, one_pow]

lemma sp_sum_w0_indicator {α : Type*} [DecidableEq α] (t : Finset α) :
    ∀ (X : Finset α), t ⊆ X → ∀ p : ℝ,
      ∑ V ∈ X.powerset, p ^ V.card * (1 - p) ^ (X.card - V.card) * (if t ⊆ V then (1:ℝ) else 0)
        = p ^ t.card := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      intro X _ p
      simpa using sp_sum_w0 X p
  | insert a t ha ih =>
      intro X hX p
      have haX : a ∈ X := hX (Finset.mem_insert_self a t)
      have htX : t ⊆ X := fun z hz => hX (Finset.mem_insert_of_mem hz)
      have htX' : t ⊆ X.erase a := fun z hz =>
        Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hz), htX hz⟩
      have hXeq : X = insert a (X.erase a) := (Finset.insert_erase haX).symm
      conv_lhs => rw [hXeq]
      rw [Finset.card_insert_of_notMem (Finset.notMem_erase a X),
        Finset.sum_powerset_insert (Finset.notMem_erase a X)]
      have h1 : ∑ V ∈ (X.erase a).powerset,
          p ^ V.card * (1 - p) ^ ((X.erase a).card + 1 - V.card) *
            (if insert a t ⊆ V then (1:ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro V hV
        rw [Finset.mem_powerset] at hV
        have haV : a ∉ V := fun h => Finset.notMem_erase a X (hV h)
        have hnot : ¬ (insert a t ⊆ V) := fun h => haV (h (Finset.mem_insert_self a t))
        simp [hnot]
      rw [h1, zero_add]
      have h2 : ∑ V ∈ (X.erase a).powerset,
          p ^ (insert a V).card * (1 - p) ^ ((X.erase a).card + 1 - (insert a V).card) *
            (if insert a t ⊆ insert a V then (1:ℝ) else 0)
          = p * ∑ V ∈ (X.erase a).powerset,
              p ^ V.card * (1 - p) ^ ((X.erase a).card - V.card) * (if t ⊆ V then (1:ℝ) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro V hV
        rw [Finset.mem_powerset] at hV
        have haV : a ∉ V := fun h => Finset.notMem_erase a X (hV h)
        have hVc : V.card ≤ (X.erase a).card := Finset.card_le_card hV
        have hsub : insert a t ⊆ insert a V ↔ t ⊆ V := by
          constructor
          · intro h z hz
            have hz' := h (Finset.mem_insert_of_mem hz)
            rcases Finset.mem_insert.mp hz' with hza | hzV
            · exact absurd hza.symm (fun hh => Finset.notMem_erase a X (hh ▸ htX' hz))
            · exact hzV
          · intro h z hz
            rcases Finset.mem_insert.mp hz with hza | hzV
            · rw [hza]; exact Finset.mem_insert_self a V
            · exact Finset.mem_insert_of_mem (h hzV)
        have hif : (if insert a t ⊆ insert a V then (1:ℝ) else 0) = (if t ⊆ V then (1:ℝ) else 0) := by
          by_cases h : t ⊆ V
          · simp only [h, hsub.mpr h, if_true]
          · have h2' : ¬ (insert a t ⊆ insert a V) := fun hh => h (hsub.mp hh)
            simp only [h, h2', if_false]
        rw [hif, Finset.card_insert_of_notMem haV]
        have hpow : (X.erase a).card + 1 - (V.card + 1) = (X.erase a).card - V.card := by omega
        rw [hpow, pow_succ]
        ring
      rw [h2, ih (X.erase a) htX' p, Finset.card_insert_of_notMem ha]
      rw [pow_succ]
      ring
lemma sp_sum_w0_prod {α : Type*} [DecidableEq α] {k : ℕ} (X : Finset α)
    (R : Finset (Fin k → α)) (i : Fin k)
    (hRsub : ∀ s ∈ R, s i ∈ X)
    (hR : ∀ s ∈ R, ∀ u ∈ R, s i = u i → s = u) (p : ℝ) :
    ∑ V ∈ X.powerset, p ^ V.card * (1 - p) ^ (X.card - V.card) *
        ∏ s ∈ R, (if s i ∈ V then (1:ℝ) else 0) = p ^ R.card := by
  classical
  have hTsub : R.image (fun s => s i) ⊆ X := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    exact hRsub s hs
  have hTcard : (R.image (fun s => s i)).card = R.card := by
    rw [Finset.card_image_of_injOn]
    intro s hs u hu hsu
    exact hR s hs u hu hsu
  have hprod : ∀ V : Finset α,
      ∏ s ∈ R, (if s i ∈ V then (1:ℝ) else 0)
        = (if R.image (fun s => s i) ⊆ V then (1:ℝ) else 0) := by
    intro V
    rw [Finset.prod_boole]
    by_cases h : R.image (fun s => s i) ⊆ V
    · have h' : ∀ s ∈ R, s i ∈ V := fun s hs => h (Finset.mem_image_of_mem _ hs)
      rw [if_pos h, if_pos h']
    · have h' : ¬ ∀ s ∈ R, s i ∈ V := fun hh => h (by
        intro z hz
        rw [Finset.mem_image] at hz
        obtain ⟨s, hs, rfl⟩ := hz
        exact hh s hs)
      rw [if_neg h, if_neg h']
  simp only [hprod, ← hTcard]
  exact sp_sum_w0_indicator _ X hTsub p
lemma sp_sum_pi {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} (f : Fin k → Finset α → ℝ) :
    ∑ U : Fin k → Finset α, ∏ i, f i (U i) = ∏ i, ∑ V : Finset α, f i V := by
  have h := Finset.prod_univ_sum (t := fun _ : Fin k => (Finset.univ : Finset (Finset α)))
    (f := fun i V => f i V)
  simpa using h.symm

lemma sp_sum_w0_univ {β : Type*} [Fintype β] [DecidableEq β] (p : ℝ) :
    ∑ V : Finset β, p ^ V.card * (1 - p) ^ (Fintype.card β - V.card) = 1 := by
  simpa [Finset.powerset_univ] using sp_sum_w0 (Finset.univ : Finset β) p

lemma sp_sum_w0_indicator_univ {β : Type*} [Fintype β] [DecidableEq β] (T : Finset β) (p : ℝ) :
    ∑ V : Finset β, p ^ V.card * (1 - p) ^ (Fintype.card β - V.card) * (if T ⊆ V then (1:ℝ) else 0)
      = p ^ T.card := by
  simpa [Finset.powerset_univ] using sp_sum_w0_indicator T (Finset.univ : Finset β)
    (Finset.subset_univ T) p

lemma sp_sum_w0_prod_univ {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ}
    (R : Finset (Fin k → β)) (i : Fin k)
    (hR : ∀ s ∈ R, ∀ u ∈ R, s i = u i → s = u) (p : ℝ) :
    ∑ V : Finset β, p ^ V.card * (1 - p) ^ (Fintype.card β - V.card) *
        ∏ s ∈ R, (if s i ∈ V then (1:ℝ) else 0) = p ^ R.card := by
  simpa [Finset.powerset_univ] using sp_sum_w0_prod (Finset.univ : Finset β) R i
    (fun s _ => Finset.mem_univ _) hR p

lemma sp_moment {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ}
    (T : Finset (Fin k → β)) (L : Finset (Fin k))
    (hTL : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → ∀ i ∈ L, s i ≠ t i) (p : ℝ) :
    ∑ U : Fin k → Finset β,
        (∏ i : Fin k, p ^ (U i).card * (1 - p) ^ (Fintype.card β - (U i).card)) *
        (∏ s ∈ T, ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0))
      = (p ^ L.card) ^ T.card := by
  classical
  have hstep : ∀ U : Fin k → Finset β,
      (∏ i : Fin k, p ^ (U i).card * (1 - p) ^ (Fintype.card β - (U i).card)) *
        (∏ s ∈ T, ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0))
      = ∏ i : Fin k, (p ^ (U i).card * (1 - p) ^ (Fintype.card β - (U i).card) *
          (if i ∈ L then ∏ s ∈ T, (if s i ∈ U i then (1:ℝ) else 0) else 1)) := by
    intro U
    have h1 : (∏ s ∈ T, ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0))
        = ∏ i ∈ L, ∏ s ∈ T, (if s i ∈ U i then (1:ℝ) else 0) := Finset.prod_comm
    have h2 : (∏ i ∈ L, ∏ s ∈ T, (if s i ∈ U i then (1:ℝ) else 0))
        = ∏ i : Fin k, (if i ∈ L then ∏ s ∈ T, (if s i ∈ U i then (1:ℝ) else 0) else 1) := by
      rw [← Finset.prod_filter]
      congr 1
      ext i
      simp
    rw [h1, h2, ← Finset.prod_mul_distrib]
  simp only [hstep]
  have hpi : (∑ U : Fin k → Finset β, ∏ i, (p ^ (U i).card * (1 - p) ^ (Fintype.card β - (U i).card) *
          (if i ∈ L then ∏ s ∈ T, (if s i ∈ U i then (1:ℝ) else 0) else 1)))
      = ∏ i : Fin k, ∑ V : Finset β, (p ^ V.card * (1 - p) ^ (Fintype.card β - V.card) *
          (if i ∈ L then ∏ s ∈ T, (if s i ∈ V then (1:ℝ) else 0) else 1)) :=
    sp_sum_pi (fun i V => p ^ V.card * (1 - p) ^ (Fintype.card β - V.card) *
      (if i ∈ L then ∏ s ∈ T, (if s i ∈ V then (1:ℝ) else 0) else 1))
  rw [hpi]
  have hfactor : ∀ i : Fin k,
      (∑ V : Finset β, p ^ V.card * (1 - p) ^ (Fintype.card β - V.card) *
          (if i ∈ L then ∏ s ∈ T, (if s i ∈ V then (1:ℝ) else 0) else 1))
        = (if i ∈ L then p ^ T.card else 1) := by
    intro i
    by_cases hi : i ∈ L
    · have hsum : (∑ V : Finset β, p ^ V.card * (1 - p) ^ (Fintype.card β - V.card) *
          (if i ∈ L then ∏ s ∈ T, (if s i ∈ V then (1:ℝ) else 0) else 1))
          = ∑ V : Finset β, p ^ V.card * (1 - p) ^ (Fintype.card β - V.card) *
              (∏ s ∈ T, (if s i ∈ V then (1:ℝ) else 0)) := by
        apply Finset.sum_congr rfl
        intro V _
        rw [if_pos hi]
      rw [hsum, if_pos hi]
      exact sp_sum_w0_prod_univ T i (fun s hs t ht hst => by
        by_contra hne
        exact hTL s hs t ht hne i hi hst) p
    · have hsum : (∑ V : Finset β, p ^ V.card * (1 - p) ^ (Fintype.card β - V.card) *
          (if i ∈ L then ∏ s ∈ T, (if s i ∈ V then (1:ℝ) else 0) else 1))
          = ∑ V : Finset β, p ^ V.card * (1 - p) ^ (Fintype.card β - V.card) := by
        apply Finset.sum_congr rfl
        intro V _
        rw [if_neg hi, mul_one]
      rw [hsum, if_neg hi]
      exact sp_sum_w0_univ p
  simp only [hfactor]
  have h3 : ∏ i : Fin k, (if i ∈ L then p ^ T.card else 1) = (p ^ T.card) ^ L.card := by
    have h4 : ∏ i : Fin k, (if i ∈ L then p ^ T.card else 1) = ∏ i ∈ L, p ^ T.card := by
      rw [← Finset.prod_filter]
      congr 1
      ext i
      simp
    rw [h4, Finset.prod_const]
  rw [h3]
  calc (p ^ T.card) ^ L.card = p ^ (T.card * L.card) := (pow_mul p T.card L.card).symm
    _ = p ^ (L.card * T.card) := by rw [Nat.mul_comm]
    _ = (p ^ L.card) ^ T.card := pow_mul p L.card T.card
lemma sp_sum_powerset_pow {α : Type*} [DecidableEq α] (s : Finset α) (c : ℝ) :
    ∑ R ∈ s.powerset, c ^ R.card = (1 + c) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha, ih]
      have h2 : ∑ R ∈ s.powerset, c ^ (insert a R).card = c * ∑ R ∈ s.powerset, c ^ R.card := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro R hR
        rw [Finset.mem_powerset] at hR
        rw [Finset.card_insert_of_notMem (fun h => ha (hR h)), pow_succ]
        ring
      rw [h2, ih, pow_succ]
      ring

lemma sp_exp_indicator (t b : ℝ) (hb : b = 0 ∨ b = 1) :
    Real.exp (t * b) = 1 + (Real.exp t - 1) * b := by
  rcases hb with rfl | rfl <;> simp

lemma sp_mgf {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ}
    (T : Finset (Fin k → β)) (L : Finset (Fin k))
    (hTL : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → ∀ i ∈ L, s i ≠ t i) (p t : ℝ) :
    ∑ U : Fin k → Finset β,
        (∏ i : Fin k, p ^ (U i).card * (1 - p) ^ (Fintype.card β - (U i).card)) *
        Real.exp (t * ∑ s ∈ T, ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0))
      = (1 + (p ^ L.card) * (Real.exp t - 1)) ^ T.card := by
  classical
  have hI : ∀ (U : Fin k → Finset β) (s : Fin k → β),
      (∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0)) = 0
        ∨ (∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0)) = 1 := by
    intro U s
    rw [Finset.prod_boole]
    split_ifs <;> simp
  have hperU : ∀ U : Fin k → Finset β,
      Real.exp (t * ∑ s ∈ T, ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0))
        = ∑ R ∈ T.powerset, (Real.exp t - 1) ^ R.card *
            ∏ s ∈ R, ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0) := by
    intro U
    rw [Finset.mul_sum, Real.exp_sum]
    have h1 : ∏ s ∈ T, Real.exp (t * ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0))
        = ∏ s ∈ T, (1 + (Real.exp t - 1) *
            ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0)) := by
      apply Finset.prod_congr rfl
      intro s _
      exact sp_exp_indicator t _ (hI U s)
    rw [h1]
    have h2 : ∏ s ∈ T, (1 + (Real.exp t - 1) *
          ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0))
        = ∏ s ∈ T, ((Real.exp t - 1) *
            ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0) + 1) := by
      apply Finset.prod_congr rfl
      intro s _
      ring
    rw [h2, Finset.prod_add]
    apply Finset.sum_congr rfl
    intro R _
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    simp
  calc ∑ U : Fin k → Finset β,
        (∏ i : Fin k, p ^ (U i).card * (1 - p) ^ (Fintype.card β - (U i).card)) *
        Real.exp (t * ∑ s ∈ T, ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0))
      = ∑ U : Fin k → Finset β,
          (∏ i : Fin k, p ^ (U i).card * (1 - p) ^ (Fintype.card β - (U i).card)) *
          ∑ R ∈ T.powerset, (Real.exp t - 1) ^ R.card *
            ∏ s ∈ R, ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro U _
        rw [hperU U]
    _ = ∑ R ∈ T.powerset, (Real.exp t - 1) ^ R.card *
          ∑ U : Fin k → Finset β,
            (∏ i : Fin k, p ^ (U i).card * (1 - p) ^ (Fintype.card β - (U i).card)) *
            ∏ s ∈ R, ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro R _
        apply Finset.sum_congr rfl
        intro U _
        ring
    _ = ∑ R ∈ T.powerset, (Real.exp t - 1) ^ R.card * (p ^ L.card) ^ R.card := by
        apply Finset.sum_congr rfl
        intro R hR
        rw [Finset.mem_powerset] at hR
        rw [sp_moment R L (fun s hs u hu hne => hTL s (hR hs) u (hR hu) hne) p]
    _ = (1 + (Real.exp t - 1) * (p ^ L.card)) ^ T.card := by
        rw [← sp_sum_powerset_pow T ((Real.exp t - 1) * (p ^ L.card))]
        apply Finset.sum_congr rfl
        intro R _
        rw [mul_pow]
    _ = (1 + (p ^ L.card) * (Real.exp t - 1)) ^ T.card := by ring_nf
lemma sp_weight_nonneg {β : Type*} [Fintype β] {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (U : Fin k → Finset β) :
    0 ≤ ∏ i : Fin k, p ^ (U i).card * (1 - p) ^ (Fintype.card β - (U i).card) := by
  apply Finset.prod_nonneg
  intro i _
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

lemma sp_tail {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ}
    (T : Finset (Fin k → β)) (L : Finset (Fin k))
    (hTL : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → ∀ i ∈ L, s i ≠ t i)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) (ht : 0 ≤ t) (c : ℝ) :
    (∑ U : Fin k → Finset β,
        if c ≤ ∑ s ∈ T, ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0)
        then (∏ i : Fin k, p ^ (U i).card * (1 - p) ^ (Fintype.card β - (U i).card)) else 0)
      ≤ Real.exp (-t * c) * (1 + (p ^ L.card) * (Real.exp t - 1)) ^ T.card := by
  classical
  set Y : (Fin k → Finset β) → ℝ := fun U =>
    ∑ s ∈ T, ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0) with hY
  have h1 : (∑ U : Fin k → Finset β,
        if c ≤ Y U
        then (∏ i : Fin k, p ^ (U i).card * (1 - p) ^ (Fintype.card β - (U i).card)) else 0)
      ≤ ∑ U : Fin k → Finset β,
          (∏ i : Fin k, p ^ (U i).card * (1 - p) ^ (Fintype.card β - (U i).card)) *
          Real.exp (t * (Y U - c)) := by
    apply Finset.sum_le_sum
    intro U _
    by_cases h : c ≤ Y U
    · rw [if_pos h]
      have hw := sp_weight_nonneg hp0 hp1 U
      have hexp : 1 ≤ Real.exp (t * (Y U - c)) := by
        rw [Real.one_le_exp_iff]
        exact mul_nonneg ht (by linarith)
      nlinarith
    · rw [if_neg h]
      have hw := sp_weight_nonneg hp0 hp1 U
      exact mul_nonneg hw (Real.exp_pos _).le
  refine le_trans h1 ?_
  have hsplit : (∑ U : Fin k → Finset β,
        (∏ i : Fin k, p ^ (U i).card * (1 - p) ^ (Fintype.card β - (U i).card)) *
        Real.exp (t * (Y U - c)))
      = Real.exp (-t * c) * ∑ U : Fin k → Finset β,
          (∏ i : Fin k, p ^ (U i).card * (1 - p) ^ (Fintype.card β - (U i).card)) *
          Real.exp (t * Y U) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U _
    have harg : t * (Y U - c) = t * Y U + (-t * c) := by ring
    rw [harg, Real.exp_add]
    ring
  rw [hsplit, sp_mgf T L hTL p t]

lemma sp_log_three_halves : (3:ℝ)/8 ≤ Real.log (3/2) := by
  have h1 := Real.log_three_gt_d9
  have h2 := Real.log_two_lt_d9
  rw [show (3:ℝ)/2 = 3/2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  linarith

lemma sp_chernoff_bound (q : ℝ) (N : ℕ) (hq : 0 ≤ q) :
    Real.exp (-(Real.log (3/2)) * (3/2 * q * N)) *
        (1 + q * (Real.exp (Real.log (3/2)) - 1)) ^ N
      ≤ 2 * Real.exp (-(q * N / 16)) := by
  have hexp : Real.exp (Real.log (3/2)) = 3/2 := Real.exp_log (by norm_num)
  rw [hexp]
  have h1 : (1 + q * (3/2 - 1)) ^ N ≤ Real.exp (q/2) ^ N := by
    apply pow_le_pow_left₀
    · linarith
    · have h := Real.add_one_le_exp (q/2)
      linarith
  have h2 : Real.exp (q/2) ^ N = Real.exp (N * (q/2)) := by
    rw [Real.exp_nat_mul]
  rw [h2] at h1
  have h3 : Real.exp (-(Real.log (3/2)) * (3/2 * q * N)) * Real.exp (N * (q/2))
      ≤ Real.exp (-(q * N / 16)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hL := sp_log_three_halves
    have hqN : 0 ≤ q * N := mul_nonneg hq (Nat.cast_nonneg N)
    nlinarith
  calc Real.exp (-(Real.log (3/2)) * (3/2 * q * N)) * (1 + q * (3/2 - 1)) ^ N
      ≤ Real.exp (-(Real.log (3/2)) * (3/2 * q * N)) * Real.exp (N * (q/2)) := by
        apply mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ ≤ Real.exp (-(q * N / 16)) := h3
    _ ≤ 2 * Real.exp (-(q * N / 16)) := by
        have := Real.exp_pos (-(q * N / 16))
        linarith
lemma sp_total {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ} (p : ℝ) :
    ∑ U : Fin k → Finset β, ∏ i : Fin k, p ^ (U i).card * (1 - p) ^ (Fintype.card β - (U i).card) = 1 := by
  have h : ∑ U : Fin k → Finset β,
      ∏ i, p ^ (U i).card * (1 - p) ^ (Fintype.card β - (U i).card)
      = ∏ i : Fin k, ∑ V : Finset β, p ^ V.card * (1 - p) ^ (Fintype.card β - V.card) :=
    sp_sum_pi (fun i V => p ^ V.card * (1 - p) ^ (Fintype.card β - V.card))
  rw [h]
  apply Finset.prod_eq_one
  intro i _
  exact sp_sum_w0_univ p

lemma sp_prod_assoc {β : Type*} [DecidableEq β] {k : ℕ} (p : ℝ) (hp : p ≠ 0)
    (L : Finset (Fin k)) (U : Fin k → Finset β) (s : Fin k → β) :
    ∏ i ∈ L, (if s i ∈ U i then p⁻¹ else 0)
      = (p ^ L.card)⁻¹ * ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0) := by
  have h1 : ∀ i ∈ L, (if s i ∈ U i then p⁻¹ else 0)
      = p⁻¹ * (if s i ∈ U i then (1:ℝ) else 0) := by
    intro i _
    by_cases h : s i ∈ U i <;> simp [h]
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, inv_pow]

lemma sp_conv_eq {n : ℕ} {X : Finset (ZMod n)} {k : ℕ} (S : Finset (Fin k → X))
    (j : Fin k) (L : Finset (Fin k)) (hjL : j ∉ L) (p : ℝ) (hp : 0 < p)
    (x : ZMod n) (U : Fin k → Finset X) :
    pConvZ S j (fun i => if i ∈ L then pAssoc p (U i) else fun _ => (1:ℝ)) x
      = (∑ s ∈ pSjZ S j x, ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0)) /
          (((pSjZ S j x).card : ℝ) * p ^ L.card) := by
  rw [pConvZ, pAvg]
  have hprod : ∀ s ∈ pSjZ S j x,
      (∏ i ∈ Finset.univ.erase j, (if i ∈ L then pAssoc p (U i) else fun _ => (1:ℝ)) (s i))
        = (p ^ L.card)⁻¹ * ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0) := by
    intro s _
    have h1 : ∀ i ∈ Finset.univ.erase j,
        (if i ∈ L then pAssoc p (U i) else fun _ => (1:ℝ)) (s i)
          = if i ∈ L then pAssoc p (U i) (s i) else 1 := by
      intro i _
      by_cases h : i ∈ L <;> simp [h]
    rw [Finset.prod_congr rfl h1, ← Finset.prod_filter]
    have hL : (Finset.univ.erase j).filter (fun i => i ∈ L) = L := by
      ext i
      constructor
      · intro h
        exact (Finset.mem_filter.mp h).2
      · intro h
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun hh => hjL (hh ▸ h), Finset.mem_univ i⟩, h⟩
    rw [hL]
    exact sp_prod_assoc p (ne_of_gt hp) L U s
  rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum]
  rw [div_eq_mul_inv]
  ring

lemma sp_conv_le_iff {n : ℕ} {X : Finset (ZMod n)} {k : ℕ} (S : Finset (Fin k → X))
    (j : Fin k) (L : Finset (Fin k)) (hjL : j ∉ L) (p : ℝ) (hp : 0 < p)
    (x : ZMod n) (U : Fin k → Finset X) (hN : 0 < (pSjZ S j x).card) :
    pConvZ S j (fun i => if i ∈ L then pAssoc p (U i) else fun _ => (1:ℝ)) x ≤ 3/2
      ↔ (∑ s ∈ pSjZ S j x, ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0))
          ≤ 3/2 * p ^ L.card * ((pSjZ S j x).card : ℝ) := by
  rw [sp_conv_eq S j L hjL p hp x U]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < ((pSjZ S j x).card : ℝ) * p ^ L.card)]
  rw [show (3/2:ℝ) * (((pSjZ S j x).card : ℝ) * p ^ L.card)
    = 3/2 * p ^ L.card * ((pSjZ S j x).card : ℝ) by ring]

open Classical in
lemma sp_prob_split {β : Type*} [Fintype β] {k : ℕ} (p : ℝ)
    (E : (Fin k → Finset β) → Prop) :
    (∑ U : Fin k → Finset β, if E U then pBinomWeight p U else 0)
      + (∑ U : Fin k → Finset β, if ¬ E U then pBinomWeight p U else 0)
      = ∑ U : Fin k → Finset β, pBinomWeight p U := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro U _
  by_cases h : E U <;> simp [h]
theorem prove_claim_1 : Audit.A6942.claim_1 := by
  intro n X k S hhom htwo p hp0 hp1 j L hjL hLk x
  classical
  have hTL : ∀ s ∈ pSjZ S j x, ∀ t ∈ pSjZ S j x, s ≠ t → ∀ i ∈ L, s i ≠ t i := by
    intro s hs t ht hne i hi hst
    rw [pSjZ, Finset.mem_filter] at hs ht
    exact hne (htwo s hs.1 t ht.1 i j (fun h => hjL (h ▸ hi)) hst
      (Subtype.ext (by rw [hs.2, ht.2])))
  by_cases hN : (pSjZ S j x).card = 0
  · have hempty : pSjZ S j x = ∅ := Finset.card_eq_zero.mp hN
    have hconv : ∀ U : Fin k → Finset X,
        pConvZ S j (fun i => if i ∈ L then pAssoc p (U i) else fun _ => (1:ℝ)) x = 0 := by
      intro U
      rw [pConvZ, pAvg, hempty]
      simp
    have hprob : pBinomProb (m := k) p (fun U =>
        pConvZ S j (fun i => if i ∈ L then pAssoc p (U i) else fun _ => (1:ℝ)) x ≤ 3/2) = 1 := by
      rw [pBinomProb]
      have h1 : ∀ U : Fin k → Finset X,
          pConvZ S j (fun i => if i ∈ L then pAssoc p (U i) else fun _ => (1:ℝ)) x ≤ 3/2 := by
        intro U
        rw [hconv U]
        norm_num
      rw [Finset.sum_congr rfl (fun U _ => by rw [if_pos (h1 U)])]
      exact sp_total p
    rw [hprob]
    have hzero : p ^ L.card * ((pSjZ S j x).card : ℝ) = 0 := by
      rw [show ((pSjZ S j x).card : ℝ) = 0 by exact_mod_cast hN]
      ring
    rw [hzero]
    simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
    norm_num
  · have hNpos : 0 < (pSjZ S j x).card := Nat.pos_of_ne_zero hN
    have hq : 0 < p ^ L.card := pow_pos hp0 _
    have htotal : (∑ U : Fin k → Finset X, pBinomWeight p U) = 1 := by
      exact sp_total p
    have hsplit := sp_prob_split (β := X) (k := k) p
      (fun U => pConvZ S j (fun i => if i ∈ L then pAssoc p (U i) else fun _ => (1:ℝ)) x ≤ 3/2)
    have htail : (∑ U : Fin k → Finset X,
        if ¬ pConvZ S j (fun i => if i ∈ L then pAssoc p (U i) else fun _ => (1:ℝ)) x ≤ 3/2
        then pBinomWeight p U else 0)
        ≤ 2 * Real.exp (-(p ^ L.card * ((pSjZ S j x).card : ℝ) / 16)) := by
      have hcmp : (∑ U : Fin k → Finset X,
          if ¬ pConvZ S j (fun i => if i ∈ L then pAssoc p (U i) else fun _ => (1:ℝ)) x ≤ 3/2
          then pBinomWeight p U else 0)
          ≤ ∑ U : Fin k → Finset X,
            if 3/2 * p ^ L.card * ((pSjZ S j x).card : ℝ) ≤
              ∑ s ∈ pSjZ S j x, ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0)
            then pBinomWeight p U else 0 := by
        apply Finset.sum_le_sum
        intro U _
        by_cases h : ¬ pConvZ S j (fun i => if i ∈ L then pAssoc p (U i) else fun _ => (1:ℝ)) x ≤ 3/2
        · rw [if_pos h]
          have h2 : ¬ (∑ s ∈ pSjZ S j x, ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0))
              ≤ 3/2 * p ^ L.card * ((pSjZ S j x).card : ℝ) := by
            intro hle
            exact h ((sp_conv_le_iff S j L hjL p hp0 x U hNpos).mpr hle)
          rw [if_pos (le_of_lt (not_le.mp h2))]
        · rw [if_neg h]
          by_cases h2 : 3/2 * p ^ L.card * ((pSjZ S j x).card : ℝ) ≤
              ∑ s ∈ pSjZ S j x, ∏ i ∈ L, (if s i ∈ U i then (1:ℝ) else 0)
          · rw [if_pos h2]
            exact sp_weight_nonneg hp0.le hp1 U
          · rw [if_neg h2]
      refine le_trans hcmp ?_
      have hst := sp_tail (T := pSjZ S j x) L hTL p hp0.le hp1
        (Real.log (3/2)) (by positivity) (3/2 * p ^ L.card * ((pSjZ S j x).card : ℝ))
      refine le_trans hst ?_
      exact sp_chernoff_bound (p ^ L.card) (pSjZ S j x).card hq.le
    have hPr : (∑ U : Fin k → Finset X,
        if pConvZ S j (fun i => if i ∈ L then pAssoc p (U i) else fun _ => (1:ℝ)) x ≤ 3/2
        then pBinomWeight p U else 0)
        = 1 - (∑ U : Fin k → Finset X,
          if ¬ pConvZ S j (fun i => if i ∈ L then pAssoc p (U i) else fun _ => (1:ℝ)) x ≤ 3/2
          then pBinomWeight p U else 0) := by
      have h := hsplit
      rw [htotal] at h
      linarith
    rw [pBinomProb, hPr]
    linarith
theorem prove_claim_2 : Audit.A6942.claim_2 := by
  intro r v k edges h n j L hjL hLk e p hp hp1
  classical
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · exfalso
    subst hn0
    have hse : e.1 = ∅ := Finset.eq_empty_of_forall_notMem (fun a _ => a.elim0)
    have hr0 : r = 0 := by
      rw [← e.2, hse]
      simp
    have hedge : ∀ i, edges i = ∅ := by
      intro i
      have hc := h.2.1 i
      rw [hr0] at hc
      exact Finset.card_eq_zero.mp hc
    have hk2 : 2 ≤ k := by omega
    have h01 : edges ⟨0, by omega⟩ = edges ⟨1, by omega⟩ := by
      rw [hedge, hedge]
    have heq := h.2.2.1 h01
    have hval : (0:ℕ) = 1 := congrArg Fin.val heq
    omega
  · have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
    have hv : 1 ≤ v := by have := h.1; omega
    have hp0 : 0 ≤ p := le_trans (Real.rpow_nonneg hnR.le _) hp
    have hlog : 0 < Real.log (2 * (n:ℝ) ^ v) := by
      apply Real.log_pos
      have h1 : (1:ℝ) ≤ (n:ℝ) ^ v := one_le_pow₀ (by exact_mod_cast hn)
      linarith
    refine ⟨1, Real.log (2 * (n:ℝ) ^ v) / (n:ℝ), one_pos, by positivity, ?_⟩
    have hprob : 0 ≤ pBinomProb (m := k) p (fun U =>
        pConv (pCopies r n v k edges h.2.1) j
          (fun i => if i ∈ L then pCharMeas (U i) else fun _ => (1:ℝ)) e ≤ 3/2) := by
      rw [pBinomProb]
      apply Finset.sum_nonneg
      intro U _
      by_cases hE : pConv (pCopies r n v k edges h.2.1) j
          (fun i => if i ∈ L then pCharMeas (U i) else fun _ => (1:ℝ)) e ≤ 3/2
      · rw [if_pos hE]
        exact sp_weight_nonneg hp0 hp1 U
      · rw [if_neg hE]
    have hpoweq : Real.exp (-(Real.log (2 * (n:ℝ) ^ v) / (n:ℝ) * (n:ℝ) ^ (1:ℝ)))
        = (2 * (n:ℝ) ^ v)⁻¹ := by
      rw [Real.rpow_one]
      have hA : Real.log (2 * (n:ℝ) ^ v) / (n:ℝ) * (n:ℝ) = Real.log (2 * (n:ℝ) ^ v) := by
        field_simp
      rw [hA, Real.exp_neg, Real.exp_log (by positivity)]
    rw [hpoweq]
    have hmul : 2 * (n:ℝ) ^ v * (2 * (n:ℝ) ^ v)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    nlinarith [hprob]

end Sub.S8063
