import Mathlib
import Audit.A4253

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11074

open Audit.A4253 Finset
open scoped Classical

def krAP {n : ℕ} (k : ℕ) (R : Finset (Fin n)) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ t : Fin n,
    t ∈ R ↔ ∃ j < k, t.val+1 = a+d*j

noncomputable def krFamily {n : ℕ} (k : ℕ) (U : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (U.powersetCard k).filter (krAP k)

noncomputable def krCount {n : ℕ} (E : Finset (Finset (Fin n))) (m : ℕ) : ℕ :=
  ((univ.powersetCard m).filter (fun S => ∀ e ∈ E, ¬ e ⊆ S)).card

noncomputable def krCSets {n : ℕ} (E : Finset (Finset (Fin n))) (t : ℕ) :=
  (univ.powersetCard t).filter (fun S => ∀ e ∈ E, ¬ e ⊆ S)

theorem krCMem {n t : ℕ} {E : Finset (Finset (Fin n))} {U : Finset (Fin n)} :
    U ∈ krCSets E t ↔ U.card = t ∧ ∀ e ∈ E, ¬ e ⊆ U := by
  simp [krCSets]

theorem krCSigma {n r : ℕ} (A : Finset (Finset (Fin n))) (f : Finset (Fin n) → Finset (Fin n))
    (h : ∀ U ∈ A, (f U).card = r) :
    (A.sigma (α := fun _ => Fin n) f).card = A.card * r := by
  rw [Finset.card_sigma]
  exact (Finset.sum_congr rfl h).trans (by simp)

theorem krStep {n k : ℕ} (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = k)
    (t : ℕ) :
    (n - t) * krCount E t ≤ (t + 1) * krCount E (t + 1) +
    (if k ≤ t + 1 then E.card * k * krCount E (t + 1 - k) else 0) := by
  let A := (krCSets E t).sigma (α := fun _ => Fin n) (fun U => univ \ U)
  let B := (krCSets E (t+1)).sigma (α := fun _ => Fin n) (fun U => U)
  let D := (E.sigma (α := fun _ => Fin n) (fun e => e)) ×ˢ (krCSets E (t+1-k))
  -- 从好集删去标记点，或把见证边与剩余好集并起来再删去标记点。
  let f : (Σ _ : Finset (Fin n), Fin n) → (Σ _ : Finset (Fin n), Fin n) :=
    fun p => ⟨p.1.erase p.2,p.2⟩
  let g : (Σ _ : Finset (Fin n), Fin n) × Finset (Fin n) → (Σ _ : Finset (Fin n), Fin n) :=
    fun p => ⟨(p.1.1 ∪ p.2).erase p.1.2,p.1.2⟩
  have hsub : A ⊆ B.image f ∪ (if k ≤ t+1 then D.image g else ∅) := by
    rintro ⟨U,x⟩ h
    obtain ⟨hU,hx⟩ := mem_sigma.mp h
    obtain ⟨hUcard,hUfree⟩ := krCMem.mp hU
    have hx' : x ∉ U := (mem_sdiff.mp hx).2
    have hcard : (insert x U).card = t+1 := (card_insert_of_notMem hx').trans (by rw [hUcard])
    by_cases hgood : ∀ e ∈ E, ¬ e ⊆ insert x U
    · refine mem_union.mpr (.inl (mem_image.mpr ⟨⟨insert x U,x⟩, ?_, ?_⟩))
      · exact mem_sigma.mpr ⟨krCMem.mpr ⟨hcard,hgood⟩, mem_insert_self _ _⟩
      · simp [f, hx']
    · push Not at hgood
      obtain ⟨e,he,hins⟩ := hgood
      have hxmem : x ∈ e := by
        by_contra hxe
        exact hUfree e he (fun y hy => (mem_insert.mp (hins hy)).resolve_left (by
          intro hxy
          exact hxe (hxy ▸ hy)))
      have hk : k ≤ t+1 := (hE e he) ▸ hcard ▸ card_le_card hins
      have hrest : insert x U \ e ⊆ U := by
        intro y hy
        obtain ⟨hy',hy''⟩ := mem_sdiff.mp hy
        exact (mem_insert.mp hy').resolve_left (fun hxy => hy'' (hxy.symm ▸ hxmem))
      have hr : insert x U \ e ∈ krCSets E (t+1-k) := by
        refine krCMem.mpr ⟨?_, fun a ha hsub' => hUfree a ha (hsub'.trans hrest)⟩
        rw [card_sdiff_of_subset hins, hcard, hE e he]
      rw [ite_eq_left hk]
      refine mem_union.mpr (.inr (mem_image.mpr ⟨(⟨e,x⟩,insert x U \ e), ?_, ?_⟩))
      · exact mem_product.mpr ⟨mem_sigma.mpr ⟨he,hxmem⟩, hr⟩
      · simp only [g, Finset.union_sdiff_of_subset hins, erase_insert hx']
  have ha : A.card = (n - t) * krCount E t := by
    rw [Nat.mul_comm]
    apply krCSigma
    intro U hU
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, (krCMem.mp hU).1]
  have hb : B.card = (t + 1) * krCount E (t + 1) := by
    rw [Nat.mul_comm]
    exact krCSigma _ _ (fun U hU => (krCMem.mp hU).1)
  have hd : D.card = E.card * k * krCount E (t + 1 - k) := by
    unfold D
    rw [card_product, krCSigma E (fun e => e) hE]
    rfl
  rw [← ha, ← hb, ← hd]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le ?_))
  split
  · exact card_image_le
  · exact le_of_eq card_empty

theorem krSize {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) :
    (krFamily k (univ : Finset (Fin n))).card ≤ 4 * n ^ 2 := by
  let f (p : ℕ × ℕ) := univ.filter (fun t : Fin n => ∃ j < k, t.val + 1 = p.1 + p.2 * j)
  let P := range (n + 1) ×ˢ range (n + 1)
  have hs : krFamily k (univ : Finset (Fin n)) ⊆ P.image f := by
    intro R hR
    obtain ⟨hc, a, d, _, ha⟩ := mem_filter.mp hR
    have hcard : 1 < R.card := by rw [(mem_powersetCard.mp hc).2]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hcard
    obtain ⟨i, _, hi⟩ := (ha x).mp hx
    obtain ⟨j, _, hj⟩ := (ha y).mp hy
    have hd : d ≤ n := by
      by_cases h : i = 0
      · have hj' : 0 < j := by
          by_contra! h'
          rw [h, mul_zero] at hi
          rw [show j = 0 by omega, mul_zero] at hj
          exact hxy (Fin.ext (by omega))
        have := Nat.le_mul_of_pos_right d hj'
        omega
      · have := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero h)
        omega
    refine mem_image.mpr ⟨(a, d), mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, ?_⟩
    · change a < n + 1
      omega
    · exact Nat.lt_succ_of_le hd
    · ext t
      rw [ha t]
      simp [f]
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [show P = range (n+1) ×ˢ range (n+1) by rfl, card_product, card_range, ← sq]
  exact (Nat.pow_le_pow_left (show n+1 ≤ 2*n by omega) 2).trans (by rw [mul_pow]; norm_num)

theorem krSmall {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hb : 0 < β) (hb' : β < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n m : ℕ, 0 < m → (m:ℝ) ≤ c*(n:ℝ)^(1-1/((k:ℝ)-1)) → 0 < n →
    (m:ℝ) ≤ (n:ℝ) / 2 ∧
    4 * (n:ℝ)^2 * k * ((m:ℝ) / ((1-β)*(n:ℝ)/2))^(k-1) ≤ β*(n:ℝ)/2 := by
  have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hk1 : 0 < (k : ℝ) - 1 := by linarith
  have hb1 : 0 < 1 - β := sub_pos.mpr hb'
  let a := β / (16 * (k : ℝ))
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a ≤ 1 := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨a * (1 - β) / 2, by positivity, ?_⟩
  intro n m hm hm' hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  let u := (n : ℝ) ^ (1 / ((k : ℝ) - 1))
  have hu : 0 < u := by unfold u; positivity
  have hu1 : 1 ≤ u := Real.one_le_rpow hn1 (by positivity)
  have hup : u ^ (k - 1) = (n : ℝ) := by
    unfold u
    rw [← Real.rpow_mul_natCast hn0.le, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one,
      div_mul_cancel₀ _ hk1.ne', Real.rpow_one]
  let D := (1 - β) * (n : ℝ) / 2
  have hD : 0 < D := by unfold D; positivity
  have hratio : (m : ℝ) / D ≤ a / u := by
    rw [Real.rpow_sub hn0, Real.rpow_one] at hm'
    rw [div_le_div_iff₀ hD hu]
    have he : (m : ℝ) ≤ a * D / u := by
      refine hm'.trans_eq ?_
      unfold D u
      ring
    exact (le_div_iff₀ hu).mp he
  constructor
  · have hle : (m : ℝ) / D ≤ 1 := hratio.trans (div_le_one_of_le₀ (ha1.trans hu1) hu.le)
    have hmD : (m : ℝ) ≤ D := (div_le_one hD).mp hle
    unfold D at hmD
    nlinarith
  · have hp : ((m : ℝ) / D) ^ (k-1) ≤ a / n := by
      refine (pow_le_pow_left₀ (by positivity) hratio (k-1)).trans ?_
      rw [div_pow, hup]
      exact div_le_div_of_nonneg_right (pow_le_of_le_one ha.le ha1 (by omega)) hn0.le
    calc
      _ ≤ 4 * (n : ℝ)^2 * k * (a / n) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = β * n / 4 := by unfold a; field_simp; ring
      _ ≤ _ := by nlinarith

theorem krBack (a : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r) (t : ℕ)
    (h : ∀ i < t, a i ≤ r * a (i+1)) :
    ∀ j ≤ t, a (t-j) ≤ r^j * a t := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    refine (h (t-(j+1)) (by omega)).trans ?_
    rw [show t-(j+1)+1 = t-j by omega, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (by omega)) hr

theorem krGrow {n k m : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hm : 0 < m)
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = k)
    (hsize : E.card ≤ 4 * n ^ 2)
    {β : ℝ} (hb : 0 < β) (hb' : β < 1)
    (hsm : (m:ℝ) ≤ (n:ℝ)/2)
    (hβ : 4 * (n:ℝ)^2 * k * ((m:ℝ) / ((1-β)*(n:ℝ)/2))^(k-1) ≤ β*(n:ℝ)/2) :
    ∀ t < m, (1-β) * ((n:ℝ) - t) * krCount E t ≤ ((t:ℝ)+1) * krCount E (t+1) := by
  let r : ℝ := (m:ℝ) / ((1-β)*(n:ℝ)/2)
  have hden : 0 < (1-β)*(n:ℝ)/2 := by
    have : 0 < 1-β := by linarith
    positivity
  have hr : 0 ≤ r := by unfold r; positivity
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    have htm : (t:ℝ)+1 ≤ m := by exact_mod_cast ht
    have htn : t ≤ n := by exact_mod_cast (show (t:ℝ) ≤ n by linarith)
    have hcs := krStep E hE t
    by_cases hk' : k ≤ t + 1
    · have hback : ∀ i < t, (krCount E i:ℝ) ≤ r * krCount E (i+1) := by
        intro i hi
        have hi' : (i:ℝ)+1 ≤ t := by exact_mod_cast hi
        unfold r
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hden).mpr
        calc
          _ = (1-β) * ((n:ℝ)/2) * krCount E i := by ring
          _ ≤ (1-β) * ((n:ℝ)-i) * krCount E i :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
              (by linarith)) (by positivity)
          _ ≤ ((i:ℝ)+1) * krCount E (i+1) := ih i hi (by omega)
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hbck := krBack (fun i => (krCount E i:ℝ)) r hr t hback (k-1) (by omega)
      rw [show t-(k-1) = t+1-k by omega] at hbck
      have he : (E.card:ℝ) ≤ 4 * (n:ℝ)^2 := by exact_mod_cast hsize
      have hbc : (E.card:ℝ) * k * krCount E (t+1-k) ≤
          β * ((n:ℝ)-t) * krCount E t := by
        calc
          _ ≤ 4 * (n:ℝ)^2 * k * (r^(k-1)*krCount E t) :=
            mul_le_mul (mul_le_mul_of_nonneg_right he (by positivity)) hbck
              (by positivity) (by positivity)
          _ = 4 * (n:ℝ)^2 * k * r^(k-1) * krCount E t := by ring
          _ ≤ β*(n:ℝ)/2 * krCount E t :=
            mul_le_mul_of_nonneg_right hβ (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      rw [ite_eq_left hk'] at hcs
      have hcr := Nat.cast_le (α := ℝ) |>.mpr hcs
      push_cast [Nat.cast_sub htn] at hcr
      linarith
    · rw [ite_eq_right hk', add_zero] at hcs
      have hcr := Nat.cast_le (α := ℝ) |>.mpr hcs
      push_cast [Nat.cast_sub htn] at hcr
      have hpos : 0 ≤ β * ((n:ℝ) - t) * (krCount E t:ℝ) :=
        mul_nonneg (mul_nonneg hb.le (by linarith)) (by positivity)
      linarith

def krEmpty {n : ℕ} (k : ℕ) (S : Finset (Fin n)) : Prop := krFamily k S = ∅

theorem krReduce (n k m : ℕ) :
    ((univ.powersetCard m).filter (krEmpty (n:=n) k)).card =
    krCount (krFamily k (univ : Finset (Fin n))) m := by
  unfold krCount
  congr 1
  apply filter_congr
  intro S _
  unfold krEmpty
  constructor
  · intro he e hE hs
    obtain ⟨h1,h2⟩ := mem_filter.mp hE
    have h : e ∈ krFamily k S :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs,(mem_powersetCard.mp h1).2⟩,h2⟩
    rw [he] at h
    exact notMem_empty _ h
  · intro hf
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨h1,h2⟩ := mem_filter.mp he
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h1
    exact hf e (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,h2⟩) hs

-- [REPAIR] L129 and L846 quantify k over naturals implicitly restricted to k ≥ 2 by the exponent 1-1/(k-1). Fin n is indexed from zero, so positions in [n] are t.val+1.
-- We avoid rounding the enlarged random set at L846 by counting single-element extensions. A bad extension has a marked progression and a smaller good remainder.
theorem prove_claim_28 : claim_28 := by
  intro k hk β hb hb'
  obtain ⟨c,hc,hsmall⟩ := krSmall hk hb hb'
  refine ⟨c,hc,?_⟩
  intro n m hm
  change _ ≤ (((univ.powersetCard m).filter (krEmpty (n:=n) k)).card : ℝ)
  rw [krReduce]
  let E := krFamily k (univ : Finset (Fin n))
  have hE : ∀ e ∈ E, e.card = k :=
    fun _ he => (mem_powersetCard.mp (mem_filter.mp he).1).2
  have hem : krCount E 0 = 1 := by
    have ht : ∀ e ∈ E, ¬ e ⊆ ∅ := by
      intro e he hs
      have h0 := card_le_card hs
      rw [hE _ he, card_empty] at h0
      omega
    simp only [krCount, powersetCard_zero, filter_singleton, ite_eq_left ht, card_singleton]
  change _ ≤ (krCount E m:ℝ)
  by_cases hmn : n < m
  · rw [Nat.choose_eq_zero_of_lt hmn]
    simp
  by_cases hm0 : m = 0
  · simp [hm0,hem]
  have hmp : 0 < m := by omega
  have hnp : 0 < n := by omega
  obtain ⟨hs,hβ⟩ := hsmall n m hmp hm hnp
  have hg := krGrow hk hnp hmp E hE (krSize hk hnp) hb hb' hs hβ
  have hlow : ∀ t ≤ m, (1-β)^t * (n.choose t:ℝ) ≤ (krCount E t:ℝ) := by
    intro t ht
    induction t with
    | zero => simp [hem]
    | succ t ih =>
      have htn : t ≤ n := by omega
      have hc' : (n.choose (t+1):ℝ) * ((t:ℝ)+1) = (n.choose t:ℝ) * ((n:ℝ)-t) := by
        have hx := congrArg (fun y : ℕ => (y:ℝ)) (Nat.choose_succ_right_eq n t)
        push_cast [Nat.cast_sub htn] at hx
        exact hx
      apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)+1 by positivity)
      rw [mul_assoc, hc', pow_succ, mul_comm (krCount E (t+1):ℝ)]
      calc
        _ = (1-β) * ((n:ℝ)-t) * ((1-β)^t * (n.choose t:ℝ)) := by ring
        _ ≤ (1-β) * ((n:ℝ)-t) * krCount E t :=
          mul_le_mul_of_nonneg_left (ih (by omega))
            (mul_nonneg (by linarith) (sub_nonneg.mpr (by exact_mod_cast htn)))
        _ ≤ _ := hg t ht
  exact hlow m le_rfl

end Sub.S11074
