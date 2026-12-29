import Mathlib
import Audit.A3490

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11014

open Audit.A3490 Finset
open scoped Pointwise BigOperators Classical
abbrev AbG (n : ℕ) := Fin n → ZMod 3

noncomputable def abPop {n : ℕ} (B : Finset (AbG n)) (s : AbG n) : ℝ :=
  ((B.filter (fun b => b-s ∈ B)).card:ℝ)

def AbDense {n : ℕ} (B C : Finset (AbG n)) (r : ℝ) : Prop :=
  ∃ x : AbG n, r ≤ ((B ∩ translateSet x C).card:ℝ)

def AbRich {n : ℕ} (B C S : Finset (AbG n)) (K : ℝ) : Prop :=
  S.Nonempty ∧ (∀ s ∈ S, (B.card:ℝ) ≤ K * abPop B s) ∧
  (∀ T ⊆ S, AbDense C T ((T.card:ℝ) * C.card / (K*S.card)))
open Filter
def AbFits (L η u : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (1 - (n:ℝ)^(-η)) * (3:ℝ)^(3*n) < 1 ∨
    ∃ t : ℕ, (4 * (n:ℝ)^η)^(4^t:ℕ) ≤ ((n:ℝ)^u) ∧
      ((n:ℝ)^u)^2 * L * (n:ℝ)^10 < ((n:ℝ)^u)^t
theorem atpFits {n L u η v : ℝ} (hn : 1 ≤ n) (t : ℕ)
    (h4 : (4:ℝ)^(4^t:ℕ) ≤ n^(u/2)) (he : η * (↑(4^t:ℕ) : ℝ) ≤ u/2)
    (hl : L < n^v) (hv : 2*u + v + 10 ≤ u*t) :
    (4 * n^η)^(4^t:ℕ) ≤ n^u ∧ (n^u)^2 * L * n^10 < (n^u)^t := by
  have hp : 0 < n := zero_lt_one.trans_le hn
  constructor
  · rw [mul_pow,← Real.rpow_mul_natCast hp.le]
    apply (mul_le_mul h4 (Real.rpow_le_rpow_of_exponent_le hn he)
      (by positivity) (by positivity)).trans_eq
    rw [← Real.rpow_add hp,add_halves]
  · calc
      _ < (n^u)^2 * n^v * n^10 := by gcongr
      _ = n^(2*u+v+10) := by
        rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast n 10,← Real.rpow_add hp,
          ← Real.rpow_add hp]
        norm_num [mul_comm]
      _ ≤ n^(u*t) := Real.rpow_le_rpow_of_exponent_le hn hv
      _ = _ := Real.rpow_mul_natCast hp.le _ _

theorem abTail (L u : ℝ) (_hl : 0 < L) (hu : 0 < u) :
    ∀ᶠ η in nhdsWithin (0:ℝ) (Set.Ioi 0), AbFits L η u := by
  obtain ⟨t,ht⟩ := exists_nat_gt ((2*u+11)/u)
  have hv : 2*u+1+10 ≤ u*t := by
    linarith only [(div_lt_iff₀ hu).mp ht]
  have big : ∀ᶠ n : ℕ in atTop, (4:ℝ)^(4^t:ℕ) ≤ (n:ℝ)^(u/2) ∧ L < (n:ℝ) := by
    exact (((tendsto_rpow_atTop (half_pos hu)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)).and (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop L))
  obtain ⟨N,hN⟩ := eventually_atTop.mp big
  have small : ∀ᶠ η in nhds (0:ℝ), ∀ n ∈ Finset.Ico 1 N,
      (1 - (n:ℝ)^(-η)) * (3:ℝ)^(3*n) < 1 := by
    apply (eventually_all_finset _).mpr
    intro n hn
    have hp : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.mem_Ico.mp hn).1).ne'
    have htend : Tendsto (fun e : ℝ => (1 - (n:ℝ)^(-e)) * (3:ℝ)^(3*n))
        (nhds 0) (nhds 0) := by
      have hpow := (tendsto_const_nhds (x := (n:ℝ))).rpow
        (tendsto_id (α := ℝ) (x := nhds 0)).neg (.inl hp)
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hpow).mul_const ((3:ℝ)^(3*n))
    exact htend.eventually_lt_const zero_lt_one
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [small,ge_mem_nhds (show (0:ℝ) < u/2/(↑(4^t:ℕ):ℝ) by positivity)] with η hsm hη
  intro n hn
  rcases lt_or_ge n N with h|h
  · exact .inl (hsm n (Finset.mem_Ico.mpr ⟨hn,h⟩))
  obtain ⟨h4,hnL⟩ := hN n h
  exact .inr ⟨t,atpFits (n := (n:ℝ)) (v := 1) (by exact_mod_cast hn) t h4
    ((le_div_iff₀ (by positivity)).mp hη) (by rwa [Real.rpow_one]) hv⟩

theorem abCrude (L η : ℝ) (_hl : 0 < L) (he : 0 < η) :
    ∃ u : ℝ, 0 ≤ u ∧ AbFits L η u := by
  have ht := (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).eventually
    (eventually_gt_atTop L)
  obtain ⟨v,hv,hlv⟩ := ((eventually_ge_atTop (128*(2+η))).and ht).exists
  have hv0 : 0 ≤ v := by linarith only [hv,he]
  refine ⟨v+10,by positivity,?_⟩
  intro n hn
  by_cases h1 : n = 1
  · left
    simp [h1]
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have h4 : (4:ℝ)^(4^3:ℕ) ≤ (n:ℝ)^((v+10)/2) := by
    calc
      _ = (2:ℝ)^(128:ℝ) := by norm_num
      _ ≤ (n:ℝ)^(128:ℝ) := Real.rpow_le_rpow (by norm_num) h2 (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith [hv,he])
  refine .inr ⟨3,atpFits (n := (n:ℝ)) (v := v) (by exact_mod_cast hn) 3 h4 ?_
    (hlv.trans_le (Real.rpow_le_rpow (by norm_num) h2 hv0)) ?_⟩
  · norm_num
    linarith only [hv]
  · norm_num
    linarith

theorem abSize {n : ℕ} (B C S : Finset (AbG n)) (K : ℝ) (hk : 4 ≤ K) (hb : B.Nonempty)
    (h : AbRich B C S K) : (S.card:ℝ) ≤ K*B.card := by
  have hu : ∑ s ∈ S, abPop B s ≤ (B.card:ℝ) * B.card := by
    simp only [abPop, ← sum_boole]
    rw [sum_comm]
    calc
      _ ≤ ∑ _ ∈ B, (B.card:ℝ) := by
        refine sum_le_sum fun b _ => ?_
        rw [sum_boole]
        exact Nat.cast_le.mpr (card_le_card_of_injOn (fun s => b-s)
          (fun _ hs => (mem_filter.mp hs).2) sub_right_injective.injOn)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hl := sum_le_sum h.2.1
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hl
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (card_pos.mpr hb) : 0 < (B.card:ℝ))
  rw [mul_assoc]
  exact hl.trans (mul_le_mul_of_nonneg_left hu (by linarith))

theorem abRound {n : ℕ} (B C : Finset (AbG n)) (η : ℝ) (_hn : 1 ≤ n)
    (he : (n:ℝ)^(-η) * B.card * (C.card:ℝ)^2 ≤ (crossQuadruples B C:ℝ))
    (h : (1 - (n:ℝ)^(-η)) * (3:ℝ)^(3*n) < 1) :
    (B.card:ℝ)*C.card^2 ≤ (crossQuadruples B C:ℝ) := by
  have hcard (A : Finset (AbG n)) : (A.card:ℝ) ≤ 3^n := by
    have hA : A.card ≤ 3^n := by
      simpa [AbG, Fintype.card_fun, ZMod.card] using A.card_le_univ
    exact_mod_cast hA
  have hcap : (B.card:ℝ)*C.card^2 ≤ (3:ℝ)^(3*n) := calc
    _ ≤ 3^n * (3^n)^2 :=
      mul_le_mul (hcard B) (pow_le_pow_left₀ (by positivity) (hcard C) _) (by positivity) (by positivity)
    _ = _ := by rw [Nat.mul_comm 3 n, pow_mul]; ring
  have hg : (1 - (n:ℝ)^(-η)) * ((B.card:ℝ)*C.card^2) < 1 := by
    rcases le_total 0 (1 - (n:ℝ)^(-η)) with hp | hp
    · exact (mul_le_mul_of_nonneg_left hcap hp).trans_lt h
    · exact (mul_nonpos_of_nonpos_of_nonneg hp (by positivity)).trans_lt zero_lt_one
  have hlt : (B.card:ℝ)*C.card^2 < (crossQuadruples B C : ℝ) + 1 := by
    linarith only [hg, he]
  have hnat : B.card*C.card^2 < crossQuadruples B C + 1 := by exact_mod_cast hlt
  exact_mod_cast Nat.le_of_lt_succ hnat

theorem bcPairs {α β : Type} [DecidableEq β] (Y : Finset α) (X : Finset β)
    (S : α → Finset β) (r M δ : ℝ) (hr : 0 < r) (hm : 0 < M) (he : 0 < δ)
    (hX : (X.card:ℝ) ≤ M) (hb : 2*δ*M^2 ≤ r^2)
    (hd : ∀ y ∈ Y, r ≤ ((X ∩ S y).card:ℝ)) :
    δ * (Y.card:ℝ)^2 ≤ (((Y ×ˢ Y).filter
      (fun p => δ*M ≤ ((S p.1 ∩ S p.2).card:ℝ))).card:ℝ) := by
  let f (y : α) (x : β) : ℝ := if x ∈ S y then 1 else 0
  let g (x : β) : ℝ := ∑ y ∈ Y, f y x
  let w (p : α × α) : ℝ := ((X ∩ (S p.1 ∩ S p.2)).card : ℝ)
  let P (p : α × α) := δ*M ≤ ((S p.1 ∩ S p.2).card:ℝ)
  have mass : Y.card * r ≤ ∑ x ∈ X, g x := by
    unfold g
    rw [sum_comm]
    simpa only [sum_const, nsmul_eq_mul] using
      (show ∑ _ ∈ Y, r ≤ ∑ y ∈ Y, ∑ x ∈ X, f y x by
        refine sum_le_sum fun y hy => ?_
        unfold f
        rw [sum_boole, filter_mem_eq_inter]
        exact hd y hy)
  have energy : ∑ x ∈ X, g x ^ 2 = ∑ p ∈ Y ×ˢ Y, w p := by
    unfold g
    simp_rw [sq, sum_mul, mul_sum]
    rw [sum_comm, sum_product]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    have prod (x : β) : f y x * f z x = if x ∈ S y ∩ S z then 1 else 0 := by
      unfold f
      by_cases h : x ∈ S y <;> simp [h]
    simp_rw [prod]
    rw [sum_boole, filter_mem_eq_inter]
  have cs := sum_mul_sq_le_sq_mul_sq X (fun _ => (1 : ℝ)) g
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, energy] at cs
  have upper : ∑ p ∈ Y ×ˢ Y, w p ≤ (Y.card : ℝ)^2 * (δ*M) +
      (((Y ×ˢ Y).filter P).card:ℝ) * M := calc
    _ ≤ ∑ p ∈ Y ×ˢ Y, (δ*M + if P p then M else 0) := by
      refine sum_le_sum fun p _ => ?_
      unfold w
      by_cases hp : P p
      · rw [ite_eq_left hp]
        exact (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans
          (hX.trans (le_add_of_nonneg_left (by positivity)))
      · rw [ite_eq_right hp, add_zero]
        exact (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (le_of_not_ge hp)
    _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_product,
        nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul, sq]
  have hw : 0 ≤ ∑ p ∈ Y ×ˢ Y, w p := by unfold w; positivity
  have lower : (Y.card:ℝ)^2 * (2*δ*M^2) ≤ M * ((Y.card : ℝ)^2 * (δ*M) +
      (((Y ×ˢ Y).filter P).card:ℝ) * M) := calc
    _ ≤ (Y.card:ℝ)^2 * r^2 := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = (Y.card * r)^2 := (mul_pow _ _ _).symm
    _ ≤ (∑ x ∈ X, g x)^2 := pow_le_pow_left₀ (by positivity) mass 2
    _ ≤ _ := cs.trans (mul_le_mul hX upper hw hm.le)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < M^2)
  change δ * (Y.card:ℝ)^2 * M^2 ≤ (((Y ×ˢ Y).filter P).card:ℝ) * M^2
  linarith only [lower]

theorem agPairs {n : ℕ} (B S : Finset (AbG n)) (K : ℝ) (hk : 0 < K) (hb : B.Nonempty)
    (hs : ∀ s ∈ S, (B.card:ℝ) ≤ K * abPop B s) :
    (S.card:ℝ)^2 ≤ 2*K^2 * (((S ×ˢ S).filter
      (fun p => (B.card:ℝ) ≤ 2*K^2 * abPop B (p.1-p.2))).card:ℝ) := by
  let F (s : AbG n) := B.filter (fun b => b-s ∈ B)
  have hb' : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hb)
  have hd (s) (h : s ∈ S) : (B.card:ℝ)/K ≤ ((B ∩ F s).card:ℝ) := by
    rw [inter_eq_right.mpr (show F s ⊆ B from filter_subset _ _)]
    exact (div_le_iff₀' hk).mpr (hs s h)
  have hv := bcPairs S B F ((B.card:ℝ)/K) B.card (1/(2*K^2))
    (by positivity) hb' (by positivity) le_rfl (by field_simp; exact le_rfl) hd
  have hi (s t : AbG n) : ((F s ∩ F t).card:ℝ) ≤ abPop B (s - t) := by
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun b => b-t) _ sub_left_injective.injOn
    intro b h
    obtain ⟨h₁,h₂⟩ := mem_inter.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp h₂).2,by
      rw [show b-t-(s-t) = b-s by abel]
      exact (mem_filter.mp h₁).2⟩
  rw [← div_le_iff₀' (by positivity : 0 < 2*K^2),div_eq_inv_mul]
  rw [one_div] at hv
  refine hv.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro p hp
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hp,?_⟩
  rw [← div_le_iff₀' (by positivity : 0 < 2*K^2),div_eq_inv_mul]
  exact h.trans (hi _ _)

theorem agChoose {n : ℕ} (S : Finset (AbG n)) (P : AbG n → Prop) (L : ℝ)
    (hl : 0 < L) (h : 2 * (S.card:ℝ)^2 ≤
      L * (((S ×ˢ S).filter (fun p => P (p.1-p.2))).card:ℝ)) :
    ∃ D X : Finset (AbG n), D ⊆ diffSet S X ∧ (∀ d ∈ D, P d) ∧
      (X.card:ℝ) * S.card ≤ L * D.card ∧
      (S.card:ℝ)^2 ≤ L * (((S ×ˢ S).filter (fun p => p.1-p.2 ∈ D)).card:ℝ) := by
  let F (X : Finset (AbG n)) := (diffSet S X).filter P
  let score (X : Finset (AbG n)) := L * (F X).card - X.card * (S.card:ℝ)
  obtain ⟨X,_,hx⟩ := exists_max_image univ score univ_nonempty
  have hc := hx ∅ (mem_univ _)
  have hv : score ∅ = 0 := by simp [score,F,diffSet]
  rw [hv] at hc
  refine ⟨F X,X,filter_subset _ _,fun d hd => (mem_filter.mp hd).2,sub_nonneg.mp hc,?_⟩
  have row (t : AbG n) :
      L * ((S.filter (fun s => P (s-t) ∧ s-t ∉ F X)).card:ℝ) ≤ S.card := by
    have hm : F X ⊆ F (insert t X) := by
      intro d hd
      obtain ⟨hd,hp⟩ := mem_filter.mp hd
      obtain ⟨p,hp',rfl⟩ := mem_image.mp hd
      obtain ⟨ha,hb⟩ := mem_product.mp hp'
      exact mem_filter.mpr ⟨mem_image.mpr ⟨p,mem_product.mpr ⟨ha,mem_insert_of_mem hb⟩,rfl⟩,hp⟩
    have hi : (S.filter (fun s => P (s-t) ∧ s-t ∉ F X)).card ≤
        (F (insert t X) \ F X).card := by
      apply card_le_card_of_injOn (fun s => s-t) _ sub_left_injective.injOn
      intro s hs
      obtain ⟨hs,hp,hn⟩ := mem_filter.mp hs
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_image.mpr
        ⟨(s,t),mem_product.mpr ⟨hs,mem_insert_self _ _⟩,rfl⟩,hp⟩,hn⟩
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) hl.le).trans ?_
    have h₁ : ((F (insert t X) \ F X).card:ℝ) + (F X).card = (F (insert t X)).card := by
      exact_mod_cast card_sdiff_add_card_eq_card hm
    have h₂ : ((insert t X).card:ℝ) ≤ X.card + 1 := by exact_mod_cast card_insert_le t X
    have h₃ := hx (insert t X) (mem_univ _)
    unfold score at h₃
    linarith only [congrArg (fun z : ℝ => L*z) h₁,
      mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) S.card),h₃]
  let A := (S ×ˢ S).filter (fun p => P (p.1-p.2))
  let B := (S ×ˢ S).filter (fun p => p.1-p.2 ∈ F X)
  have hu : L * ((A \ B).card:ℝ) ≤ (S.card:ℝ)^2 := by
    have he : A \ B = (S ×ˢ S).filter (fun p => P (p.1-p.2) ∧ p.1-p.2 ∉ F X) := by
      ext p
      constructor
      · intro h
        obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp h
        obtain ⟨h3,h4⟩ := Finset.mem_filter.mp h1
        exact Finset.mem_filter.mpr ⟨h3,h4,fun hm => h2 (Finset.mem_filter.mpr ⟨h3,hm⟩)⟩
      · intro h
        obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp h
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨h1,h2⟩,fun hm => h3 (Finset.mem_filter.mp hm).2⟩
    rw [he,← sum_boole,sum_product,sum_comm,mul_sum]
    simp_rw [sum_boole]
    exact (sum_le_sum (fun t (_ : t ∈ S) => row t)).trans_eq (by rw [sum_const,nsmul_eq_mul,sq])
  have hd : (A.card:ℝ) ≤ ((A \ B).card:ℝ) + B.card := by exact_mod_cast card_le_card_sdiff_add_card
  change 2 * (S.card:ℝ)^2 ≤ L * A.card at h
  change (S.card:ℝ)^2 ≤ L * B.card
  linarith only [h,hu,mul_le_mul_of_nonneg_left hd hl.le]

theorem agPass {n : ℕ} (B C S D X : Finset (AbG n)) (K : ℝ)
    (hk : 4 ≤ K) (h : AbRich B C S K) (hd : D.Nonempty) (hsub : D ⊆ diffSet S X)
    (hcost : (X.card:ℝ) * S.card ≤ (4*K^2) * D.card)
    (T : Finset (AbG n)) (ht : T ⊆ D) :
    AbDense C T ((T.card:ℝ) * C.card / (K^4*D.card)) := by
  have hx : X.Nonempty := by
    obtain ⟨d,hd'⟩ := hd
    obtain ⟨p,hp,_⟩ := mem_image.mp (hsub hd')
    exact ⟨p.2,(mem_product.mp hp).2⟩
  let Y (x : AbG n) := T.filter (fun t => x+t ∈ S)
  obtain ⟨x,_,hmax⟩ := exists_max_image X (fun x => (Y x).card) hx
  have hcov : T ⊆ X.biUnion Y := by
    intro t hmem
    obtain ⟨⟨s,b⟩,hp,rfl⟩ := mem_image.mp (hsub (ht hmem))
    obtain ⟨hs,hb⟩ := mem_product.mp hp
    refine mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨hmem,?_⟩⟩
    change b+(s-b) ∈ S
    rwa [add_comm,sub_add_cancel]
  let Z := translateSet x (Y x)
  have hZ : Z ⊆ S := by
    intro z hz
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp ht').2
  have hcard : (T.card:ℝ) ≤ X.card * (Z.card:ℝ) := by
    have he : Z.card = (Y x).card := card_image_of_injective _ (fun _ _ e => add_left_cancel e)
    have hc := ((card_le_card hcov).trans card_biUnion_le).trans
      (sum_le_card_nsmul X _ (Y x).card hmax)
    rw [smul_eq_mul] at hc
    rw [he]
    exact_mod_cast hc
  obtain ⟨a,ha⟩ := h.2.2 Z hZ
  refine ⟨a+x,le_trans ?_ (ha.trans (Nat.cast_le.mpr (card_le_card (inter_subset_inter_left ?_))))⟩
  · have hk' : 0 < K := by linarith
    have hs : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h.1)
    have hd' : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hd)
    have hc : K * (X.card * (S.card:ℝ)) ≤ K^4 * D.card := calc
      _ ≤ K * (4*K^2 * D.card) := mul_le_mul_of_nonneg_left hcost hk'.le
      _ = 4 * (K^3 * D.card) := by ring
      _ ≤ K * (K^3 * D.card) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by ring
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (X.card * (Z.card:ℝ)) * C.card * (K*S.card) := by gcongr
      _ = (Z.card:ℝ) * C.card * (K * (X.card * (S.card:ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨t,(mem_filter.mp ht').1,add_assoc _ _ _⟩

theorem abGrow {n : ℕ} (B C S : Finset (AbG n)) (K : ℝ) (hk : 4 ≤ K) (hb : B.Nonempty)
    (h : AbRich B C S K) :
    ∃ D : Finset (AbG n), AbRich B C D (K^4) ∧
      (S.card:ℝ)^2 ≤ K^4 * (((S ×ˢ S).filter (fun p => p.1-p.2 ∈ D)).card:ℝ) := by
  have hk' : 0 < K := by linarith
  let P := fun d => (B.card:ℝ) ≤ 2*K^2 * abPop B d
  have hp : 2 * (S.card:ℝ)^2 ≤
      4*K^2 * (((S ×ˢ S).filter (fun p => P (p.1-p.2))).card:ℝ) := by
    unfold P
    linarith only [agPairs B S K hk' hb h.2.1]
  obtain ⟨D,X,hsub,hD,hcost,hcount⟩ := agChoose S P (4*K^2) (by positivity) hp
  have hd : D.Nonempty := by
    by_contra! he
    rw [he] at hcount
    have hs : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h.1)
    exact (sq_pos_of_pos hs).not_ge (by simpa using hcount)
  have hk4 : 4*K^2 ≤ K^4 := by
    rw [show K^4 = K^2*K^2 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  refine ⟨D,⟨hd,?_,agPass B C S D X K hk h hd hsub hcost⟩,
    hcount.trans (mul_le_mul_of_nonneg_right hk4 (by positivity))⟩
  intro d hd'
  have h2 : 2*K^2 ≤ K^4 := by linarith [sq_nonneg K]
  exact (hD d hd').trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))

noncomputable def bsBad {F : Type} (W : Finset F) (bad : F → F → Prop) : ℝ :=
  ∑ i ∈ W, ((W.filter (bad i)).card : ℝ)

theorem bsMissing {F : Type} [DecidableEq F] (A Y : Finset F) (W : F → Finset F)
    (hw : ∀ x ∈ A, W x ⊆ Y) (bad : F → F → Prop) (L : ℝ) (hl : 0 < L)
    (hbad : ∀ i j, bad i j →
      ((A.filter (fun x => i ∈ W x ∧ j ∈ W x)).card : ℝ) < L) :
    ∑ x ∈ A, bsBad (W x) bad ≤ Y.card * ((Y.card:ℝ) * L) := by
  let f (x i j : F) : ℝ := if i ∈ W x ∧ j ∈ W x ∧ bad i j then 1 else 0
  have rew (x : F) (hx : x ∈ A) : bsBad (W x) bad = ∑ i ∈ Y, ∑ j ∈ Y, f x i j := by
    rw [← Finset.sum_subset (hw x hx) (by intro i _ hi; simp [f, hi])]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_subset (hw x hx) (by intro j _ hj; simp [f, hj]), ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [f, hi, hj]
  have each (i j : F) : ∑ x ∈ A, f x i j ≤ L := by
    by_cases hij : bad i j
    · simpa only [f, hij, and_true, Finset.sum_boole] using
        (show (∑ x ∈ A, if i ∈ W x ∧ j ∈ W x then (1:ℝ) else 0) ≤ L by
          rw [Finset.sum_boole]; exact (hbad i j hij).le)
    · simp [f, hij, hl.le]
  rw [Finset.sum_congr rfl rew, Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun j _ => each i j

theorem bsPick {F : Type} (A : Finset F) (W : F → Finset F) (bad : F → F → Prop)
    (S ρ : ℝ) (hs : 0 < S) (hr : 0 < ρ) (ha : (A.card:ℝ) ≤ S)
    (he : ρ*S^2/2 ≤ ∑ x ∈ A, ((W x).card : ℝ))
    (hl : ∑ x ∈ A, bsBad (W x) bad ≤ ρ^2*S^3/512) :
    ∃ x ∈ A, ρ*S/4 ≤ ((W x).card : ℝ) ∧
      64 * bsBad (W x) bad ≤ ((W x).card : ℝ)^2 := by
  let a (x : F) := ((W x).card : ℝ)
  have hquad : ρ^2*S^3/4 ≤ ∑ x ∈ A, (a x)^2 := by
    have h : ∑ x ∈ A, (ρ*S*a x - (ρ*S/2)^2) ≤ ∑ x ∈ A, (a x)^2 := by
      apply Finset.sum_le_sum
      intro x _
      linarith only [sq_nonneg (a x - ρ*S/2)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
    apply le_trans _ h
    change ρ*S^2/2 ≤ ∑ x ∈ A, a x at he
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ ρ*S by positivity),
      mul_le_mul_of_nonneg_right ha (sq_nonneg (ρ*S/2))]
  have hex : ∃ x ∈ A, (ρ*S/4)^2 ≤ a x^2 - 64 * bsBad (W x) bad := by
    by_contra! hh
    have hsum : ∑ x ∈ A, (a x^2 - 64 * bsBad (W x) bad) ≤ ∑ _x ∈ A, (ρ*S/4)^2 :=
      Finset.sum_le_sum fun x hx => (hh x hx).le
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
    linarith only [hsum, hquad, hl, mul_le_mul_of_nonneg_right ha (sq_nonneg (ρ*S/4)),
      show 0 < ρ^2*S^3 by positivity]
  obtain ⟨x, hx, hh⟩ := hex
  have hbad : 0 ≤ bsBad (W x) bad := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  exact ⟨x, hx, (sq_le_sq₀ (by positivity) (Nat.cast_nonneg _)).mp
    (hh.trans (sub_le_self _ (by positivity))), by change _ ≤ (a x)^2; linarith only [hh, sq_nonneg (ρ*S/4)]⟩

theorem bsPrune {F : Type} [DecidableEq F] (W : Finset F) (bad : F → F → Prop)
    (hw : 0 < (W.card:ℝ)) (hb : 64 * bsBad W bad ≤ (W.card:ℝ)^2) :
    ∃ V ⊆ W, (W.card:ℝ)/2 ≤ V.card ∧ ∀ i ∈ V, ∀ j ∈ V,
      (W.card:ℝ)/2 ≤ ((W.filter (fun w => ¬ bad i w ∧ ¬ bad j w)).card : ℝ) := by
  let D (i : F) := W.filter (bad i)
  let V := W.filter (fun i => ((D i).card:ℝ) ≤ (W.card:ℝ)/4)
  have hsub : V ⊆ W := Finset.filter_subset _ _
  have hsmall : ((W \ V).card:ℝ) * (W.card/4:ℝ) ≤ bsBad W bad := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    calc
      _ ≤ ∑ i ∈ W \ V, ((D i).card:ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hiw, hiv⟩ := Finset.mem_sdiff.mp hi
        exact le_of_not_ge fun h => hiv (Finset.mem_filter.mpr ⟨hiw, h⟩)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun _ _ _ => Nat.cast_nonneg _)
  have hcard : ((W \ V).card:ℝ) + V.card = W.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  have hV : (W.card:ℝ)/2 ≤ V.card := by
    apply le_of_mul_le_mul_right _ hw
    linarith only [hsmall, hb, congrArg (fun r : ℝ => r * W.card) hcard, sq_nonneg (W.card:ℝ)]
  refine ⟨V, hsub, hV, ?_⟩
  intro i hi j hj
  let U := W.filter (fun w => ¬ bad i w ∧ ¬ bad j w)
  have hall : W ⊆ U ∪ (D i ∪ D j) := by
    intro w hw'
    by_cases h₁ : bad i w
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw', h₁⟩))
    by_cases h₂ : bad j w
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw', h₂⟩))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw', h₁, h₂⟩)
  have hle : (W.card:ℝ) ≤ U.card + ((D i).card:ℝ) + (D j).card := by
    rw [add_assoc]
    exact_mod_cast (Finset.card_le_card hall).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) U.card))
  change (W.card:ℝ)/2 ≤ U.card
  have hdeg (i : F) (hi : i ∈ V) : ((D i).card:ℝ) ≤ (W.card:ℝ)/4 :=
    (Finset.mem_filter.mp hi).2
  linarith only [hle, hdeg i hi, hdeg j hj]

theorem bsFibers {α F : Type} [DecidableEq F]
    (P : Finset α) (f : α → F) (D : Finset F) (L : ℝ)
    (h : ∀ d ∈ D, L ≤ ((P.filter (fun p => f p = d)).card : ℝ)) :
    (D.card:ℝ) * L ≤ (P.card:ℝ) := by
  have hc := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter] at hc
  exact hc.trans (by exact_mod_cast Finset.card_filter_le _ _)

theorem bsPopular {F : Type} [AddCommGroup F] [DecidableEq F] (S D : Finset F)
    (W : F → Finset F) (L : ℝ) (hl : 0 < L) (hw : ∀ x, ∀ i ∈ W x, x-i ∈ D) :
    ∃ E : Finset F, (E.card:ℝ) * L ≤ (D.card:ℝ)^2 ∧ ∀ i j,
      L ≤ ((S.filter (fun x => i ∈ W x ∧ j ∈ W x)).card:ℝ) → i-j ∈ E := by
  let P := D ×ˢ D
  let f (p : F × F) := p.1 - p.2
  let E := (P.image f).filter (fun d => L ≤ ((P.filter (fun p => f p = d)).card:ℝ))
  refine ⟨E, ?_, ?_⟩
  · apply (bsFibers P f E L (fun _ hd => (mem_filter.mp hd).2)).trans_eq
    simp [P, sq]
  intro i j h
  let ψ (x : F) := (x-j,x-i)
  have inj : Function.Injective ψ := fun _ _ he => sub_left_inj.mp (congrArg Prod.fst he)
  have hc : L ≤ ((P.filter (fun p => f p = i-j)).card:ℝ) := by
    apply h.trans
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn ψ ?_ inj.injOn
    intro x hx
    obtain ⟨_,hi,hj⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hw x j hj,hw x i hi⟩,?_⟩
    dsimp only [f,ψ]
    abel
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp (hl.trans_le hc))
  exact mem_filter.mpr ⟨mem_image.mpr ⟨p,mem_filter.mp hp⟩,hc⟩

theorem bsDiffCount {F : Type} [AddCommGroup F] [DecidableEq F] (V W D : Finset F)
    (bad : F → F → Prop) (hgood : ∀ i j, ¬ bad i j → i-j ∈ D)
    (hcommon : ∀ i ∈ V, ∀ j ∈ V,
      (W.card:ℝ)/2 ≤ ((W.filter (fun w => ¬ bad i w ∧ ¬ bad j w)).card : ℝ)) :
    ((V-V).card:ℝ) * (W.card/2:ℝ) ≤ (D.card:ℝ)^2 := by
  let f (p : F × F) := p.1 - p.2
  apply le_trans _ (show (((D ×ˢ D).card:ℝ)) ≤ (D.card:ℝ)^2 by simp [sq])
  apply bsFibers _ f
  intro d hd
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_sub.mp hd
  let ψ (w : F) := (i-w,j-w)
  have inj : Function.Injective ψ := fun _ _ h => sub_right_inj.mp (congrArg Prod.fst h)
  apply (hcommon i hi j hj).trans
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn ψ ?_ inj.injOn
  intro w hw
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hgood i w h₁,hgood j w h₂⟩,?_⟩
  dsimp only [f, ψ]
  abel

theorem bsScale (R S A D W V X : ℝ) (hr : 4 ≤ R) (hs : 0 < S)
    (ha : A ≤ R*S) (ha0 : 0 ≤ A) (hd : D*((1/R^4)^2*S/512) ≤ A^2) (hd0 : 0 ≤ D)
    (hw : 1/R^4*S/4 ≤ W) (hv : W/2 ≤ V) (hx : X * (W/2) ≤ D^2) :
    S ≤ R^8*V ∧ X ≤ R^50*V := by
  have hr1 : 1 ≤ R := by linarith only [hr]
  have hr0 : 0 < R := by linarith only [hr]
  have hw0 : 0 < W := lt_of_lt_of_le (by positivity) hw
  have hv0 := (half_pos hw0).trans_le hv
  have hD : D ≤ 512*R^10*S := by
    apply le_of_mul_le_mul_right _ (show 0 < (1/R^4)^2*S/512 by positivity)
    apply (hd.trans (pow_le_pow_left₀ ha0 ha 2)).trans_eq
    field_simp
  have hW : S ≤ 4*R^4*W := by
    field_simp at hw
    linarith only [hw]
  have hV : S ≤ 8*R^4*V := by
    linarith only [hW,mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ R^4)]
  constructor
  · have hc : 8 ≤ R^4 := (by norm_num : (8:ℝ) ≤ 4^4).trans (pow_le_pow_left₀ (by norm_num) hr 4)
    exact hV.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ R^4)) hv0.le).trans_eq (by ring))
  have hc : (4:ℝ)^12 ≤ R^22 := (pow_le_pow_left₀ (by norm_num) hr 12).trans
    (pow_le_pow_right₀ hr1 (by decide))
  apply le_of_mul_le_mul_right _ (half_pos hw0)
  calc
    _ ≤ (512*R^10*S)^2 := hx.trans (pow_le_pow_left₀ hd0 hD 2)
    _ = (512^2 * R^20) * (S*S) := by ring
    _ ≤ (512^2 * R^20) * ((4*R^4*W)*(8*R^4*V)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hW hV hs.le (by positivity)) (by positivity)
    _ = 4^12 * (R^28 * V * (W/2)) := by ring
    _ ≤ R^22 * (R^28 * V * (W/2)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

theorem abBSG {n : ℕ} (S D : Finset (AbG n)) (R : ℝ) (hr : 4 ≤ R) (hs : S.Nonempty)
    (hd : (D.card:ℝ) ≤ R * S.card)
    (he : (S.card:ℝ)^2 ≤ R^4 * (((S ×ˢ S).filter (fun p => p.1-p.2 ∈ D)).card:ℝ)) :
    ∃ V ⊆ S, (S.card:ℝ) ≤ R^8*V.card ∧ ((V-V).card:ℝ) ≤ R^50*V.card := by
  let ρ : ℝ := 1/R^4
  let L := ρ^2*(S.card:ℝ)/512
  let W (x : AbG n) := S.filter (fun i => x-i ∈ D)
  let bad (i j : AbG n) := ((S.filter (fun x => i ∈ W x ∧ j ∈ W x)).card:ℝ) < L
  have hr0 : 0 < R := by linarith only [hr]
  have hs0 : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hp : 0 < ρ := by unfold ρ; positivity
  have hl : 0 < L := by unfold L; positivity
  have hw (x : AbG n) (_ : x ∈ S) : W x ⊆ S := filter_subset _ _
  have hsum : ρ*(S.card:ℝ)^2/2 ≤ ∑ x ∈ S, ((W x).card:ℝ) := by
    have ht : ρ*(S.card:ℝ)^2 ≤ (((S ×ˢ S).filter (fun p => p.1-p.2 ∈ D)).card:ℝ) := by
      unfold ρ
      rw [one_div,inv_mul_le_iff₀ (by positivity)]
      exact he
    apply (half_le_self (by positivity : 0 ≤ ρ*(S.card:ℝ)^2)).trans
    apply ht.trans_eq
    simp only [W,card_filter,sum_product,Nat.cast_sum]
  have hbad : ∑ x ∈ S, bsBad (W x) bad ≤ ρ^2*(S.card:ℝ)^3/512 := by
    apply (bsMissing S S W hw bad L hl (fun _ _ h => h)).trans_eq
    unfold L
    ring
  obtain ⟨x,hx,hW,hh⟩ := bsPick S W bad S.card ρ hs0 hp le_rfl hsum hbad
  have hw0 : 0 < ((W x).card:ℝ) := lt_of_lt_of_le (by positivity) hW
  obtain ⟨V,hV,hv,hcommon⟩ := bsPrune (W x) bad hw0 hh
  obtain ⟨E,hE,hgood⟩ := bsPopular S D W L hl (fun _ _ hi => (mem_filter.mp hi).2)
  have hdif := bsDiffCount V (W x) E bad (fun i j hij => hgood i j (le_of_not_gt hij)) hcommon
  exact ⟨V,hV.trans (hw x hx),bsScale _ _ _ _ _ _ _ hr hs0 hd (Nat.cast_nonneg _)
    hE (Nat.cast_nonneg _) hW hv hdif⟩

theorem avPack {n : ℕ} (G V : Finset (AbG n)) (D : AbG n → Finset (AbG n))
    (hv : V.Nonempty) (hd : ∀ b, ∀ z ∈ D b, ∃ v ∈ V, b - v = z) :
    ∃ X ⊆ G, (X : Set (AbG n)).PairwiseDisjoint D ∧ G ⊆ X+(V-V) := by
  let Q := G.powerset.filter fun (X : Finset (AbG n)) => (X : Set (AbG n)).PairwiseDisjoint D
  have hQ : Q.Nonempty := ⟨∅, by simp [Q]⟩
  obtain ⟨X, hX, hmax⟩ := Q.exists_max_image card hQ
  obtain ⟨hx, hdis⟩ := mem_filter.mp hX
  have hsub := mem_powerset.mp hx
  refine ⟨X, hsub, hdis, ?_⟩
  intro b hb
  by_contra h
  have hn : b ∉ X := by
    intro hbx
    obtain ⟨v, hv'⟩ := hv
    exact h (mem_add.mpr ⟨b,hbx,v-v,mem_sub.mpr ⟨v,hv',v,hv',rfl⟩,by simp⟩)
  have hin : insert b X ∈ Q := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hb hsub), ?_⟩
    rw [coe_insert]
    refine hdis.insert fun x hx' _ => disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨v,hv',he⟩ := hd b z hz
    obtain ⟨w,hw,he'⟩ := hd x z hz'
    apply h
    refine mem_add.mpr ⟨x,hx',v-w,mem_sub.mpr ⟨v,hv',w,hw,rfl⟩,?_⟩
    calc
      x + (v-w) = (x-w)+v := by abel
      _ = b := by rw [he', ← he, sub_add_cancel]
  have hcard := hmax _ hin
  rw [card_insert_of_notMem hn] at hcard
  omega

theorem abCov {n : ℕ} (B V : Finset (AbG n)) (R : ℝ) (hr : 1 ≤ R) (_hb : B.Nonempty) (hv : V.Nonempty)
    (hp : ∀ v ∈ V, (B.card:ℝ) ≤ R * abPop B v) :
    ∃ X : Finset (AbG n), (X.card:ℝ) * V.card ≤ 2*R*B.card ∧
      (B.card:ℝ) ≤ 2*R*((B ∩ (X+(V-V))).card:ℝ) := by
  let D (b : AbG n) := (V.filter (fun v => b-v ∈ B)).image (fun v => b-v)
  have hd (b : AbG n) : (D b).card = (V.filter (fun v => b-v ∈ B)).card := by
    exact card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h)
  have hsub (b : AbG n) : D b ⊆ B := by
    intro z hz
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hv').2
  have hv' : 0 < (V.card:ℝ) := by exact_mod_cast hv.card_pos
  have hr' : 0 < R := by linarith only [hr]
  let P (b : AbG n) := (V.card:ℝ) ≤ 2*R*(D b).card
  let G := B.filter P
  have mass : (B.card:ℝ) * V.card ≤ R * ∑ b ∈ B, ((D b).card:ℝ) := calc
    _ = ∑ _ ∈ V, (B.card:ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ V, R * abPop B v := sum_le_sum hp
    _ = _ := by
      rw [← mul_sum]
      simp_rw [hd, abPop, ← sum_boole]
      rw [sum_comm]
  have upper : 2*R*(∑ b ∈ B, ((D b).card : ℝ)) ≤
      (B.card:ℝ)*V.card + G.card*(2*R*V.card) := calc
    _ ≤ ∑ b ∈ B, ((V.card:ℝ) + if P b then 2*R*V.card else 0) := by
      rw [mul_sum]
      refine sum_le_sum fun b _ => ?_
      by_cases h : P b
      · rw [ite_eq_left h]
        have hle : (D b).card ≤ V.card := (hd b).trans_le (card_filter_le _ _)
        exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (by positivity)).trans
          (le_add_of_nonneg_left hv'.le)
      · rw [ite_eq_right h, add_zero]
        exact le_of_not_ge h
    _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hg : (B.card:ℝ) ≤ 2*R*G.card := by
    apply le_of_mul_le_mul_right _ hv'
    linarith only [mass, upper]
  obtain ⟨X,hX,hdis,hcov⟩ := avPack G V D hv (by
    intro b z hz
    obtain ⟨v,hv'',he⟩ := mem_image.mp hz
    exact ⟨v, (mem_filter.mp hv'').1, he⟩)
  refine ⟨X, ?_, hg.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_card (subset_inter (filter_subset _ _) hcov))) (by positivity))⟩
  have hun : X.biUnion D ⊆ B := by
    intro z hz
    obtain ⟨b,_,hz'⟩ := mem_biUnion.mp hz
    exact hsub b hz'
  calc
    _ = ∑ _ ∈ X, (V.card:ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ X, 2*R*(D b).card := sum_le_sum fun b h => (mem_filter.mp (hX h)).2
    _ = 2*R*((X.biUnion D).card:ℝ) := by rw [← mul_sum, card_biUnion hdis, Nat.cast_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hun)) (by positivity)

def AbOut {n : ℕ} (B C : Finset (AbG n)) (P : ℝ) : Prop :=
  ∃ K X : Finset (AbG n), ∃ x : AbG n,
    ((K-K).card:ℝ) ≤ P*K.card ∧
    (X.card:ℝ)*C.card ≤ P*B.card ∧
    (B.card:ℝ) ≤ P*((B ∩ (X+K)).card:ℝ) ∧
    (C.card:ℝ) ≤ P*((C ∩ translateSet x K).card:ℝ) ∧
    (C.card:ℝ) ≤ P*K.card

theorem abOutMono {n : ℕ} {B C : Finset (AbG n)} {P Q : ℝ}
    (h : AbOut B C P) (hp : P ≤ Q) : AbOut B C Q := by
  obtain ⟨K,X,x,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨K,X,x,h₁.trans (by gcongr),h₂.trans (by gcongr),h₃.trans (by gcongr),
    h₄.trans (by gcongr),h₅.trans (by gcongr)⟩

theorem abClose {n : ℕ} (B C V : Finset (AbG n)) (R : ℝ) (hr : 1 ≤ R)
    (hb : B.Nonempty) (hv : V.Nonempty)
    (hp : ∀ v ∈ V, (B.card:ℝ) ≤ R * abPop B v)
    (ha : AbDense C V (C.card/R^9))
    (hd : ((V-V).card:ℝ) ≤ R^50 * V.card) :
    AbOut B C (2 * R^200) := by
  obtain ⟨X,hX,hb'⟩ := abCov B V R hr hb hv hp
  obtain ⟨x,hx⟩ := ha
  obtain ⟨a,ha⟩ := (show V.Nonempty from hv)
  have hpos : 0 < R := by linarith
  have pv : 0 < (V.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hv)
  have hvv : (V.card:ℝ) ≤ (V-V).card := Nat.cast_le.mpr (card_le_card_sub_right hv)
  have hci : (C.card:ℝ) ≤ R^9 * ((C ∩ translateSet x V).card:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < R^9)).mp hx
  have hcv : (C.card:ℝ) ≤ R^9 * V.card :=
    hci.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((card_le_card inter_subset_right).trans card_image_le)) (by positivity))
  have h9 : R^9 ≤ 2*R^200 := (pow_le_pow_right₀ hr (by decide : 9 ≤ 200)).trans
    (by linarith [show 0 ≤ R^200 by positivity])
  refine ⟨V-V,X,x+a,?_,?_,hb'.trans ?_,hci.trans ?_,hcv.trans (mul_le_mul h9 hvv (by positivity) (by positivity))⟩
  · have sub : (V-V)-(V-V) ⊆ (2:ℕ) • V - (2:ℕ) • V := by
      rw [two_nsmul]
      intro u hu
      obtain ⟨s,hs,t,ht,rfl⟩ := mem_sub.mp hu
      obtain ⟨b,hb,c,hc,rfl⟩ := mem_sub.mp hs
      obtain ⟨d,hd,e,he,rfl⟩ := mem_sub.mp ht
      exact mem_sub.mpr ⟨b+e,add_mem_add hb he,c+d,add_mem_add hc hd,by abel⟩
    have hdiv : ((V-V).card:ℝ)/V.card ≤ R^50 := (div_le_iff₀ pv).mpr hd
    have eq : (R^50)^((2:ℕ)+2) = R^200 := by rw [← pow_mul]
    have hpl := NNRat.cast_mono (K := ℝ)
      (Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hv V 2 2)
    simp only [NNRat.cast_natCast, NNRat.cast_mul, NNRat.cast_div, NNRat.cast_pow] at hpl
    calc
      _ ≤ _ := (Nat.cast_le.mpr (card_le_card sub)).trans hpl
      _ ≤ (R^50)^((2:ℕ)+2) * ((V-V).card:ℝ) := by gcongr
      _ ≤ _ := by rw [eq]; linarith [show 0 ≤ R^200 * ((V-V).card:ℝ) by positivity]
  · calc
      _ ≤ X.card*(R^9 * V.card) := by gcongr
      _ = R^9*(X.card*V.card:ℝ) := by ring
      _ ≤ R^9*(2*R*B.card) := by gcongr
      _ = 2*R^10*B.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr (by decide : 10 ≤ 200)) (by norm_num)) (by positivity)
  · gcongr
    exact le_self_pow₀ hr (by decide)
  · apply mul_le_mul h9 _ (by positivity) (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro b h
    obtain ⟨h₁,h₂⟩ := mem_inter.mp h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h₂
    exact mem_inter.mpr ⟨h₁,mem_image.mpr ⟨v-a,sub_mem_sub hv ha,by abel⟩⟩

theorem abSum {n : ℕ} (B C : Finset (AbG n)) :
    (crossQuadruples B C:ℝ) ≤ ∑ y ∈ C, ∑ x ∈ C, abPop B (x-y) := by
  let A := ((C ×ˢ C) ×ˢ B).filter (fun p => p.2 - (p.1.2-p.1.1) ∈ B)
  have ha : (crossQuadruples B C:ℝ) ≤ A.card := by
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun p => ((p.1.2,p.2.2),p.1.1))
    · rintro ⟨⟨b,y⟩,⟨d,x⟩⟩ hp
      obtain ⟨h,hp'⟩ := mem_filter.mp hp
      obtain ⟨h₁,h₂⟩ := mem_product.mp h
      have he : b-(x-y) = d := by
        change b+y=d+x at hp'
        rw [show b-(x-y) = b+y-x by abel,hp',add_sub_cancel_right]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
        ⟨(mem_product.mp h₁).2,(mem_product.mp h₂).2⟩,(mem_product.mp h₁).1⟩,he.symm ▸ (mem_product.mp h₂).1⟩
    · rintro ⟨⟨b,y⟩,⟨d,x⟩⟩ hp ⟨⟨b',y'⟩,⟨d',x'⟩⟩ hp' e
      simp only [Prod.mk.injEq] at e
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
      have h : d = d' := add_right_cancel ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hp').2)
      rw [h]
  refine ha.trans_eq ?_
  simp only [A,abPop,card_filter,sum_product,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem abExact {n : ℕ} (B C : Finset (AbG n)) (hb : B.Nonempty) (hc : C.Nonempty)
    (e : (B.card:ℝ)*C.card^2 ≤ (crossQuadruples B C:ℝ)) :
    AbOut B C 2 := by
  let V := univ.filter fun s : AbG n => ∀ b ∈ B, b-s ∈ B
  have memV (s : AbG n) : s ∈ V ↔ ∀ b ∈ B, b-s ∈ B := by simp [V]
  have sub : V - V ⊆ V := by
    intro z hz
    obtain ⟨s,hs,t,ht,rfl⟩ := mem_sub.mp hz
    have ht' : B.image (fun b => b-t) = B := by
      apply eq_of_subset_of_card_le
      · exact image_subset_iff.mpr ((memV t).mp ht)
      · rw [card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)]
    refine (memV _).mpr ?_
    intro b hb'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (ht'.symm ▸ hb' : b ∈ B.image (fun b => b-t))
    rw [show a-t-(s-t) = a-s by abel]
    exact (memV s).mp hs a ha
  have hdiff (x y : AbG n) (hx : x ∈ C) (hy : y ∈ C) : x-y ∈ V := by
    have hle (s : AbG n) : abPop B s ≤ (B.card:ℝ) :=
      Nat.cast_le.mpr (card_filter_le _ _)
    have h : (B.card:ℝ) ≤ abPop B (x-y) := by
      by_contra! h
      apply (e.trans (abSum B C)).not_gt
      calc
        _ < ∑ _ ∈ C, ∑ _ ∈ C, (B.card:ℝ) := by
          refine sum_lt_sum (fun _ _ => sum_le_sum fun _ _ => hle _) ?_
          exact ⟨y, hy, sum_lt_sum (fun _ _ => hle _) ⟨x,hx,h⟩⟩
        _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
    have heq : B.filter (fun b => b-(x-y) ∈ B) = B :=
      eq_of_subset_of_card_le (filter_subset _ _) (Nat.cast_le (α := ℝ) |>.mp h)
    refine (memV _).mpr fun b hbx => ?_
    exact (mem_filter.mp (heq.symm ▸ hbx : b ∈ B.filter (fun b => b-(x-y) ∈ B))).2
  have hv : V.Nonempty := ⟨0, (memV _).mpr (by simp)⟩
  have hp (s : AbG n) (hs : s ∈ V) : (B.card:ℝ) ≤ 1 * abPop B s := by
    have h : B.filter (fun b => b-s ∈ B) = B := filter_true_of_mem ((memV s).mp hs)
    simp [abPop, h]
  have ha : AbDense C V (C.card/(1:ℝ)^9) := by
    obtain ⟨y,hy⟩ := hc
    have cov : C ⊆ translateSet y V := by
      intro x hx
      exact mem_image.mpr ⟨x-y, hdiff x y hx hy, by abel⟩
    exact ⟨y, by rw [inter_eq_left.mpr cov, one_pow, div_one]⟩
  have hd : ((V-V).card:ℝ) ≤ (1:ℝ)^50 * V.card := by
    rw [one_pow, one_mul]
    exact Nat.cast_le.mpr (card_le_card sub)
  simpa only [one_pow, mul_one] using abClose B C V 1 le_rfl hb hv hp ha hd

theorem abStart {n : ℕ} (B C : Finset (AbG n)) (K : ℝ) (hk : 4 ≤ K)
    (hb : B.Nonempty) (hc : C.Nonempty)
    (he : 2 * B.card * (C.card:ℝ)^2 ≤ K*(crossQuadruples B C:ℝ)) :
    ∃ S : Finset (AbG n), (C.card:ℝ) ≤ K*S.card ∧ AbRich B C S K := by
  have hc' : 0 < (C.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hc)
  have hb' : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hb)
  have pk : 0 < K := by linarith
  obtain ⟨y,hy,hmax⟩ := exists_max_image C (fun y => ∑ x ∈ C, abPop B (x-y)) hc
  have low : 2*B.card*(C.card:ℝ) ≤ K * ∑ x ∈ C, abPop B (x-y) := by
    apply le_of_mul_le_mul_right _ hc'
    rw [mul_assoc _ (C.card:ℝ),← sq]
    refine he.trans (mul_le_mul_of_nonneg_left (abSum B C) pk.le |>.trans ?_)
    rw [mul_right_comm K, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ pk.le
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s:=C) (f:=fun z => ∑ x ∈ C, abPop B (x-z))
        (g:=fun _ => ∑ x ∈ C, abPop B (x-y)) hmax)
  let T := C.filter fun x => (B.card:ℝ) ≤ K*abPop B (x-y)
  have hi : (C.card:ℝ) ≤ K*T.card := by
    have e : K * ∑ x ∈ C, abPop B (x-y) ≤
        ∑ x ∈ C, ((B.card:ℝ) + if (B.card:ℝ) ≤ K*abPop B (x-y) then K*B.card else 0) := by
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      split
      · have h : abPop B (x-y) ≤ B.card := Nat.cast_le.mpr (card_filter_le _ _)
        linarith [mul_le_mul_of_nonneg_left h pk.le]
      · linarith
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul] at e
    change _ ≤ _+(T.card:ℝ)*(K*B.card) at e
    apply le_of_mul_le_mul_right _ hb'
    linarith only [low,e]
  let S := T.image fun x => x-y
  have hs : S.card = T.card := card_image_of_injective _ sub_left_injective
  rw [← hs] at hi
  have hsp : 0 < (S.card:ℝ) := pos_of_mul_pos_right (hc'.trans_le hi) pk.le
  refine ⟨S,hi,card_pos.mp (Nat.cast_pos.mp hsp),?_,?_⟩
  · intro s hs'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs'
    exact (mem_filter.mp hx).2
  · intro V hV
    refine ⟨y,?_⟩
    have hsub : translateSet y V ⊆ C := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp (hV hz)
      rw [add_comm,sub_add_cancel]
      exact (mem_filter.mp hw).1
    rw [inter_eq_right.mpr hsub,translateSet,card_image_of_injective _ (add_right_injective _)]
    exact (div_le_iff₀ (by positivity : 0 < K*S.card)).mpr (mul_le_mul_of_nonneg_left hi (by positivity))

theorem abRun {n : ℕ} (B C : Finset (AbG n)) (R : ℝ) (hb : B.Nonempty)
    (hc : C.Nonempty) (hr : 4 ≤ R) (t : ℕ) (S : Finset (AbG n)) (K : ℝ)
    (hk : 4 ≤ K) (h : AbRich B C S K) (hK : K^(4^t:ℕ) ≤ R)
    (hi : R*(B.card:ℝ) < R^t * S.card) :
    AbOut B C (2 * R^200) := by
  induction t generalizing S K with
  | zero =>
    simp only [pow_zero,pow_one,one_mul] at hK hi
    exact False.elim (hi.not_ge ((abSize B C S K hk hb h).trans
      (mul_le_mul_of_nonneg_right hK (by positivity))))
  | succ t ih =>
    have pk : 0 < K := by linarith
    have pr : 0 < R := by linarith
    have ps : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h.1)
    have hkr : K ≤ R := (le_self_pow₀ (by linarith : 1 ≤ K) (by positivity : (4:ℕ)^(t+1) ≠ 0)).trans hK
    obtain ⟨D,hD,he⟩ := abGrow B C S K hk hb h
    by_cases hd : (D.card:ℝ) ≤ R*S.card
    · obtain ⟨V,hv,hl,hdiff⟩ := abBSG S D R hr h.1 hd (he.trans (by gcongr))
      have pv : 0 < (V.card:ℝ) := pos_of_mul_pos_right (ps.trans_le hl) (by positivity)
      refine abClose B C V R (by linarith) hb (card_pos.mp (Nat.cast_pos.mp pv)) ?_ ?_ hdiff
      · intro v hV
        exact (h.2.1 v (hv hV)).trans (mul_le_mul_of_nonneg_right hkr (by unfold abPop; positivity))
      obtain ⟨x,hx⟩ := h.2.2 V hv
      refine ⟨x,le_trans ?_ hx⟩
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ ≤ (C.card:ℝ)*(R*(R^8*V.card)) := by gcongr
        _ = _ := by ring
    · refine ih D (K^4) (le_trans hk (le_self_pow₀ (by linarith) (by decide))) hD ?_ ?_
      · rwa [← pow_mul,← pow_succ']
      · rw [pow_succ,mul_assoc] at hi
        exact hi.trans_le (mul_le_mul_of_nonneg_left (le_of_not_ge hd) (by positivity))

theorem abApply {n : ℕ} (B C : Finset (AbG n)) (L η u : ℝ) (hn : 1 ≤ n)
    (hu : 0 ≤ u) (he : 0 < η) (hf : AbFits L η u) (hb : B.Nonempty) (hc : C.Nonempty)
    (hQ : (n:ℝ)^(-η) * B.card * (C.card:ℝ)^2 ≤ (crossQuadruples B C:ℝ))
    (hL : (B.card:ℝ)/C.card ≤ L * (n:ℝ)^10) :
    AbOut B C (2 * ((n:ℝ)^u)^200) := by
  let R := (n:ℝ)^u
  let K := 4 * (n:ℝ)^η
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pn : 0 < (n:ℝ) := by linarith
  have hr : 1 ≤ R := Real.one_le_rpow hn' hu
  have hk : 4 ≤ K := le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hn' he.le)
  have hpc : 0 < (C.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hc)
  rcases hf n hn with hs|⟨t,hk',ht⟩
  · exact abOutMono (abExact B C hb hc (abRound B C η hn hQ hs))
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hr))
  have hkr : K ≤ R := (le_self_pow₀ (by linarith : 1 ≤ K) (by positivity : (4:ℕ)^t ≠ 0)).trans hk'
  obtain ⟨S,hsc,h⟩ := abStart B C K hk hb hc (by
    rw [Real.rpow_neg pn.le,inv_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hQ
    unfold K
    nlinarith only [hQ,show 0 ≤ (B.card:ℝ) * (C.card:ℝ)^2 by positivity])
  refine abRun B C R hb hc (hk.trans hkr) t S K hk h hk' ?_
  have hC : (C.card:ℝ) ≤ R*S.card := hsc.trans (mul_le_mul_of_nonneg_right hkr (by positivity))
  have hL' := (div_le_iff₀ hpc).mp hL
  have hL0 : 0 ≤ L * (n:ℝ)^10 := le_trans (by positivity) hL
  have ps : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h.1)
  calc
    _ ≤ R * (L*(n:ℝ)^10 * (R*S.card)) := mul_le_mul_of_nonneg_left
      (hL'.trans (mul_le_mul_of_nonneg_left hC hL0)) (by linarith)
    _ = (R^2*L*(n:ℝ)^10)*S.card := by ring
    _ < _ := mul_lt_mul_of_pos_right ht ps

theorem abFunction (L : ℝ) (hl : 0 < L) :
    ∃ f : ℝ → ℝ, (∀ η, 0 ≤ f η) ∧ Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ η, 0 < η → AbFits L η (f η) := by
  let U (η : ℝ) := {u : ℝ | 0 ≤ u ∧ AbFits L η u}
  have aux (η : ℝ) : ∃ u : ℝ, 0 ≤ u ∧ (0 < η → AbFits L η u ∧ u < sInf (U η)+η) := by
    by_cases he : 0 < η
    · have hn : (U η).Nonempty := abCrude L η hl he
      obtain ⟨u,hu,h⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right _ he)
      exact ⟨u,hu.1,fun _ => ⟨hu.2,h⟩⟩
    · exact ⟨0,le_rfl,fun h => False.elim (he h)⟩
  choose f hf ha using aux
  refine ⟨f,hf,?_,fun η h => (ha η h).1⟩
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  have hε : 0 < ε/2 := by linarith
  filter_upwards [abTail L (ε/2) hl hε,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with η hfit hη he'
  have hle : sInf (U η) ≤ ε/2 := csInf_le ⟨0,fun _ h => h.1⟩ ⟨hε.le,hfit⟩
  change η < ε/2 at he'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hf _)]
  linarith [(ha η hη).2]

theorem abEmpty {n : ℕ} (C : Finset (AbG n)) :
    AbOut ∅ C 1 := by
  have diff : ((univ - univ : Finset (AbG n)).card:ℝ) ≤ (univ : Finset (AbG n)).card :=
    Nat.cast_le.mpr (card_le_card (subset_univ _))
  refine ⟨univ,∅,0,by rw [one_mul]; exact diff,by simp,by simp,?_,?_⟩
  · simp [translateSet]
  · rw [one_mul]; exact Nat.cast_le.mpr (card_le_card (subset_univ C))


-- [REPAIR] L316-L330: the ratio requires C nonempty. Although the frozen claim also requires B nonempty, the stronger abAllB below includes empty B, using X empty and K the ambient group there.
-- [NOTE] For nonempty B, abClose constructs K=V-V from popular translations, using the energy assumption, rather than requiring any additional bound on K.
theorem abAllB {n : ℕ} (B C : Finset (AbG n)) (L η u : ℝ) (hn : 1 ≤ n)
    (hu : 0 ≤ u) (he : 0 < η) (hf : AbFits L η u) (hc : C.Nonempty)
    (hQ : (n:ℝ)^(-η) * B.card * (C.card:ℝ)^2 ≤ (crossQuadruples B C:ℝ))
    (hL : (B.card:ℝ)/C.card ≤ L * (n:ℝ)^10) :
    AbOut B C (2 * ((n:ℝ)^u)^200) := by
  rcases B.eq_empty_or_nonempty with rfl|hb
  · refine abOutMono (abEmpty C) (one_le_mul_of_one_le_of_one_le (by norm_num) ?_)
    exact one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast hn) hu)
  exact abApply B C L η u hn hu he hf hb hc hQ hL

-- [REPAIR] L316-L335: N≥1 is implicit because N^(-η) requires a positive base. η>0 uses the positive-loss convention in the limit at zero.
-- [NOTE] For η≤0 and N≥1 the energy premise implies saturation, covered by abExact and abEmpty with loss zero.
-- [NOTE] All loss multipliers can be taken to be 200. The auxiliary exponent chosen for each fixed positive ratio constant tends to zero from the right.
theorem prove_claim_12 : claim_12 := by
  intro L hl
  obtain ⟨f,hf,ht,ha⟩ := abFunction L hl
  refine ⟨f,2,2,1/2,1/2,200,200,200,200,fun x _ => hf x,ht,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  intro n hn η he B C _ hc hQ hL
  obtain ⟨K,X,x,h₁,h₂,h₃,h₄,h₅⟩ := abAllB B C L η (f η) hn (hf _) he (ha η he) hc hQ hL
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have pc : 0 < (C.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hc)
  have a : (n:ℝ)^((200:ℝ)*f η) = ((n:ℝ)^f η)^200 := by
    rw [mul_comm,← Real.rpow_mul_natCast pn.le]
    norm_num
  have back (U V : ℝ) (h : U ≤ 2*((n:ℝ)^f η)^200*V) :
      (1/2:ℝ)*(n:ℝ)^(-(200*f η))*U ≤ V := by
    rw [Real.rpow_neg pn.le,a,← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [h]
  refine ⟨K,X,x,?_,?_,back _ _ h₃,back _ _ h₄,back _ _ h₅⟩
  · rw [a]; exact h₁
  · rw [a,← mul_div_assoc,le_div_iff₀ pc]
    exact h₂

end Sub.S11014
