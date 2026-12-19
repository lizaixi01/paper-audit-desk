import Mathlib
import Audit.A3375

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8476

open Audit.A3375

open Finset
open scoped Classical

variable {V U : RV} {H F W : RH} {e : RE} {r n : ℕ}

private def rect (U S : RV) (g : RE) :=
  (g.1 ∩ U) ×ˢ ((g.1 \ U) ∩ S)

-- Positions on opposite sides of U determine the edge of a linear family.
private lemma box_total (hm : rmult V H) (hf : F ⊆ H) (U S : RV) :
    ∑ g ∈ F, (rect U S g).card ≤ U.card * S.card := by
  have hd : Set.PairwiseDisjoint (F : Set RE) (rect U S) := by
    intro g hg f h' hne
    apply disjoint_left.mpr
    intro p h1 h2
    simp only [rect,mem_product,mem_inter,mem_sdiff] at h1 h2
    have he := card_le_one.mp (hm.2 g (hf hg) f (hf h') hne) p.1
      (mem_inter.mpr ⟨h1.1.1,h2.1.1⟩) p.2 (mem_inter.mpr ⟨h1.2.1.1,h2.2.1.1⟩)
    exact h1.2.1.2 (he ▸ h1.1.2)
  have hs : F.biUnion (rect U S) ⊆ U ×ˢ S := by
    intro p hp
    obtain ⟨g,_,hg⟩ := mem_biUnion.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp hg
    exact mem_product.mpr ⟨(mem_inter.mp hu).2,(mem_inter.mp hv).2⟩
  rw [← card_biUnion hd,← card_product]
  exact card_le_card hs

private lemma box_mass (hm : rmult V H) (hf : F ⊆ H)
    (hu : ∀ g ∈ F, (g.1 ∩ U).card = 1) :
    (∑ g ∈ F, ((g.1.card:ℝ)-1)) ≤ (U.card:ℝ)*V.card := by
  have h := box_total hm hf U V
  apply le_trans _ (show (∑ g ∈ F, ((rect U V g).card:ℝ)) ≤ (U.card:ℝ)*V.card by
    exact_mod_cast h)
  apply sum_le_sum
  intro g hg
  have hv : g.1 \ U ⊆ V := (sdiff_subset).trans (hm.1 _ (hf hg))
  have hq := card_sdiff_add_card_inter g.1 U
  rw [hu g hg] at hq
  rw [rect,card_product,hu g hg,one_mul,inter_eq_left.mpr hv,← hq]
  push_cast
  linarith

private lemma near_mass (hm : rmult V H) (he : e ∈ H) :
    (∑ g ∈ redges H e, ((g.1.card:ℝ)-1)) ≤ (e.1.card:ℝ)*V.card := by
  apply box_mass hm (filter_subset _ _)
  intro g hg
  obtain ⟨h,hn,hp⟩ := mem_filter.mp hg
  exact le_antisymm (hm.2 g h e he hn) (card_pos.mpr hp)

private lemma star_count (hm : rmult V H) (v : ℕ) (s : ℕ)
    (hs : ∀ g ∈ H, s ≤ g.1.card) :
    ((s:ℝ)-1) * ((H.filter (fun f => v ∈ f.1)).card:ℝ) ≤ V.card := by
  let F := H.filter (fun f => v ∈ f.1)
  have hf : F ⊆ H := filter_subset _ _
  have h : ∀ g ∈ F, (g.1 ∩ {v}).card = 1 := by
    intro g hg
    simp [(mem_filter.mp hg).2]
  have hb := box_mass hm hf h
  rw [card_singleton,Nat.cast_one,one_mul] at hb
  apply le_trans _ hb
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun g hg => sub_le_sub (by exact_mod_cast hs g (hf hg)) le_rfl

private noncomputable def band (H : RH) (s : ℕ) (q : ℝ) :=
  H.filter fun g => (g.1.card:ℝ) ≤ (1+q)*s

-- Charge at least s-1 to every neighbour and a further qs to an oversized one.
private lemma outside_bound {τ β q δ : ℝ} {s : ℕ}
    (hm : rmult V H) (he : e ∈ H) (hs : ∀ g ∈ H, s ≤ g.1.card)
    (hs' : 1 ≤ s) (ht : 0 < τ) (hq : 0 < q)
    (hd : (1-τ)*V.card ≤ ((redges H e).card:ℝ))
    (hb : (e.1.card:ℝ) ≤ (1+β)*s)
    (hc : (β+τ)*(s:ℝ)+1 ≤ q*δ*s) :
    ((redges H e \ band H s q).card:ℝ) ≤ δ*V.card := by
  let N := redges H e
  let W := band H s q
  have hp : (1:ℝ) ≤ s := by exact_mod_cast hs'
  have h1 : ((s:ℝ)-1)*N.card + q*s*(↑(N \ W).card:ℝ) ≤ (e.1.card:ℝ)*V.card := by
    apply le_trans _ (near_mass hm he)
    have heq : (N \ W) = N.filter fun g => g ∉ W := by ext g; simp
    rw [heq,mul_comm (_-1),mul_comm (q*_),
      ← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const,
      sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro g hg
    have hG := (mem_filter.mp hg).1
    by_cases h : g ∈ W
    · rw [ite_eq_right (not_not.mpr h),add_zero]
      exact sub_le_sub (by exact_mod_cast hs _ hG) le_rfl
    rw [ite_eq_left h]
    have h2 : (1+q)*s < (g.1.card:ℝ) :=
      lt_of_not_ge fun hn => h (mem_filter.mpr ⟨hG,hn⟩)
    linarith only [h2]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < q*s by positivity)
  have h2 := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hp)
  have h3 := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) V.card)
  have h4 := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) V.card)
  unfold N W at h1
  linarith only [h1,h2,h3,h4,mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) V.card)]

private def meetsOut (e g h : RE) := ((g.1 \ e.1) ∩ h.1).Nonempty

private lemma common_outside (hm : rmult V H) (he : e ∈ H)
    {g : RE} (hg : g ∈ redges H e) (W : RH) :
    ∃ v, redges H g ⊆ (W.filter fun h => meetsOut e g h) ∪
      (redges H g \ W) ∪ (H.filter fun f => v ∈ f.1) := by
  obtain ⟨hg,hne,v,hv⟩ := mem_filter.mp hg
  refine ⟨v,?_⟩
  intro h hh
  obtain ⟨hH,_,w,hw⟩ := mem_filter.mp hh
  obtain ⟨hwh,hwg⟩ := mem_inter.mp hw
  by_cases hw' : w ∈ e.1
  · have heq := card_le_one.mp (hm.2 g hg e he hne) w (mem_inter.mpr ⟨hwg,hw'⟩) v hv
    exact mem_union_right _ (mem_filter.mpr ⟨hH,heq ▸ hwh⟩)
  apply mem_union_left
  by_cases hW : h ∈ W
  · exact mem_union_left _ (mem_filter.mpr
      ⟨hW,w,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hwg,hw'⟩,hwh⟩⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨hh,hW⟩)

private lemma scales {τ K : ℝ} {s : ℕ} (h : rtiers rTiny [[ri r],[τ,1/K]])
    (ht1 : τ < 1) (hK : 1 ≤ K) (hs : r ≤ s) :
    let u := τ^(1/4:ℝ)
    let a := u/K
    let b := K*u^2
    let q := 3*u*K^4
    0 < τ ∧ 2 ≤ s ∧ 0 < a ∧ 0 < b ∧ 0 < q ∧
      (0+τ)*(s:ℝ)+1 ≤ b*(2*a)*s ∧ (b+τ)*(s:ℝ)+1 ≤ q*a*s ∧
      1 ≤ ((s:ℝ)-1)*a ∧ a ≤ q := by
  let u := τ^(1/4:ℝ)
  have ht := (h.1 [τ,1/K] (by simp) τ (by simp)).1
  have hp := (h.1 [ri r] (by simp) (ri r) (by simp)).1
  have hr : 0 < (r:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (show r ≠ 0 by intro he; simp [he,ri] at hp)
  have hk : 0 < K := by linarith
  have hmin := h.2
  simp [rTiny,ri] at hmin
  have hm : 1/(r:ℝ) ≤ τ^2/100000000 := by simpa using hmin.1
  have hm' : 1/(r:ℝ) ≤ (1/K)^2/100000000 := by simpa using hmin.2
  have hx : 1/(r:ℝ) ≤ τ*(1/K)/100000000 := by
    rcases le_total τ (1/K) with h|h
    · nlinarith [mul_le_mul_of_nonneg_left h ht.le]
    nlinarith [mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 1/K)]
  have hsr : (r:ℝ) ≤ s := by exact_mod_cast hs
  have hbig : 2 ≤ (s:ℝ)*(τ/K) := by
    have h' := (div_le_iff₀ hr).mp hx
    rw [mul_one_div] at h'
    have h'' := mul_le_mul_of_nonneg_right hsr (show 0 ≤ τ/K by positivity)
    linarith
  have hu : 0 < u := Real.rpow_pos_of_pos ht _
  have hu' : u ≤ 1 := Real.rpow_le_one ht.le ht1.le (by norm_num)
  have h4 : u^4 = τ := by
    unfold u
    rw [one_div]
    simpa using (Real.rpow_inv_natCast_pow (n := 4) ht.le (by decide))
  have hu3 : τ ≤ u^3 := by rw [← h4]; exact pow_le_pow_of_le_one hu.le hu' (by decide)
  have htK : τ / K ≤ 1 := (div_le_one hk).mpr (ht1.le.trans hK)
  have hs2 : 2 ≤ (s:ℝ) :=
    hbig.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) htK)
  have ht' : 1 ≤ τ * (s:ℝ) := by
    have h' : τ/K ≤ τ := div_le_self ht.le hK
    linarith [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) s)]
  have ht2 : τ ≤ u^2 := by rw [← h4]; exact pow_le_pow_of_le_one hu.le hu' (by decide)
  have htu := ht2.trans (by nlinarith : u^2 ≤ u)
  have hb := ht2.trans (le_mul_of_one_le_left (sq_nonneg _) hK)
  dsimp only
  change 0 < τ ∧ 2 ≤ s ∧ 0 < u/K ∧ 0 < K*u^2 ∧ 0 < 3*u*K^4 ∧ _
  refine ⟨ht,by exact_mod_cast hs2,by positivity,by positivity,by positivity,?_,?_,?_,?_⟩
  · have he : K*u^2*(2*(u/K)) = 2*u^3 := by field_simp
    rw [he]
    linarith [mul_le_mul_of_nonneg_right hu3 (Nat.cast_nonneg (α := ℝ) s)]
  · have he : 3*u*K^4*(u/K) = 3*K^3*u^2 := by field_simp
    rw [he]
    have hk3 : K ≤ K^3 := (pow_one K).symm.le.trans (pow_le_pow_right₀ hK (by decide))
    have hx' := mul_le_mul_of_nonneg_right hk3 (sq_nonneg u)
    have ha : K*u^2 + 2*τ ≤ 3*K^3*u^2 := by linarith
    linarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) s)]
  · have h' : τ / K ≤ u / K := div_le_div_of_nonneg_right htu hk.le
    have he : 1 ≤ ((s:ℝ)-1)*(τ/K) := by linarith
    exact he.trans (mul_le_mul_of_nonneg_left h' (by linarith))
  · exact (div_le_self hu.le hK).trans (by
      linarith [le_mul_of_one_le_right hu.le (one_le_pow₀ (n := 4) hK)])

private lemma double_neighbors (hm : rmult V H) (hf : F ⊆ redges H e) (W : RH) :
    ∑ g ∈ F, (W.filter fun h => meetsOut e g h).card ≤
      ∑ h ∈ W, e.1.card * h.1.card := by
  have heq : (∑ g ∈ F, (W.filter fun h => meetsOut e g h).card) =
      ∑ h ∈ W, (F.filter fun g => meetsOut e g h).card := by
    simp only [card_filter]
    rw [sum_comm]
  rw [heq]
  apply sum_le_sum
  intro h _
  let D := F.filter fun g => meetsOut e g h
  have hd : D ⊆ H := ((filter_subset _ _).trans hf).trans (filter_subset _ _)
  apply le_trans _ (box_total hm hd e.1 h.1)
  calc
    _ = ∑ _g ∈ D, 1 := by simp [D]
    _ ≤ _ := by
      apply sum_le_sum
      intro g hg
      obtain ⟨hg,hg'⟩ := mem_filter.mp hg
      rw [rect,card_product]
      exact Nat.mul_pos (card_pos.mpr (mem_filter.mp (hf hg)).2.2) (card_pos.mpr hg')

private lemma dense_volume {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hm : rmult V H) (hf : F ⊆ redges H e) (h2 : 2 ≤ V.card)
    (hs : ∀ h ∈ W, e.1.card ≤ h.1.card)
    (hsize : (e.1.card:ℝ) ≤ (1+q)*((e.1.card:ℝ)-1))
    (hl : p*V.card ≤ (F.card:ℝ))
    (hr : ∀ g ∈ F, p*V.card ≤ ((W.filter fun h => meetsOut e g h).card:ℝ)) :
    p^2/(1+q) ≤ rvol W V.card := by
  have h1 : p^2*(V.card:ℝ)^2 ≤ ∑ h ∈ W, (e.1.card:ℝ)*h.1.card := by
    calc
      _ = p*V.card*(p*V.card) := by ring
      _ ≤ (F.card:ℝ)*(p*V.card) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = ∑ _g ∈ F, p*V.card := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ g ∈ F, ((W.filter fun h => meetsOut e g h).card:ℝ) := sum_le_sum hr
      _ ≤ _ := by exact_mod_cast double_neighbors hm hf W
  have h3 : (∑ h ∈ W, (e.1.card:ℝ)*h.1.card) ≤
      (1+q)*2*(↑(∑ h ∈ W, h.1.card.choose 2):ℝ) := by
    rw [Nat.cast_sum,mul_sum]
    apply sum_le_sum
    intro h hh
    have ht := (show (e.1.card:ℝ) ≤ h.1.card by exact_mod_cast hs _ hh)
    have h4 := hsize.trans (mul_le_mul_of_nonneg_left (sub_le_sub ht le_rfl) (by positivity))
    rw [Nat.cast_choose_two]
    linarith only [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) h.1.card)]
  have h5 : (0:ℝ) < (V.card.choose 2:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h2)
  rw [rvol,div_le_div_iff₀ (by positivity) h5,Nat.cast_choose_two]
  linarith only [h1,h3,mul_nonneg (sq_nonneg p) (Nat.cast_nonneg (α := ℝ) V.card)]

private lemma crowded {τ K : ℝ} (ht : rtiers rTiny [[ri r],[τ,1/K]])
    (ht1 : τ < 1) (hK : 1 ≤ K) (hp : 0 < 1-τ-7*τ^(1/4:ℝ)/K)
    (hm : rmult V H) (hr : ∀ g ∈ H, r ≤ g.1.card)
    (hd : ∀ g ∈ H, (1-τ)*V.card < ((redges H g).card:ℝ))
    (he : e ∈ H) (hmin : ∀ g ∈ H, e.1.card ≤ g.1.card) :
    ∃ W ⊆ H, e ∈ W ∧
      (∀ g ∈ W, (g.1.card : ℝ) ≤ (1+3*τ^(1/4:ℝ)*K^4)*e.1.card) ∧
      (1-τ-7*τ^(1/4:ℝ)/K)^2/(1+3*τ^(1/4:ℝ)*K^4) ≤ rvol W V.card := by
  let u := τ^(1/4:ℝ)
  let a := u/K
  let b := K*u^2
  let q := 3*u*K^4
  let s := e.1.card
  let W := band H s q
  let F := redges H e ∩ band H s b
  let p := 1-τ-7*u/K
  obtain ⟨ht0,hs,ha,hb,hq,hc1,hc2,has,haq⟩ := scales ht ht1 hK (hr e he)
  change 0 < a at ha
  change 0 < b at hb
  change 0 < q at hq
  have hW : W ⊆ H := filter_subset _ _
  have hF : F ⊆ redges H e := inter_subset_left
  have h2 : 2 ≤ V.card := le_trans hs (card_le_card (hm.1 _ he))
  have hsf : 1 ≤ s := by unfold s; omega
  have hsz : (s:ℝ) ≤ (1+q)*((s:ℝ)-1) := by
    have hl : 1 ≤ (s:ℝ) := by exact_mod_cast hsf
    have hh := mul_le_mul_of_nonneg_left (show a ≤ q from haq) (sub_nonneg.mpr hl)
    change 1 ≤ ((s:ℝ)-1)*a at has
    linarith
  have hnv : 0 ≤ a*(V.card:ℝ) := by positivity
  have hsm (v : ℕ) :
      ((H.filter fun h => v ∈ h.1).card:ℝ) ≤ a*V.card := by
    have hstar := star_count hm v s hmin
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (s:ℝ)-1 by
      have : 2 ≤ (s:ℝ) := by exact_mod_cast hs
      linarith)
    exact hstar.trans (by rw [← mul_assoc]; exact le_mul_of_one_le_left (Nat.cast_nonneg _) has)
  have hlow : p*V.card ≤ (F.card:ℝ) := by
    have h1 := outside_bound (β := 0) (q := b) (δ := 2*a) hm he hmin hsf ht0 hb
      (hd _ he).le (by simp) hc1
    have h2 : ((redges H e \ band H s b).card:ℝ) + F.card = (redges H e).card := by
      exact_mod_cast card_sdiff_add_card_inter (redges H e) (band H s b)
    change ((redges H e \ band H s b).card:ℝ) ≤ 2*a*V.card at h1
    unfold p
    rw [mul_div_assoc]
    change (1-τ-7*a)*V.card ≤ _
    linarith [hd _ he]
  have hhigh (g : RE) (hg : g ∈ F) :
      p*V.card ≤ ((W.filter fun h => meetsOut e g h).card:ℝ) := by
    have hg' := hF hg
    have hH := (mem_filter.mp hg').1
    have hsb := (mem_filter.mp (mem_inter.mp hg).2).2
    have h1 := outside_bound (β := b) (q := q) (δ := a) hm hH hmin hsf ht0 hq
      (hd _ hH).le hsb hc2
    obtain ⟨v,hv⟩ := common_outside hm he hg' W
    have hh := ((card_le_card hv).trans (card_union_le _ _)).trans
      (Nat.add_le_add_right (card_union_le _ _) _)
    have h2 : ((redges H g).card:ℝ) ≤
        ((W.filter fun h => meetsOut e g h).card:ℝ) + (redges H g \ W).card +
          (H.filter fun h => v ∈ h.1).card := by exact_mod_cast hh
    change ((redges H g \ W).card:ℝ) ≤ a*V.card at h1
    unfold p
    rw [mul_div_assoc]
    change (1-τ-7*a)*V.card ≤ _
    linarith [hd _ hH,hsm v]
  refine ⟨W,hW,mem_filter.mpr ⟨he,?_⟩,fun _ hg => (mem_filter.mp hg).2,?_⟩
  · exact le_mul_of_one_le_left (Nat.cast_nonneg _) (le_add_of_nonneg_right hq.le)
  exact dense_volume hp hq hm hF h2 (fun g hg => hmin _ (hW hg)) hsz hlow hhigh

private lemma append_last {o : RC} (_he : e ∈ H) (ho : rorder (H.erase e) o) :
    ∃ p : RC, rorder H p ∧ (∀ a ∈ H.erase e, p a = o a ∧ p a < p e) ∧
      ∀ a ∈ H.erase e, rforward H p a ≤ rforward (H.erase e) o a := by
  let p := Function.update o e ((H.erase e).sup o + 1)
  have hp (a) (ha : a ∈ H.erase e) : p a = o a ∧ p a < p e := by
    refine ⟨Function.update_of_ne (mem_erase.mp ha).1 _ _,?_⟩
    unfold p
    rw [Function.update_self,Function.update_of_ne (mem_erase.mp ha).1]
    exact Nat.lt_succ_of_le (Finset.le_sup ha)
  refine ⟨p,?_,hp,?_⟩
  · intro a ha b hb hab
    by_cases haa : a = e
    · subst a
      exact (of_not_not fun h => (hp b (mem_erase.mpr ⟨h,hb⟩)).2.ne hab.symm).symm
    have ha' := mem_erase.mpr ⟨haa,ha⟩
    by_cases hbb : b = e
    · subst b
      exact False.elim ((hp a ha').2.ne hab)
    have hb' := mem_erase.mpr ⟨hbb,hb⟩
    rw [(hp _ ha').1,(hp _ hb').1] at hab
    exact ho ha' hb' hab
  intro a ha
  apply card_le_card
  intro b hb
  obtain ⟨hb,hba⟩ := mem_filter.mp hb
  obtain ⟨hH,hb'⟩ := mem_filter.mp hb
  have hne : b ≠ e := (hba.trans_lt (hp _ ha).2).ne ∘ congrArg p
  have hb'' := mem_erase.mpr ⟨hne,hH⟩
  rw [(hp _ hb'').1,(hp _ ha).1] at hba
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb'',hb'⟩,hba⟩

private lemma larger_first (H : RH) : ∃ o, rorder H o ∧
    ∀ a ∈ H, ∀ b ∈ H, o b ≤ o a → a.1.card ≤ b.1.card := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases h : H.Nonempty
    · obtain ⟨e,he,hmin⟩ := H.exists_min_image (fun f => f.1.card) h
      obtain ⟨o,ho,hord⟩ := ih _ (erase_ssubset he)
      obtain ⟨p,hp,hlt,_⟩ := append_last he ho
      refine ⟨p,hp,?_⟩
      intro a ha b hb hba
      by_cases heq : a = e
      · subst a
        exact hmin b hb
      have ha' := mem_erase.mpr ⟨heq,ha⟩
      have hb' : b ∈ H.erase e :=
        mem_erase.mpr ⟨fun hh => (hlt _ ha').2.not_ge (hh ▸ hba),hb⟩
      rw [(hlt _ hb').1,(hlt _ ha').1] at hba
      exact hord a ha' b hb' hba
    rw [not_nonempty_iff_eq_empty.mp h]
    exact ⟨fun _ => 0,by simp [rorder],by simp⟩

private lemma peel (H : RH) (T : ℝ) :
    ∃ S ⊆ H, ∃ o, rorder H o ∧
      (∀ e ∈ S, T < ((redges S e).card:ℝ)) ∧
      (∀ a ∈ S, ∀ b ∈ S, o b ≤ o a → a.1.card ≤ b.1.card) ∧
      (∀ a ∈ S, ∀ b ∈ H, b ∉ S → o a < o b) ∧
      (∀ b ∈ H, b ∉ S → (rforward H o b:ℝ) ≤ T) := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases he : ∀ e ∈ H, T < ((redges H e).card:ℝ)
    · obtain ⟨o,ho,hs⟩ := larger_first H
      exact ⟨H,Subset.rfl,o,ho,he,hs,fun _ _ _ hb h => (h hb).elim,
        fun _ hb h => (h hb).elim⟩
    push Not at he
    obtain ⟨e,he,hsmall⟩ := he
    obtain ⟨S,hS,o,ho,hd,hs,hp,hf⟩ := ih _ (erase_ssubset he)
    obtain ⟨p,hp',hlt,hf'⟩ := append_last he ho
    refine ⟨S,hS.trans (erase_subset _ _),p,hp',hd,?_,?_,?_⟩
    · intro a ha b hb hba
      rw [(hlt _ (hS hb)).1,(hlt _ (hS ha)).1] at hba
      exact hs a ha b hb hba
    · intro a ha b hb hbs
      by_cases h : b = e
      · subst b
        exact (hlt _ (hS ha)).2
      have hb' := mem_erase.mpr ⟨h,hb⟩
      rw [(hlt a (hS ha)).1,(hlt b hb').1]
      exact hp a ha b hb' hbs
    intro b hb hbs
    by_cases h : b = e
    · subst b
      exact le_trans (Nat.cast_le.mpr (card_filter_le _ _)) hsmall
    have hb' := mem_erase.mpr ⟨h,hb⟩
    exact (Nat.cast_le.mpr (hf' b hb')).trans (hf b hb' hbs)

theorem prove_claim_17 : Audit.A3375.claim_17 := by
  refine ⟨rTiny,rTinyValid,?_⟩
  intro r τ K ht ht1 hK hp n V H hbase hr
  obtain ⟨rfl,hlin⟩ := hbase
  obtain ⟨S,hS,o,ho,hd,hs,hp',hf⟩ := peel H ((1-τ)*V.card)
  refine ⟨o,ho,?_⟩
  by_cases hn : S.Nonempty
  · right
    obtain ⟨e,he,hmax⟩ := S.exists_max_image o hn
    have hm : rmult V S :=
      ⟨fun a ha => hlin.1.1 a (hS ha),fun a ha b hb => hlin.1.2 a (hS ha) b (hS hb)⟩
    have hmin := fun g hg => hs e he g hg (hmax g hg)
    obtain ⟨W,hW,hw,hw',hv⟩ := crowded ht ht1 hK hp hm
      (fun g hg => hr g (hS hg)) hd he hmin
    refine ⟨W,e,hW.trans hS,hw,fun g hg => ⟨hmax g (hW hg),hmin g (hW hg),hw' g hg⟩,hv,
      fun g hg h => hf _ hg (fun hh => h.not_ge (hmax g hh)),?_⟩
    intro a ha b hb hba hae
    have hle (g) (hg : g ∈ H) (h : o g ≤ o e) : g ∈ S :=
      of_not_not fun hh => h.not_gt (hp' e he g hg hh)
    exact hs a (hle _ ha hae) b (hle _ hb (hba.trans hae)) hba
  exact Or.inl fun e he => hf e he (fun h => hn ⟨e,h⟩)

end Sub.S8476
