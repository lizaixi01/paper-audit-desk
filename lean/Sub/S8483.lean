import Mathlib
import Audit.A4248

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8483

open Audit.A4248

open Finset
open scoped Classical

variable {n r t s : ℕ}

private lemma prefix_card (v : Fin n) : (stPrefix v).card = v.val + 1 := by
  have h : stPrefix v = Finset.Iic v := by ext i; simp [stPrefix]
  rw [h,Fin.card_Iic]

-- A decreasing integer weight is a sum of indicators of prefixes.
private lemma lower_weight (w : Fin n → ℕ) (hw : Antitone w)
    (f : Fin n → ℝ) (h : ∀ v : Fin n, (v.val+1:ℝ) ≤ ∑ i ∈ stPrefix v, f i) :
    (∑ i, (w i:ℝ)) ≤ ∑ i, (w i:ℝ)*f i := by
  let D := univ.sup w
  have he (i : Fin n) :
      (w i:ℝ)*(f i-1) = ∑ j ∈ range D, if j < w i then f i-1 else 0 := by
    have hi : w i ≤ D := Finset.le_sup (mem_univ _)
    have ht : ((range D).filter fun j => j < w i) = range (w i) := by
      ext j
      simp [and_iff_right_of_imp (fun hj => Nat.lt_of_lt_of_le hj hi)]
    rw [← sum_filter,ht,sum_const,card_range,nsmul_eq_mul]
  rw [← sub_nonneg,← sum_sub_distrib]
  simp_rw [← mul_sub_one,he]
  rw [sum_comm]
  apply sum_nonneg
  intro j _
  rw [← sum_filter]
  let S := univ.filter fun i => j < w i
  change 0 ≤ ∑ i ∈ S, (f i-1)
  by_cases hs : S.Nonempty
  · obtain ⟨v,hv,hmax⟩ := S.exists_max_image id hs
    have heq : S = stPrefix v := by
      ext i
      constructor
      · intro hi
        exact mem_filter.mpr ⟨mem_univ _,hmax i hi⟩
      intro hi
      exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hv).2
        (hw (mem_filter.mp hi).2)⟩
    rw [heq,sum_sub_distrib,sum_const,prefix_card,nsmul_eq_mul]
    push_cast
    linarith [h v]
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]

private noncomputable def freq (T : Fin s → Finset (Fin n)) (v : Fin n) : ℝ :=
  (∑ j, if v ∈ T j then 1 else 0)/s

private lemma freq_sum (T : Fin s → Finset (Fin n)) (v : Fin n) :
    ∑ i ∈ stPrefix v, freq T i = stAveragePrefix T v := by
  unfold freq stAveragePrefix
  rw [← sum_div,sum_comm]
  simp only [sum_boole,filter_mem_eq_inter,inter_comm]

private lemma freq_nonneg (T : Fin s → Finset (Fin n)) (v : Fin n) :
    0 ≤ freq T v := by unfold freq; positivity

private lemma freq_cost (T : Fin s → Finset (Fin n)) (w : Fin n → ℕ)
    (hs : 0 < s) {B : ℝ} (h : ∀ j, ∑ i ∈ T j, (w i:ℝ) ≤ B) :
    ∑ i, w i * freq T i ≤ B := by
  unfold freq
  simp only [← mul_div_assoc,← sum_div]
  rw [div_le_iff₀ (Nat.cast_pos.mpr hs)]
  simp only [mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  simp only [sum_ite_mem,univ_inter]
  calc
    _ ≤ ∑ _j : Fin s, B := sum_le_sum fun j _ => h j
    _ = B*s := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

private lemma common_prefix (w : Fin n → ℕ) (hw : Antitone w)
    (hD : 0 < ∑ i, (w i:ℝ)) (k : Fin n)
    (hs : 0 < s) (ht : 0 < t)
    (T : Fin s → Finset (Fin n)) (C : Fin t → Finset (Fin n))
    (θ R x y z : ℝ) (hθ : 0 < θ) (hR : 0 < R) (h : x/θ + y/R + z < 1)
    (hT : ∀ j, ∑ i ∈ T j, (w i:ℝ) ≤ x*(∑ i, (w i:ℝ)))
    (hC : ∀ j, ∑ i ∈ C j, (w i:ℝ) ≤ y*(∑ i, (w i:ℝ)))
    (hk : ∑ i ∈ stPrefix k, (w i:ℝ) ≤ z*(∑ i, (w i:ℝ))) :
    ∃ v, k ≤ v ∧ stAveragePrefix T v ≤ θ*(v.val+1:ℝ) ∧
      stAveragePrefix C v ≤ R*(v.val+1:ℝ) := by
  let f (i : Fin n) := freq T i/θ + freq C i/R + if i ∈ stPrefix k then 1 else 0
  by_contra! hn
  have hu (v : Fin n) : (v.val+1:ℝ) ≤ ∑ i ∈ stPrefix v, f i := by
    unfold f
    rw [sum_add_distrib,sum_add_distrib,← sum_div,← sum_div,freq_sum,freq_sum]
    have h1 : 0 ≤ stAveragePrefix T v / θ :=
      div_nonneg (by unfold stAveragePrefix; positivity) hθ.le
    have h2 : 0 ≤ stAveragePrefix C v / R :=
      div_nonneg (by unfold stAveragePrefix; positivity) hR.le
    have h3 : 0 ≤ ∑ i ∈ stPrefix v, if i ∈ stPrefix k then (1:ℝ) else 0 := by positivity
    rcases le_total k v with hv|hv
    · by_cases h' : stAveragePrefix T v ≤ θ*(v.val+1:ℝ)
      · have hl := (lt_div_iff₀ hR).mpr (by rw [mul_comm]; exact hn _ hv h')
        linarith
      have hl := (lt_div_iff₀ hθ).mpr (by rw [mul_comm]; exact lt_of_not_ge h')
      linarith
    have hb : stPrefix v ⊆ stPrefix k := fun i hi =>
      mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hi).2 hv⟩
    rw [sum_boole,filter_mem_eq_inter,inter_eq_left.mpr hb,prefix_card]
    push_cast
    linarith
  have hl := lower_weight w hw f hu
  unfold f at hl
  simp only [mul_add,← mul_div_assoc,mul_ite,mul_one,mul_zero,sum_add_distrib,
    ← sum_div,sum_ite_mem,univ_inter] at hl
  have hh := mul_lt_mul_of_pos_right h hD
  rw [add_mul,add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div] at hh
  have hh1 := div_le_div_of_nonneg_right (freq_cost T w hs hT) hθ.le
  have hh2 := div_le_div_of_nonneg_right (freq_cost C w ht hC) hR.le
  linarith only [hh,hh1,hh2,hl,hk]

private lemma prefix_scale {τ ζ : ℝ} (hτ : 0 < τ) (hζ : 0 < ζ) (hr : 2 ≤ r)
    (hz : ζ ≤ 1/(12*(r.factorial:ℝ))) (ht : τ ≤ ζ^2/r) :
    let a := (r.factorial:ℝ)
    let R := 1-1/a+8*ζ
    let θ := τ/ζ^2
    0 < R ∧ θ ≤ 1 ∧ 2*r*τ/ζ ≤ 2*ζ ∧
      (2*τ/ζ)/θ + (R-2*ζ)/R + ζ/(2*a) < 1 ∧
        1 + Real.log (1/θ) ≤ Real.log (1/τ) := by
  let a := (r.factorial:ℝ)
  let R := 1-1/a+8*ζ
  have ha : (1:ℝ) ≤ a := by unfold a; exact_mod_cast Nat.factorial_pos r
  have ha0 : 0 < a := by linarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hr0 : (0:ℝ) < r := by linarith
  have hz1 : ζ ≤ 1/12 :=
    hz.trans (one_div_le_one_div_of_le (by norm_num) (by change (12:ℝ) ≤ 12*a;linarith))
  have hR : 0 < R := by
    unfold R
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) ha]
  have hz2 : 12*ζ*a ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 12*a)).mp hz
    linarith
  have he : R*a ≤ a-1/3 := by
    unfold R
    rw [add_mul,sub_mul,one_div_mul_cancel ha0.ne']
    linarith
  have hR1 : R ≤ 1 := by
    apply le_of_mul_le_mul_right _ ha0
    linarith
  refine ⟨hR,(div_le_one (by positivity)).mpr (ht.trans (div_le_self (sq_nonneg _) hr')),?_,?_,?_⟩
  · rw [div_le_iff₀ hζ]
    linarith [(le_div_iff₀ hr0).mp ht]
  · change (2*τ/ζ)/(τ/ζ^2)+(R-2*ζ)/R+ζ/(2*a)<1
    rw [show 2*τ/ζ/(τ/ζ^2) = 2*ζ by field_simp]
    have hh : 4*R*a + R < 4*a := by linarith
    field_simp
    linarith only [mul_lt_mul_of_pos_right hh hζ]
  · have hlog : 1 ≤ Real.log (1/ζ^2) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr (by
        apply le_trans Real.exp_one_lt_d9.le
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_self_le_mul_self hζ.le hz1])
    rw [show 1/(τ/ζ^2) = 1/τ/(1/ζ^2) by field_simp,
      Real.log_div (by positivity) (by positivity)]
    linarith

private def compressSet (v : Fin n) (S : Finset (Fin n)) : Finset (Fin (v.val+1)) :=
  (S ∩ stPrefix v).image (fun i => Fin.ofNat _ i.val)

private def restoreSet (v : Fin n) (S : Finset (Fin (v.val+1))) : Finset (Fin n) :=
  S.image (Fin.castLE (show v.val+1 ≤ n from v.isLt))

private lemma restore_compress (v : Fin n) (S : Finset (Fin n)) :
    restoreSet v (compressSet v S) = S ∩ stPrefix v := by
  rw [restoreSet,compressSet,image_image]
  refine (image_congr (g := id) ?_).trans image_id
  intro i hi
  apply Fin.ext
  change (Fin.ofNat (v.val+1) i.val).val = i.val
  rw [Fin.val_ofNat,Nat.mod_eq_of_lt]
  exact Nat.lt_succ_of_le (show i ≤ v from (mem_filter.mp (mem_inter.mp hi).2).2)

private lemma small_code (v : Fin n) (T : Fin s → Finset (Fin n)) (θ : ℝ)
    (hs : 0 < s) (h : stAveragePrefix T v ≤ θ*(v.val+1:ℝ)) :
    (fun i => compressSet v (T i)) ∈ smallFamilies s (v.val+1) ((s:ℝ)*θ*(↑(v.val+1:ℕ))) := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [Nat.cast_sum]
  apply le_trans (sum_le_sum (fun i _ => Nat.cast_le.mpr
    (show (compressSet v (T i)).card ≤ (T i ∩ stPrefix v).card from card_image_le)))
  have hh := (div_le_iff₀ (Nat.cast_pos.mpr hs)).mp h
  push_cast
  linarith only [hh]

private noncomputable def traces (B : Finset (Finset (Fin n)))
    (g : (Fin t → B) → Fin n) (v : Fin n) :=
  ((univ : Finset (Fin t → B)).filter fun cs => g cs = v).image
    (fun cs i => (cs i).val ∩ stPrefix v)

private def concatTuple {B : Finset (Finset (Fin n))}
    (T : B → Fin r → Finset (Fin n)) (cs : Fin t → B) (a : Fin (t*r)) :=
  T (cs (finProdFinEquiv.symm a).1) (finProdFinEquiv.symm a).2

private lemma traces_card {B : Finset (Finset (Fin n))} (g : (Fin t → B) → Fin n)
    (T : B → Fin r → Finset (Fin n))
    (C : (Fin r → Finset (Fin n)) → Finset (Fin n))
    (hc : ∀ c : B, C (T c) = c.val)
    (ho : ∀ D v, C D ∩ stPrefix v = C (fun i => D i ∩ stPrefix v) ∩ stPrefix v)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hs : 0 < t*r)
    (h : ∀ cs, stAveragePrefix (concatTuple T cs) (g cs) ≤ θ*((g cs).val+1:ℝ))
    (v : Fin n) :
    ((traces B g v).card:ℝ) ≤
      Real.exp ((↑(t*r:ℕ):ℝ)*θ*(↑(v.val+1:ℕ))*(1+Real.log (1/θ))) := by
  let decode := fun (D : Fin (t*r) → Finset (Fin (v.val+1))) (i : Fin t) =>
    C (fun j => restoreSet v (D (finProdFinEquiv (i,j)))) ∩ stPrefix v
  let S := smallFamilies (t*r) (v.val+1) ((↑(t*r:ℕ):ℝ)*θ*(↑(v.val+1:ℕ)))
  have hsub : traces B g v ⊆ S.image decode := by
    intro z hz
    obtain ⟨cs,hcs,rfl⟩ := mem_image.mp hz
    have h' := h cs
    rw [(mem_filter.mp hcs).2] at h'
    refine mem_image.mpr ⟨_,small_code v _ θ hs h',?_⟩
    funext i
    change C (fun j => restoreSet v (compressSet v (concatTuple T cs
      (finProdFinEquiv (i,j))))) ∩ stPrefix v = (cs i).val ∩ stPrefix v
    simp only [concatTuple,Equiv.symm_apply_apply,restore_compress,← ho,hc]
  exact (Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)).trans
    (prove_claim_59 _ _ _ hθ.le hθ1)

private lemma prefix_thm (h0 : claim_39) : claim_43 := by
  intro n r hn hr G hg hu hs hmono ζ τ hz hz' ht hd ht' k hk t hpos
  obtain ⟨C,hC,online⟩ := h0 n r hn hr G hg hu τ ζ ht hz hd
  let θ := τ/ζ^2
  let R := 1 - 1/(r.factorial:ℝ) + 8*ζ
  have hθ : 0 < θ := by unfold θ; positivity
  obtain ⟨hR,hθ1,hb,hbudget,hlog⟩ := prefix_scale ht hz hr hz' ht'
  let w := fun i : Fin n => stDegree G {i}
  let D := ∑ i, (w i : ℝ)
  have hD : 0 < D := by
    obtain ⟨E,hE⟩ := Multiset.card_pos_iff_exists_mem.mp hg
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < E.card by rw [hu _ hE]; omega)
    apply sum_pos' (fun _ _ => Nat.cast_nonneg _)
    exact ⟨i,mem_univ _,Nat.cast_pos.mpr (Multiset.card_pos_iff_exists_mem.mpr
      ⟨E,Multiset.mem_filter.mpr ⟨hE,singleton_subset_iff.mpr hi⟩⟩)⟩
  have hcost (S : Finset (Fin n)) (x : ℝ) (h : stDegreeMeasure G S ≤ x) :
      ∑ i ∈ S, (w i:ℝ) ≤ x*D := by
    unfold stDegreeMeasure stAverageDegree at h
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at h
    exact (div_le_iff₀ hD).mp h
  let good := fun T : Fin r → Finset (Fin n) =>
    (∀ i, stDegreeMeasure G (T i) ≤ 2*τ/ζ) ∧ stDegreeMeasure G (C T) ≤ R-2*ζ
  let B := (univ.filter good).image C
  have exists_code (b : B) : ∃ T, good T ∧ C T = b.val := by
    obtain ⟨T,hT,he⟩ := mem_image.mp b.property
    exact ⟨T,(mem_filter.mp hT).2,he⟩
  choose T hT hdecode using exists_code
  have hp : 0 < t*r := Nat.mul_pos hpos (by omega)
  have common (cs : Fin t → B) : ∃ v, k ≤ v ∧
      stAveragePrefix (concatTuple T cs) v ≤ θ*(v.val+1:ℝ) ∧
      stAveragePrefix (fun i => (cs i).val) v ≤ R*(v.val+1:ℝ) := by
    apply common_prefix w hmono hD k hp hpos _ _ θ R (2*τ/ζ) (R-2*ζ)
      (ζ/(2*(r.factorial:ℝ))) hθ hR hbudget
    · intro j
      exact hcost _ _ ((hT _).1 _)
    · intro i
      apply hcost
      rw [← hdecode]
      exact (hT _).2
    exact hcost _ _ hk
  choose g hkg hsmall hsize using common
  refine ⟨B,g,hkg,?_,?_,hsize⟩
  · intro I hi
    obtain ⟨U,_,hI,h1,_,h2⟩ := hC I hi
    have hgood : good U := ⟨h1,by unfold R; linarith only [hb,h2]⟩
    exact ⟨C U,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hgood⟩),hI⟩
  intro v
  apply (traces_card g T C hdecode (online hs) θ hθ hθ1 hp hsmall v).trans
  apply Real.exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤
    (↑(t*r:ℕ):ℝ)*θ*(↑(v.val+1:ℕ)) by positivity)).trans
  unfold θ
  push_cast
  exact le_of_eq (by ring)

theorem prove_claim_43 : Audit.A4248.claim_43 := prefix_thm Audit.A4248.prove_claim_39

end Sub.S8483
