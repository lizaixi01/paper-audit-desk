import Mathlib
import Audit.A3304

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8100

open Audit.A3304

open Finset

variable {n m r k : ℕ} {T : Finset (Finset (Fin n))}

-- Count ordered lists of disjoint members of T contained in X.
noncomputable def pack (T : Finset (Finset (Fin n))) : ℕ → Finset (Fin n) → ℝ
  | 0,_ => 1
  | k+1,X => ∑ S ∈ T with S ⊆ X, pack T k (X \ S)

theorem packNonneg (T : Finset (Finset (Fin n))) (k : ℕ) (X : Finset (Fin n)) :
    0 ≤ pack T k X := by
  induction k generalizing X with
  | zero => simp [pack]
  | succ k ih => rw [pack]; exact sum_nonneg (fun _ _ => ih _)

theorem lossBound (hT : ∀ S ∈ T, S.card = r) (hr : 1 ≤ r)
    {X S : Finset (Fin n)} (hx : X.card ≤ m) (hs : S ∈ T) (h : S ⊆ X) :
    (T.filter (fun E => E ⊆ X)).card ≤
      (T.filter (fun E => E ⊆ X \ S)).card + r * (m-1).choose (r-1) := by
  let hit (v : Fin n) := (X.powersetCard r).filter (fun E => ({v} : Finset (Fin n)) ⊆ E)
  have hh : T.filter (fun E => E ⊆ X) ⊆
      T.filter (fun E => E ⊆ X \ S) ∪ S.biUnion hit := by
    intro E he
    obtain ⟨hE,he⟩ := mem_filter.mp he
    by_cases hd : Disjoint E S
    · exact mem_union_left _ (mem_filter.mpr ⟨hE,subset_sdiff.mpr ⟨he,hd⟩⟩)
    obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hd
    exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv',mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨he,hT E hE⟩,singleton_subset_iff.mpr hv⟩⟩)
  refine (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  calc
    _ ≤ ∑ v ∈ S, (hit v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ S, (m-1).choose (r-1) := by
      refine sum_le_sum ?_
      intro v hv
      unfold hit
      rw [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr (h hv))
        (by simpa using hr),card_singleton]
      exact Nat.choose_le_choose _ (by omega)
    _ = _ := by rw [sum_const,smul_eq_mul,hT _ hs]

theorem packLower (hT : ∀ S ∈ T, S.card = r) (hr : 1 ≤ r) {b : ℝ} (hb : 0 ≤ b)
    (k : ℕ) {X : Finset (Fin n)} (hx : X.card ≤ m)
    (h : b + k * ((r * (m-1).choose (r-1) : ℕ) : ℝ) ≤
      (T.filter (fun E => E ⊆ X)).card) : b^k ≤ pack T k X := by
  induction k generalizing X with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack,pow_succ]
    rw [Nat.cast_succ] at h
    have hh : b ≤ ((T.filter (fun E => E ⊆ X)).card:ℝ) :=
      le_trans (le_add_of_nonneg_right (by positivity)) h
    calc
      _ ≤ b^k * ((T.filter (fun E => E ⊆ X)).card:ℝ) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = ∑ _S ∈ T with _S ⊆ X, b^k := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro S hS
        obtain ⟨hs,hs'⟩ := mem_filter.mp hS
        apply ih ((card_le_card sdiff_subset).trans hx)
        have he : ((T.filter (fun E => E ⊆ X)).card:ℝ) ≤
            ((T.filter (fun E => E ⊆ X \ S)).card:ℝ) +
              ((r*(m-1).choose (r-1):ℕ):ℝ) := by exact_mod_cast lossBound hT hr hx hs hs'
        linarith

-- After fixing a disjoint list covering U, sum over every layer member
-- that contains U. A choice for the next edge can only enlarge U by r.
theorem packUpper (hT : ∀ S ∈ T, S.card = r) (k : ℕ)
    (U : Finset (Fin n)) (h : U.card+k*r ≤ m) :
    (∑ X ∈ blayer n m with U ⊆ X, pack T k (X \ U)) ≤
      (T.card:ℝ)^k * ((n-(U.card+k*r)).choose (m-(U.card+k*r)) : ℝ) := by
  induction k generalizing U with
  | zero =>
    simp only [zero_mul,add_zero] at h ⊢
    simp only [pack,sum_const,nsmul_eq_mul,mul_one,pow_zero,one_mul,card_supersets n m U h]
    exact le_rfl
  | succ k ih =>
    simp_rw [pack]
    simp_rw [sum_filter (s:=T)]
    rw [sum_comm,pow_succ',mul_assoc]
    apply le_trans _ (le_of_eq (show
      (∑ _S ∈ T, (T.card:ℝ)^k * ((n-(U.card+(k+1)*r)).choose (m-(U.card+(k+1)*r)):ℝ)) =
      (T.card:ℝ) * _ by rw [sum_const,nsmul_eq_mul]))
    apply sum_le_sum
    intro S hS
    rw [← sum_filter,filter_filter]
    by_cases hd : Disjoint S U
    · have he : (U ∪ S).card + k*r = U.card+(k+1)*r := by
        rw [card_union_of_disjoint hd.symm,hT _ hS]
        ring
      have h' := ih (U ∪ S) (by rwa [he])
      rw [he] at h'
      have hf : (fun X => U ⊆ X ∧ S ⊆ X \ U) = (fun X => U ∪ S ⊆ X) := by
        funext X
        simp only [subset_sdiff,hd,and_true,union_subset_iff]
      simp only [hf,Finset.sdiff_sdiff_left',Finset.sdiff_union_distrib] at h' ⊢
      exact h'
    · simp only [subset_sdiff,hd,and_false,filter_false,sum_empty]
      positivity

theorem halfChoose {q : ℕ} (h : 2*(q+r) ≤ n) :
    n.choose r ≤ 2^r * (n-q).choose r := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos r)
  rw [mul_left_comm r.factorial,← Nat.descFactorial_eq_factorial_mul_choose,
    ← Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_prod_range,show (2:ℕ)^r = ∏ _i ∈ range r, (2:ℕ) by rw [prod_const,card_range],← prod_mul_distrib]
  apply Finset.prod_le_prod
  intro i hi
  rw [mem_range] at hi
  omega

theorem packRatio (hm : m ≤ n) (k : ℕ) (h : 2*(k*r) ≤ m) :
    (n.choose r)^k * (n-k*r).choose (m-k*r) ≤ (2^r*m.choose r)^k * n.choose m := by
  induction k with
  | zero => simp
  | succ k ih =>
    let q := k*r
    have hq : 2*(q+r) ≤ m := by simpa only [q,Nat.succ_mul] using h
    have hb : n.choose r * (n-(q+r)).choose (m-(q+r)) ≤
        (2^r*m.choose r) * (n-q).choose (m-q) := by
      rw [← Nat.sub_sub,← Nat.sub_sub]
      calc
        _ ≤ (2^r*(n-q).choose r) * (n-q-r).choose (m-q-r) := Nat.mul_le_mul_right _
          (halfChoose (by omega))
        _ = 2^r * ((n-q).choose (m-q) * (m-q).choose r) := by
          rw [mul_assoc,← Nat.choose_mul (by omega : r ≤ m-q)]
        _ ≤ _ := by
          rw [mul_left_comm _ ((n-q).choose _),mul_comm ((n-q).choose _)]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega)))
    rw [Nat.succ_mul,pow_succ,pow_succ',mul_assoc,mul_assoc]
    apply (Nat.mul_le_mul_left _ hb).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (ih (by unfold q at hq; omega))

theorem lossEstimate {ε : ℝ} (hr : 1 ≤ r) (hm : r ≤ m)
    (hk : 2*k*(r:ℝ)*r ≤ ε*m) :
    (k:ℝ) * ((r*(m-1).choose (r-1):ℕ):ℝ) ≤ ε/2 * m.choose r := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have he : (m:ℝ)*(m-1).choose (r-1) = (r:ℝ)*m.choose r := by
    exact_mod_cast (mul_choose_eq m r hr hm).symm
  apply le_of_mul_le_mul_left _ hp
  rw [Nat.cast_mul]
  calc
    _ = (k:ℝ)*r*(m*(m-1).choose (r-1)) := by ring
    _ = (k:ℝ)*r*(r*m.choose r) := by rw [he]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) (m.choose r))]

theorem concentration {ε : ℝ} (hε : 0 < ε) (h₁ : ε ≤ 1)
    (hr : 1 ≤ r) (hrm : r ≤ m) (hm : m ≤ n) (hT : ∀ S ∈ T, S.card = r)
    (ht : (T.card:ℝ) ≤ ε/(4*2^r) * n.choose r) (hk : 2*k*(r:ℝ)*r ≤ ε*m) :
    (((blayer n m).filter (fun X => ε * (m.choose r:ℝ) <
      ((X.powersetCard r ∩ T).card:ℝ))).card:ℝ) ≤ (1/2:ℝ)^k * n.choose m := by
  let B := (blayer n m).filter (fun X => ε * (m.choose r:ℝ) < ((X.powersetCard r ∩ T).card:ℝ))
  let b := ε/2 * m.choose r
  let η := ε/(4*2^r)
  have hb : 0 < b := mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos hrm)
  have hlen : 2*(k*r) ≤ m := by
    have hl : (1:ℝ) ≤ r := by exact_mod_cast hr
    have hx : 2*((k:ℝ)*r) ≤ m := by
      nlinarith only [hk,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) m),
        mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*(k:ℝ)*r by positivity)]
    exact_mod_cast hx
  have hlow (X) (hx : X ∈ B) : b^k ≤ pack T k X := by
    obtain ⟨hX,hm'⟩ := mem_filter.mp hx
    have he : X.powersetCard r ∩ T = T.filter (fun E => E ⊆ X) := by
      ext E
      simp only [mem_inter,mem_powersetCard,mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,hT E h.1⟩,h.1⟩⟩
    rw [he] at hm'
    apply packLower hT hr hb.le k (mem_blayer.mp hX).le
    unfold b
    linarith only [hm',lossEstimate hr hrm hk]
  have hup := packUpper hT k (∅ : Finset (Fin n)) (by simp; omega : (∅ : Finset (Fin n)).card+k*r ≤ m)
  simp only [empty_subset,filter_true,sdiff_empty,card_empty,zero_add] at hup
  have hratio : (n.choose r:ℝ)^k * (n-k*r).choose (m-k*r) ≤
      (2^r * (m.choose r:ℝ))^k * n.choose m := by exact_mod_cast packRatio hm k hlen
  have hs : η * (2^r*(m.choose r:ℝ)) = (1/2:ℝ)*b := by unfold η b; field_simp; ring
  apply le_of_mul_le_mul_right _ (pow_pos hb k)
  calc
    (B.card:ℝ) * b^k = ∑ _X ∈ B, b^k := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ X ∈ B, pack T k X := sum_le_sum hlow
    _ ≤ ∑ X ∈ blayer n m, pack T k X :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => packNonneg _ _ _)
    _ ≤ _ := hup
    _ ≤ (η * (n.choose r:ℝ))^k * (n-k*r).choose (m-k*r) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht k) (by positivity)
    _ = η^k * ((n.choose r:ℝ)^k * (n-k*r).choose (m-k*r)) := by rw [mul_pow,mul_assoc]
    _ ≤ η^k * ((2^r * (m.choose r:ℝ))^k * n.choose m) :=
      mul_le_mul_of_nonneg_left hratio (by unfold η; positivity)
    _ = _ := by rw [← mul_assoc,← mul_pow,hs,mul_pow]; ring

theorem prove_claim_7 : Audit.A3304.claim_7 := by
  intro ε r hε h₁
  by_cases hr : r=0
  · subst r
    refine ⟨1,1/2,0,by norm_num,by norm_num,?_⟩
    intro n m T _ _ _ hT
    simp at hT
    have he : (T.card:ℝ) < 1 := by linarith
    have ht : T.card < 1 := by exact_mod_cast he
    have hz : T = ∅ := card_eq_zero.mp (by omega)
    subst T
    simp [not_lt.mpr hε.le]
    positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let a := ε / (2*r*(r:ℝ))
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (2/a)
  refine ⟨a/2*Real.log 2,ε/(4*2^r),max M r,by positivity,by positivity,?_⟩
  intro n m T hm hmn hT ht
  let k := ⌊a*m⌋₊
  have hk₁ : (k:ℝ) ≤ a*m := Nat.floor_le (by positivity)
  have hk₂ : a*m < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hx : 2 ≤ a*m := by
    have hMm : (M:ℝ) ≤ m := by exact_mod_cast (le_trans (le_max_left _ _) hm)
    rw [mul_comm,← div_le_iff₀ ha]
    exact hM.le.trans hMm
  have hk : 2*k*(r:ℝ)*r ≤ ε*m := by
    unfold a at hk₁
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hk₁
    linarith
  apply (concentration hε h₁ (by omega) (le_trans (le_max_right _ _) hm) hmn hT ht hk).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [one_div,inv_pow,← Real.exp_log (by positivity : 0 < (2:ℝ)^k),
    ← Real.exp_neg,Real.log_pow,Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right (show a*m/2 ≤ k by linarith) h2.le]

end Sub.S8100
