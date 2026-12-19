import Mathlib
import Audit.A3304

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8385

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

theorem sparse_concentration : claim_7 := by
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

open scoped Classical
abbrev Node (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Node n)

variable {δ γ : ℝ} {f g : Family n}

lemma massPos (f : Family n) : 0 ≤ LubellMass n f :=
  sum_nonneg fun _ _ => by positivity

lemma massMono (h : f ⊆ g) : LubellMass n f ≤ LubellMass n g :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

lemma coverMass {h : Family n} (hs : f ⊆ g ∪ h) :
    LubellMass n f ≤ LubellMass n g + LubellMass n h := by
  have he : LubellMass n (g∪h) + LubellMass n (g∩h) = LubellMass n g + LubellMass n h :=
    sum_union_inter
  linarith [massMono hs,massPos (g∩h)]

lemma layerRatio (f : Family n) (k : ℕ) (hk : k ≤ n) :
    ((f.filter (fun S => S.card=k)).card:ℝ) / n.choose k ≤ 1 := by
  have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  rw [div_le_iff₀ hc,one_mul]
  have he : f.filter (fun S => S.card=k) ⊆ blayer n k :=
    fun _ h => mem_blayer.mpr (mem_filter.mp h).2
  exact_mod_cast (card_le_card he).trans_eq (blayer_card n k)

lemma massUpper (f : Family n) : LubellMass n f ≤ (n:ℝ)+1 := by
  rw [lubell_layer_sum]
  simpa using sum_le_sum (s:=range (n+1)) (fun k hk => layerRatio f k
    (Nat.le_of_lt_succ (mem_range.mp hk)))

def overfull (γ : ℝ) (r : ℕ) (T : Family n) (A : Node n) : Prop :=
  γ * (A.card.choose r:ℝ) < ((A.powersetCard r ∩ T).card:ℝ)

noncomputable def danger (γ : ℝ) (r : ℕ) (T : Family n) : Family n :=
  univ.filter (overfull γ r T)

lemma sparse_mass (r : ℕ) (hγ : 0 < γ) (hγ' : γ ≤ 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (n : ℕ) (T : Family n),
      (∀ S ∈ T, S.card=r) → (T.card:ℝ) ≤ δ*n.choose r →
      LubellMass n (danger γ r T) ≤ C := by
  obtain ⟨c,δ,M,hc,hδ,h⟩ := sparse_concentration γ r hγ hγ'
  have ht : Real.exp (-c) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  refine ⟨δ,M+(1-Real.exp (-c))⁻¹,hδ,add_nonneg (Nat.cast_nonneg _)
    (inv_nonneg.mpr (sub_nonneg.mpr ht.le)),?_⟩
  intro n T hT hh
  rw [lubell_layer_sum]
  have h1 : (∑ k ∈ range (n+1), (if k<M then (1:ℝ) else 0)) ≤ M := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (card_le_card (show (range (n+1)).filter (·<M) ⊆ range M from
      fun _ hk => mem_range.mpr (mem_filter.mp hk).2)).trans_eq (card_range _)
  have h2 : (∑ k ∈ range (n+1), Real.exp (-c)^k) ≤ (1-Real.exp (-c))⁻¹ := by
    have hs := hasSum_geometric_of_lt_one (Real.exp_pos _).le ht
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun _ _ => by positivity)
  apply le_trans _ (add_le_add h1 h2)
  rw [← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  split_ifs with hmk
  · exact (layerRatio _ _ hkn).trans (le_add_of_nonneg_right (by positivity))
  rw [zero_add,div_le_iff₀ (by exact_mod_cast Nat.choose_pos hkn : (0:ℝ)<n.choose k)]
  have he : (danger γ r T).filter (fun S => S.card=k) =
      (blayer n k).filter fun S => γ*(k.choose r:ℝ) < ((S.powersetCard r ∩ T).card:ℝ) := by
    ext S
    simp only [danger,mem_filter,mem_univ,true_and,mem_blayer,overfull]
    by_cases hs : S.card=k <;> simp [hs]
  rw [he,← Real.exp_nat_mul,show k * (-c) = -(c*k) by ring]
  exact h n k T (le_of_not_gt hmk) hkn hT hh

noncomputable def missingAt (P : Node n → Prop) (r : ℕ) :=
  (blayer n r).filter fun X => ¬ P X

def Rich (P : Node n → Prop) (p : ℕ) (δ : ℝ) :=
  ∀ r < p, ((missingAt P r).card:ℝ) ≤ δ*n.choose r

noncomputable def damaged (P : Node n → Prop) (p : ℕ) (γ : ℝ) : Family n :=
  univ.filter fun A => ∃ r < p, overfull γ r (missingAt P r) A

lemma uniform_mass (m : ℕ) (hγ : 0 < γ) (hγ' : γ ≤ 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ {n : ℕ} (P : Node n → Prop) (p : ℕ),
      p ≤ m → Rich P p δ → LubellMass n (damaged P p γ) ≤ C := by
  induction m with
  | zero =>
    refine ⟨1,0,by norm_num,le_rfl,?_⟩
    intro n P p hp _
    simp [damaged,Nat.eq_zero_of_le_zero hp,LubellMass]
  | succ m ih =>
    obtain ⟨η,C,hη,hC,h⟩ := ih
    obtain ⟨ε,D,hε,hD,hd⟩ := sparse_mass m hγ hγ'
    refine ⟨min η ε,C+D,lt_min hη hε,add_nonneg hC hD,?_⟩
    intro n P p hp hr
    have he (k) (hk : k ≤ p) : Rich P k η := fun i hi =>
      (hr i (hi.trans_le hk)).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
    rcases le_or_gt p m with hpm|hpm
    · exact (h P p hpm (he _ le_rfl)).trans (le_add_of_nonneg_right hD)
    have ha : damaged P p γ ⊆ damaged P m γ ∪ danger γ m (missingAt P m) := by
      intro A hA
      obtain ⟨r,h1,h2⟩ := (mem_filter.mp hA).2
      rcases lt_or_eq_of_le (show r ≤ m by omega) with h3|rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,r,h3,h2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h2⟩)
    refine (coverMass ha).trans (add_le_add (h P m le_rfl (he _ hpm.le))
      (hd _ _ (fun _ hi => mem_blayer.mp (mem_filter.mp hi).1) ?_))
    exact (hr _ hpm).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))

noncomputable def shortSets (f : Family n) := f.filter (fun A => A.card ≤ n/2)

noncomputable def flipped (f : Family n) := f.image (fun X => Xᶜ)

lemma mem_flipped {X : Node n} : X ∈ flipped f ↔ Xᶜ ∈ f := by
  constructor
  · intro h
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp h
    simpa using hY
  · exact fun h => mem_image.mpr ⟨Xᶜ,h,compl_compl _⟩

lemma majority (f : Family n) :
    LubellMass n f ≤ 2*LubellMass n (shortSets f) ∨
    LubellMass n (flipped f) ≤ 2*LubellMass n (shortSets (flipped f)) := by
  have hs : f ⊆ shortSets f ∪ flipped (shortSets (flipped f)) := by
    intro X hX
    by_cases hc : X.card ≤ n/2
    · exact mem_union_left _ (mem_filter.mpr ⟨hX,hc⟩)
    · exact mem_union_right _ (mem_flipped.mpr (mem_filter.mpr ⟨mem_flipped.mpr (by simpa),
        by rw [card_compl,Fintype.card_fin]; omega⟩))
  have hh := coverMass hs
  rw [flipped,lubell_compl] at hh
  rw [show LubellMass n (flipped f) = LubellMass n f from lubell_compl n f]
  by_cases h : LubellMass n f ≤ 2*LubellMass n (shortSets f)
  · exact Or.inl h
  exact Or.inr (by linarith)

lemma pivot_loss (hγ : 0 < γ) (hγ' : γ ≤ 1) (f : Family n) (hr : r ≤ m) :
    LubellMass n ((shortSets f).filter fun A =>
      γ*(A.card.choose r:ℝ) < ((npivA n r f A).card:ℝ)) ≤
      (m:ℝ) + 2*(m:ℝ)^2 / γ := by
  let H := (shortSets f).filter fun A => γ*(A.card.choose r:ℝ) < ((npivA n r f A).card:ℝ)
  have hs : H ⊆ f := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have hn : ¬HasFlexible n r γ H := by
    rintro ⟨A,hA,hflex⟩
    have hs' : npivA n r f A ⊆ npivA n r H A := by
      intro X hX
      obtain ⟨hx,hp⟩ := mem_filter.mp hX
      refine mem_filter.mpr ⟨hx,?_⟩
      rintro ⟨B,h1,h2,h3,h4⟩
      exact hp ⟨B,h1,h2,hs h3,h4⟩
    have hi := (mem_filter.mp hA).2.trans_le (Nat.cast_le.mpr (card_le_card hs') :
      ((npivA n r f A).card:ℝ) ≤ _)
    have he := congrArg (fun k : ℕ => (k:ℝ)) (pivot_partition n r H A)
    push_cast at he
    linarith
  apply (prove_claim_5 n r γ hγ hγ' H hn (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2)).trans
  gcongr

lemma select_set (hγ : 0 < γ) (hγ' : γ ≤ 1) (f : Family n) (hr : r ≤ m)
    (U V : Family n) (C L : ℝ) (hL : 0 ≤ L)
    (hu : LubellMass n U ≤ C) (hv : LubellMass n V ≤ C)
    (hm : L + (m+2*(m:ℝ)^2/γ+2*C) < LubellMass n (shortSets f)) :
    ∃ A : Node n, A ∉ U ∧ A ∉ V ∧ ((npivA n r f A).card:ℝ) ≤ γ*A.card.choose r ∧
      L < intervalMass n f A := by
  let H := (shortSets f).filter fun A => γ*(A.card.choose r:ℝ) < ((npivA n r f A).card:ℝ)
  let G := shortSets f \ (H ∪ (U ∪ V))
  have hh : LubellMass n (H ∪ (U ∪ V)) ≤ m+2*(m:ℝ)^2/γ+2*C := by
    have hv' := coverMass (g:=U) (h:=V) (Subset.refl _)
    have hh' := coverMass (g:=H) (h:=U∪V) (Subset.refl _)
    have hH : LubellMass n H ≤ m+2*(m:ℝ)^2/γ := pivot_loss hγ hγ' _ hr
    linarith
  have hG : L < LubellMass n G := by
    have hs : shortSets f ⊆ G ∪ (H ∪ (U ∪ V)) := by
      intro A hA
      by_cases h : A ∈ H ∪ (U ∪ V)
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hA,h⟩)
    linarith [coverMass hs]
  have hne : G.Nonempty := by
    by_contra! h
    rw [h] at hG
    simp [LubellMass] at hG
    linarith
  obtain ⟨A,hA,_,_,hi,_⟩ := prove_claim_4 n G hne
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hA
  simp only [mem_union,not_or] at hn
  refine ⟨A,hn.2.1,hn.2.2,le_of_not_gt (fun h => hn.1 (mem_filter.mpr ⟨hs,h⟩)),?_⟩
  apply hG.trans_le
  apply hi.trans
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hx => mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).1,
      (mem_filter.mp hx).2⟩) (fun _ _ _ => by positivity)

-- The board projects the original lattice to the current interval.
structure Board (α : Type) [PartialOrder α] (R : α → Prop) (n : ℕ) where
  fam : Family n
  draw : Node n → α
  read : α → Node n
  inside : ∀ X ∈ fam, R (draw X)
  forwards : Monotone draw
  back : Monotone read
  recovered : ∀ X, read (draw X) = X

variable {α : Type} [PartialOrder α] {R : α → Prop}

def Hit (α : Type) [PartialOrder α] (R : α → Prop) (m : ℕ) :=
  ∃ φ : Node m → α, (∀ X, R (φ X)) ∧ ∀ X Y, φ X ≤ φ Y ↔ X ⊆ Y

lemma unflip : Hit αᵒᵈ R m → Hit α R m := by
  rintro ⟨φ,h1,h2⟩
  refine ⟨fun X => φ Xᶜ,fun X => h1 _,fun X Y => ?_⟩
  exact (h2 Yᶜ Xᶜ).trans compl_le_compl_iff_le

noncomputable def Board.flip (B : Board α R n) : Board αᵒᵈ R n where
  fam := flipped B.fam
  draw X := B.draw Xᶜ
  read a := (B.read a)ᶜ
  inside _ h := B.inside _ (mem_flipped.mp h)
  forwards _ _ h := B.forwards (compl_le_compl h)
  back _ _ h := compl_le_compl (B.back h)
  recovered X := by simp [B.recovered]

@[simp] lemma flip_twice (B : Board α R n) : B.flip.flip = B := by
  have h : flipped (flipped B.fam) = B.fam := by ext; simp [mem_flipped]
  cases B
  simp only [Board.flip,h,compl_compl]
  rfl

-- A dense family of witnesses whose visible coordinates are exactly X.
structure Marks (B : Board α R n) (p : ℕ) (δ : ℝ) where
  ok : Node n → Prop
  pick : Node n → α
  small : ∀ X, ok X → X.card < p
  rich : Rich ok p δ
  inside : ∀ X, ok X → R (pick X)
  trace : ∀ X, ok X → B.read (pick X) = X
  order : ∀ X Y, ok X → ok Y → X ⊆ Y → pick X ≤ pick Y
  below : ∀ X, ok X → ∀ F ∈ B.fam, X ⊆ F → pick X ≤ B.draw F

variable {B : Board α R n} {p q : ℕ}

noncomputable def noMarks (B : Board α R n) (δ : ℝ) : Marks B 0 δ where
  ok _ := False
  pick X := B.draw X
  small _ h := h.elim
  rich _ h := by omega
  inside _ h := h.elim
  trace _ h := h.elim
  order _ _ h := h.elim
  below _ h := h.elim

def tolerance (m : ℕ) : ℚ := 1 / (((2*m+2)^(m+1):ℕ):ℚ)

lemma Marks.full (M : Marks B p δ) (hδ : δ ≤ tolerance m) (hp : m < p) (hn : m ≤ n) :
    Hit α R m := by
  let U := univ.filter M.ok
  have hd : DenseLayers n m (tolerance m) U := by
    intro i hi
    have hh := M.rich i (hi.trans_lt hp)
    have hs : (U.filter (fun X => X.card=i)).card + (missingAt M.ok i).card =
        n.choose i := by
      have h : U.filter (fun X => X.card=i) = (blayer n i).filter M.ok := by
        ext X
        simp [U,mem_blayer,and_comm]
      rw [h,missingAt,card_filter_add_card_filter_not,blayer_card]
    have ha := congrArg (fun j : ℕ => (j:ℝ)) hs
    push_cast at ha
    have he : (1-(tolerance m : ℝ)) * (n.choose i:ℝ) ≤
        ((U.filter (fun X => X.card=i)).card:ℝ) := by
      linarith [mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (n.choose i): (0:ℝ) ≤ _)]
    exact_mod_cast he
  obtain ⟨φ,hφ,_,ho⟩ := dense_hasQplus n m hn U hd
  have hok (X) := (mem_filter.mp (hφ X)).2
  refine ⟨fun X => M.pick (φ X),fun X => M.inside _ (hok X),fun X Y => ?_⟩
  constructor
  · intro h
    have ht := B.back h
    rw [M.trace _ (hok X),M.trace _ (hok Y)] at ht
    exact (ho X Y).mp ht
  exact fun h => M.order _ _ (hok X) (hok Y) ((ho X Y).mpr h)

variable {d : ℕ}

def restrict (e : Fin d ↪ Fin n) (S : Node n) :=
  univ.filter (fun i => e i ∈ S)

lemma mem_restrict (e : Fin d ↪ Fin n) (S : Node n) (i : Fin d) :
    i ∈ restrict e S ↔ e i ∈ S := by simp [restrict]

lemma restrict_mono (e : Fin d ↪ Fin n) : Monotone (restrict e) :=
  fun _ _ h _ hi => (mem_restrict _ _ _).mpr (h ((mem_restrict _ _ _).mp hi))

lemma map_mono (e : Fin d ↪ Fin n) : Monotone (fun X : Node d => X.map e) :=
  fun _ _ h => map_subset_map.mpr h

lemma restrict_map (e : Fin d ↪ Fin n) (S : Node d) : restrict e (S.map e) = S := by
  ext i
  simp [mem_restrict]

lemma restrict_compl (e : Fin d ↪ Fin n) (S : Node n) :
    restrict e Sᶜ = (restrict e S)ᶜ := by
  ext i
  simp [mem_restrict]

lemma lift_iff (e : Fin d ↪ Fin n) {S : Node d} {X : Node n} :
    S.map e ⊆ X ↔ S ⊆ restrict e X := by
  constructor
  · exact fun h i hi => (mem_restrict _ _ _).mpr (h (mem_map.mpr ⟨i,hi,rfl⟩))
  · intro h i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact (mem_restrict _ _ _).mp (h hj)

lemma pick_range (A : Node n) : ∃ e : Fin A.card ↪ Fin n, univ.map e = A := by
  let E := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let e : Fin A.card ↪ Fin n := E.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  refine ⟨e,?_⟩
  ext i
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_map.mp h
    exact (E j).property
  · intro h
    exact mem_map.mpr ⟨E.symm ⟨i,h⟩,mem_univ _,congrArg Subtype.val (E.apply_symm_apply _)⟩

lemma cover_map (e : Fin d ↪ Fin n) {S : Node n} (h : S ⊆ univ.map e) :
    (restrict e S).map e = S := by
  apply Subset.antisymm ((lift_iff e).mpr (Subset.refl _))
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp (h hi)
  exact mem_map.mpr ⟨j,(mem_restrict _ _ _).mpr hi,rfl⟩

noncomputable def Board.slice (B : Board α R n) (e : Fin d ↪ Fin n) : Board α R d where
  fam := univ.filter (fun S => S.map e ∈ B.fam)
  draw S := B.draw (S.map e)
  read a := restrict e (B.read a)
  inside _ h := B.inside _ (mem_filter.mp h).2
  forwards := B.forwards.comp (map_mono e)
  back := (restrict_mono e).comp B.back
  recovered S := by rw [B.recovered,restrict_map]

lemma slice_mass (B : Board α R n) (e : Fin d ↪ Fin n) :
    LubellMass d (B.slice e).fam = intervalMass n B.fam (univ.map e) := by
  unfold LubellMass intervalMass
  refine sum_bij (fun X _ => X.map e) ?_ ?_ ?_ ?_
  · intro X hX
    exact mem_filter.mpr ⟨(mem_filter.mp hX).2,map_subset_map.mpr (subset_univ _)⟩
  · exact fun _ _ _ _ h => map_injective _ h
  · intro Y h
    obtain ⟨hy,hs⟩ := mem_filter.mp h
    exact ⟨restrict e Y,mem_filter.mpr ⟨mem_univ _,by rw [cover_map e hs]; exact hy⟩,
      cover_map e hs⟩
  · intro X _
    rw [card_map,card_map,card_univ,Fintype.card_fin]

lemma map_count (e : Fin d ↪ Fin n) (P : Node d → Prop) (k : ℕ) (S : Family n)
    (h : ∀ X : Node d, X.card = k → ¬P X → X.map e ∈ S) :
    ((missingAt P k).card:ℝ) ≤ (S.card:ℝ) := by
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun X => X.map e) ?_ (map_injective e).injOn
  intro X hX
  obtain ⟨hx,hn⟩ := mem_filter.mp hX
  exact h X (mem_blayer.mp hx) hn

lemma inherit_rich (e : Fin d ↪ Fin n) (P : Node n → Prop) (Q : Node d → Prop)
    (ha : univ.map e ∉ damaged P p γ)
    (he : ∀ X, P (X.map e) → Q X) : Rich Q p γ := by
  intro k hk
  have hn : ¬overfull γ k (missingAt P k) (univ.map e) :=
    fun h => ha (mem_filter.mpr ⟨mem_univ _,k,hk,h⟩)
  unfold overfull at hn
  rw [card_map,card_univ,Fintype.card_fin,not_lt] at hn
  refine le_trans (map_count e _ _ _ ?_) hn
  intro X hx hq
  have hs : X.map e ⊆ univ.map e := map_subset_map.mpr (subset_univ _)
  have hc : (X.map e).card = k := by rw [card_map,hx]
  exact mem_inter.mpr ⟨mem_powersetCard.mpr ⟨hs,hc⟩,
    mem_filter.mpr ⟨mem_blayer.mpr hc,mt (he X) hq⟩⟩

noncomputable def keep (e : Fin d ↪ Fin n) (M : Marks B p δ)
    (ha : univ.map e ∉ damaged M.ok p γ) : Marks (B.slice e) p γ where
  ok X := M.ok (X.map e)
  pick X := M.pick (X.map e)
  small X h := by simpa using M.small _ h
  rich := inherit_rich e _ _ ha (fun _ h => h)
  inside X h := M.inside _ h
  trace X h := by
    change restrict e (B.read _) = X
    rw [M.trace _ h,restrict_map]
  order X Y hX hY h := M.order _ _ hX hY (map_subset_map.mpr h)
  below X hX F hF h := M.below _ hX (F.map e) (mem_filter.mp hF).2 (map_subset_map.mpr h)

def Fresh (B : Board α R n) (e : Fin d ↪ Fin n) (q : ℕ) (X : Node d) :=
  IsPivot n q B.fam (univ.map e) (X.map e)

noncomputable def witnessFor (B : Board α R n) (e : Fin d ↪ Fin n) (q : ℕ) (X : Node d) :=
  if h : Fresh B e q X then Classical.choose h else ∅

variable {e : Fin d ↪ Fin n} {X : Node d}

lemma Fresh.cert (h : Fresh B e q X) :
    PivotWitness n q B.fam (univ.map e) (X.map e) (witnessFor B e q X) := by
  rw [witnessFor,dite_eq_left h]
  exact Classical.choose_spec h

lemma Fresh.size (h : Fresh B e q X) : X.card = q := by simpa using h.cert.1

lemma Fresh.mem (h : Fresh B e q X) : witnessFor B e q X ∈ B.fam := h.cert.2.2.1

lemma Fresh.trace (h : Fresh B e q X) :
    restrict e (witnessFor B e q X) = Xᶜ := by
  obtain ⟨Y,_,hd,he⟩ := h.cert.2.2.2
  rw [he]
  ext i
  have hn : e i ∉ Y := fun hi =>
    disjoint_left.mp hd hi (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  simp [mem_restrict,hn]

lemma Fresh.before (h : Fresh B e q X) {Y : Node d} (hy : Y ⊆ X) :
    Y.map e ⊆ (witnessFor B e q X)ᶜ := by
  rw [lift_iff,restrict_compl,h.trace,compl_compl]
  exact hy

lemma Fresh.after (h : Fresh B e q X) {Y : Node d} (hy : X ⊆ Y) :
    Yᶜ.map e ⊆ witnessFor B e q X := by
  rw [lift_iff,h.trace]
  exact compl_le_compl hy

lemma old_below (M : Marks B.flip q δ) (Y : Node n) (hy : Y ∈ B.fam)
    (U : Node d) (hu : M.ok (U.map e)) (h : U.map e ⊆ Yᶜ) :
    B.draw Y ≤ M.pick (U.map e) := by
  have hh := M.below _ hu Yᶜ (mem_flipped.mpr (by simpa)) h
  change B.draw Yᶜᶜ ≤ _ at hh
  rwa [compl_compl] at hh

noncomputable def gain (e : Fin d ↪ Fin n) (M : Marks B.flip q δ)
    (ha : univ.map e ∉ damaged M.ok q γ)
    (hp : ((npivA n q B.fam (univ.map e)).card:ℝ) ≤ γ*d.choose q) :
    Marks (B.slice e).flip (q+1) γ := by
  let ok (X : Node d) := M.ok (X.map e) ∨ Fresh B e q X
  let W (X : Node d) := B.draw (witnessFor B e q X)
  let pick (X : Node d) : α := if X.card=q then W X else M.pick (X.map e)
  have ho {X : Node d} (h : M.ok (X.map e)) : X.card < q := by
    simpa using M.small _ h
  have h1 {X : Node d} (h : M.ok (X.map e)) : pick X = M.pick (X.map e) :=
    ite_eq_right (ho h).ne
  have h2 {X : Node d} (h : Fresh B e q X) : pick X = W X := ite_eq_left h.size
  refine ⟨ok,pick,?_,?_,?_,?_,?_,?_⟩
  · rintro X (hx|hx)
    · exact (ho hx).trans_le (Nat.le_succ _)
    · rw [hx.size]
      omega
  · intro k hk
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h|rfl
    · exact inherit_rich e M.ok ok ha (fun _ h => Or.inl h) k h
    refine le_trans (map_count e ok _ _ ?_) hp
    intro X hx hn
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨map_subset_map.mpr (subset_univ _),
      by rw [card_map,hx]⟩,fun hf => hn (Or.inr hf)⟩
  · rintro X (hx|hx)
    · rw [h1 hx]; exact M.inside _ hx
    · rw [h2 hx]; exact B.inside _ hx.mem
  · intro X hx
    change (restrict e (B.read (pick X)))ᶜ = X
    rcases hx with hx|hx
    · have ht : (B.read (M.pick (X.map e)))ᶜ = X.map e := M.trace _ hx
      rw [h1 hx,← restrict_compl,ht,restrict_map]
    · rw [h2 hx]
      unfold W
      rw [B.recovered,hx.trace,compl_compl]
  · intro X Y hx hy hxy
    change pick Y ≤ pick X
    rcases hx with hx|hx
    · rw [h1 hx]
      rcases hy with hy|hy
      · rw [h1 hy]
        exact M.order _ _ hx hy (map_subset_map.mpr hxy)
      · rw [h2 hy]
        exact old_below M _ hy.mem X hx (hy.before hxy)
    · have he : Y.card ≤ q := hy.elim (fun h => (ho h).le) (fun h => h.size.le)
      rw [eq_of_subset_of_card_le hxy (he.trans hx.size.ge)]
  · intro X hx F hF h
    change B.draw (Fᶜ.map e) ≤ pick X
    rcases hx with hx|hx
    · rw [h1 hx]
      have hmem : Fᶜ.map e ∈ B.fam := (mem_filter.mp (mem_flipped.mp hF)).2
      apply old_below M _ hmem X hx
      rw [lift_iff,restrict_compl,restrict_map,compl_compl]
      exact h
    · rw [h2 hx]
      exact B.forwards (hx.after h)

def Strong (m k : ℕ) (δ L : ℝ) := ∀ {α : Type} [PartialOrder α] {R : α → Prop}
    {n p q : ℕ} (B : Board α R n), Marks B p δ → Marks B.flip q δ →
    2*m+1 ≤ p+q+k → L < LubellMass n B.fam → Hit α R m

lemma advance {C L : ℝ} (ih : Strong m k γ L) (hL : 0 ≤ L) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hc : ∀ {n : ℕ} (P : Node n → Prop) (p : ℕ), p ≤ m → Rich P p δ →
      LubellMass n (damaged P p γ) ≤ C)
    (P : Marks B p δ) (Q : Marks B.flip q δ) (hp : p ≤ m) (hq : q ≤ m)
    (h : 2*m+1 ≤ p+q+(k+1))
    (hbig : 2*(L+(m+2*(m:ℝ)^2/γ+2*C)) < LubellMass n B.fam)
    (hm : LubellMass n B.fam ≤ 2*LubellMass n (shortSets B.fam)) : Hit α R m := by
  obtain ⟨A,hA,hA',hflex,hint⟩ := select_set hγ hγ' B.fam hq _ _ C L hL
    (hc P.ok p hp P.rich) (hc Q.ok q hq Q.rich) (by linarith)
  obtain ⟨e,he⟩ := pick_range A
  apply ih (B.slice e) (keep e P (by rwa [he])) (gain e Q (by rwa [he]) (by rwa [he]))
  · omega
  rw [slice_mass,he]
  exact hint

lemma terminate_marks {L : ℝ} (P : Marks B p δ) (Q : Marks B.flip q δ)
    (hδ : δ ≤ tolerance m) (hL : m ≤ L) (hm : L < LubellMass n B.fam)
    (h : m < p ∨ m < q) : Hit α R m := by
  have hn : m ≤ n := by
    have he : (m:ℝ) < (n:ℝ)+1 := hL.trans_lt (hm.trans_le (massUpper _))
    exact Nat.le_of_lt_succ (by exact_mod_cast he)
  rcases h with hp|hq
  · exact P.full hδ hp hn
  exact unflip (Q.full hδ hq hn)

lemma strong_exists (m k : ℕ) :
    ∃ δ L : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ tolerance m ∧ (m:ℝ) ≤ L ∧ Strong m k δ L := by
  induction k with
  | zero =>
    let δ := min 1 (tolerance m:ℝ)
    have htol : (0:ℝ) < tolerance m := by unfold tolerance; positivity
    refine ⟨δ,m,lt_min zero_lt_one htol,min_le_left _ _,min_le_right _ _,le_rfl,?_⟩
    intro α _ R n p q B P Q hh h
    exact terminate_marks P Q (min_le_right _ _) le_rfl h (by omega)
  | succ k ih =>
    obtain ⟨γ,L,hγ,h1,h2,h3,hS⟩ := ih
    obtain ⟨η,C,hη,_,hC⟩ := uniform_mass m hγ h1
    let δ := min η γ
    let K := 2*(L+(m+2*(m:ℝ)^2/γ+2*C))
    have hd : δ ≤ γ := min_le_right _ _
    have he : ∀ {n : ℕ} (P : Node n → Prop) (p : ℕ), p ≤ m → Rich P p δ →
        LubellMass n (damaged P p γ) ≤ C := by
      intro n P p hp ha
      exact hC P p hp fun i hi => (ha i hi).trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
    refine ⟨δ,max (m:ℝ) K,lt_min hη hγ,hd.trans h1,hd.trans h2,le_max_left _ _,?_⟩
    intro α _ R n p q B P Q hh h
    by_cases ht : m < p ∨ m < q
    · exact terminate_marks P Q (hd.trans h2) (le_max_left _ _) h ht
    have hL : 0 ≤ L := (Nat.cast_nonneg _).trans h3
    have hgt : K < LubellMass n B.fam := (le_max_right _ _).trans_lt h
    rcases majority B.fam with hs|hs
    · exact advance hS hL hγ h1 he P Q (by omega) (by omega) hh hgt hs
    have hp : Marks B.flip.flip p δ := by rw [flip_twice]; exact P
    have hf : K < LubellMass n B.flip.fam := by
      change K < LubellMass n (flipped B.fam)
      rw [flipped,lubell_compl]
      exact hgt
    exact unflip (advance hS hL hγ h1 he Q hp (by omega) (by omega) (by omega) hf hs)

def plainBoard (f : Family n) : Board (Node n) (· ∈ f) n where
  fam := f
  draw := id
  read := id
  forwards := monotone_id
  back := monotone_id
  recovered _ := rfl
  inside _ h := h

theorem prove_claim_6 : Audit.A3304.claim_6 := by
  intro P _ _ _
  let m := Fintype.card P
  obtain ⟨δ,L,_,_,_,_,hS⟩ := strong_exists m (2*m+1)
  refine ⟨L,fun n f hn => le_of_not_gt ?_⟩
  intro hh
  obtain ⟨ψ,hψ,hord⟩ := hS (plainBoard f) (noMarks _ δ) (noMarks _ δ) (by omega) hh
  obtain ⟨φ,hφ,hord'⟩ := prove_claim_1 P
  let e := (Fintype.equivFin P).toEmbedding
  let g (x : P) := ψ ((φ x).map e)
  have ho (x y : P) : g x ⊆ g y ↔ x ≤ y :=
    (hord _ _).trans (map_subset_map.trans (hord' x y))
  refine hn ⟨g,fun x => hψ _,?_,ho⟩
  intro x y h
  exact le_antisymm ((ho x y).mp h.le) ((ho y x).mp h.ge)

end Sub.S8385
