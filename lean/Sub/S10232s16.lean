import Mathlib
import Audit.A10232
import Audit.A10232s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s16

-- Helper: supportCard equals (filter ne 0).card
private lemma supportCard_eq_card {p : ℕ} (v : Fin p → ℝ) :
    Audit.A10232s16.supportCard v = (Finset.univ.filter fun j : Fin p => v j ≠ 0).card := by
  unfold Audit.A10232s16.supportCard
  rw [show {j : Fin p | v j ≠ 0} = ((Finset.univ.filter fun j : Fin p => v j ≠ 0) : Set (Fin p)) by
    ext j; simp]
  exact Set.ncard_coe_finset _

private lemma ell2Sq_eq_e2 {m : ℕ} (v : Fin m → ℝ) :
    Audit.A10232s16.ell2Sq v = Audit.A10232.e2 v := rfl

private lemma realInner_eq_dot {m : ℕ} (u v : Fin m → ℝ) :
    Audit.A10232s16.realInner u v = u ⬝ᵥ v := rfl

private lemma delta_iff_isLeast {n p S : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (d : ℝ) :
    Audit.A10232.delta X S d → d = Audit.A10232s16.delta X S := by
  intro hd
  have hset : {a : ℝ | Audit.A10232.rip X S a} =
      {a : ℝ | 0 ≤ a ∧ ∀ c : Fin p → ℝ, Audit.A10232s16.supportCard c ≤ S →
        (1 - a) * Audit.A10232s16.ell2Sq c ≤ Audit.A10232s16.ell2Sq (X.mulVec c) ∧
        Audit.A10232s16.ell2Sq (X.mulVec c) ≤ (1 + a) * Audit.A10232s16.ell2Sq c} := by
    ext a
    constructor
    · rintro ⟨ha0, ha⟩
      refine ⟨ha0, fun c hc => ?_⟩
      apply ha c
      refine ⟨Finset.univ.filter fun j => c j ≠ 0, ?_, fun i hi => ?_⟩
      · rwa [← supportCard_eq_card]
      · by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    · rintro ⟨ha0, ha⟩
      refine ⟨ha0, fun c ⟨T, hT, hc⟩ => ?_⟩
      apply ha c
      rw [supportCard_eq_card]
      refine (Finset.card_le_card fun j hj => ?_).trans hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_contra hnot; exact hj (hc j hnot)
  unfold Audit.A10232s16.delta
  rw [← hset]
  exact hd.csInf_eq.symm

private lemma theta_iff_isLeast {n p S T : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (q : ℝ) :
    Audit.A10232.theta X S T q → q = Audit.A10232s16.theta X S T := by
  intro hq
  have hset : {a : ℝ | Audit.A10232.ro X S T a} =
      {a : ℝ | 0 ≤ a ∧ ∀ c d : Fin p → ℝ,
        Audit.A10232s16.supportCard c ≤ S → Audit.A10232s16.supportCard d ≤ T →
        (∀ j : Fin p, c j * d j = 0) →
        |Audit.A10232s16.realInner (X.mulVec c) (X.mulVec d)| ≤
          a * (Real.sqrt (Audit.A10232s16.ell2Sq c) * Real.sqrt (Audit.A10232s16.ell2Sq d))} := by
    ext a
    constructor
    · rintro ⟨ha0, ha⟩
      refine ⟨ha0, fun c d hc hd hdisj => ?_⟩
      let Tc := Finset.univ.filter fun j => c j ≠ 0
      let Td := Finset.univ.filter fun j => d j ≠ 0
      have hTd : Disjoint Tc Td := Finset.disjoint_left.mpr fun j hjc hjd => by
        simp only [Tc, Td, Finset.mem_filter, Finset.mem_univ, true_and] at hjc hjd
        exact mul_ne_zero hjc hjd (hdisj j)
      have hres := ha Tc Td (by rwa [← supportCard_eq_card]) (by rwa [← supportCard_eq_card]) hTd c d
        (fun i hi => by by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
        (fun i hi => by by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
      simpa only [mul_assoc, Audit.A10232.len, realInner_eq_dot, ell2Sq_eq_e2] using hres
    · rintro ⟨ha0, ha⟩
      refine ⟨ha0, fun U W hU hW hUW c d hc hd => ?_⟩
      have hsc : Audit.A10232s16.supportCard c ≤ S := by
        rw [supportCard_eq_card]
        refine (Finset.card_le_card fun j hj => ?_).trans hU
        by_contra hnot; exact (Finset.mem_filter.mp hj).2 (hc j hnot)
      have hsd : Audit.A10232s16.supportCard d ≤ T := by
        rw [supportCard_eq_card]
        refine (Finset.card_le_card fun j hj => ?_).trans hW
        by_contra hnot; exact (Finset.mem_filter.mp hj).2 (hd j hnot)
      have hdisj : ∀ j : Fin p, c j * d j = 0 := fun j => by
        by_cases hj : j ∈ U
        · rw [hd j (Finset.disjoint_left.mp hUW hj), mul_zero]
        · rw [hc j hj, zero_mul]
      have hres := ha c d hsc hsd hdisj
      simpa only [mul_assoc, Audit.A10232.len, realInner_eq_dot, ell2Sq_eq_e2] using hres
  unfold Audit.A10232s16.theta
  rw [← hset]
  exact hq.csInf_eq.symm

private lemma sum_eq_sum_coe16 {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α) (f : α → ℝ)
    (hz : ∀ x, x ∉ T → f x = 0) :
    ∑ x : α, f x = ∑ x : {k : α // k ∈ T}, f x.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ T) (fun x _ hx => hz x hx)]
  exact (Finset.sum_coe_sort T f).symm

-- Direct rank obstruction: if n < k ≤ p and rip X k d, then 1 ≤ d
private lemma rank_obstruction {n p k : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {d : ℝ}
    (hkp : k ≤ p) (hnk : n < k) (hrip : Audit.A10232.rip X k d) : 1 ≤ d := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨T, -, hTcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin p))) (by simpa using hkp)
  let f : ({j : Fin p // j ∈ T} → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun c i => ∑ j : {j : Fin p // j ∈ T}, X i j.1 * c j
      map_add' := fun c₁ c₂ => by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r c => by ext i; simp [Finset.mul_sum]; congr 1; ext j; ring }
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp [hTcard] at hle
    omega
  obtain ⟨c₁, c₂, hfeq, hcne⟩ := Function.not_injective_iff.mp hnot_inj
  let c : {j : Fin p // j ∈ T} → ℝ := c₁ - c₂
  have hc0 : c ≠ 0 := sub_ne_zero.mpr hcne
  have hfc0 : f c = 0 := by rw [map_sub, hfeq, sub_self]
  let v : Fin p → ℝ := fun j => if hj : j ∈ T then c ⟨j, hj⟩ else 0
  have hvsp : Audit.A10232.sparse v k :=
    ⟨T, hTcard.le, fun j hj => by simp [v, hj]⟩
  have hXv : X.mulVec v = 0 := by
    ext i
    have := congr_fun hfc0 i
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    rw [show (X.mulVec v) i = ∑ j : Fin p, X i j * v j from rfl,
        sum_eq_sum_coe16 T _ fun j hj => by simp [v, hj]]
    convert this using 1
    refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by simp [v, hj]
  have hlow := (hrip.2 v hvsp).1
  rw [hXv] at hlow
  simp only [Audit.A10232.e2, dotProduct_zero] at hlow
  have hvpos : 0 < v ⬝ᵥ v := by
    have hex : ∃ j : {j : Fin p // j ∈ T}, c j ≠ 0 := by
      by_contra hall; push_neg at hall; exact hc0 (funext hall)
    obtain ⟨⟨j0, hj0⟩, hne0⟩ := hex
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
      ⟨j0, Finset.mem_univ j0, by simp [v, hj0, mul_self_pos.mpr hne0]⟩
  nlinarith

-- Direct strict cutoff: design X S d q ∧ d + q < 1 → 2*S < n
private lemma strict_cutoff {n p S : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {d q : ℝ}
    (hdes : Audit.A10232.design X S d q) (hdq : d + q < 1) : 2 * S < n := by
  rcases hdes with ⟨hn, hS, h3S, hunit, hd, hq⟩
  have hle : 2 * S ≤ n := by
    by_contra hlt; push_neg at hlt
    have := rank_obstruction X (by omega) hlt hd.1
    linarith [hq.1.1]
  refine lt_of_le_of_ne hle ?_
  intro heq
  -- when 2*S = n, pick disjoint T (card S) and U (card 2S)
  obtain ⟨U, -, hUcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin p))) (by simpa using (by omega : 2 * S ≤ p))
  have hcompl_card : S ≤ Uᶜ.card := by
    have : Uᶜ.card = p - U.card := by simpa using Finset.card_compl U
    omega
  obtain ⟨T, hTUsub, hTcard⟩ := Finset.exists_subset_card_eq hcompl_card
  have hdisj : Disjoint T U :=
    Finset.disjoint_left.mpr fun j hjT hjU => (Finset.mem_compl.mp (hTUsub hjT)) hjU
  -- linear map from U to ℝ^n is injective (since d < 1), hence surjective (since |U| = 2*S = n)
  let f : ({j : Fin p // j ∈ U} → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun c i => ∑ j : {j : Fin p // j ∈ U}, X i j.1 * c j
      map_add' := fun c₁ c₂ => by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have hinj : Function.Injective f := by
    intro c₁ c₂ hfeq
    by_contra hcne
    let c := c₁ - c₂
    let v : Fin p → ℝ := fun j => if hj : j ∈ U then c ⟨j, hj⟩ else 0
    have hvsp : Audit.A10232.sparse v (2 * S) :=
      ⟨U, hUcard.le, fun j hj => by simp [v, hj]⟩
    have hXv : X.mulVec v = 0 := by
      ext i
      have := congr_fun (show f c = 0 by rw [map_sub, hfeq, sub_self]) i
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      rw [show (X.mulVec v) i = ∑ j : Fin p, X i j * v j from rfl,
          sum_eq_sum_coe16 U _ fun j hj => by simp [v, hj]]
      convert this using 1
      refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by simp [v, hj]
    have hlow := (hd.1.2 v hvsp).1
    rw [hXv] at hlow
    simp only [Audit.A10232.e2, dotProduct_zero] at hlow
    have hex : ∃ j : {j : Fin p // j ∈ U}, c j ≠ 0 := by
      by_contra hall; push_neg at hall; exact hcne (sub_eq_zero.mp (funext hall))
    obtain ⟨⟨j0, hj0⟩, hne0⟩ := hex
    have hvpos : 0 < v ⬝ᵥ v := Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
      ⟨j0, Finset.mem_univ j0, by simp [v, hj0, mul_self_pos.mpr hne0]⟩
    nlinarith [hq.1.1]
  have hsurj : Function.Surjective f := by
    have hdim : Module.finrank ℝ ({j : Fin p // j ∈ U} → ℝ) = Module.finrank ℝ (Fin n → ℝ) := by
      simp [hUcard, heq]
    exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim |>.mp hinj
  -- pick t0 ∈ T, x = e_{t0}
  obtain ⟨t0, ht0⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let x : Fin p → ℝ := Pi.single t0 1
  have hxon : Audit.A10232.onSet x T := fun j hj => by
    have : j ≠ t0 := fun h => hj (h ▸ ht0)
    simp [x, this]
  obtain ⟨c, hc⟩ := hsurj (X.mulVec x)
  let y : Fin p → ℝ := fun j => if hj : j ∈ U then c ⟨j, hj⟩ else 0
  have hyon : Audit.A10232.onSet y U := fun j hj => by simp [y, hj]
  have hXy : X.mulVec y = X.mulVec x := by
    ext i
    have := congr_fun hc i
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [show (X.mulVec y) i = ∑ j : Fin p, X i j * y j from rfl,
        sum_eq_sum_coe16 U _ fun j hj => by simp [y, hj]]
    convert this using 1
    refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by simp [y, hj]
  have hro := hq.1.2 T U hTcard.le hUcard.le hdisj x y hxon hyon
  rw [hXy] at hro
  have hxx : Audit.A10232.e2 x = 1 := by
    simp [Audit.A10232.e2, x, dotProduct, Pi.single_apply]
  have hXx : (X.mulVec x) ⬝ᵥ (X.mulVec x) = 1 := by
    have : X.mulVec x = X.col t0 := by ext i; simp [x, Matrix.mulVec_single, Matrix.col]
    rw [this]; exact hunit t0
  have hylb : (1 - d) * Audit.A10232.e2 y ≤ 1 := by
    have := (hd.1.2 y ⟨U, hUcard.le, hyon⟩).1
    rw [hXy] at this
    simpa [Audit.A10232.e2, hXx] using this
  have hlenx : Audit.A10232.len x = 1 := by simp [Audit.A10232.len, hxx]
  have hleny_le : Audit.A10232.len y ≤ 1 / Real.sqrt (1 - d) := by
    have h1d : 0 < 1 - d := by linarith [hq.1.1]
    have he2y : Audit.A10232.e2 y ≤ 1 / (1 - d) := by
      rw [le_div_iff₀ h1d]; linarith
    unfold Audit.A10232.len
    calc Real.sqrt (Audit.A10232.e2 y) ≤ Real.sqrt (1 / (1 - d)) := Real.sqrt_le_sqrt he2y
      _ = 1 / Real.sqrt (1 - d) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [hXx, hlenx, mul_one, abs_of_pos one_pos] at hro
  have h1d_pos : 0 < 1 - d := by linarith [hq.1.1]
  have hq_ge : Real.sqrt (1 - d) ≤ q := by
    have h := hro.trans (mul_le_mul_of_nonneg_left hleny_le hq.1.1)
    have hs : 0 < Real.sqrt (1 - d) := Real.sqrt_pos.mpr h1d_pos
    rw [mul_one_div, le_div_iff₀ hs] at h
    linarith
  have hsq : 1 - d ≤ q ^ 2 := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg _) hq_ge
    simpa [Real.mul_self_sqrt h1d_pos.le, sq] using this
  have hq_lt1 : q < 1 := by linarith [hd.1.1]
  nlinarith [hq.1.1, hq_lt1, hdq, hsq]

private lemma e2_nonneg16 {m : ℕ} (v : Fin m → ℝ) : 0 ≤ Audit.A10232.e2 v := by
  unfold Audit.A10232.e2 dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma e2_mulVec_le16 {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (v : Fin p → ℝ) :
    Audit.A10232.e2 (X.mulVec v) ≤ (∑ i : Fin n, ∑ j : Fin p, (X i j) ^ 2) * Audit.A10232.e2 v := by
  unfold Audit.A10232.e2 dotProduct; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p)) (fun j => X i j) v
  have h2 : (X.mulVec v) i * (X.mulVec v) i = (∑ j : Fin p, X i j * v j) ^ 2 := by
    simp [Matrix.mulVec, dotProduct, sq]
  have h3 : (∑ j : Fin p, v j ^ 2) = ∑ j : Fin p, v j * v j := Finset.sum_congr rfl fun j _ => sq (v j)
  rw [h2, ← h3]; exact h1

private lemma rip_nonempty_bdd {n p S : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    BddBelow {a : ℝ | Audit.A10232.rip X S a} ∧ {a : ℝ | Audit.A10232.rip X S a}.Nonempty := by
  refine ⟨⟨0, fun a ha => ha.1⟩, ?_⟩
  let d0 : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin p, (X i j) ^ 2
  refine ⟨d0, by positivity, fun v _ => ⟨?_, ?_⟩⟩
  · have h1 : 1 - d0 ≤ 0 := by
      have : 0 ≤ ∑ i : Fin n, ∑ j : Fin p, (X i j) ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      linarith
    have hv := e2_nonneg16 v
    have hXv := e2_nonneg16 (X.mulVec v)
    nlinarith
  · have hcs := e2_mulVec_le16 X v
    have hv := e2_nonneg16 v
    nlinarith

private lemma ro_nonempty_bdd {n p S T : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    BddBelow {a : ℝ | Audit.A10232.ro X S T a} ∧ {a : ℝ | Audit.A10232.ro X S T a}.Nonempty := by
  refine ⟨⟨0, fun a ha => ha.1⟩, ?_⟩
  let B : ℝ := ∑ i : Fin n, ∑ j : Fin p, (X i j) ^ 2
  refine ⟨B, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _,
    fun _ _ _ _ _ x y _ _ => ?_⟩
  have hcs1 : Audit.A10232.e2 (X.mulVec x) ≤ B * Audit.A10232.e2 x := e2_mulVec_le16 X x
  have hcs2 : Audit.A10232.e2 (X.mulVec y) ≤ B * Audit.A10232.e2 y := e2_mulVec_le16 X y
  have hdot : |(X.mulVec x) ⬝ᵥ (X.mulVec y)| ≤
      Audit.A10232.len (X.mulVec x) * Audit.A10232.len (X.mulVec y) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (X.mulVec x) (X.mulVec y)
    have h1 : (∑ i : Fin n, (X.mulVec x) i ^ 2) = Audit.A10232.e2 (X.mulVec x) :=
      Finset.sum_congr rfl fun i _ => sq _
    have h2 : (∑ i : Fin n, (X.mulVec y) i ^ 2) = Audit.A10232.e2 (X.mulVec y) :=
      Finset.sum_congr rfl fun i _ => sq _
    rw [h1, h2] at hsq
    have hB := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (e2_nonneg16 (X.mulVec x))] at hB
  have hBnn : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  calc |(X.mulVec x) ⬝ᵥ (X.mulVec y)|
      ≤ Audit.A10232.len (X.mulVec x) * Audit.A10232.len (X.mulVec y) := hdot
    _ ≤ (Real.sqrt B * Audit.A10232.len x) * (Real.sqrt B * Audit.A10232.len y) := by
        apply mul_le_mul
        · simpa [Audit.A10232.len, Real.sqrt_mul hBnn] using Real.sqrt_le_sqrt hcs1
        · simpa [Audit.A10232.len, Real.sqrt_mul hBnn] using Real.sqrt_le_sqrt hcs2
        · exact Real.sqrt_nonneg _
        · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = B * Audit.A10232.len x * Audit.A10232.len y := by
        have hsqB := Real.mul_self_sqrt hBnn
        calc Real.sqrt B * Audit.A10232.len x * (Real.sqrt B * Audit.A10232.len y)
            = (Real.sqrt B * Real.sqrt B) * Audit.A10232.len x * Audit.A10232.len y := by ring
          _ = B * Audit.A10232.len x * Audit.A10232.len y := by rw [hsqB]

private lemma isLeast_sInf_rip {n p S : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Audit.A10232.delta X S (sInf {a : ℝ | Audit.A10232.rip X S a}) := by
  have ⟨hbdd, hne⟩ := rip_nonempty_bdd (S := S) X
  refine ⟨⟨le_csInf hne fun a ha => ha.1, fun v hv => ⟨?_, ?_⟩⟩, fun b hb => csInf_le hbdd hb⟩
  · by_cases hv0 : Audit.A10232.e2 v = 0
    · rw [hv0, mul_zero]; exact e2_nonneg16 (X.mulVec v)
    · have hvpos : 0 < Audit.A10232.e2 v := lt_of_le_of_ne (e2_nonneg16 v) (Ne.symm hv0)
      have hbd : 1 - Audit.A10232.e2 (X.mulVec v) / Audit.A10232.e2 v ≤
          sInf {a : ℝ | Audit.A10232.rip X S a} :=
        le_csInf hne fun a ha => by
          have := (le_div_iff₀ hvpos).mpr (ha.2 v hv).1; linarith
      exact (le_div_iff₀ hvpos).mp (by linarith)
  · by_cases hv0 : Audit.A10232.e2 v = 0
    · rw [hv0, mul_zero]
      obtain ⟨a, ha⟩ := hne; have := (ha.2 v hv).2; rwa [hv0, mul_zero] at this
    · have hvpos : 0 < Audit.A10232.e2 v := lt_of_le_of_ne (e2_nonneg16 v) (Ne.symm hv0)
      have hbd : Audit.A10232.e2 (X.mulVec v) / Audit.A10232.e2 v - 1 ≤
          sInf {a : ℝ | Audit.A10232.rip X S a} :=
        le_csInf hne fun a ha => by
          have := (div_le_iff₀ hvpos).mpr (ha.2 v hv).2; linarith
      exact (div_le_iff₀ hvpos).mp (by linarith)

private lemma isLeast_sInf_ro {n p S T : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Audit.A10232.theta X S T (sInf {a : ℝ | Audit.A10232.ro X S T a}) := by
  have ⟨hbdd, hne⟩ := ro_nonempty_bdd (S := S) (T := T) X
  refine ⟨⟨le_csInf hne fun a ha => ha.1, fun U W hU hW hUW x y hx hy => ?_⟩, fun b hb => csInf_le hbdd hb⟩
  by_cases hxy0 : Audit.A10232.len x * Audit.A10232.len y = 0
  · obtain ⟨a, ha⟩ := hne
    have := ha.2 U W hU hW hUW x y hx hy
    rw [mul_assoc, hxy0, mul_zero] at this ⊢; exact this
  · have hpos : 0 < Audit.A10232.len x * Audit.A10232.len y :=
      lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hxy0)
    have hbd : |(X.mulVec x) ⬝ᵥ (X.mulVec y)| / (Audit.A10232.len x * Audit.A10232.len y) ≤
        sInf {a : ℝ | Audit.A10232.ro X S T a} :=
      le_csInf hne fun a ha => by
        rw [div_le_iff₀ hpos]
        simpa [mul_assoc] using ha.2 U W hU hW hUW x y hx hy
    have := (div_le_iff₀ hpos).mp hbd
    simpa [mul_assoc] using this

theorem solution : Audit.A10232.claim_16 ↔ Audit.A10232s16.claim_1 := by
  constructor
  · intro h n p S X hn hnp h3S hunit
    have hunit' : Audit.A10232.unitCols X := fun j => by
      have hj := hunit j
      unfold Audit.A10232s16.columnNorm at hj
      have hsq : Audit.A10232s16.ell2Sq (fun i : Fin n => X i j) = 1 := by
        have h1 : Real.sqrt (Audit.A10232s16.ell2Sq (fun i : Fin n => X i j)) ^ 2 = 1 ^ 2 :=
          congr_arg (fun x => x ^ 2) hj
        have hnn : 0 ≤ Audit.A10232s16.ell2Sq (fun i : Fin n => X i j) :=
          Finset.sum_nonneg fun i _ => mul_self_nonneg (X i j)
        rw [Real.sq_sqrt hnn, one_pow] at h1
        exact h1
      exact hsq
    have hδ := isLeast_sInf_rip (S := 2 * S) X
    have hθ := isLeast_sInf_ro (S := S) (T := 2 * S) X
    have hd_eq : sInf {a : ℝ | Audit.A10232.rip X (2 * S) a} = Audit.A10232s16.delta X (2 * S) :=
      delta_iff_isLeast X _ hδ
    have hq_eq : sInf {a : ℝ | Audit.A10232.ro X S (2 * S) a} = Audit.A10232s16.theta X S (2 * S) :=
      theta_iff_isLeast X _ hθ
    rw [hd_eq] at hδ
    rw [hq_eq] at hθ
    refine ⟨fun hgt => h.1 X S _ (by omega) hδ hgt, fun hdq => ?_⟩
    by_cases hS0 : S = 0
    · omega
    · exact h.2 X S _ _ ⟨hn, Nat.pos_of_ne_zero hS0, h3S, hunit', hδ, hθ⟩ hdq
  · intro h
    refine ⟨fun {n p} X S d h2S hd hn2S => ?_, fun {n p} X S d q hdes hdq => ?_⟩
    · exact rank_obstruction X h2S hn2S hd.1
    · rcases hdes with ⟨hn, hS, h3S, hunit, hd, hq⟩
      by_cases hnp : n < p
      · have hunit' : ∀ j : Fin p, Audit.A10232s16.columnNorm X j = 1 := fun j => by
          unfold Audit.A10232s16.columnNorm
          have : Audit.A10232s16.ell2Sq (fun i : Fin n => X i j) = 1 := hunit j
          rw [this, Real.sqrt_one]
        have hd_eq := delta_iff_isLeast X d hd
        have hq_eq := theta_iff_isLeast X q hq
        exact (h n p S X hn hnp h3S hunit').2 (by rwa [← hd_eq, ← hq_eq])
      · omega

end Sub.S10232s16
