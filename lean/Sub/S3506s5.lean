import Mathlib
import Audit.A3506
import Audit.A3506s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3506s5

private theorem ite_zero_congr {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    {a b : ℝ} (hpq : p ↔ q) (hab : p → a = b) :
    (@ite ℝ p dp a 0) = (@ite ℝ q dq b 0) := by
  cases dp with
  | isFalse hnp =>
    cases dq with
    | isFalse _ => rfl
    | isTrue hq => exact nomatch hnp (hpq.mpr hq)
  | isTrue hp =>
    cases dq with
    | isFalse hnq => exact nomatch hnq (hpq.mp hp)
    | isTrue _ => exact hab hp

private theorem card_filter_add_not {α : Type} [DecidableEq α]
    (s : Finset α) (P : α → Prop) [DecidablePred P] [DecidablePred (fun x => ¬ P x)] :
    (s.filter P).card + (s.filter (fun x => ¬ P x)).card = s.card := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro q s hq ih
    have hq1 : q ∉ s.filter P := fun h => hq (Finset.mem_filter.mp h).1
    have hq2 : q ∉ s.filter (fun x => ¬ P x) := fun h => hq (Finset.mem_filter.mp h).1
    by_cases hp : P q <;>
      simp [Finset.filter_insert, hq, hp, hq1, hq2] <;>
      omega

private theorem prod_bool_eq {k l : ℕ} (M : Fin k → Fin l → Bool) (p : ℝ) :
    (∏ i : Fin k, ∏ j : Fin l, (if M i j then p else 1 - p)) =
      p ^ (Finset.univ.filter (fun q : Fin k × Fin l => M q.1 q.2 = true)).card *
      (1 - p) ^ (Finset.univ.filter (fun q : Fin k × Fin l => ¬ (M q.1 q.2 = true))).card := by
  rw [← Fintype.prod_prod_type (fun q : Fin k × Fin l => if M q.1 q.2 then p else 1 - p)]
  have hgen : ∀ s : Finset (Fin k × Fin l),
      (∏ q ∈ s, (if M q.1 q.2 then p else 1 - p)) =
        p ^ (s.filter (fun q => M q.1 q.2 = true)).card *
        (1 - p) ^ (s.filter (fun q => ¬ (M q.1 q.2 = true))).card := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro q s hq ih
      have hq1 : q ∉ s.filter (fun r => M r.1 r.2 = true) :=
        fun h => hq (Finset.mem_filter.mp h).1
      have hq2 : q ∉ s.filter (fun r => ¬ (M r.1 r.2 = true)) :=
        fun h => hq (Finset.mem_filter.mp h).1
      rw [Finset.prod_insert hq, ih]
      cases hm : M q.1 q.2 <;>
        simp [Finset.filter_insert, hq, hm, hq1, hq2, pow_succ] <;>
        ring
  exact hgen Finset.univ

private theorem two_mul_log_div_le_one {m : ℕ} (hm : 2 ≤ m) :
    2 * (1 : ℝ) * Real.log (m : ℝ) / (m : ℝ) ≤ 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hexp_quarter : (m : ℝ) / 4 + 1 ≤ Real.exp ((m : ℝ) / 4) :=
    Real.add_one_le_exp ((m : ℝ) / 4)
  have hexp_half : Real.exp ((m : ℝ) / 2) =
      Real.exp ((m : ℝ) / 4) * Real.exp ((m : ℝ) / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hm_le_exp : (m : ℝ) ≤ Real.exp ((m : ℝ) / 2) := by
    have h1 : 0 ≤ Real.exp ((m : ℝ) / 4) - ((m : ℝ) / 4 + 1) :=
      sub_nonneg.mpr hexp_quarter
    have h2 : 0 ≤ Real.exp ((m : ℝ) / 4) + ((m : ℝ) / 4 + 1) := by
      have hexp_pos := Real.exp_pos ((m : ℝ) / 4)
      linarith
    have h3 : 0 ≤ (Real.exp ((m : ℝ) / 4) - ((m : ℝ) / 4 + 1)) *
        (Real.exp ((m : ℝ) / 4) + ((m : ℝ) / 4 + 1)) := mul_nonneg h1 h2
    have h4 : 0 ≤ ((m : ℝ) / 4 - 1) * ((m : ℝ) / 4 - 1) := mul_self_nonneg _
    have h3' : ((m : ℝ) / 4 + 1) * ((m : ℝ) / 4 + 1) ≤ Real.exp ((m : ℝ) / 2) := by
      have h_eq : Real.exp ((m : ℝ) / 2) - ((m : ℝ) / 4 + 1) * ((m : ℝ) / 4 + 1) =
          (Real.exp ((m : ℝ) / 4) - ((m : ℝ) / 4 + 1)) *
          (Real.exp ((m : ℝ) / 4) + ((m : ℝ) / 4 + 1)) := by
        rw [hexp_half]
        ring
      linarith
    have h4' : (m : ℝ) ≤ ((m : ℝ) / 4 + 1) * ((m : ℝ) / 4 + 1) := by
      have h_eq : ((m : ℝ) / 4 + 1) * ((m : ℝ) / 4 + 1) - (m : ℝ) =
          ((m : ℝ) / 4 - 1) * ((m : ℝ) / 4 - 1) := by
        ring
      linarith
    linarith
  have hlog : Real.log (m : ℝ) ≤ (m : ℝ) / 2 := by
    calc Real.log (m : ℝ)
        ≤ Real.log (Real.exp ((m : ℝ) / 2)) := Real.log_le_log hm_pos hm_le_exp
      _ = (m : ℝ) / 2 := Real.log_exp ((m : ℝ) / 2)
  have hmul_eq : (m : ℝ) * (2 * (1 : ℝ) * Real.log (m : ℝ) / (m : ℝ)) =
      2 * Real.log (m : ℝ) := by
    field_simp [ne_of_gt hm_pos]
  nlinarith [hm_pos, hmul_eq, hlog]

private theorem bipProb_congr {k₁ k₂ l : ℕ} {d₁ : Fin k₁ → ℕ} {d₂ : Fin k₂ → ℕ}
    {p₁ p₂ : ℝ} (hk : k₁ = k₂) (hp : p₁ = p₂)
    (hd : ∀ i : Fin k₁, d₁ i = d₂ (Fin.cast hk i)) :
    Audit.A3506.bipProb (k := k₁) (l := l) (fun B => ∃ w : ∀ i, Fin (d₁ i) → Fin l,
        (∀ i j, B i (w i j) = true) ∧
        ∀ (i i' : Fin k₁) (j : Fin (d₁ i)) (j' : Fin (d₁ i')),
          w i j = w i' j' → i = i' ∧ j.val = j'.val) p₁ =
      Audit.A3506.bipProb (k := k₂) (l := l) (fun B => ∃ w : ∀ i, Fin (d₂ i) → Fin l,
        (∀ i j, B i (w i j) = true) ∧
        ∀ (i i' : Fin k₂) (j : Fin (d₂ i)) (j' : Fin (d₂ i')),
          w i j = w i' j' → i = i' ∧ j.val = j'.val) p₂ := by
  subst hk
  subst hp
  have hd_eq : d₁ = d₂ := funext hd
  subst hd_eq
  rfl

private theorem sum_fin_cast {n₁ n₂ : ℕ} (hn : n₁ = n₂) (g : Fin n₂ → ℕ) :
    (Finset.univ : Finset (Fin n₁)).sum (fun i => g (Fin.cast hn i)) =
      (Finset.univ : Finset (Fin n₂)).sum g := by
  subst hn
  rfl

private theorem bipProb_eq_starEventProbability
    {k l : ℕ} {d : Fin k → ℕ} {A B : Finset ℕ} {a : Fin k → ℕ} {p : ℝ}
    (hA : A = (Finset.univ : Finset (Fin k)).image a)
    (hAcard : A.card = k)
    (hBcard : B.card = l) :
    Audit.A3506.bipProb (k := k) (l := l) (fun M => ∃ w : ∀ i, Fin (d i) → Fin l,
        (∀ i j, M i (w i j) = true) ∧
        ∀ (i i' : Fin k) (j : Fin (d i)) (j' : Fin (d i')),
          w i j = w i' j' → i = i' ∧ j.val = j'.val) p =
      Audit.A3506s5.starEventProbability k d A B a p := by
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne
    have himg : (Finset.univ : Finset (Fin k)).image a =
        ((Finset.univ : Finset (Fin k)).erase i).image a := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
      constructor
      · rintro ⟨m, rfl⟩
        rcases eq_or_ne m i with rfl | hm
        · exact ⟨j, Ne.symm hne, hij.symm⟩
        · exact ⟨m, hm, rfl⟩
      · rintro ⟨m, _, rfl⟩
        exact ⟨m, rfl⟩
    have hle : ((Finset.univ : Finset (Fin k)).image a).card ≤ k - 1 := by
      rw [himg]
      calc (((Finset.univ : Finset (Fin k)).erase i).image a).card
          ≤ ((Finset.univ : Finset (Fin k)).erase i).card := Finset.card_image_le
        _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    have hk : k ≤ k - 1 := by
      calc k = A.card := hAcard.symm
        _ = ((Finset.univ : Finset (Fin k)).image a).card := by rw [hA]
        _ ≤ k - 1 := hle
    have hi2 := i.2
    omega
  have hB_card_eq : Fintype.card (Fin l) = Fintype.card B := by
    simp [hBcard]
  let β : Fin l ≃ B := Fintype.equivOfCardEq hB_card_eq
  let pairMap : Fin k × Fin l → ℕ × ℕ := fun q => (a q.1, (β q.2).1)
  have hpair_inj : Function.Injective pairMap := by
    intro q₁ q₂ hq
    have h1 : a q₁.1 = a q₂.1 := congrArg Prod.fst hq
    have h2 : (β q₁.2).1 = (β q₂.2).1 := congrArg Prod.snd hq
    exact Prod.ext (ha_inj h1) (β.injective (Subtype.ext h2))
  let toEdge : (Fin k → Fin l → Bool) → Finset (ℕ × ℕ) := fun M =>
    (Finset.univ.filter (fun q : Fin k × Fin l => M q.1 q.2 = true)).image pairMap
  let fromEdge : Finset (ℕ × ℕ) → (Fin k → Fin l → Bool) := fun E i j =>
    decide ((a i, (β j).1) ∈ E)
  have hto_subset : ∀ M, toEdge M ⊆ A.product B := by
    intro M xy hxy
    rcases Finset.mem_image.mp hxy with ⟨q, _, rfl⟩
    change pairMap q ∈ A ×ˢ B
    rw [Finset.mem_product]
    refine ⟨?_, (β q.2).2⟩
    rw [hA]
    exact Finset.mem_image.mpr ⟨q.1, Finset.mem_univ _, rfl⟩
  have hfrom_to : ∀ M, fromEdge (toEdge M) = M := by
    intro M
    ext i j
    dsimp only [fromEdge]
    cases hm : M i j
    · apply decide_eq_false
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨q, hq, heq⟩
      have hqi : q = (i, j) := hpair_inj heq
      rw [hqi] at hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm] at hq
      cases hq
    · apply decide_eq_true
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
  have hto_inj : Function.Injective toEdge := by
    intro M₁ M₂ h
    have h' := congrArg fromEdge h
    simpa only [hfrom_to] using h'
  have hto_from : ∀ E, E ⊆ A.product B → toEdge (fromEdge E) = E := by
    intro E hE
    ext ⟨x, y⟩
    simp only [toEdge, fromEdge, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq, heq⟩
      rw [← heq]
      exact of_decide_eq_true hq
    · intro hxy
      have hAB := Finset.mem_product.mp (hE hxy)
      have hxA : x ∈ (Finset.univ : Finset (Fin k)).image a := by rw [← hA]; exact hAB.1
      rcases Finset.mem_image.mp hxA with ⟨i, _, rfl⟩
      let j : Fin l := β.symm ⟨y, hAB.2⟩
      have hj : (β j).1 = y := congrArg Subtype.val (β.apply_symm_apply ⟨y, hAB.2⟩)
      refine ⟨(i, j), decide_eq_true ?_, ?_⟩
      · change (a i, (β j).1) ∈ E
        rw [hj]
        exact hxy
      · change (a i, (β j).1) = (a i, y)
        rw [hj]
  have hpowerset_eq : (A.product B).powerset =
      (Finset.univ : Finset (Fin k → Fin l → Bool)).image toEdge := by
    ext E
    simp only [Finset.mem_powerset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hE
      exact ⟨fromEdge E, hto_from E hE⟩
    · rintro ⟨M, rfl⟩
      exact hto_subset M
  have hweight : ∀ M : Fin k → Fin l → Bool,
      (∏ i : Fin k, ∏ j : Fin l, (if M i j then p else 1 - p)) =
        p ^ (toEdge M).card * (1 - p) ^ ((A.product B).card - (toEdge M).card) := by
    intro M
    rw [prod_bool_eq M p]
    have hcard_to : (toEdge M).card =
        (Finset.univ.filter (fun q : Fin k × Fin l => M q.1 q.2 = true)).card :=
      Finset.card_image_of_injective _ hpair_inj
    have hcard_univ : (A.product B).card =
        (Finset.univ : Finset (Fin k × Fin l)).card := by
      change (A ×ˢ B).card = (Finset.univ : Finset (Fin k × Fin l)).card
      rw [Finset.card_product, hAcard, hBcard, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    have hsplit := card_filter_add_not (Finset.univ : Finset (Fin k × Fin l))
      (fun q => M q.1 q.2 = true)
    rw [hcard_to, hcard_univ]
    have hsub : (Finset.univ : Finset (Fin k × Fin l)).card -
        (Finset.univ.filter (fun q : Fin k × Fin l => M q.1 q.2 = true)).card =
        (Finset.univ.filter (fun q : Fin k × Fin l => ¬ (M q.1 q.2 = true))).card := by
      omega
    rw [hsub]
  have hevent : ∀ M : Fin k → Fin l → Bool,
      (∃ w : ∀ i, Fin (d i) → Fin l,
          (∀ i j, M i (w i j) = true) ∧
          ∀ (i i' : Fin k) (j : Fin (d i)) (j' : Fin (d i')),
            w i j = w i' j' → i = i' ∧ j.val = j'.val) ↔
        Audit.A3506s5.hasVertexDisjointStars d B a (toEdge M) := by
    intro M
    unfold Audit.A3506s5.hasVertexDisjointStars
    constructor
    · rintro ⟨w, hwM, hw_inj⟩
      refine ⟨fun i => (Finset.univ : Finset (Fin (d i))).image (fun j => (β (w i j)).1),
        ?_, ?_, ?_, ?_⟩
      · intro i b hb
        rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
        exact (β (w i j)).2
      · intro i
        have h_inj_i : Function.Injective (fun j : Fin (d i) => (β (w i j)).1) := by
          intro j₁ j₂ hj
          have hw : w i j₁ = w i j₂ := β.injective (Subtype.ext hj)
          exact Fin.ext (hw_inj i i j₁ j₂ hw).2
        rw [Finset.card_image_of_injective _ h_inj_i, Finset.card_fin]
      · intro i i' hne
        rw [Finset.disjoint_left]
        intro b hbi hbi'
        rcases Finset.mem_image.mp hbi with ⟨j, _, rfl⟩
        rcases Finset.mem_image.mp hbi' with ⟨j', _, hbj'⟩
        have hw : w i j = w i' j' := β.injective (Subtype.ext hbj'.symm)
        exact hne (hw_inj i i' j j' hw).1
      · intro i b hb
        rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
        exact Finset.mem_image.mpr
          ⟨(i, w i j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwM i j⟩, rfl⟩
    · rintro ⟨S, hSub, hCard, hDisj, hMem⟩
      have hScard_eq : ∀ i : Fin k, Fintype.card (Fin (d i)) = Fintype.card (S i) := by
        intro i
        simp [hCard i]
      let e_i : ∀ i : Fin k, Fin (d i) ≃ S i := fun i => Fintype.equivOfCardEq (hScard_eq i)
      let w : ∀ i : Fin k, Fin (d i) → Fin l := fun i j =>
        β.symm ⟨(e_i i j).1, hSub i (e_i i j).2⟩
      refine ⟨w, ?_, ?_⟩
      · intro i j
        have h_edge : (a i, (e_i i j).1) ∈ toEdge M := hMem i (e_i i j).1 (e_i i j).2
        have h_beta : (β (w i j)).1 = (e_i i j).1 :=
          congrArg Subtype.val (β.apply_symm_apply ⟨(e_i i j).1, hSub i (e_i i j).2⟩)
        have h_edge' : (a i, (β (w i j)).1) ∈ toEdge M := by
          rw [h_beta]
          exact h_edge
        have h_from : fromEdge (toEdge M) i (w i j) = true := decide_eq_true h_edge'
        rwa [hfrom_to M] at h_from
      · intro i i' j j' hw
        have h_beta_val : (e_i i j).1 = (e_i i' j').1 := by
          have h1 := congrArg (fun x => (β x).1) hw
          have hb1 : (β (w i j)).1 = (e_i i j).1 :=
            congrArg Subtype.val (β.apply_symm_apply ⟨(e_i i j).1, hSub i (e_i i j).2⟩)
          have hb2 : (β (w i' j')).1 = (e_i i' j').1 :=
            congrArg Subtype.val (β.apply_symm_apply ⟨(e_i i' j').1, hSub i' (e_i i' j').2⟩)
          rw [hb1, hb2] at h1
          exact h1
        have hi : i = i' := by
          by_contra hne
          have hmem' : (e_i i j).1 ∈ S i' := by
            rw [h_beta_val]
            exact (e_i i' j').2
          exact Finset.disjoint_left.mp (hDisj i i' hne) (e_i i j).2 hmem'
        refine ⟨hi, ?_⟩
        rcases hi with rfl
        have hj : j = j' := (e_i i).injective (Subtype.ext h_beta_val)
        exact congrArg Fin.val hj
  have hto_injOn : ((Finset.univ : Finset (Fin k → Fin l → Bool)) : Set _).InjOn toEdge := by
    intro M₁ _ M₂ _ h
    exact hto_inj h
  unfold Audit.A3506.bipProb Audit.A3506s5.starEventProbability
  dsimp only
  rw [Finset.sum_filter, hpowerset_eq, Finset.sum_image hto_injOn]
  refine Finset.sum_congr rfl ?_
  intro M _
  exact ite_zero_congr (hevent M) (fun _ => hweight M)

theorem solution : Audit.A3506.claim_5 ↔ Audit.A3506s5.claim_1 := by
  constructor
  · intro h5 Δ k p d A B a h_ev
    have h5_hyp :
        (∀ᶠ n in Filter.atTop,
          (∀ i, 0 < d n i ∧ d n i ≤ Δ n) ∧ (∑ i, d n i) = n ∧ 2 ≤ n ∧
          2 * (Δ n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤ p n ∧ 0 ≤ p n ∧ p n ≤ 1) ∧
          Filter.Tendsto (fun n : ℕ => n) Filter.atTop Filter.atTop := by
      refine ⟨?_, Filter.tendsto_id⟩
      filter_upwards [h_ev, Filter.eventually_ge_atTop 2] with l hl hl2
      rcases hl with ⟨_, _, hpos, hle, hsum, _, _, _, _, hp0, hp1, hplog⟩
      exact ⟨fun i => ⟨hpos i, hle i⟩, hsum, hl2, hplog, hp0, hp1⟩
    have ht5 := h5 Δ (fun n => n) k d p h5_hyp
    have heq : ∀ᶠ l in Filter.atTop,
        Audit.A3506.bipProb (k := k l) (l := l) (fun B => ∃ w : ∀ i, Fin (d l i) → Fin l,
            (∀ i j, B i (w i j) = true) ∧
            ∀ (i i' : Fin (k l)) (j : Fin (d l i)) (j' : Fin (d l i')),
              w i j = w i' j' → i = i' ∧ j.val = j'.val) (p l) =
          Audit.A3506s5.starEventProbability (k l) (d l) (A l) (B l) (a l) (p l) := by
      filter_upwards [h_ev] with l hl
      rcases hl with ⟨_, _, _, _, _, hA, hAcard, _, hBcard, _, _, _⟩
      exact bipProb_eq_starEventProbability hA hAcard hBcard
    exact ht5.congr' heq
  · intro h1 Δ l k d p ⟨hev, hl_tendsto⟩
    let f : ℕ → ℝ := fun n =>
      Audit.A3506.bipProb (k := k n) (l := l n) (fun B => ∃ w : ∀ i, Fin (d n i) → Fin (l n),
          (∀ i j, B i (w i j) = true) ∧
          ∀ (i i' : Fin (k n)) (j : Fin (d n i)) (j' : Fin (d n i')),
            w i j = w i' j' → i = i' ∧ j.val = j'.val) (p n)
    change Filter.Tendsto f Filter.atTop (nhds 1)
    rw [Metric.tendsto_atTop]
    by_contra h_not
    push_neg at h_not
    rcases h_not with ⟨ε, hε, h_bad⟩
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
    have h_bound : ∀ B : ℕ, ∃ M : ℕ, ∀ n ≥ M, B ≤ l n :=
      fun B => Filter.eventually_atTop.mp (hl_tendsto (Filter.eventually_ge_atTop B))
    let nextIdx (B : ℕ) : ℕ :=
      Classical.choose (h_bad (max N₀ (Classical.choose (h_bound B))))
    have hnext_ge_N₀ : ∀ B : ℕ, N₀ ≤ nextIdx B := fun B =>
      le_trans (le_max_left _ _)
        (Classical.choose_spec (h_bad (max N₀ (Classical.choose (h_bound B))))).1
    have hnext_ge_B : ∀ B : ℕ, B ≤ l (nextIdx B) := fun B =>
      Classical.choose_spec (h_bound B) (nextIdx B)
        (le_trans (le_max_right _ _)
          (Classical.choose_spec (h_bad (max N₀ (Classical.choose (h_bound B))))).1)
    have hnext_bad : ∀ B : ℕ, ε ≤ dist (f (nextIdx B)) 1 := fun B =>
      (Classical.choose_spec (h_bad (max N₀ (Classical.choose (h_bound B))))).2
    let φ : ℕ → ℕ := Nat.rec (nextIdx 0) (fun _ prev => nextIdx (l prev + 1))
    have hφ_ge_N₀ : ∀ j : ℕ, N₀ ≤ φ j := by
      intro j
      cases j with
      | zero => exact hnext_ge_N₀ 0
      | succ j => exact hnext_ge_N₀ (l (φ j) + 1)
    have hφ_bad : ∀ j : ℕ, ε ≤ dist (f (φ j)) 1 := by
      intro j
      cases j with
      | zero => exact hnext_bad 0
      | succ j => exact hnext_bad (l (φ j) + 1)
    have hφ_succ : ∀ j : ℕ, l (φ j) < l (φ (j + 1)) := by
      intro j
      have hle : l (φ j) + 1 ≤ l (φ (j + 1)) := hnext_ge_B (l (φ j) + 1)
      omega
    have hφ_mono : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → l (φ j₁) < l (φ j₂) := by
      intro j₁ j₂ hlt
      induction j₂ with
      | zero => omega
      | succ j₂ ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | h
        · exact hφ_succ j₁
        · exact lt_trans (ih h) (hφ_succ j₂)
    have hφ_inj : Function.Injective (fun j => l (φ j)) := by
      intro j₁ j₂ heq
      dsimp only at heq
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hlt
      · have h_lt := hφ_mono hlt
        rw [heq] at h_lt
        exact nomatch lt_irrefl _ h_lt
      · rfl
      · have h_lt := hφ_mono hlt
        rw [heq] at h_lt
        exact nomatch lt_irrefl _ h_lt
    have hφ_ge : ∀ j : ℕ, j ≤ l (φ j) := by
      intro j
      induction j with
      | zero => omega
      | succ j ih =>
        have := hφ_succ j
        omega
    have hφ_tendsto : Filter.Tendsto (fun j => l (φ j)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      rw [Filter.eventually_atTop]
      exact ⟨b, fun j hj => le_trans hj (hφ_ge j)⟩
    classical
    let k' : ℕ → ℕ := fun m =>
      if h : ∃ j, l (φ j) = m then k (φ (Classical.choose h)) else m
    let Δ' : ℕ → ℕ := fun m =>
      if h : ∃ j, l (φ j) = m then Δ (φ (Classical.choose h)) else 1
    let p' : ℕ → ℝ := fun m =>
      if h : ∃ j, l (φ j) = m then p (φ (Classical.choose h)) else 1
    let d' : (m : ℕ) → Fin (k' m) → ℕ := fun m =>
      if h : ∃ j, l (φ j) = m then
        fun i => d (φ (Classical.choose h)) (Fin.cast (by dsimp only [k']; rw [dif_pos h]) i)
      else
        fun _ => 1
    let a' : (m : ℕ) → Fin (k' m) → ℕ := fun _ i => i.val
    let A' : ℕ → Finset ℕ := fun m => Finset.range (k' m)
    let B' : ℕ → Finset ℕ := fun m => (Finset.range m).image (· + k' m)
    have h1_hyp : ∀ᶠ m in Filter.atTop,
        0 < m ∧
        0 < k' m ∧
        (∀ i : Fin (k' m), 0 < d' m i) ∧
        (∀ i : Fin (k' m), d' m i ≤ Δ' m) ∧
        (Finset.univ : Finset (Fin (k' m))).sum (fun i => d' m i) = m ∧
        A' m = (Finset.univ : Finset (Fin (k' m))).image (a' m) ∧
        (A' m).card = k' m ∧
        Disjoint (A' m) (B' m) ∧
        (B' m).card = m ∧
        0 ≤ p' m ∧ p' m ≤ 1 ∧
        2 * (Δ' m : ℝ) * Real.log (m : ℝ) / (m : ℝ) ≤ p' m := by
      filter_upwards [Filter.eventually_ge_atTop 2] with m hm
      have hA' : A' m = (Finset.univ : Finset (Fin (k' m))).image (a' m) := by
        ext x
        simp only [A', a', Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
      have hAcard' : (A' m).card = k' m := Finset.card_range (k' m)
      have hDisj' : Disjoint (A' m) (B' m) := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        simp only [A', Finset.mem_range] at hxA
        simp only [B', Finset.mem_image, Finset.mem_range] at hxB
        rcases hxB with ⟨y, _, rfl⟩
        omega
      have hBcard' : (B' m).card = m := by
        dsimp only [B']
        rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
      by_cases h_hit : ∃ j, l (φ j) = m
      · have hk_eq : k' m = k (φ (Classical.choose h_hit)) := by
          dsimp only [k']
          rw [dif_pos h_hit]
        have hΔ_eq : Δ' m = Δ (φ (Classical.choose h_hit)) := by
          dsimp only [Δ']
          rw [dif_pos h_hit]
        have hp_eq : p' m = p (φ (Classical.choose h_hit)) := by
          dsimp only [p']
          rw [dif_pos h_hit]
        have hd_eq : ∀ i : Fin (k' m),
            d' m i = d (φ (Classical.choose h_hit)) (Fin.cast hk_eq i) := by
          intro i
          dsimp only [d']
          rw [dif_pos h_hit]
        have hjm : l (φ (Classical.choose h_hit)) = m := Classical.choose_spec h_hit
        rcases hN₀ (φ (Classical.choose h_hit)) (hφ_ge_N₀ (Classical.choose h_hit)) with
          ⟨h_d, h_sum, _, h_log, hp0, hp1⟩
        have hsum' : (Finset.univ : Finset (Fin (k' m))).sum (fun i => d' m i) = m := by
          have hs1 : (Finset.univ : Finset (Fin (k' m))).sum (fun i => d' m i) =
              (Finset.univ : Finset (Fin (k' m))).sum
                (fun i => d (φ (Classical.choose h_hit)) (Fin.cast hk_eq i)) :=
            Finset.sum_congr rfl (fun i _ => hd_eq i)
          rw [hs1, sum_fin_cast hk_eq, h_sum, hjm]
        have hk_pos : 0 < k' m := by
          by_contra hk0
          have hk_zero : k' m = 0 := by omega
          have huniv : (Finset.univ : Finset (Fin (k' m))) = ∅ :=
            Finset.card_eq_zero.mp (by simp [hk_zero])
          rw [huniv, Finset.sum_empty] at hsum'
          omega
        refine ⟨by omega, hk_pos, ?_, ?_, hsum', hA', hAcard', hDisj', hBcard', ?_, ?_, ?_⟩
        · intro i
          rw [hd_eq i]
          exact (h_d (Fin.cast hk_eq i)).1
        · intro i
          rw [hd_eq i, hΔ_eq]
          exact (h_d (Fin.cast hk_eq i)).2
        · rw [hp_eq]
          exact hp0
        · rw [hp_eq]
          exact hp1
        · rw [hΔ_eq, hp_eq]
          have h_m_eq : (m : ℝ) = (l (φ (Classical.choose h_hit)) : ℝ) :=
            congrArg Nat.cast hjm.symm
          calc 2 * (Δ (φ (Classical.choose h_hit)) : ℝ) * Real.log (m : ℝ) / (m : ℝ)
              = 2 * (Δ (φ (Classical.choose h_hit)) : ℝ) *
                  Real.log (l (φ (Classical.choose h_hit)) : ℝ) /
                  (l (φ (Classical.choose h_hit)) : ℝ) := by rw [h_m_eq]
            _ ≤ p (φ (Classical.choose h_hit)) := h_log
      · have hk_eq : k' m = m := by
          dsimp only [k']
          rw [dif_neg h_hit]
        have hΔ_eq : Δ' m = 1 := by
          dsimp only [Δ']
          rw [dif_neg h_hit]
        have hp_eq : p' m = 1 := by
          dsimp only [p']
          rw [dif_neg h_hit]
        have hd_eq : ∀ i : Fin (k' m), d' m i = 1 := by
          intro i
          dsimp only [d']
          rw [dif_neg h_hit]
        have hsum' : (Finset.univ : Finset (Fin (k' m))).sum (fun i => d' m i) = m := by
          have hs1 : (Finset.univ : Finset (Fin (k' m))).sum (fun i => d' m i) =
              (Finset.univ : Finset (Fin (k' m))).sum (fun _ => 1) :=
            Finset.sum_congr rfl (fun i _ => hd_eq i)
          rw [hs1, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, hk_eq]
        refine ⟨by omega, by rw [hk_eq]; omega, ?_, ?_, hsum', hA', hAcard', hDisj', hBcard',
          ?_, ?_, ?_⟩
        · intro i
          simp [hd_eq i]
        · intro i
          simp [hd_eq i, hΔ_eq]
        · simp [hp_eq]
        · simp [hp_eq]
        · rw [hΔ_eq, hp_eq]
          push_cast
          exact two_mul_log_div_le_one hm
    have ht1 : Filter.Tendsto
        (fun m : ℕ => Audit.A3506s5.starEventProbability
          (k' m) (d' m) (A' m) (B' m) (a' m) (p' m))
        Filter.atTop (nhds (1 : ℝ)) :=
      h1 Δ' k' p' d' A' B' a' h1_hyp
    have ht_sub : Filter.Tendsto
        (fun j : ℕ => Audit.A3506s5.starEventProbability
          (k' (l (φ j))) (d' (l (φ j))) (A' (l (φ j))) (B' (l (φ j))) (a' (l (φ j)))
          (p' (l (φ j))))
        Filter.atTop (nhds (1 : ℝ)) :=
      ht1.comp hφ_tendsto
    have h_sub_eq : ∀ j : ℕ,
        Audit.A3506s5.starEventProbability
          (k' (l (φ j))) (d' (l (φ j))) (A' (l (φ j))) (B' (l (φ j))) (a' (l (φ j)))
          (p' (l (φ j))) =
        f (φ j) := by
      intro j
      let m := l (φ j)
      have hA_m : A' m = (Finset.univ : Finset (Fin (k' m))).image (a' m) := by
        ext x
        simp only [A', a', Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
      have hAcard_m : (A' m).card = k' m := Finset.card_range (k' m)
      have hBcard_m : (B' m).card = m := by
        dsimp only [B']
        rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
      rw [← bipProb_eq_starEventProbability hA_m hAcard_m hBcard_m]
      have h_ex : ∃ j', l (φ j') = m := ⟨j, rfl⟩
      have hj_eq : Classical.choose h_ex = j := hφ_inj (Classical.choose_spec h_ex)
      have hk_eq : k' m = k (φ j) := by
        dsimp only [k']
        rw [dif_pos h_ex, hj_eq]
      have hp_eq : p' m = p (φ j) := by
        dsimp only [p']
        rw [dif_pos h_ex, hj_eq]
      have hd_eq : ∀ i : Fin (k' m), d' m i = d (φ j) (Fin.cast hk_eq i) := by
        intro i
        dsimp only [d']
        rw [dif_pos h_ex]
        have h_k0 : k' m = k (φ (Classical.choose h_ex)) := by
          dsimp only [k']
          rw [dif_pos h_ex]
        have h_cast : ∀ (j₀ : ℕ) (hj₀ : j₀ = j) (h_k : k' m = k (φ j₀)),
            d (φ j₀) (Fin.cast h_k i) = d (φ j) (Fin.cast hk_eq i) := by
          intro j₀ hj₀ h_k
          subst hj₀
          rfl
        exact h_cast (Classical.choose h_ex) hj_eq h_k0
      exact bipProb_congr hk_eq hp_eq hd_eq
    have ht_f : Filter.Tendsto (fun j : ℕ => f (φ j)) Filter.atTop (nhds 1) :=
      ht_sub.congr' (Filter.Eventually.of_forall h_sub_eq)
    rw [Metric.tendsto_atTop] at ht_f
    obtain ⟨J, hJ⟩ := ht_f ε hε
    exact (not_le_of_gt (hJ J le_rfl)) (hφ_bad J)

end Sub.S3506s5
