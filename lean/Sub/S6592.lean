import Mathlib
import Audit.A2989

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6592

open Audit.A2989

-- ============================================================================
-- Section 0: Embeddings Q_m^+ / Q_m^- -> ContainsInduced and Lubell helpers
-- ============================================================================

private lemma hasQminus_imp_hasQplus {n m : ℕ} {f : Finset (Finset (Fin n))}
    (h : HasQminus n m f) : HasQplus n m f := by
  rcases h with ⟨φ, hmem, hinj, hiff⟩
  refine ⟨fun a => φ aᶜ, fun a => hmem aᶜ, fun a b hab => compl_injective (hinj hab), fun a b => ?_⟩
  rw [hiff, Finset.compl_subset_compl]

private lemma hasQplus_imp_containsInduced {n : ℕ} {f : Finset (Finset (Fin n))}
    (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P]
    (h : HasQplus n (Fintype.card P) f) : ContainsInduced n f P := by
  classical
  rcases h with ⟨φ, hmem, hinj, hiff⟩
  rcases prove_claim_1 P with ⟨ψ, hψinj, hψiff⟩
  let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  refine ⟨fun x => φ ((ψ x).image e), fun x => hmem _, ?_, ?_⟩
  · intro x y hxy
    have h1 : (ψ x).image e = (ψ y).image e := hinj hxy
    exact hψinj (Finset.image_injective e.injective h1)
  · intro x y
    rw [hiff, Finset.image_subset_image_iff e.injective, hψiff]

private lemma lubell_nonneg (n : ℕ) (f : Finset (Finset (Fin n))) : 0 ≤ LubellMass n f := by
  unfold LubellMass; positivity

private lemma lubell_mono {n : ℕ} {f g : Finset (Finset (Fin n))} (h : f ⊆ g) :
    LubellMass n f ≤ LubellMass n g :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

private lemma lubell_union_le (n : ℕ) (f g : Finset (Finset (Fin n))) :
    LubellMass n (f ∪ g) ≤ LubellMass n f + LubellMass n g := by
  classical
  unfold LubellMass
  have h := Finset.sum_union_inter (s₁ := f) (s₂ := g) (f := fun F => (1 : ℝ) / ((n.choose F.card : ℕ) : ℝ))
  have hnn : 0 ≤ ∑ F ∈ f ∩ g, (1 : ℝ) / ((n.choose F.card : ℕ) : ℝ) := by positivity
  linarith

private lemma lubell_sdiff_ge (n : ℕ) (f g : Finset (Finset (Fin n))) :
    LubellMass n f - LubellMass n g ≤ LubellMass n (f \ g) := by
  classical
  have hsub : f ⊆ (f \ g) ∪ g := fun x hx => by
    by_cases hxg : x ∈ g
    · exact Finset.mem_union_right _ hxg
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxg⟩)
  linarith [lubell_mono hsub, lubell_union_le n (f \ g) g]

private lemma lubell_biUnion_le {ι : Type*} [DecidableEq ι] (n : ℕ) (s : Finset ι)
    (F : ι → Finset (Finset (Fin n))) :
    LubellMass n (s.biUnion F) ≤ ∑ i ∈ s, LubellMass n (F i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [LubellMass]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [lubell_union_le n (F a) (s.biUnion F)]

private lemma lubell_layer_sum' (n : ℕ) (f : Finset (Finset (Fin n))) :
    LubellMass n f = ∑ k ∈ Finset.range (n + 1),
      (((f.filter (fun A => A.card = k)).card : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ) := by
  classical
  unfold LubellMass
  have hpart : f = (Finset.range (n + 1)).biUnion (fun k => f.filter (fun A => A.card = k)) := by
    ext A; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun hA => ⟨A.card, by have := Finset.card_le_univ A; simp at this; omega, hA, rfl⟩,
      fun ⟨_, _, hA, _⟩ => hA⟩
  have hpd : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ)
      (fun k => f.filter (fun A => A.card = k)) := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun A h1 h2 =>
      hij (by rw [← (Finset.mem_filter.mp h1).2, ← (Finset.mem_filter.mp h2).2])
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hpd]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∀ A ∈ f.filter (fun A => A.card = k),
      (1 : ℝ) / ((n.choose A.card : ℕ) : ℝ) = (1 : ℝ) / ((n.choose k : ℕ) : ℝ) := fun A hA => by
    rw [(Finset.mem_filter.mp hA).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one_div]

private lemma lubell_le_add_one (n : ℕ) (f : Finset (Finset (Fin n))) :
    LubellMass n f ≤ (n : ℝ) + 1 := by
  rw [lubell_layer_sum']
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (((f.filter (fun A => A.card = k)).card : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ) ≤ 1 := fun k hk => by
    have hk' : k ≤ n := by rw [Finset.mem_range] at hk; omega
    have hpos : (0 : ℝ) < ((n.choose k : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hk'
    rw [div_le_one hpos]
    have hsub : f.filter (fun A => A.card = k) ⊆ blayer n k := fun A hA =>
      mem_blayer.mpr (Finset.mem_filter.mp hA).2
    have hc := Finset.card_le_card hsub
    rw [blayer_card] at hc
    exact_mod_cast hc
  calc _ ≤ ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) := Finset.sum_le_sum hterm
    _ = (n : ℝ) + 1 := by simp

private lemma lubell_filter_card_lt (n m₀ : ℕ) (f : Finset (Finset (Fin n))) :
    LubellMass n (f.filter (fun A => A.card < m₀)) ≤ (m₀ : ℝ) := by
  rw [lubell_layer_sum']
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((((f.filter (fun A => A.card < m₀)).filter (fun A => A.card = k)).card : ℕ) : ℝ) /
        ((n.choose k : ℕ) : ℝ) ≤ if k < m₀ then (1 : ℝ) else 0 := fun k hk => by
    split_ifs with hkm
    · have hk' : k ≤ n := by rw [Finset.mem_range] at hk; omega
      have hpos : (0 : ℝ) < ((n.choose k : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hk'
      rw [div_le_one hpos]
      have hsub : (f.filter (fun A => A.card < m₀)).filter (fun A => A.card = k) ⊆ blayer n k :=
        fun A hA => mem_blayer.mpr (Finset.mem_filter.mp hA).2
      have hc := Finset.card_le_card hsub; rw [blayer_card] at hc; exact_mod_cast hc
    · have hempty : (f.filter (fun A => A.card < m₀)).filter (fun A => A.card = k) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun A hA => by
          simp only [Finset.mem_filter] at hA; omega
      rw [hempty]; simp
  calc _ ≤ ∑ k ∈ Finset.range (n + 1), (if k < m₀ then (1 : ℝ) else 0) := Finset.sum_le_sum hterm
    _ = (((Finset.range (n + 1)).filter (· < m₀)).card : ℝ) := by simp [Finset.sum_boole]
    _ ≤ ((Finset.range m₀).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun k hk => by simp at hk ⊢; exact hk.2)
    _ = (m₀ : ℝ) := by simp

-- ============================================================================
-- Section 1: Hypergeometric Concentration (Lemma 5.2 / claim_7) via k-packings
-- ============================================================================

private def packCount (m r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => m.choose r * packCount (m - r) r k

private lemma packCount_pos {m r k : ℕ} (h : k * r ≤ m) : 0 < packCount m r k := by
  induction k generalizing m with
  | zero => simp [packCount]
  | succ k ih =>
    simp only [packCount]
    have hkr : (k + 1) * r = k * r + r := by ring
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (ih (by omega))

private def packings (n r : ℕ) : ℕ → Finset (Fin n) → Finset (List (Finset (Fin n)))
  | 0, _ => {[]}
  | k + 1, U => (U.powersetCard r).biUnion fun S => (packings n r k (U \ S)).image (S :: ·)

private def packUnion (n : ℕ) : List (Finset (Fin n)) → Finset (Fin n)
  | [] => ∅
  | S :: L => S ∪ packUnion n L

private def hits {n : ℕ} (T : Finset (Finset (Fin n))) : List (Finset (Fin n)) → ℕ
  | [] => 0
  | S :: L => (if S ∈ T then 1 else 0) + hits T L

private lemma packings_biUnion_disjoint (n r k : ℕ) (U : Finset (Fin n)) :
    Set.PairwiseDisjoint (↑(U.powersetCard r) : Set (Finset (Fin n)))
      (fun S => (packings n r k (U \ S)).image (S :: ·)) := fun S₁ _ S₂ _ hne =>
  Finset.disjoint_left.mpr fun L h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨L₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨L₂, _, heq⟩
    exact hne (List.cons.inj heq).1.symm

private lemma packings_card (n r k : ℕ) :
    ∀ U : Finset (Fin n), (packings n r k U).card = packCount U.card r k := by
  induction k with
  | zero => intro U; simp [packings, packCount]
  | succ k ih =>
    intro U
    simp only [packings, packCount]
    rw [Finset.card_biUnion (packings_biUnion_disjoint n r k U)]
    have hterm : ∀ S ∈ U.powersetCard r,
        ((packings n r k (U \ S)).image (S :: ·)).card = packCount (U.card - r) r k := fun S hS => by
      rw [Finset.mem_powersetCard] at hS
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih,
        Finset.card_sdiff, Finset.inter_eq_left.mpr hS.1, hS.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]

private lemma packings_union_spec (n r k : ℕ) :
    ∀ (U : Finset (Fin n)) (L : List (Finset (Fin n))),
      L ∈ packings n r k U → (packUnion n L).card = k * r ∧ packUnion n L ⊆ U := by
  induction k with
  | zero =>
    intro U L hL; simp only [packings, Finset.mem_singleton] at hL; subst hL
    simp [packUnion]
  | succ k ih =>
    intro U L hL
    simp only [packings, Finset.mem_biUnion, Finset.mem_image] at hL
    rcases hL with ⟨S, hS, L', hL', rfl⟩
    rw [Finset.mem_powersetCard] at hS
    rcases ih (U \ S) L' hL' with ⟨hcard, hsub⟩
    have hdisj : Disjoint S (packUnion n L') := Finset.disjoint_left.mpr fun x hxS hxL =>
      (Finset.mem_sdiff.mp (hsub hxL)).2 hxS
    refine ⟨?_, Finset.union_subset hS.1 (hsub.trans Finset.sdiff_subset)⟩
    simp only [packUnion]
    rw [Finset.card_union_of_disjoint hdisj, hS.2, hcard]; ring

private lemma mem_packings_iff_subset (n r k : ℕ) :
    ∀ (U X : Finset (Fin n)) (L : List (Finset (Fin n))),
      X ⊆ U → L ∈ packings n r k U → (L ∈ packings n r k X ↔ packUnion n L ⊆ X) := by
  induction k with
  | zero =>
    intro U X L _ hL; simp only [packings, Finset.mem_singleton] at hL ⊢; subst hL
    simp [packUnion]
  | succ k ih =>
    intro U X L hXU hL
    simp only [packings, Finset.mem_biUnion, Finset.mem_image] at hL
    rcases hL with ⟨S, hS, L', hL', rfl⟩
    rw [Finset.mem_powersetCard] at hS
    have hspec := packings_union_spec n r k (U \ S) L' hL'
    simp only [packings, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard, packUnion]
    constructor
    · rintro ⟨S', ⟨hS'X, _⟩, L'', hL'', heq⟩
      rcases List.cons.inj heq with ⟨hS'eq, hL''eq⟩
      subst hS'eq; subst hL''eq
      have hsub := (ih (U \ S') (X \ S') L'' (Finset.sdiff_subset_sdiff hXU le_rfl) hL').mp hL''
      exact Finset.union_subset hS'X (hsub.trans Finset.sdiff_subset)
    · intro hunion
      have hSX : S ⊆ X := Finset.subset_union_left.trans hunion
      have hLX : packUnion n L' ⊆ X := Finset.subset_union_right.trans hunion
      have hLsdiff : packUnion n L' ⊆ X \ S := fun x hx =>
        Finset.mem_sdiff.mpr ⟨hLX hx, (Finset.mem_sdiff.mp (hspec.2 hx)).2⟩
      exact ⟨S, ⟨hSX, hS.2⟩, L',
        (ih (U \ S) (X \ S) L' (Finset.sdiff_subset_sdiff hXU le_rfl) hL').mpr hLsdiff, rfl⟩

private lemma packings_sum_hits (n r : ℕ) (T : Finset (Finset (Fin n))) :
    ∀ (k : ℕ) (U : Finset (Fin n)),
      ∑ L ∈ packings n r (k + 1) U, hits T L =
        (k + 1) * (U.powersetCard r ∩ T).card * packCount (U.card - r) r k := by
  intro k; induction k with
  | zero =>
    intro U
    conv_lhs => rw [packings]
    rw [Finset.sum_biUnion (packings_biUnion_disjoint n r 0 U)]
    have hterm : ∀ S ∈ U.powersetCard r,
        ∑ L ∈ (packings n r 0 (U \ S)).image (S :: ·), hits T L =
          if S ∈ T then 1 else 0 := fun S _ => by simp [packings, hits]
    rw [Finset.sum_congr rfl hterm, ← Finset.card_filter]
    simp only [packCount, mul_one, zero_add, one_mul]
    have hfilt : (U.powersetCard r).filter (· ∈ T) = U.powersetCard r ∩ T := by
      ext S; simp [Finset.mem_inter, Finset.mem_filter]
    rw [hfilt]
  | succ k ih =>
    intro U
    conv_lhs => rw [packings]
    rw [Finset.sum_biUnion (packings_biUnion_disjoint n r (k + 1) U)]
    have hstep : ∀ S ∈ U.powersetCard r,
        ∑ L ∈ (packings n r (k + 1) (U \ S)).image (S :: ·), hits T L =
          (if S ∈ T then packCount (U.card - r) r (k + 1) else 0) +
            (k + 1) * ((U \ S).powersetCard r ∩ T).card * packCount (U.card - r - r) r k := fun S hS => by
      rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
      simp only [hits, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        packings_card, ih (U \ S)]
      rw [Finset.mem_powersetCard] at hS
      have hcs : (U \ S).card = U.card - r := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS.1, hS.2]
      rw [hcs]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have h1 : ∑ S ∈ U.powersetCard r, (if S ∈ T then packCount (U.card - r) r (k + 1) else 0) =
        (U.powersetCard r ∩ T).card * packCount (U.card - r) r (k + 1) := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hfilt : (U.powersetCard r).filter (· ∈ T) = U.powersetCard r ∩ T := by
        ext S; simp [Finset.mem_inter, Finset.mem_filter]
      rw [hfilt]
    have hdisj_sum : ∑ S ∈ U.powersetCard r, ((U \ S).powersetCard r ∩ T).card =
        (U.powersetCard r ∩ T).card * (U.card - r).choose r := by
      have hrew : ∀ S ∈ U.powersetCard r, ((U \ S).powersetCard r ∩ T).card =
          ∑ S' ∈ U.powersetCard r ∩ T, if Disjoint S S' then 1 else 0 := fun S _ => by
        rw [← Finset.card_filter]; congr 1; ext S'
        simp only [Finset.mem_inter, Finset.mem_powersetCard, Finset.mem_filter]
        refine ⟨fun ⟨⟨hsub, hcard⟩, hT⟩ => ⟨⟨⟨hsub.trans Finset.sdiff_subset, hcard⟩, hT⟩,
          Finset.disjoint_left.mpr fun x hxS hxS' => (Finset.mem_sdiff.mp (hsub hxS')).2 hxS⟩,
          fun ⟨⟨⟨hsub, hcard⟩, hT⟩, hdisj⟩ => ⟨⟨fun x hx =>
            Finset.mem_sdiff.mpr ⟨hsub hx, Finset.disjoint_right.mp hdisj hx⟩, hcard⟩, hT⟩⟩
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      have hinner : ∀ S' ∈ U.powersetCard r ∩ T,
          (∑ S ∈ U.powersetCard r, if Disjoint S S' then 1 else 0) = (U.card - r).choose r := fun S' hS' => by
        rw [Finset.mem_inter, Finset.mem_powersetCard] at hS'
        rw [← Finset.card_filter]
        have hfilt : (U.powersetCard r).filter (fun S => Disjoint S S') = (U \ S').powersetCard r := by
          ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨fun ⟨⟨hsub, hcard⟩, hd⟩ => ⟨fun x hx => Finset.mem_sdiff.mpr ⟨hsub hx,
            Finset.disjoint_left.mp hd hx⟩, hcard⟩,
            fun ⟨hsub, hcard⟩ => ⟨⟨hsub.trans Finset.sdiff_subset, hcard⟩,
              Finset.disjoint_left.mpr fun x hxS hxS' => (Finset.mem_sdiff.mp (hsub hxS)).2 hxS'⟩⟩
        rw [hfilt, Finset.card_powersetCard, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hS'.1.1, hS'.1.2]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    have h2 : ∑ S ∈ U.powersetCard r,
          (k + 1) * ((U \ S).powersetCard r ∩ T).card * packCount (U.card - r - r) r k =
        (k + 1) * (U.powersetCard r ∩ T).card * packCount (U.card - r) r (k + 1) := by
      calc _ = (k + 1) * (∑ S ∈ U.powersetCard r, ((U \ S).powersetCard r ∩ T).card) *
              packCount (U.card - r - r) r k := by
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = (k + 1) * ((U.powersetCard r ∩ T).card * (U.card - r).choose r) *
              packCount (U.card - r - r) r k := by rw [hdisj_sum]
        _ = (k + 1) * (U.powersetCard r ∩ T).card *
              ((U.card - r).choose r * packCount (U.card - r - r) r k) := by ring
        _ = _ := rfl
    rw [h1, h2]; ring

private lemma choose_le_four_pow_mul_choose {n v r : ℕ} (h4r : 4 * r ≤ n) (hv : n ≤ 2 * v) :
    n.choose r ≤ 4 ^ r * v.choose r := by
  have hdesc : n.descFactorial r ≤ 4 ^ r * v.descFactorial r := by
    have hgen : ∀ j ≤ r, n.descFactorial j ≤ 4 ^ j * v.descFactorial j := fun j => by
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
        have hfac : n - j ≤ 4 * (v - j) := by omega
        calc (n - j) * n.descFactorial j ≤ (4 * (v - j)) * (4 ^ j * v.descFactorial j) :=
              Nat.mul_le_mul hfac (ih (by omega))
          _ = 4 ^ j * 4 * ((v - j) * v.descFactorial j) := by ring
    exact hgen r le_rfl
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
  have hrf : 0 < r.factorial := Nat.factorial_pos r
  have hmul : n.descFactorial r ≤ r.factorial * (4 ^ r * (v.descFactorial r / r.factorial)) := by
    rw [mul_comm, mul_assoc, Nat.div_mul_cancel (Nat.factorial_dvd_descFactorial v r)]; exact hdesc
  exact (Nat.div_le_iff_le_mul_add_pred hrf).mpr (by linarith)

private lemma packings_mgf_le (n r : ℕ) (T : Finset (Finset (Fin n))) (p : ℝ) (hp : 0 ≤ p) :
    ∀ (k : ℕ) (U : Finset (Fin n)),
      (∀ V : Finset (Fin n), V ⊆ U → U.card - k * r ≤ V.card →
        ((V.powersetCard r ∩ T).card : ℝ) ≤ p * ((V.card.choose r : ℕ) : ℝ)) →
      ∑ L ∈ packings n r k U, Real.exp (hits T L : ℝ) ≤
        (1 + p * (Real.exp 1 - 1)) ^ k * (packCount U.card r k : ℝ) := by
  intro k; induction k with
  | zero => intro U _; simp [packings, packCount, hits]
  | succ k ih =>
    intro U hdens
    simp only [packings, packCount]
    rw [Finset.sum_biUnion (packings_biUnion_disjoint n r k U)]
    have hstep : ∀ S ∈ U.powersetCard r,
        ∑ L ∈ (packings n r k (U \ S)).image (S :: ·), Real.exp (hits T L : ℝ) ≤
          Real.exp (if S ∈ T then (1 : ℝ) else 0) *
            ((1 + p * (Real.exp 1 - 1)) ^ k * (packCount (U.card - r) r k : ℝ)) := fun S hS => by
      rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
      have hexp_eq : ∀ L ∈ packings n r k (U \ S),
          Real.exp (hits T (S :: L) : ℝ) =
            Real.exp (if S ∈ T then (1 : ℝ) else 0) * Real.exp (hits T L : ℝ) := fun L _ => by
        simp only [hits, Nat.cast_add, Real.exp_add]; split_ifs <;> simp
      rw [Finset.sum_congr rfl hexp_eq, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      rw [Finset.mem_powersetCard] at hS
      have hcs : (U \ S).card = U.card - r := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS.1, hS.2]
      rw [← hcs]
      refine ih (U \ S) fun V hV hVc => hdens V (hV.trans Finset.sdiff_subset) ?_
      rw [hcs] at hVc
      have hkr : (k + 1) * r = k * r + r := by ring
      omega
    have hU := hdens U le_rfl (Nat.sub_le _ _)
    have hSsum : ∑ S ∈ U.powersetCard r, Real.exp (if S ∈ T then (1 : ℝ) else 0) ≤
        (1 + p * (Real.exp 1 - 1)) * ((U.card.choose r : ℕ) : ℝ) := by
      have heq : ∀ S ∈ U.powersetCard r,
          Real.exp (if S ∈ T then (1 : ℝ) else 0) =
            1 + if S ∈ T then (Real.exp 1 - 1) else 0 := fun S _ => by split_ifs <;> simp
      rw [Finset.sum_congr rfl heq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_powersetCard, mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (U.powersetCard r).filter (· ∈ T) = U.powersetCard r ∩ T := by
        ext S; simp [Finset.mem_inter, Finset.mem_filter]
      rw [hfilt]
      have he1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    calc _ ≤ ∑ S ∈ U.powersetCard r, Real.exp (if S ∈ T then (1 : ℝ) else 0) *
            ((1 + p * (Real.exp 1 - 1)) ^ k * (packCount (U.card - r) r k : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = (∑ S ∈ U.powersetCard r, Real.exp (if S ∈ T then (1 : ℝ) else 0)) *
            ((1 + p * (Real.exp 1 - 1)) ^ k * (packCount (U.card - r) r k : ℝ)) := by
          rw [Finset.sum_mul]
      _ ≤ ((1 + p * (Real.exp 1 - 1)) * ((U.card.choose r : ℕ) : ℝ)) *
            ((1 + p * (Real.exp 1 - 1)) ^ k * (packCount (U.card - r) r k : ℝ)) := by
          refine mul_le_mul_of_nonneg_right hSsum (mul_nonneg (pow_nonneg ?_ k) (Nat.cast_nonneg _))
          have : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          nlinarith
      _ = (1 + p * (Real.exp 1 - 1)) ^ (k + 1) *
            (((U.card.choose r : ℕ) * packCount (U.card - r) r k : ℕ) : ℝ) := by
          push_cast; rw [pow_succ]; ring

private lemma packings_subset_univ (n r k : ℕ) :
    ∀ X : Finset (Fin n), packings n r k X ⊆ packings n r k Finset.univ := by
  induction k with
  | zero => intro X; simp [packings]
  | succ k ih =>
    intro X L' hL'
    simp only [packings, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard] at hL' ⊢
    rcases hL' with ⟨S, ⟨_, hSc⟩, L'', hL'', rfl⟩
    refine ⟨S, ⟨Finset.subset_univ _, hSc⟩, L'', ?_, rfl⟩
    have hsub' : X \ S ⊆ Finset.univ \ S := Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
    have hL''u := ih (X \ S) hL''
    exact (mem_packings_iff_subset n r k Finset.univ (Finset.univ \ S) L'' (Finset.subset_univ _) hL''u).mpr
      ((packings_union_spec n r k (X \ S) L'' hL'').2.trans hsub')

private lemma packings_double_sum {n m r k : ℕ} (hkr : k * r ≤ m) (hmn : m ≤ n)
    (g : List (Finset (Fin n)) → ℝ) :
    (∑ X ∈ blayer n m, ∑ L ∈ packings n r k X, g L) =
      (((n - k * r).choose (m - k * r) : ℕ) : ℝ) * ∑ L ∈ packings n r k Finset.univ, g L := by
  have h1 : ∀ X ∈ blayer n m,
      ∑ L ∈ packings n r k X, g L =
        ∑ L ∈ packings n r k Finset.univ, if packUnion n L ⊆ X then g L else 0 := fun X _ => by
    rw [← Finset.sum_filter]; congr 1; ext L
    simp only [Finset.mem_filter]
    constructor
    · intro hL
      have hLu := packings_subset_univ n r k X hL
      exact ⟨hLu, (mem_packings_iff_subset n r k Finset.univ X L (Finset.subset_univ _) hLu).mp hL⟩
    · rintro ⟨hLu, hsub⟩
      exact (mem_packings_iff_subset n r k Finset.univ X L (Finset.subset_univ _) hLu).mpr hsub
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L hL => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have huc := (packings_union_spec n r k Finset.univ L hL).1
  rw [card_supersets n m (packUnion n L) (by omega), huc]

private lemma hypergeom_conc (ε : ℝ) (r : ℕ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (c η : ℝ) (m₀ : ℕ), 0 < c ∧ 0 < η ∧
      ∀ (n m : ℕ) (T : Finset (Finset (Fin n))),
        m₀ ≤ m → m ≤ n → (∀ S ∈ T, S.card = r) →
        ((T.card : ℝ) ≤ η * ((n.choose r : ℕ) : ℝ)) →
        ((((blayer n m).filter (fun X => ε * ((m.choose r : ℕ) : ℝ) < ((X.powersetCard r ∩ T).card : ℝ))).card : ℝ)
          ≤ Real.exp (-(c * (m : ℝ))) * ((n.choose m : ℕ) : ℝ)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨1, ε / 2, 1, by positivity, by positivity, fun n m T _ _ _ hT => ?_⟩
    have hT0 : T = ∅ := by
      have hc : (T.card : ℝ) < 1 := by simp only [Nat.choose_zero_right, Nat.cast_one, mul_one] at hT; linarith
      have : T.card = 0 := by exact_mod_cast (show T.card < 1 by exact_mod_cast hc) |> Nat.lt_one_iff.mp
      exact Finset.card_eq_zero.mp this
    have hempty : (blayer n m).filter (fun X => ε * ((m.choose 0 : ℕ) : ℝ) < ((X.powersetCard 0 ∩ T).card : ℝ)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun X hX => by
        rw [Finset.mem_filter, hT0, Finset.inter_empty, Finset.card_empty, Nat.choose_zero_right] at hX
        simp at hX; linarith
    rw [hempty]; simp; positivity
  · let c : ℝ := ε / (8 * (r : ℝ))
    let η : ℝ := ε / (2 * (4 : ℝ) ^ r * Real.exp 1)
    refine ⟨c, η, 4 * r, by positivity, by positivity, fun n m T hm0 hmn _ hT => ?_⟩
    let k : ℕ := m / (2 * r)
    have hk1 : 1 ≤ k := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
    have hkr : k * r ≤ m / 2 := by
      have h1 : k * (2 * r) ≤ m := Nat.div_mul_le_self m (2 * r)
      have h2 : k * (2 * r) = 2 * (k * r) := by ring
      omega
    have hmk : m ≤ 4 * r * k := by
      have h1 : m < (k + 1) * (2 * r) := by
        have hlt := Nat.lt_div_mul_add (a := m) (b := 2 * r) (by omega)
        have h2 : (k + 1) * (2 * r) = m / (2 * r) * (2 * r) + 2 * r := by dsimp only [k]; ring
        omega
      nlinarith
    have hpc_m : (0 : ℝ) < (packCount m r k : ℝ) := by exact_mod_cast packCount_pos (by omega : k * r ≤ m)
    have hpc_n : (0 : ℝ) < (packCount n r k : ℝ) := by exact_mod_cast packCount_pos (by omega : k * r ≤ n)
    have hcm : (0 : ℝ) < ((m.choose r : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : r ≤ m)
    have hcnm : (0 : ℝ) < ((n.choose m : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hmn
    -- Step 1: Jensen on each X ∈ blayer n m
    have hjensen : ∀ X ∈ blayer n m,
        Real.exp ((k : ℝ) * (((X.powersetCard r ∩ T).card : ℝ) / ((m.choose r : ℕ) : ℝ))) ≤
          (1 / (packCount m r k : ℝ)) * ∑ L ∈ packings n r k X, Real.exp (hits T L : ℝ) := fun X hX => by
      have hXc : X.card = m := mem_blayer.mp hX
      have hcardX : (packings n r k X).card = packCount m r k := by rw [packings_card, hXc]
      have havg : (∑ L ∈ packings n r k X, (1 / (packCount m r k : ℝ)) * (hits T L : ℝ)) =
          (k : ℝ) * (((X.powersetCard r ∩ T).card : ℝ) / ((m.choose r : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum]
        cases hk : k with
        | zero => rw [hk] at hk1; omega
        | succ k' =>
          have hsh := packings_sum_hits n r T k' X
          have hshR : (∑ L ∈ packings n r (k' + 1) X, (hits T L : ℝ)) =
              ((k' + 1 : ℕ) : ℝ) * ((X.powersetCard r ∩ T).card : ℝ) * (packCount (m - r) r k' : ℝ) := by
            rw [← Nat.cast_sum, hsh, hXc]; push_cast; rfl
          rw [hshR]; simp only [packCount, Nat.cast_mul]
          have hkr' : k' * r ≤ m - r := by
            rw [hk] at hkr
            have : (k' + 1) * r = k' * r + r := by ring
            omega
          have hpc' : (0 : ℝ) < (packCount (m - r) r k' : ℝ) := by exact_mod_cast packCount_pos hkr'
          field_simp
      rw [← havg]
      have hw1 : ∑ _L ∈ packings n r k X, (1 / (packCount m r k : ℝ)) = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardX]; field_simp
      have hcv := convexOn_exp.map_sum_le (t := packings n r k X)
        (w := fun _ => 1 / (packCount m r k : ℝ)) (p := fun L => (hits T L : ℝ))
        (fun _ _ => by positivity) hw1 (fun _ _ => Set.mem_univ _)
      simpa only [smul_eq_mul, Finset.mul_sum] using hcv
    -- Step 2: Double-counting identity for packings
    have hcount_id : ((n.choose m : ℕ) : ℝ) * (packCount m r k : ℝ) =
        (((n - k * r).choose (m - k * r) : ℕ) : ℝ) * (packCount n r k : ℝ) := by
      have h := packings_double_sum (n := n) (m := m) (r := r) (k := k) (by omega) hmn (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, packings_card, Finset.card_univ, Fintype.card_fin] at h
      have hL : ∑ X ∈ blayer n m, (packCount X.card r k : ℝ) =
          ((n.choose m : ℕ) : ℝ) * (packCount m r k : ℝ) := by
        rw [Finset.sum_congr rfl fun X hX => by rw [mem_blayer.mp hX], Finset.sum_const,
          nsmul_eq_mul, blayer_card]
      linarith
    -- Step 3: MGF upper bound on Finset.univ
    have hmgf : ∑ L ∈ packings n r k Finset.univ, Real.exp (hits T L : ℝ) ≤
        Real.exp ((k : ℝ) * (ε / 2)) * (packCount n r k : ℝ) := by
      let p : ℝ := (4 : ℝ) ^ r * η
      have hdens : ∀ V : Finset (Fin n), V ⊆ Finset.univ →
          (Finset.univ : Finset (Fin n)).card - k * r ≤ V.card →
          ((V.powersetCard r ∩ T).card : ℝ) ≤ p * ((V.card.choose r : ℕ) : ℝ) := fun V _ hVc => by
        simp only [Finset.card_univ, Fintype.card_fin] at hVc
        have hv2 : n ≤ 2 * V.card := by omega
        have hch : ((n.choose r : ℕ) : ℝ) ≤ (4 : ℝ) ^ r * ((V.card.choose r : ℕ) : ℝ) := by
          exact_mod_cast choose_le_four_pow_mul_choose (by omega) hv2
        have hsub : ((V.powersetCard r ∩ T).card : ℝ) ≤ (T.card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.inter_subset_right
        calc _ ≤ (T.card : ℝ) := hsub
          _ ≤ η * ((n.choose r : ℕ) : ℝ) := hT
          _ ≤ η * ((4 : ℝ) ^ r * ((V.card.choose r : ℕ) : ℝ)) := by
              exact mul_le_mul_of_nonneg_left hch (by positivity)
          _ = p * ((V.card.choose r : ℕ) : ℝ) := by ring
      have h1 := packings_mgf_le n r T p (by positivity) k Finset.univ hdens
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      have hp_bound : p * (Real.exp 1 - 1) ≤ ε / 2 := by
        dsimp only [p, η]
        have h4 : (4 : ℝ) ^ r ≠ 0 := by positivity
        have he : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
        have hlt : Real.exp 1 - 1 ≤ Real.exp 1 := by linarith
        calc (4 : ℝ) ^ r * (ε / (2 * (4 : ℝ) ^ r * Real.exp 1)) * (Real.exp 1 - 1)
            = (ε / (2 * Real.exp 1)) * (Real.exp 1 - 1) := by field_simp
          _ ≤ (ε / (2 * Real.exp 1)) * Real.exp 1 := by
              exact mul_le_mul_of_nonneg_left hlt (by positivity)
          _ = ε / 2 := by field_simp
      have he1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp_step : (1 + p * (Real.exp 1 - 1)) ^ k ≤ Real.exp ((k : ℝ) * (ε / 2)) := by
        calc (1 + p * (Real.exp 1 - 1)) ^ k
            ≤ (1 + ε / 2) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
          _ ≤ (Real.exp (ε / 2)) ^ k := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (ε / 2)]) k
          _ = Real.exp ((k : ℝ) * (ε / 2)) := by rw [← Real.exp_nat_mul]
      exact h1.trans (mul_le_mul_of_nonneg_right hexp_step (Nat.cast_nonneg _))
    -- Step 4: Markov
    let B := (blayer n m).filter (fun X => ε * ((m.choose r : ℕ) : ℝ) < ((X.powersetCard r ∩ T).card : ℝ))
    have hmarkov : (B.card : ℝ) * Real.exp ((k : ℝ) * ε) ≤
        ∑ X ∈ blayer n m, Real.exp ((k : ℝ) * (((X.powersetCard r ∩ T).card : ℝ) / ((m.choose r : ℕ) : ℝ))) := by
      calc (B.card : ℝ) * Real.exp ((k : ℝ) * ε)
          = ∑ _X ∈ B, Real.exp ((k : ℝ) * ε) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ X ∈ B, Real.exp ((k : ℝ) * (((X.powersetCard r ∩ T).card : ℝ) / ((m.choose r : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun X hX => Real.exp_le_exp.mpr ?_
            have hlt := (Finset.mem_filter.mp hX).2
            have hdiv : ε ≤ ((X.powersetCard r ∩ T).card : ℝ) / ((m.choose r : ℕ) : ℝ) :=
              (le_div_iff₀ hcm).mpr (le_of_lt hlt)
            exact mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg k)
        _ ≤ ∑ X ∈ blayer n m, Real.exp ((k : ℝ) * (((X.powersetCard r ∩ T).card : ℝ) / ((m.choose r : ℕ) : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Real.exp_nonneg _
    have hsum_ub : ∑ X ∈ blayer n m, Real.exp ((k : ℝ) * (((X.powersetCard r ∩ T).card : ℝ) / ((m.choose r : ℕ) : ℝ))) ≤
        Real.exp ((k : ℝ) * (ε / 2)) * ((n.choose m : ℕ) : ℝ) := by
      calc _ ≤ ∑ X ∈ blayer n m, (1 / (packCount m r k : ℝ)) * ∑ L ∈ packings n r k X, Real.exp (hits T L : ℝ) :=
            Finset.sum_le_sum hjensen
        _ = (1 / (packCount m r k : ℝ)) * ∑ X ∈ blayer n m, ∑ L ∈ packings n r k X, Real.exp (hits T L : ℝ) := by
            rw [← Finset.mul_sum]
        _ = (1 / (packCount m r k : ℝ)) *
              ((((n - k * r).choose (m - k * r) : ℕ) : ℝ) * ∑ L ∈ packings n r k Finset.univ, Real.exp (hits T L : ℝ)) := by
            rw [packings_double_sum (by omega) hmn]
        _ ≤ (1 / (packCount m r k : ℝ)) *
              ((((n - k * r).choose (m - k * r) : ℕ) : ℝ) * (Real.exp ((k : ℝ) * (ε / 2)) * (packCount n r k : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmgf (Nat.cast_nonneg _)) (by positivity)
        _ = Real.exp ((k : ℝ) * (ε / 2)) *
              (((((n - k * r).choose (m - k * r) : ℕ) : ℝ) * (packCount n r k : ℝ)) / (packCount m r k : ℝ)) := by ring
        _ = Real.exp ((k : ℝ) * (ε / 2)) * ((n.choose m : ℕ) : ℝ) := by
            rw [← hcount_id]; field_simp
    have hdiv : (B.card : ℝ) ≤ Real.exp (-((k : ℝ) * (ε / 2))) * ((n.choose m : ℕ) : ℝ) := by
      have hcomb := hmarkov.trans hsum_ub
      have hmul : (B.card : ℝ) * Real.exp ((k : ℝ) * ε) ≤
          (Real.exp (-((k : ℝ) * (ε / 2))) * ((n.choose m : ℕ) : ℝ)) * Real.exp ((k : ℝ) * ε) := by
        calc _ ≤ Real.exp ((k : ℝ) * (ε / 2)) * ((n.choose m : ℕ) : ℝ) := hcomb
          _ = (Real.exp (-((k : ℝ) * (ε / 2))) * Real.exp ((k : ℝ) * ε)) * ((n.choose m : ℕ) : ℝ) := by
              rw [← Real.exp_add]; congr 2; ring
          _ = _ := by ring
      exact le_of_mul_le_mul_right hmul (Real.exp_pos _)
    have hcmk : c * (m : ℝ) ≤ (k : ℝ) * (ε / 2) := by
      dsimp only [c]
      have hmkR : (m : ℝ) ≤ 4 * (r : ℝ) * (k : ℝ) := by exact_mod_cast hmk
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    exact hdiv.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _))

private lemma geom_exp_sum_le (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∑ k ∈ Finset.range N, Real.exp (-(c * (k : ℝ))) ≤ 1 / (1 - Real.exp (-c)) := by
  let q : ℝ := Real.exp (-c)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q : 0 < 1 - q := by linarith
  have hpow : ∀ k ∈ Finset.range N, Real.exp (-(c * (k : ℝ))) = q ^ k := fun k _ => by
    dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [Finset.sum_congr rfl hpow, le_div_iff₀ h1q]
  have htele : ∀ M, (∑ k ∈ Finset.range M, q ^ k) * (1 - q) = 1 - q ^ M := fun M => by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  rw [htele N]; have : 0 ≤ q ^ N := pow_nonneg hq0 N; linarith

private lemma lubell_bad_hypergraph_le (n r m₀ : ℕ) (c ε : ℝ) (hc : 0 < c)
    (T : Finset (Finset (Fin n)))
    (hconc : ∀ m, m₀ ≤ m → m ≤ n →
      ((((blayer n m).filter (fun X => ε * ((m.choose r : ℕ) : ℝ) < ((X.powersetCard r ∩ T).card : ℝ))).card : ℝ)
        ≤ Real.exp (-(c * (m : ℝ))) * ((n.choose m : ℕ) : ℝ))) :
    LubellMass n ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun X => m₀ ≤ X.card ∧ ε * ((X.card.choose r : ℕ) : ℝ) < ((X.powersetCard r ∩ T).card : ℝ)))
      ≤ 1 / (1 - Real.exp (-c)) := by
  rw [lubell_layer_sum']
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (((((Finset.univ : Finset (Finset (Fin n))).filter
          (fun X => m₀ ≤ X.card ∧ ε * ((X.card.choose r : ℕ) : ℝ) < ((X.powersetCard r ∩ T).card : ℝ))).filter
          (fun X => X.card = k)).card : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ)
        ≤ Real.exp (-(c * (k : ℝ))) := fun k hk => by
    have hkn : k ≤ n := by rw [Finset.mem_range] at hk; omega
    by_cases hkm : m₀ ≤ k
    · have hpos : (0 : ℝ) < ((n.choose k : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hkn
      rw [div_le_iff₀ hpos]
      have heq : ((Finset.univ : Finset (Finset (Fin n))).filter
            (fun X => m₀ ≤ X.card ∧ ε * ((X.card.choose r : ℕ) : ℝ) < ((X.powersetCard r ∩ T).card : ℝ))).filter
            (fun X => X.card = k) =
          (blayer n k).filter (fun X => ε * ((k.choose r : ℕ) : ℝ) < ((X.powersetCard r ∩ T).card : ℝ)) := by
        ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_blayer]
        exact ⟨fun ⟨⟨_, hlt⟩, hc⟩ => ⟨hc, hc ▸ hlt⟩, fun ⟨hc, hlt⟩ => ⟨⟨hc ▸ hkm, hc ▸ hlt⟩, hc⟩⟩
      rw [heq]; exact hconc k hkm hkn
    · have hempty : ((Finset.univ : Finset (Finset (Fin n))).filter
            (fun X => m₀ ≤ X.card ∧ ε * ((X.card.choose r : ℕ) : ℝ) < ((X.powersetCard r ∩ T).card : ℝ))).filter
            (fun X => X.card = k) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun X hX => by simp at hX; omega
      rw [hempty]; simp [Real.exp_nonneg]
  exact (Finset.sum_le_sum hterm).trans (geom_exp_sum_le c hc (n + 1))

-- ============================================================================
-- Section 2: DownEmb / UpEmb, Duality, Extension, and 2m-Step Induction
-- ============================================================================

private def DownEmb (n : ℕ) (f : Finset (Finset (Fin n))) (X : Finset (Fin n)) (r₀ : ℕ) : Prop :=
  ∃ φ : Finset (Fin n) → Finset (Fin n),
    (∀ S ⊆ X, r₀ ≤ S.card → φ S ∈ f) ∧
    (∀ S ⊆ X, r₀ ≤ S.card → φ S ∩ X = X \ S) ∧
    (∀ S₁ ⊆ X, ∀ S₂ ⊆ X, r₀ ≤ S₁.card → r₀ ≤ S₂.card → (φ S₁ ⊆ φ S₂ ↔ S₂ ⊆ S₁))

private def UpEmb (n : ℕ) (f : Finset (Finset (Fin n))) (X : Finset (Fin n)) (r₀ : ℕ) : Prop :=
  ∃ ψ : Finset (Fin n) → Finset (Fin n),
    (∀ S ⊆ X, r₀ ≤ S.card → ψ S ∈ f) ∧
    (∀ S ⊆ X, r₀ ≤ S.card → ψ S ∩ X = S) ∧
    (∀ S₁ ⊆ X, ∀ S₂ ⊆ X, r₀ ≤ S₁.card → r₀ ≤ S₂.card → (ψ S₁ ⊆ ψ S₂ ↔ S₁ ⊆ S₂))

private lemma downEmb_compl_to_upEmb {n : ℕ} {f : Finset (Finset (Fin n))} {X : Finset (Fin n)} {r₀ : ℕ}
    (h : DownEmb n (f.image (·ᶜ)) X r₀) : UpEmb n f X r₀ := by
  rcases h with ⟨φ, hmem, hinter, hiff⟩
  refine ⟨fun S => (φ S)ᶜ, fun S hS hr => ?_, fun S hS hr => ?_, fun S₁ h₁ S₂ h₂ hr₁ hr₂ => ?_⟩
  · rcases Finset.mem_image.mp (hmem S hS hr) with ⟨F, hF, hFeq⟩
    dsimp only; rw [← hFeq, compl_compl]; exact hF
  · ext x; simp only [Finset.mem_inter, Finset.mem_compl]
    have hx := Finset.ext_iff.mp (hinter S hS hr) x
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hx
    constructor
    · rintro ⟨hnot, hxX⟩; by_contra hxS; exact hnot (hx.mpr ⟨hxX, hxS⟩).1
    · intro hxS; exact ⟨fun hxφ => (hx.mp ⟨hxφ, hS hxS⟩).2 hxS, hS hxS⟩
  · rw [Finset.compl_subset_compl, hiff S₂ h₂ S₁ h₁ hr₂ hr₁]

private lemma upEmb_compl_to_downEmb {n : ℕ} {f : Finset (Finset (Fin n))} {X : Finset (Fin n)} {r₀ : ℕ}
    (h : UpEmb n (f.image (·ᶜ)) X r₀) : DownEmb n f X r₀ := by
  rcases h with ⟨ψ, hmem, hinter, hiff⟩
  refine ⟨fun S => (ψ S)ᶜ, fun S hS hr => ?_, fun S hS hr => ?_, fun S₁ h₁ S₂ h₂ hr₁ hr₂ => ?_⟩
  · rcases Finset.mem_image.mp (hmem S hS hr) with ⟨F, hF, hFeq⟩
    dsimp only; rw [← hFeq, compl_compl]; exact hF
  · ext x; simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff]
    have hx := Finset.ext_iff.mp (hinter S hS hr) x
    simp only [Finset.mem_inter] at hx
    constructor
    · rintro ⟨hnot, hxX⟩; exact ⟨hxX, fun hxS => hnot (hx.mpr hxS).1⟩
    · rintro ⟨hxX, hxS⟩; exact ⟨fun hxψ => hxS (hx.mp ⟨hxψ, hxX⟩), hxX⟩
  · rw [Finset.compl_subset_compl, hiff S₂ h₂ S₁ h₁ hr₂ hr₁]

private lemma downEmb_zero_imp_hasQminus {n m : ℕ} {f : Finset (Finset (Fin n))} {X : Finset (Fin n)}
    (hXc : X.card = m) (h : DownEmb n f X 0) : HasQminus n m f := by
  classical
  rcases h with ⟨φ, hmem, _, hiff⟩
  let e : {x // x ∈ X} ≃ Fin m := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hXc])
  let g : Fin m → Fin n := fun i => (e.symm i).1
  have hginj : Function.Injective g := fun i j hij => e.symm.injective (Subtype.ext hij)
  have hgsub : ∀ a : Finset (Fin m), a.image g ⊆ X := fun a x hx => by
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (e.symm i).2
  refine ⟨fun a => φ (a.image g), fun a => hmem _ (hgsub a) (Nat.zero_le _), ?_, ?_⟩
  · intro a b hab
    have h1 : b.image g ⊆ a.image g := (hiff _ (hgsub a) _ (hgsub b) (Nat.zero_le _) (Nat.zero_le _)).mp (hab.le)
    have h2 : a.image g ⊆ b.image g := (hiff _ (hgsub b) _ (hgsub a) (Nat.zero_le _) (Nat.zero_le _)).mp (hab.symm.le)
    exact Finset.image_injective hginj (Finset.Subset.antisymm h2 h1)
  · intro a b
    rw [hiff _ (hgsub a) _ (hgsub b) (Nat.zero_le _) (Nat.zero_le _), Finset.image_subset_image_iff hginj]

private lemma upEmb_zero_imp_hasQplus {n m : ℕ} {f : Finset (Finset (Fin n))} {X : Finset (Fin n)}
    (hXc : X.card = m) (h : UpEmb n f X 0) : HasQplus n m f := by
  classical
  rcases h with ⟨ψ, hmem, _, hiff⟩
  let e : {x // x ∈ X} ≃ Fin m := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hXc])
  let g : Fin m → Fin n := fun i => (e.symm i).1
  have hginj : Function.Injective g := fun i j hij => e.symm.injective (Subtype.ext hij)
  have hgsub : ∀ a : Finset (Fin m), a.image g ⊆ X := fun a x hx => by
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (e.symm i).2
  refine ⟨fun a => ψ (a.image g), fun a => hmem _ (hgsub a) (Nat.zero_le _), ?_, ?_⟩
  · intro a b hab
    have h1 : a.image g ⊆ b.image g := (hiff _ (hgsub a) _ (hgsub b) (Nat.zero_le _) (Nat.zero_le _)).mp (hab.le)
    have h2 : b.image g ⊆ a.image g := (hiff _ (hgsub b) _ (hgsub a) (Nat.zero_le _) (Nat.zero_le _)).mp (hab.symm.le)
    exact Finset.image_injective hginj (Finset.Subset.antisymm h1 h2)
  · intro a b
    rw [hiff _ (hgsub a) _ (hgsub b) (Nat.zero_le _) (Nat.zero_le _), Finset.image_subset_image_iff hginj]

private lemma downEmb_extend {n r : ℕ} {f : Finset (Finset (Fin n))} {A X : Finset (Fin n)}
    (hXA : X ⊆ A)
    (hpiv : ∀ S ⊆ X, S.card = r → IsPivot n r f A S)
    (hsub : DownEmb n (f.filter (fun F => F ⊂ A)) X (r + 1)) :
    DownEmb n f X r := by
  classical
  rcases hsub with ⟨φ₀, hmem₀, hinter₀, hiff₀⟩
  let wit : Finset (Fin n) → Finset (Fin n) := fun S =>
    if h : S ⊆ X ∧ S.card = r then Classical.choose (hpiv S h.1 h.2) else ∅
  have hwit_spec : ∀ S ⊆ X, S.card = r → PivotWitness n r f A S (wit S) := fun S hS hSc => by
    simp only [wit, hS, hSc, and_self, ↓reduceDIte]; exact Classical.choose_spec (hpiv S hS hSc)
  have hwit_card : ∀ S ⊆ X, S.card = r → (wit S).card = A.card := fun S hS hSc => by
    rcases hwit_spec S hS hSc with ⟨hS', hSA, _, Y, hYc, hYA, hBeq⟩
    rw [hBeq, Finset.card_union_of_disjoint (hYA.symm.mono_left Finset.sdiff_subset),
      Finset.card_sdiff, Finset.inter_eq_left.mpr hSA, hS', hYc]
    have := Finset.card_le_card hSA; omega
  have hwit_inter : ∀ S ⊆ X, S.card = r → wit S ∩ X = X \ S := fun S hS hSc => by
    rcases hwit_spec S hS hSc with ⟨_, _, _, Y, _, hYA, hBeq⟩
    rw [hBeq]; ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hxA, hxS⟩ | hxY, hxX⟩
      · exact ⟨hxX, hxS⟩
      · exact absurd (hXA hxX) (Finset.disjoint_left.mp hYA hxY)
    · rintro ⟨hxX, hxS⟩; exact ⟨Or.inl ⟨hXA hxX, hxS⟩, hxX⟩
  let φ : Finset (Fin n) → Finset (Fin n) := fun S => if S.card = r then wit S else φ₀ S
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro S hS hr
    dsimp only [φ]; split_ifs with hSc
    · exact (hwit_spec S hS hSc).2.2.1
    · exact (Finset.mem_filter.mp (hmem₀ S hS (by omega))).1
  · intro S hS hr
    dsimp only [φ]; split_ifs with hSc
    · exact hwit_inter S hS hSc
    · exact hinter₀ S hS (by omega)
  · intro S₁ h₁ S₂ h₂ hr₁ hr₂
    dsimp only [φ]
    by_cases hc1 : S₁.card = r <;> by_cases hc2 : S₂.card = r
    · simp only [hc1, hc2, ↓reduceIte]
      constructor
      · intro hsub'
        have heq : wit S₁ = wit S₂ := Finset.eq_of_subset_of_card_le hsub'
          (by rw [hwit_card S₁ h₁ hc1, hwit_card S₂ h₂ hc2])
        have hi : X \ S₁ = X \ S₂ := by rw [← hwit_inter S₁ h₁ hc1, ← hwit_inter S₂ h₂ hc2, heq]
        have hSeq : S₁ = S₂ := by rw [← sdiff_sdiff_eq_self h₁, ← sdiff_sdiff_eq_self h₂, hi]
        rw [hSeq]
      · intro h21
        have hSeq : S₂ = S₁ := Finset.eq_of_subset_of_card_le h21 (by omega)
        rw [hSeq]
    · simp only [hc1, hc2, ↓reduceIte]
      have hcard2 : (φ₀ S₂).card < A.card := Finset.card_lt_card (Finset.mem_filter.mp (hmem₀ S₂ h₂ (by omega))).2
      have hcard1 : (wit S₁).card = A.card := hwit_card S₁ h₁ hc1
      constructor
      · intro hsub'; have := Finset.card_le_card hsub'; omega
      · intro h21; have := Finset.card_le_card h21; omega
    · simp only [hc1, hc2, ↓reduceIte]
      have hFsub : φ₀ S₁ ⊆ A := (Finset.mem_filter.mp (hmem₀ S₁ h₁ (by omega))).2.subset
      rw [prove_claim_2.1 n r f A S₂ (wit S₂) (hwit_spec S₂ h₂ hc2) (φ₀ S₁) hFsub]
      have hi1 := hinter₀ S₁ h₁ (by omega)
      constructor
      · intro hdisj x hx2
        have hxX : x ∈ X := h₂ hx2
        by_contra hx1
        have hxmem : x ∈ φ₀ S₁ ∩ X := by rw [hi1]; exact Finset.mem_sdiff.mpr ⟨hxX, hx1⟩
        exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hxmem).1 hx2
      · intro h21
        refine Finset.disjoint_left.mpr fun x hxφ hx2 => ?_
        have hxmem : x ∈ X \ S₁ := by rw [← hi1]; exact Finset.mem_inter.mpr ⟨hxφ, h₂ hx2⟩
        exact (Finset.mem_sdiff.mp hxmem).2 (h21 hx2)
    · simp only [hc1, hc2, ↓reduceIte]
      exact hiff₀ S₁ h₁ S₂ h₂ (by omega) (by omega)

-- Helper: clean version of dense_avoiding_exists with explicit 0 ≤ η
private lemma dense_avoiding_exists' {n m : ℕ} (hmn : m ≤ n) {k : ℕ}
    (rs : Fin k → ℕ) (Hs : Fin k → Finset (Finset (Fin n))) (η : ℝ) (hη0 : 0 ≤ η)
    (hη : (k : ℝ) * η ≤ 1 / (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ))
    (hH : ∀ i, (∀ S ∈ Hs i, S.card = rs i) ∧ ((Hs i).card : ℝ) ≤ η * ((n.choose (rs i) : ℕ) : ℝ)) :
    ∃ X : Finset (Fin n), X.card = m ∧ ∀ i, ∀ S ⊆ X, S ∉ Hs i := by
  classical
  let U : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ m ∧ ∀ i, S ∉ Hs i)
  have hdens : DenseLayers n m (1 / (((2 * m + 2) ^ (m + 1) : ℕ) : ℚ)) U := by
    intro j hj
    let bad := (blayer n j).filter (fun S => ∃ i, S ∈ Hs i)
    have hpart : (U.filter (fun S => S.card = j)) ∪ bad = blayer n j := by
      ext S; simp only [U, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_blayer]
      constructor
      · rintro (⟨⟨_, _⟩, h⟩ | ⟨h, _⟩) <;> exact h
      · intro hc; by_cases hex : ∃ i, S ∈ Hs i
        · exact Or.inr ⟨hc, hex⟩
        · exact Or.inl ⟨⟨by omega, by simpa using hex⟩, hc⟩
    have hdisj : Disjoint (U.filter (fun S => S.card = j)) bad :=
      Finset.disjoint_left.mpr fun S h1 h2 => by
        simp only [U, bad, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h2.2 with ⟨i, hi⟩; exact h1.1.2 i hi
    have hbad_sub : bad ⊆ (Finset.univ.filter (fun i : Fin k => rs i = j)).biUnion Hs := by
      intro S hS; simp only [bad, Finset.mem_filter, mem_blayer] at hS
      rcases hS.2 with ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← (hH i).1 S hi, hS.1]⟩, hi⟩
    have hbad_le : (bad.card : ℝ) ≤ (k : ℝ) * η * ((n.choose j : ℕ) : ℝ) := by
      have h1 : (bad.card : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => rs i = j), ((Hs i).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => rs i = j), ((Hs i).card : ℝ) ≤
          ∑ _i ∈ Finset.univ.filter (fun i : Fin k => rs i = j), (η * ((n.choose j : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← (Finset.mem_filter.mp hi).2]; exact (hH i).2
      have h3 : (((Finset.univ.filter (fun i : Fin k => rs i = j)).card : ℕ) : ℝ) ≤ (k : ℝ) := by
        have := Finset.card_le_univ (Finset.univ.filter (fun i : Fin k => rs i = j))
        simp at this; exact_mod_cast this
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      have hnn : 0 ≤ η * ((n.choose j : ℕ) : ℝ) := mul_nonneg hη0 (Nat.cast_nonneg _)
      nlinarith
    have hsum : ((U.filter (fun S => S.card = j)).card : ℝ) + (bad.card : ℝ) = ((n.choose j : ℕ) : ℝ) := by
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hpart, blayer_card] at hc; exact_mod_cast hc.symm
    have hR : (1 - (1 / (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ))) * ((n.choose j : ℕ) : ℝ) ≤
        ((U.filter (fun S => S.card = j)).card : ℝ) := by
      have hnn : (0 : ℝ) ≤ ((n.choose j : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hQ : ((1 - (1 / (((2 * m + 2) ^ (m + 1) : ℕ) : ℚ)) : ℚ) : ℝ) * ((n.choose j : ℕ) : ℝ) ≤
        ((U.filter (fun S => S.card = j)).card : ℝ) := by
      push_cast at hR ⊢; exact hR
    exact_mod_cast hQ
  rcases dense_set_exists n m hmn U hdens with ⟨X, hXc, hXU⟩
  exact ⟨X, hXc, fun i S hSX => (Finset.mem_filter.mp (hXU S hSX)).2.2 i⟩

private def consNat {k : ℕ} (r : ℕ) (rs : Fin k → ℕ) : Fin (k + 1) → ℕ :=
  Fin.cons r rs

-- Clean generalized lower-half step with arbitrary r_up:
private lemma step_lower_half' {n m r_down r_up k : ℕ} {f g : Finset (Finset (Fin n))}
    (hgf : g ⊆ f) (hsize : ∀ A ∈ g, A.card ≤ n / 2)
    (rs : Fin k → ℕ) (Hs : Fin k → Finset (Finset (Fin n)))
    (hHs_unif : ∀ i, ∀ S ∈ Hs i, S.card = rs i)
    {η_next C_next : ℝ} (hη0 : 0 < η_next) (hη1 : η_next ≤ 1) (hC0 : 0 ≤ C_next)
    (hgood : ∀ A ∈ g, ∀ i, ((A.powersetCard (rs i) ∩ Hs i).card : ℝ) ≤ η_next * ((A.card.choose (rs i) : ℕ) : ℝ))
    (hlub : C_next + 1 + ((r_down : ℝ) + 2 * (r_down : ℝ) ^ 2 / η_next) < LubellMass n g)
    (hrec : ∀ (w : ℕ) (fw : Finset (Finset (Fin w)))
        (Hsw : Fin (k + 1) → Finset (Finset (Fin w))),
        (∀ j, (∀ S ∈ Hsw j, S.card = consNat r_down rs j) ∧
          ((Hsw j).card : ℝ) ≤ η_next * ((w.choose (consNat r_down rs j) : ℕ) : ℝ)) →
        C_next < LubellMass w fw →
        ∃ X : Finset (Fin w), X.card = m ∧ (∀ j, ∀ S ⊆ X, S ∉ Hsw j) ∧
          (DownEmb w fw X (r_down + 1) ∨ UpEmb w fw X r_up)) :
    ∃ X : Finset (Fin n), X.card = m ∧ (∀ i, ∀ S ⊆ X, S ∉ Hs i) ∧
      (DownEmb n f X r_down ∨ UpEmb n f X r_up) := by
  classical
  let g_bad := g.filter (fun A => intervalMass n g A ≤ C_next + 1)
  let g_good := g.filter (fun A => C_next + 1 < intervalMass n g A)
  have hbad_le : LubellMass n g_bad ≤ C_next + 1 := by
    by_cases hne : g_bad.Nonempty
    · rcases prove_claim_4 n g_bad hne with ⟨A, hA, _, _, hle, _⟩
      have hAg := (Finset.mem_filter.mp hA).2
      have hmono : intervalMass n g_bad A ≤ intervalMass n g A := by
        unfold intervalMass
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) fun _ _ _ => by positivity
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp [LubellMass]; linarith
  have hsplit : g = g_bad ∪ g_good := by
    ext A; simp only [g_bad, g_good, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hA
      by_cases h : intervalMass n g A ≤ C_next + 1
      · exact Or.inl ⟨hA, h⟩
      · exact Or.inr ⟨hA, by linarith⟩
    · rintro (h | h) <;> exact h.1
  have hgood_lub : (r_down : ℝ) + 2 * (r_down : ℝ) ^ 2 / η_next < LubellMass n g_good := by
    have hu := lubell_union_le n g_bad g_good; rw [← hsplit] at hu; linarith
  have hflex : HasFlexible n r_down η_next g_good := by
    by_contra hnf
    have h5 := prove_claim_5 n r_down η_next hη0 hη1 g_good hnf
      (fun A hA => hsize A (Finset.mem_filter.mp hA).1)
    linarith
  rcases hflex with ⟨A, hAgood, hApiv⟩
  have hAg : A ∈ g := (Finset.mem_filter.mp hAgood).1
  have hAint : C_next + 1 < intervalMass n g A := (Finset.mem_filter.mp hAgood).2
  -- Bijection between Fin A.card and {x // x ∈ A}
  let w : ℕ := A.card
  let e : Fin w ≃ {x // x ∈ A} := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let lift : Finset (Fin w) → Finset (Fin n) := fun S => S.image (fun j => (e j).1)
  have hlift_inj : Function.Injective lift :=
    Finset.image_injective (fun a b h => e.injective (Subtype.ext h))
  have hlift_sub : ∀ S : Finset (Fin w), lift S ⊆ A := fun S x hx => by
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact (e j).2
  have hlift_card : ∀ S : Finset (Fin w), (lift S).card = S.card := fun S =>
    Finset.card_image_of_injective S (fun a b h => e.injective (Subtype.ext h))
  let drop : Finset (Fin n) → Finset (Fin w) := fun T =>
    Finset.univ.filter (fun j => (e j).1 ∈ T)
  have hlift_drop : ∀ T ⊆ A, lift (drop T) = T := fun T hTA => by
    ext x; simp only [lift, drop, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, hx⟩ => hx ▸ hj, fun hx => ⟨e.symm ⟨x, hTA hx⟩, by simpa using hx, by simp⟩⟩
  have hdrop_lift : ∀ S : Finset (Fin w), drop (lift S) = S := fun S => by
    ext j; simp only [drop, lift, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨k, hk, heq⟩ => by have : k = j := e.injective (Subtype.ext heq); exact this ▸ hk,
      fun hj => ⟨j, hj, rfl⟩⟩
  have hdrop_mono : ∀ {S₁ S₂ : Finset (Fin n)}, S₁ ⊆ S₂ → drop S₁ ⊆ drop S₂ := fun h j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hj).2⟩
  have hlift_inter : ∀ S₁ S₂ : Finset (Fin w), lift S₁ ∩ lift S₂ = lift (S₁ ∩ S₂) := fun S₁ S₂ => by
    ext x; simp only [lift, Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨j₁, h1, rfl⟩, ⟨j₂, h2, h2x⟩⟩
      have hjeq : j₂ = j₁ := e.injective (Subtype.ext h2x)
      exact ⟨j₁, ⟨h1, hjeq ▸ h2⟩, rfl⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨j, h1, rfl⟩, ⟨j, h2, rfl⟩⟩
  have hlift_sdiff : ∀ S₁ S₂ : Finset (Fin w), lift (S₁ \ S₂) = lift S₁ \ lift S₂ := fun S₁ S₂ => by
    ext x; simp only [lift, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨j, h1, rfl⟩, ?_⟩
      rintro ⟨k, hk, heq⟩
      have hkj : k = j := e.injective (Subtype.ext heq)
      exact h2 (hkj ▸ hk)
    · rintro ⟨⟨j, h1, rfl⟩, h2⟩
      exact ⟨j, ⟨h1, fun hj => h2 ⟨j, hj, rfl⟩⟩, rfl⟩
  have hlift_sub_iff : ∀ S₁ S₂ : Finset (Fin w), lift S₁ ⊆ lift S₂ ↔ S₁ ⊆ S₂ := fun S₁ S₂ =>
    Finset.image_subset_image_iff (fun a b h => e.injective (Subtype.ext h))
  -- Strict subset family on Fin w
  let f_strict := f.filter (fun F => F ⊂ A)
  let fw : Finset (Finset (Fin w)) := f_strict.image drop
  have hfw_lub : C_next < LubellMass w fw := by
    let g_strict := g.filter (fun F => F ⊂ A)
    have hgs_sub : g_strict.image drop ⊆ fw :=
      Finset.image_subset_image (Finset.filter_subset_filter _ hgf)
    have hgs_lub : LubellMass w (g_strict.image drop) =
        ∑ F ∈ g_strict, (1 : ℝ) / ((A.card.choose F.card : ℕ) : ℝ) := by
      unfold LubellMass
      rw [Finset.sum_image (fun F₁ h₁ F₂ h₂ heq => by
        have h1 := (Finset.mem_filter.mp h₁).2.subset
        have h2 := (Finset.mem_filter.mp h₂).2.subset
        rw [← hlift_drop F₁ h1, ← hlift_drop F₂ h2, heq])]
      refine Finset.sum_congr rfl fun F hF => ?_
      have hFA := (Finset.mem_filter.mp hF).2.subset
      rw [← hlift_card (drop F), hlift_drop F hFA]
    have hdiff : intervalMass n g A ≤
        (∑ F ∈ g_strict, (1 : ℝ) / ((A.card.choose F.card : ℕ) : ℝ)) + 1 := by
      unfold intervalMass
      have hsub : g.filter (fun F => F ⊆ A) ⊆ insert A g_strict := fun F hF => by
        rw [Finset.mem_filter] at hF
        by_cases hFA : F = A
        · exact Finset.mem_insert_self _ _ |> fun h => hFA ▸ h
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hF.1, Finset.ssubset_iff_subset_ne.mpr ⟨hF.2, hFA⟩⟩)
      calc _ ≤ ∑ F ∈ insert A g_strict, (1 : ℝ) / ((A.card.choose F.card : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ (1 : ℝ) / ((A.card.choose A.card : ℕ) : ℝ) +
              ∑ F ∈ g_strict, (1 : ℝ) / ((A.card.choose F.card : ℕ) : ℝ) := by
            by_cases hAm : A ∈ g_strict
            · rw [Finset.insert_eq_of_mem hAm]; linarith [show (0 : ℝ) ≤ 1 / ((A.card.choose A.card : ℕ) : ℝ) by positivity]
            · rw [Finset.sum_insert hAm]
        _ = (∑ F ∈ g_strict, (1 : ℝ) / ((A.card.choose F.card : ℕ) : ℝ)) + 1 := by
            rw [Nat.choose_self]; simp; ring
    have := lubell_mono hgs_sub; linarith
  -- Hypergraphs on Fin w: head is non-pivots of A in g_good, tail is restrictions of Hs
  let T_npiv : Finset (Finset (Fin w)) := (npivA n r_down g_good A).image drop
  let Hsw : Fin (k + 1) → Finset (Finset (Fin w)) :=
    Fin.cons T_npiv (fun i => (A.powersetCard (rs i) ∩ Hs i).image drop)
  have hHsw : ∀ j, (∀ S ∈ Hsw j, S.card = consNat r_down rs j) ∧
      ((Hsw j).card : ℝ) ≤ η_next * ((w.choose (consNat r_down rs j) : ℕ) : ℝ) := by
    intro j; refine Fin.cases ?_ ?_ j
    · simp only [Hsw, consNat, Fin.cons_zero]
      refine ⟨fun S hS => ?_, ?_⟩
      · rcases Finset.mem_image.mp hS with ⟨X, hX, rfl⟩
        have hX' := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1
        rw [← hlift_card (drop X), hlift_drop X hX'.1, hX'.2]
      · have hcard : T_npiv.card ≤ (npivA n r_down g_good A).card := Finset.card_image_le
        have hpart := pivot_partition n r_down g_good A
        have hcast : (pivotCount n r_down g_good A : ℝ) + ((npivA n r_down g_good A).card : ℝ) =
            ((A.card.choose r_down : ℕ) : ℝ) := by exact_mod_cast hpart
        have hle : (T_npiv.card : ℝ) ≤ ((npivA n r_down g_good A).card : ℝ) := by exact_mod_cast hcard
        linarith
    · intro i; simp only [Hsw, consNat, Fin.cons_succ]
      refine ⟨fun S hS => ?_, ?_⟩
      · rcases Finset.mem_image.mp hS with ⟨X, hX, rfl⟩
        have hX' := Finset.mem_powersetCard.mp (Finset.mem_inter.mp hX).1
        rw [← hlift_card (drop X), hlift_drop X hX'.1, hX'.2]
      · have hle : (((A.powersetCard (rs i) ∩ Hs i).image drop).card : ℝ) ≤
            ((A.powersetCard (rs i) ∩ Hs i).card : ℝ) := by exact_mod_cast Finset.card_image_le
        exact hle.trans (hgood A hAg i)
  -- Apply recursive hypothesis
  rcases hrec w fw Hsw hHsw hfw_lub with ⟨Xw, hXwc, hXw_avoid, hEmb⟩
  let X := lift Xw
  have hXc : X.card = m := by rw [hlift_card, hXwc]
  have hXA : X ⊆ A := hlift_sub Xw
  have hX_avoid : ∀ i, ∀ S ⊆ X, S ∉ Hs i := fun i S hSX hSH => by
    have hSc : S.card = rs i := hHs_unif i S hSH
    have hmem : drop S ∈ Hsw i.succ := by
      simp only [Hsw, Fin.cons_succ]
      exact Finset.mem_image.mpr ⟨S, Finset.mem_inter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hSX.trans hXA, hSc⟩, hSH⟩, rfl⟩
    have hsub : drop S ⊆ Xw := hdrop_lift Xw ▸ hdrop_mono hSX
    exact hXw_avoid i.succ (drop S) hsub hmem
  refine ⟨X, hXc, hX_avoid, ?_⟩
  rcases hEmb with hDown | hUp
  · left
    rcases hDown with ⟨φw, hmemw, hinterw, hiffw⟩
    have hDown_strict : DownEmb n f_strict X (r_down + 1) := by
      refine ⟨fun S => lift (φw (drop S)), ?_, ?_, ?_⟩
      · intro S hSX hr
        have hdsub : drop S ⊆ Xw := hdrop_lift Xw ▸ hdrop_mono hSX
        have hdcard : (drop S).card = S.card := by rw [← hlift_card (drop S), hlift_drop S (hSX.trans hXA)]
        rcases Finset.mem_image.mp (hmemw (drop S) hdsub (by omega)) with ⟨F, hF, hFeq⟩
        dsimp only; rw [← hFeq, hlift_drop F (Finset.mem_filter.mp hF).2.subset]; exact hF
      · intro S hSX hr
        have hdsub : drop S ⊆ Xw := hdrop_lift Xw ▸ hdrop_mono hSX
        have hdcard : (drop S).card = S.card := by rw [← hlift_card (drop S), hlift_drop S (hSX.trans hXA)]
        have hi := hinterw (drop S) hdsub (by omega)
        dsimp only [X]; rw [hlift_inter, hi, hlift_sdiff, hlift_drop S (hSX.trans hXA)]
      · intro S₁ h₁ S₂ h₂ hr₁ hr₂
        have hd1 : drop S₁ ⊆ Xw := hdrop_lift Xw ▸ hdrop_mono h₁
        have hd2 : drop S₂ ⊆ Xw := hdrop_lift Xw ▸ hdrop_mono h₂
        have hc1 : (drop S₁).card = S₁.card := by rw [← hlift_card (drop S₁), hlift_drop S₁ (h₁.trans hXA)]
        have hc2 : (drop S₂).card = S₂.card := by rw [← hlift_card (drop S₂), hlift_drop S₂ (h₂.trans hXA)]
        dsimp only; rw [hlift_sub_iff, hiffw (drop S₁) hd1 (drop S₂) hd2 (by omega) (by omega),
          ← hlift_sub_iff, hlift_drop S₁ (h₁.trans hXA), hlift_drop S₂ (h₂.trans hXA)]
    have hpiv : ∀ S ⊆ X, S.card = r_down → IsPivot n r_down f A S := fun S hSX hSc => by
      by_contra hnp
      have hnp' : ¬ IsPivot n r_down g_good A S := fun ⟨B, hB⟩ =>
        hnp ⟨B, hB.1, hB.2.1, hgf (Finset.mem_filter.mp hB.2.2.1).1, hB.2.2.2⟩
      have hmem : drop S ∈ Hsw 0 := by
        simp only [Hsw, Fin.cons_zero, T_npiv]
        exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hSX.trans hXA, hSc⟩, hnp'⟩, rfl⟩
      have hdsub : drop S ⊆ Xw := hdrop_lift Xw ▸ hdrop_mono hSX
      exact hXw_avoid 0 (drop S) hdsub hmem
    exact downEmb_extend hXA hpiv hDown_strict
  · right
    rcases hUp with ⟨ψw, hmemw, hinterw, hiffw⟩
    refine ⟨fun S => lift (ψw (drop S)), ?_, ?_, ?_⟩
    · intro S hSX hr
      have hdsub : drop S ⊆ Xw := hdrop_lift Xw ▸ hdrop_mono hSX
      have hdcard : (drop S).card = S.card := by rw [← hlift_card (drop S), hlift_drop S (hSX.trans hXA)]
      rcases Finset.mem_image.mp (hmemw (drop S) hdsub (by omega)) with ⟨F, hF, hFeq⟩
      dsimp only; rw [← hFeq, hlift_drop F (Finset.mem_filter.mp hF).2.subset]
      exact (Finset.mem_filter.mp hF).1
    · intro S hSX hr
      have hdsub : drop S ⊆ Xw := hdrop_lift Xw ▸ hdrop_mono hSX
      have hdcard : (drop S).card = S.card := by rw [← hlift_card (drop S), hlift_drop S (hSX.trans hXA)]
      have hi := hinterw (drop S) hdsub (by omega)
      dsimp only [X]; rw [hlift_inter, hi, hlift_drop S (hSX.trans hXA)]
    · intro S₁ h₁ S₂ h₂ hr₁ hr₂
      have hd1 : drop S₁ ⊆ Xw := hdrop_lift Xw ▸ hdrop_mono h₁
      have hd2 : drop S₂ ⊆ Xw := hdrop_lift Xw ▸ hdrop_mono h₂
      have hc1 : (drop S₁).card = S₁.card := by rw [← hlift_card (drop S₁), hlift_drop S₁ (h₁.trans hXA)]
      have hc2 : (drop S₂).card = S₂.card := by rw [← hlift_card (drop S₂), hlift_drop S₂ (h₂.trans hXA)]
      dsimp only; rw [hlift_sub_iff, hiffw (drop S₁) hd1 (drop S₂) hd2 (by omega) (by omega),
        ← hlift_sub_iff, hlift_drop S₁ (h₁.trans hXA), hlift_drop S₂ (h₂.trans hXA)]

-- Main induction on s = a + b (where r_down = m + 1 - a, r_up = m + 1 - b)
private lemma pivot_ind (m : ℕ) :
    ∀ (s a b : ℕ), a + b = s → a ≤ m + 1 → b ≤ m + 1 →
      ∀ (k : ℕ) (rs : Fin k → ℕ),
        ∃ (η C : ℝ), 0 < η ∧ η ≤ 1 ∧ 0 ≤ C ∧
          ∀ (n : ℕ) (f : Finset (Finset (Fin n))) (Hs : Fin k → Finset (Finset (Fin n))),
            (∀ i, (∀ S ∈ Hs i, S.card = rs i) ∧ ((Hs i).card : ℝ) ≤ η * ((n.choose (rs i) : ℕ) : ℝ)) →
            C < LubellMass n f →
            ∃ X : Finset (Fin n), X.card = m ∧ (∀ i, ∀ S ⊆ X, S ∉ Hs i) ∧
              (DownEmb n f X (m + 1 - a) ∨ UpEmb n f X (m + 1 - b)) := by
  intro s; induction s with
  | zero =>
    intro a b hab ha hb k rs
    have ha0 : a = 0 := by omega
    subst ha0
    let η : ℝ := min 1 (1 / (((k + 1 : ℕ) : ℝ) * (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ)))
    refine ⟨η, (m : ℝ) + 1, by positivity, min_le_left _ _, by positivity, fun n f Hs hHs hlub => ?_⟩
    have hmn : m ≤ n := by
      have := lubell_le_add_one n f
      have : (m : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast le_of_lt this
    have hη_le : (k : ℝ) * η ≤ 1 / (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ) := by
      have h1 : η ≤ 1 / (((k + 1 : ℕ) : ℝ) * (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ)) := min_le_right _ _
      have hpos : (0 : ℝ) < (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ) := by positivity
      calc (k : ℝ) * η ≤ (k : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) * (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
        _ = ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * (1 / (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ)) := by ring
        _ ≤ 1 * (1 / (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one (by positivity)]; push_cast; linarith
        _ = _ := one_mul _
    rcases dense_avoiding_exists' hmn rs Hs η (by positivity) hη_le hHs with ⟨X, hXc, hXav⟩
    refine ⟨X, hXc, hXav, Or.inl ⟨fun _ => ∅, fun S hS hr => ?_, fun S hS hr => ?_, fun S₁ h₁ _ _ hr₁ _ => ?_⟩⟩
    · exfalso; have := Finset.card_le_card hS; omega
    · exfalso; have := Finset.card_le_card hS; omega
    · exfalso; have := Finset.card_le_card h₁; omega
  | succ s ih =>
    intro a b hab ha hb k rs
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · let η : ℝ := min 1 (1 / (((k + 1 : ℕ) : ℝ) * (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ)))
      refine ⟨η, (m : ℝ) + 1, by positivity, min_le_left _ _, by positivity, fun n f Hs hHs hlub => ?_⟩
      have hmn : m ≤ n := by have := lubell_le_add_one n f; exact_mod_cast (by linarith : (m : ℝ) ≤ (n : ℝ))
      have hη_le : (k : ℝ) * η ≤ 1 / (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ) := by
        have h1 : η ≤ 1 / (((k + 1 : ℕ) : ℝ) * (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ)) := min_le_right _ _
        calc (k : ℝ) * η ≤ (k : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) * (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
          _ = ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * (1 / (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ)) := by ring
          _ ≤ 1 * (1 / (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [div_le_one (by positivity)]; push_cast; linarith
          _ = _ := one_mul _
      rcases dense_avoiding_exists' hmn rs Hs η (by positivity) hη_le hHs with ⟨X, hXc, hXav⟩
      refine ⟨X, hXc, hXav, Or.inl ⟨fun _ => ∅, fun S hS hr => ?_, fun S hS hr => ?_, fun S₁ h₁ _ _ hr₁ _ => ?_⟩⟩
      · exfalso; have := Finset.card_le_card hS; omega
      · exfalso; have := Finset.card_le_card hS; omega
      · exfalso; have := Finset.card_le_card h₁; omega
    rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · let η : ℝ := min 1 (1 / (((k + 1 : ℕ) : ℝ) * (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ)))
      refine ⟨η, (m : ℝ) + 1, by positivity, min_le_left _ _, by positivity, fun n f Hs hHs hlub => ?_⟩
      have hmn : m ≤ n := by have := lubell_le_add_one n f; exact_mod_cast (by linarith : (m : ℝ) ≤ (n : ℝ))
      have hη_le : (k : ℝ) * η ≤ 1 / (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ) := by
        have h1 : η ≤ 1 / (((k + 1 : ℕ) : ℝ) * (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ)) := min_le_right _ _
        calc (k : ℝ) * η ≤ (k : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) * (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
          _ = ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * (1 / (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ)) := by ring
          _ ≤ 1 * (1 / (((2 * m + 2) ^ (m + 1) : ℕ) : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [div_le_one (by positivity)]; push_cast; linarith
          _ = _ := one_mul _
      rcases dense_avoiding_exists' hmn rs Hs η (by positivity) hη_le hHs with ⟨X, hXc, hXav⟩
      refine ⟨X, hXc, hXav, Or.inr ⟨fun _ => ∅, fun S hS hr => ?_, fun S hS hr => ?_, fun S₁ h₁ _ _ hr₁ _ => ?_⟩⟩
      · exfalso; have := Finset.card_le_card hS; omega
      · exfalso; have := Finset.card_le_card hS; omega
      · exfalso; have := Finset.card_le_card h₁; omega
    -- Both a ≥ 1 and b ≥ 1: call IH for (a-1, b) and (b-1, a)
    let r_a := m + 1 - a
    let r_b := m + 1 - b
    rcases ih (a - 1) b (by omega) (by omega) hb (k + 1) (consNat r_a rs) with
      ⟨η₁, C₁, hη₁0, hη₁1, hC₁0, hrec₁⟩
    rcases ih (b - 1) a (by omega) (by omega) ha (k + 1) (consNat r_b rs) with
      ⟨η₂, C₂, hη₂0, hη₂1, hC₂0, hrec₂⟩
    let η_next : ℝ := min η₁ η₂
    have hηn0 : 0 < η_next := lt_min hη₁0 hη₂0
    have hηn1 : η_next ≤ 1 := (min_le_left _ _).trans hη₁1
    let C_next : ℝ := max C₁ C₂
    have hCn0 : 0 ≤ C_next := le_max_of_le_left hC₁0
    -- Apply hypergeom_conc to each rank rs i with ε = η_next
    have hconc_all : ∀ i : Fin k, ∃ (ci ηi : ℝ) (mi : ℕ), 0 < ci ∧ 0 < ηi ∧
        ∀ (n w : ℕ) (T : Finset (Finset (Fin n))),
          mi ≤ w → w ≤ n → (∀ S ∈ T, S.card = rs i) →
          ((T.card : ℝ) ≤ ηi * ((n.choose (rs i) : ℕ) : ℝ)) →
          ((((blayer n w).filter (fun X => η_next * ((w.choose (rs i) : ℕ) : ℝ) < ((X.powersetCard (rs i) ∩ T).card : ℝ))).card : ℝ)
            ≤ Real.exp (-(ci * (w : ℝ))) * ((n.choose w : ℕ) : ℝ)) :=
      fun i => hypergeom_conc η_next (rs i) hηn0 hηn1
    choose ci ηi mi hci_pos hηi_pos hci_spec using hconc_all
    let η_cur : ℝ := if hk : k = 0 then 1 else min 1 (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩) ηi)
    have hηc0 : 0 < η_cur := by
      dsimp only [η_cur]; split_ifs with hk
      · norm_num
      · refine lt_min zero_lt_one ?_
        rw [Finset.lt_inf'_iff]; exact fun i _ => hηi_pos i
    have hηc1 : η_cur ≤ 1 := by dsimp only [η_cur]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
    have hηc_le : ∀ i : Fin k, η_cur ≤ ηi i := fun i => by
      dsimp only [η_cur]; split_ifs with hk
      · exact Fin.elim0 (hk ▸ i)
      · exact (min_le_right _ _).trans (Finset.inf'_le ηi (Finset.mem_univ i))
    let m₀ : ℕ := Finset.univ.sup mi
    have hm₀_ge : ∀ i : Fin k, mi i ≤ m₀ := fun i => Finset.le_sup (Finset.mem_univ i)
    let loss : ℝ := 2 * (m₀ : ℝ) + 2 * ∑ i : Fin k, 1 / (1 - Real.exp (-(ci i)))
    have hloss0 : 0 ≤ loss := by
      dsimp only [loss]; refine add_nonneg (by positivity) (mul_nonneg (by norm_num) ?_)
      refine Finset.sum_nonneg fun i _ => ?_
      have : Real.exp (-(ci i)) < 1 := Real.exp_lt_one_iff.mpr (by linarith [hci_pos i])
      exact div_nonneg zero_le_one (by linarith)
    let B_half : ℝ := C_next + 1 + ((m : ℝ) + 2 * (m : ℝ) ^ 2 / η_next)
    let C : ℝ := loss + 2 * B_half
    refine ⟨η_cur, C, hηc0, hηc1, by positivity, fun n f Hs hHs hlub => ?_⟩
    classical
    -- Define bad sets to prune from f
    let badLow := f.filter (fun F => F.card < m₀)
    let badHigh := f.filter (fun F => n - F.card < m₀)
    let badH : Fin k → Finset (Finset (Fin n)) := fun i =>
      (Finset.univ : Finset (Finset (Fin n))).filter
        (fun X => m₀ ≤ X.card ∧ η_next * ((X.card.choose (rs i) : ℕ) : ℝ) < ((X.powersetCard (rs i) ∩ Hs i).card : ℝ))
    let badHc : Fin k → Finset (Finset (Fin n)) := fun i => (badH i).image (·ᶜ)
    let badAll := badLow ∪ badHigh ∪ (Finset.univ.biUnion badH) ∪ (Finset.univ.biUnion badHc)
    have hbadLow_le : LubellMass n badLow ≤ (m₀ : ℝ) := lubell_filter_card_lt n m₀ f
    have hbadHigh_le : LubellMass n badHigh ≤ (m₀ : ℝ) := by
      rw [← lubell_compl n badHigh]
      have hsub : badHigh.image (·ᶜ) ⊆ (f.image (·ᶜ)).filter (fun G => G.card < m₀) := by
        intro G hG
        rcases Finset.mem_image.mp hG with ⟨F, hF, rfl⟩
        rw [Finset.mem_filter] at hF ⊢
        exact ⟨Finset.mem_image.mpr ⟨F, hF.1, rfl⟩, by rw [Finset.card_compl, Fintype.card_fin]; exact hF.2⟩
      exact (lubell_mono hsub).trans (lubell_filter_card_lt n m₀ (f.image (·ᶜ)))
    have hbadH_le : ∀ i : Fin k, LubellMass n (badH i) ≤ 1 / (1 - Real.exp (-(ci i))) := fun i =>
      lubell_bad_hypergraph_le n (rs i) m₀ (ci i) η_next (hci_pos i) (Hs i) fun w hwm hwn =>
        hci_spec i n w (Hs i) ((hm₀_ge i).trans hwm) hwn (hHs i).1
          ((hHs i).2.trans (mul_le_mul_of_nonneg_right (hηc_le i) (Nat.cast_nonneg _)))
    have hbadAll_le : LubellMass n badAll ≤ loss := by
      have h1 := lubell_union_le n (badLow ∪ badHigh ∪ Finset.univ.biUnion badH) (Finset.univ.biUnion badHc)
      have h2 := lubell_union_le n (badLow ∪ badHigh) (Finset.univ.biUnion badH)
      have h3 := lubell_union_le n badLow badHigh
      have h4 := lubell_biUnion_le n (Finset.univ : Finset (Fin k)) badH
      have h5 := lubell_biUnion_le n (Finset.univ : Finset (Fin k)) badHc
      have h5' : ∑ i : Fin k, LubellMass n (badHc i) = ∑ i : Fin k, LubellMass n (badH i) :=
        Finset.sum_congr rfl fun i _ => lubell_compl n (badH i)
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hbadH_le i
      dsimp only [loss]; linarith
    let f_surv := f \ badAll
    have hsurv_lub : 2 * B_half < LubellMass n f_surv := by
      have := lubell_sdiff_ge n f badAll; linarith
    let f_low := f_surv.filter (fun F => F.card ≤ n / 2)
    let f_high := f_surv.filter (fun F => n - F.card ≤ n / 2)
    have hcover : f_surv ⊆ f_low ∪ f_high := fun F hF => by
      simp only [f_low, f_high, Finset.mem_union, Finset.mem_filter]
      have hFn : F.card ≤ n := by simpa using Finset.card_le_univ F
      by_cases h : F.card ≤ n / 2
      · exact Or.inl ⟨hF, h⟩
      · exact Or.inr ⟨hF, by omega⟩
    have hhalves : 2 * B_half < LubellMass n f_low + LubellMass n f_high := by
      linarith [lubell_mono hcover, lubell_union_le n f_low f_high]
    have hgood_surv : ∀ F ∈ f_surv, ∀ i,
        ((F.powersetCard (rs i) ∩ Hs i).card : ℝ) ≤ η_next * ((F.card.choose (rs i) : ℕ) : ℝ) := fun F hF i => by
      have hnot : F ∉ badAll := (Finset.mem_sdiff.mp hF).2
      have hFm0 : m₀ ≤ F.card := by
        by_contra hlt; apply hnot
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hF).1, by omega⟩)))
      by_contra hgt; apply hnot
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFm0, by linarith⟩⟩))
    have hgood_surv_c : ∀ F ∈ f_surv, ∀ i,
        (((Fᶜ : Finset (Fin n)).powersetCard (rs i) ∩ Hs i).card : ℝ) ≤
          η_next * (((Fᶜ : Finset (Fin n)).card.choose (rs i) : ℕ) : ℝ) := fun F hF i => by
      have hnot : F ∉ badAll := (Finset.mem_sdiff.mp hF).2
      have hFcm0 : m₀ ≤ (Fᶜ : Finset (Fin n)).card := by
        rw [Finset.card_compl, Fintype.card_fin]
        by_contra hlt; apply hnot
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hF).1, by omega⟩)))
      by_contra hgt; apply hnot
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩)
      exact Finset.mem_image.mpr ⟨Fᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFcm0, by linarith⟩, compl_compl F⟩
    by_cases hlow : B_half < LubellMass n f_low
    · have hra_le : (r_a : ℝ) + 2 * (r_a : ℝ) ^ 2 / η_next ≤ (m : ℝ) + 2 * (m : ℝ) ^ 2 / η_next := by
        have h1 : (r_a : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : r_a ≤ m)
        have h2 : (r_a : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
        have h3 : 2 * (r_a : ℝ) ^ 2 / η_next ≤ 2 * (m : ℝ) ^ 2 / η_next :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hηn0)
        linarith
      have hstep := step_lower_half' (n := n) (m := m) (r_down := r_a) (r_up := r_b) (k := k)
        (f := f) (g := f_low)
        ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
        (fun A hA => (Finset.mem_filter.mp hA).2)
        rs Hs (fun i => (hHs i).1) hηn0 hηn1 hCn0
        (fun A hA i => hgood_surv A (Finset.mem_filter.mp hA).1 i)
        (by dsimp only [B_half] at hlow; linarith)
        (fun w fw Hsw hHsw hfw => by
          have hHsw1 : ∀ j, (∀ S ∈ Hsw j, S.card = consNat r_a rs j) ∧
              ((Hsw j).card : ℝ) ≤ η₁ * ((w.choose (consNat r_a rs j) : ℕ) : ℝ) := fun j =>
            ⟨(hHsw j).1, (hHsw j).2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))⟩
          have hres := hrec₁ w fw Hsw hHsw1 (lt_of_le_of_lt (le_max_left _ _) hfw)
          rwa [show m + 1 - (a - 1) = r_a + 1 by omega] at hres)
      exact hstep
    · have hhigh : B_half < LubellMass n f_high := by linarith
      let fc := f.image (·ᶜ)
      let g := f_high.image (·ᶜ)
      have hgc : LubellMass n g = LubellMass n f_high := lubell_compl n f_high
      have hrb_le : (r_b : ℝ) + 2 * (r_b : ℝ) ^ 2 / η_next ≤ (m : ℝ) + 2 * (m : ℝ) ^ 2 / η_next := by
        have h1 : (r_b : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : r_b ≤ m)
        have h2 : (r_b : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
        have h3 : 2 * (r_b : ℝ) ^ 2 / η_next ≤ 2 * (m : ℝ) ^ 2 / η_next :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hηn0)
        linarith
      rcases step_lower_half' (n := n) (m := m) (r_down := r_b) (r_up := r_a) (k := k)
        (f := fc) (g := g)
        (Finset.image_subset_image ((Finset.filter_subset _ _).trans Finset.sdiff_subset))
        (fun A hA => by
          rcases Finset.mem_image.mp hA with ⟨F, hF, rfl⟩
          rw [Finset.card_compl, Fintype.card_fin]; exact (Finset.mem_filter.mp hF).2)
        rs Hs (fun i => (hHs i).1) hηn0 hηn1 hCn0
        (fun A hA i => by
          rcases Finset.mem_image.mp hA with ⟨F, hF, rfl⟩
          exact hgood_surv_c F (Finset.mem_filter.mp hF).1 i)
        (by dsimp only [B_half] at hhigh; linarith)
        (fun w fw Hsw hHsw hfw => by
          have hHsw2 : ∀ j, (∀ S ∈ Hsw j, S.card = consNat r_b rs j) ∧
              ((Hsw j).card : ℝ) ≤ η₂ * ((w.choose (consNat r_b rs j) : ℕ) : ℝ) := fun j =>
            ⟨(hHsw j).1, (hHsw j).2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))⟩
          have hres := hrec₂ w fw Hsw hHsw2 (lt_of_le_of_lt (le_max_right _ _) hfw)
          rwa [show m + 1 - (b - 1) = r_b + 1 by omega] at hres)
        with ⟨X, hXc, hXav, hEmb⟩
      refine ⟨X, hXc, hXav, ?_⟩
      rcases hEmb with hDown | hUp
      · exact Or.inr (downEmb_compl_to_upEmb hDown)
      · exact Or.inl (upEmb_compl_to_downEmb hUp)

theorem solution : Audit.A2989.claim_6 := by
  intro P _ _ _
  let m := Fintype.card P
  rcases pivot_ind m (2 * (m + 1)) (m + 1) (m + 1) (by omega) le_rfl le_rfl 0 Fin.elim0 with
    ⟨_, C, _, _, _, hmain⟩
  refine ⟨C, fun n f hno => ?_⟩
  by_contra hgt
  have hgt' : C < LubellMass n f := lt_of_not_ge hgt
  rcases hmain n f Fin.elim0 (fun i => Fin.elim0 i) hgt' with ⟨X, hXc, _, hEmb⟩
  rw [Nat.sub_self] at hEmb
  apply hno
  rcases hEmb with hDown | hUp
  · exact hasQplus_imp_containsInduced P (hasQminus_imp_hasQplus (downEmb_zero_imp_hasQminus hXc hDown))
  · exact hasQplus_imp_containsInduced P (upEmb_zero_imp_hasQplus hXc hUp)

end Sub.S6592
