import Audit.A4123
import Audit.A4123s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6337

open scoped Classical

private def toNatSet {n : ℕ} (S : Finset (Fin n)) : Finset ℕ :=
  S.image (fun x => x.val + 1)

private def toFinSet (n : ℕ) (S : Finset ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => x.val + 1 ∈ S)

private lemma succ_val_inj {n : ℕ} : Function.Injective (fun x : Fin n => x.val + 1) := by
  intro x y h
  exact Fin.ext (Nat.succ.inj h)

private lemma toNatSet_inj {n : ℕ} : Function.Injective (toNatSet (n := n)) := by
  intro A B h
  ext x
  have hmem : x.val + 1 ∈ toNatSet A ↔ x.val + 1 ∈ toNatSet B := by rw [h]
  simp only [toNatSet, Finset.mem_image] at hmem
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := hmem.mp ⟨x, hx, rfl⟩
    rwa [← succ_val_inj hxy]
  · intro hx
    obtain ⟨y, hy, hxy⟩ := hmem.mpr ⟨x, hx, rfl⟩
    rwa [← succ_val_inj hxy]

private lemma toFinSet_toNatSet {n : ℕ} (S : Finset (Fin n)) :
    toFinSet n (toNatSet S) = S := by
  ext x
  simp only [toFinSet, toNatSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rwa [← succ_val_inj hxy]
  · intro hx
    exact ⟨x, hx, rfl⟩

private lemma toNatSet_toFinSet {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Audit.A4123.initialN n) :
    toNatSet (toFinSet n S) = S := by
  ext y
  simp only [toNatSet, toFinSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    have hmem := Finset.mem_Icc.mp (hS hy)
    refine ⟨⟨y - 1, by omega⟩, ?_, by dsimp only; omega⟩
    have : y - 1 + 1 = y := by omega
    rwa [this]

private lemma toNatSet_subset_initialN {n : ℕ} (S : Finset (Fin n)) :
    toNatSet S ⊆ Audit.A4123.initialN n := by
  intro y hy
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
  simp only [Audit.A4123.initialN, Finset.mem_Icc]
  omega

private lemma toNatSet_card {n : ℕ} (S : Finset (Fin n)) :
    (toNatSet S).card = S.card :=
  Finset.card_image_of_injective S succ_val_inj

private lemma toNatSet_inter {n : ℕ} (A B : Finset (Fin n)) :
    toNatSet (A ∩ B) = toNatSet A ∩ toNatSet B :=
  Finset.image_inter _ _ succ_val_inj

private lemma toNatSet_mem_layer {n k : ℕ} (S : Finset (Fin n)) :
    toNatSet S ∈ Audit.A4123.layer (Audit.A4123.initialN n) k ↔
      S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
  simp only [Audit.A4123.layer, Finset.mem_powersetCard, toNatSet_card, Finset.subset_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨toNatSet_subset_initialN S, h⟩⟩

private lemma qForbid5_le_choose {n m l q : ℕ} (hm : m ≤ n) (hq : q ≤ l + 1) :
    Audit.A4123.qForbid5 n m l q ≤ Nat.choose n l := by
  unfold Audit.A4123.qForbid5
  have hvand : Nat.choose n l = ∑ i ∈ Finset.range (l + 1), Nat.choose m i * Nat.choose (n - m) (l - i) := by
    have h := Nat.add_choose_eq m (n - m) l
    rw [Nat.add_sub_of_le hm] at h
    rw [h]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose m i * Nat.choose (n - m) j) l
  rw [hvand]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hq)

private lemma toNatFam_card {n : ℕ} (F : Finset (Finset (Fin n))) :
    (F.image toNatSet).card = F.card :=
  Finset.card_image_of_injective F toNatSet_inj

private lemma toFinFam_card {n k : ℕ} {F : Finset (Finset ℕ)} (hF : Audit.A4123.uniformFam n k F) :
    (F.image (toFinSet n)).card = F.card := by
  apply Finset.card_image_of_injOn
  intro A hA B hB hAB
  have hAs : A ⊆ Audit.A4123.initialN n := (Finset.mem_powersetCard.mp (hF hA)).1
  have hBs : B ⊆ Audit.A4123.initialN n := (Finset.mem_powersetCard.mp (hF hB)).1
  rw [← toNatSet_toFinSet hAs, ← toNatSet_toFinSet hBs, hAB]

theorem solution : Audit.A4123.claim_18 ↔ Audit.A4123s18.claim_1 := by
  constructor
  · intro h n t q ht hq k hk_anti hq_lt hsum A hA_sub hA_ne hA_cross
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 2 := ⟨t - 2, by omega⟩
    have hk_anti' : Antitone k := fun i j hij => hk_anti i j hij
    have hq_lt' : q < Audit.A4123.low5 k := by
      unfold Audit.A4123.low5
      convert hq_lt using 2
      ext
      simp
    have hsum' : k 0 + k 1 < n + q := by
      have h0 : k 0 = k ⟨0, by omega⟩ := rfl
      have h1 : k 1 = k ⟨1, by omega⟩ := rfl
      have hkt : q < k ⟨t' + 2 - 1, by omega⟩ := hq_lt
      have hle : k ⟨t' + 2 - 1, by omega⟩ ≤ k ⟨1, by omega⟩ :=
        hk_anti ⟨1, by omega⟩ ⟨t' + 2 - 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
      omega
    let AN : Fin (t' + 2) → Finset (Finset ℕ) := fun i => (A i).image toNatSet
    have hmulti : Audit.A4123.qMulti5 n q k AN := by
      refine ⟨?_, ?_, ?_⟩
      · intro i X hX
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hX
        exact (toNatSet_mem_layer S).mpr (hA_sub i hS)
      · intro i
        exact (hA_ne i).image toNatSet
      · intro i j hij X hX Y hY
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hX
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hY
        rw [← toNatSet_inter, toNatSet_card]
        exact hA_cross i j hij S hS T hT
    have hres := h n t' q k hk_anti' (by omega) hq_lt' hsum' AN hmulti
    have hcard_eq : (∑ i : Fin (t' + 2), (AN i).card) = ∑ i : Fin (t' + 2), (A i).card := by
      apply Finset.sum_congr rfl
      intro i _
      exact toNatFam_card (A i)
    rw [hcard_eq] at hres
    have hkt_le_k0 : Audit.A4123.low5 k ≤ k 0 := hk_anti' (Fin.zero_le _)
    have hkt_le_n : Audit.A4123.low5 k ≤ n := by
      have h1 : Audit.A4123.low5 k ≤ k 1 := hk_anti' (by simp [Fin.le_def])
      omega
    have hforb_le : Audit.A4123.qForbid5 n (Audit.A4123.low5 k) (k 0) q ≤ Nat.choose n (k 0) :=
      qForbid5_le_choose hkt_le_n (by omega)
    have hfirst_cast : (Audit.A4123.qFirst5 n q k : ℤ) =
        (Nat.choose n (k ⟨0, by omega⟩) : ℤ) -
          (∑ r ∈ Finset.range q, ((Nat.choose (k ⟨t' + 2 - 1, by omega⟩) r *
            Nat.choose (n - k ⟨t' + 2 - 1, by omega⟩) (k ⟨0, by omega⟩ - r) : ℕ) : ℤ)) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin (t' + 2) => 0 < i.val),
            ((Nat.choose (n - k ⟨t' + 2 - 1, by omega⟩) (k i - k ⟨t' + 2 - 1, by omega⟩) : ℕ) : ℤ)) := by
      have hlast : Fin.last (t' + 1) = (⟨t' + 2 - 1, by omega⟩ : Fin (t' + 2)) := by
        ext; simp
      have hzero : (0 : Fin (t' + 2)) = ⟨0, by omega⟩ := rfl
      have herase : Finset.univ.erase (0 : Fin (t' + 2)) =
          Finset.univ.filter (fun i : Fin (t' + 2) => 0 < i.val) := by
        ext i
        simp [Fin.pos_iff_ne_zero]
      rw [Audit.A4123.qFirst5, Nat.cast_add, Nat.cast_sub hforb_le, Audit.A4123.qForbid5,
        Audit.A4123.low5, herase, hlast, hzero, Nat.cast_sum, Nat.cast_sum]
    have hstars_cast : (Audit.A4123.qStars5 n q k : ℤ) =
        ∑ i : Fin (t' + 2), ((Nat.choose (n - q) (k i - q) : ℕ) : ℤ) := by
      unfold Audit.A4123.qStars5
      push_cast
      rfl
    have hresZ : ((∑ i : Fin (t' + 2), (A i).card : ℕ) : ℤ) ≤
        max (Audit.A4123.qFirst5 n q k : ℤ) (Audit.A4123.qStars5 n q k : ℤ) := by
      exact_mod_cast hres
    rw [hfirst_cast, hstars_cast] at hresZ
    simpa [Nat.cast_sum] using hresZ
  · intro h n t' q k hk_anti hq hq_lt hsum A hmulti
    obtain ⟨hA_uni, hA_ne, hA_cross⟩ := hmulti
    let AF : Fin (t' + 2) → Finset (Finset (Fin n)) := fun i => (A i).image (toFinSet n)
    have hkt_eq : k ⟨t' + 2 - 1, by omega⟩ = Audit.A4123.low5 k := rfl
    have hk0_eq : k ⟨0, by omega⟩ = k 0 := rfl
    have hk1_eq : k ⟨1, by omega⟩ = k 1 := rfl
    have hq_lt' : q < k ⟨t' + 2 - 1, by omega⟩ := by rwa [hkt_eq]
    have hsum' : k ⟨0, by omega⟩ + k ⟨1, by omega⟩ - q < n := by
      have hle : Audit.A4123.low5 k ≤ k 1 := hk_anti (by simp [Fin.le_def])
      omega
    have hAF_sub : ∀ i : Fin (t' + 2), AF i ⊆ Finset.powersetCard (k i) (Finset.univ : Finset (Fin n)) := by
      intro i S hS
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hS
      have hXl := hA_uni i hX
      have hXs : X ⊆ Audit.A4123.initialN n := (Finset.mem_powersetCard.mp hXl).1
      exact (toNatSet_mem_layer _).mp (by rwa [toNatSet_toFinSet hXs])
    have hAF_ne : ∀ i : Fin (t' + 2), (AF i).Nonempty :=
      fun i => (hA_ne i).image (toFinSet n)
    have hAF_cross : ∀ i j : Fin (t' + 2), i ≠ j → ∀ X ∈ AF i, ∀ Y ∈ AF j, q ≤ (X ∩ Y).card := by
      intro i j hij S hS T hT
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hT
      have hXs : X ⊆ Audit.A4123.initialN n := (Finset.mem_powersetCard.mp (hA_uni i hX)).1
      have hYs : Y ⊆ Audit.A4123.initialN n := (Finset.mem_powersetCard.mp (hA_uni j hY)).1
      rw [← toNatSet_card, toNatSet_inter, toNatSet_toFinSet hXs, toNatSet_toFinSet hYs]
      exact hA_cross i j hij X hX Y hY
    have hresZ := h n (t' + 2) q (by omega) (by omega) k (fun i j hij => hk_anti hij)
      hq_lt' hsum' AF hAF_sub hAF_ne hAF_cross
    have hcard_eq : ∀ i : Fin (t' + 2), (AF i).card = (A i).card :=
      fun i => toFinFam_card (hA_uni i)
    have hkt_le_k0 : Audit.A4123.low5 k ≤ k 0 := hk_anti (Fin.zero_le _)
    have hkt_le_n : Audit.A4123.low5 k ≤ n := by
      have h1 : Audit.A4123.low5 k ≤ k 1 := hk_anti (by simp [Fin.le_def])
      omega
    have hforb_le : Audit.A4123.qForbid5 n (Audit.A4123.low5 k) (k 0) q ≤ Nat.choose n (k 0) :=
      qForbid5_le_choose hkt_le_n (by omega)
    have hfirst_cast : (Audit.A4123.qFirst5 n q k : ℤ) =
        (Nat.choose n (k ⟨0, by omega⟩) : ℤ) -
          (∑ r ∈ Finset.range q, ((Nat.choose (k ⟨t' + 2 - 1, by omega⟩) r *
            Nat.choose (n - k ⟨t' + 2 - 1, by omega⟩) (k ⟨0, by omega⟩ - r) : ℕ) : ℤ)) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin (t' + 2) => 0 < i.val),
            ((Nat.choose (n - k ⟨t' + 2 - 1, by omega⟩) (k i - k ⟨t' + 2 - 1, by omega⟩) : ℕ) : ℤ)) := by
      have hlast : Fin.last (t' + 1) = (⟨t' + 2 - 1, by omega⟩ : Fin (t' + 2)) := by
        ext; simp
      have hzero : (0 : Fin (t' + 2)) = ⟨0, by omega⟩ := rfl
      have herase : Finset.univ.erase (0 : Fin (t' + 2)) =
          Finset.univ.filter (fun i : Fin (t' + 2) => 0 < i.val) := by
        ext i
        simp [Fin.pos_iff_ne_zero]
      rw [Audit.A4123.qFirst5, Nat.cast_add, Nat.cast_sub hforb_le, Audit.A4123.qForbid5,
        Audit.A4123.low5, herase, hlast, hzero, Nat.cast_sum, Nat.cast_sum]
    have hstars_cast : (Audit.A4123.qStars5 n q k : ℤ) =
        ∑ i : Fin (t' + 2), ((Nat.choose (n - q) (k i - q) : ℕ) : ℤ) := by
      unfold Audit.A4123.qStars5
      push_cast
      rfl
    have hsum_cast : (∑ i : Fin (t' + 2), ((AF i).card : ℤ)) = ((∑ i : Fin (t' + 2), (A i).card : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hcard_eq i]
    dsimp only at hresZ
    rw [hsum_cast, ← hfirst_cast, ← hstars_cast] at hresZ
    exact_mod_cast hresZ

end Sub.S6337
