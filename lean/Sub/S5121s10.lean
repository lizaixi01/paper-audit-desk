import Mathlib
import Audit.A5121
import Audit.A5121s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5121s10

-- Revalidation of the structural proof in Sub.S8231 originally submitted by manganese-ds.
open scoped Classical

private lemma units_castLE {n k : ℕ} (hk : k ≤ n) :
    Audit.A5121.units (Fin.castLEEmb hk) = Finset.univ.filter (fun i : Fin n => i.val < k) := by
  ext i
  simp only [Audit.A5121.units, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_filter, Fin.castLEEmb_apply]
  constructor
  · rintro ⟨j, rfl⟩; exact j.isLt
  · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩

private lemma unit_card {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  rw [← units_castLE hk, Audit.A5121.units, Finset.card_image_of_injective _ (Fin.castLEEmb hk).injective,
    Finset.card_univ, Fintype.card_fin]

private lemma reindex_perm {n k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = n) (hk : k ≤ n) (B : Fin k ↪ ι) :
    ∃ e : Fin n ≃ ι, ∀ j : Fin k, e (Fin.castLE hk j) = B j := by
  let I : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < k)
  have hI : I.card = k := unit_card hk
  have hU : (Audit.A5121.units B).card = k := by
    rw [Audit.A5121.units, Finset.card_image_of_injective _ B.injective, Finset.card_univ, Fintype.card_fin]
  have hc : Fintype.card ↥(Iᶜ) = Fintype.card ↥((Audit.A5121.units B)ᶜ) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_compl,
      Fintype.card_fin, hcard, hI, hU]
  let g : ↥(Iᶜ) ≃ ↥((Audit.A5121.units B)ᶜ) := Fintype.equivOfCardEq hc
  let f : Fin n → ι := fun i =>
    if hi : i.val < k then B ⟨i.val, hi⟩
    else (g ⟨i, Finset.mem_compl.mpr (fun hm => hi (Finset.mem_filter.mp hm).2)⟩).val
  have hfinj : Function.Injective f := by
    intro a b hab
    by_cases ha : a.val < k <;> by_cases hb : b.val < k
    · simp only [f, dite_eq_left ha, dite_eq_left hb] at hab
      exact Fin.ext (congrArg (fun x : Fin k => x.val) (B.injective hab))
    · simp only [f, dite_eq_left ha, dite_eq_right hb] at hab
      exfalso
      have hmem : B ⟨a.val, ha⟩ ∈ Audit.A5121.units B := Audit.A5121.unit_mem B ⟨a.val, ha⟩
      rw [hab] at hmem
      exact (Finset.mem_compl.mp (g _).property) hmem
    · simp only [f, dite_eq_right ha, dite_eq_left hb] at hab
      exfalso
      have hmem : B ⟨b.val, hb⟩ ∈ Audit.A5121.units B := Audit.A5121.unit_mem B ⟨b.val, hb⟩
      rw [← hab] at hmem
      exact (Finset.mem_compl.mp (g _).property) hmem
    · simp only [f, dite_eq_right ha, dite_eq_right hb] at hab
      have hsub : g ⟨a, Finset.mem_compl.mpr (fun hm => ha (Finset.mem_filter.mp hm).2)⟩ =
          g ⟨b, Finset.mem_compl.mpr (fun hm => hb (Finset.mem_filter.mp hm).2)⟩ := Subtype.ext hab
      exact congrArg Subtype.val (g.injective hsub)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [hcard]⟩
  refine ⟨Equiv.ofBijective f hbij, fun j => ?_⟩
  change f (Fin.castLE hk j) = B j
  simp [f, j.isLt]

private lemma nz_eq_vecSupp {F : Type} [Field F] [DecidableEq F] {k : ℕ} (v : Fin k → F) :
    Audit.A5121.nz v = Audit.A5121s10.vecSupp v := by
  ext j
  simp only [Audit.A5121.nz, Audit.A5121s10.vecSupp, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma card_nz_eq_hw {F : Type} [Field F] [DecidableEq F] {k : ℕ} (v : Fin k → F) :
    (Audit.A5121.nz v).card = Audit.A5121s10.hammingWeight v := by
  rw [Audit.A5121s10.hammingWeight, nz_eq_vecSupp]

private lemma codeWeight_comp {F : Type} [Field F] [DecidableEq F] {n k : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : Fin n ≃ ι) (C : ι → Fin k → F) (x : Fin k → F) :
    Audit.A5121s10.codeWeight (C ∘ e) x = (Audit.A5121.nz (Audit.A5121.enc C x)).card := by
  unfold Audit.A5121s10.codeWeight Audit.A5121.nz
  refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro a _ b _ h; exact e.injective h
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa [Audit.A5121s10.encode, Audit.A5121.enc, dotProduct] using hj

private lemma hasLoc_comp_iff {F : Type} [Field F] {n k : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : Fin n ≃ ι) (C : ι → Fin k → F) (i : Fin n) (r : ℕ) :
    Audit.A5121s10.HasLocalityAtMost (C ∘ e) i r ↔ Audit.A5121.recover C (e i) r := by
  constructor
  · rintro ⟨R, hiR, hcard, lam, hlam⟩
    refine ⟨R.image e, ?_, Finset.card_image_le.trans hcard, ?_⟩
    · intro hm
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm
      exact hiR (e.injective heq ▸ hj)
    · rw [Audit.A5121.mem_comb]
      refine ⟨fun u => lam (e.symm u), ?_⟩
      rw [Finset.sum_image (fun a _ b _ h => e.injective h)]
      simpa [Function.comp] using hlam.symm
  · rintro ⟨R, hiR, hcard, hmem⟩
    obtain ⟨lam, hlam⟩ := (Audit.A5121.mem_comb C).mp hmem
    let R' : Finset (Fin n) := Finset.univ.filter (fun j => e j ∈ R)
    have hImg : R'.image e = R := by
      ext u
      simp only [R', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hu; exact ⟨e.symm u, by simpa using hu, e.apply_symm_apply u⟩
    refine ⟨R', ?_, ?_, fun j => lam (e j), ?_⟩
    · simp [R', hiR]
    · have hc : R'.card = R.card := by rw [← hImg, Finset.card_image_of_injective _ e.injective]
      omega
    · have hh := hlam.symm
      rw [← hImg, Finset.sum_image (fun a _ b _ h => e.injective h)] at hh
      exact hh

private lemma expand_sys {F : Type} [Field F] {k : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : ι → Fin k → F) (B : Fin k ↪ ι) (hsys : Audit.A5121.systematic C B) (x : Fin k → F) :
    x = ∑ j : Fin k, x j • C (B j) := by
  ext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc x t = ∑ j : Fin k, x j * (Pi.single j 1 : Fin k → F) t := by simp [Pi.single_apply]
    _ = ∑ j : Fin k, x j * C (B j) t := Finset.sum_congr rfl fun j _ => by rw [hsys j]

private lemma rk_univ_of_sys {F : Type} [Field F] {k : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : ι → Fin k → F) (B : Fin k ↪ ι) (hsys : Audit.A5121.systematic C B) :
    Audit.A5121.rk C Finset.univ = k := by
  apply (Audit.A5121.rk_full C Finset.univ).mpr
  rw [eq_top_iff]
  intro x _
  rw [expand_sys C B hsys x]
  exact (Audit.A5121.space C Finset.univ).sum_mem fun j _ =>
    (Audit.A5121.space C Finset.univ).smul_mem _ (Audit.A5121.mem_space C (Finset.mem_univ _))

private lemma d_pos_of_sys {F : Type} [Field F] [DecidableEq F] {k d : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : ι → Fin k → F) (B : Fin k ↪ ι) (hsys : Audit.A5121.systematic C B)
    (hex : ∃ x : Fin k → F, x ≠ 0 ∧ (Audit.A5121.nz (Audit.A5121.enc C x)).card = d) :
    0 < d := by
  obtain ⟨x, hx, hcard⟩ := hex
  have ⟨j, hj⟩ : ∃ j : Fin k, x j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  have hmem : B j ∈ Audit.A5121.nz (Audit.A5121.enc C x) := by
    rw [Audit.A5121.mem_nz, Audit.A5121.enc, hsys j, single_dotProduct, one_mul]
    exact hj
  rw [← hcard]
  exact Finset.card_pos.mpr ⟨B j, hmem⟩

private lemma greedy_info_step {F : Type} [Field F] {k r : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : ι → Fin k → F) (B : Fin k ↪ ι) (hs : Audit.A5121.systematicInfo C B r) :
    ∀ m : ℕ, ∀ S : Finset ι, k - Audit.A5121.rk C S ≤ m →
      ∃ (T : Finset ι) (ℓ : ℕ), S ⊆ T ∧ Audit.A5121.rk C T = k ∧
        k ≤ Audit.A5121.rk C S + ℓ * r ∧
        k + ℓ + S.card ≤ Audit.A5121.rk C S + T.card := by
  intro m
  induction m with
  | zero =>
    intro S hm
    have hle := Audit.A5121.rk_le C S
    exact ⟨S, 0, Finset.Subset.rfl, by omega, by omega, by omega⟩
  | succ m ih =>
    intro S hm
    by_cases hfull : Audit.A5121.rk C S = k
    · exact ⟨S, 0, Finset.Subset.rfl, hfull, by omega, by omega⟩
    · have hexj : ∃ j : Fin k, C (B j) ∉ Audit.A5121.space C S := by
        by_contra hall
        push Not at hall
        have htop : Audit.A5121.space C S = ⊤ := by
          rw [eq_top_iff]
          intro x _
          rw [expand_sys C B hs.1 x]
          exact (Audit.A5121.space C S).sum_mem fun j _ =>
            (Audit.A5121.space C S).smul_mem _ (hall j)
        exact hfull ((Audit.A5121.rk_full C S).mpr htop)
      obtain ⟨j, hj⟩ := hexj
      obtain ⟨R, hBjR, hRcard, hmemR⟩ := hs.2 j
      let S' : Finset ι := insert (B j) (S ∪ R)
      have hBjS : B j ∉ S := fun h => hj (Audit.A5121.mem_space C h)
      have hBjSR : B j ∉ S ∪ R := by simp [hBjS, hBjR]
      have hSS' : S ⊆ S' := Finset.subset_union_left.trans (Finset.subset_insert _ _)
      have hcardS' : S'.card = (S ∪ R).card + 1 := Finset.card_insert_of_notMem hBjSR
      have hspaceEq : Audit.A5121.space C S' = Audit.A5121.space C (S ∪ R) := by
        apply le_antisymm
        · rw [Audit.A5121.space_le]
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact Audit.A5121.space_mono C Finset.subset_union_right hmemR
          · exact Audit.A5121.mem_space C hu'
        · exact Audit.A5121.space_mono C (Finset.subset_insert _ _)
      have hrkEq : Audit.A5121.rk C S' = Audit.A5121.rk C (S ∪ R) := by
        unfold Audit.A5121.rk; rw [hspaceEq]
      have hgrowth := Audit.A5121.rk_growth C (S := S) (T := S ∪ R) Finset.subset_union_left
      have hstep : Audit.A5121.rk C S' + S.card + 1 ≤ Audit.A5121.rk C S + S'.card := by omega
      have hsub := (Audit.A5121.rk_subadd C S R).trans
        (Nat.add_le_add_left ((Audit.A5121.rk_card C R).trans hRcard) _)
      have hrkUp : Audit.A5121.rk C S' ≤ Audit.A5121.rk C S + r := by omega
      have hrkInc : Audit.A5121.rk C S < Audit.A5121.rk C S' := by
        apply Submodule.finrank_lt_finrank_of_lt
        apply lt_of_le_of_ne (Audit.A5121.space_mono C hSS')
        intro he
        exact hj (he.symm ▸ Audit.A5121.mem_space C (Finset.mem_insert_self _ _))
      obtain ⟨T, ℓ', hS'T, hTfull, hℓ1, hℓ2⟩ := ih S' (by omega)
      refine ⟨T, ℓ' + 1, hSS'.trans hS'T, hTfull, ?_, ?_⟩
      · calc k ≤ Audit.A5121.rk C S' + ℓ' * r := hℓ1
          _ ≤ Audit.A5121.rk C S + r + ℓ' * r := Nat.add_le_add_right hrkUp _
          _ = Audit.A5121.rk C S + (ℓ' + 1) * r := by ring
      · omega

private lemma two_le_d_of_sys_info {F : Type} [Field F] {k r d : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : ι → Fin k → F) (B : Fin k ↪ ι) (hs : Audit.A5121.systematicInfo C B r)
    (hr : 0 < r) (hdvd : r ∣ k) (hn : Fintype.card ι + 2 = k + k / r + d) : 2 ≤ d := by
  obtain ⟨T, ℓ, _, _, h1, h2⟩ := greedy_info_step C B hs k ∅ (by omega)
  rw [Audit.A5121.rk_empty, zero_add] at h1
  rw [Audit.A5121.rk_empty, Finset.card_empty, zero_add, add_zero] at h2
  have hTle : T.card ≤ Fintype.card ι := Finset.card_le_univ T
  have hmul : k / r * r ≤ ℓ * r := by rw [Nat.div_mul_cancel hdvd]; exact h1
  have hdivle : k / r ≤ ℓ := Nat.le_of_mul_le_mul_right hmul hr
  omega

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5121.claim_10 ↔ Audit.A5121s10.claim_1 := by
  constructor
  · intro h F _ _ _ n k r d hd hrk hdvd hn hk c hsys hdist hexact hloc
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · simp at hdvd; subst hdvd; exact (lt_irrefl 0 hrk).elim
      · exact hpos
    have hsys' : Audit.A5121.systematic c (Fin.castLEEmb hk) := hsys
    have hex' : ∃ x : Fin k → F, x ≠ 0 ∧ (Audit.A5121.nz (Audit.A5121.enc c x)).card = d := by
      obtain ⟨x, hx, hw⟩ := hexact
      refine ⟨x, hx, ?_⟩
      rw [← codeWeight_comp (Equiv.refl (Fin n)) c x]; exact hw
    have hdpos : 0 < d := d_pos_of_sys c (Fin.castLEEmb hk) hsys' hex'
    have hdist' : Audit.A5121.distAtLeast c d := fun x hx => by
      rw [← codeWeight_comp (Equiv.refl (Fin n)) c x]; exact hdist x hx
    have hcode : Audit.A5121.isCode c d :=
      ⟨by omega, hdpos, rk_univ_of_sys c (Fin.castLEEmb hk) hsys', hdist'⟩
    have hsmall : Audit.A5121.smallParams k r d (Fintype.card (Fin n)) :=
      ⟨⟨hr, hdvd, hrk, by simpa using hn⟩, hd⟩
    have hinfo : Audit.A5121.systematicInfo c (Fin.castLEEmb hk) r :=
      ⟨hsys', fun j => (hasLoc_comp_iff (Equiv.refl (Fin n)) c (Fin.castLE hk j) r).mp (hloc j)⟩
    have ⟨_, C', C'', hpart, hLcard, hHcard, hLwt, hLdisj, hLunion, hHwt⟩ :=
      h F (Fin n) k c d r hcode ⟨hdist', hex'⟩ hsmall (Fin.castLEEmb hk) hinfo
    refine ⟨C', C'', ?_⟩
    dsimp only
    rw [← units_castLE hk]
    refine ⟨hpart.1, hpart.2.1, hpart.2.2.1, hpart.2.2.2, hsys, hLcard, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; rw [← card_nz_eq_hw]; exact hLwt i hi
    · intro i₁ h₁ i₂ h₂ hne; rw [← nz_eq_vecSupp, ← nz_eq_vecSupp]; exact hLdisj h₁ h₂ hne
    · simp_rw [← nz_eq_vecSupp]; exact hLunion
    · omega
    · intro i hi; rw [← card_nz_eq_hw]; exact hHwt i hi
  · intro h K _ _ ι _ _ k C d r hc hex hp B hs
    have hk : k ≤ Fintype.card ι := by simpa using Fintype.card_le_of_injective B B.injective
    obtain ⟨e, he⟩ := reindex_perm rfl hk B
    let c : Fin (Fintype.card ι) → Fin k → K := C ∘ e
    have hsys : ∀ j : Fin k, c (Fin.castLE hk j) = Pi.single j 1 := fun j => by
      change C (e (Fin.castLE hk j)) = Pi.single j 1
      rw [he j]; exact hs.1 j
    have hdist : ∀ x : Fin k → K, x ≠ 0 → d ≤ Audit.A5121s10.codeWeight c x := fun x hx => by
      rw [codeWeight_comp e C x]; exact hc.2.2.2 x hx
    have hexact : ∃ x : Fin k → K, x ≠ 0 ∧ Audit.A5121s10.codeWeight c x = d := by
      obtain ⟨x, hx, hw⟩ := hex.2
      exact ⟨x, hx, by rw [codeWeight_comp e C x]; exact hw⟩
    have hloc : ∀ j : Fin k, Audit.A5121s10.HasLocalityAtMost c (Fin.castLE hk j) r := fun j =>
      (hasLoc_comp_iff e C (Fin.castLE hk j) r).mpr (by rw [he j]; exact hs.2 j)
    have h2d : 2 ≤ d := two_le_d_of_sys_info C B hs hp.1.1 hp.1.2.1 hp.1.2.2.2
    obtain ⟨C', C'', hDI1, hDI2, hD12, hU, _, hC'card, hC'wt, hC'disj, hC'union, hC''card, hC''wt⟩ :=
      h K (Fintype.card ι) k r d hp.2 hp.1.2.2.1 hp.1.2.1 hp.1.2.2.2 hk c hsys hdist hexact hloc
    let L : Finset ι := C'.image e
    let H : Finset ι := C''.image e
    let I : Finset (Fin (Fintype.card ι)) := Finset.univ.filter (fun i => i.val < k)
    have hIimg : I.image e = Audit.A5121.units B := by
      dsimp only [I]
      rw [← units_castLE hk, Audit.A5121.units, Audit.A5121.units, Finset.image_image]
      exact Finset.image_congr fun j _ => he j
    refine ⟨hs.1, L, H, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← hIimg, Finset.disjoint_left]
        intro u huI huL
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp huI
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp huL
        exact Finset.disjoint_left.mp hDI1 ha (e.injective hba ▸ hb)
      · rw [← hIimg, Finset.disjoint_left]
        intro u huI huH
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp huI
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp huH
        exact Finset.disjoint_left.mp hDI2 ha (e.injective hba ▸ hb)
      · rw [Finset.disjoint_left]
        intro u huL huH
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp huL
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp huH
        exact Finset.disjoint_left.mp hD12 ha (e.injective hba ▸ hb)
      · rw [← hIimg, ← Finset.image_union, ← Finset.image_union, hU]
        exact Finset.eq_univ_of_forall fun u => Finset.mem_image.mpr ⟨e.symm u, Finset.mem_univ _, e.apply_symm_apply u⟩
    · rw [Finset.card_image_of_injective _ e.injective, hC'card]
    · rw [Finset.card_image_of_injective _ e.injective, hC''card]; omega
    · intro u hu
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      rw [card_nz_eq_hw]; exact hC'wt a ha
    · intro u₁ h₁ u₂ h₂ hne
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp h₂
      dsimp only [Function.onFun]
      rw [nz_eq_vecSupp, nz_eq_vecSupp]
      exact hC'disj a₁ ha₁ a₂ ha₂ (fun h => hne (congrArg e h))
    · dsimp only [L]
      rw [show (Finset.image e C').biUnion (fun i => Audit.A5121.nz (C i)) = C'.biUnion (fun i => Audit.A5121.nz (C (e i))) by ext t; simp]
      simp_rw [nz_eq_vecSupp]
      exact hC'union
    · intro u hu
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      rw [card_nz_eq_hw]; exact hC''wt a ha

end Sub.S5121s10
