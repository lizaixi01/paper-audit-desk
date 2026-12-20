import Mathlib
import Audit.A7259

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8539

open Audit.A7259
open scoped BigOperators

noncomputable def edgeMonW51 {n : ℕ} (p : Fin n × Fin n) : Fin n →₀ ℕ :=
  Finsupp.single p.1 1 + Finsupp.single p.2 1

lemma mem_powGensW51 {n s : ℕ} {G : SimpleGraph (Fin n)} {m : Fin n →₀ ℕ} :
    m ∈ powGens G s ↔ ∃ f : Fin s → ↥(edgePairs G),
      (∑ i : Fin s, edgeMonW51 (f i).1) = m := by
  simp [powGens, edgeMonW51]

lemma mem_edgePairsW51 {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n × Fin n} :
    p ∈ edgePairs G ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 := by
  simp [edgePairs]

lemma monDeg_eq_sumW51 {n : ℕ} (m : Fin n →₀ ℕ) : monDeg m = ∑ v : Fin n, m v := by
  simp [monDeg, Finsupp.sum_fintype]

lemma monDeg_edgeMonW51 {n : ℕ} {p : Fin n × Fin n} (h : p.1 ≠ p.2) :
    monDeg (edgeMonW51 p) = 2 := by
  rw [monDeg_eq_sumW51]
  simp [edgeMonW51, Finsupp.add_apply, Finsupp.single_apply, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, h, Ne.symm h]

lemma monDeg_powGensW51 {n s : ℕ} {G : SimpleGraph (Fin n)} {m : Fin n →₀ ℕ}
    (hm : m ∈ powGens G s) : monDeg m = 2 * s := by
  obtain ⟨f, rfl⟩ := mem_powGensW51.mp hm
  rw [monDeg_eq_sumW51]
  simp only [Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  have h1 : ∀ i : Fin s, (∑ v : Fin n, edgeMonW51 (f i).1 v) = 2 := by
    intro i
    have hp := mem_edgePairsW51.mp (f i).2
    have := monDeg_edgeMonW51 (p := (f i).1) (ne_of_lt hp.1)
    rwa [monDeg_eq_sumW51] at this
  rw [Finset.sum_congr rfl (fun i _ => h1 i)]
  simp [Finset.sum_const, Finset.card_univ, mul_comm]

lemma edgeMon_apply_selfW51 {n : ℕ} (p : Fin n × Fin n) :
    1 ≤ edgeMonW51 p p.1 ∧ 1 ≤ edgeMonW51 p p.2 := by
  constructor <;> simp [edgeMonW51, Finsupp.add_apply, Finsupp.single_apply]

lemma edgeMon_apply_eq_zeroW51 {n : ℕ} {p : Fin n × Fin n} {v : Fin n}
    (h1 : v ≠ p.1) (h2 : v ≠ p.2) : edgeMonW51 p v = 0 := by
  simp [edgeMonW51, Finsupp.add_apply, Finsupp.single_apply, h1, h2]

lemma pow_apply_geW51 {n s : ℕ} {G : SimpleGraph (Fin n)} {f : Fin s → ↥(edgePairs G)}
    (k : Fin s) (v : Fin n) :
    edgeMonW51 (f k).1 v ≤ (∑ i : Fin s, edgeMonW51 (f i).1) v := by
  rw [Finsupp.finsetSum_apply]
  exact Finset.single_le_sum (f := fun i => edgeMonW51 (f i).1 v) (fun i _ => Nat.zero_le _) (Finset.mem_univ k)

lemma powGens_subsetW51 {n s : ℕ} {H G : SimpleGraph (Fin n)}
    (hsub : edgePairs H ⊆ edgePairs G) : powGens H s ⊆ powGens G s := by
  intro m hm
  obtain ⟨f, rfl⟩ := mem_powGensW51.mp hm
  apply mem_powGensW51.mpr
  exact ⟨fun i => ⟨(f i).1, hsub (f i).2⟩, rfl⟩

lemma pow_apply_eq_zero_outsideW51 {n s : ℕ} {H G : SimpleGraph (Fin n)}
    {W : Finset (Fin n)}
    (hind : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ u ∈ W ∧ v ∈ W)
    {m : Fin n →₀ ℕ} (hm : m ∈ powGens H s) {v : Fin n} (hv : v ∉ W) :
    m v = 0 := by
  obtain ⟨f, rfl⟩ := mem_powGensW51.mp hm
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hp := mem_edgePairsW51.mp (f i).2
  have hW := (hind (f i).1.1 (f i).1.2).mp hp.2
  apply edgeMon_apply_eq_zeroW51
  · intro h; apply hv; rw [h]; exact hW.2.1
  · intro h; apply hv; rw [h]; exact hW.2.2

lemma lcm_apply_eq_zero_outsideW51 {n s : ℕ} {H G : SimpleGraph (Fin n)}
    {W : Finset (Fin n)}
    (hind : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ u ∈ W ∧ v ∈ W)
    {alpha : Fin n →₀ ℕ} (halpha : alpha ∈ lcmImage (powGens H s))
    {v : Fin n} (hv : v ∉ W) : alpha v = 0 := by
  obtain ⟨T, hT, rfl⟩ := by
    simpa [lcmImage] using halpha
  have hTsub : T ⊆ powGens H s := hT
  have hle : monLcm T ≤ (monLcm T).erase v := by
    rw [monLcm, Finset.sup_le_iff]
    intro m hm
    intro a
    by_cases ha : a = v
    · subst ha
      simp [pow_apply_eq_zero_outsideW51 hind (hTsub hm) hv]
    · have h1 : m ≤ monLcm T := Finset.le_sup (f := id) hm
      have h2 := h1 a
      show m a ≤ ((monLcm T).erase v) a
      rw [Finsupp.erase_apply, if_neg ha]
      exact h2
  have := hle v
  simpa using this

lemma mem_powGens_of_le_lcmW51 {n s : ℕ} {H G : SimpleGraph (Fin n)}
    {W : Finset (Fin n)}
    (hind : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ u ∈ W ∧ v ∈ W)
    {alpha m : Fin n →₀ ℕ} (halpha : alpha ∈ lcmImage (powGens H s))
    (hmG : m ∈ powGens G s) (hmle : m ≤ alpha) : m ∈ powGens H s := by
  obtain ⟨f, hf⟩ := mem_powGensW51.mp hmG
  have hW : ∀ i : Fin s, (f i).1.1 ∈ W ∧ (f i).1.2 ∈ W := by
    intro i
    have hp := mem_edgePairsW51.mp (f i).2
    have hge := pow_apply_geW51 (f := f) i
    constructor
    · by_contra hv
      have h0 := lcm_apply_eq_zero_outsideW51 hind halpha hv
      have h1 : 1 ≤ m (f i).1.1 := by
        rw [← hf]
        exact le_trans (edgeMon_apply_selfW51 (f i).1).1 (hge (f i).1.1)
      have h2 := hmle (f i).1.1
      omega
    · by_contra hv
      have h0 := lcm_apply_eq_zero_outsideW51 hind halpha hv
      have h1 : 1 ≤ m (f i).1.2 := by
        rw [← hf]
        exact le_trans (edgeMon_apply_selfW51 (f i).1).2 (hge (f i).1.2)
      have h2 := hmle (f i).1.2
      omega
  apply mem_powGensW51.mpr
  refine ⟨fun i => ⟨(f i).1, ?_⟩, hf⟩
  rw [mem_edgePairsW51]
  have hp := mem_edgePairsW51.mp (f i).2
  exact ⟨hp.1, (hind _ _).mpr ⟨hp.2, (hW i).1, (hW i).2⟩⟩

lemma chainIdx_eqW51 {n s : ℕ} {H G : SimpleGraph (Fin n)}
    {W : Finset (Fin n)}
    (hind : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ u ∈ W ∧ v ∈ W)
    {alpha : Fin n →₀ ℕ} (halpha : alpha ∈ lcmImage (powGens H s)) (i : ℕ) :
    chainIdx (powGens G s) i alpha = chainIdx (powGens H s) i alpha := by
  have hedge : edgePairs H ⊆ edgePairs G := by
    intro p hp
    rw [mem_edgePairsW51] at hp ⊢
    exact ⟨hp.1, ((hind p.1 p.2).mp hp.2).1⟩
  have hpow := powGens_subsetW51 (s := s) hedge
  ext S
  simp only [chainIdx, gensSubsets, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, hlcm⟩
    refine ⟨⟨?_, hcard⟩, hlcm⟩
    intro m hm
    apply mem_powGens_of_le_lcmW51 hind halpha (hsub hm)
    rw [← hlcm, monLcm]
    exact Finset.le_sup (f := id) hm
  · rintro ⟨⟨hsub, hcard⟩, hlcm⟩
    exact ⟨⟨fun m hm => hpow (hsub hm), hcard⟩, hlcm⟩

noncomputable def auxDW51 {n : ℕ}
    (A B : Finset (Finset (Fin n →₀ ℕ))) (alpha : Fin n →₀ ℕ)
    (h : ∀ S ∈ A, ∀ t ∈ S, monLcm (S.erase t) = alpha → S.erase t ∈ B) :
    (↥A →₀ ℚ) →ₗ[ℚ] (↥B →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun S : ↥A =>
    S.1.attach.sum (fun t =>
      if hh : monLcm (S.1.erase t.1) = alpha then
        (Finsupp.single ⟨S.1.erase t.1, h S.1 S.2 t.1 t.2 hh⟩ (sign S.1 t.1) :
          (↥B →₀ ℚ))
      else 0))

lemma taylorD_eq_auxW51 {n : ℕ} (gens : Finset (Fin n →₀ ℕ)) (i : ℕ)
    (alpha : Fin n →₀ ℕ) :
    taylorD gens i alpha =
      auxDW51 (chainIdx gens (i + 1) alpha) (chainIdx gens i alpha) alpha
        (fun S hS t ht hh => erase_mem_chainIdx hS ht hh) := by
  rfl

lemma finrank_ker_auxDW51 {n : ℕ} {A A' B B' : Finset (Finset (Fin n →₀ ℕ))}
    {alpha : Fin n →₀ ℕ} (hA : A = A') (hB : B = B')
    (h : ∀ S ∈ A, ∀ t ∈ S, monLcm (S.erase t) = alpha → S.erase t ∈ B)
    (h' : ∀ S ∈ A', ∀ t ∈ S, monLcm (S.erase t) = alpha → S.erase t ∈ B') :
    Module.finrank ℚ ↥(LinearMap.ker (auxDW51 A B alpha h)) =
      Module.finrank ℚ ↥(LinearMap.ker (auxDW51 A' B' alpha h')) := by
  subst hA; subst hB; rfl

lemma finrank_range_auxDW51 {n : ℕ} {A A' B B' : Finset (Finset (Fin n →₀ ℕ))}
    {alpha : Fin n →₀ ℕ} (hA : A = A') (hB : B = B')
    (h : ∀ S ∈ A, ∀ t ∈ S, monLcm (S.erase t) = alpha → S.erase t ∈ B)
    (h' : ∀ S ∈ A', ∀ t ∈ S, monLcm (S.erase t) = alpha → S.erase t ∈ B') :
    Module.finrank ℚ ↥(LinearMap.range (auxDW51 A B alpha h)) =
      Module.finrank ℚ ↥(LinearMap.range (auxDW51 A' B' alpha h')) := by
  subst hA; subst hB; rfl

lemma taylorBetti_eq_of_chainW51 {n s : ℕ} {H G : SimpleGraph (Fin n)}
    {W : Finset (Fin n)}
    (hind : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ u ∈ W ∧ v ∈ W)
    {alpha : Fin n →₀ ℕ} (halpha : alpha ∈ lcmImage (powGens H s)) (i : ℕ) :
    taylorBetti (powGens G s) i alpha = taylorBetti (powGens H s) i alpha := by
  unfold taylorBetti
  rw [taylorD_eq_auxW51, taylorD_eq_auxW51, taylorD_eq_auxW51, taylorD_eq_auxW51]
  congr 1
  · exact_mod_cast finrank_ker_auxDW51 (chainIdx_eqW51 hind halpha (i + 1))
      (chainIdx_eqW51 hind halpha i) _ _
  · exact_mod_cast finrank_range_auxDW51 (chainIdx_eqW51 hind halpha (i + 1 + 1))
      (chainIdx_eqW51 hind halpha (i + 1)) _ _

theorem prove_claim_8 : claim_8 := by
  intro n s H G hind hs
  obtain ⟨W, hind⟩ := hind
  have hedge : edgePairs H ⊆ edgePairs G := by
    intro p hp
    rw [mem_edgePairsW51] at hp ⊢
    exact ⟨hp.1, ((hind p.1 p.2).mp hp.2).1⟩
  have hpow : powGens H s ⊆ powGens G s := powGens_subsetW51 hedge
  by_cases hHempty : powGens H s = ∅
  · have : reg (powGens H s) = 0 := by simp [reg, hHempty]
    rw [this]; exact Nat.zero_le _
  have hGempty : powGens G s ≠ ∅ := by
    intro hG
    apply hHempty
    exact Finset.eq_empty_of_forall_notMem (fun m hm => by
      have := hpow hm; rw [hG] at this; exact Finset.notMem_empty m this)
  have hzeroH : (0 : Fin n →₀ ℕ) ∉ powGens H s := by
    intro h0
    have := monDeg_powGensW51 h0
    simp [monDeg] at this
    omega
  have hzeroG : (0 : Fin n →₀ ℕ) ∉ powGens G s := by
    intro h0
    have := monDeg_powGensW51 h0
    simp [monDeg] at this
    omega
  rw [reg, reg, if_neg hHempty, if_neg hzeroH, if_neg hGempty, if_neg hzeroG]
  apply Nat.add_le_add_right
  unfold taylorReg
  apply Finset.sup_le
  intro i hi
  apply Finset.sup_le
  intro alpha halpha
  by_cases hb : taylorBetti (powGens H s) i alpha = 0
  · simp [hb]
  · have halphaG : alpha ∈ lcmImage (powGens G s) := by
      obtain ⟨T, hT, rfl⟩ := by simpa [lcmImage] using halpha
      simp only [lcmImage, Finset.mem_image, Finset.mem_powerset]
      exact ⟨T, fun m hm => hpow (hT hm), rfl⟩
    have hiG : i ∈ Finset.range ((powGens G s).card + 1) := by
      rw [Finset.mem_range] at hi ⊢
      have hcard : (powGens H s).card ≤ (powGens G s).card := Finset.card_le_card hpow
      omega
    have hterm : (if taylorBetti (powGens H s) i alpha ≠ 0 then monDeg alpha - i else 0) =
        (if taylorBetti (powGens G s) i alpha ≠ 0 then monDeg alpha - i else 0) := by
      rw [taylorBetti_eq_of_chainW51 hind halpha i]
    rw [hterm]
    exact le_trans
      (Finset.le_sup (f := fun alpha =>
        if taylorBetti (powGens G s) i alpha ≠ 0 then monDeg alpha - i else 0) halphaG)
      (Finset.le_sup (f := fun i =>
        (lcmImage (powGens G s)).sup (fun alpha =>
          if taylorBetti (powGens G s) i alpha ≠ 0 then monDeg alpha - i else 0)) hiG)

lemma mem_powGens_oneW51 {n : ℕ} {G : SimpleGraph (Fin n)} {m : Fin n →₀ ℕ} :
    m ∈ powGens G 1 ↔ ∃ p ∈ edgePairs G, m = edgeMonW51 p := by
  constructor
  · intro hm
    obtain ⟨f, hf⟩ := mem_powGensW51.mp hm
    refine ⟨(f 0).1, (f 0).2, ?_⟩
    rw [← hf, Fin.sum_univ_one]
  · rintro ⟨p, hp, rfl⟩
    apply mem_powGensW51.mpr
    exact ⟨fun _ => ⟨p, hp⟩, by simp [Fin.sum_univ_one]⟩

noncomputable def alphaW51 : Fin 4 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1

noncomputable def e01W51 : Fin 4 →₀ ℕ := edgeMonW51 (0, 1)
noncomputable def e12W51 : Fin 4 →₀ ℕ := edgeMonW51 (1, 2)

lemma e01_mem_powW51 : e01W51 ∈ powGens (SimpleGraph.cycleGraph 4) 1 := by
  apply mem_powGens_oneW51.mpr
  refine ⟨(0, 1), ?_, rfl⟩
  rw [mem_edgePairsW51]
  constructor
  · decide
  · rw [SimpleGraph.cycleGraph_adj]
    decide

lemma e12_mem_powW51 : e12W51 ∈ powGens (SimpleGraph.cycleGraph 4) 1 := by
  apply mem_powGens_oneW51.mpr
  refine ⟨(1, 2), ?_, rfl⟩
  rw [mem_edgePairsW51]
  constructor
  · decide
  · rw [SimpleGraph.cycleGraph_adj]
    decide

lemma monDeg_alphaW51 : monDeg alphaW51 = 3 := by
  rw [monDeg_eq_sumW51]
  simp [Fin.sum_univ_four, alphaW51]

lemma alpha_apply_threeW51 : alphaW51 3 = 0 := by
  simp [alphaW51]

lemma monLcm_pairW51 : monLcm {e01W51, e12W51} = alphaW51 := by
  ext v
  fin_cases v <;> simp [monLcm, alphaW51, e01W51, e12W51, edgeMonW51]

lemma e01_ne_e12W51 : e01W51 ≠ e12W51 := by
  intro h
  have := congrFun (congrArg DFunLike.coe h) 0
  simp [e01W51, e12W51, edgeMonW51] at this

lemma chain_subset_pairW51 {i : ℕ} {S : Finset (Fin 4 →₀ ℕ)}
    (hS : S ∈ chainIdx (powGens (SimpleGraph.cycleGraph 4) 1) i alphaW51) :
    S ⊆ {e01W51, e12W51} ∧ S.card = i + 1 := by
  have hS' : (S ⊆ powGens (SimpleGraph.cycleGraph 4) 1 ∧ S.card = i + 1) ∧
      monLcm S = alphaW51 := by
    simpa [chainIdx, gensSubsets] using hS
  refine ⟨?_, hS'.1.2⟩
  intro m hm
  have hmle : m ≤ alphaW51 := by
    rw [← hS'.2, monLcm]
    exact Finset.le_sup (f := id) hm
  obtain ⟨p, hp, rfl⟩ := mem_powGens_oneW51.mp (hS'.1.1 hm)
  obtain ⟨a, b⟩ := p
  have hp' := mem_edgePairsW51.mp hp
  have h3 : edgeMonW51 (a, b) 3 ≤ 0 := by
    have := hmle 3
    rwa [alpha_apply_threeW51] at this
  fin_cases a <;> fin_cases b <;>
    simp_all [e01W51, e12W51, edgeMonW51, SimpleGraph.cycleGraph_adj] <;> exact absurd hp' (by decide)

lemma chain_oneW51 :
    chainIdx (powGens (SimpleGraph.cycleGraph 4) 1) 1 alphaW51 =
      {{e01W51, e12W51}} := by
  ext S
  constructor
  · intro hS
    obtain ⟨hsub, hcard⟩ := chain_subset_pairW51 hS
    have hcard2 : ({e01W51, e12W51} : Finset (Fin 4 →₀ ℕ)).card = 2 := by
      rw [Finset.card_pair e01_ne_e12W51]
    have hSeq : S = {e01W51, e12W51} :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    simp [hSeq]
  · intro hS
    simp only [Finset.mem_singleton] at hS
    subst hS
    simp only [chainIdx, gensSubsets, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨⟨?_, ?_⟩, monLcm_pairW51⟩
    · intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact e01_mem_powW51
      · exact e12_mem_powW51
    · rw [Finset.card_pair e01_ne_e12W51]

lemma chain_zeroW51 :
    chainIdx (powGens (SimpleGraph.cycleGraph 4) 1) 0 alphaW51 = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro S hS
  have hS' : (S ⊆ powGens (SimpleGraph.cycleGraph 4) 1 ∧ S.card = 1) ∧
      monLcm S = alphaW51 := by
    simpa [chainIdx, gensSubsets] using hS
  obtain ⟨m, hmS⟩ := Finset.card_eq_one.mp hS'.1.2
  have hm : m ∈ powGens (SimpleGraph.cycleGraph 4) 1 := hS'.1.1 (by rw [hmS]; simp)
  have hdeg := monDeg_powGensW51 hm
  rw [hmS] at hS'
  simp [monLcm] at hS'
  rw [hS'.2, monDeg_alphaW51] at hdeg
  omega

lemma chain_twoW51 :
    chainIdx (powGens (SimpleGraph.cycleGraph 4) 1) 2 alphaW51 = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro S hS
  obtain ⟨hsub, hcard⟩ := chain_subset_pairW51 hS
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair e01_ne_e12W51] at hle
  omega

lemma finrank_ker_auxD_emptyW51 {n : ℕ} {A : Finset (Finset (Fin n →₀ ℕ))}
    {alpha : Fin n →₀ ℕ}
    (h : ∀ S ∈ A, ∀ t ∈ S, monLcm (S.erase t) = alpha → S.erase t ∈ (∅ : Finset (Finset (Fin n →₀ ℕ)))) :
    Module.finrank ℚ ↥(LinearMap.ker (auxDW51 A ∅ alpha h)) = A.card := by
  have hker : LinearMap.ker (auxDW51 A ∅ alpha h) = ⊤ := by
    rw [LinearMap.ker_eq_top]
    ext x ⟨S, hS⟩
    simp at hS
  rw [hker]
  simp [Module.finrank_finsupp]

lemma finrank_range_auxD_emptyW51 {n : ℕ} {B : Finset (Finset (Fin n →₀ ℕ))}
    {alpha : Fin n →₀ ℕ}
    (h : ∀ S ∈ (∅ : Finset (Finset (Fin n →₀ ℕ))), ∀ t ∈ S,
      monLcm (S.erase t) = alpha → S.erase t ∈ B) :
    Module.finrank ℚ ↥(LinearMap.range (auxDW51 ∅ B alpha h)) = 0 := by
  have hrange : LinearMap.range (auxDW51 ∅ B alpha h) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    apply LinearMap.ext
    intro x
    have hx : x = 0 := by
      ext ⟨S, hS⟩
      simp at hS
    simp [hx]
  rw [hrange]
  simp

lemma auxD_empty_proofW51 :
    ∀ S ∈ ({{e01W51, e12W51}} : Finset (Finset (Fin 4 →₀ ℕ))), ∀ t ∈ S,
      monLcm (S.erase t) = alphaW51 →
        S.erase t ∈ (∅ : Finset (Finset (Fin 4 →₀ ℕ))) := by
  intro S hS t ht hh
  simp only [Finset.mem_singleton] at hS
  subst hS
  have hcard : ({e01W51, e12W51} : Finset (Fin 4 →₀ ℕ)).card = 2 :=
    Finset.card_pair e01_ne_e12W51
  have herase_card : (({e01W51, e12W51} : Finset (Fin 4 →₀ ℕ)).erase t).card = 1 := by
    rw [Finset.card_erase_of_mem ht, hcard]
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp herase_card
  have hm_mem : m ∈ ({e01W51, e12W51} : Finset (Fin 4 →₀ ℕ)) := by
    have : m ∈ ({e01W51, e12W51} : Finset (Fin 4 →₀ ℕ)).erase t := by
      rw [hm]; simp
    exact Finset.mem_of_mem_erase this
  have hm_pow : m ∈ powGens (SimpleGraph.cycleGraph 4) 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
    rcases hm_mem with rfl | rfl
    · exact e01_mem_powW51
    · exact e12_mem_powW51
  have hdeg := monDeg_powGensW51 hm_pow
  rw [hm] at hh
  simp [monLcm] at hh
  rw [hh, monDeg_alphaW51] at hdeg
  omega

lemma taylorBetti_alphaW51 :
    taylorBetti (powGens (SimpleGraph.cycleGraph 4) 1) 0 alphaW51 = 1 := by
  unfold taylorBetti
  rw [taylorD_eq_auxW51, taylorD_eq_auxW51]
  have hker : Module.finrank ℚ ↥(LinearMap.ker
      (auxDW51 (chainIdx (powGens (SimpleGraph.cycleGraph 4) 1) (0 + 1) alphaW51)
        (chainIdx (powGens (SimpleGraph.cycleGraph 4) 1) 0 alphaW51) alphaW51
        (fun S hS t ht hh => erase_mem_chainIdx hS ht hh))) = 1 := by
    have h1 := finrank_ker_auxDW51 (alpha := alphaW51) (A := chainIdx (powGens (SimpleGraph.cycleGraph 4) 1) (0 + 1) alphaW51)
      (A' := {{e01W51, e12W51}})
      (B := chainIdx (powGens (SimpleGraph.cycleGraph 4) 1) 0 alphaW51) (B' := ∅)
      (by simpa using chain_oneW51) chain_zeroW51
        (fun S hS t ht hh => erase_mem_chainIdx hS ht hh) auxD_empty_proofW51
    rw [h1]
    simpa using finrank_ker_auxD_emptyW51 (A := {{e01W51, e12W51}}) (alpha := alphaW51)
      auxD_empty_proofW51
  have hrange : Module.finrank ℚ ↥(LinearMap.range
      (auxDW51 (chainIdx (powGens (SimpleGraph.cycleGraph 4) 1) (0 + 1 + 1) alphaW51)
        (chainIdx (powGens (SimpleGraph.cycleGraph 4) 1) (0 + 1) alphaW51) alphaW51
        (fun S hS t ht hh => erase_mem_chainIdx hS ht hh))) = 0 := by
    have h1 := finrank_range_auxDW51 (alpha := alphaW51) (A := chainIdx (powGens (SimpleGraph.cycleGraph 4) 1) (0 + 1 + 1) alphaW51)
      (A' := ∅)
      (B := chainIdx (powGens (SimpleGraph.cycleGraph 4) 1) (0 + 1) alphaW51)
      (B' := {{e01W51, e12W51}})
      (by simpa using chain_twoW51) (by simpa using chain_oneW51)
        (fun S hS t ht hh => erase_mem_chainIdx hS ht hh)
        (fun S hS => absurd hS (Finset.notMem_empty S))
    rw [h1]
    exact finrank_range_auxD_emptyW51 _
  rw [hker, hrange]
  norm_num

lemma reg_cycle_four_geW51 :
    4 ≤ reg (powGens (SimpleGraph.cycleGraph 4) 1) := by
  have hne : powGens (SimpleGraph.cycleGraph 4) 1 ≠ ∅ := by
    intro h
    have h1 := e01_mem_powW51
    rw [h] at h1
    simp at h1
  have hzero : (0 : Fin 4 →₀ ℕ) ∉ powGens (SimpleGraph.cycleGraph 4) 1 := by
    intro h0
    have := monDeg_powGensW51 h0
    simp [monDeg] at this
  rw [reg, if_neg hne, if_neg hzero]
  have hreg : 3 ≤ taylorReg (powGens (SimpleGraph.cycleGraph 4) 1) := by
    unfold taylorReg
    have halpha : alphaW51 ∈ lcmImage (powGens (SimpleGraph.cycleGraph 4) 1) := by
      simp only [lcmImage, Finset.mem_image, Finset.mem_powerset]
      refine ⟨{e01W51, e12W51}, ?_, monLcm_pairW51⟩
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact e01_mem_powW51
      · exact e12_mem_powW51
    have hi : 0 ∈ Finset.range ((powGens (SimpleGraph.cycleGraph 4) 1).card + 1) := by
      simp
    have hterm : (3 : ℕ) =
        (if taylorBetti (powGens (SimpleGraph.cycleGraph 4) 1) 0 alphaW51 ≠ 0
          then monDeg alphaW51 - 0 else 0) := by
      rw [taylorBetti_alphaW51, monDeg_alphaW51]
      norm_num
    rw [hterm]
    exact le_trans
      (Finset.le_sup (f := fun alpha =>
        if taylorBetti (powGens (SimpleGraph.cycleGraph 4) 1) 0 alpha ≠ 0
          then monDeg alpha - 0 else 0) halpha)
      (Finset.le_sup (f := fun i =>
        (lcmImage (powGens (SimpleGraph.cycleGraph 4) 1)).sup (fun alpha =>
          if taylorBetti (powGens (SimpleGraph.cycleGraph 4) 1) i alpha ≠ 0
            then monDeg alpha - i else 0)) hi)
  omega

noncomputable def cycW51 : ZMod 4 → Fin 4 :=
  fun i => ⟨i.val, ZMod.val_lt i⟩

lemma cyc_bijectiveW51 : Function.Bijective cycW51 := by
  refine ⟨fun i j hij => ?_, fun v => ⟨(v.val : ZMod 4), ?_⟩⟩
  · have h : i.val = j.val := by
      have := congrArg Fin.val hij
      simpa [cycW51] using this
    exact ZMod.val_injective 4 h
  · apply Fin.ext
    simp [cycW51, ZMod.val_natCast_of_lt v.isLt]

lemma cyc_adjW51 : ∀ i : ZMod 4,
    (SimpleGraph.cycleGraph 4).Adj (cycW51 i) (cycW51 (i + 1)) := by
  intro i
  fin_cases i <;> decide

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  have hle := h 4 (SimpleGraph.cycleGraph 4) cycW51 (by norm_num)
    ⟨cyc_bijectiveW51, cyc_adjW51⟩ ⟨0, by decide⟩
  have hge := reg_cycle_four_geW51
  norm_num at hle
  omega

end Sub.S8539
