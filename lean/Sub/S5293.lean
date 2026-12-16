import Mathlib
import Audit.A5082
import Audit.A5082s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5293

private def linksToGraph {n : ℕ} (L : Audit.A5082s7.Links n) (hL : ∀ e ∈ L, e.1 < e.2) :
    SimpleGraph (Fin n) where
  Adj i j := Audit.A5082s7.linked L i j
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun i h => by
    rcases h with h1 | h1 <;> exact lt_irrefl i (hL _ h1)⟩

private noncomputable def graphToLinks {n : ℕ} (G : SimpleGraph (Fin n)) :
    Audit.A5082s7.Links n := by
  classical
  exact Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ G.Adj e.1 e.2)

private lemma graphToLinks_lt {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ e ∈ graphToLinks G, e.1 < e.2 := by
  classical
  intro e he
  simp only [graphToLinks, Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact he.1

private lemma linked_graphToLinks_iff {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    Audit.A5082s7.linked (graphToLinks G) i j ↔ G.Adj i j := by
  classical
  simp only [Audit.A5082s7.linked, graphToLinks, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact h
    · exact (G.adj_comm _ _).mp h
  · intro h
    rcases lt_or_gt_of_ne (G.ne_of_adj h) with hlt | hgt
    · exact Or.inl ⟨hlt, h⟩
    · exact Or.inr ⟨hgt, (G.adj_comm _ _).mp h⟩

private lemma pair_mem_clique3_iff {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    Finset.image (![i, j] : Fin 2 → Fin n) Finset.univ ∈
      (Audit.A5082.cliqueComplex3 G).simplicesOfDim 1 ↔ G.Adj i j := by
  classical
  have himg : Finset.image (![i, j] : Fin 2 → Fin n) Finset.univ = ({i, j} : Finset (Fin n)) := by
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  rw [himg]
  simp only [Audit.A5082.SimplicialComplex.simplicesOfDim, Audit.A5082.cliqueComplex3,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨_, _, hclq⟩, hcard⟩
    have hne : i ≠ j := by
      intro h; subst h; simp at hcard
    exact hclq (by simp) (by simp) hne
  · intro hadj
    have hne : i ≠ j := G.ne_of_adj hadj
    refine ⟨⟨by simp, ?_, ?_⟩, ?_⟩
    · rw [Finset.card_pair hne]; decide
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hadj
      · exact (G.adj_comm _ _).mp hadj
      · exact absurd rfl hxy
    · exact Finset.card_pair hne

private lemma triple_mem_clique3_iff {n : ℕ} (G : SimpleGraph (Fin n)) (i j k : Fin n) :
    ({i, j, k} : Finset (Fin n)) ∈
      (Audit.A5082.cliqueComplex3 G).simplicesOfDim 2 ↔ G.Adj i j ∧ G.Adj j k ∧ G.Adj k i := by
  classical
  simp only [Audit.A5082.SimplicialComplex.simplicesOfDim, Audit.A5082.cliqueComplex3,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨_, _, hclq⟩, hcard⟩
    have hij : i ≠ j := by
      intro h; subst h
      have hle : ({i, i, k} : Finset (Fin n)).card ≤ 2 := by
        simpa [Finset.insert_idem] using Finset.card_le_two (a := i) (b := k)
      omega
    have hjk : j ≠ k := by
      intro h; subst h
      have hle : ({i, j, j} : Finset (Fin n)).card ≤ 2 := by
        simpa [Finset.insert_idem] using Finset.card_le_two (a := i) (b := j)
      omega
    have hki : k ≠ i := by
      intro h; subst h
      have hle : ({k, j, k} : Finset (Fin n)).card ≤ 2 := by
        have : ({k, j, k} : Finset (Fin n)) = {k, j} := by ext x; simp [or_comm, or_left_comm]
        rw [this]; exact Finset.card_le_two
      omega
    exact ⟨hclq (by simp) (by simp) hij, hclq (by simp) (by simp) hjk, hclq (by simp) (by simp) hki⟩
  · rintro ⟨hij, hjk, hki⟩
    have hne1 : i ≠ j := G.ne_of_adj hij
    have hne2 : j ≠ k := G.ne_of_adj hjk
    have hne3 : k ≠ i := G.ne_of_adj hki
    have hcard : ({i, j, k} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne2]
      simp [hne1, hne3.symm]
    refine ⟨⟨by simp, by omega, ?_⟩, hcard⟩
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hij
    · exact (G.adj_comm _ _).mp hki
    · exact (G.adj_comm _ _).mp hij
    · exact absurd rfl hxy
    · exact hjk
    · exact hki
    · exact (G.adj_comm _ _).mp hjk
    · exact absurd rfl hxy

private lemma img3_eq {n : ℕ} (t : Fin 3 → Fin n) :
    Finset.image t Finset.univ = ({t 0, t 1, t 2} : Finset (Fin n)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private lemma vec2_eq {n : ℕ} (t : Fin 2 → Fin n) : t = ![t 0, t 1] := by
  funext k; fin_cases k <;> rfl

private lemma vec3_eq {n : ℕ} (t : Fin 3 → Fin n) : t = ![t 0, t 1, t 2] := by
  funext k; fin_cases k <;> rfl

private lemma vec1_eq {n : ℕ} (t : Fin 1 → Fin n) : t = ![t 0] := by
  funext k; fin_cases k; rfl

private def toFlow {n : ℕ} (G : SimpleGraph (Fin n)) :
    Audit.A5082.Cochain (Audit.A5082.cliqueComplex3 G) 1 →ₗ[ℝ] (Fin n → Fin n → ℝ) where
  toFun X i j := X.1 ![i, j]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma toFlow_inj {n : ℕ} (G : SimpleGraph (Fin n)) :
    Function.Injective (toFlow G) := by
  intro X Y hXY
  apply Subtype.ext
  funext t
  rw [vec2_eq t]
  exact congrFun (congrFun hXY (t 0)) (t 1)

private def ofFlow {n : ℕ} (G : SimpleGraph (Fin n))
    (X : Fin n → Fin n → ℝ)
    (hskew : ∀ i j, X i j = -X j i)
    (hsupp : ∀ i j, ¬ G.Adj i j → X i j = 0) :
    Audit.A5082.Cochain (Audit.A5082.cliqueComplex3 G) 1 :=
  ⟨fun t => X (t 0) (t 1), by
    refine ⟨fun t σ => ?_, fun t ht => ?_⟩
    · by_cases h0 : σ 0 = 0
      · have h1 : σ 1 = 1 := by
          have hne := σ.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
          have hlt : (σ 1).val < 2 := (σ 1).2
          have hv : (σ 1).val ≠ 0 := fun hv => hne ((Fin.ext hv).trans h0.symm)
          exact Fin.ext (by change (σ 1).val = 1; omega)
        have hσ : σ = 1 := by
          ext k; fin_cases k <;> simp [h0, h1]
        subst hσ; simp
      · have hσ0 : σ 0 = 1 := by
          have hlt : (σ 0).val < 2 := (σ 0).2
          have hv : (σ 0).val ≠ 0 := fun hv => h0 (Fin.ext hv)
          exact Fin.ext (by change (σ 0).val = 1; omega)
        have hσ1 : σ 1 = 0 := by
          have hne := σ.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
          have hlt : (σ 1).val < 2 := (σ 1).2
          have hv : (σ 1).val ≠ 1 := fun hv => hne ((Fin.ext hv).trans hσ0.symm)
          exact Fin.ext (by change (σ 1).val = 0; omega)
        have hσ : σ = Equiv.swap 0 1 := by
          ext k; fin_cases k <;> simp [hσ0, hσ1]
        subst hσ
        simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), Units.val_neg, Units.val_one,
          Int.cast_neg, Int.cast_one, neg_one_mul]
        exact hskew (t 1) (t 0)
    · rw [vec2_eq t, pair_mem_clique3_iff] at ht
      exact hsupp (t 0) (t 1) ht⟩

private lemma toFlow_skew {n : ℕ} (G : SimpleGraph (Fin n))
    (X : Audit.A5082.Cochain (Audit.A5082.cliqueComplex3 G) 1) (i j : Fin n) :
    X.1 ![i, j] = -X.1 ![j, i] := by
  have hswap := X.2.1 ![j, i] (Equiv.swap 0 1)
  have hcomp : (![j, i] : Fin 2 → Fin n) ∘ Equiv.swap 0 1 = ![i, j] := by
    funext k; fin_cases k <;> simp
  rw [hcomp, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)] at hswap
  simpa using hswap

private lemma toFlow_supp {n : ℕ} (G : SimpleGraph (Fin n))
    (X : Audit.A5082.Cochain (Audit.A5082.cliqueComplex3 G) 1) (i j : Fin n)
    (h : ¬ G.Adj i j) : X.1 ![i, j] = 0 := by
  apply X.2.2 ![i, j]
  rwa [pair_mem_clique3_iff]

private lemma coboundary1_eval {n : ℕ} (G : SimpleGraph (Fin n))
    (X : Audit.A5082.Cochain (Audit.A5082.cliqueComplex3 G) 1) (i j k : Fin n)
    (h : G.Adj i j ∧ G.Adj j k ∧ G.Adj k i) :
    (Audit.A5082.coboundary (Audit.A5082.cliqueComplex3 G) 1 X).1 ![i, j, k] =
      X.1 ![i, j] + X.1 ![j, k] + X.1 ![k, i] := by
  change Audit.A5082.coboundaryRaw (Audit.A5082.cliqueComplex3 G) 1 X.1 ![i, j, k] = _
  unfold Audit.A5082.coboundaryRaw
  have hmem : Finset.image (![i, j, k] : Fin 3 → Fin n) Finset.univ ∈
      (Audit.A5082.cliqueComplex3 G).simplicesOfDim 2 := by
    rw [img3_eq]
    exact (triple_mem_clique3_iff G i j k).mpr h
  rw [if_pos hmem, Fin.sum_univ_three]
  have h0 : (![i, j, k] : Fin 3 → Fin n) ∘ (0 : Fin 3).succAbove = ![j, k] := by
    funext a; fin_cases a <;> rfl
  have h1 : (![i, j, k] : Fin 3 → Fin n) ∘ (1 : Fin 3).succAbove = ![i, k] := by
    funext a; fin_cases a <;> rfl
  have h2 : (![i, j, k] : Fin 3 → Fin n) ∘ (2 : Fin 3).succAbove = ![i, j] := by
    funext a; fin_cases a <;> rfl
  rw [h0, h1, h2, toFlow_skew G X i k]
  norm_num
  ring

private lemma coboundary0_eval_adj {n : ℕ} (G : SimpleGraph (Fin n))
    (s : Audit.A5082.Cochain (Audit.A5082.cliqueComplex3 G) 0) (i j : Fin n) (hadj : G.Adj i j) :
    (Audit.A5082.coboundary (Audit.A5082.cliqueComplex3 G) 0 s).1 ![i, j] = s.1 ![j] - s.1 ![i] := by
  change Audit.A5082.coboundaryRaw (Audit.A5082.cliqueComplex3 G) 0 s.1 ![i, j] = _
  unfold Audit.A5082.coboundaryRaw
  rw [if_pos ((pair_mem_clique3_iff G i j).mpr hadj), Fin.sum_univ_two]
  have h0 : (![i, j] : Fin 2 → Fin n) ∘ (0 : Fin 2).succAbove = ![j] := by
    funext a; fin_cases a; rfl
  have h1 : (![i, j] : Fin 2 → Fin n) ∘ (1 : Fin 2).succAbove = ![i] := by
    funext a; fin_cases a; rfl
  rw [h0, h1]; norm_num; ring

private lemma coboundary0_eval_not_adj {n : ℕ} (G : SimpleGraph (Fin n))
    (s : Audit.A5082.Cochain (Audit.A5082.cliqueComplex3 G) 0) (i j : Fin n) (hnadj : ¬ G.Adj i j) :
    (Audit.A5082.coboundary (Audit.A5082.cliqueComplex3 G) 0 s).1 ![i, j] = 0 := by
  change Audit.A5082.coboundaryRaw (Audit.A5082.cliqueComplex3 G) 0 s.1 ![i, j] = 0
  unfold Audit.A5082.coboundaryRaw
  rw [if_neg (mt (pair_mem_clique3_iff G i j).mp hnadj)]

private def toC0 {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n → ℝ) :
    Audit.A5082.Cochain (Audit.A5082.cliqueComplex3 G) 0 :=
  ⟨fun t => s (t 0), by
    refine ⟨fun t σ => ?_, fun t ht => ?_⟩
    · have hσ : σ = 1 := by
        ext a; have ha := a.2; have h1 := (σ a).2; omega
      subst hσ; simp
    · exfalso; apply ht
      classical
      have himg : Finset.image t Finset.univ = ({t 0} : Finset (Fin n)) := by
        ext x; simp [eq_comm]
      rw [himg]
      simp [Audit.A5082.SimplicialComplex.simplicesOfDim, Audit.A5082.cliqueComplex3]⟩

private lemma cocycle_iff_ker {n : ℕ} (G : SimpleGraph (Fin n))
    (L : Audit.A5082s7.Links n) (hadj : ∀ i j, Audit.A5082s7.linked L i j ↔ G.Adj i j)
    (X : Fin n → Fin n → ℝ) :
    Audit.A5082s7.cocycle L X ↔
      ∃ Y ∈ LinearMap.ker (Audit.A5082.coboundary (Audit.A5082.cliqueComplex3 G) 1),
        toFlow G Y = X := by
  constructor
  · rintro ⟨hskew, hsupp, htri⟩
    let Y := ofFlow G X hskew (fun i j h => hsupp i j (mt (hadj i j).mp h))
    refine ⟨Y, ?_, ?_⟩
    · rw [LinearMap.mem_ker]
      apply Subtype.ext
      funext t
      rw [vec3_eq t]
      by_cases h : G.Adj (t 0) (t 1) ∧ G.Adj (t 1) (t 2) ∧ G.Adj (t 2) (t 0)
      · rw [coboundary1_eval G Y (t 0) (t 1) (t 2) h]
        exact htri (t 0) (t 1) (t 2) ((hadj _ _).mpr h.1) ((hadj _ _).mpr h.2.1) ((hadj _ _).mpr h.2.2)
      · change Audit.A5082.coboundaryRaw (Audit.A5082.cliqueComplex3 G) 1 Y.1 ![t 0, t 1, t 2] = 0
        unfold Audit.A5082.coboundaryRaw
        rw [if_neg]
        rw [img3_eq, triple_mem_clique3_iff]
        exact h
    · rfl
  · rintro ⟨Y, hker, rfl⟩
    refine ⟨toFlow_skew G Y, fun i j h => toFlow_supp G Y i j (mt (hadj i j).mpr h), ?_⟩
    intro i j k hij hjk hki
    have h : G.Adj i j ∧ G.Adj j k ∧ G.Adj k i :=
      ⟨(hadj i j).mp hij, (hadj j k).mp hjk, (hadj k i).mp hki⟩
    change Y.1 ![i, j] + Y.1 ![j, k] + Y.1 ![k, i] = 0
    rw [← coboundary1_eval G Y i j k h]
    rw [LinearMap.mem_ker] at hker
    rw [hker]
    rfl

private lemma exactFlow_iff_range {n : ℕ} (G : SimpleGraph (Fin n))
    (L : Audit.A5082s7.Links n) (hadj : ∀ i j, Audit.A5082s7.linked L i j ↔ G.Adj i j)
    (X : Fin n → Fin n → ℝ) :
    Audit.A5082s7.exactFlow L X ↔
      ∃ Y ∈ LinearMap.range (Audit.A5082.coboundary (Audit.A5082.cliqueComplex3 G) 0),
        toFlow G Y = X := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨Audit.A5082.coboundary (Audit.A5082.cliqueComplex3 G) 0 (toC0 G s),
      LinearMap.mem_range_self _ _, ?_⟩
    funext i j
    change (Audit.A5082.coboundary (Audit.A5082.cliqueComplex3 G) 0 (toC0 G s)).1 ![i, j] = X i j
    rw [hs i j]
    by_cases hG : G.Adj i j
    · rw [coboundary0_eval_adj G (toC0 G s) i j hG,
        if_pos (show (i, j) ∈ L ∨ (j, i) ∈ L from (hadj i j).mpr hG)]; rfl
    · rw [coboundary0_eval_not_adj G (toC0 G s) i j hG,
        if_neg (show ¬((i, j) ∈ L ∨ (j, i) ∈ L) from mt (hadj i j).mp hG)]
  · rintro ⟨Y, ⟨s, rfl⟩, rfl⟩
    refine ⟨fun i => s.1 ![i], fun i j => ?_⟩
    change (Audit.A5082.coboundary (Audit.A5082.cliqueComplex3 G) 0 s).1 ![i, j] =
      if (i, j) ∈ L ∨ (j, i) ∈ L then s.1 ![j] - s.1 ![i] else 0
    by_cases hG : G.Adj i j
    · rw [coboundary0_eval_adj G s i j hG,
        if_pos (show (i, j) ∈ L ∨ (j, i) ∈ L from (hadj i j).mpr hG)]
    · rw [coboundary0_eval_not_adj G s i j hG,
        if_neg (show ¬((i, j) ∈ L ∨ (j, i) ∈ L) from mt (hadj i j).mp hG)]

private lemma betti_eq_firstBetti {n : ℕ} (G : SimpleGraph (Fin n))
    (L : Audit.A5082s7.Links n) (hadj : ∀ i j, Audit.A5082s7.linked L i j ↔ G.Adj i j) :
    Audit.A5082.bettiNumber (Audit.A5082.cliqueComplex3 G) 1 = Audit.A5082s7.firstBetti L := by
  unfold Audit.A5082.bettiNumber Audit.A5082s7.firstBetti
  let K3 := Audit.A5082.cliqueComplex3 G
  let Mker : Submodule ℝ (Fin n → Fin n → ℝ) :=
    (LinearMap.ker (Audit.A5082.coboundary K3 1)).map (toFlow G)
  let Mrng : Submodule ℝ (Fin n → Fin n → ℝ) :=
    (LinearMap.range (Audit.A5082.coboundary K3 0)).map (toFlow G)
  have hset_ker : {X | Audit.A5082s7.cocycle L X} = (Mker : Set (Fin n → Fin n → ℝ)) := by
    ext X
    simp only [Set.mem_setOf_eq, SetLike.mem_coe, Mker, Submodule.mem_map]
    exact cocycle_iff_ker G L hadj X
  have hset_rng : {X | Audit.A5082s7.exactFlow L X} = (Mrng : Set (Fin n → Fin n → ℝ)) := by
    ext X
    simp only [Set.mem_setOf_eq, SetLike.mem_coe, Mrng, Submodule.mem_map]
    exact exactFlow_iff_range G L hadj X
  rw [hset_ker, hset_rng, Submodule.span_eq Mker, Submodule.span_eq Mrng]
  have h1 : Module.finrank ℝ Mker =
      Module.finrank ℝ (LinearMap.ker (Audit.A5082.coboundary K3 1)) :=
    (Submodule.equivMapOfInjective (toFlow G) (toFlow_inj G) _).finrank_eq.symm
  have h2 : Module.finrank ℝ Mrng =
      Module.finrank ℝ (LinearMap.range (Audit.A5082.coboundary K3 0)) :=
    (Submodule.equivMapOfInjective (toFlow G) (toFlow_inj G) _).finrank_eq.symm
  rw [h1, h2]

theorem solution : Audit.A5082.claim_7 ↔ Audit.A5082s7.claim_1 := by
  constructor
  · intro h n L hL hbetti X hcoc
    let G := linksToGraph L hL
    have hadj : ∀ i j, Audit.A5082s7.linked L i j ↔ G.Adj i j := fun _ _ => Iff.rfl
    have hb : Audit.A5082.bettiNumber (Audit.A5082.cliqueComplex3 G) 1 = 0 := by
      rw [betti_eq_firstBetti G L hadj]
      exact hbetti
    obtain ⟨Y, hYker, hYX⟩ := (cocycle_iff_ker G L hadj X).mp hcoc
    have hcurl : ∀ i j k : Fin n,
        ({i, j, k} : Finset (Fin n)) ∈ (Audit.A5082.cliqueComplex3 G).simplicesOfDim 2 →
        (Audit.A5082.coboundary (Audit.A5082.cliqueComplex3 G) 1 Y).1 ![i, j, k] = 0 := by
      intro i j k _
      rw [LinearMap.mem_ker] at hYker
      rw [hYker]; rfl
    obtain ⟨s, hs⟩ := h n G hb Y hcurl
    exact (exactFlow_iff_range G L hadj X).mpr ⟨Y, ⟨s, hs.symm⟩, hYX⟩
  · intro h n G
    dsimp only
    intro hbetti X hcurl
    let L := graphToLinks G
    have hadj : ∀ i j, Audit.A5082s7.linked L i j ↔ G.Adj i j := linked_graphToLinks_iff G
    have hb : Audit.A5082s7.firstBetti L = 0 := by
      rw [← betti_eq_firstBetti G L hadj]
      exact hbetti
    have hXker : X ∈ LinearMap.ker (Audit.A5082.coboundary (Audit.A5082.cliqueComplex3 G) 1) := by
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      funext t
      rw [vec3_eq t]
      by_cases hmem : ({t 0, t 1, t 2} : Finset (Fin n)) ∈
          (Audit.A5082.cliqueComplex3 G).simplicesOfDim 2
      · exact hcurl (t 0) (t 1) (t 2) hmem
      · change Audit.A5082.coboundaryRaw (Audit.A5082.cliqueComplex3 G) 1 X.1 ![t 0, t 1, t 2] = 0
        unfold Audit.A5082.coboundaryRaw
        rw [if_neg]
        rwa [img3_eq]
    have hcoc : Audit.A5082s7.cocycle L (toFlow G X) :=
      (cocycle_iff_ker G L hadj (toFlow G X)).mpr ⟨X, hXker, rfl⟩
    have hexact := h n L (graphToLinks_lt G) hb (toFlow G X) hcoc
    obtain ⟨Y, ⟨s, hs⟩, hYX⟩ := (exactFlow_iff_range G L hadj (toFlow G X)).mp hexact
    exact ⟨s, (toFlow_inj G (hs.symm ▸ hYX)).symm⟩

end Sub.S5293
