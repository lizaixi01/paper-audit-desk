import Mathlib
import Audit.A7259

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7968

theorem edgePairs_bot_zero : Audit.A7259.edgePairs (⊥ : SimpleGraph (Fin 0)) = ∅ := by
  simp [Audit.A7259.edgePairs]

theorem powGens_bot_one : Audit.A7259.powGens (⊥ : SimpleGraph (Fin 0)) 1 = ∅ := by
  rw [Audit.A7259.powGens, edgePairs_bot_zero]
  simp

theorem inducedMatchingNumber_bot_zero :
    Audit.A7259.inducedMatchingNumber (⊥ : SimpleGraph (Fin 0)) = 0 := by
  rw [Audit.A7259.inducedMatchingNumber, edgePairs_bot_zero]
  simp [Audit.A7259.IsInducedMatching]

theorem reg_empty : Audit.A7259.reg (∅ : Finset (Fin 0 →₀ ℕ)) = 0 := by
  rw [Audit.A7259.reg]
  simp

theorem refute_claim_1 : ¬ Audit.A7259.claim_1 := by
  intro h
  have h1 := h 0 1 (⊥ : SimpleGraph (Fin 0)) SimpleGraph.isAcyclic_bot (le_refl 1)
  unfold Audit.A7259.forestReg at h1
  rw [powGens_bot_one, inducedMatchingNumber_bot_zero, reg_empty] at h1
  simp at h1

theorem refute_claim_9 : ¬ Audit.A7259.claim_9 := by
  intro h
  have h1 := h 0 1 (⊥ : SimpleGraph (Fin 0)) (le_refl 1)
  rw [powGens_bot_one, inducedMatchingNumber_bot_zero, reg_empty] at h1
  omega

theorem refute_claim_11 : ¬ Audit.A7259.claim_11 := by
  intro h
  have h1 := h 0 1 (⊥ : SimpleGraph (Fin 0)) SimpleGraph.isAcyclic_bot (le_refl 1)
  unfold Audit.A7259.forestReg at h1
  rw [powGens_bot_one, inducedMatchingNumber_bot_zero, reg_empty] at h1
  simp at h1

theorem pathG_edgePairs : Audit.A7259.edgePairs (SimpleGraph.pathGraph 3) = {(0, 1), (1, 2)} := by
  ext p
  obtain ⟨a, b⟩ := p
  fin_cases a <;> fin_cases b <;> simp [Audit.A7259.edgePairs, SimpleGraph.pathGraph_adj]
noncomputable def g1 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1

noncomputable def g2 : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1

noncomputable def m3 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1

theorem powGens_one_eq_edgeGens {n : ℕ} (G : SimpleGraph (Fin n)) :
    Audit.A7259.powGens G 1 = Audit.A7259.edgeGens G := by
  ext m
  simp only [Audit.A7259.powGens, Audit.A7259.edgeGens, Finset.mem_image, Finset.mem_univ,
    true_and, Fin.sum_univ_one]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f 0, (f 0).2, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨fun _ => ⟨e, he⟩, rfl⟩

theorem edgeGens_pathG : Audit.A7259.edgeGens (SimpleGraph.pathGraph 3) = {g1, g2} := by
  rw [Audit.A7259.edgeGens, pathG_edgePairs]
  simp [g1, g2]

theorem powGens_pathG : Audit.A7259.powGens (SimpleGraph.pathGraph 3) 1 = {g1, g2} := by
  rw [powGens_one_eq_edgeGens, edgeGens_pathG]

theorem monLcm_pair : Audit.A7259.monLcm {g1, g2} = m3 := by
  rw [Audit.A7259.monLcm]
  simp only [Finset.sup_insert, Finset.sup_singleton, id]
  ext i
  fin_cases i <;> simp [g1, g2, m3, Finsupp.sup_apply]

theorem monDeg_add (a b : Fin 3 →₀ ℕ) :
    Audit.A7259.monDeg (a + b) = Audit.A7259.monDeg a + Audit.A7259.monDeg b := by
  simp [Audit.A7259.monDeg, Finsupp.sum_add_index]

theorem monDeg_single (i : Fin 3) (c : ℕ) :
    Audit.A7259.monDeg (Finsupp.single i c) = c := by
  simp [Audit.A7259.monDeg, Finsupp.sum_single_index]

theorem monDeg_m3 : Audit.A7259.monDeg m3 = 3 := by
  rw [m3, monDeg_add, monDeg_add, monDeg_single, monDeg_single, monDeg_single]

theorem g1_ne_g2 : g1 ≠ g2 := by
  intro h
  have h2 := congrArg (fun x : Fin 3 →₀ ℕ => x 2) h
  simp [g1, g2] at h2

theorem m3_ne_g1 : m3 ≠ g1 := by
  intro h
  have h2 := congrArg (fun x : Fin 3 →₀ ℕ => x 2) h
  simp [m3, g1] at h2

theorem m3_ne_g2 : m3 ≠ g2 := by
  intro h
  have h2 := congrArg (fun x : Fin 3 →₀ ℕ => x 0) h
  simp [m3, g2] at h2

theorem zero_ne_g1 : (0 : Fin 3 →₀ ℕ) ≠ g1 := by
  intro h
  have h2 := congrArg (fun x : Fin 3 →₀ ℕ => x 1) h
  simp [g1] at h2

theorem zero_ne_g2 : (0 : Fin 3 →₀ ℕ) ≠ g2 := by
  intro h
  have h2 := congrArg (fun x : Fin 3 →₀ ℕ => x 1) h
  simp [g2] at h2
theorem monLcm_singleton (a : Fin 3 →₀ ℕ) : Audit.A7259.monLcm {a} = a := by
  rw [Audit.A7259.monLcm]
  simp

theorem mem_chainIdx_pair {i : ℕ} {α : Fin 3 →₀ ℕ} {S : Finset (Fin 3 →₀ ℕ)} :
    S ∈ Audit.A7259.chainIdx {g1, g2} i α ↔
      S ⊆ {g1, g2} ∧ S.card = i + 1 ∧ Audit.A7259.monLcm S = α := by
  simp [Audit.A7259.chainIdx, Audit.A7259.gensSubsets, and_assoc]

theorem chainIdx_zero_m3 : Audit.A7259.chainIdx {g1, g2} 0 m3 = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨S, hS⟩
  rw [mem_chainIdx_pair] at hS
  obtain ⟨hsub, hcard, hlcm⟩ := hS
  rw [Finset.card_eq_one] at hcard
  obtain ⟨a, rfl⟩ := hcard
  rw [monLcm_singleton] at hlcm
  have ha : a ∈ ({g1, g2} : Finset (Fin 3 →₀ ℕ)) := Finset.singleton_subset_iff.mp hsub
  rw [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with ha | ha
  · exact m3_ne_g1 (hlcm.symm.trans ha)
  · exact m3_ne_g2 (hlcm.symm.trans ha)

theorem chainIdx_one_m3 : Audit.A7259.chainIdx {g1, g2} 1 m3 = {{g1, g2}} := by
  rw [Finset.eq_singleton_iff_unique_mem]
  constructor
  · rw [mem_chainIdx_pair]
    exact ⟨by simp, Finset.card_pair g1_ne_g2, monLcm_pair⟩
  · intro S hS
    rw [mem_chainIdx_pair] at hS
    obtain ⟨hsub, hcard, -⟩ := hS
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair g1_ne_g2])

theorem chainIdx_two_m3 : Audit.A7259.chainIdx {g1, g2} 2 m3 = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨S, hS⟩
  rw [mem_chainIdx_pair] at hS
  obtain ⟨hsub, hcard, -⟩ := hS
  have h2 : S.card ≤ 2 := by
    simpa [Finset.card_pair g1_ne_g2] using Finset.card_le_card hsub
  omega
theorem finrank_chainIdx_zero_m3 :
    Module.finrank ℚ (↥(Audit.A7259.chainIdx {g1, g2} 0 m3) →₀ ℚ) = 0 := by
  rw [chainIdx_zero_m3]
  simp

theorem finrank_chainIdx_one_m3 :
    Module.finrank ℚ (↥(Audit.A7259.chainIdx {g1, g2} 1 m3) →₀ ℚ) = 1 := by
  rw [chainIdx_one_m3]
  simp

theorem finrank_chainIdx_two_m3 :
    Module.finrank ℚ (↥(Audit.A7259.chainIdx {g1, g2} 2 m3) →₀ ℚ) = 0 := by
  rw [chainIdx_two_m3]
  simp

theorem finrank_range_taylorD_zero :
    Module.finrank ℚ (LinearMap.range (Audit.A7259.taylorD {g1, g2} 0 m3)) = 0 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Audit.A7259.taylorD {g1, g2} 0 m3)
  have hcod : Module.finrank ℚ (↥(Audit.A7259.chainIdx {g1, g2} 0 m3) →₀ ℚ) = 0 :=
    finrank_chainIdx_zero_m3
  have hle : Module.finrank ℚ (LinearMap.range (Audit.A7259.taylorD {g1, g2} 0 m3)) ≤ 0 := by
    simpa only [hcod] using
      Submodule.finrank_le (R := ℚ)
        (M := (↥(Audit.A7259.chainIdx {g1, g2} 0 m3) →₀ ℚ))
        (LinearMap.range (Audit.A7259.taylorD {g1, g2} 0 m3))
  omega

theorem finrank_range_taylorD_one :
    Module.finrank ℚ (LinearMap.range (Audit.A7259.taylorD {g1, g2} 1 m3)) = 0 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Audit.A7259.taylorD {g1, g2} 1 m3)
  have hdom : Module.finrank ℚ (↥(Audit.A7259.chainIdx {g1, g2} (1 + 1) m3) →₀ ℚ) = 0 :=
    finrank_chainIdx_two_m3
  omega

theorem finrank_ker_taylorD_zero :
    Module.finrank ℚ (LinearMap.ker (Audit.A7259.taylorD {g1, g2} 0 m3)) = 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Audit.A7259.taylorD {g1, g2} 0 m3)
  have hdom : Module.finrank ℚ (↥(Audit.A7259.chainIdx {g1, g2} (0 + 1) m3) →₀ ℚ) = 1 :=
    finrank_chainIdx_one_m3
  have hrange := finrank_range_taylorD_zero
  omega

theorem taylorBetti_zero_m3 : Audit.A7259.taylorBetti {g1, g2} 0 m3 ≠ 0 := by
  rw [Audit.A7259.taylorBetti, finrank_ker_taylorD_zero, finrank_range_taylorD_one]
  norm_num

theorem taylorReg_ge_three : 3 ≤ Audit.A7259.taylorReg {g1, g2} := by
  have hm : m3 ∈ Audit.A7259.lcmImage {g1, g2} := by
    rw [Audit.A7259.lcmImage]
    exact Finset.mem_image.mpr
      ⟨{g1, g2}, Finset.mem_powerset.mpr (subset_refl _), monLcm_pair⟩
  have hb : Audit.A7259.taylorBetti {g1, g2} 0 m3 ≠ 0 := taylorBetti_zero_m3
  rw [Audit.A7259.taylorReg]
  have h0 : 0 ∈ Finset.range (({g1, g2} : Finset (Fin 3 →₀ ℕ)).card + 1) := by simp
  refine le_trans ?_ (Finset.le_sup h0)
  have h1 := Finset.le_sup (s := Audit.A7259.lcmImage {g1, g2})
    (f := fun α => if Audit.A7259.taylorBetti {g1, g2} 0 α ≠ 0 then
      Audit.A7259.monDeg α - 0 else 0) hm
  simpa [hb, monDeg_m3] using h1

theorem reg_pair_eq :
    Audit.A7259.reg {g1, g2} = Audit.A7259.taylorReg {g1, g2} + 1 := by
  rw [Audit.A7259.reg]
  have hne : ({g1, g2} : Finset (Fin 3 →₀ ℕ)) ≠ ∅ := by simp
  have h0 : (0 : Fin 3 →₀ ℕ) ∉ ({g1, g2} : Finset (Fin 3 →₀ ℕ)) := by
    simp [zero_ne_g1, zero_ne_g2]
  simp [hne, h0]

theorem reg_pair_ge_four : 4 ≤ Audit.A7259.reg {g1, g2} := by
  rw [reg_pair_eq]
  have := taylorReg_ge_three
  omega
def pathWalk : (SimpleGraph.pathGraph 3).Walk 0 2 :=
  SimpleGraph.Walk.cons
    (show (SimpleGraph.pathGraph 3).Adj 0 1 by simp [SimpleGraph.pathGraph_adj])
    (SimpleGraph.Walk.cons
      (show (SimpleGraph.pathGraph 3).Adj 1 2 by simp [SimpleGraph.pathGraph_adj])
      SimpleGraph.Walk.nil)

theorem pathWalk_support : pathWalk.support = [0, 1, 2] := by
  simp [pathWalk, SimpleGraph.Walk.support_cons]

theorem pathWalk_isHamiltonian : pathWalk.IsHamiltonian := by
  intro a
  rw [pathWalk_support]
  fin_cases a <;> simp

theorem reg_pathG :
    4 ≤ Audit.A7259.reg (Audit.A7259.powGens (SimpleGraph.pathGraph 3) 1) := by
  rw [powGens_pathG]
  exact reg_pair_ge_four

theorem refute_claim_3 : ¬ Audit.A7259.claim_3 := by
  intro h
  have h1 := h 3 (SimpleGraph.pathGraph 3) ⟨0, 2, pathWalk, pathWalk_isHamiltonian⟩
  have h4 := reg_pathG
  have h2 : (3 + 1) / 3 + 1 = 2 := by norm_num
  omega

theorem refute_claim_5 : ¬ Audit.A7259.claim_5 := refute_claim_3
noncomputable def edge01 : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel (fun u v : Fin 3 => u = 0 ∧ v = 1)

noncomputable def edge12 : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel (fun u v : Fin 3 => u = 1 ∧ v = 2)

theorem edgePairs_edge01 : Audit.A7259.edgePairs edge01 = {(0, 1)} := by
  ext p
  obtain ⟨a, b⟩ := p
  fin_cases a <;> fin_cases b <;> simp [Audit.A7259.edgePairs, edge01]

theorem edgePairs_edge12 : Audit.A7259.edgePairs edge12 = {(1, 2)} := by
  ext p
  obtain ⟨a, b⟩ := p
  fin_cases a <;> fin_cases b <;> simp [Audit.A7259.edgePairs, edge12]

theorem edgeGens_edge01 : Audit.A7259.edgeGens edge01 = {g1} := by
  rw [Audit.A7259.edgeGens, edgePairs_edge01]
  simp [g1]

theorem powGens_edge12_one : Audit.A7259.powGens edge12 1 = {g2} := by
  rw [powGens_one_eq_edgeGens, Audit.A7259.edgeGens, edgePairs_edge12]
  simp [g2]

theorem induced_edge01 : Audit.A7259.IsInducedSubgraph edge01 (SimpleGraph.pathGraph 3) := by
  refine ⟨{0, 1}, ?_⟩
  intro u v
  fin_cases u <;> fin_cases v <;> simp [edge01, SimpleGraph.pathGraph_adj]

theorem induced_edge12 : Audit.A7259.IsInducedSubgraph edge12 (SimpleGraph.pathGraph 3) := by
  refine ⟨{1, 2}, ?_⟩
  intro u v
  fin_cases u <;> fin_cases v <;> simp [edge12, SimpleGraph.pathGraph_adj]

theorem union_pathG :
    ∀ u v, (SimpleGraph.pathGraph 3).Adj u v ↔ edge01.Adj u v ∨ edge12.Adj u v := by
  intro u v
  fin_cases u <;> fin_cases v <;> simp [edge01, edge12, SimpleGraph.pathGraph_adj]

theorem disjoint_edges : ∀ u v, ¬ (edge01.Adj u v ∧ edge12.Adj u v) := by
  intro u v
  fin_cases u <;> fin_cases v <;> simp [edge01, edge12]

theorem inducedMatchingNumber_pathG_le_one :
    Audit.A7259.inducedMatchingNumber (SimpleGraph.pathGraph 3) ≤ 1 := by
  classical
  rw [Audit.A7259.inducedMatchingNumber]
  refine Finset.sup_le ?_
  intro M hM
  rw [Finset.mem_filter] at hM
  obtain ⟨hMsub, hMim⟩ := hM
  rw [Finset.card_le_one]
  intro e he f hf
  by_contra hne
  have hd := hMim.2.1 e he f hf hne
  have hMsub' : M ⊆ Audit.A7259.edgePairs (SimpleGraph.pathGraph 3) :=
    Finset.mem_powerset.mp hMsub
  have he' := hMsub' he
  have hf' := hMsub' hf
  rw [pathG_edgePairs] at he' hf'
  simp only [Finset.mem_insert, Finset.mem_singleton] at he' hf'
  rcases he' with rfl | rfl <;> rcases hf' with rfl | rfl
  · exact hne rfl
  · exact absurd rfl hd.2.2.1
  · exact absurd rfl hd.2.1
  · exact hne rfl

theorem refute_claim_10 : ¬ Audit.A7259.claim_10 := by
  intro h
  have h1 := h 3 1 (SimpleGraph.pathGraph 3) edge12 edge01
    (SimpleGraph.isAcyclic_pathGraph 3) induced_edge12 induced_edge01 union_pathG
    disjoint_edges (le_refl 1)
  rw [edgeGens_edge01, powGens_edge12_one] at h1
  have hun : ({g1} : Finset (Fin 3 →₀ ℕ)) ∪ {g2} = {g1, g2} := by simp
  rw [hun] at h1
  have hnu := inducedMatchingNumber_pathG_le_one
  have hreg := reg_pair_ge_four
  omega
noncomputable def g3 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1

theorem g1_ne_g3 : g1 ≠ g3 := by
  intro h
  have h2 := congrArg (fun x : Fin 3 →₀ ℕ => x 2) h
  simp [g1, g3] at h2

theorem g2_ne_g3 : g2 ≠ g3 := by
  intro h
  have h2 := congrArg (fun x : Fin 3 →₀ ℕ => x 0) h
  simp [g2, g3] at h2

theorem m3_ne_g3 : m3 ≠ g3 := by
  intro h
  have h2 := congrArg (fun x : Fin 3 →₀ ℕ => x 1) h
  simp [m3, g3] at h2

theorem monLcm_g1g3 : Audit.A7259.monLcm {g1, g3} = m3 := by
  rw [Audit.A7259.monLcm]
  simp only [Finset.sup_insert, Finset.sup_singleton, id]
  ext i
  fin_cases i <;> simp [g1, g3, m3, Finsupp.sup_apply]

theorem monLcm_triple : Audit.A7259.monLcm {g1, g2, g3} = m3 := by
  rw [Audit.A7259.monLcm]
  simp only [Finset.sup_insert, Finset.sup_singleton, id]
  ext i
  fin_cases i <;> simp [g1, g2, g3, m3, Finsupp.sup_apply]

theorem edgePairs_top_three :
    Audit.A7259.edgePairs (⊤ : SimpleGraph (Fin 3)) = {(0, 1), (0, 2), (1, 2)} := by
  ext p
  obtain ⟨a, b⟩ := p
  fin_cases a <;> fin_cases b <;> simp [Audit.A7259.edgePairs]

theorem powGens_top_three :
    Audit.A7259.powGens (⊤ : SimpleGraph (Fin 3)) 1 = {g1, g2, g3} := by
  rw [powGens_one_eq_edgeGens, Audit.A7259.edgeGens, edgePairs_top_three]
  ext m
  simp only [Finset.image_insert, Finset.image_singleton,
    Finset.mem_insert, Finset.mem_singleton]
  simp [g1, g2, g3, or_comm]

theorem mem_chainIdx_triple {i : ℕ} {α : Fin 3 →₀ ℕ} {S : Finset (Fin 3 →₀ ℕ)} :
    S ∈ Audit.A7259.chainIdx {g1, g2, g3} i α ↔
      S ⊆ {g1, g2, g3} ∧ S.card = i + 1 ∧ Audit.A7259.monLcm S = α := by
  simp [Audit.A7259.chainIdx, Audit.A7259.gensSubsets, and_assoc]

theorem pair_g1g2_mem :
    ({g1, g2} : Finset (Fin 3 →₀ ℕ)) ∈ Audit.A7259.chainIdx {g1, g2, g3} 1 m3 := by
  rw [mem_chainIdx_triple]
  exact ⟨by simp, by rw [Finset.card_pair g1_ne_g2], monLcm_pair⟩

theorem pair_g1g3_mem :
    ({g1, g3} : Finset (Fin 3 →₀ ℕ)) ∈ Audit.A7259.chainIdx {g1, g2, g3} 1 m3 := by
  rw [mem_chainIdx_triple]
  exact ⟨by simp, by rw [Finset.card_pair g1_ne_g3], monLcm_g1g3⟩

theorem card_chainIdx_one_ge : 2 ≤ (Audit.A7259.chainIdx {g1, g2, g3} 1 m3).card := by
  have hsub : ({{g1, g2}, {g1, g3}} : Finset (Finset (Fin 3 →₀ ℕ))) ⊆
      Audit.A7259.chainIdx {g1, g2, g3} 1 m3 := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact pair_g1g2_mem
    · exact pair_g1g3_mem
  have hne : ({g1, g2} : Finset (Fin 3 →₀ ℕ)) ≠ {g1, g3} := by
    intro h
    have h2 : g2 ∈ ({g1, g3} : Finset (Fin 3 →₀ ℕ)) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with h2 | h2
    · exact g1_ne_g2 h2.symm
    · exact g2_ne_g3 h2
  have hc : ({{g1, g2}, {g1, g3}} : Finset (Finset (Fin 3 →₀ ℕ))).card = 2 :=
    Finset.card_pair hne
  rw [← hc]
  exact Finset.card_le_card hsub

theorem card_full_three : ({g1, g2, g3} : Finset (Fin 3 →₀ ℕ)).card = 3 := by
  rw [Finset.card_eq_three]
  exact ⟨g1, g2, g3, g1_ne_g2, g1_ne_g3, g2_ne_g3, rfl⟩

theorem card_chainIdx_two_le_one :
    (Audit.A7259.chainIdx {g1, g2, g3} 2 m3).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro S hS T hT
  rw [mem_chainIdx_triple] at hS hT
  obtain ⟨hSsub, hScard, -⟩ := hS
  obtain ⟨hTsub, hTcard, -⟩ := hT
  have hS' : S = {g1, g2, g3} :=
    Finset.eq_of_subset_of_card_le hSsub (by rw [hScard, card_full_three])
  have hT' : T = {g1, g2, g3} :=
    Finset.eq_of_subset_of_card_le hTsub (by rw [hTcard, card_full_three])
  rw [hS', hT']

theorem chainIdx_zero_m3_triple : Audit.A7259.chainIdx {g1, g2, g3} 0 m3 = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨S, hS⟩
  rw [mem_chainIdx_triple] at hS
  obtain ⟨hsub, hcard, hlcm⟩ := hS
  rw [Finset.card_eq_one] at hcard
  obtain ⟨a, rfl⟩ := hcard
  rw [monLcm_singleton] at hlcm
  have ha : a ∈ ({g1, g2, g3} : Finset (Fin 3 →₀ ℕ)) := Finset.singleton_subset_iff.mp hsub
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with ha | ha | ha
  · exact m3_ne_g1 (hlcm.symm.trans ha)
  · exact m3_ne_g2 (hlcm.symm.trans ha)
  · exact m3_ne_g3 (hlcm.symm.trans ha)
theorem zero_ne_g3 : (0 : Fin 3 →₀ ℕ) ≠ g3 := by
  intro h
  have h2 := congrArg (fun x : Fin 3 →₀ ℕ => x 2) h
  simp [g3] at h2

theorem finrank_chainIdx_zero_m3_triple :
    Module.finrank ℚ (↥(Audit.A7259.chainIdx {g1, g2, g3} 0 m3) →₀ ℚ) = 0 := by
  rw [chainIdx_zero_m3_triple]
  simp

theorem finrank_chainIdx_one_m3_triple :
    2 ≤ Module.finrank ℚ (↥(Audit.A7259.chainIdx {g1, g2, g3} 1 m3) →₀ ℚ) := by
  rw [Module.finrank_finsupp_self]
  simpa using card_chainIdx_one_ge

theorem finrank_range_taylorD_zero_triple :
    Module.finrank ℚ (LinearMap.range (Audit.A7259.taylorD {g1, g2, g3} 0 m3)) = 0 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Audit.A7259.taylorD {g1, g2, g3} 0 m3)
  have hcod : Module.finrank ℚ (↥(Audit.A7259.chainIdx {g1, g2, g3} 0 m3) →₀ ℚ) = 0 :=
    finrank_chainIdx_zero_m3_triple
  have hle : Module.finrank ℚ (LinearMap.range (Audit.A7259.taylorD {g1, g2, g3} 0 m3)) ≤ 0 := by
    simpa only [hcod] using
      Submodule.finrank_le (R := ℚ)
        (M := (↥(Audit.A7259.chainIdx {g1, g2, g3} 0 m3) →₀ ℚ))
        (LinearMap.range (Audit.A7259.taylorD {g1, g2, g3} 0 m3))
  omega

theorem finrank_range_taylorD_one_triple_le :
    Module.finrank ℚ (LinearMap.range (Audit.A7259.taylorD {g1, g2, g3} 1 m3)) ≤ 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Audit.A7259.taylorD {g1, g2, g3} 1 m3)
  have hdom : Module.finrank ℚ (↥(Audit.A7259.chainIdx {g1, g2, g3} (1 + 1) m3) →₀ ℚ) ≤ 1 := by
    rw [Module.finrank_finsupp_self]
    simpa using card_chainIdx_two_le_one
  omega

theorem taylorBetti_zero_m3_triple : Audit.A7259.taylorBetti {g1, g2, g3} 0 m3 ≠ 0 := by
  rw [Audit.A7259.taylorBetti]
  have hker : 2 ≤ Module.finrank ℚ (LinearMap.ker (Audit.A7259.taylorD {g1, g2, g3} 0 m3)) := by
    have h := LinearMap.finrank_range_add_finrank_ker (Audit.A7259.taylorD {g1, g2, g3} 0 m3)
    have hdom : 2 ≤ Module.finrank ℚ (↥(Audit.A7259.chainIdx {g1, g2, g3} (0 + 1) m3) →₀ ℚ) :=
      finrank_chainIdx_one_m3_triple
    have hrange : Module.finrank ℚ (LinearMap.range (Audit.A7259.taylorD {g1, g2, g3} 0 m3)) = 0 :=
      finrank_range_taylorD_zero_triple
    omega
  have hrange : Module.finrank ℚ (LinearMap.range (Audit.A7259.taylorD {g1, g2, g3} (0 + 1) m3)) ≤ 1 :=
    finrank_range_taylorD_one_triple_le
  have h2 : (2 : ℤ) ≤ (Module.finrank ℚ (LinearMap.ker (Audit.A7259.taylorD {g1, g2, g3} 0 m3)) : ℤ) := by
    exact_mod_cast hker
  have h3 : (Module.finrank ℚ (LinearMap.range (Audit.A7259.taylorD {g1, g2, g3} (0 + 1) m3)) : ℤ) ≤ 1 := by
    exact_mod_cast hrange
  omega

theorem taylorReg_ge_three_triple : 3 ≤ Audit.A7259.taylorReg {g1, g2, g3} := by
  have hm : m3 ∈ Audit.A7259.lcmImage {g1, g2, g3} := by
    rw [Audit.A7259.lcmImage]
    exact Finset.mem_image.mpr
      ⟨{g1, g2, g3}, Finset.mem_powerset.mpr (subset_refl _), monLcm_triple⟩
  have hb : Audit.A7259.taylorBetti {g1, g2, g3} 0 m3 ≠ 0 := taylorBetti_zero_m3_triple
  rw [Audit.A7259.taylorReg]
  have h0 : 0 ∈ Finset.range (({g1, g2, g3} : Finset (Fin 3 →₀ ℕ)).card + 1) := by simp
  refine le_trans ?_ (Finset.le_sup h0)
  have h1 := Finset.le_sup (s := Audit.A7259.lcmImage {g1, g2, g3})
    (f := fun α => if Audit.A7259.taylorBetti {g1, g2, g3} 0 α ≠ 0 then
      Audit.A7259.monDeg α - 0 else 0) hm
  simpa [hb, monDeg_m3] using h1

theorem reg_triple_eq :
    Audit.A7259.reg {g1, g2, g3} = Audit.A7259.taylorReg {g1, g2, g3} + 1 := by
  rw [Audit.A7259.reg]
  have hne : ({g1, g2, g3} : Finset (Fin 3 →₀ ℕ)) ≠ ∅ := by simp
  have h0 : (0 : Fin 3 →₀ ℕ) ∉ ({g1, g2, g3} : Finset (Fin 3 →₀ ℕ)) := by
    simp [zero_ne_g1, zero_ne_g2, zero_ne_g3]
  simp [hne, h0]

theorem reg_triple_ge_four : 4 ≤ Audit.A7259.reg {g1, g2, g3} := by
  rw [reg_triple_eq]
  have := taylorReg_ge_three_triple
  omega
theorem cycleGraph_three_eq_top : SimpleGraph.cycleGraph 3 = ⊤ := 
  SimpleGraph.cycleGraph_eq_top_iff.mpr (by norm_num)

theorem reg_cycleGraph_three :
    4 ≤ Audit.A7259.reg (Audit.A7259.powGens (SimpleGraph.cycleGraph 3) 1) := by
  rw [cycleGraph_three_eq_top, powGens_top_three]
  exact reg_triple_ge_four

theorem refute_claim_4 : ¬ Audit.A7259.claim_4 := by
  intro h
  have hcyc : (SimpleGraph.cycleGraph.cycle 0).IsHamiltonianCycle :=
    SimpleGraph.Walk.IsHamiltonianCycle.cycleGraph_cycle 0
  have h1 := h 3 (SimpleGraph.cycleGraph 3) ⟨0, SimpleGraph.cycleGraph.cycle 0, hcyc⟩
  have hreg := reg_cycleGraph_three
  have h2 : 3 / 3 + 1 = 2 := by norm_num
  omega

theorem refute_claim_2 : ¬ Audit.A7259.claim_2 := by
  intro h
  have h1 := h 3 (by norm_num)
  have h2 : Audit.A7259.cycleRegOne 3 := h1.1
  have hreg := reg_cycleGraph_three
  rw [h2] at hreg
  have h3 : (if 3 % 3 = 2 then 3 / 3 + 2 else 3 / 3 + 1) = 2 := by norm_num
  rw [h3] at hreg
  omega

theorem refute_claim_12 : ¬ Audit.A7259.claim_12 := refute_claim_2

end Sub.S7968
