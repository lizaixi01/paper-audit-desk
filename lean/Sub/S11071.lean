import Mathlib
import Audit.A8976

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11071

open Audit.A8976 Finset Matrix
open scoped Classical Matrix

noncomputable def kqM {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Matrix V V ℝ :=
  G.adjMatrix ℝ + 1

def kqRigidity {V : Type} (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ v, v ∉ C → (∃ a ∈ C, G.Adj v a) → (∃ b ∈ C, ¬ G.Adj v b) →
  ∀ i ∈ C, ∀ j ∈ C, (G.Adj v i ↔ G.Adj v j) →
    ∀ w, w ∉ C → (G.Adj w i ↔ G.Adj w j)

theorem kqASole {V : Type} [Fintype V] (f : V → ℝ) {r s : ℝ} (hr : r > 1) (hs : s < -1)
    (h : (univ.val.map f).filter (fun a => a ≠ 1 ∧ a ≠ -1) = r ::ₘ s ::ₘ 0) :
    ∃ i : V, ∀ j, j ≠ i → 0 ≤ f j + 1 := by
  have hcard : (univ.filter (fun i => f i < -1 ∧ f i ≠ 1 ∧ f i ≠ -1)).card = 1 := by
    have hr' : ¬ r < -1 := by linarith
    have hh : Multiset.card (((univ.val.map f).filter (fun a => a ≠ 1 ∧ a ≠ -1)).filter
        (fun a => a < -1)) = 1 := by
      rw [h]
      simp [hr', hs, Multiset.filter_singleton]
    rw [Multiset.filter_filter, Multiset.filter_map, Multiset.card_map] at hh
    exact hh
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  refine ⟨i, ?_⟩
  intro j hji
  by_contra! hneg
  apply hji
  apply Finset.mem_singleton.mp
  rw [← hi]
  exact mem_filter.mpr ⟨mem_univ _, by linarith, by linarith, by linarith⟩

theorem kqAExpand {V : Type} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (x : V → ℝ) :
    (A + 1) *ᵥ x = ∑ i : V, ((hA.eigenvalues i + 1) * (x ⬝ᵥ ⇑(hA.eigenvectorBasis i))) •
      ⇑(hA.eigenvectorBasis i) := by
  have hx : x = ∑ i : V, (x ⬝ᵥ ⇑(hA.eigenvectorBasis i)) • ⇑(hA.eigenvectorBasis i) := by
    have h := congrArg WithLp.ofLp (hA.eigenvectorBasis.sum_repr (WithLp.toLp 2 x))
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_toLp,
      OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial] using h.symm
  conv_lhs => rw [hx]
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.one_mulVec, hA.mulVec_eigenvectorBasis,
    mul_comm (hA.eigenvalues i + 1), ← smul_smul, add_smul, one_smul]

theorem kqSpec {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (h : HasTwoExceptions G) :
    ∃ u : V → ℝ, ∀ x : V → ℝ, u ⬝ᵥ x = 0 → x ⬝ᵥ (kqM G *ᵥ x) = 0 → kqM G *ᵥ x = 0 := by
  have hA : (G.adjMatrix ℝ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  obtain ⟨r, s, hr, hs, he⟩ := h
  obtain ⟨i, hi⟩ := kqASole hA.eigenvalues hr hs he
  refine ⟨⇑(hA.eigenvectorBasis i), ?_⟩
  intro x hx hq
  let c : V → ℝ := fun j => x ⬝ᵥ ⇑(hA.eigenvectorBasis j)
  have hci : c i = 0 := (dotProduct_comm _ _).trans hx
  have hnn : ∀ j ∈ univ, 0 ≤ (hA.eigenvalues j + 1) * c j ^ 2 := by
    intro j _
    by_cases hji : j = i
    · simp [hji, hci]
    · exact mul_nonneg (hi j hji) (sq_nonneg _)
  have hsum : ∑ j, (hA.eigenvalues j + 1) * c j ^ 2 = 0 := by
    rw [kqM, kqAExpand hA, dotProduct_sum] at hq
    simpa only [c, dotProduct_smul, smul_eq_mul, mul_assoc, sq] using hq
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
  rw [kqM, kqAExpand hA]
  apply Finset.sum_eq_zero
  intro j hj
  have hz : (hA.eigenvalues j + 1) * c j = 0 := by
    rcases mul_eq_zero.mp (hall j hj) with h₁ | h₂
    · exact mul_eq_zero_of_left h₁ _
    · exact mul_eq_zero_of_right _ (sq_eq_zero_iff.mp h₂)
  exact smul_eq_zero_of_left hz _

theorem kqMatch {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Finset V}
    (hc : G.IsClique (C : Set V)) (u : V → ℝ)
    (hu : ∀ x : V → ℝ, u ⬝ᵥ x = 0 → x ⬝ᵥ (kqM G *ᵥ x) = 0 → kqM G *ᵥ x = 0) :
    kqRigidity G C := by
  rintro v hv ⟨a, ha, hva⟩ ⟨b, hb, hvb⟩ i hi j hj hij w hw
  let d (s t : V) : V → ℝ := Pi.single s 1 - Pi.single t 1
  have hmul (s t r : V) :
      (kqM G *ᵥ d s t) r = kqM G r s - kqM G r t := by
    simp only [d, mulVec_sub, mulVec_single_one, Pi.sub_apply, col_apply]
  have hin {s t : V} (hs : s ∈ C) (ht : t ∈ C) : kqM G s t = 1 := by
    by_cases he : s = t
    · subst t
      simp [kqM, SimpleGraph.adjMatrix_apply]
    · have had : G.Adj s t := hc hs ht he
      simp [kqM, SimpleGraph.adjMatrix_apply, had, he]
  have hout {r s : V} (hr : r ∉ C) (hs : s ∈ C) :
      kqM G r s = if G.Adj r s then 1 else 0 := by
    have he : r ≠ s := by rintro rfl; exact hr hs
    simp [kqM, SimpleGraph.adjMatrix_apply, he]
  have hzero {s t r : V} (hs : s ∈ C) (ht : t ∈ C) (hr : r ∈ C) :
      (kqM G *ᵥ d s t) r = 0 := by rw [hmul, hin hr hs, hin hr ht, sub_self]
  have hquad {s t r q : V} (hs : s ∈ C) (ht : t ∈ C) (hr : r ∈ C) (hq : q ∈ C) :
      d s t ⬝ᵥ (kqM G *ᵥ d r q) = 0 := by
    change (Pi.single s 1 - Pi.single t 1) ⬝ᵥ (kqM G *ᵥ d r q) = 0
    rw [sub_dotProduct, single_dotProduct, single_dotProduct,
      hzero hr hq hs, hzero hr hq ht, sub_self]
  let z := (u a - u b) • d i j - (u i - u j) • d a b
  have hz : kqM G *ᵥ z = 0 := by
    apply hu
    · simp only [z, d, dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul]
      ring
    · simp only [z, mulVec_sub, mulVec_smul, sub_dotProduct, smul_dotProduct,
        dotProduct_sub, dotProduct_smul, hquad hi hj hi hj, hquad hi hj ha hb,
        hquad ha hb hi hj, hquad ha hb ha hb, smul_zero, sub_self]
  have he : u i = u j := by
    have hc' := congrFun hz v
    simp only [z, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hmul, hout hv hi, hout hv hj, hout hv ha, hout hv hb, Pi.zero_apply] at hc'
    symm
    simpa [hij, hva, hvb, sub_eq_zero] using hc'
  have hd : kqM G *ᵥ d i j = 0 :=
    hu _ (by simp [d, dotProduct_sub, he]) (hquad hi hj hi hj)
  have h := congrFun hd w
  rw [hmul, hout hw hi, hout hw hj, Pi.zero_apply] at h
  by_cases hi' : G.Adj w i <;> by_cases hj' : G.Adj w j <;> simp [hi', hj'] at h ⊢

theorem kqCMiss {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Finset V}
    (hc : G.IsMaximumClique C) {v : V} (hv : v ∉ C) : ∃ b ∈ C, ¬ G.Adj v b := by
  by_contra! h
  have hi : G.IsClique (↑(insert v C) : Set V) := by
    rw [Finset.coe_insert]
    exact hc.isClique.insert (fun b hb _ => h b hb)
  have hle := hc.maximum _ hi
  rw [card_insert_of_notMem hv] at hle
  omega

theorem kqCPartition {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Finset V}
    (hb : ¬ G.IsBipartite) (hc : G.IsMaximumClique C) (hr : kqRigidity G C) :
    ∃ P : V → Prop, (∃ a ∈ C, P a) ∧ (∃ b ∈ C, ¬ P b) ∧
      ∀ i ∈ C, ∀ j ∈ C, (P i ↔ P j) → ∀ w, w ∉ C → (G.Adj w i ↔ G.Adj w j) := by
  by_cases h : ∃ v, v ∉ C ∧ ∃ a ∈ C, G.Adj v a
  · obtain ⟨v, hv, ha⟩ := h
    have hm := kqCMiss hc hv
    exact ⟨G.Adj v, ha, hm, hr v hv ha hm⟩
  · have hne : G ≠ ⊥ := fun hbot => hb (hbot.symm ▸ SimpleGraph.IsBipartite.bot V)
    obtain ⟨x, y, hxy⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hne
    have hpair : G.IsClique (↑({x,y} : Finset V) : Set V) := by
      rw [Finset.coe_insert, Finset.coe_singleton]
      exact SimpleGraph.isClique_pair.mpr (fun _ => hxy)
    have hcard := hc.maximum _ hpair
    rw [Finset.card_pair hxy.ne] at hcard
    obtain ⟨a, ha, b, hb', hab⟩ := Finset.one_lt_card.mp hcard
    refine ⟨(a = ·), ⟨a, ha, rfl⟩, ⟨b, hb', hab⟩, ?_⟩
    intro i hi j hj _ w hw
    exact ⟨fun he => (h ⟨w, hw, i, hi, he⟩).elim, fun he => (h ⟨w, hw, j, hj, he⟩).elim⟩

theorem kqComb {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Finset V}
    (hb : ¬ G.IsBipartite) (hc : G.IsMaximumClique C) (hr : kqRigidity G C) :
    ∃ X Y : Finset V, X.Nonempty ∧ Y.Nonempty ∧ X ∪ Y = C ∧ Disjoint X Y ∧
      ∀ v : V, v ∉ C →
        (G.neighborSet v ∩ (C : Set V) = (X : Set V)) ∨
        (G.neighborSet v ∩ (C : Set V) = (Y : Set V)) ∨
        (G.neighborSet v ∩ (C : Set V) = ∅) := by
  obtain ⟨P, ⟨a,ha,hpa⟩, ⟨b,hb',hpb⟩, hp⟩ := kqCPartition hb hc hr
  refine ⟨C.filter P, C.filter (fun x => ¬ P x), ⟨a, mem_filter.mpr ⟨ha,hpa⟩⟩,
    ⟨b, mem_filter.mpr ⟨hb',hpb⟩⟩, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_union, mem_filter]
    tauto
  · exact Finset.disjoint_left.mpr fun _ hx hy => (mem_filter.mp hy).2 (mem_filter.mp hx).2
  intro v hv
  by_cases h : ∃ i ∈ C, G.Adj v i
  · obtain ⟨i,hi,hvi⟩ := h
    obtain ⟨j,hj,hvj⟩ := kqCMiss hc hv
    have hdiff : ¬ (P i ↔ P j) := fun e => hvj ((hp i hi j hj e v hv).mp hvi)
    have hsame (x : V) (hx : x ∈ C) : G.Adj v x ↔ (P i ↔ P x) := by
      refine ⟨fun h' => ?_, fun e => (hp i hi x hx e v hv).mp hvi⟩
      have hxj : ¬ (P x ↔ P j) := fun e => hvj ((hp x hx j hj e v hv).mp h')
      tauto
    by_cases hpi : P i
    · left
      ext x
      by_cases hx : x ∈ C
      · simp [SimpleGraph.mem_neighborSet, hx, hsame x hx, hpi]
      · simp [hx]
    · right
      left
      ext x
      by_cases hx : x ∈ C
      · simp [SimpleGraph.mem_neighborSet, hx, hsame x hx, hpi]
      · simp [hx]
  · right
    right
    exact Set.eq_empty_of_forall_notMem fun i hi => h ⟨i, hi.2, hi.1⟩

-- [REPAIR] L650-660 uses a maximum-cardinality clique, with the minimum outgoing-edge tie-breaker. The proof works uniformly over all maximum cliques and does not need this tie-breaker.
-- For L666-677 we give a direct spectral argument. On the clique the entries of A+I are all one. Its unique negative direction forces all outside adjacency patterns to respect the same partition.
theorem prove_claim_1 : claim_1 := by
  intro V _ _ G C hg hb hc _
  obtain ⟨u,hu⟩ := kqSpec hg.2
  exact kqComb hb hc (kqMatch hc.1 u hu)

end Sub.S11071
