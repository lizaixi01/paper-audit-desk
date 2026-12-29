import Mathlib
import Audit.A3636
import Audit.A3636s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s22

open Audit.A3636 Audit.A3636s22 SimpleGraph Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V]

theorem char_iff (A B : Matrix V V ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    rdSimilar A B ↔ A.charpoly = B.charpoly := by
  constructor
  · rintro ⟨U,W,_,h,rfl⟩
    rw [charpoly_mul_comm _ W,← Matrix.mul_assoc,h,Matrix.one_mul]
  · intro h
    have he := (hA.eigenvalues_eq_eigenvalues_iff hB).mpr h
    let U : Matrix V V ℝ := hA.eigenvectorUnitary
    let W : Matrix V V ℝ := hB.eigenvectorUnitary
    have u₁ : star U * U = 1 := hA.eigenvectorUnitary.property.1
    have u₂ : U * star U = 1 := hA.eigenvectorUnitary.property.2
    have w₁ : star W * W = 1 := hB.eigenvectorUnitary.property.1
    have w₂ : W * star W = 1 := hB.eigenvectorUnitary.property.2
    let D := diagonal ((RCLike.ofReal ∘ hA.eigenvalues) : V → ℝ)
    have e₁ : A = U * D * star U := hA.spectral_theorem
    have e₂ : B = W * D * star W := by
      unfold D
      rw [he]
      exact hB.spectral_theorem
    refine ⟨W * star U,U * star W,?_,?_,?_⟩
    · rw [← Matrix.mul_assoc,Matrix.mul_assoc W,u₁,Matrix.mul_one,w₂]
    · rw [← Matrix.mul_assoc,Matrix.mul_assoc U,w₁,Matrix.mul_one,u₂]
    · calc
        _ = W * (star U * U) * D * (star U * U) * star W := by rw [e₁];simp only [Matrix.mul_assoc]
        _ = B := by rw [u₁,Matrix.mul_one,Matrix.mul_one,e₂]

theorem dart_count (G : SimpleGraph V) [DecidableRel G.Adj] :
    (univ.filter (fun p : V × V => G.Adj p.1 p.2)).card = 2 * Nat.card G.edgeSet := by
  let F : G.Dart ≃ ↥(univ.filter (fun p : V × V => G.Adj p.1 p.2)) := {
    toFun d := ⟨d.toProd,mem_filter.mpr ⟨mem_univ _,d.adj⟩⟩
    invFun p := ⟨p.1,(mem_filter.mp p.2).2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have h := Fintype.card_congr F
  rw [G.dart_card_eq_twice_card_edges,Fintype.card_coe] at h
  rw [← h,Nat.card_coe_set_eq,← G.coe_edgeFinset,Set.ncard_coe_finset]

theorem conn_walk {A : Matrix V V ℝ} {E : V → V → Prop} (adj : ∀ x y, A x y ≠ 0 ↔ E x y)
    (x y : V) : y ∈ rdComp A x ↔ Relation.ReflTransGen E x y := by
  constructor
  · rintro ⟨n,k,t,w⟩
    induction w with
    | stop _ => exact .refl
    | step edge _ ih => exact .head ((adj _ _).mp edge) ih
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨_,_,_,rdWalk.stop _⟩
    | head he _ ih =>
      obtain ⟨_,_,_,w⟩ := ih
      exact ⟨_,_,_,rdWalk.step ((adj _ _).mpr he) w⟩

-- A nonempty induced forest has a vertex of degree at most one.
theorem has_leaf (G : SimpleGraph V) (ha : G.IsAcyclic) [Nonempty V] :
    ∃ x, ∀ y z, G.Adj x y → G.Adj x z → y = z := by
  classical
  have hbound := ha.ncard_edgeSet_add_one_le_card
  rw [← G.coe_edgeFinset,Set.ncard_coe_finset,Nat.card_eq_fintype_card] at hbound
  have hx : ∃ x : V, G.degree x ≤ 1 := by
    by_contra! h
    have hsum : ∑ _ : V, (2 : ℕ) ≤ ∑ x, G.degree x :=
      sum_le_sum fun x _ => h x
    rw [sum_const,card_univ,smul_eq_mul,G.sum_degrees_eq_twice_card_edges] at hsum
    omega
  obtain ⟨x,hx⟩ := hx
  rw [← G.card_neighborFinset_eq_degree,card_le_one] at hx
  exact ⟨x,fun y z a b => hx _ ((G.mem_neighborFinset _ _).mpr a) _ ((G.mem_neighborFinset _ _).mpr b)⟩

theorem leaf_criterion (A : Matrix V V ℝ) (G : SimpleGraph V)
    (adj : ∀ x y, A x y ≠ 0 ↔ G.Adj x y) : rdForest A ↔ G.IsAcyclic := by
  classical
  constructor
  · intro h
    by_contra hcyc
    obtain ⟨u,p,hp⟩ := not_isAcyclic_iff_exists_isCycle.mp hcyc
    let H := p.toSubgraph.spanningCoe
    have hn : H.support.Nonempty := by
      have hne := hp.ne_nil
      unfold H
      cases p with
      | nil => contradiction
      | @cons _ v _ hv r =>
        refine ⟨u,(mem_support _).mpr ⟨v,?_⟩⟩
        change (Walk.cons hv r).toSubgraph.Adj u v
        apply Subgraph.mem_edgeSet.mp
        rw [Walk.mem_edges_toSubgraph,Walk.edges_cons]
        exact List.mem_cons_self
    obtain ⟨x,hx,hl⟩ := h H.support.toFinset (Set.toFinset_nonempty.mpr hn)
    have hh : (H.neighborSet x).Nonempty := (mem_support _).mp (Set.mem_toFinset.mp hx)
    have ht : (H.neighborSet x).ncard = 2 := hp.isCycles_spanningCoe_toSubgraph hh
    have hle : (H.neighborSet x).ncard ≤ 1 := by
      apply (Set.ncard_le_one_iff (Set.toFinite _)).mpr
      intro y z hy hz
      have by' := (H.mem_neighborSet _ _).mp hy
      have bz := (H.mem_neighborSet _ _).mp hz
      exact hl _ (Set.mem_toFinset.mpr ((H.mem_support).mpr ⟨x,by'.symm⟩))
        _ (Set.mem_toFinset.mpr ((H.mem_support).mpr ⟨x,bz.symm⟩))
        ((adj _ _).mpr (p.toSubgraph.spanningCoe_le by'))
        ((adj _ _).mpr (p.toSubgraph.spanningCoe_le bz))
    omega
  · intro h s hs
    obtain ⟨w,hw⟩ := hs
    letI : Nonempty (↥(s : Set V)) := ⟨⟨w,hw⟩⟩
    obtain ⟨x,hx⟩ := has_leaf _ (h.induce (s : Set V))
    refine ⟨x.val,x.property,?_⟩
    intro y hy z hz hxy hxz
    exact congrArg Subtype.val (hx ⟨y,hy⟩ ⟨z,hz⟩ ((adj _ _).mp hxy) ((adj _ _).mp hxz))

theorem tree_criterion (A : Matrix V V ℝ) (E : V → V → Prop) [DecidableRel E]
    (no : ∀ x, ¬ E x x) (sym : ∀ x y, E x y → E y x)
    (adj : ∀ x y, A x y ≠ 0 ↔ E x y) :
    rdTree A ↔ PaperTree E := by
  let G : SimpleGraph V := ⟨E,⟨sym⟩,⟨no⟩⟩
  letI : DecidableRel G.Adj := inferInstanceAs (DecidableRel E)
  have h : (univ.filter (fun p : V × V => E p.1 p.2)).card = 2 * Nat.card G.edgeSet := dart_count G
  have gt : ∀ x y, y ∈ rdComp A x ↔ G.Reachable x y :=
    fun x y => (conn_walk adj x y).trans (G.reachable_iff_reflTransGen x y).symm
  constructor
  · rintro ⟨hf,hc,hn⟩
    have ht : G.IsTree := ⟨⟨fun x y => (gt x y).mp (hc x y)⟩,(leaf_criterion _ G adj).mp hf⟩
    have he := (isTree_iff_connected_and_card.mp ht).2
    rw [Nat.card_eq_fintype_card (α := V)] at he
    exact ⟨Fintype.card_pos_iff.mpr hn,no,sym,fun x y => (conn_walk adj _ _).mp (hc x y),by omega⟩
  · rintro ⟨hn,_,_,hc,he⟩
    haveI : Nonempty V := Fintype.card_pos_iff.mp hn
    have hv : ∀ x y, y ∈ rdComp A x := fun x y => (conn_walk adj _ _).mpr (hc x y)
    have ht : G.IsTree := isTree_iff_connected_and_card.mpr
      ⟨⟨fun x y => (gt x y).mp (hv x y)⟩,by rw [Nat.card_eq_fintype_card (α := V)];omega⟩
    exact ⟨(leaf_criterion _ G adj).mpr ht.isAcyclic,hv,inferInstance⟩

theorem spectral_bridge (A : Matrix V V ℝ) (g : rdGraph A) :
    rdSimilar A (rdAbs A) ↔ A.charpoly = (rdAbs A).charpoly := by
  apply char_iff
  · ext x y
    simp only [conjTranspose_apply,star_trivial]
    exact g.sym y x
  · ext x y
    simp only [conjTranspose_apply,star_trivial,rdAbs,of_apply]
    exact congrArg abs (g.sym y x)

theorem solution : Audit.A3636.claim_22 ↔ Audit.A3636s22.claim_1 := by
  classical
  constructor
  · intro h V ft de E dec σ ht hs
    let A := PaperSignedAdj E σ
    have ns := ht.2.1
    have sy := ht.2.2.1
    have adj (x y : V) : A x y ≠ 0 ↔ E x y := by
      by_cases he : E x y
      · rcases hs.1 x y he with he'|he' <;> simp [A,PaperSignedAdj,he,he']
      · simp [A,PaperSignedAdj,he]
    have g : rdGraph A := by
      refine ⟨fun x => by simp [A,PaperSignedAdj,ns x],?_,?_⟩
      · intro x y
        by_cases he : E x y
        · simpa [A,PaperSignedAdj,he,sy _ _ he] using hs.2 _ _ he
        · simp [A,PaperSignedAdj,he,mt (sy y x) he]
      · intro x y hxy
        have he := (adj x y).mp hxy
        simpa [A,PaperSignedAdj,he,rdPM] using hs.1 x y he
    have unsigned : PaperUnsignedAdj E = rdAbs A := by
      ext x y
      by_cases he : E x y
      · rcases hs.1 x y he with hh|hh <;>
          simp [PaperUnsignedAdj,rdAbs,A,PaperSignedAdj,he,hh]
      · simp [PaperUnsignedAdj,rdAbs,A,PaperSignedAdj,he]
    rw [unsigned]
    exact (spectral_bridge A g).mp (h V A g ((tree_criterion A E ns sy adj).mpr ht))
  · intro h V ft de A g ht
    let E : V → V → Prop := fun x y => A x y ≠ 0
    have no : ∀ x, ¬ E x x := fun x hx => hx (g.diag x)
    have sy : ∀ x y, E x y → E y x := fun x y hx he => hx ((g.sym x y).trans he)
    have tree := (tree_criterion A E no sy (fun _ _ => Iff.rfl)).mp ht
    have sign : PaperSigning E A := ⟨g.sign,fun x y _ => g.sym x y⟩
    have pos : PaperSignedAdj E A = A := by
      ext x y
      by_cases z : A x y = 0 <;> simp [E,PaperSignedAdj,z]
    have uns : PaperUnsignedAdj E = rdAbs A := by
      ext x y
      by_cases z : A x y = 0
      · simp [E,PaperUnsignedAdj,rdAbs,z]
      · have hs : A x y = 1 ∨ A x y = -1 := g.sign x y z
        rcases hs with he|he <;> simp [E,PaperUnsignedAdj,rdAbs,he]
    have hh := h E A tree sign
    rw [pos,uns] at hh
    exact (spectral_bridge A g).mpr hh

end Sub.S3636s22
