import Mathlib
import Audit.A3329

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11045

open Audit.A3329 Finset Filter Topology
open scoped Classical

def jvActive (U : EFH) : EFH := U.filter fun e => ∃ f ∈ U, f ≠ e ∧ Disjoint e f

abbrev JvX (H : EFH) (n : ℕ) := (↥H ⊕ Fin (2*n - H.card))

def jvG (H : EFH) (n : ℕ) : SimpleGraph (JvX H n) where
  Adj a b := a ≠ b ∧ ∀ e f : ↥H, a = Sum.inl e → b = Sum.inl f → Disjoint e.val f.val
  symm := by
    constructor; intro a b h
    exact ⟨Ne.symm h.1, fun e f he hf => (h.2 f e hf he).symm⟩
  loopless := by exact ⟨fun a h => h.1 rfl⟩

theorem jvClPair {V : Type} [Fintype V] {G : SimpleGraph V} (M : G.Subgraph)
    (hm : M.IsPerfectMatching) (n : ℕ) (h : Fintype.card V = 2*n) :
    ∃ p : V → Fin n, ∀ x y, x ≠ y → p x = p y → M.Adj x y := by
  have hd := SimpleGraph.Subgraph.isPerfectMatching_iff_forall_degree.mp hm
  have he := M.spanningCoe.sum_degrees_eq_twice_card_edges
  rw [← M.spanningCoe.card_edgeSet, ← Nat.card_eq_fintype_card,
    M.edgeSet_spanningCoe, Nat.card_eq_fintype_card] at he
  simp only [SimpleGraph.Subgraph.degree_spanningCoe, hd, sum_const, card_univ,
    smul_eq_mul, mul_one, h] at he
  have hc : Fintype.card M.edgeSet = n := by omega
  let idx := Fintype.equivFinOfCardEq hc
  let edge : V → M.edgeSet := fun x => hm.1.toEdge ⟨x, hm.2 x⟩
  refine ⟨fun x => idx (edge x), ?_⟩
  intro x y hxy hidx
  have heq : edge x = edge y := idx.injective hidx
  have hx : x ∈ (edge x).val := hm.1.mem_coe_toEdge (hm.2 x)
  have hy : y ∈ (edge y).val := hm.1.mem_coe_toEdge (hm.2 y)
  rw [← heq] at hy
  have hmem := (edge x).property
  rw [(Sym2.mem_and_mem_iff hxy).mp ⟨hx, hy⟩] at hmem
  exact hmem

theorem jvColor (H : EFH) (n : ℕ) (h : H.card ≤ 2*n)
    (M : (jvG H n).Subgraph) (hm : M.IsPerfectMatching) :
    doubleH H n := by
  have hcard : Fintype.card (JvX H n) = 2*n := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨p, hp⟩ := jvClPair M hm n hcard
  let c := fun e : EFV => if he : e ∈ H then (p (Sum.inl ⟨e, he⟩)).val else 0
  have hadj : ∀ e (he : e ∈ H) f (hf : f ∈ H), e ≠ f → c e = c f →
      M.Adj (Sum.inl ⟨e, he⟩) (Sum.inl ⟨f, hf⟩) := by
    intro e he f hf hef hc
    apply hp
    · exact fun h' => hef (congrArg Subtype.val (Sum.inl.inj h'))
    · apply Fin.ext
      simpa only [c, dite_eq_left he, dite_eq_left hf] using hc
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · intro e he f hf hef hdis hc
    exact hdis ((M.adj_sub (hadj e he f hf hef hc)).2 _ _ rfl rfl)
  · intro e he
    simp only [c, dite_eq_left he]
    exact Fin.isLt _
  · intro i
    let T := H.filter fun e => c e = i
    change T.card ≤ 2
    rcases T.eq_empty_or_nonempty with ht | ⟨e, he⟩
    · simp [ht]
    obtain ⟨heH, hei⟩ := mem_filter.mp he
    have hrest : (T.erase e).card ≤ 1 := by
      apply card_le_one.mpr
      intro f hf g hg
      obtain ⟨hfe, hf'⟩ := mem_erase.mp hf
      obtain ⟨hge, hg'⟩ := mem_erase.mp hg
      obtain ⟨hfH, hfi⟩ := mem_filter.mp hf'
      obtain ⟨hgH, hgi⟩ := mem_filter.mp hg'
      have hv := hm.1.eq_of_adj_left
        (hadj e heH f hfH (Ne.symm hfe) (hei.trans hfi.symm))
        (hadj e heH g hgH (Ne.symm hge) (hei.trans hgi.symm))
      exact congrArg Subtype.val (Sum.inl.inj hv)
    rw [card_erase_of_mem he] at hrest
    omega

theorem jvTuComponent {X Y : Type} [Finite X] [Fintype Y] (G : SimpleGraph X)
    (i : Y → X) (hi : Function.Injective i) (ha : ∀ y, ∃ z, G.Adj (i y) z)
    (c : G.ConnectedComponent) :
    3 * (if Odd c.supp.ncard then 1 else 0) +
      2 * (univ.filter fun y => G.connectedComponentMk (i y) = c).card ≤ 3 * c.supp.ncard := by
  let A := univ.filter fun y => G.connectedComponentMk (i y) = c
  have hle : A.card ≤ c.supp.ncard := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hi]
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (mem_filter.mp hy).2
  have hactive : 0 < A.card → 1 < c.supp.ncard := by
    intro hp
    obtain ⟨y, hy⟩ := card_pos.mp hp
    obtain ⟨z, hz⟩ := ha y
    have hyc : i y ∈ c.supp := (mem_filter.mp hy).2
    exact Set.one_lt_ncard_iff_nontrivial.mpr ⟨i y, hyc, z, (c.mem_supp_congr_adj hz).mp hyc, hz.ne⟩
  change 3 * (if Odd c.supp.ncard then 1 else 0) + 2 * A.card ≤ 3 * c.supp.ncard
  split
  · rename_i hodd
    obtain ⟨k, hk⟩ := hodd
    omega
  · omega

theorem jvTuBound {X Y : Type} [Finite X] [Fintype Y] (G : SimpleGraph X)
    (i : Y → X) (hi : Function.Injective i) (ha : ∀ y, ∃ z, G.Adj (i y) z) :
    3 * G.oddComponents.ncard + 2 * Fintype.card Y ≤ 3 * Nat.card X := by
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hodd : (∑ c : G.ConnectedComponent, if Odd c.supp.ncard then 1 else 0) =
      G.oddComponents.ncard := by
    rw [← card_filter, ← Set.ncard_coe_finset, coe_filter_univ]
  have hfiber : (∑ c : G.ConnectedComponent,
      (univ.filter fun y => G.connectedComponentMk (i y) = c).card) = Fintype.card Y := by
    rw [sum_card_fiberwise_eq_card_filter univ univ (fun y => G.connectedComponentMk (i y))]
    simp
  have hs := sum_le_sum (s := univ) (fun c _ => jvTuComponent G i hi ha c)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hodd, hfiber,
    G.sum_connectedComponent_ncard_supp] at hs
  exact hs

theorem jvTuUniversal {X : Type} [Finite X] (G : SimpleGraph X) (u : X)
    (hu : ∀ x, x ≠ u → G.Adj x u) (m n : ℕ) (hc : m + Nat.card X = 2*n) :
    G.oddComponents.ncard ≤ m := by
  have hr (x : X) : G.Reachable x u := by
    by_cases h : x = u
    · subst x; exact SimpleGraph.Reachable.rfl
    · exact (hu x h).reachable
  have hpre : G.Preconnected := fun x y => (hr x).trans (hr y).symm
  let : Subsingleton G.ConnectedComponent := hpre.subsingleton_connectedComponent
  have hb := Set.ncard_le_one_of_subsingleton G.oddComponents
  by_contra! hbad
  have ho : Odd G.oddComponents.ncard := by
    rw [show G.oddComponents.ncard = 1 by omega]
    exact odd_one
  obtain ⟨k, hk⟩ := (SimpleGraph.odd_ncard_oddComponents G).mp ho
  omega

theorem jvTuLeft {X : Type} [Finite X] (G : SimpleGraph X) (U : EFH) (i : ↥U → X)
    (hi : Function.Bijective i)
    (ha : ∀ e f : ↥U, e ≠ f → Disjoint e.val f.val → G.Adj (i e) (i f))
    (m n : ℕ) (hc : m + Nat.card X = 2*n) (hU : 3*U.card ≤ 3*n + (jvActive U).card) :
    G.oddComponents.ncard ≤ m := by
  let a : ↥(jvActive U) → ↥U := fun e => ⟨e.val, (mem_filter.mp e.property).1⟩
  have hactive (e : ↥(jvActive U)) : ∃ z, G.Adj (i (a e)) z := by
    obtain ⟨f, hf, hne, hd⟩ := (mem_filter.mp e.property).2
    exact ⟨i ⟨f, hf⟩, ha _ _ (fun h => hne (congrArg Subtype.val h).symm) hd⟩
  have hinj : Function.Injective a := fun _ _ h => Subtype.ext (congrArg (fun e : ↥U => e.val) h)
  have hb := jvTuBound G (fun e => i (a e)) (hi.1.comp hinj) hactive
  rw [Fintype.card_coe] at hb
  have hcard : U.card = Nat.card X := by
    rw [← Nat.card_congr (Equiv.ofBijective i hi), Nat.card_eq_fintype_card, Fintype.card_coe]
  omega

theorem jvTuLeftAdj (H : EFH) (n : ℕ) (e f : ↥H) (hne : e.val ≠ f.val)
    (hd : Disjoint e.val f.val) : (jvG H n).Adj (Sum.inl e) (Sum.inl f) := by
  refine ⟨fun h => hne (congrArg Subtype.val (Sum.inl.inj h)), ?_⟩
  rintro u v hu hv
  cases hu
  cases hv
  exact hd

theorem jvTutte (H : EFH) (n : ℕ)
    (hc : ∀ U ⊆ H, 3*U.card ≤ 3*n + (jvActive U).card) :
    ∃ M : (jvG H n).Subgraph, M.IsPerfectMatching := by
  have hsize : Nat.card (JvX H n) = 2*n := by
    have h₁ := hc H (Subset.refl H)
    have h₂ : (jvActive H).card ≤ H.card := card_le_card (filter_subset _ _)
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega
  apply SimpleGraph.tutte.mpr
  intro s
  let J := (⊤ : (jvG H n).Subgraph).deleteVerts s
  change ¬ s.ncard < J.coe.oddComponents.ncard
  apply not_lt.mpr
  have hsum : s.ncard + Nat.card J.verts = 2*n := by
    rw [Nat.card_coe_set_eq, show J.verts = sᶜ by ext; simp [J]]
    exact (Set.ncard_add_ncard_compl s).trans hsize
  have hadj (x y : J.verts) (h : (jvG H n).Adj x.val y.val) : J.coe.Adj x y :=
    SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨x.property.1, x.property.2, y.property.1, y.property.2, h⟩
  by_cases hright : ∃ r : Fin (2*n - H.card), Sum.inr r ∉ s
  · obtain ⟨r, hr⟩ := hright
    let u : J.verts := ⟨Sum.inr r, Set.mem_univ _, hr⟩
    refine jvTuUniversal J.coe u ?_ s.ncard n hsum
    intro x hx
    refine hadj x u ⟨fun he => hx (Subtype.ext he), ?_⟩
    intro e f _ he
    cases he
  · let U := H.filter fun e => ∃ h : e ∈ H, Sum.inl (⟨e, h⟩ : ↥H) ∉ s
    have hU : U ⊆ H := filter_subset _ _
    let t : ↥U → ↥H := fun e => ⟨e.val, hU e.property⟩
    have ht (e : ↥U) : Sum.inl (t e) ∉ s := by
      obtain ⟨_, he⟩ := (mem_filter.mp e.property).2
      exact he
    let i : ↥U → J.verts := fun e => ⟨Sum.inl (t e), Set.mem_univ _, ht e⟩
    have hi : Function.Bijective i := by
      constructor
      · intro x y hxy
        have he : (Sum.inl (t x) : JvX H n) = Sum.inl (t y) :=
          congrArg (fun z : J.verts => z.val) hxy
        exact Subtype.ext (congrArg (fun e : ↥H => e.val) (Sum.inl.inj he))
      · rintro ⟨e | r, _, hx⟩
        · exact ⟨⟨e.val, mem_filter.mpr ⟨e.property, e.property, hx⟩⟩, rfl⟩
        · exact (hright ⟨r, hx⟩).elim
    refine jvTuLeft J.coe U i hi ?_ s.ncard n hsum (hc U hU)
    intro e f hne hd
    exact hadj _ _ (jvTuLeftAdj H n (t e) (t f) (fun h => hne (Subtype.ext h)) hd)

theorem jvRank {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (d : ι → ℝ) (b : ℝ) (hb : 0 < b) (hd : ∀ i, b ≤ d i) :
    ((Fintype.card ι : ℝ) - (A.rank : ℝ)) * b^2 ≤
      ∑ i, ∑ j, (A i j - if i = j then d i else 0)^2 := by
  let K := LinearMap.ker A.toEuclideanLin
  have hdim : A.rank + Module.finrank ℝ K = Fintype.card ι := by
    have hr : A.rank = Module.finrank ℝ (LinearMap.range A.toEuclideanLin) := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.rank_eq_finrank_range_toLin
        A (EuclideanSpace.basisFun ι ℝ).toBasis (EuclideanSpace.basisFun ι ℝ).toBasis]
    rw [hr, show K = LinearMap.ker A.toEuclideanLin from rfl,
      LinearMap.finrank_range_add_finrank_ker, finrank_euclideanSpace]
  let u := stdOrthonormalBasis ℝ K
  let x : Fin (Module.finrank ℝ K) → EuclideanSpace ℝ ι := fun t => (u t).val
  have ho : Orthonormal ℝ x := u.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hker (t) (i : ι) : ∑ j, A i j * x t j = 0 := by
    have h : A.toEuclideanLin (x t) = 0 := LinearMap.mem_ker.mp (u t).property
    exact congrArg (fun v : EuclideanSpace ℝ ι => v i) h
  let r : ι → EuclideanSpace ℝ ι := fun i =>
    WithLp.toLp 2 (fun j => A i j - if i = j then d i else 0)
  have hinner (i) (t) : inner ℝ (x t) (r i) = -(d i * x t i) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [r, Pi.star_apply, star_trivial, sub_mul, sum_sub_distrib,
      ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    rw [hker, zero_sub]
  have hrow (i) : (∑ t, (d i * x t i)^2) ≤ ‖r i‖^2 := by
    simpa only [hinner, norm_neg, Real.norm_eq_abs, sq_abs] using
      ho.sum_inner_products_le (r i) (s := univ)
  calc
    _ = ∑ _t : Fin (Module.finrank ℝ K), b^2 := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← hdim, Nat.cast_add, add_sub_cancel_left]
    _ = ∑ t, ∑ i, b^2 * (x t i)^2 := by
      refine sum_congr rfl fun t _ => ?_
      rw [← mul_sum, ← EuclideanSpace.real_norm_sq_eq, ho.norm_eq_one, one_pow, mul_one]
    _ ≤ ∑ t, ∑ i, (d i * x t i)^2 := by
      refine sum_le_sum fun t _ => sum_le_sum fun i _ => ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le (hd i) _) (sq_nonneg _)
    _ = ∑ i, ∑ t, (d i * x t i)^2 := sum_comm
    _ ≤ ∑ i, ‖r i‖^2 := sum_le_sum fun i _ => hrow i
    _ = _ := by simp only [EuclideanSpace.real_norm_sq_eq, r]

noncomputable def jvInc (V : EFV) (U : EFH) : Matrix (↥U) (↥V) ℝ :=
  Matrix.of fun e i => if i.val ∈ e.val then 1 else 0

theorem jvGram (V : EFV) (U : EFH) (hs : onV V U) (e f : ↥U) :
    (∑ i : ↥V, jvInc V U e i * jvInc V U f i) = ((e.val ∩ f.val).card : ℝ) := by
  have h : V.filter (fun i => i ∈ e.val ∩ f.val) = e.val ∩ f.val := by
    rw [filter_mem_eq_inter]
    exact
      (inter_eq_right.mpr ((inter_subset_left).trans (hs _ e.property)))
  calc
    _ = ∑ i : ↥V, if i.val ∈ e.val ∩ f.val then (1:ℝ) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      simp only [jvInc, Matrix.of_apply, mem_inter]; split_ifs <;> norm_num <;> tauto
    _ = _ := by
      rw [← sum_subtype V (p := fun i => i ∈ V) (fun _ => Iff.rfl)
        (fun i => if i ∈ e.val ∩ f.val then (1:ℝ) else 0), ← sum_filter, h]
      simp

noncomputable def jvT (U : EFH) (e : ↥U) : ℝ := if e.val ∈ jvActive U then 1 else 0

theorem jvTsum (U : EFH) : ∑ e : ↥U, jvT U e = ((jvActive U).card : ℝ) := by
  unfold jvT
  rw [← sum_subtype U (p := fun e => e ∈ U) (fun _ => Iff.rfl)
    (fun e => if e ∈ jvActive U then (1:ℝ) else 0), ← sum_filter, filter_mem_eq_inter,
    inter_eq_right.mpr (show jvActive U ⊆ U from filter_subset _ _)]
  simp

noncomputable def jvA (U : EFH) : Matrix (↥U) (↥U) ℝ :=
  Matrix.of fun e f => ((e.val ∩ f.val).card : ℝ) - 1 + jvT U e * jvT U f/2

theorem jvRankUpper (V : EFV) (U : EFH) (hs : onV V U) :
    (jvA U).rank ≤ V.card + 2 := by
  let B : Matrix (↥U) (↥V ⊕ Bool) ℝ :=
    Matrix.of fun e i => Sum.elim (jvInc V U e) (fun b => if b then -1 else jvT U e) i
  let C : Matrix (↥V ⊕ Bool) (↥U) ℝ :=
    Matrix.of fun i e => Sum.elim (jvInc V U e) (fun b => if b then 1 else jvT U e/2) i
  have h : jvA U = B * C := by
    ext e f
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [jvA, B, C, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, ite_true, Bool.false_eq_true,
      ite_false, jvGram V U hs]; ring
  rw [h]
  exact (Matrix.rank_mul_le_left B C).trans (B.rank_le_card_width.trans (by simp))

theorem jvPair (U : EFH) (hl : linearH U) (e f : ↥U) (hne : e ≠ f) :
    ((e.val ∩ f.val).card : ℝ) = 1 ∨
    ((e.val ∩ f.val).card : ℝ) = 0 ∧ jvT U e = 1 ∧ jvT U f = 1 := by
  have hh := hl _ e.property _ f.property (Subtype.val_injective.ne hne)
  rcases hh.eq_or_lt with h|h
  · exact Or.inl (by exact_mod_cast h)
  have hz : (e.val ∩ f.val).card = 0 := by omega
  have hd := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hz)
  have he : e.val ∈ jvActive U := mem_filter.mpr ⟨e.property, f.val, f.property,
    Subtype.val_injective.ne (Ne.symm hne), hd⟩
  have hf : f.val ∈ jvActive U := mem_filter.mpr ⟨f.property, e.val, e.property,
    Subtype.val_injective.ne hne, hd.symm⟩
  exact Or.inr ⟨by exact_mod_cast hz, by simp [jvT,he], by simp [jvT,hf]⟩

theorem jvFrob (U : EFH) (hl : linearH U) (e f : ↥U) :
    (jvA U e f - if e = f then (e.val.card:ℝ) - 1 else 0)^2 =
      jvT U e * jvT U f / 4 := by
  simp only [jvA, Matrix.of_apply]
  by_cases h : e = f
  · subst f; simp only [ite_true, inter_self, jvT]; split <;> ring
  rw [ite_eq_right h]
  rcases jvPair U hl e f h with ha | ⟨ha,hb,hc⟩
  · rw [ha]; unfold jvT; split_ifs <;> ring
  · rw [ha,hb,hc]; norm_num

theorem jvDefect (V : EFV) (U : EFH) (hs : onV V U) (hl : linearH U)
    (b : ℝ) (hb : 0 < b) (h : ∀ e ∈ U, b ≤ (e.card:ℝ)-1) :
    ((U.card:ℝ) - V.card - 2) * b^2 ≤ ((jvActive U).card : ℝ)^2 / 4 := by
  have h1 := jvRank (jvA U) (fun e => (e.val.card:ℝ)-1) b hb (fun i => h _ i.property)
  have h2 : ((jvA U).rank:ℝ) ≤ (V.card:ℝ)+2 := by exact_mod_cast jvRankUpper V U hs
  simp only [Fintype.card_coe, jvFrob U hl, ← sum_div, ← mul_sum, ← sum_mul, jvTsum] at h1
  linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg b)]

theorem jvPairs (V : EFV) (U : EFH) (hs : onV V U) (hl : linearH U)
    (b : ℝ) (hb : 0 < b) (h : ∀ e ∈ U, b ≤ (e.card:ℝ)-1) :
    (U.card:ℝ) * b^2 ≤ (V.card:ℝ)^2 := by
  let P := fun e : EFV => (e ×ˢ e).filter (fun p => p.1 ≠ p.2)
  have hd : (U : Set EFV).PairwiseDisjoint P := by
    rw [pairwiseDisjoint_iff]
    rintro e he f hf ⟨⟨i,j⟩,hh⟩
    obtain ⟨a,c⟩ := mem_inter.mp hh
    obtain ⟨ha,hne⟩ := mem_filter.mp a
    have hc := (mem_filter.mp c).1
    obtain ⟨hie,hje⟩ := mem_product.mp ha
    obtain ⟨hif,hjf⟩ := mem_product.mp hc
    by_contra hne'
    exact hne (card_le_one.mp (hl e he f hf hne') i
      (mem_inter.mpr ⟨hie,hif⟩) j (mem_inter.mpr ⟨hje,hjf⟩))
  have hsub : U.biUnion P ⊆ V ×ˢ V := by
    intro p hp
    obtain ⟨e,he,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨hs e he hi,hs e he hj⟩
  have hc := card_le_card hsub
  rw [card_biUnion hd, card_product] at hc
  calc
    _ = ∑ _e ∈ U, b^2 := by simp
    _ ≤ ∑ e ∈ U, ((P e).card:ℝ) := by
      refine sum_le_sum fun e he => ?_
      have ht : (P e).card + e.card = e.card * e.card := by
        have hh : (e ×ˢ e).filter (fun p => ¬ p.1 ≠ p.2) = e.diag := by
          ext ⟨a,c⟩; simp [and_assoc]; aesop
        have hr := card_filter_add_card_filter_not (s := e ×ˢ e) (fun p => p.1 ≠ p.2)
        rw [hh, diag_card,card_product] at hr
        exact hr
      have ht' : ((P e).card:ℝ) + e.card = (e.card:ℝ) * e.card := by exact_mod_cast ht
      nlinarith [h e he]
    _ ≤ _ := by rw [sq]; exact_mod_cast hc

theorem jvSmall (V : EFV) (U : EFH) (hs : onV V U) (hl : linearH U)
    (h : ∀ e ∈ U, 60 < (e.card:ℝ)-1) (ha : (jvActive U).card ≤ 60) :
    U.card ≤ V.card := by
  let A := jvInc V U * (jvInc V U).transpose
  have hA (i j : ↥U) : A i j = ((i.val ∩ j.val).card : ℝ) := by
    simp only [A, Matrix.mul_apply, Matrix.transpose_apply, jvGram V U hs]
  have hzero (x : ↥U → ℝ) (hx : A.mulVecLin x = 0) (hsx : 0 ≤ ∑ i, x i) : x = 0 := by
    have hnonpos : ∀ i ∈ univ, x i ≤ 0 := by
      intro e he
      by_contra! hxe
      obtain ⟨i, _, hi⟩ := exists_max_image univ x ⟨e, he⟩
      have hxi := hxe.trans_le (hi e he)
      have hterm (j : ↥U) :
          (if i = j then ((i.val.card : ℝ)-1) * x i else 0) + x j - jvT U j * x i ≤
            A i j * x j := by
        have ht : 0 ≤ jvT U j * x i := by
          apply mul_nonneg _ hxi.le
          unfold jvT
          split <;> norm_num
        rw [hA]
        by_cases hij : i = j
        · subst j
          rw [ite_eq_left rfl, inter_self]
          linarith only [ht]
        rw [ite_eq_right hij]
        rcases jvPair U hl i j hij with ho | ⟨hz, _, hj⟩
        · rw [ho]
          linarith only [ht]
        · rw [hz, hj]
          linarith only [hi j (mem_univ j)]
      have hrow : ∑ j, A i j * x j = 0 := congrFun hx i
      have hbound := sum_le_sum (s := univ) (fun j _ => hterm j)
      rw [sum_sub_distrib, sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ i),
        ← sum_mul, jvTsum, hrow] at hbound
      have hcard : ((jvActive U).card : ℝ) ≤ 60 := by exact_mod_cast ha
      have hlt := mul_lt_mul_of_pos_right (hcard.trans_lt (h _ i.property)) hxi
      linarith only [hbound, hlt, hsx]
    have heq := (sum_nonpos hnonpos).antisymm hsx
    funext i
    exact (sum_eq_zero_iff_of_nonpos hnonpos).mp heq i (mem_univ i)
  have hinj : Function.Injective A.mulVecLin := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    rcases le_total 0 (∑ i, x i) with hp | hn
    · exact hzero x hx hp
    · have hm := hzero (-x) (by rw [map_neg, hx, neg_zero])
        (by simpa only [Pi.neg_apply, sum_neg_distrib, neg_nonneg] using hn)
      exact neg_eq_zero.mp hm
  have hr : A.rank = U.card := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj]
    simp
  rw [← hr]
  exact (Matrix.rank_mul_le_left _ _).trans ((jvInc V U).rank_le_card_width.trans (by simp))

theorem jvAr (n m q b : ℝ) (hn : 1000000 ≤ n) (hb : 98*n ≤ 100*b^2)
    (hm : m*b^2 ≤ n^2) (hq : 60 ≤ q) (hqm : q ≤ m)
    (hd : (m-n-2)*b^2 ≤ q^2/4) : 3*m ≤ 3*n + q := by
  have hb2 : 0 < b^2 := by linarith only [hb, hn]
  have hn2 := pow_le_pow_left₀ (by linarith only [hn] : 0 ≤ 98*n) hb 2
  have hq2 : q ≤ 11/10*b^2 := by
    apply le_of_mul_le_mul_right _ hb2
    linarith only [mul_le_mul_of_nonneg_right hqm hb2.le, hm, hn2, sq_nonneg (b^2)]
  have hq3 := mul_le_mul_of_nonneg_right hq2 (by linarith only [hq] : 0 ≤ q)
  apply le_of_mul_le_mul_right _ hb2
  linarith only [hd, hq3, mul_le_mul_of_nonneg_right hq hb2.le, hb2]

theorem jvMain (V : EFV) (H : EFH) (hs : onV V H) (hl : linearH H)
    (hn : (1000000:ℝ) ≤ V.card) (b : ℝ) (hb : 60 < b)
    (hb' : 98*(V.card:ℝ) ≤ 100*b^2) (h : ∀ e ∈ H, b ≤ (e.card:ℝ)-1) : doubleH H V.card := by
  have hc : ∀ U ⊆ H, 3*U.card ≤ 3*V.card + (jvActive U).card := by
    intro U hu
    have hs' : onV V U := fun e he => hs e (hu he)
    have hl' : linearH U := fun e he f hf => hl e (hu he) f (hu hf)
    have h' := fun e (he : e ∈ U) => h e (hu he)
    by_cases ha : (jvActive U).card ≤ 60
    · have hh := jvSmall V U hs' hl' (fun e he => hb.trans_le (h' e he)) ha
      omega
    have hm := jvPairs V U hs' hl' b (by linarith) h'
    have hd := jvDefect V U hs' hl' b (by linarith) h'
    have ht := jvAr V.card U.card (jvActive U).card b hn hb' hm
      (by exact_mod_cast (by omega : 60 ≤ (jvActive U).card))
      (by exact_mod_cast (card_filter_le U _)) hd
    exact_mod_cast ht
  have h0 := hc H (Subset.refl _)
  have h1 : (jvActive H).card ≤ H.card := card_filter_le ..
  obtain ⟨M, hm⟩ := jvTutte H V.card hc
  exact jvColor H V.card (by omega) M hm

-- [NOTE] Lemma 5.1. A constant monotone threshold suffices. The proof goes through the rank of a centered incidence product and Tutte's theorem for the graph of disjoint edge pairs with extra universal vertices.
theorem prove_claim_11 : claim_11 := by
  refine ⟨fun _ => 1/1000000, ⟨fun _ _ => by norm_num [posUnit], fun _ _ _ _ _ => le_rfl⟩, ?_⟩
  intro N δ hN hδ V hV H hs hl h
  have hpos : 0 < (N:ℝ) := by simpa only [one_div, inv_pos] using hN.1.1
  have hN' : 1/(N:ℝ) ≤ 1/1000000 := hN.2.2
  have hn : (1000000:ℝ) ≤ V.card :=
    le_trans (by linarith [(div_le_iff₀ hpos).mp hN']) (by exact_mod_cast hV : (N:ℝ) ≤ V.card)
  have hd : δ ≤ 1/1000000 := hδ.2.2
  let s := Real.sqrt (V.card:ℝ)
  have he : s^2 = (V.card:ℝ) := Real.sq_sqrt (by positivity)
  have hp : 0 ≤ s := Real.sqrt_nonneg _
  have hs' : 1000 ≤ s := by nlinarith
  apply jvMain V H hs hl hn ((99/100)*s) (by linarith) (by nlinarith [sq_nonneg s])
  intro e hmem
  have he' : (1-δ)*s ≤ (e.card:ℝ) := h e hmem
  nlinarith

end Sub.S11045
