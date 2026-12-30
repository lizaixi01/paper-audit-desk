import Mathlib
import Audit.A3234
import Audit.A3234s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3234s1

open SimpleGraph Finset Audit.A3234 Audit.A3234s1
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

private abbrev K (d : ℕ) := completeBipartiteGraph (Fin d) (Fin d)

private theorem regular : G.IsRegularOfDegree d ↔ arxIsDRegular G d := by
  have eq (x : V) : arxDegree G x = G.degree x := by
    unfold arxDegree
    rw [← G.card_neighborFinset_eq_degree x]
    apply congrArg Finset.card
    ext y
    simp
  exact ⟨fun h x => (eq x).trans (h x),fun h x => (eq x).symm.trans (h x)⟩

private theorem occ (G : SimpleGraph V) [DecidableRel G.Adj] (z : ℝ) :
    arxOccupancy G z = occFrac G z := by
  have e : univ.powerset.filter (arxIsIndependent G) = indepSets G := by
    ext I
    simp only [mem_filter,mem_powerset,subset_univ,indepSets,mem_univ,true_and,
      arxIsIndependent,arxIsIndependentRel,IsIndep]
    exact ⟨fun h a ha b hb adj => h a ha b hb adj.ne adj,fun h a ha b hb _ => h a ha b hb⟩
  unfold arxOccupancy arxIndepPartition arxIndepWeighted occFrac indepPoly
  simp only [← Finset.sum_filter,e,mul_div_assoc]

private theorem kocc (d : ℕ) (z : ℝ) : arxKddOccupancy d z = occFrac (K d) z := by
  have eq : arxKddRel d = (K d).Adj := by
    funext x y
    cases x <;> cases y <;> simp [K,arxKddRel,arxSide,completeBipartiteGraph_adj]
  rw [← occ]
  simp only [arxKddOccupancy,arxKddWeighted,arxKddPartition,arxOccupancy,arxIndepPartition,
    arxIndepWeighted,arxIsIndependent,eq]
  congr 3 <;> apply Finset.sum_congr rfl <;> intro I _ <;> split <;> simp_all only [if_true,if_false]

private def pieces (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ c : G.ConnectedComponent, Nonempty (G.induce c.supp ≃g K d)

private def block (G : SimpleGraph V) (d : ℕ) (S : Finset V) : Prop :=
  ∃ f : (Fin d ⊕ Fin d) ↪ V, (∀ x, x ∈ S ↔ ∃ a, f a = x) ∧
    ∀ a b, G.Adj (f a) (f b) ↔ (K d).Adj a b

private theorem toCopy {S : Finset V} (b : block G d S) : arxIsCopyKdd d G S := by
  obtain ⟨f,m,a⟩ := b
  let l := fun i : Fin d => f (.inl i)
  let r := fun i : Fin d => f (.inr i)
  let A := univ.image l
  let B := univ.image r
  have li : Function.Injective l := f.injective.comp Sum.inl_injective
  have ri : Function.Injective r := f.injective.comp Sum.inr_injective
  have ml (i : Fin d) : f (.inl i) ∈ A := mem_image_of_mem l (mem_univ i)
  have mr (i : Fin d) : f (.inr i) ∈ B := mem_image_of_mem r (mem_univ i)
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,hj⟩ := mem_image.mp hy
    exact Sum.inr_ne_inl (f.injective hj)
  have cov : A ∪ B = S := by
    ext x
    rw [mem_union,m]
    constructor
    · rintro (h|h) <;> obtain ⟨i,_,rfl⟩ := mem_image.mp h
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr i,rfl⟩
    · rintro ⟨i,rfl⟩
      cases i with
      | inl i => exact Or.inl (ml i)
      | inr i => exact Or.inr (mr i)
  refine ⟨A,B,cov ▸ subset_union_left,cov ▸ subset_union_right,dis,cov,
    (card_image_of_injective _ li).trans (by simp),(card_image_of_injective _ ri).trans (by simp),?_⟩
  intro x hx y hy
  obtain ⟨i,rfl⟩ := (m _).mp hx
  obtain ⟨j,rfl⟩ := (m _).mp hy
  have nl (i : Fin d) : f (.inl i) ∉ B := Finset.disjoint_left.mp dis (ml i)
  have nr (i : Fin d) : f (.inr i) ∉ A := Finset.disjoint_left.mp dis.symm (mr i)
  rw [a]
  cases i <;> cases j <;> simp [K,completeBipartiteGraph_adj,ml,mr,nl,nr]

private theorem fromCopy {S : Finset V} (b : arxIsCopyKdd d G S) : block G d S := by
  obtain ⟨A,B,asub,bsub,dis,cov,ha,hb,ad⟩ := b
  let l := (A.equivFinOfCardEq ha).symm
  let r := (B.equivFinOfCardEq hb).symm
  let g : Fin d ⊕ Fin d → V := Sum.elim (fun i => (l i).val) (fun i => (r i).val)
  have ml (i : Fin d) : g (.inl i) ∈ A := (l i).property
  have mr (i : Fin d) : g (.inr i) ∈ B := (r i).property
  have nl (i : Fin d) : g (.inl i) ∉ B := Finset.disjoint_left.mp dis (ml i)
  have nr (i : Fin d) : g (.inr i) ∉ A := Finset.disjoint_left.mp dis.symm (mr i)
  have inj : Function.Injective g := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (l.injective (Subtype.ext h))
    · exact (nr j (h ▸ ml i)).elim
    · exact (nl j (h ▸ mr i)).elim
    · exact congrArg Sum.inr (r.injective (Subtype.ext h))
  have m (i) : g i ∈ S := by
    cases i with
    | inl i => exact asub (ml i)
    | inr i => exact bsub (mr i)
  refine ⟨⟨g,inj⟩,?_,?_⟩
  · intro x
    change x ∈ S ↔ ∃ i, g i = x
    constructor
    · intro hx
      rw [← cov,mem_union] at hx
      rcases hx with ha|hb
      · obtain ⟨i,hi⟩ := l.surjective ⟨x,ha⟩
        exact ⟨.inl i,congrArg Subtype.val hi⟩
      · obtain ⟨i,hi⟩ := r.surjective ⟨x,hb⟩
        exact ⟨.inr i,congrArg Subtype.val hi⟩
    · rintro ⟨i,rfl⟩
      exact m i
  · intro i j
    change G.Adj (g i) (g j) ↔ (K d).Adj i j
    rw [ad _ (m i) _ (m j)]
    cases i <;> cases j <;> simp [K,completeBipartiteGraph_adj,ml,mr,nl,nr]

private theorem toPieces (h : pieces G d) : arxIsUnionCopiesKdd d G := by
  let T := fun x : V => (G.connectedComponentMk x).supp.toFinset
  have mt (a x : V) : x ∈ T a ↔ G.connectedComponentMk x = G.connectedComponentMk a := by
    simp only [T,Set.mem_toFinset,ConnectedComponent.mem_supp_iff]
  have uniq (a b : V) (h : G.connectedComponentMk a = G.connectedComponentMk b) : T a = T b := by
    ext x
    rw [mt,mt,h]
  refine ⟨univ.image T,?_,?_,?_,?_⟩
  · intro S hS
    obtain ⟨x,_,rfl⟩ := mem_image.mp hS
    let c := G.connectedComponentMk x
    obtain ⟨e⟩ := h c
    apply toCopy
    let f : (Fin d ⊕ Fin d) ↪ V := e.symm.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
    refine ⟨f,?_,fun i j => e.symm.map_rel_iff⟩
    intro y
    rw [mt,← ConnectedComponent.mem_supp_iff]
    constructor
    · intro hy
      obtain ⟨i,hi⟩ := e.symm.surjective ⟨y,hy⟩
      exact ⟨i,congrArg Subtype.val hi⟩
    · rintro ⟨i,rfl⟩
      exact (e.symm i).property
  · intro S hS U hU ne
    obtain ⟨a,_,rfl⟩ := mem_image.mp hS
    obtain ⟨b,_,rfl⟩ := mem_image.mp hU
    exact Finset.disjoint_left.mpr fun {x} hx hy =>
      ne (uniq a b (((mt a x).mp hx).symm.trans ((mt b x).mp hy)))
  · intro S hS U hU ne x hx y hy adj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hS
    obtain ⟨b,_,rfl⟩ := mem_image.mp hU
    exact ne (uniq a b (((mt a x).mp hx).symm.trans
      ((ConnectedComponent.sound adj.reachable).trans ((mt b y).mp hy))))
  · exact fun x => ⟨T x,mem_image_of_mem _ (mem_univ x),(mt x x).mpr rfl⟩

private theorem within {S : Finset V} (b : block G d S) (hd : 1 ≤ d)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) : G.Reachable x y := by
  obtain ⟨f,m,a⟩ := b
  let z : Fin d := ⟨0,hd⟩
  have reach (i j : Fin d) : G.Reachable (f (.inl i)) (f (.inr j)) :=
    ((a _ _).mpr (by simp [K,completeBipartiteGraph_adj])).reachable
  obtain ⟨i,rfl⟩ := (m _).mp hx
  obtain ⟨j,rfl⟩ := (m _).mp hy
  rcases i with i|i <;> rcases j with j|j
  · exact (reach i z).trans (reach j z).symm
  · exact reach i j
  · exact (reach j i).symm
  · exact (reach z i).symm.trans (reach z j)

private theorem closedPath {S : Finset V} (h : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S)
    {x y : V} (hx : x ∈ S) (q : G.Reachable x y) : y ∈ S := by
  obtain ⟨p⟩ := q
  induction p with
  | nil => exact hx
  | cons a p ih => exact ih (h _ hx _ a)

private theorem fromPieces (hd : 1 ≤ d) (h : arxIsUnionCopiesKdd d G) : pieces G d := by
  obtain ⟨ss,hb,_,cross,cover⟩ := h
  intro c
  obtain ⟨x,hx⟩ := c.nonempty_supp
  obtain ⟨S,hs,hx'⟩ := cover x
  have b := fromCopy (hb S hs)
  have mem (y : V) : y ∈ c.supp ↔ y ∈ S := by
    rw [ConnectedComponent.mem_supp_iff,← (c.mem_supp_iff x).mp hx,ConnectedComponent.eq]
    refine ⟨fun q => closedPath (G := G) ?_ hx' q.symm,fun hy => within b hd hy hx'⟩
    intro i hi j adj
    obtain ⟨U,hU,hj⟩ := cover j
    by_cases eq : S = U
    · exact eq.symm ▸ hj
    exact (cross S hs U hU eq i hi j hj adj).elim
  obtain ⟨f,m,a⟩ := b
  let g (i : Fin d ⊕ Fin d) : c.supp := ⟨f i,(mem _).mpr ((m _).mpr ⟨i,rfl⟩)⟩
  have sur : Function.Surjective g := by
    intro y
    obtain ⟨i,hi⟩ := (m _).mp ((mem _).mp y.property)
    exact ⟨i,Subtype.ext hi⟩
  let e := Equiv.ofBijective g ⟨fun _ _ h => f.injective (congrArg Subtype.val h),sur⟩
  let iso : K d ≃g G.induce c.supp := { toEquiv := e, map_rel_iff' := a _ _ }
  exact ⟨iso.symm⟩

private noncomputable def part (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (z : ℝ) :=
  ∑ I ∈ indepSetsOn G S, z ^ I.card

private noncomputable def moment (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (z : ℝ) :=
  ∑ I ∈ indepSetsOn G S, (I.card : ℝ) * z ^ I.card

private theorem memSets {I S : Finset V} :
    I ∈ indepSetsOn G S ↔ I ⊆ S ∧ IsIndep G I := by
  simp only [indepSetsOn,mem_filter,mem_powerset]

private theorem fullSets (G : SimpleGraph V) [DecidableRel G.Adj] :
    indepSetsOn G univ = indepSets G := by
  ext I
  simp only [memSets,indepSets,mem_filter,mem_univ,subset_univ,true_and]

private theorem posZ (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (z : ℝ) (hz : 0 < z) :
    0 < part G S z :=
  sum_pos (fun _ _ => pow_pos hz _) ⟨∅,memSets.mpr ⟨empty_subset S,by simp [IsIndep]⟩⟩

private theorem value (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (z : ℝ) (hz : 0 < z) (q : ℝ) :
    occFrac G z = q ↔ moment G univ z = q * (univ : Finset V).card * part G univ z := by
  have hp := posZ G univ z hz
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  unfold moment part
  unfold part at hp
  rw [fullSets] at hp ⊢
  rw [occFrac,indepPoly,div_eq_iff hp.ne',card_univ,one_div,← div_eq_inv_mul,div_eq_iff hn.ne']
  ring_nf

private theorem singleSum {S : Finset V} (b : block G d S) (p : ℕ → ℝ) :
    (∑ I ∈ indepSets (K d), p I.card) = ∑ I ∈ indepSetsOn G S, p I.card := by
  obtain ⟨f,m,a⟩ := b
  apply Finset.sum_bij (fun I _ => I.map f)
  · intro I hi
    rw [indepSets,mem_filter] at hi
    apply memSets.mpr
    constructor
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact (m _).mpr ⟨i,rfl⟩
    · intro x hx y hy adj
      obtain ⟨i,hx',rfl⟩ := mem_map.mp hx
      obtain ⟨j,hy',rfl⟩ := mem_map.mp hy
      exact hi.2 _ hx' _ hy' ((a i j).mp adj)
  · exact fun _ _ _ _ h => Finset.map_injective f h
  · intro J hj
    obtain ⟨sub,ind⟩ := memSets.mp hj
    let I := univ.filter (fun x => f x ∈ J)
    have mem (x) : x ∈ I ↔ f x ∈ J := by simp [I]
    refine ⟨I,?_,?_⟩
    · rw [indepSets,mem_filter]
      refine ⟨mem_univ _,?_⟩
      exact fun x hx y hy adj => ind _ ((mem _).mp hx) _ ((mem _).mp hy) ((a x y).mpr adj)
    · ext x
      rw [mem_map]
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact (mem _).mp hi
      · intro hx
        obtain ⟨i,rfl⟩ := (m _).mp (sub hx)
        exact ⟨i,(mem i).mpr hx,rfl⟩
  · intro I _
    rw [card_map]

private theorem singleEq (hd : 1 ≤ d) {S : Finset V} (b : block G d S)
    (z : ℝ) (hz : 0 < z) :
    moment G S z = occFrac (K d) z * S.card * part G S z := by
  haveI : NeZero d := ⟨by omega⟩
  have ca : (univ : Finset (Fin d ⊕ Fin d)).card = S.card := by
    obtain ⟨f,m,_⟩ := b
    have e : univ.map f = S := by
      ext x
      rw [m]
      simp only [mem_map,mem_univ,true_and]
    exact (card_map _).symm.trans (congrArg Finset.card e)
  have h := (value (K d) z hz _).mp rfl
  unfold part moment at h
  rw [fullSets,ca,singleSum b (fun n => (n : ℝ) * z ^ n),singleSum b (fun n => z ^ n)] at h
  exact h

private theorem joinSets {S T : Finset V} (ds : Disjoint S T)
    (ac : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) (p : ℕ → ℕ → ℝ) (q : ℕ → ℝ)
    (eq : ∀ i j, p i j = q (i+j)) :
    (∑ I ∈ indepSetsOn G S, ∑ J ∈ indepSetsOn G T, p I.card J.card) =
    ∑ L ∈ indepSetsOn G (S ∪ T), q L.card := by
  let U := indepSetsOn G S ×ˢ indepSetsOn G T
  have aux (ij : Finset V × Finset V) (h : ij ∈ U) :
      ij.1 ⊆ S ∧ IsIndep G ij.1 ∧ ij.2 ⊆ T ∧ IsIndep G ij.2 := by
    obtain ⟨h1,h2⟩ := mem_product.mp h
    exact ⟨(memSets.mp h1).1,(memSets.mp h1).2,memSets.mp h2⟩
  have split (ij : Finset V × Finset V) (h : ij ∈ U) :
      ((ij.1 ∪ ij.2) ∩ S, (ij.1 ∪ ij.2) ∩ T) = ij := by
    obtain ⟨s,_,t,_⟩ := aux ij h
    apply Prod.ext
    · ext x
      simp only [mem_inter,mem_union]
      exact ⟨fun k => k.1.resolve_right (fun a => Finset.disjoint_left.mp ds k.2 (t a)),
        fun a => ⟨Or.inl a,s a⟩⟩
    · ext x
      simp only [mem_inter,mem_union]
      exact ⟨fun k => k.1.resolve_left (fun a => Finset.disjoint_left.mp ds (s a) k.2),
        fun a => ⟨Or.inr a,t a⟩⟩
  rw [← Finset.sum_product' ]
  apply sum_bij (fun ij _ => ij.1 ∪ ij.2)
  · intro ij h
    obtain ⟨s,b,t,c⟩ := aux ij h
    refine memSets.mpr ⟨union_subset_union s t,?_⟩
    intro x hx y hy adj
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact b _ hx _ hy adj
    · exact ac _ (s hx) _ (t hy) adj
    · exact ac _ (s hy) _ (t hx) adj.symm
    · exact c _ hx _ hy adj
  · intro ij hij kl hkl e
    exact (split ij hij).symm.trans (by rw [e];exact split kl hkl)
  · intro L h
    obtain ⟨sub,b⟩ := memSets.mp h
    have m (A : Finset V) : L ∩ A ∈ indepSetsOn G A := by
      apply memSets.mpr
      exact ⟨inter_subset_right,fun _ hx _ hy => b _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1⟩
    refine ⟨(L ∩ S,L ∩ T),mem_product.mpr ⟨m S,m T⟩,?_⟩
    exact (Finset.inter_union_distrib_left L S T).symm.trans (inter_eq_left.mpr sub)
  · intro ij h
    obtain ⟨s,_,t,_⟩ := aux ij h
    rw [card_union_of_disjoint (ds.mono s t)]
    exact eq _ _

private theorem total {S T : Finset V} (ds : Disjoint S T)
    (ac : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) (z : ℝ) :
    part G (S ∪ T) z = part G S z * part G T z ∧
    moment G (S ∪ T) z = moment G S z * part G T z + part G S z * moment G T z := by
  unfold part moment
  constructor
  · rw [← joinSets ds ac (fun i j => z^i * z^j) (fun i => z^i) (by
      intro i j
      exact (pow_add z i j).symm)]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  · rw [← joinSets ds ac
      (fun i j => (i : ℝ) * z^i * z^j + z^i * ((j : ℝ) * z^j))
      (fun i => (i : ℝ) * z^i) (by
        intro i j
        rw [Nat.cast_add,pow_add]
        ring)]
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]

private theorem sufficient [Nonempty V] (hd : 1 ≤ d) (h : arxIsUnionCopiesKdd d G)
    (z : ℝ) (hz : 0 < z) : occFrac G z = occFrac (K d) z := by
  let q := occFrac (K d) z
  obtain ⟨ss,copy,dis,cross,cover⟩ := h
  have join (ts : Finset (Finset V)) (sub : ts ⊆ ss) :
      moment G (ts.biUnion id) z = q * (ts.biUnion id).card * part G (ts.biUnion id) z := by
    induction ts using Finset.induction_on with
    | empty =>
      have e : indepSetsOn G ∅ = {∅} := by
        ext I
        rw [memSets,mem_singleton,subset_empty]
        exact ⟨And.left,by rintro rfl; simp [IsIndep]⟩
      simp [moment,e]
    | @insert A ts ha ih =>
      let T := ts.biUnion id
      have hA : A ∈ ss := sub (mem_insert_self _ _)
      have ht : ts ⊆ ss := fun x hx => sub (mem_insert_of_mem hx)
      have ne (B) (hb : B ∈ ts) : A ≠ B := fun e => ha (e.symm ▸ hb)
      have ds : Disjoint A T :=
        (Finset.disjoint_biUnion_right _ _ _).mpr (fun B hb => dis _ hA _ (ht hb) (ne B hb))
      have ac (x) (hx : x ∈ A) (y) (hy : y ∈ T) : ¬ G.Adj x y := by
        obtain ⟨B,hB,h⟩ := mem_biUnion.mp hy
        exact cross _ hA _ (ht hB) (ne B hB) _ hx _ h
      obtain ⟨pa,mo⟩ := total ds ac z
      rw [biUnion_insert]
      change moment G (A ∪ T) z = q * (A ∪ T).card * part G (A ∪ T) z
      have q1 : moment G A z = q * A.card * part G A z :=
        singleEq hd (fromCopy (copy A hA)) z hz
      have q2 : moment G T z = q * T.card * part G T z := ih ht
      rw [pa,mo,q1,q2,card_union_of_disjoint ds,Nat.cast_add]
      ring
  have cov : ss.biUnion id = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_biUnion.mpr (cover x)
  apply (value G z hz _).mpr
  rw [← cov]
  exact join ss (Subset.refl _)

private theorem kr (d : ℕ) : (K d).IsRegularOfDegree d := by
  intro x
  rw [← card_neighborFinset_eq_degree]
  rcases x with x|x
  · have h : (K d).neighborFinset (.inl x) = univ.image (Sum.inr : Fin d → Fin d ⊕ Fin d) := by
      ext y
      cases y <;> simp [K,completeBipartiteGraph_adj]
    rw [h,card_image_of_injective _ Sum.inr_injective,card_univ,Fintype.card_fin]
  · have h : (K d).neighborFinset (.inr x) = univ.image (Sum.inl : Fin d → Fin d ⊕ Fin d) := by
      ext y
      cases y <;> simp [K,completeBipartiteGraph_adj]
    rw [h,card_image_of_injective _ Sum.inl_injective,card_univ,Fintype.card_fin]

theorem solution : Audit.A3234.claim_1 ↔ Audit.A3234s1.claim_1 := by
  constructor
  · intro h d hd V _ _ G reg z hz
    rw [kocc,occ]
    cases isEmpty_or_nonempty V with
    | inl empty =>
      haveI : NeZero d := ⟨by omega⟩
      have zero : occFrac G z = 0 := by simp [occFrac,Fintype.card_eq_zero]
      have pos : 0 ≤ occFrac (K d) z := by
        unfold occFrac indepPoly
        refine div_nonneg (mul_nonneg (by positivity) ?_) (sum_nonneg fun _ _ => pow_nonneg hz.le _)
        exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (pow_nonneg hz.le _)
      refine ⟨zero.trans_le pos,(h d hd _ (K d) (kr d) z hz).2.1,fun _ => ?_⟩
      exact ⟨∅,by simp,by simp,by simp,fun x => isEmptyElim x⟩
    | inr full =>
      obtain ⟨hle,val,eq⟩ := h d hd V G (regular.mpr reg) z hz
      exact ⟨hle,val,fun he => toPieces (eq.mp he)⟩
  · intro h d hd V _ _ _ G _ reg z hz
    have t := h d hd V G (regular.mp reg) z hz
    rw [kocc,occ] at t
    exact ⟨t.1,t.2.1,fun he => fromPieces hd (t.2.2 he),
      fun hc => sufficient hd (toPieces hc) z hz⟩

end Sub.S3234s1
