import Mathlib
import Audit.A7734

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10422

open Audit.A7734
open SimpleGraph Filter
open Finset
variable {t : ℕ} {G : Gr t} {I : Finset (Fin t)}

abbrev OutI (I : Finset (Fin t)) := {x : Fin t // x ∉ I}

noncomputable def intoI (G : Gr t) (I : Finset (Fin t)) (x : OutI I) : Finset (Fin t) := by
  classical exact I.filter (G.Adj x.val)

theorem memInto {x : OutI I} {v : Fin t} :
    v ∈ intoI G I x ↔ v ∈ I ∧ G.Adj x.val v := by
  classical
  exact mem_filter

-- On one side of the bipartition, trading the neighbours for the outside vertices
-- would beat maximal cardinality if Hall's inequality failed.
theorem oneSideHall (h : G.IsNIndepSet G.indepNum I) (S : Finset (OutI I))
    (same : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x.val y.val) :
    S.card ≤ (S.biUnion (intoI G I)).card := by
  classical
  let N := S.biUnion (intoI G I)
  let U := S.image Subtype.val
  have sub : N ⊆ I := by
    intro z hz
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hz
    exact (memInto.mp hx).1
  have dis : Disjoint U (I \ N) := by
    apply Finset.disjoint_left.mpr
    intro v hv hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact x.property (mem_sdiff.mp hi).1
  have far (x y : Fin t) (hx : x ∈ U) (hy : y ∈ I \ N) : ¬ G.Adj x y := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    intro a
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr
      ⟨v,hv,memInto.mpr ⟨(mem_sdiff.mp hy).1,a⟩⟩)
  have newI : G.IsIndepSet (↑(U ∪ (I \ N)) : Set (Fin t)) := by
    intro x hx y hy ne
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      exact same v hv w hw
    · exact far _ _ hx hy
    · exact fun a => far _ _ hy hx a.symm
    · exact h.isIndepSet (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 ne
  have bound := newI.card_le_indepNum
  rw [card_union_of_disjoint dis,show U.card = S.card from
    card_image_of_injective _ Subtype.val_injective,← h.card_eq] at bound
  change S.card ≤ N.card
  have sizes := card_sdiff_add_card_eq_card sub
  omega

theorem bipartiteHall (h : G.IsNIndepSet G.indepNum I) (c : G.Coloring (Fin 2))
    (S : Finset (OutI I)) : S.card ≤ (S.biUnion (intoI G I)).card := by
  classical
  let A := S.filter (fun x => c x.val = 0)
  let B := S.filter (fun x => c x.val ≠ 0)
  have ha : A.card ≤ (A.biUnion (intoI G I)).card := by
    apply oneSideHall h
    intro x hx y hy a
    exact c.valid a (((mem_filter.mp hx).2).trans ((mem_filter.mp hy).2).symm)
  have hb : B.card ≤ (B.biUnion (intoI G I)).card := by
    apply oneSideHall h
    intro x hx y hy a
    have i : c x.val ≠ 0 := (mem_filter.mp hx).2
    have j : c y.val ≠ 0 := (mem_filter.mp hy).2
    exact c.valid a (by omega)
  have dis : Disjoint (A.biUnion (intoI G I)) (B.biUnion (intoI G I)) := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨x,hx,ax⟩ := mem_biUnion.mp hv
    obtain ⟨y,hy,ay⟩ := mem_biUnion.mp hv'
    have i : c x.val = 0 := (mem_filter.mp hx).2
    have j : c y.val ≠ 0 := (mem_filter.mp hy).2
    have f := c.valid (memInto.mp ax).2
    have g := c.valid (memInto.mp ay).2
    omega
  have sub : A.biUnion (intoI G I) ∪ B.biUnion (intoI G I) ⊆ S.biUnion (intoI G I) := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · obtain ⟨x,hx,a⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨x,(mem_filter.mp hx).1,a⟩
    · obtain ⟨x,hx,a⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨x,(mem_filter.mp hx).1,a⟩
  have z := card_le_card sub
  rw [card_union_of_disjoint dis] at z
  have AB : A.card + B.card = S.card := card_filter_add_card_filter_not _
  omega

theorem coverFromI (h : G.IsNIndepSet G.indepNum I) (c : G.Coloring (Fin 2))
    (n : ∀ x, ∃ y, G.Adj x y) :
    ∃ E, covers G E ∧ E.card ≤ I.card := by
  classical
  obtain ⟨f,inj,adj⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (intoI G I)).mp (bipartiteHall h c)
  have select (i : Fin t) : ∃ w, G.Adj i w ∧ ∀ v, f v = i → w = v.val := by
    by_cases a : ∃ v, f v = i
    · obtain ⟨v,rfl⟩ := a
      exact ⟨v.val,(memInto.mp (adj v)).2.symm,
        fun u e => congrArg Subtype.val (inj e).symm⟩
    obtain ⟨w,hw⟩ := n i
    exact ⟨w,hw,fun v e => (a ⟨v,e⟩).elim⟩
  choose g hg inv using select
  refine ⟨I.image (fun v => s(v,g v)),⟨?_,?_⟩,card_image_le⟩
  · intro e he
    obtain ⟨v,_,rfl⟩ := mem_image.mp he
    exact (G.mem_edgeSet).mpr (hg v)
  intro v
  by_cases hv : v ∈ I
  · exact ⟨_,mem_image_of_mem _ hv,Sym2.mem_iff.mpr (.inl rfl)⟩
  let u : OutI I := ⟨v,hv⟩
  exact ⟨_,mem_image_of_mem _ (memInto.mp (adj u)).1,
    Sym2.mem_iff.mpr (.inr (inv _ u rfl).symm)⟩

theorem indepToCover (h : G.IsIndepSet I) {D : Finset (Sym2 (Fin t))}
    (d : covers G D) : I.card ≤ D.card := by
  classical
  choose f hf hmem using d.2
  have inj : Set.InjOn f (↑I : Set (Fin t)) := by
    intro v hv w hw same
    by_contra ne
    have b : w ∈ f v := same.symm ▸ hmem w
    have eq : f v = s(v,w) :=
      Sym2.eq_of_ne_mem ne (hmem v) b (Sym2.mem_iff.mpr (.inl rfl)) (Sym2.mem_iff.mpr (.inr rfl))
    exact h hv hw ne ((G.mem_edgeSet).mp (eq ▸ d.1 (hf v)))
  rw [← card_image_iff.mpr inj]
  apply card_le_card
  intro z hz
  obtain ⟨v,_,rfl⟩ := mem_image.mp hz
  exact hf v

theorem coverCard5 : Audit.A7734.claim_19 := by
  rintro t G ⟨c⟩ n D d
  obtain ⟨I,h⟩ := exists_isNIndepSet_indepNum (G := G)
  obtain ⟨E,he,size⟩ := coverFromI h c n
  rw [← h.card_eq]
  exact (indepToCover h.isIndepSet d.1).antisymm ((d.2 E he).trans size)

open SimpleGraph Finset Filter Audit.A7734
open scoped Classical

variable {t h n q m : ℕ} {T : Gr t} {H : Gr h} {U : Set (Fin t)}

theorem tagFree4 (no : H.Free (expand T U h)) (hp : 0 < h) (qp : 0 < q) :
    H.Free (expand T U q) := by
  rintro ⟨f⟩
  let idx := fun i => (f i).val.2.getD ⟨0,qp⟩
  let S := univ.image idx
  have le : Fintype.card S ≤ Fintype.card (Fin h) := by
    simpa only [Fintype.card_coe, Fintype.card_fin,card_univ] using
      (card_image_le (f:=idx) (s:=univ))
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le le
  let r := fun x : Fin q => if z : x ∈ S then j ⟨x,z⟩ else (⟨0,hp⟩:Fin h)
  let g : Fin h → Tagged U h := fun i =>
    ⟨((f i).val.1, (f i).val.2.map r),by simp [(f i).property]⟩
  have ri {x y} (hx : x ∈ S) (hy : y ∈ S) (eq : r x = r y) : x = y := by
    simp only [r,dite_eq_left hx,dite_eq_left hy] at eq
    exact congrArg Subtype.val (j.injective eq)
  have inj : Function.Injective g := by
    intro x y z
    have eq := Prod.mk.inj (congrArg Subtype.val z)
    apply f.injective
    refine Subtype.ext (Prod.ext eq.1 ?_)
    have e : (f x).val.2.map r = (f y).val.2.map r := eq.2
    have ii : idx x ∈ S := mem_image_of_mem idx (mem_univ _)
    have jj : idx y ∈ S := mem_image_of_mem idx (mem_univ _)
    unfold idx at ii jj
    cases a : (f x).val.2 <;> cases b : (f y).val.2 <;>
      simp [a,b] at ii jj e ⊢
    exact ri ii jj e
  apply no
  refine ⟨⟨⟨g,?_⟩,inj⟩⟩
  intro x y z
  have a := (fromRel_adj _ _ _).mp (f.toHom.map_adj z)
  apply (fromRel_adj _ _ _).mpr
  refine ⟨inj.ne z.ne,?_⟩
  change (T.Adj (f x).val.1 (f y).val.1 ∧ _) ∨ (T.Adj (f y).val.1 (f x).val.1 ∧ _)
  rcases a.2 with ⟨p,w⟩|⟨p,w⟩
  · exact Or.inl ⟨p,w.imp_right (Or.imp_right (congrArg (Option.map r)))⟩
  exact Or.inr ⟨p,w.imp_right (Or.imp_right (congrArg (Option.map r)))⟩

theorem padFree4 {X : Type} {K : SimpleGraph X} (a : admissible H)
    (no : H.Free K) (e : X ↪ Fin n) : H.Free (K.map e) := by
  rintro ⟨f⟩
  have lift (i) : ∃ z, e z = f i := by
    obtain ⟨j,b⟩ := a.2 i
    obtain ⟨x,y,_,u,_⟩ := (map_adj e K _ _).mp (f.toHom.map_adj b)
    exact ⟨x,u⟩
  choose g ge using lift
  have gi : Function.Injective g := by
    intro x y eq
    exact f.injective ((ge x).symm.trans ((congrArg e eq).trans (ge y)))
  refine no ⟨⟨⟨g,?_⟩,gi⟩⟩
  intro i j b
  obtain ⟨x,y,z,u,v⟩ := (map_adj e K _ _).mp (f.toHom.map_adj b)
  rw [← e.injective (u.trans (ge i).symm),← e.injective (v.trans (ge j).symm)]
  exact z

abbrev classes4 (T : Gr t) (U : Set (Fin t)) := (T.induce Uᶜ).ConnectedComponent

noncomputable def tag4 (U : Set (Fin t)) (a : classes4 T U → Fin q) (i : Fin t) :
    Tagged U q :=
  ⟨(i, if h : i ∈ U then none else some (a ((T.induce Uᶜ).connectedComponentMk ⟨i,h⟩))),
    by by_cases h : i ∈ U <;> simp [h]⟩

theorem tagAdj4 (a : classes4 T U → Fin q) {i j} (b : T.Adj i j) :
    (expand T U q).Adj (tag4 U a i) (tag4 U a j) := by
  apply (fromRel_adj _ _ _).mpr
  refine ⟨fun eq => b.ne (congrArg (fun x => x.val.1) eq), Or.inl ⟨b,?_⟩⟩
  by_cases u : i ∈ U
  · exact Or.inl u
  by_cases v : j ∈ U
  · exact Or.inr (Or.inl v)
  have z : (T.induce Uᶜ).Adj ⟨i,u⟩ ⟨j,v⟩ := b
  exact Or.inr (Or.inr (by simp [tag4,u,v,ConnectedComponent.sound z.reachable]))

noncomputable def actual4 (a : classes4 T U → Fin q) (e : Tagged U q ↪ Fin n) :
    T.Copy ((expand T U q).map e) :=
  ⟨⟨fun i => e (tag4 U a i),
    fun {_i _j} b => (map_adj e _ _ _).mpr ⟨_,_,tagAdj4 a b,rfl,rfl⟩⟩,
      fun _i _j eq => congrArg (fun x : Tagged U q => x.val.1) (e.injective eq)⟩

theorem actualInj4 (T : Gr t) (e : Tagged U q ↪ Fin n) :
    Function.Injective (fun a : classes4 T U → Fin q => (actual4 a e).toSubgraph) := by
  intro a b eq
  have im : Set.range (fun i => e (tag4 U a i)) = Set.range (fun i => e (tag4 U b i)) := by
    have z := congrArg Subgraph.verts eq
    simpa [Copy.toSubgraph,Subgraph.map_verts,actual4] using z
  funext c
  refine ConnectedComponent.ind (G:=T.induce Uᶜ) (β:=fun c => a c = b c) ?_ c
  rintro ⟨i,hi⟩
  have x : e (tag4 U a i) ∈ Set.range (fun i => e (tag4 U b i)) := by rw [← im]; exact Set.mem_range_self i
  obtain ⟨j,r⟩ := x
  have z := e.injective r
  have ji : j=i := congrArg (fun x : Tagged U q => x.val.1) z
  subst j
  have no : i ∉ U := hi
  simpa [tag4,no] using (congrArg (fun x : Tagged U q => x.val.2) z.symm)

theorem copies4 (T : Gr t) (e : Tagged U q ↪ Fin n) :
    q ^ parts T U ≤ ((expand T U q).map e).copyCount T := by
  let _ : Fintype (classes4 T U) := Fintype.ofFinite _
  rw [copyCount_eq_card_image_copyToSubgraph]
  have b : Fintype.card (classes4 T U → Fin q) = q ^ parts T U := by
    rw [Fintype.card_fun,Fintype.card_fin,parts,Nat.card_eq_fintype_card]
  rw [← b, ← card_univ]
  apply card_le_card_of_injOn _ _ (actualInj4 T e).injOn
  intro a _
  exact mem_image.mpr ⟨actual4 a e,mem_univ _,rfl⟩

theorem exLow4 (T : Gr t) (a : admissible H) (no : H.Free (expand T U h))
    (qp : 0 < q) (space : t*(q+1) ≤ n) :
    (q:ℝ) ^ parts T U ≤ extremal T H n := by
  have size : Fintype.card (Tagged U q) ≤ Fintype.card (Fin n) := by
    have b := Fintype.card_le_of_injective (fun z : Tagged U q => z.val) Subtype.val_injective
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_option] at b
    rw [Fintype.card_fin]
    exact b.trans space
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  have fr := padFree4 a (tagFree4 no a.1 qp) e
  let S := {m : ℕ | ∃ G : Gr n, H.Free G ∧ G.copyCount T = m}
  have ub : BddAbove S := by
    have sub : S ⊆ Set.range (fun G : Gr n => G.copyCount T) := by
      rintro m ⟨G,_,rfl⟩
      exact ⟨G,rfl⟩
    exact ((Set.finite_range _).subset sub).bddAbove
  have w := le_csSup ub (show ((expand T U q).map e).copyCount T ∈ S from ⟨_,fr,rfl⟩)
  unfold extremal
  exact_mod_cast ((copies4 T e).trans w)

theorem lower4 (T : Gr t) (ht : 0 < t) (a : admissible H) (no : H.Free (expand T U h))
    (small : parts T U ≤ t) (big : 2*t ≤ n) :
    (1/(4*(t:ℝ)+1)^t) * n ^ parts T U ≤ extremal T H n := by
  let q := n/(2*t)
  have qp : 0 < q := Nat.div_pos big (by omega)
  have l : 2*t*q ≤ n := Nat.mul_div_le _ _
  have g : n < 2*t*(q+1) := by
    have v := Nat.mod_lt n (by omega : 0 < 2*t)
    have d := Nat.mod_add_div n (2*t)
    unfold q
    rw [mul_add,mul_one]
    omega
  have space : t*(q+1) ≤ n := by nlinarith
  have v : (n:ℝ) ≤ (4*t+1)*q := by
    exact_mod_cast (show n ≤ (4*t+1)*q by nlinarith)
  refine le_trans ?_ (exLow4 T a no qp space)
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) v _).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) small) (by positivity)

theorem upperEx4 (T : Gr t) (H : Gr h) (_ht : admissible T) (hh : admissible H)
    (C : ℝ) (bound : ∀ G : Gr n, H.Free G → (G.copyCount T : ℝ) ≤ C) :
    extremal T H n ≤ C := by
  let S := {m : ℕ | ∃ G : Gr n, H.Free G ∧ G.copyCount T = m}
  have no : H.Free (⊥ : Gr n) := by
    rintro ⟨f⟩
    let i : Fin h := ⟨0,hh.1⟩
    obtain ⟨j,a⟩ := hh.2 i
    exact f.toHom.map_adj a
  have ne : S.Nonempty := ⟨_,⊥,no,rfl⟩
  have nn : 0 ≤ C := (Nat.cast_nonneg _).trans (bound _ no)
  have top : sSup S ≤ ⌊C⌋₊ := by
    apply csSup_le ne
    rintro m ⟨G,hG,rfl⟩
    exact Nat.le_floor (bound _ hG)
  exact (Nat.cast_le.mpr top).trans (Nat.floor_le nn)




open SimpleGraph Finset Audit.A7734
open scoped Classical

variable {t n d h m : ℕ} {T : Gr t} {G : Gr n}

theorem leaf18 (tr : T.IsTree) (W : Finset (Fin t)) (ne : W.Nonempty) :
    ∃ v ∈ W, ∃ u ∈ W, (u = v ∨ T.Adj v u) ∧ ∀ y ∈ W, T.Adj v y → y = u := by
  let G := T.induce (↑W : Set (Fin t))
  have : Nonempty (↥(↑W : Set (Fin t))) := ⟨⟨ne.choose, ne.choose_spec⟩⟩
  have he : G.edgeSet.ncard + 1 ≤ Nat.card (↥(↑W : Set (Fin t))) :=
    (tr.isAcyclic.induce _).ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card, ← Set.fintypeCard_eq_ncard, ← edgeFinset_card] at he
  have hv : ∃ v, G.degree v ≤ 1 := by
    by_contra! h
    have hle : ∑ _ : (↑W : Set (Fin t)), 2 ≤ ∑ v, G.degree v :=
      Finset.sum_le_sum fun v _ ↦ h v
    rw [sum_const, card_univ, smul_eq_mul, G.sum_degrees_eq_twice_card_edges] at hle
    omega
  obtain ⟨v, hv⟩ := hv
  by_cases h : G.degree v = 0
  · refine ⟨v, v.property, v, v.property, Or.inl rfl, ?_⟩
    intro y hy hadj
    have ha : G.Adj v ⟨y, hy⟩ := hadj
    exact (h.not_gt ha.degree_pos_left).elim
  · obtain ⟨u, hu, honly⟩ := degree_eq_one_iff_existsUnique_adj.mp
      (show G.degree v = 1 by omega)
    exact ⟨v, v.property, u, u.property, Or.inr hu,
      fun y hy hadj ↦ congrArg Subtype.val (honly ⟨y, hy⟩ hadj)⟩

abbrev Row18 (t n : ℕ) := Fin t → Fin n
abbrev Table18 (t n : ℕ) := Finset (Row18 t n)

def edges18 (T : Gr t) (G : Gr n) (F : Table18 t n) :=
  ∀ f ∈ F, ∀ i j, T.Adj i j → G.Adj (f i) (f j)

theorem pick18 {α : Type} {S : Finset α} (b : h ≤ S.card) :
    ∃ f : Fin h → α, Function.Injective f ∧ ∀ i, f i ∈ S := by
  obtain ⟨A,sub,eq⟩ := exists_subset_card_eq b
  let e := (equivFinOfCardEq eq).symm
  exact ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => sub (e i).property⟩

theorem thin18 {α : Type} [DecidableEq α] (f : Fin (h*h) → α) :
    ∃ e : Fin h → Fin (h*h), Function.Injective e ∧
      (Function.Injective (f ∘ e) ∨ ∀ i j, f (e i) = f (e j)) := by
  let S := univ.image f
  by_cases b : h ≤ S.card
  · obtain ⟨r,inj,l⟩ := pick18 b
    choose u _ w using fun j => mem_image.mp (l j)
    have eq : f ∘ u = r := funext w
    have ii : Function.Injective (f ∘ u) := eq.symm ▸ inj
    exact ⟨u,Function.Injective.of_comp ii,Or.inl ii⟩
  have small : S.card*h < (univ : Finset (Fin (h*h))).card := by
    rw [card_univ,Fintype.card_fin]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  obtain ⟨y,_,m⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=f) (fun i hi => mem_image_of_mem f hi) small
  obtain ⟨e,i,t⟩ := pick18 m.le
  exact ⟨e,i,Or.inr (fun a b => (mem_filter.mp (t a)).2.trans (mem_filter.mp (t b)).2.symm)⟩

theorem freeSparse4 {n h : ℕ} {H : Gr h} {G : Gr n} (tr : H.IsTree) (free : H.Free G) :
    sparseGraph G h := by
  intro S ne
  by_contra! rich
  obtain ⟨a, ha⟩ := ne
  have embed (W : Finset (Fin h)) : ∃ f : Fin h → Fin n,
      (∀ x, f x ∈ S) ∧ (∀ x ∈ W, ∀ y ∈ W, f x = f y → x = y) ∧
      ∀ x ∈ W, ∀ y ∈ W, H.Adj x y → G.Adj (f x) (f y) := by
    induction W using Finset.strongInductionOn with
    | _ W ih =>
    rcases W.eq_empty_or_nonempty with rfl | hw
    · exact ⟨fun _ ↦ a, fun _ ↦ ha, by simp⟩
    obtain ⟨v, hv, u, _, _, one⟩ := leaf18 tr W hw
    obtain ⟨f, fs, fi, fe⟩ := ih _ (erase_ssubset hv)
    have size : (Set.range f).ncard ≤ h := by
      simpa only [Set.fintypeCard_eq_ncard, Fintype.card_fin] using Fintype.card_range_le f
    have big := rich (f u) (fs u)
    have new : ¬ {w ∈ S | G.Adj (f u) w} ⊆ Set.range f :=
      fun sub ↦ big.not_ge ((Set.ncard_le_ncard sub).trans size)
    obtain ⟨w, ⟨ws, wa⟩, fresh⟩ := Set.not_subset.mp new
    let g := fun x ↦ if x = v then w else f x
    have tip (y) (hy : y ∈ W) (ay : H.Adj v y) : G.Adj (g v) (g y) := by
      unfold g
      rw [ite_eq_left rfl, ite_eq_right ay.ne', one y hy ay]
      exact wa.symm
    refine ⟨g, ?_, ?_, ?_⟩
    · intro x
      unfold g
      split
      · exact ws
      · exact fs _
    · intro x hx y hy eq
      by_cases xv : x = v
      · by_cases yv : y = v
        · exact xv.trans yv.symm
        · exact (fresh ⟨y, by simpa [g, xv, yv] using eq.symm⟩).elim
      by_cases yv : y = v
      · exact (fresh ⟨x, by simpa [g, xv, yv] using eq⟩).elim
      exact fi x (mem_erase.mpr ⟨xv,hx⟩) y (mem_erase.mpr ⟨yv,hy⟩)
        (by simpa [g, xv, yv] using eq)
    · intro x hx y hy adj
      by_cases xv : x = v
      · subst x
        exact tip y hy adj
      by_cases yv : y = v
      · subst y
        exact (tip x hx adj.symm).symm
      simpa [g, xv, yv] using fe x (mem_erase.mpr ⟨xv,hx⟩) y (mem_erase.mpr ⟨yv,hy⟩) adj
  obtain ⟨f, _, fi, fe⟩ := embed univ
  exact free ⟨⟨⟨f, fun {x y} ↦ fe x (mem_univ _) y (mem_univ _)⟩,
    fun {x y} ↦ fi x (mem_univ _) y (mem_univ _)⟩⟩

theorem countRoles4 {t n : ℕ} {α : Type} [Finite α]
    (ev : α → Fin t → Fin n) (ok : ∀ f, Function.Injective (ev f)) :
    Nat.card α * t^n ≤ (∑ p : Fin n → Fin t, {f : α | ∀ x, p (ev f x) = x}.ncard) * t^t := by
  let A := fun (p : Fin n → Fin t) ↦ {f : α | ∀ x, p (ev f x) = x}
  let enc : (α × (Fin n → Fin t)) →
      (Σ p : Fin n → Fin t, ↥(A p)) × (Fin t → Fin t) := fun q ↦
    (⟨Function.extend (ev q.1) id q.2, q.1, fun x ↦ (ok q.1).extend_apply id q.2 x⟩,
      q.2 ∘ ev q.1)
  have inj : Function.Injective enc := by
    rintro ⟨f,c⟩ ⟨g,d⟩ eq
    have e : f = g := congrArg (fun z ↦ z.1.2.val) eq
    subst g
    have p : Function.extend (ev f) id c = Function.extend (ev f) id d := congrArg (fun z ↦ z.1.1) eq
    have col : c ∘ ev f = d ∘ ev f := congrArg Prod.snd eq
    refine Prod.ext rfl (funext fun y ↦ ?_)
    by_cases hy : ∃ x, ev f x = y
    · obtain ⟨x,rfl⟩ := hy
      exact congrFun col x
    simpa only [Function.extend_apply' _ _ _ hy] using congrFun p y
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_sigma,
    Nat.card_coe_set_eq] using Nat.card_le_card_of_injective enc inj

theorem labelledCard4 {A B : Type} [Fintype A] [Fintype B]
    (T : SimpleGraph A) (G : SimpleGraph B) : G.labelledCopyCount T = Nat.card (T.Copy G) := by
  unfold labelledCopyCount
  exact Nat.card_eq_fintype_card.symm

theorem roleCount4 {t n : ℕ} (T : Gr t) (G : Gr n) :
    G.copyCount T * t^n ≤ (∑ p : Fin n → Fin t, properCount T G p) * t^t := by
  have bound : G.copyCount T ≤ Nat.card (T.Copy G) :=
    copyCount_le_labelledCopyCount.trans_eq (labelledCard4 T G)
  exact (Nat.mul_le_mul_right _ bound).trans
    (countRoles4 (fun f : T.Copy G ↦ ⇑f) (fun f ↦ f.injective))

variable {D : Finset (Sym2 (Fin t))} {F : Table18 t n}

def determines5 (F : Table18 t n) (x y : Fin t) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F, f x = g x → f y = g y

def sorted5 (T : Gr t) (F : Table18 t n) : Prop :=
  ∀ x y, T.Adj x y → determines5 F x y ∨ determines5 F y x

abbrev Sig5 (t h : ℕ) := Fin t → Fin t → Option (Fin h)

theorem orient5 (sp : sparseGraph G h) (W : Finset (Fin n)) :
    ∃ b : Sig5 n h, (∀ x y z i, b x y = some i → b x z = some i → y = z) ∧
      ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → (∃ i, b x y = some i) ∨ (∃ i, b y x = some i) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
  rcases W.eq_empty_or_nonempty with rfl | ne
  · exact ⟨fun _ _ ↦ none, by simp⟩
  obtain ⟨v,hv,low⟩ := sp W ne
  change v ∈ W at hv
  obtain ⟨b,inj,cover⟩ := ih _ (erase_ssubset hv)
  let S := {x ∈ (W : Set (Fin n)) | G.Adj v x}
  have size : Fintype.card S ≤ Fintype.card (Fin h) := by
    rw [Set.fintypeCard_eq_ncard,Fintype.card_fin]
    exact low
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le size
  let L : Fin n → Option (Fin h) := fun x ↦ if hx : x ∈ S then some (j ⟨x,hx⟩) else none
  have yes (x) (hx : x ∈ S) : ∃ i, L x = some i := ⟨_, dite_eq_left hx⟩
  refine ⟨fun x ↦ if x = v then L else b x, ?_, ?_⟩
  · intro x y z i a c
    by_cases p : x = v
    · simp only [ite_eq_left p, L] at a c
      split at a <;> split at c <;> try contradiction
      exact congrArg Subtype.val (j.injective (Option.some.inj (a.trans c.symm)))
    simp only [ite_eq_right p] at a c
    exact inj x y z i a c
  · intro x hx y hy a
    dsimp only
    by_cases p : x = v
    · subst x
      rw [ite_eq_left rfl]
      exact Or.inl (yes y ⟨hy,a⟩)
    by_cases q : y = v
    · subst y
      rw [ite_eq_left rfl]
      exact Or.inr (yes x ⟨hx,a.symm⟩)
    rw [ite_eq_right p, ite_eq_right q]
    exact cover x (mem_erase.mpr ⟨p,hx⟩) y (mem_erase.mpr ⟨q,hy⟩) a

theorem maxFiber5 {α β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (S : Finset α) (f : α → β) :
    ∃ b, S.card ≤ Fintype.card β * (S.filter fun x ↦ f x = b).card := by
  obtain ⟨b,_,big⟩ := exists_max_image univ
    (fun b ↦ (S.filter fun x ↦ f x = b).card) univ_nonempty
  refine ⟨b,?_⟩
  by_contra! bad
  rw [← card_univ] at bad
  obtain ⟨y,hy,large⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=f) (fun x _ ↦ mem_univ (f x)) bad
  exact large.not_ge (big y hy)

theorem sort5 (sp : sparseGraph G h) (ed : edges18 T G F) :
    ∃ A ⊆ F, sorted5 T A ∧ F.card ≤ Fintype.card (Sig5 t h) * A.card := by
  obtain ⟨b,inj,cover⟩ := orient5 sp univ
  let c : Row18 t n → Sig5 t h := fun f x y ↦ b (f x) (f y)
  obtain ⟨u,large⟩ := maxFiber5 F c
  let A := F.filter fun f ↦ c f = u
  have same (x y : Fin t) (f) (hf : f ∈ A) : b (f x) (f y) = u x y :=
    congrFun (congrFun (mem_filter.mp hf).2 x) y
  have det (x y : Fin t) (a : ∃ i, u x y = some i) : determines5 A x y := by
    obtain ⟨i,hi⟩ := a
    intro f hf g hg eq
    have z := (same x y f hf).trans hi
    rw [eq] at z
    exact inj _ _ _ _ z ((same x y g hg).trans hi)
  refine ⟨A,filter_subset _ _,?_,large⟩
  intro x y a
  rcases A.eq_empty_or_nonempty with empty | ⟨f,hf⟩
  · simp [determines5,empty]
  have hxy := cover _ (mem_univ _) _ (mem_univ _) (ed f (mem_filter.mp hf).1 x y a)
  rw [same x y f hf,same y x f hf] at hxy
  exact hxy.imp (det x y) (det y x)

theorem table5 (pos : 0 < t) (T : Gr t) (sp : sparseGraph G h) :
    ∃ (F : Table18 t n) (p : Fin n → Fin t), edges18 T G F ∧
      (∀ f ∈ F, ∀ x, p (f x) = x) ∧ sorted5 T F ∧
      G.copyCount T ≤ (t^t * Fintype.card (Sig5 t h)) * F.card := by
  have : Nonempty (Fin t) := ⟨⟨0,pos⟩⟩
  obtain ⟨p,_,maxp⟩ := exists_max_image univ (properCount T G) univ_nonempty
  have all : G.copyCount T ≤ t^t * properCount T G p := by
    have le := sum_le_sum (s:=univ) (fun q hq ↦ maxp q hq)
    rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,smul_eq_mul] at le
    apply le_of_mul_le_mul_right _ (show 0 < t^n by positivity)
    refine ((roleCount4 T G).trans (Nat.mul_le_mul_right _ le)).trans_eq ?_
    ring
  let S : Set (T.Copy G) := {f | ∀ x, p (f x) = x}
  let row : T.Copy G → Row18 t n := fun f ↦ f
  let B : Table18 t n := (row '' S).toFinset
  have card : B.card = properCount T G p := by
    have hinj : Function.Injective row := DFunLike.coe_injective
    unfold B
    rw [← Set.ncard_eq_toFinset_card', Set.ncard_image_of_injective S hinj]
    rfl
  have ed : edges18 T G B := by
    intro f hf x y a
    obtain ⟨k, _, rfl⟩ := Set.mem_toFinset.mp hf
    exact k.toHom.map_adj a
  obtain ⟨F,sub,sorted,big⟩ := sort5 sp ed
  refine ⟨F,p,fun f hf ↦ ed f (sub hf),?_,sorted,?_⟩
  · intro f hf
    obtain ⟨k,hk,rfl⟩ := Set.mem_toFinset.mp (sub hf)
    exact hk
  · rw [← card] at all
    rw [mul_assoc]
    exact all.trans (Nat.mul_le_mul_left _ big)

def selects5 (D : Finset (Sym2 (Fin t))) (F : Table18 t n) (key : Sym2 (Fin t) → Fin t) :=
  ∀ e ∈ D, ∀ x ∈ e, determines5 F (key e) x

theorem select5 (pos : 0 < t) (cov : covers T D) (sorted : sorted5 T F) :
    ∃ key, selects5 D F key := by
  have each (e : Sym2 (Fin t)) : ∃ z, e ∈ D → ∀ x ∈ e, determines5 F z x := by
    by_cases he : e ∈ D
    · induction e using Sym2.inductionOn with
      | _ a b =>
      have ab : T.Adj a b := T.mem_edgeSet.mp (cov.1 he)
      rcases sorted a b ab with h | h
      · refine ⟨a,fun _ x hx ↦ ?_⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact fun _ _ _ _ e ↦ e
        · exact h
      · refine ⟨b,fun _ x hx ↦ ?_⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact h
        · exact fun _ _ _ _ e ↦ e
    · exact ⟨⟨0,pos⟩, fun h ↦ (he h).elim⟩
  choose key ok using each
  exact ⟨key,ok⟩

variable {key : Sym2 (Fin t) → Fin t}

theorem tableBound5 (F : Table18 t n) (S : Finset (Sym2 (Fin t)))
    (key : Sym2 (Fin t) → Fin t) (k : ℕ)
    (bound : ∀ A ⊆ F, (∀ f ∈ A, ∀ g ∈ A, ∀ e ∈ S, f (key e) = g (key e)) → A.card ≤ k) :
    F.card ≤ n^S.card * k := by
  let code := fun (f : Row18 t n) (e : S) ↦ f (key e.val)
  have size : (univ : Finset (S → Fin n)).card = n^S.card := by
    rw [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]
  rw [← size]
  by_contra! big
  obtain ⟨c,_,large⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=code) (fun f _ ↦ mem_univ (code f)) big
  refine large.not_ge (bound _ (filter_subset _ _) ?_)
  intro f hf g hg e he
  exact congrFun ((mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm) ⟨e,he⟩

theorem allRows5 (cov : covers T D) (sel : selects5 D F key) : F.card ≤ n^D.card := by
  have lim := tableBound5 F D key 1
  rw [mul_one] at lim
  apply lim
  intro A sub eq
  apply card_le_one.mpr
  intro f hf g hg
  funext x
  obtain ⟨e,he,hx⟩ := cov.2 x
  exact sel e he x hx f (sub hf) g (sub hg) (eq f hf g hg e he)

def regular5 (W : Finset (Fin t)) (g : Fin m → Row18 t n) : Prop :=
  ∀ x ∈ W, Function.Injective (fun j ↦ g j x) ∨ ∀ i j, g i x = g j x

def threshold5 (t m k : ℕ) := ∀ (n : ℕ) (A : Table18 t n), k ≤ A.card →
  ∃ g : Fin m → Row18 t n, Function.Injective g ∧ (∀ i, g i ∈ A) ∧ regular5 univ g

theorem thinRows5 (W : Finset (Fin t)) (m : ℕ) (mp : 0 < m) :
    ∃ k : ℕ, 0 < k ∧ ∀ (n : ℕ) (A : Table18 t n), k ≤ A.card →
      ∃ g : Fin m → Row18 t n, Function.Injective g ∧ (∀ i, g i ∈ A) ∧ regular5 W g := by
  induction W using Finset.induction_on generalizing m with
  | empty =>
    refine ⟨m,mp,?_⟩
    intro n A size
    obtain ⟨g,inj,mem⟩ := pick18 size
    exact ⟨g,inj,mem,by simp [regular5]⟩
  | @insert x W _ ih =>
    obtain ⟨k,kp,step⟩ := ih (m*m) (by positivity)
    refine ⟨k,kp,?_⟩
    intro n A size
    obtain ⟨g,inj,mem,reg⟩ := step n A size
    obtain ⟨j,ji,rule⟩ := thin18 (fun i ↦ g i x)
    refine ⟨g ∘ j,inj.comp ji,fun i ↦ mem _,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | h
    · exact rule
    rcases reg y h with h | h
    · exact Or.inl (h.comp ji)
    · exact Or.inr (fun i l ↦ h _ _)

def rich5 (F : Table18 t n) (D : Finset (Sym2 (Fin t))) (key : Sym2 (Fin t) → Fin t)
    (h : ℕ) (f : Row18 t n) (e : Sym2 (Fin t)) : Prop :=
  ∃ g : Fin (h+1) → Row18 t n, Function.Injective g ∧ (∀ i, g i ∈ F) ∧
    (∀ x, Function.Injective (fun j ↦ g j x) ∨ ∀ i, g i x = f x) ∧
    ∀ j, ∀ d ∈ D, d ≠ e → g j (key d) = f (key d)

theorem richRow5 {k : ℕ} (th : threshold5 t (h+1) k)
    (key : Sym2 (Fin t) → Fin t) (big : D.card * k * n^(D.card-1) < F.card) :
    ∃ f ∈ F, ∀ e ∈ D, rich5 F D key h f e := by
  let bad := fun e ↦ F.filter fun f ↦ ¬ rich5 F D key h f e
  have few (e) (he : e ∈ D) : (bad e).card ≤ n^(D.card-1) * k := by
    rw [← card_erase_of_mem he]
    apply tableBound5 _ _ key
    intro A sub same
    by_contra! many
    obtain ⟨g,inj,mem,reg⟩ := th n A many.le
    refine (mem_filter.mp (sub (mem 0))).2 ⟨g,inj,
      fun i ↦ (mem_filter.mp (sub (mem i))).1,?_,?_⟩
    · intro x
      exact (reg x (mem_univ _)).imp_right (fun h i ↦ h i 0)
    · intro j d hd ne
      exact same _ (mem j) _ (mem 0) d (mem_erase.mpr ⟨ne,hd⟩)
  by_contra! no
  have sub : F ⊆ D.biUnion bad := by
    intro f hf
    obtain ⟨e,he,fail⟩ := no f hf
    exact mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨hf,fail⟩⟩
  apply big.not_ge
  refine (((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum few)).trans_eq ?_
  rw [sum_const,smul_eq_mul]
  ring


theorem parts5 {t : ℕ} {T : Gr t} {D : Finset (Sym2 (Fin t))}
    (cov : covers T D) (U : Set (Fin t))
    (each : ∀ e ∈ D, ∃ x : Fin t, x ∉ U ∧ x ∈ e)
    (uniq : ∀ x : Fin t, x ∉ U → ∀ e ∈ D, x ∈ e → ∀ d ∈ D, x ∈ d → e = d)
    (sep : ∀ x : Fin t, x ∉ U → ∀ y : Fin t, y ∉ U → T.Adj x y →
      ∀ e ∈ D, x ∈ e → ∀ d ∈ D, y ∈ d → e = d) :
    parts T U = D.card ∧ ∀ C : (T.induce Uᶜ).ConnectedComponent,
      ∃! e, e ∈ D ∧ ∃ x ∈ C.supp, x.val ∈ (e : Sym2 (Fin t)) := by
  let G := T.induce Uᶜ
  choose e he hx using cov.2
  let j : ↥(Uᶜ : Set (Fin t)) → ↥D := fun x => ⟨e x.val,he _⟩
  have con : ∀ {x y}, G.Walk x y → j x = j y := by
    intro x y w
    induction w with
    | nil => rfl
    | @cons x y z adj _ ih =>
      refine Eq.trans ?_ ih
      exact Subtype.ext (sep x.val x.property y.val y.property adj _ (he _) (hx _) _ (he _) (hx _))
  let J : G.ConnectedComponent → ↥D := ConnectedComponent.lift j (fun _ _ w _ => con w)
  have prop {x : ↥(Uᶜ : Set (Fin t))} {C : G.ConnectedComponent} (v : x ∈ C.supp) :
      J C = j x := by rw [← (C.mem_supp_iff _).mp v]; rfl
  have adjOfEq (x y : ↥(Uᶜ : Set (Fin t))) (eq : j x = j y) :
      G.connectedComponentMk x = G.connectedComponentMk y := by
    by_cases ne : x.val = y.val
    · rw [Subtype.ext ne]
    have s : y.val ∈ (j x).val := by rw [eq]; exact hx _
    have u : (j x).val = s(x.val,y.val) :=
      Sym2.eq_of_ne_mem ne (hx _) s (Sym2.mem_iff.mpr (.inl rfl)) (Sym2.mem_iff.mpr (.inr rfl))
    have ad : G.Adj x y := T.mem_edgeSet.mp (u ▸ cov.1 (j x).property)
    exact ConnectedComponent.sound ad.reachable
  have bij : Function.Bijective J := by
    constructor
    · intro A B eq
      obtain ⟨x,v⟩ := A.nonempty_supp
      obtain ⟨y,w⟩ := B.nonempty_supp
      exact ((A.mem_supp_iff _).mp v).symm.trans ((adjOfEq x y
        ((prop v).symm.trans (eq.trans (prop w)))).trans ((B.mem_supp_iff _).mp w))
    intro d
    obtain ⟨x,o,m⟩ := each _ d.property
    exact ⟨G.connectedComponentMk ⟨x,o⟩,Subtype.ext (uniq x o _ (he x) (hx x) _ d.property m)⟩
  constructor
  · unfold parts
    rw [Nat.card_congr (Equiv.ofBijective J bij),Nat.card_eq_fintype_card,Fintype.card_coe]
  intro C
  obtain ⟨x,v⟩ := C.nonempty_supp
  refine ⟨e x.val,⟨he _,x,v,hx _⟩,?_⟩
  rintro d ⟨hd,y,w,m⟩
  exact (uniq y.val y.property d hd m _ (he _) (hx _)).trans
    (congrArg Subtype.val ((prop w).symm.trans (prop v)))

theorem expanded5 (U : Set (Fin t)) (p : Fin n → Fin t) (v : Fin (h+1) → Row18 t n)
    (role : ∀ j x, p (v j x) = x)
    (moving : ∀ x ∉ U, Function.Injective fun j ↦ v j x)
    (fixed : ∀ x ∈ U, ∀ i j, v i x = v j x)
    (ed : ∀ i x y, T.Adj x y → G.Adj (v i x) (v i y)) :
    (expand T U h).IsContained G := by
  let tag := (finSuccEquiv h).symm
  let φ : Tagged U h → Fin n := fun x ↦ v (tag x.val.2) x.val.1
  have co (x : Tagged U h) : p (φ x) = x.val.1 := role _ _
  have inj : Function.Injective φ := by
    intro x y e
    have eq := (co x).symm.trans ((congrArg p e).trans (co y))
    refine Subtype.ext (Prod.ext eq ?_)
    by_cases hy : y.val.1 ∈ U
    · have hx : x.val.1 ∈ U := by rwa [eq]
      exact (x.property.mp hx).trans (y.property.mp hy).symm
    unfold φ at e
    rw [eq] at e
    exact tag.injective (moving _ hy e)
  have maps (x y : Tagged U h) (a : T.Adj x.val.1 y.val.1)
      (b : x.val.1 ∈ U ∨ y.val.1 ∈ U ∨ x.val.2 = y.val.2) : G.Adj (φ x) (φ y) := by
    unfold φ
    rcases b with hx | hy | e
    · rw [fixed _ hx _ (tag y.val.2)]
      exact ed _ _ _ a
    · rw [fixed _ hy _ (tag x.val.2)]
      exact ed _ _ _ a
    · rw [e]
      exact ed _ _ _ a
  refine ⟨⟨⟨φ,?_⟩,inj⟩⟩
  intro x y a
  rw [expand, fromRel_adj] at a
  rcases a.2 with ⟨a,b⟩ | ⟨a,b⟩
  · exact maps x y a b
  · exact (maps y x a b).symm

theorem combine5 {H : Gr h} (hp : 0 < h) (free : H.Free G) (cov : covers T D)
    (ed : edges18 T G F) (p : Fin n → Fin t) (proper : ∀ f ∈ F, ∀ x, p (f x) = x)
    (sorted : sorted5 T F) (sel : selects5 D F key) (f) (hf : f ∈ F)
    (rich : ∀ e ∈ D, rich5 F D key h f e) : coverChoice T H D := by
  choose g inj mem reg keep using rich
  choose owner owned touch using cov.2
  let v : Fin (h+1) → Row18 t n := fun j x ↦ g (owner x) (owned x) j x
  let U := {x | ∀ j, v j x = f x}
  have held (e) (he : e ∈ D) (j) (x) (d) (hd : d ∈ D) (hx : x ∈ d) (ne : d ≠ e) :
      g e he j x = f x :=
    sel d hd x hx _ (mem e he j) f hf (keep e he j d hd ne)
  have stationary (x) (hx : x ∈ U) (e) (he : e ∈ D) (j) : g e he j x = f x := by
    by_cases eq : owner x = e
    · subst e
      exact hx j
    exact held e he j x _ (owned x) (touch x) eq
  have unique (x) (hx : x ∉ U) (e) (he : e ∈ D) (xe : x ∈ e) : e = owner x := by
    by_contra ne
    exact hx (fun j ↦ held _ (owned x) j x e he xe ne)
  have each (e) (he : e ∈ D) : ∃ x : Fin t, x ∉ U ∧ x ∈ e := by
    by_contra no
    have still (j) (x) : g e he j x = f x := by
      by_cases eq : owner x = e
      · have hx : x ∈ e := eq ▸ touch x
        exact stationary x (by by_contra out; exact no ⟨x,out,hx⟩) e he j
      exact held e he j x _ (owned x) (touch x) eq
    have same := inj e he (show g e he 0 = g e he (Fin.last h) from
      funext fun x ↦ (still 0 x).trans (still _ x).symm)
    exact hp.ne (congrArg Fin.val same)
  have dep (x y) (arrow : determines5 F x y) (hy : y ∉ U) : owner x = owner y := by
    by_contra ne
    apply hy
    intro j
    exact arrow _ (mem _ (owned y) j) _ hf (held _ (owned y) j x _ (owned x) (touch x) ne)
  have parts := parts5 cov U each
    (fun x hx e he xe d hd xd ↦ (unique x hx e he xe).trans (unique x hx d hd xd).symm)
    (by
      intro x hx y hy a e he xe d hd yd
      rw [unique x hx e he xe, unique y hy d hd yd]
      rcases sorted x y a with dir | dir
      · exact dep x y dir hy
      · exact (dep y x dir hx).symm)
  have linked (j) (x y) (dir : determines5 F x y) : g _ (owned x) j y = v j y := by
    by_cases hy : y ∈ U
    · exact (stationary y hy _ (owned x) j).trans (hy j).symm
    have eq : (⟨owner x,owned x⟩ : D) = ⟨owner y,owned y⟩ := Subtype.ext (dep x y dir hy)
    exact congrArg (fun z : D ↦ g z.val z.property j y) eq
  refine ⟨U,?_,parts⟩
  have inc : (expand T U h).IsContained G := by
    refine expanded5 U p v (fun j x ↦ proper _ (mem _ (owned x) j) x) ?_ ?_ ?_
    · intro x hx
      exact (reg _ (owned x) x).resolve_right hx
    · intro x hx i j
      exact (hx i).trans (hx j).symm
    · intro j x y a
      rcases sorted x y a with dir | dir
      · rw [← linked j x y dir]
        exact ed _ (mem _ (owned x) j) x y a
      · rw [← linked j y x dir]
        exact ed _ (mem _ (owned y) j) x y a
  rintro ⟨k⟩
  obtain ⟨l⟩ := inc
  exact free ⟨l.comp k⟩

theorem finite5 {t h : ℕ} {T : Gr t} {H : Gr h} {D : Finset (Sym2 (Fin t))}
    (a : admissible T) (b : admissible H) (tree : H.IsTree) (cov : covers T D) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ G : Gr n, H.Free G →
      G.copyCount T ≤ C * n^D.card ∧
      (C * n^(D.card-1) < G.copyCount T → coverChoice T H D) := by
  obtain ⟨k,_,th⟩ := thinRows5 (univ : Finset (Fin t)) (h+1) (by omega)
  let B := t^t * Fintype.card (Sig5 t h)
  let C := B + B * (D.card*k) + 1
  refine ⟨C,Nat.succ_pos _,?_⟩
  intro n _ G free
  obtain ⟨F,p,ed,proper,sorted,size⟩ := table5 a.1 T (freeSparse4 tree free)
  obtain ⟨key,sel⟩ := select5 a.1 cov sorted
  change G.copyCount T ≤ B * F.card at size
  constructor
  · exact size.trans (Nat.mul_le_mul (by unfold C; omega) (allRows5 cov sel))
  intro many
  have big : D.card * k * n^(D.card-1) < F.card := by
    by_contra! small
    apply many.not_ge
    refine (size.trans (Nat.mul_le_mul_left B small)).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold C; omega)
  obtain ⟨f,hf,rich⟩ := richRow5 (h:=h) (k:=k) th key big
  exact combine5 b.1 free cov ed p proper sorted sel f hf rich


theorem hasCover5 {t : ℕ} {T : Gr t} (a : admissible T) :
    ∃ D, leastCover T D := by
  have cov : covers T T.edgeFinset := by
    refine ⟨by simp,fun x => ?_⟩
    obtain ⟨y,e⟩ := a.2 x
    exact ⟨s(x,y), by simpa using e, Sym2.mem_iff.mpr (.inl rfl)⟩
  let S := univ.filter (covers T)
  obtain ⟨D,d,m⟩ := exists_min_image S card ⟨_,mem_filter.mpr ⟨mem_univ _,cov⟩⟩
  exact ⟨D,(mem_filter.mp d).2,fun E e => m E (mem_filter.mpr ⟨mem_univ _,e⟩)⟩

theorem large5 {d C : ℕ} {c : ℝ} (p : 0 < c) (dp : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (C:ℝ) * (n:ℝ)^(d-1) < c * (n:ℝ)^d := by
  obtain ⟨N,big⟩ := exists_nat_gt ((C:ℝ)/c)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n e pos
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero dp.ne'
  rw [Nat.succ_sub_one,pow_succ',← mul_assoc]
  exact mul_lt_mul_of_pos_right ((div_lt_iff₀' p).mp (big.trans_le (by exact_mod_cast e)))
    (by positivity)

theorem finish5 (finite5 : ∀ {t h : ℕ} {T : Gr t} {H : Gr h} {D : Finset (Sym2 (Fin t))},
    admissible T → admissible H → H.IsTree → covers T D →
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ G : Gr n, H.Free G →
      G.copyCount T ≤ C * n^D.card ∧ (C * n^(D.card-1) < G.copyCount T → coverChoice T H D)) :
    Audit.A7734.claim_5 := by
  intro t h T H a b bip tr
  obtain ⟨E,emin⟩ := hasCover5 a
  let P := sameOrder (extremal T H) T.indepNum
  have left (p : P) (D) (d : leastCover T D) : coverChoice T H D := by
    obtain ⟨C,_,bound⟩ := finite5 a b tr d.1
    have eq := coverCard5 t T bip a.2 D d
    have pos : 0 < D.card := by
      obtain ⟨e,he,_⟩ := d.1.2 ⟨0,a.1⟩
      exact card_pos.mpr ⟨e,he⟩
    obtain ⟨c,cp,lo⟩ := p.1
    obtain ⟨n,lb,gt,np⟩ := (lo.and ((large5 (C:=C) cp pos).and (eventually_gt_atTop 0))).exists
    rw [eq,Real.rpow_natCast] at lb
    by_contra no
    apply (gt.trans_le lb).not_ge
    apply upperEx4 T H a b
    intro G free
    have z := le_of_not_gt fun w => no ((bound n np G free).2 w)
    exact_mod_cast z
  have right (D) (d : leastCover T D) (good : coverChoice T H D) : P := by
    obtain ⟨C,cp,bound⟩ := finite5 a b tr d.1
    obtain ⟨U,fr,partsEq,_⟩ := good
    have eq := coverCard5 t T bip a.2 D d
    have small : parts T U ≤ t := by
      obtain ⟨I,w⟩ := exists_isNIndepSet_indepNum (G:=T)
      rw [partsEq,← eq,← w.card_eq]
      simpa using card_le_univ I
    unfold P
    rw [eq]
    constructor
    · refine ⟨1/(4*(t:ℝ)+1)^t,by positivity,?_⟩
      filter_upwards [eventually_ge_atTop (2*t)] with n big
      rw [Real.rpow_natCast,← partsEq]
      exact lower4 T a.1 b fr small big
    refine ⟨C,by positivity,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n np
    rw [Real.rpow_natCast]
    exact upperEx4 T H a b _ (fun G free => by exact_mod_cast (bound n np G free).1)
  exact ⟨⟨left,fun p => right E emin (p E emin)⟩,
    ⟨fun p => ⟨E,emin,left p E emin⟩,fun ⟨D,d,h⟩ => right D d h⟩⟩

-- [REPAIR] IMPLICIT_GUARD L63-66,L209-218,L226-234,L1415-1426: the graphs have no isolated vertices, with T nonempty as required by the denominator t-|U| for a witness, and H a nonempty tree.
-- [REPAIR] PROOF_COMPLETION L1304-1434: use a bounded outdegree orientation, group the copies by roles and neighbour indices, and thin each large fibre to obtain U. Use integral replication with isolated padding for the lower bound.
theorem prove_claim_5 : Audit.A7734.claim_5 := finish5 finite5

end Sub.S10422
