import Mathlib
import Audit.A7734

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10410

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

theorem euler18 (tr : T.IsTree) (R : Set (Fin t)) :
    (T.edgeSet ∩ R.sym2).ncard + parts T Rᶜ = R.ncard := by
  have he := congrArg Finset.card (map_edgeFinset_induce (G := T) (s := R))
  rw [card_map, edgeFinset_card, Set.fintypeCard_eq_ncard, ← Set.ncard_coe_finset,
    coe_inter, coe_sym2, coe_edgeFinset, Set.coe_toFinset] at he
  rw [parts, compl_compl, ← he]
  exact (tr.isAcyclic.induce R).ncard_edgeSet_add_card_connectedComponent

theorem single18 (tr : T.IsTree) (R : Set (Fin t)) (v : Fin t) (nv : v ∉ R)
    (none : ∀ x ∈ R, ¬ T.Adj v x) : parts T (insert v R)ᶜ = parts T Rᶜ + 1 := by
  have he : T.edgeSet ∩ (insert v R).sym2 = T.edgeSet ∩ R.sym2 := by
    simp only [Set.ext_iff, Sym2.forall, Set.mem_inter_iff, SimpleGraph.mem_edgeSet,
      Set.mk_mem_sym2_iff, Set.mem_insert_iff]
    intro x y
    constructor
    · rintro ⟨h, (rfl | hx), (rfl | hy)⟩
      · exact (h.ne rfl).elim
      · exact (none y hy h).elim
      · exact (none x hx h.symm).elim
      · exact ⟨h, hx, hy⟩
    · exact fun ⟨h, hx, hy⟩ ↦ ⟨h, Or.inr hx, Or.inr hy⟩
  have hi := euler18 tr (insert v R)
  rw [he, Set.ncard_insert_of_notMem nv, ← euler18 tr R] at hi
  omega

theorem attach18 (tr : T.IsTree) (R : Set (Fin t)) (v u : Fin t) (nv : v ∉ R)
    (hu : u ∈ R) (adj : T.Adj v u) (one : ∀ x ∈ R, T.Adj v x → x = u) :
    parts T (insert v R)ᶜ = parts T Rᶜ := by
  have he : T.edgeSet ∩ (insert v R).sym2 = insert s(v,u) (T.edgeSet ∩ R.sym2) := by
    simp only [Set.ext_iff, Sym2.forall, Set.mem_inter_iff, SimpleGraph.mem_edgeSet,
      Set.mk_mem_sym2_iff, Set.mem_insert_iff, Sym2.eq_iff]
    intro x y
    constructor
    · rintro ⟨h, (rfl | hx), (rfl | hy)⟩
      · exact (h.ne rfl).elim
      · exact Or.inl (Or.inl ⟨rfl, one y hy h⟩)
      · exact Or.inl (Or.inr ⟨one x hx h.symm, rfl⟩)
      · exact Or.inr ⟨h, hx, hy⟩
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨h, hx, hy⟩)
      · exact ⟨adj, Or.inl rfl, Or.inr hu⟩
      · exact ⟨adj.symm, Or.inr hu, Or.inl rfl⟩
      · exact ⟨h, Or.inr hx, Or.inr hy⟩
  have hn : s(v,u) ∉ T.edgeSet ∩ R.sym2 := by simp [nv]
  have hi := euler18 tr (insert v R)
  rw [he, Set.ncard_insert_of_notMem hn, Set.ncard_insert_of_notMem nv, ← euler18 tr R] at hi
  omega

noncomputable def induced18 (G : Gr n) (S : Finset (Fin n)) :=
  (S ×ˢ S).filter fun z => G.Adj z.1 z.2

theorem sparse18 (s : sparseGraph G d) (S : Finset (Fin n)) :
    (induced18 G S).card ≤ 2*d*S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp [induced18]
  obtain ⟨x,hx,b⟩ := s S ne
  change x ∈ S at hx
  let L := S.filter (G.Adj x)
  have l : L.card ≤ d := by
    have eq : {w ∈ (S:Set (Fin n)) | G.Adj x w} = ↑L := by ext; simp [L]
    rwa [eq,Set.ncard_coe_finset] at b
  have sub : induced18 G S ⊆ induced18 G (S.erase x) ∪ ({x} ×ˢ L) ∪ (L ×ˢ {x}) := by
    rintro ⟨i,j⟩ e
    obtain ⟨ij,a⟩ := mem_filter.mp e
    obtain ⟨hi,hj⟩ := mem_product.mp ij
    change G.Adj i j at a
    by_cases p : i=x
    · subst i
      exact mem_union_left _ (mem_union_right _ (mem_product.mpr
        ⟨mem_singleton_self _,mem_filter.mpr ⟨hj,a⟩⟩))
    by_cases q : j=x
    · subst j
      exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨hi,a.symm⟩,mem_singleton_self _⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_erase.mpr ⟨p,hi⟩,mem_erase.mpr ⟨q,hj⟩⟩,a⟩))
  have u := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  simp only [card_product,card_singleton,one_mul,mul_one] at u
  have h := ih _ (erase_ssubset hx)
  rw [← card_erase_add_one hx, mul_add,mul_one]
  omega

abbrev Row18 (t n : ℕ) := Fin t → Fin n
abbrev Table18 (t n : ℕ) := Finset (Row18 t n)

def agree18 (W : Finset (Fin t)) (F : Table18 t n) :=
  ∀ f ∈ F, ∀ g ∈ F, (∀ i ∈ W, f i = g i) → f = g

def edges18 (T : Gr t) (G : Gr n) (F : Table18 t n) :=
  ∀ f ∈ F, ∀ i j, T.Adj i j → G.Adj (f i) (f j)

def shown18 (T : Gr t) (G : Gr n) (W : Finset (Fin t)) (F : Table18 t n) (h m : ℕ) :=
  ∃ (R : Set (Fin t)) (g : Fin h → Row18 t n), R ⊆ ↑W ∧ parts T Rᶜ = m ∧
    (∀ x ∈ W, ∀ j, ∃ f ∈ F, g j x = f x) ∧
    (∀ x ∈ R, Function.Injective fun j => g j x) ∧
    (∀ x ∈ W, x ∉ R → ∀ i j, g i x = g j x) ∧
    ∀ x ∈ W, ∀ y ∈ W, T.Adj x y → ∀ j, G.Adj (g j x) (g j y)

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

variable {W : Finset (Fin t)} {u v : Fin t} {F : Table18 t n}

def same18 (u v : Fin t) (f g : Row18 t n) : Prop := u = v ∨ f u = g u

noncomputable def avail18 (F : Table18 t n) (u v : Fin t) (f : Row18 t n) :=
  (F.filter (same18 u v f)).image fun g => g v

theorem low18 (a : agree18 W F) (p : u ∈ W) {C : ℕ}
    (count : h*C < (F.filter fun f => (avail18 F u v f).card < h).card) :
    ∃ D ⊆ F, C < D.card ∧ agree18 (W.erase v) D := by
  let L := fun f => avail18 F u v f
  let val := fun (A : Finset (Fin n)) (x : Fin n) =>
    if q : x ∈ A then ((Fintype.equivFin A) ⟨x,q⟩).val else 0
  let label := fun f => val (L f) (f v)
  have mem (f) (r : f ∈ F) : f v ∈ L f :=
    mem_image.mpr ⟨f,mem_filter.mpr ⟨r,Or.inr rfl⟩,rfl⟩
  have prop (f) (r : f ∈ F) : label f < (L f).card := by
    unfold label val
    rw [dite_eq_left (mem f r), ← Fintype.card_coe]
    exact Fin.isLt _
  conv at count => lhs; rw [← card_range h]
  obtain ⟨i,_,e⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f:=label)
    (fun f hf => mem_range.mpr ((prop f (mem_filter.mp hf).1).trans (mem_filter.mp hf).2)) count
  refine ⟨_,(filter_subset _ _).trans (filter_subset _ _),e,?_⟩
  intro f hf g hg eq
  obtain ⟨hf,ef⟩ := mem_filter.mp hf
  obtain ⟨hg,eg⟩ := mem_filter.mp hg
  have rf := (mem_filter.mp hf).1
  have rg := (mem_filter.mp hg).1
  have q : L f = L g := by
    unfold L avail18
    apply congrArg (Finset.image (fun a : Row18 _ _ => a v))
    apply filter_congr
    intro b _
    unfold same18
    by_cases t : u=v
    · simp [t]
    rw [eq u (mem_erase.mpr ⟨t,p⟩)]
  have same := ef.trans eg.symm
  unfold label at same
  rw [← q] at same
  have gv : g v ∈ L f := q.symm ▸ mem g rg
  unfold val at same
  rw [dite_eq_left (mem f rf),dite_eq_left gv] at same
  apply a f rf g rg
  intro x hx
  by_cases xv : x = v
  · subst x
    exact congrArg Subtype.val ((Fintype.equivFin (L f)).injective (Fin.ext same))
  exact eq x (mem_erase.mpr ⟨xv,hx⟩)

theorem high18 (a : agree18 W F) (s : sparseGraph G d)
    (e : edges18 T G F) (adj : u=v ∨ T.Adj v u) {r : ℕ}
    (count : (2*d+1)*n*r < (F.filter fun f => ¬ (avail18 F u v f).card < h).card) :
    ∃ D ⊆ F, r < D.card ∧ agree18 (W.erase v) D ∧
      (∀ f ∈ D, ∀ g ∈ D, f u = g u) ∧
      ∀ f ∈ D, h ≤ (avail18 F u v f).card := by
  let B := (induced18 G univ) ∪ ((univ : Finset (Fin n)).image fun i => (i,i))
  have size : B.card ≤ (2*d+1)*n := by
    have b := (card_union_le _ _).trans (Nat.add_le_add (sparse18 s univ)
      (card_image_le (s:=univ) (f:=fun i : Fin n => (i,i))))
    simpa [B,card_univ,add_mul] using b
  have m (f) (hf : f ∈ F) : (f v,f u) ∈ B := by
    rcases adj with rfl|l
    · exact mem_union_right _ (mem_image_of_mem (fun i => (i,i)) (mem_univ _))
    exact mem_union_left _ (mem_filter.mpr ⟨by simp,e f hf v u l⟩)
  obtain ⟨z,_,c⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=fun f : Row18 _ _ => (f v,f u)) (fun f hf => m f (mem_filter.mp hf).1)
    ((Nat.mul_le_mul_right r size).trans_lt count)
  refine ⟨_,(filter_subset _ _).trans (filter_subset _ _),c,?_,?_,?_⟩
  · intro f hf g hg eq
    apply a f (mem_filter.mp (mem_filter.mp hf).1).1 g (mem_filter.mp (mem_filter.mp hg).1).1
    intro i hi
    by_cases y : i=v
    · subst i
      exact (Prod.mk.inj ((mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm)).1
    exact eq i (mem_erase.mpr ⟨y,hi⟩)
  · intro f hf g hg
    exact (Prod.mk.inj ((mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm)).2
  · intro f hf
    exact le_of_not_gt (mem_filter.mp (mem_filter.mp hf).1).2

theorem base18 (F : Table18 t n) (ne : F.Nonempty) (e : edges18 T G F)
    (W : Finset (Fin t)) (h : ℕ) : shown18 T G W F h 0 := by
  obtain ⟨f,b⟩ := ne
  refine ⟨∅,fun _ => f,Set.empty_subset _,?_,fun _ _ _ => ⟨f,b,rfl⟩,
    by simp,fun _ _ _ _ _ => rfl,fun x _ y _ z _ => e f b x y z⟩
  rw [parts,compl_compl]
  exact Nat.card_of_isEmpty

variable {D : Table18 t n} {R X : Set (Fin t)} {k : ℕ}

theorem add18 (e : edges18 T G F) (sub : D ⊆ F)
    (one : ∀ y ∈ W, T.Adj v y → y = u)
    (g : Fin k → Row18 t n)
    (src : ∀ x ∈ W.erase v, ∀ j, ∃ f ∈ D, g j x = f x)
    (inj : ∀ x ∈ R, Function.Injective fun j => g j x)
    (cst : ∀ x ∈ W.erase v, x ∉ R → ∀ i j, g i x = g j x)
    (edges : ∀ x ∈ W.erase v, ∀ y ∈ W.erase v, T.Adj x y → ∀ j, G.Adj (g j x) (g j y))
    (r : Fin h → Fin k) (ri : Function.Injective r)
    (b : Fin h → Fin n)
    (rep : ∀ i, ∃ f ∈ F, b i = f v ∧ (u=v ∨ g (r i) u = f u))
    (xs : X ⊆ ↑W) (rest : ∀ x, x ≠ v → (x ∈ X ↔ x ∈ R))
    (atv : v ∈ X → Function.Injective b)
    (offv : v ∉ X → ∀ i j, b i = b j)
    (mX : parts T Xᶜ = m) : shown18 T G W F h m := by
  let f := fun (i : Fin h) x => if x=v then b i else g (r i) x
  have step (y) (hy : y ∈ W) (a : T.Adj v y) (i) : G.Adj (f i v) (f i y) := by
    have eq := one y hy a
    subst y
    obtain ⟨z,hz,bi,zz⟩ := rep i
    have uv := a.ne.symm
    simpa only [f,ite_eq_left rfl,ite_eq_right uv,bi,zz.resolve_left uv] using e z hz v u a
  refine ⟨X,f,xs,mX,?_,?_,?_,?_⟩
  · intro x hx i
    by_cases d : x=v
    · subst x
      obtain ⟨z,hz,s,_⟩ := rep i
      exact ⟨z,hz,by simp [f,s]⟩
    obtain ⟨z,hz,s⟩ := src x (mem_erase.mpr ⟨d,hx⟩) (r i)
    exact ⟨z,sub hz,by simp [f,d,s]⟩
  · intro x hx
    by_cases d : x=v
    · subst x; simpa [f] using atv hx
    simpa [f,d,Function.comp_def] using (inj x ((rest x d).mp hx)).comp ri
  · intro x hx nx i j
    by_cases d : x=v
    · subst x; simpa [f] using offv nx i j
    simpa [f,d] using cst x (mem_erase.mpr ⟨d,hx⟩) ((rest x d).not.mp nx) (r i) (r j)
  intro x hx y hy a i
  by_cases d : x=v
  · subst x; exact step y hy a i
  by_cases q : y=v
  · subst y; exact (step x hx a.symm i).symm
  simpa only [f,ite_eq_right d,ite_eq_right q] using
    edges x (mem_erase.mpr ⟨d,hx⟩) y (mem_erase.mpr ⟨q,hy⟩) a (r i)

theorem plus18 (tr : T.IsTree) (e : edges18 T G F) (sub : D ⊆ F)
    (one : ∀ y ∈ W, T.Adj v y → y = u) (hv : v ∈ W)
    (hu : u ∈ W) (hh : 2 ≤ h) (ne : D.Nonempty)
    (fix : ∀ f ∈ D, ∀ g ∈ D, f u = g u)
    (high : ∀ f ∈ D, h ≤ (avail18 F u v f).card)
    (w : shown18 T G (W.erase v) D h m) : shown18 T G W F h (m+1) := by
  obtain ⟨R,g,l,rm,src,inj,cst,edges⟩ := w
  obtain ⟨a,ha⟩ := ne
  have old : R ⊆ ↑W := fun _ hz => mem_of_mem_erase (l hz)
  have nv : v ∉ R := fun h => (mem_erase.mp (l h)).1 rfl
  have keep : u ≠ v → ∀ i, g i u = a u := by
    intro uv i
    obtain ⟨f,hf,s⟩ := src u (mem_erase.mpr ⟨uv,hu⟩) i
    exact s.trans (fix f hf a ha)
  have nu : u ∉ R := by
    intro r
    have same := keep (mem_erase.mp (l r)).1
    have eq := inj u r ((same ⟨0,by omega⟩).trans (same ⟨1,by omega⟩).symm)
    exact Nat.zero_ne_one (congrArg Fin.val eq)
  have none : ∀ x ∈ R, ¬ T.Adj v x := by
    intro y yR ad
    exact nu ((one y (old yR) ad) ▸ yR)
  obtain ⟨b,i,bs⟩ := pick18 (high a ha)
  refine add18 e sub one g src inj cst edges id Function.injective_id b ?_
    (X:=insert v R) (Set.insert_subset (show v ∈ (↑W : Set _) from hv) old)
    (by intro x hx; simp [hx]) (fun _ => i) (by simp) ?_
  · intro j
    obtain ⟨f,hf,eq⟩ := mem_image.mp (bs j)
    obtain ⟨zf,s⟩ := mem_filter.mp hf
    refine ⟨f,zf,eq.symm,?_⟩
    rcases s with r|r
    · exact Or.inl r
    by_cases d : u=v
    · exact Or.inl d
    exact Or.inr ((keep d j).trans r)
  rw [single18 tr R v nv none,rm]

theorem keep18 (tr : T.IsTree) (e : edges18 T G F) (sub : D ⊆ F)
    (one : ∀ y ∈ W, T.Adj v y → y = u) (hv : v ∈ W) (hu : u ∈ W)
    (adj : u=v ∨ T.Adj v u) (hh : 2 ≤ h) (ne : D.Nonempty)
    (w : shown18 T G (W.erase v) D (h*h) m) : shown18 T G W F h m := by
  obtain ⟨R,g,l,rm,src,inj,cst,edges⟩ := w
  have old : R ⊆ ↑W := fun _ hz => mem_of_mem_erase (l hz)
  have nv : v ∉ R := fun h => (mem_erase.mp (l h)).1 rfl
  have lift (i) : ∃ f ∈ F, u=v ∨ g i u = f u := by
    by_cases d : u=v
    · obtain ⟨a,b⟩ := ne
      exact ⟨a,sub b,Or.inl d⟩
    obtain ⟨f,hf,s⟩ := src u (mem_erase.mpr ⟨d,hu⟩) i
    exact ⟨f,sub hf,Or.inr s⟩
  choose z zs zu using lift
  obtain ⟨r,ri,d⟩ := thin18 (h:=h) (fun i => z i v)
  by_cases ur : u ∈ R
  · have rep (i) : ∃ f ∈ F, z (r i) v = f v ∧ (u=v ∨ g (r i) u = f u) :=
      ⟨_,zs _,rfl,zu _⟩
    rcases d with ii|cc
    · refine add18 e sub one g src inj cst edges r ri (fun i => z (r i) v) rep
        (X:=insert v R) (Set.insert_subset (show v ∈ (↑W : Set _) from hv) old)
        (by intro x hx; simp [hx]) (fun _ => ii) (by simp) ?_
      rw [attach18 tr R v u nv ur (adj.resolve_left (mem_erase.mp (l ur)).1)
        (fun y yr => one y (old yr)),rm]
    exact add18 e sub one g src inj cst edges r ri (fun i => z (r i) v) rep
      old (by simp) (fun y => (nv y).elim) (fun _ => cc) rm
  let i : Fin (h*h) := ⟨0,by positivity⟩
  refine add18 e sub one g src inj cst edges r ri (fun _ => z i v) ?_
    old (by simp) (fun y => (nv y).elim) (by simp) rm
  intro j
  refine ⟨z i,zs i,rfl,?_⟩
  by_cases uv : u=v
  · exact Or.inl uv
  exact Or.inr ((cst u (mem_erase.mpr ⟨uv,hu⟩) ur _ _).trans ((zu i).resolve_left uv))

def bound18 (t d k h m C : ℕ) := ∀ (n : ℕ) (T : Gr t) (G : Gr n)
    (F : Table18 t n) (W : Finset (Fin t)), W.card ≤ k → 0 < n → T.IsTree →
    sparseGraph G d → edges18 T G F → agree18 W F →
    C * n^(m-1) < F.card → shown18 T G W F h m

theorem tiny18 (a : agree18 W F) (big : 1 < F.card) : W.Nonempty := by
  obtain ⟨f,p,g,q,d⟩ := one_lt_card.mp big
  by_contra z
  exact d (a f p g q (fun i hi => (z ⟨i,hi⟩).elim))

-- Iterating over active roles also treats disconnected induced forests.
-- When many leaves share an attachment, fix both endpoints and let
-- the leaf vary independently. Otherwise take one value per attachment
-- and thin the larger family of witnesses to make that value constant
-- or injective, so the component count is unchanged.
theorem count18 (t d k h m : ℕ) (hh : 2 ≤ h) :
    ∃ C : ℕ, 0 < C ∧ bound18 t d k h m C := by
  induction k generalizing h m with
  | zero =>
    refine ⟨1,by decide,?_⟩
    intro n T G F W small pos tr s e a large
    have ne := tiny18 a (lt_of_le_of_lt (by rw [one_mul]; exact Nat.succ_le_of_lt (pow_pos pos _)) large)
    exact (not_lt_of_ge small (card_pos.mpr ne)).elim
  | succ k ih =>
    cases m with
    | zero =>
      refine ⟨1,by decide,?_⟩
      intro n T G F W _ _ _ _ e _ large
      exact base18 F (card_pos.mp (by omega)) e W h
    | succ m =>
      obtain ⟨A,ap,lo⟩ := ih (h*h) (m+1) (by nlinarith)
      obtain ⟨B,bp,hi⟩ := ih h m hh
      refine ⟨h*A+(2*d+1)*B,by positivity,?_⟩
      intro n T G F W small pos tr s e a large
      rw [Nat.add_sub_cancel] at large
      have many : 1 < F.card := lt_of_le_of_lt (show 0 < (h*A+(2*d+1)*B)*n^m by positivity) large
      obtain ⟨v,hv,u,hu,adj,one⟩ := leaf18 tr W (tiny18 a many)
      have c : (W.erase v).card ≤ k := by have := card_erase_add_one hv; omega
      by_cases count : h*(A*n^m) < (F.filter fun f => (avail18 F u v f).card < h).card
      · obtain ⟨D,sub,sz,b⟩ := low18 a hu count
        exact keep18 tr e sub one hv hu adj hh (card_pos.mp (by omega))
          (lo n T G D _ c pos tr s (fun f hf => e f (sub hf)) b sz)
      let r := if m = 0 then 0 else B*n^(m-1)
      have est : (2*d+1)*n*r ≤ (2*d+1)*B*n^m := by
        cases m with
        | zero => simp [r]
        | succ m => simp [r,pow_succ]; exact le_of_eq (by ring)
      have total := card_filter_add_card_filter_not (s:=F) (fun f => (avail18 F u v f).card < h)
      rw [add_mul,mul_assoc h] at large
      obtain ⟨D,sub,sz,b,fix,high⟩ := high18 (v:=v) (u:=u) (h:=h) (r:=r)
        a s e adj (by omega)
      have ne := card_pos.mp (show 0 < D.card by omega)
      refine plus18 tr e sub one hv hu hh ne fix high ?_
      by_cases m0 : m=0
      · rw [m0]
        exact base18 D ne (fun f hf => e f (sub hf)) _ h
      exact hi n T G D _ c pos tr s (fun f hf => e f (sub hf)) b (by simpa [r,m0] using sz)

theorem finish18 (step : ∀ t h d m : ℕ, 0 < d → 2 ≤ h → 0 < m →
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (T : Gr t) (G : Gr n) (F : Table18 t n),
      0 < n → T.IsTree → sparseGraph G d → edges18 T G F →
      C * n^(m-1) < F.card → shown18 T G univ F h m) : Audit.A7734.claim_18 := by
  intro t h d m _ hh hd hm
  obtain ⟨C, _, bound⟩ := step t (h+1) d m hd (by omega) hm
  refine ⟨↑(C+1 : ℕ), by positivity, ?_⟩
  intro n T G p hn tr sp many
  let S : Set (T.Copy G) := {f | ∀ x, p (f x) = x}
  let row : T.Copy G → Row18 t n := fun f ↦ f
  let F : Table18 t n := (row '' S).toFinset
  have card : F.card = properCount T G p := by
    have hinj : Function.Injective row := DFunLike.coe_injective
    unfold F
    rw [← Set.ncard_eq_toFinset_card', Set.ncard_image_of_injective S hinj]
    rfl
  have ed : edges18 T G F := by
    intro f hf x y a
    obtain ⟨k, _, rfl⟩ := Set.mem_toFinset.mp hf
    exact k.toHom.map_adj a
  have count : C * n^(m-1) < F.card := by
    rw [card]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self C) (pow_pos hn (m-1)))
    exact_mod_cast many
  obtain ⟨R, g, _, partsEq, mem, inj, fixed, edges⟩ := bound n T G F hn tr sp ed count
  let tag := (finSuccEquiv h).symm
  let φ : Tagged Rᶜ h → Fin n := fun x ↦ g (tag x.val.2) x.val.1
  have role (x : Tagged Rᶜ h) : p (φ x) = x.val.1 := by
    obtain ⟨f, hf, e⟩ := mem x.val.1 (mem_univ _) (tag x.val.2)
    obtain ⟨k, hk, rfl⟩ := Set.mem_toFinset.mp hf
    exact (congrArg p e).trans (hk x.val.1)
  have inject : Function.Injective φ := by
    intro x y e
    have eq := (role x).symm.trans ((congrArg p e).trans (role y))
    refine Subtype.ext (Prod.ext eq ?_)
    by_cases hy : y.val.1 ∈ R
    · unfold φ at e
      rw [eq] at e
      exact tag.injective (inj _ hy e)
    · have hx : x.val.1 ∈ Rᶜ := by rw [eq]; exact hy
      exact (x.property.mp hx).trans (y.property.mp hy).symm
  have mapped (x y : Tagged Rᶜ h) (a : T.Adj x.val.1 y.val.1)
      (b : x.val.1 ∈ Rᶜ ∨ y.val.1 ∈ Rᶜ ∨ x.val.2 = y.val.2) : G.Adj (φ x) (φ y) := by
    have same := edges _ (mem_univ _) _ (mem_univ _) a
    unfold φ
    rcases b with hx | hy | e
    · rw [fixed _ (mem_univ _) hx _ (tag y.val.2)]
      exact same _
    · rw [fixed _ (mem_univ _) hy _ (tag x.val.2)]
      exact same _
    · rw [e]
      exact same _
  refine ⟨Rᶜ, partsEq, ⟨⟨φ, ?_⟩, inject⟩, role⟩
  intro x y a
  rw [expand, fromRel_adj] at a
  rcases a.2 with ⟨a, b⟩ | ⟨a, b⟩
  · exact mapped x y a b
  · exact (mapped y x a b).symm
 
-- [REPAIR] IMPLICIT_GUARD L1092-1097,1112-1118: positive order for a partition into t parts with t positive. Even if some individual parts are empty the frozen role map covers them. Then there are no proper copies, so the positive threshold cannot be met.
theorem prove_claim_18 : Audit.A7734.claim_18 := by
  apply finish18
  intro t h d m _ hh _
  obtain ⟨C,c,b⟩ := count18 t d t h m hh
  refine ⟨C,c,?_⟩
  intro n T G F hn tr s e big
  exact b n T G F univ (by simp) hn tr s e
    (fun f _ g _ same => funext fun i => same i (mem_univ _)) big

end Sub.S10410
