import Mathlib
import Audit.A7734

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10413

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
theorem treeStep4 : Audit.A7734.claim_18 := by
  apply finish18
  intro t h d m _ hh _
  obtain ⟨C,c,b⟩ := count18 t d t h m hh
  refine ⟨C,c,?_⟩
  intro n T G F hn tr s e big
  exact b n T G F univ (by simp) hn tr s e
    (fun f _ g _ same => funext fun i => same i (mem_univ _)) big



open SimpleGraph Finset Audit.A7734
open scoped Classical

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

theorem copiesUpper4 (step : Audit.A7734.claim_18) (t h m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : Gr t) (H : Gr h), admissible T → admissible H →
      T.IsTree → H.IsTree → IsGreatest (possiblePowers T H) m → ∀ (n : ℕ), 0 < n →
      ∀ G : Gr n, H.Free G → (G.copyCount T : ℝ) ≤ C*(n:ℝ)^m := by
  by_cases pos : 0 < t ∧ 0 < h
  · obtain ⟨ht, hh⟩ := pos
    obtain ⟨C, hc, bound⟩ := step t h h (m+1) ht hh hh (by omega)
    refine ⟨C * (t:ℝ)^t, by positivity, ?_⟩
    intro T H _ _ tr tree top n hn G free
    have estimate (p : Fin n → Fin t) : (properCount T G p : ℝ) ≤ C*(n:ℝ)^m := by
      by_contra! large
      obtain ⟨U, eq, f, _⟩ := bound n T G p hn tr (freeSparse4 tree free)
        (by simpa using large.le)
      have noCopy : H.Free (expand T U h) := fun ⟨g⟩ ↦ free ⟨f.comp g⟩
      have impossible : m+1 ≤ m := top.2 ⟨U, noCopy, eq⟩
      omega
    apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)^n by positivity)
    calc
      _ ≤ (∑ p : Fin n → Fin t, (properCount T G p : ℝ)) * (t:ℝ)^t := by
        exact_mod_cast roleCount4 T G
      _ ≤ (∑ _ : Fin n → Fin t, C*(n:ℝ)^m) * (t:ℝ)^t :=
        mul_le_mul_of_nonneg_right (sum_le_sum fun p _ ↦ estimate p) (by positivity)
      _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow]
        ring
  · refine ⟨1, one_pos, ?_⟩
    intro _ _ ht hh
    exact (pos ⟨ht.1, hh.1⟩).elim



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

theorem uniform4 (size : ∀ (t : ℕ) (T : Gr t), T.IsTree → ∀ U, parts T U ≤ t)
    (up : ∀ t h m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (T : Gr t) (H : Gr h),
      admissible T → admissible H → T.IsTree → H.IsTree → IsGreatest (possiblePowers T H) m →
      ∀ (n : ℕ), 0 < n → ∀ G : Gr n, H.Free G → (G.copyCount T : ℝ) ≤ C*(n:ℝ)^m) :
    Audit.A7734.claim_4 := by
  intro t h
  choose C cp ub using up t h
  let S := ∑ m ∈ range (t+1), C m
  have cc (m) (hm : m ≤ t) : C m ≤ S :=
    single_le_sum (f:=C) (fun i _ => (cp i).le) (mem_range.mpr (by omega))
  refine ⟨1/(4*(t:ℝ)+1)^t,S,by positivity,(cp 0).trans_le (cc 0 (Nat.zero_le _)),?_⟩
  intro T H ht hh tr hr m w
  obtain ⟨U,no,u⟩ := w.1
  have small := size _ T tr U
  filter_upwards [eventually_ge_atTop (2*t)] with n big
  refine ⟨by rw [← u]; exact lower4 T ht.1 hh no small big,?_⟩
  apply (upperEx4 T H ht hh _ (ub m T H ht hh tr hr w n (by have := ht.1;omega))).trans
  exact mul_le_mul_of_nonneg_right (cc m (u ▸ small)) (by positivity)

-- [REPAIR] L74, L191-198, L1239-1253: the stated Theta bound concerns large n. Use floor(n/(2t)) copies, padding with isolated vertices, for every n at least 2t. IsGreatest expresses L182-185 where the maximum is defined. Graphs have no isolated vertices by L85.
-- [REPAIR] Proof only L1255-1268. Use the counting lemma with m+1 to force m+1 components. Include the role factor t^t, and sum the upper constants for every possible exponent from 0 to t.
theorem prove_claim_4 : Audit.A7734.claim_4 := by
  refine uniform4 ?_ (copiesUpper4 treeStep4)
  intro t T tr U
  have z := euler18 tr Uᶜ
  rw [compl_compl] at z
  have g : (Uᶜ : Set (Fin t)).ncard ≤ t := by
    simpa using Set.ncard_le_ncard (Set.subset_univ (Uᶜ : Set (Fin t)))
  omega

end Sub.S10413
