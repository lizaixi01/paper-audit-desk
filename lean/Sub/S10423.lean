import Mathlib
import Audit.A7734

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10423

open SimpleGraph Finset Filter Audit.A7734
open scoped Classical

theorem padIsolated6 {n h : ℕ} {H : Gr h} {X : Type} {K : SimpleGraph X}
    (a : admissible H) (no : H.Free K) (e : X ↪ Fin n) : H.Free (K.map e) := by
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

def transversal6 {t q n : ℕ} (T : Gr t) (e : Fin t × Fin q ↪ Fin n) (f : Fin t → Fin q) :
    T.Copy ((fullBlow T q).map e) :=
  ⟨⟨fun i ↦ e (i, f i),
    fun {i j} a ↦ (map_adj e _ _ _).mpr ⟨(i,f i),(j,f j),a,rfl,rfl⟩⟩,
    fun _ _ eq ↦ congrArg Prod.fst (e.injective eq)⟩

theorem cardBlow6 {t q n : ℕ} (T : Gr t) (e : Fin t × Fin q ↪ Fin n) :
    q ^ t ≤ ((fullBlow T q).map e).copyCount T := by
  have inj : Function.Injective (fun f ↦ (transversal6 T e f).toSubgraph) := by
    intro f g eq
    have im : Set.range (fun i ↦ e (i, f i)) = Set.range (fun i ↦ e (i, g i)) := by
      simpa [Copy.toSubgraph, Subgraph.map_verts, transversal6] using congrArg Subgraph.verts eq
    funext i
    have mem : e (i, f i) ∈ Set.range (fun j ↦ e (j, g j)) := by
      rw [← im]
      exact Set.mem_range_self i
    obtain ⟨j,hj⟩ := mem
    obtain ⟨rfl, he⟩ := Prod.mk.inj (e.injective hj)
    exact he.symm
  have size : Fintype.card (Fin t → Fin q) = q ^ t := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [copyCount_eq_card_image_copyToSubgraph, ← size, ← card_univ]
  apply card_le_card_of_injOn _ _ inj.injOn
  intro f _
  exact mem_image.mpr ⟨transversal6 T e f, mem_univ _, rfl⟩

theorem exBlow6 {t h q n : ℕ} (T : Gr t) (H : Gr h) (b : admissible H)
    (no : H.Free (fullBlow T q)) (space : t*q ≤ n) :
    (q:ℝ)^t ≤ extremal T H n := by
  have size : Fintype.card (Fin t × Fin q) ≤ Fintype.card (Fin n) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using space
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  have fr := padIsolated6 b no e
  let S := {m : ℕ | ∃ G : Gr n, H.Free G ∧ G.copyCount T = m}
  have ub : BddAbove S := by
    have sub : S ⊆ Set.range (fun G : Gr n ↦ G.copyCount T) := by
      rintro m ⟨G,_,rfl⟩
      exact ⟨G,rfl⟩
    exact ((Set.finite_range _).subset sub).bddAbove
  have w := le_csSup ub (show ((fullBlow T q).map e).copyCount T ∈ S from ⟨_,fr,rfl⟩)
  unfold extremal
  exact_mod_cast ((cardBlow6 T e).trans w)

theorem lowerBlow6 {t h : ℕ} (T : Gr t) (H : Gr h) (a : admissible T) (b : admissible H)
    (no : ¬ ∃ s : ℕ, 0 < s ∧ H.IsContained (fullBlow T s)) :
    lowerOrder (extremal T H) t := by
  have ht := a.1
  refine ⟨1 / (2 * (t:ℝ))^t, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop t] with n hn
  let q := n / t
  have qp : 0 < q := Nat.div_pos hn ht
  have fr : H.Free (fullBlow T q) := fun hq ↦ no ⟨q, qp, hq⟩
  have le : n ≤ 2*t*q := calc
    n ≤ t*(q+1) := (Nat.lt_mul_div_succ n ht).le
    _ ≤ t*(q+q) := Nat.mul_le_mul_left t (by omega)
    _ = _ := by ring
  refine le_trans ?_ (exBlow6 T H b fr (Nat.mul_div_le n t))
  rw [Real.rpow_natCast, one_div, inv_mul_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast le) t



open SimpleGraph Finset Filter Audit.A7734
open scoped Classical

theorem labelledCard6 {A B : Type} [Fintype A] [Fintype B]
    (T : SimpleGraph A) (G : SimpleGraph B) : G.labelledCopyCount T = Nat.card (T.Copy G) := by
  unfold labelledCopyCount
  exact Nat.card_eq_fintype_card.symm

theorem fibres6 {A B C : Type} [Finite A] [Finite B] [Finite C]
    (k : A → B) (j : ∀ f g : A, k f = k g → f ≠ g → C)
    (inj : ∀ f g h d f' g' h' d', j f g h d = j f' g' h' d' → f=f' ∧ g=g') :
    Nat.card A ^ 2 ≤ Nat.card B * (Nat.card C + Nat.card A) := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite C
  let S := fun b => univ.filter (fun a => k a = b)
  let P := (univ : Finset B).biUnion fun b => S b ×ˢ S b
  have eq : (∑ b, (S b).card) = Fintype.card A := by
    simpa [S] using (sum_card_fiberwise_eq_card_filter (univ : Finset A) univ k)
  have pc : (∑ b, (S b).card^2) = P.card := by
    unfold P
    rw [card_biUnion]
    · simp [sq]
    intro b _ c _ ne
    apply Finset.disjoint_left.mpr
    intro z p q
    exact ne (((mem_filter.mp (mem_product.mp p).1).2).symm.trans (mem_filter.mp
      (mem_product.mp q).1).2)
  have key (x : ↥P) : k x.val.1 = k x.val.2 := by
    obtain ⟨b,_,h⟩ := mem_biUnion.mp x.property
    exact ((mem_filter.mp (mem_product.mp h).1).2).trans ((mem_filter.mp (mem_product.mp h).2).2).symm
  let code := fun x : ↥P => if d : x.val.1 = x.val.2 then (Sum.inr x.val.1 : C ⊕ A)
    else Sum.inl (j _ _ (key x) d)
  have mono : Function.Injective code := by
    intro x y u
    apply Subtype.ext
    unfold code at u
    split at u <;> split at u
    · rename_i d e
      exact Prod.ext (Sum.inr.inj u) (d.symm.trans ((Sum.inr.inj u).trans e))
    · contradiction
    · contradiction
    · have a := inj _ _ _ _ _ _ _ _ (Sum.inl.inj u)
      exact Prod.ext a.1 a.2
  have b := Fintype.card_le_of_injective _ mono
  rw [Fintype.card_coe,Fintype.card_sum] at b
  have u := sum_mul_sq_le_sq_mul_sq (univ : Finset B) (fun _ => (1:ℕ)) (fun i => (S i).card)
  simp only [one_mul,one_pow,eq,pc,sum_const,card_univ,smul_eq_mul,mul_one] at u
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact u.trans (Nat.mul_le_mul_left _ b)

variable {V : Type} [Fintype V] {n t h s : ℕ}

abbrev dup6 (i : V) (T : SimpleGraph V) :=
  T.comap (fun z : Option V => z.getD i)

theorem double6 (T : SimpleGraph V) (i : V) (G : Gr n) :
    (G.labelledCopyCount T : ℝ)^2 * (n:ℝ) ≤ (n:ℝ) ^ Fintype.card V *
      ((G.labelledCopyCount (dup6 i T) : ℝ) + G.labelledCopyCount T) := by
  let key := fun (f : T.Copy G) (x : {x : V // x ≠ i}) => f x.val
  let row := fun (f g : T.Copy G) (z : Option V) => z.elim (g i) f
  have res (f g : T.Copy G) (h : key f = key g) (x : V) (b : x ≠ i) :
      f x = g x := congrFun h ⟨x,b⟩
  have good (f g : T.Copy G) (h : key f = key g) (d : f ≠ g) (x) :
      f x ≠ g i := by
    intro u
    by_cases z : x=i
    · subst x
      apply d
      refine Copy.ext fun y => ?_
      by_cases b : y=i
      · exact b ▸ u
      exact res _ _ h y b
    exact z (g.injective ((res f g h x z).symm.trans u))
  have existsJ (f g : T.Copy G) (h : key f = key g) (d : f ≠ g) :
      ∃ z : (dup6 i T).Copy G, ∀ a, z a = row f g a := by
    refine ⟨⟨⟨row f g,?_⟩,?_⟩,fun _ => rfl⟩
    · intro a b z
      change T.Adj (a.getD i) (b.getD i) at z
      cases a <;> cases b
      · exact (z.ne rfl).elim
      · rename_i y
        change G.Adj (g i) (f y)
        rw [res f g h y z.ne.symm]
        exact g.toHom.map_adj z
      · rename_i x
        change G.Adj (f x) (g i)
        rw [res f g h x z.ne]
        exact g.toHom.map_adj z
      exact f.toHom.map_adj z
    · intro x y e
      cases x <;> cases y
      · rfl
      · exact (good _ _ h d _ e.symm).elim
      · exact (good _ _ h d _ e).elim
      exact congrArg some (f.injective e)
  choose j app using existsJ
  have u : Nat.card (T.Copy G)^2 ≤ Nat.card ({x : V // x ≠ i} → Fin n) *
      (Nat.card ((dup6 i T).Copy G)+Nat.card (T.Copy G)) := by
    apply fibres6 key j
    intro f g h d f' g' h' d' eq
    have val (a) : row f g a = row f' g' a := by rw [← app f g h d, eq, app f' g' h' d']
    have z : f = f' := Copy.ext fun a => val (some a)
    refine ⟨z,Copy.ext fun a => ?_⟩
    by_cases b : a=i
    · subst a; exact val none
    rw [← res f g h a b,← res f' g' h' a b,z]
  have num : Fintype.card {x : V // x ≠ i} + 1 = Fintype.card V := by
    rw [Fintype.card_subtype_compl (fun x => x=i),Fintype.card_subtype_eq]
    have : Nonempty V := ⟨i⟩
    have := Fintype.card_pos (α:=V)
    omega
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α:={x : V // x ≠ i})] at u
  have v := Nat.mul_le_mul_right n u
  rw [mul_right_comm,← pow_succ,num] at v
  rw [labelledCard6,labelledCard6]
  exact_mod_cast v

theorem back6 (a x y N b : ℝ) (nb : 1 ≤ N) (b1 : b ≤ 1)
    (big : 2 ≤ N^(b/2)) (crude : x ≤ N^a)
    (z : x^2*N ≤ N^a*(y+x)) (v : y ≤ N^(a+1-b)) :
    x ≤ N^(a-b/4) := by
  have pos : 0 < N := by linarith
  have xs := crude.trans (Real.rpow_le_rpow_of_exponent_le nb
    (show a ≤ a+1-b by linarith))
  have w : x^2 * N ≤ (N^(a-b/4))^2 * N := by
    calc
      _ ≤ N^a*(y+x) := z
      _ ≤ N^a*(2*N^(a+1-b)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ N^a*(N^(b/2)*N^(a+1-b)) := by gcongr
      _ = _ := by
        rw [← Real.rpow_add pos,← Real.rpow_add pos,sq,← Real.rpow_add pos]
        conv => rhs; rhs; rw [← Real.rpow_one N]
        rw [← Real.rpow_add pos]
        congr 1
        ring
  nlinarith [le_of_mul_le_mul_right w pos,Real.rpow_pos_of_pos pos (a-b/4)]

def drop6 (H : Gr h) (T : SimpleGraph V) : Prop :=
  ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ G : Gr n, H.Free G →
    (G.labelledCopyCount T : ℝ) ≤ (n:ℝ)^((Fintype.card V:ℝ)-b)

theorem step6 {H : Gr h} {T : SimpleGraph V} (i : V) (p : drop6 H (dup6 i T)) :
    drop6 H T := by
  obtain ⟨b,bp,bl,hi⟩ := p
  have ev : Tendsto (fun n : ℕ => (n:ℝ)^(b/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < b/2)).comp tendsto_natCast_atTop_atTop
  refine ⟨b/4,by positivity,by linarith,?_⟩
  filter_upwards [hi,ev.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1]
    with n l u n1
  intro G no
  have crude : (G.labelledCopyCount T:ℝ) ≤ (n:ℝ)^Fintype.card V := by
    have j := Nat.card_le_card_of_injective (fun f : T.Copy G => (f : V → Fin n))
      DFunLike.coe_injective
    rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α:=V),← labelledCard6] at j
    exact_mod_cast j
  have big := l G no
  rw [Fintype.card_option,Nat.cast_add,Nat.cast_one] at big
  have est := double6 T i G
  rw [← Real.rpow_natCast (n:ℝ) (Fintype.card V)] at crude est
  exact back6 _ _ _ _ _ (by exact_mod_cast n1) bl u crude est big

theorem force6 {T : Gr t} {H : Gr h} (inc : H.IsContained (fullBlow T s)) :
    drop6 H T := by
  let X := Fin t × Fin s
  have main (k : ℕ) (A : Finset X) (left : Fintype.card X ≤ A.card+k)
      (Y : Type) [Fintype Y] (owner : Y → Fin t) (b : Fin t → Y)
      (sec : ∀ i, owner (b i) = i) (f : X → Y) (ii : Set.InjOn f ↑A)
      (tag : ∀ x ∈ A, owner (f x) = x.1) :
      drop6 H (T.comap owner) := by
    induction k generalizing A Y with
    | zero =>
      have full : A = univ := eq_univ_of_card A (by have b := card_le_univ A; omega)
      subst A
      obtain ⟨z⟩ := inc
      have inj : Function.Injective f := fun i j e => ii (mem_univ _) (mem_univ _) e
      have c : (fullBlow T s).Copy (T.comap owner) := by
        refine ⟨⟨f,?_⟩,inj⟩
        intro x y a
        change T.Adj (owner (f x)) (owner (f y))
        rw [tag x (mem_univ _),tag y (mem_univ _)]
        exact a
      refine ⟨1,by norm_num,le_rfl,Eventually.of_forall ?_⟩
      intro n G no
      have zero : G.labelledCopyCount (T.comap owner) = 0 :=
        labelledCopyCount_eq_zero.mpr (by rintro ⟨g⟩; exact no ⟨g.comp (c.comp z)⟩)
      rw [zero,Nat.cast_zero]
      positivity
    | succ k ih =>
      by_cases enough : Fintype.card X ≤ A.card + k
      · exact ih A enough Y owner b sec f ii tag
      obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
        (show A.card < (univ : Finset X).card by rw [card_univ]; omega)
      let g := fun y => if y=x then none else some (f y)
      let r := fun z : Option Y => owner (z.getD (b x.1))
      have gi : Set.InjOn g ↑(insert x A) := by
        intro u pu v pv e
        change u ∈ insert x A at pu
        change v ∈ insert x A at pv
        by_cases a : u=x <;> by_cases d : v=x
        · exact a.trans d.symm
        · simp [g,a,d] at e
        · simp [g,a,d] at e
        simp [g,a,d] at e
        exact ii ((mem_insert.mp pu).resolve_left a) ((mem_insert.mp pv).resolve_left d) e
      have w : ∀ y ∈ insert x A, r (g y) = y.1 := by
        intro y hy
        by_cases a : y=x
        · subst y; simp [r,g,sec]
        simpa [r,g,a] using tag y ((mem_insert.mp hy).resolve_left a)
      apply step6 (b x.1)
      exact ih (insert x A) (by rw [card_insert_of_notMem hx];omega)
        (Option Y) r (fun i => some (b i)) sec g gi w
  exact main (Fintype.card X) ∅ (by simp) (Fin t) id id (fun _ => rfl) Prod.fst
    (by simp) (by simp)

theorem upperEx6 (T : Gr t) (H : Gr h) (_ht : admissible T) (hh : admissible H)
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


theorem savings6 (T : Gr t) (H : Gr h) (a : admissible T) (b : admissible H)
    (w : ∃ s : ℕ, 0 < s ∧ H.IsContained (fullBlow T s)) :
    (∃ e : ℝ, 0 < e ∧ ∀ᶠ n : ℕ in atTop, extremal T H n ≤ (n:ℝ)^((t:ℝ)-e)) ∧
    ¬ lowerOrder (extremal T H) t := by
  obtain ⟨s,_,inc⟩ := w
  obtain ⟨e,ep,_,bound⟩ := force6 inc
  have g : ∀ᶠ n : ℕ in atTop, extremal T H n ≤ (n:ℝ)^((t:ℝ)-e) := by
    filter_upwards [bound] with n hn
    apply upperEx6 T H a b
    intro G no
    have r := hn G no
    rw [Fintype.card_fin] at r
    exact (Nat.cast_le.mpr (copyCount_le_labelledCopyCount (G:=G) (H:=T))).trans r
  refine ⟨⟨e,ep,g⟩,?_⟩
  rintro ⟨c,p,l⟩
  have w : Tendsto (fun n : ℕ => (n:ℝ)^(-e)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop ep).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,lo,hi,sm,pos⟩ := (l.and (g.and ((w.eventually (gt_mem_nhds p)).and
    (eventually_gt_atTop 0)))).exists
  have bad := lo.trans hi
  rw [sub_eq_add_neg,Real.rpow_add (by positivity),Real.rpow_natCast,mul_comm c] at bad
  exact (not_lt_of_ge bad) (mul_lt_mul_of_pos_left sm (by positivity))

-- [REPAIR] IMPLICIT_GUARD L63-66,L85-87,L279-285: t > 0 is needed for floor(n/t) at L285, and h > 0 because an empty forbidden graph embeds in every host and the defining maximum would not exist.
-- [REPAIR] DOMAIN_CLARIFICATION L63-66,85-87,279-282,289-310. Graphs have no isolated vertices. The power bound is asymptotic, with fixed T,H and a positive exponent saving for all sufficiently large n, absorbing the constant from L309.
-- [REPAIR] Proof only L284-310. Add isolated padding to reach n. For the upper bound, duplicate vertices one at a time and count ordered pairs agreeing away from a vertex. This gives a direct power saving without the hypergraph result.
theorem blowProp7 : Audit.A7734.claim_6 := by
  intro t h T H a b
  constructor
  · exact ⟨fun l w => (savings6 T H a b w).2 l, lowerBlow6 T H a b⟩
  exact fun w => (savings6 T H a b w).1

open SimpleGraph Finset Filter Audit.A7734
open scoped Classical

variable {n t h k : ℕ} {G : Gr n} {i j : Fin n}


theorem edge7 (U : G.Subgraph) (e : Complete t ≃g U.coe) (u v : Fin n) :
    U.Adj u v ↔ u ∈ U.verts ∧ v ∈ U.verts ∧ u≠v := by
  refine ⟨fun a => ⟨a.fst_mem,a.symm.fst_mem,a.ne⟩,?_⟩
  rintro ⟨hu,hv,ne⟩
  let x : U.verts := ⟨u,hu⟩
  let y : U.verts := ⟨v,hv⟩
  have hxy : x ≠ y := fun h => ne (congrArg Subtype.val h)
  have h : (Complete t).Adj (e.symm x) (e.symm y) := e.symm.injective.ne hxy
  exact e.symm.map_adj_iff.mp h

theorem verts7 (U : G.Subgraph) (e : Complete t ≃g U.coe) :
    G.IsNClique t U.verts.toFinset := by
  constructor
  · rw [Set.coe_toFinset]
    exact fun u hu v hv ne => U.adj_sub ((edge7 U e u v).mpr ⟨hu,hv,ne⟩)
  rw [Set.toFinset_card,←Fintype.card_congr e.toEquiv,Fintype.card_fin]

theorem copy7 {S : Finset (Fin n)} (cl : G.IsNClique t S) :
    ∃ U : G.Subgraph, Nonempty (Complete t ≃g U.coe) ∧ U.verts.toFinset = S := by
  let e : Fin t ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans cl.2)).symm
  let f : (Complete t).Copy G := {
    toHom := ⟨fun i => (e i).val,fun {i j} ne =>
      cl.1 (e i).property (e j).property (fun h => ne (e.injective (Subtype.ext h)))⟩
    injective' := fun _ _ h => e.injective (Subtype.ext h) }
  refine ⟨f.toSubgraph,⟨f.isoToSubgraph⟩,?_⟩
  ext u
  rw [Set.mem_toFinset,Copy.toSubgraph,Subgraph.map_verts]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (e i).property
  intro hu
  obtain ⟨i,hi⟩ := e.surjective ⟨u,hu⟩
  exact ⟨i,Set.mem_univ _,congrArg Subtype.val hi⟩


theorem inject7 (U V : G.Subgraph) (e : Complete t ≃g U.coe) (g : Complete t ≃g V.coe)
    (eq : U.verts.toFinset = V.verts.toFinset) : U=V := by
  have same := Set.toFinset_inj.mp eq
  apply Subgraph.ext same
  funext u v
  exact propext (by rw [edge7 U e,edge7 V g,same])

theorem countAux7 (G : Gr n) (t : ℕ) (D : Finset G.Subgraph)
    (ok : ∀ U, U ∈ D ↔ Nonempty (Complete t ≃g U.coe)) :
    D.card = (G.cliqueFinset t).card := by
  refine card_bij (fun U _ => U.verts.toFinset) ?_ ?_ ?_
  · intro U h
    obtain ⟨e⟩ := (ok U).mp h
    exact mem_cliqueFinset_iff.mpr (verts7 U e)
  · intro U h V q eq
    obtain ⟨e⟩ := (ok U).mp h
    obtain ⟨g⟩ := (ok V).mp q
    exact inject7 U V e g eq
  intro S h
  obtain ⟨U,e,eq⟩ := copy7 (mem_cliqueFinset_iff.mp h)
  exact ⟨U,(ok U).mpr e,eq⟩

theorem cliqueCount7 (G : Gr n) (t : ℕ) :
    G.copyCount (Complete t) = (G.cliqueFinset t).card := by
  unfold copyCount
  apply countAux7
  intro U
  simp only [mem_filter,mem_univ,true_and]


noncomputable def poly7 (G : Gr n) (t : ℕ) (w : Fin n → ℝ) : ℝ :=
  ∑ S ∈ G.cliqueFinset t, ∏ u ∈ S, w u

noncomputable def obj7 (G : Gr n) (t k : ℕ) (w : Fin n → ℝ) : ℝ :=
  poly7 G t w - (k:ℝ)^k * poly7 G k w

def patch7 (w : Fin n → ℝ) (i j : Fin n) (a b : ℝ) (z : Fin n) : ℝ :=
  if z=i then a else if z=j then b else w z

variable {w : Fin n → ℝ}

theorem patchProd7 (w : Fin n → ℝ) (ne : i≠j) (a b : ℝ) (S : Finset (Fin n)) :
    ∏ u ∈ S, patch7 w i j a b u = (if i ∈ S then a else 1) *
      (if j ∈ S then b else 1) * ∏ u ∈ S, patch7 w i j 1 1 u := by
  have point (u) : patch7 w i j a b u = (if u=i then a else 1) *
      (if u=j then b else 1) * patch7 w i j 1 1 u := by
    by_cases ei : u=i
    · subst u; simp [patch7,ne]
    by_cases ej : u=j
    · subst u; simp [patch7,ne.symm]
    simp [patch7,ei,ej]
  simp_rw [point,prod_mul_distrib,prod_ite_eq']

theorem linear7 (G : Gr n) (w : Fin n → ℝ) (t : ℕ) (ne : i≠j) (non : ¬G.Adj i j)
    (a b : ℝ) :
    (a+b)*poly7 G t (patch7 w i j a b) =
    a*poly7 G t (patch7 w i j (a+b) 0) + b*poly7 G t (patch7 w i j 0 (a+b)) := by
  simp only [poly7,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro S h
  rw [patchProd7 w ne,patchProd7 w ne (a+b) 0,patchProd7 w ne 0 (a+b)]
  have cl := (mem_cliqueFinset_iff.mp h).1
  by_cases hi : i ∈ S
  · have hj : j ∉ S := fun k => non (cl hi k ne)
    simp [hi,hj]
    ring
  by_cases hj : j ∈ S <;> simp [hi,hj] <;> ring

theorem quad7 (G : Gr n) (w : Fin n → ℝ) (t : ℕ) (ne : i≠j) (a b : ℝ) :
    (a+b)^2*poly7 G t (patch7 w i j a b) =
    4*a*b*poly7 G t (patch7 w i j ((a+b)/2) ((a+b)/2)) +
    (a-b)*(a*poly7 G t (patch7 w i j (a+b) 0) - b*poly7 G t (patch7 w i j 0 (a+b))) := by
  simp only [poly7,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro S _
  rw [patchProd7 w ne a b,patchProd7 w ne ((a+b)/2) ((a+b)/2),patchProd7 w ne (a+b) 0,
      patchProd7 w ne 0 (a+b)]
  split_ifs <;> ring


noncomputable def live7 (w : Fin n → ℝ) := univ.filter fun i => 0 < w i

theorem live7_mem : i ∈ live7 w ↔ 0 < w i := by simp [live7]

theorem restore7 (w : Fin n → ℝ) (i j : Fin n) :
    patch7 w i j (w i) (w j) = w := by
  funext u
  unfold patch7
  split_ifs <;> simp_all

def simplex7 (n : ℕ) : Set (Fin n → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem compact7 (n : ℕ) : IsCompact (simplex7 n) := by
  have eq : simplex7 n = Set.Icc 0 1 ∩ {w | ∑ i, w i = (1:ℝ)} := by
    ext w
    constructor
    · rintro ⟨p,s⟩
      exact ⟨⟨p,fun i => (single_le_sum (fun j _ => p j) (mem_univ i)).trans_eq s⟩,s⟩
    exact fun h => ⟨h.1.1,h.2⟩
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

theorem patchSimplex7 (p : w ∈ simplex7 n) (ne : i≠j)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a+b = w i + w j) :
    patch7 w i j a b ∈ simplex7 n := by
  constructor
  · intro u
    unfold patch7
    split_ifs <;> first | assumption | exact p.1 u
  have step (u) : patch7 w i j a b u =
      w u + (if u=i then a-w i else 0) + (if u=j then b-w j else 0) := by
    by_cases ei : u=i
    · subst u; simp [patch7,ne]
    by_cases ej : u=j
    · subst u; simp [patch7,ne.symm]
    simp [patch7,ei,ej]
  simp_rw [step]
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',p.2]
  simp only [mem_univ,ite_true]
  linarith

theorem patchSub7 (hi : 0 < w i) (hj : 0 < w j) (a b : ℝ) :
    live7 (patch7 w i j a b) ⊆ live7 w := by
  intro u hu
  rw [live7_mem] at hu ⊢
  by_cases ei : u=i
  · exact ei.symm ▸ hi
  by_cases ej : u=j
  · exact ej.symm ▸ hj
  simpa [patch7,ei,ej] using hu

theorem patchStrict7 (hi : 0 < w i) (hj : 0 < w j) (ne : i≠j)
    {a b : ℝ} (e : a=0 ∨ b=0) :
    (live7 (patch7 w i j a b)).card < (live7 w).card := by
  apply card_lt_card
  refine ⟨patchSub7 hi hj a b,?_⟩
  intro sub
  rcases e with rfl|rfl
  · have k := live7_mem.mp (sub (live7_mem.mpr hi))
    simp [patch7] at k
  · have k := live7_mem.mp (sub (live7_mem.mpr hj))
    simp [patch7,ne.symm] at k


structure Max7 (G : Gr n) (t k : ℕ) (w : Fin n → ℝ) : Prop where
  point : w ∈ simplex7 n
  maxi : ∀ v ∈ simplex7 n, obj7 G t k v ≤ obj7 G t k w
  strict : ∀ v ∈ simplex7 n, (live7 v).card < (live7 w).card →
    obj7 G t k v < obj7 G t k w

theorem existMax7 (G : Gr n) (t k : ℕ) (pos : 0 < n) : ∃ w, Max7 G t k w := by
  let P := simplex7 n
  let F := obj7 G t k
  have cont : Continuous F := by unfold F obj7 poly7; fun_prop
  have ne : P.Nonempty := ⟨fun i => if i=(⟨0,pos⟩ : Fin n) then 1 else 0,
    fun _ => by dsimp; split <;> norm_num,by simp⟩
  obtain ⟨u,hu,high⟩ := (compact7 n).exists_isMaxOn ne cont.continuousOn
  have ex : ∃ m, ∃ w ∈ P, F u ≤ F w ∧ (live7 w).card=m :=
    ⟨_,u,hu,le_rfl,rfl⟩
  obtain ⟨w,hw,up,c⟩ := Nat.find_spec ex
  refine ⟨w,hw,fun v mv => (high mv).trans up,?_⟩
  intro v mv small
  by_contra! bad
  have lo := Nat.find_min' ex (m:=(live7 v).card) ⟨v,mv,up.trans bad,rfl⟩
  exact small.not_ge (c.symm ▸ lo)

theorem extreme7 (m : Max7 G t k w) (hi : 0 < w i) (hj : 0 < w j) (ne : i≠j) :
    obj7 G t k (patch7 w i j (w i+w j) 0) < obj7 G t k w ∧
    obj7 G t k (patch7 w i j 0 (w i+w j)) < obj7 G t k w := by
  exact ⟨m.strict _ (patchSimplex7 m.point ne (add_pos hi hj).le le_rfl (add_zero _))
      (patchStrict7 hi hj ne (.inr rfl)),
    m.strict _ (patchSimplex7 m.point ne le_rfl (add_pos hi hj).le (zero_add _))
      (patchStrict7 hi hj ne (.inl rfl))⟩

theorem maxClique7 (m : Max7 G t k w) : G.IsClique (live7 w) := by
  intro i mi j mj ne
  have hi := live7_mem.mp mi
  have hj := live7_mem.mp mj
  by_contra no
  obtain ⟨a,b⟩ := extreme7 m hi hj ne
  have eq : (w i+w j)*obj7 G t k w =
      w i*obj7 G t k (patch7 w i j (w i+w j) 0) +
      w j*obj7 G t k (patch7 w i j 0 (w i+w j)) := by
    have l (u) := linear7 G w u ne no (w i) (w j)
    simp only [restore7] at l
    unfold obj7
    linarith only [l t,congrArg ((k:ℝ)^k*·) (l k)]
  linarith only [eq,mul_lt_mul_of_pos_left a hi,mul_lt_mul_of_pos_left b hj]


theorem polyOn7 {S : Finset (Fin n)} (cl : G.IsClique S)
    (z : ∀ u ∉ S, w u=0) (t : ℕ) :
    poly7 G t w = ∑ A ∈ S.powersetCard t, ∏ u ∈ A, w u := by
  symm
  apply sum_subset
  · intro A h
    obtain ⟨sub,c⟩ := mem_powersetCard.mp h
    exact mem_cliqueFinset_iff.mpr ⟨fun _ a _ b ne => cl (sub a) (sub b) ne,c⟩
  intro A h no
  have nsub : ¬ A ⊆ S := fun sub => no
    (mem_powersetCard.mpr ⟨sub,(mem_cliqueFinset_iff.mp h).2⟩)
  obtain ⟨u,mu,nu⟩ := Finset.not_subset.mp nsub
  exact prod_eq_zero mu (z u nu)

theorem flipPoly7 (cl : G.IsClique (live7 w)) (p : w ∈ simplex7 n)
    (hi : 0 < w i) (hj : 0 < w j) (ne : i≠j) (a : ℝ) (t : ℕ) :
    poly7 G t (patch7 w i j a 0) = poly7 G t (patch7 w i j 0 a) := by
  let e := Equiv.swap i j
  have zero (a b : ℝ) (u) (hu : u ∉ live7 w) : patch7 w i j a b u = 0 := by
    have ni : u≠i := by rintro rfl; exact hu (live7_mem.mpr hi)
    have nj : u≠j := by rintro rfl; exact hu (live7_mem.mpr hj)
    have eq : w u = 0 := le_antisymm (le_of_not_gt (fun h => hu (live7_mem.mpr h))) (p.1 u)
    simp [patch7,ni,nj,eq]
  have sw (u) : patch7 w i j a 0 u = patch7 w i j 0 a (e u) := by
    by_cases ni : u=i
    · subst u; simp [e,patch7,ne.symm]
    by_cases nj : u=j
    · subst u; simp [e,patch7,ne.symm]
    simp [patch7,e,Equiv.swap_apply_of_ne_of_ne ni nj,ni,nj]
  have keep (u) (mu : u ∈ live7 w) : e u ∈ live7 w := by
    by_cases ni : u=i
    · subst u; simpa [e] using live7_mem.mpr hj
    by_cases nj : u=j
    · subst u; simpa [e] using live7_mem.mpr hi
    simpa [e,Equiv.swap_apply_of_ne_of_ne ni nj] using mu
  have perm (A : Finset (Fin n)) (h : A ∈ (live7 w).powersetCard t) :
      A.image e ∈ (live7 w).powersetCard t := by
    obtain ⟨sub,c⟩ := mem_powersetCard.mp h
    rw [mem_powersetCard,card_image_of_injective _ e.injective]
    exact ⟨image_subset_iff.mpr fun u mu => keep u (sub mu),c⟩
  have twice (A : Finset (Fin n)) : (A.image e).image e = A := by
    simp [e,image_image,Function.comp_def]
  rw [polyOn7 cl (zero a 0),polyOn7 cl (zero 0 a)]
  refine sum_bij (fun A _ => A.image e) perm ?_ ?_ ?_
  · intro A _ B _ eq
    rw [←twice A,←twice B,eq]
  · exact fun A h => ⟨_,perm A h,twice A⟩
  intro A _
  rw [prod_image e.injective.injOn]
  exact prod_congr rfl fun u _ => sw u


theorem averaging7 {A B D a b : ℝ} (ap : 0 < a) (bp : 0 < b) (lt : B < A) (le : D ≤ A)
    (rel : (a+b)^2*A = 4*a*b*D+(a-b)*(a*B-b*B)) : a=b := by
  by_contra ne
  have pos := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
  linarith only [rel,mul_lt_mul_of_pos_left lt pos,mul_le_mul_of_nonneg_left le
    (show 0 ≤ 4*a*b by positivity)]

theorem maxEqual7 (m : Max7 G t k w) (hi : 0 < w i) (hj : 0 < w j) : w i = w j := by
  by_cases ne : i=j
  · rw [ne]
  let a := w i
  let b := w j
  let L := patch7 w i j (a+b) 0
  let R := patch7 w i j 0 (a+b)
  let M := patch7 w i j ((a+b)/2) ((a+b)/2)
  have pos : 0 ≤ (a+b)/2 := (half_pos (add_pos hi hj)).le
  have mid : M ∈ simplex7 n := patchSimplex7 m.point ne pos pos (by unfold a b; ring)
  have symm : obj7 G t k L = obj7 G t k R := by
    unfold obj7 L R
    rw [flipPoly7 (maxClique7 m) m.point hi hj ne _ t,
      flipPoly7 (maxClique7 m) m.point hi hj ne _ k]
  have lin (u) : (a+b)^2*poly7 G u w = 4*a*b*poly7 G u M +
      (a-b)*(a*poly7 G u L - b*poly7 G u R) := by
    simpa only [restore7] using quad7 G w u ne (w i) (w j)
  apply averaging7 hi hj (extreme7 m hi hj ne).1 (m.maxi M mid)
  change (a+b)^2*obj7 G t k w = 4*a*b*obj7 G t k M +
    (a-b)*(a*obj7 G t k L - b*obj7 G t k L)
  have e : (a+b)^2*obj7 G t k w = 4*a*b*obj7 G t k M +
      (a-b)*(a*obj7 G t k L - b*obj7 G t k R) := by
    unfold obj7
    linarith only [lin t,congrArg ((k:ℝ)^k*·) (lin k)]
  rwa [←symm] at e

noncomputable def ratio7 (m t : ℕ) := (m.choose t : ℝ)/(m:ℝ)^t

theorem maxVal7 (m : Max7 G t k w) :
    ∃ l : ℕ, 0 < l ∧ ∀ u, poly7 G u w = ratio7 l u := by
  let S := live7 w
  have zero (u) (h : u ∉ S) : w u = 0 :=
    le_antisymm (le_of_not_gt (fun a => h (live7_mem.mpr a))) (m.point.1 u)
  have total : ∑ i ∈ S, w i = 1 := by
    rw [sum_subset (subset_univ S) (fun i _ a => zero i a)]
    exact m.point.2
  have ne : S.Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no,sum_empty] at total
    norm_num at total
  have pos : 0 < S.card := card_pos.mpr ne
  have same (i) (mi : i ∈ S) : w i = 1/(S.card:ℝ) := by
    have c : ∑ j ∈ S, w j = ∑ _ ∈ S, w i := sum_congr rfl fun j mj =>
      maxEqual7 m (live7_mem.mp mj) (live7_mem.mp mi)
    rw [c,sum_const,nsmul_eq_mul] at total
    exact (eq_div_iff (by positivity : (S.card:ℝ) ≠ 0)).mpr ((mul_comm _ _).trans total)
  refine ⟨S.card,pos,?_⟩
  intro u
  rw [polyOn7 (maxClique7 m) zero]
  have step (A) (ma : A ∈ S.powersetCard u) :
      ∏ i ∈ A, w i = (1/(S.card:ℝ))^u := by
    obtain ⟨sub,c⟩ := mem_powersetCard.mp ma
    rw [←c,←prod_const]
    exact prod_congr rfl fun i mi => same i (sub mi)
  rw [sum_congr rfl step,sum_const,card_powersetCard,nsmul_eq_mul]
  simp [ratio7,div_eq_mul_inv]


theorem ratioMono7 {m q : ℕ} (t : ℕ) (mp : 0 < m) (le : m ≤ q) :
    ratio7 m t ≤ ratio7 q t := by
  have prod (z : ℕ) : m.descFactorial z * q^z ≤ q.descFactorial z * m^z := by
    induction z with
    | zero => simp
    | succ z ih =>
      have fac : (m-z)*q ≤ (q-z)*m := by
        by_cases h : m ≤ z
        · simp [Nat.sub_eq_zero_of_le h]
        have hz : z ≤ m := by omega
        have l : (m-z)*q + z*q = m*q := by rw [←add_mul,Nat.sub_add_cancel hz]
        have r : (q-z)*m + z*m = q*m := by rw [←add_mul,Nat.sub_add_cancel (hz.trans le)]
        nlinarith only [l,r,Nat.mul_le_mul_left z le]
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ,pow_succ]
      exact (show _ = (m-z)*q*(m.descFactorial z*q^z) by ring).trans_le
        ((Nat.mul_le_mul fac ih).trans_eq (by ring))
  have qp : 0 < q := by omega
  unfold ratio7
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hi := prod t
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc,mul_assoc] at hi
  exact_mod_cast Nat.le_of_mul_le_mul_left hi (Nat.factorial_pos t)

theorem chooseBound7 (m t k : ℕ) (mp : 0 < m) (kp : 0 < k-1) :
    ratio7 m t - (k:ℝ)^k * ratio7 m k ≤ ratio7 (k-1) t := by
  by_cases h : m < k
  · exact (sub_le_self _ (by unfold ratio7; positivity)).trans
      (ratioMono7 t mp (by omega))
  have kpos : 0 < k := by omega
  have lb := ratioMono7 k kpos (not_lt.mp h)
  have e : 1 ≤ (k:ℝ)^k * ratio7 m k := by
    apply le_trans _ (mul_le_mul_of_nonneg_left lb (by positivity : 0 ≤ (k:ℝ)^k))
    simp only [ratio7,Nat.choose_self,Nat.cast_one]
    field_simp
    exact le_rfl
  have ub : ratio7 m t ≤ 1 :=
    (div_le_one (by positivity : (0:ℝ) < m^t)).mpr (by exact_mod_cast Nat.choose_le_pow m t)
  exact (sub_nonpos.mpr (ub.trans e)).trans (by unfold ratio7; positivity)


theorem const7 (G : Gr n) (t : ℕ) :
    poly7 G t (fun _ => 1/(n:ℝ)) = G.copyCount (Complete t) / (n:ℝ)^t := by
  have step (A) (ma : A ∈ G.cliqueFinset t) :
      ∏ _i ∈ A, 1/(n:ℝ) = (1/(n:ℝ))^t := by
    rw [prod_const,(mem_cliqueFinset_iff.mp ma).2]
  rw [poly7,sum_congr rfl step,sum_const,nsmul_eq_mul,cliqueCount7]
  simp [div_eq_mul_inv]

theorem penalty7 (G : Gr n) (t k : ℕ) (np : 0 < n) (kp : 0 < k-1) :
    G.copyCount (Complete t)/(n:ℝ)^t - (k:ℝ)^k*(G.copyCount (Complete k)/(n:ℝ)^k) ≤
      ratio7 (k-1) t := by
  obtain ⟨w,m⟩ := existMax7 G t k np
  obtain ⟨l,lp,val⟩ := maxVal7 m
  have point : (fun _ => 1/(n:ℝ)) ∈ simplex7 n := by
    refine ⟨fun _ => by positivity,?_⟩
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  rw [←const7,←const7]
  apply (m.maxi _ point).trans
  rw [obj7,val,val]
  exact chooseBound7 _ _ _ lp kp


theorem upper7 {H : Gr h} (ht : 2 ≤ t) (hh : admissible H) (col : H.Colorable k)
    (tk : t < k) : upperLeading (extremal (Complete t) H)
       (((k-1).choose t : ℝ) / ((k:ℝ)-1)^t) t := by
  have inc : H.IsContained (fullBlow (Complete k) h) := by
    obtain ⟨c⟩ := col
    refine ⟨⟨⟨fun i => (c i,i),?_⟩,fun _ _ e => congrArg Prod.snd e⟩⟩
    intro i j h
    exact c.valid h
  have adm : admissible (Complete t) := by
    refine ⟨by omega,?_⟩
    intro i
    by_cases v : i.val=0
    · exact ⟨⟨1,by omega⟩,fun h => by have := congrArg Fin.val h; simp [v] at this⟩
    exact ⟨⟨0,by omega⟩,fun h => v (congrArg Fin.val h)⟩
  obtain ⟨b,bp,_,bound⟩ := force6 inc
  have small : Tendsto (fun n : ℕ => (n:ℝ)^(-b)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop bp).comp tendsto_natCast_atTop_atTop
  have kp : 0 < k := by omega
  intro ε ep
  have lim := small.eventually (gt_mem_nhds (show (0:ℝ) < ε/(k:ℝ)^k by positivity))
  filter_upwards [bound,lim,eventually_gt_atTop 0] with n top low pos
  apply upperEx6 _ _ adm hh
  intro G free
  have s := top G free
  have d : (G.copyCount (Complete k):ℝ) ≤ (n:ℝ)^((k:ℝ)-b) := by
    rw [Fintype.card_fin] at s
    exact (Nat.cast_le.mpr (copyCount_le_labelledCopyCount (G:=G) (H:=Complete k))).trans s
  rw [sub_eq_add_neg,Real.rpow_add (by positivity),Real.rpow_natCast] at d
  have decay : (k:ℝ)^k * ((G.copyCount (Complete k):ℝ)/(n:ℝ)^k) < ε := by
    apply (lt_div_iff₀' (by positivity : (0:ℝ) < (k:ℝ)^k)).mp
    exact lt_of_le_of_lt ((div_le_iff₀' (by positivity : (0:ℝ) < (n:ℝ)^k)).mpr d) low
  have p := penalty7 G t k pos (by omega)
  unfold ratio7 at p
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at p
  rw [Real.rpow_natCast]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^t)).mp (by linarith only [p,decay])


open SimpleGraph Finset Filter Audit.A7734
open scoped Classical

-- In the Turán graph, use the first n / r vertices of each residue class.
abbrev Chosen7 (r t : ℕ) := ↥((univ : Finset (Fin r)).powersetCard t)

noncomputable def index7 {r t : ℕ} (S : Chosen7 r t) : Fin t ≃ ↥S.val :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact (mem_powersetCard.mp S.property).2)).symm

def slot7 {n r : ℕ} (i : Fin r) (j : Fin (n/r)) : Fin n :=
  ⟨i.val+r*j.val,by
    have p := i.isLt
    have v := Nat.mul_le_mul_left r j.isLt
    have k := Nat.mul_div_le n r
    rw [Nat.mul_succ] at v
    omega⟩

theorem class7 {n r : ℕ} (i : Fin r) (j : Fin (n/r)) : (slot7 i j).val % r = i.val := by
  simp [slot7,Nat.mod_eq_of_lt i.isLt]

theorem distinct7 {n r : ℕ} (i a : Fin r) (j b : Fin (n/r)) (e : slot7 i j = slot7 a b) :
    i=a ∧ j=b := by
  have c : i = a := Fin.ext (by rw [←class7 i j,e,class7])
  subst a
  have p : 0 < r := Nat.zero_lt_of_lt i.isLt
  exact ⟨rfl,Fin.ext (Nat.eq_of_mul_eq_mul_left p (Nat.add_left_cancel (congrArg Fin.val e)))⟩

noncomputable def select7 {n r t : ℕ} (S : Chosen7 r t) (f : Fin t → Fin (n/r)) :
    (Complete t).Copy (turanGraph n r) := by
  let x := fun i => slot7 (index7 S i).val (f i)
  have d (i j : Fin t) (e : (x i).val % r = (x j).val % r) : i=j := by
    apply (index7 S).injective
    apply Subtype.ext
    apply Fin.ext
    simpa only [x,class7] using e
  exact ⟨⟨x,fun {i j} a => (turanGraph_adj).mpr (fun e => a (d i j e))⟩,
    fun i j e => d i j (congrArg (fun z : Fin n => z.val % r) e)⟩

theorem distinctSelect7 {n r t : ℕ} {S T : Chosen7 r t} {f g : Fin t → Fin (n/r)}
    (e : (select7 S f).toSubgraph = (select7 T g).toSubgraph) : S=T ∧ f=g := by
  have b : Set.range (fun i => slot7 (index7 S i).val (f i)) =
      Set.range (fun i => slot7 (index7 T i).val (g i)) := by
    simpa [Copy.toSubgraph,Subgraph.map_verts,select7] using congrArg Subgraph.verts e
  have a (i) : ∃ j, (index7 S i).val = (index7 T j).val ∧ f i=g j := by
    have u : slot7 (index7 S i).val (f i) ∈
        Set.range (fun j => slot7 (index7 T j).val (g j)) := by
      rw [←b]
      exact Set.mem_range_self i
    obtain ⟨j,h⟩ := u
    exact ⟨j,distinct7 _ _ _ _ h.symm⟩
  have c : S=T := by
    apply Subtype.ext
    apply eq_of_subset_of_card_le
    · intro z u
      obtain ⟨i,p⟩ := (index7 S).surjective ⟨z,u⟩
      obtain ⟨j,h,_⟩ := a i
      rw [p] at h
      change z = (index7 T j).val at h
      rw [h]
      exact (index7 T j).property
    rw [(mem_powersetCard.mp T.property).2,(mem_powersetCard.mp S.property).2]
  subst T
  refine ⟨rfl,funext fun i => ?_⟩
  obtain ⟨j,h,w⟩ := a i
  exact ((index7 S).injective (Subtype.ext h)).symm ▸ w

theorem turanCopies7 (n r t : ℕ) : r.choose t * (n/r)^t ≤
    (turanGraph n r).copyCount (Complete t) := by
  have size : Fintype.card (Chosen7 r t × (Fin t → Fin (n/r))) = r.choose t * (n/r)^t := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    simp [Chosen7]
  rw [←size,←card_univ,copyCount_eq_card_image_copyToSubgraph]
  refine card_le_card_of_injOn (fun p => (select7 p.1 p.2).toSubgraph) ?_ ?_
  · exact fun p _ => mem_image.mpr ⟨select7 p.1 p.2,mem_univ _,rfl⟩
  intro p _ q _ e
  exact Prod.ext (distinctSelect7 e).1 (distinctSelect7 e).2

theorem finiteLower7 {h r : ℕ} {H : Gr h} (col : ¬H.Colorable r) (p : 0 < r) (n t : ℕ) :
    (r.choose t : ℝ)*(↑(n/r:ℕ):ℝ)^t ≤ extremal (Complete t) H n := by
  have fr : H.Free (turanGraph n r) := by
    rintro ⟨f⟩
    apply col
    refine ⟨Coloring.mk (fun i => ⟨(f i).val % r,Nat.mod_lt _ p⟩) ?_⟩
    intro i j a e
    exact (turanGraph_adj.mp (f.toHom.map_adj a)) (congrArg Fin.val e)
  let D := {m : ℕ | ∃ G : Gr n, H.Free G ∧ G.copyCount (Complete t) = m}
  have ub : BddAbove D := by
    have sub : D ⊆ Set.range (fun G : Gr n => G.copyCount (Complete t)) := by
      rintro m ⟨G,_,rfl⟩
      exact ⟨G,rfl⟩
    exact ((Set.finite_range _).subset sub).bddAbove
  have z := le_csSup ub (show (turanGraph n r).copyCount (Complete t) ∈ D from ⟨_,fr,rfl⟩)
  unfold extremal
  exact_mod_cast (turanCopies7 n r t).trans z

theorem lower7 {t h k : ℕ} {H : Gr h} (ht : 2 ≤ t) (hh : admissible H)
    (col : ¬ H.Colorable (k-1)) (tk : t < k) :
    lowerLeading (extremal (Complete t) H) (((k-1).choose t : ℝ) / ((k:ℝ)-1)^t) t := by
  obtain ⟨_,_⟩ := hh
  let r := k-1
  have p : 0 < r := by unfold r;omega
  have c : (k:ℝ)-1 = r := by unfold r;rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [c]
  intro ε ep
  have l : Tendsto (fun n : ℕ => (r.choose t:ℝ) * (1/(r:ℝ) - 1/(n:ℝ))^t) atTop
      (nhds ((r.choose t:ℝ)/(r:ℝ)^t)) := by
    have u := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_sub (1/(r:ℝ))).pow t
    simpa only [sub_zero,div_pow,one_pow,mul_one_div] using u.const_mul (r.choose t:ℝ)
  filter_upwards [l.eventually (lt_mem_nhds (sub_lt_self _ ep)),eventually_ge_atTop r] with n u z
  have np : 0 < n := p.trans_le z
  have rp : 0 < (r:ℝ) := by exact_mod_cast p
  have sp : 0 < (n:ℝ) := by exact_mod_cast np
  have le : (r:ℝ) ≤ n := by exact_mod_cast z
  have j : (n:ℝ) ≤ (r:ℝ) * ((↑(n/r:ℕ):ℝ) + 1) := by exact_mod_cast (Nat.lt_mul_div_succ n p).le
  have w : (1/(r:ℝ) - 1/(n:ℝ)) * n ≤ (↑(n/r:ℕ):ℝ) := by
    rw [sub_mul,one_div_mul_cancel sp.ne',sub_le_iff_le_add,mul_comm,←mul_div_assoc,mul_one,div_le_iff₀ rp]
    linarith
  have b : 0 ≤ (1/(r:ℝ) - 1/(n:ℝ)) * n :=
    mul_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le rp le)) sp.le
  rw [Real.rpow_natCast]
  apply le_trans (mul_le_mul_of_nonneg_right (le_of_lt u) (pow_nonneg sp.le t))
  rw [mul_assoc,←mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b w t) (Nat.cast_nonneg _)).trans
    (finiteLower7 col p n t)


open SimpleGraph Finset Filter Audit.A7734
open scoped Classical

theorem completeAdm7 {t : ℕ} (ht : 2 ≤ t) : admissible (Complete t) := by
  refine ⟨by omega,fun x => ?_⟩
  let i : Fin t := ⟨0,by omega⟩
  let j : Fin t := ⟨1,by omega⟩
  by_cases eq : x=i
  · exact ⟨j,show x ≠ j by rw [eq]; exact fun e => absurd (congrArg Fin.val e) (by decide : (0:ℕ) ≠ 1)⟩
  exact ⟨i,eq⟩

theorem finish7 (blow : Audit.A7734.claim_6)
    (up : ∀ {t h k : ℕ} {H : Gr h}, 2 ≤ t → admissible H → H.Colorable k → t < k →
      upperLeading (extremal (Complete t) H) (((k-1).choose t : ℝ) / ((k:ℝ)-1)^t) t)
    (lo : ∀ {t h k : ℕ} {H : Gr h}, 2 ≤ t → admissible H → ¬ H.Colorable (k-1) → t < k →
      lowerLeading (extremal (Complete t) H) (((k-1).choose t : ℝ) / ((k:ℝ)-1)^t) t) :
    Audit.A7734.claim_7 := by
  intro t h H ht hh
  constructor
  · rw [(blow t h (Complete t) H (completeAdm7 ht) hh).1,←not_le,chromaticNumber_le_iff_colorable]
    apply not_congr
    constructor
    · rintro ⟨s,_,⟨f⟩⟩
      exact ⟨⟨fun i => (f i).1,fun {_ _} a => f.toHom.map_adj a⟩⟩
    rintro ⟨c⟩
    exact ⟨h,hh.1,⟨⟨⟨fun i => (c i,i),fun {_ _} a => c.valid a⟩,
      fun _ _ z => congrArg Prod.snd z⟩⟩⟩
  intro k eq tk
  have col : H.Colorable k := chromaticNumber_le_iff_colorable.mp eq.le
  have nc : ¬ H.Colorable (k-1) := by
    rw [← chromaticNumber_le_iff_colorable,eq,not_le]
    exact_mod_cast (show k-1 < k by omega)
  exact ⟨up ht hh col tk,lo ht hh nc tk⟩

-- [REPAIR] IMPLICIT_GUARD L63-66,L85-87,L310-319: the global no-isolates convention on the two graphs gives t at least two, and H is nonempty so that the defining maximum exists.
-- [REPAIR] PROOF_COMPLETION L326-339: keep the lower construction with equal-size choices in each residue class, and maximize the t-clique polynomial minus k^k times the k-clique polynomial for the upper estimate.
theorem prove_claim_7 : Audit.A7734.claim_7 := finish7 blowProp7 upper7 lower7

end Sub.S10423
