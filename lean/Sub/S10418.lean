import Mathlib
import Audit.A7734

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10418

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
theorem prove_claim_6 : Audit.A7734.claim_6 := by
  intro t h T H a b
  constructor
  · exact ⟨fun l w => (savings6 T H a b w).2 l, lowerBlow6 T H a b⟩
  exact fun w => (savings6 T H a b w).1

end Sub.S10418
