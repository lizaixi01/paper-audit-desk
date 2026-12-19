import Mathlib
import Audit.A4401

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8018

open Audit.A4401 Finset
open scoped Classical
variable {k a q : ℕ} {h : ℕ → ℕ}

-- Clear the denominators before comparing the two branches of F.
noncomputable def size (k : ℕ) : ℝ := k*((k:ℝ)-1)

theorem sizePos (hk : 2≤k) : 0 < size k := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  exact mul_pos (by linarith) (by linarith)

theorem scaled (hk : 2≤k) (j : ℕ) :
    size k * ratioF k j = (2*(k:ℝ)-j)*(j-1:ℝ) := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  have pk : 0 < (k:ℝ) := by linarith
  have dk : 0 < (k:ℝ)-1 := by linarith
  unfold size ratioF
  field_simp

theorem complement (hk : 2≤k) (j : ℕ) :
    size k*(1-ratioF k j) = ((k:ℝ)-j)*(k-j+1:ℝ) := by
  rw [mul_sub,scaled hk]
  unfold size
  ring

theorem scaledHead (hk : 2≤k-a) (j : ℕ) (hj : a≤j) :
    size (k-a)*(1-ratioF (k-a) (j-a)) = size k*(1-ratioF k j) := by
  rw [complement hk,complement (by omega : 2≤k),
    Nat.cast_sub (show a≤k by omega),Nat.cast_sub hj]
  ring

theorem splitSum {M : Type} [AddCommMonoid M] (hq : 1 ≤ q) (f : ℕ→M) :
    (∑ i∈Icc 1 q, f i) = f 1 + ∑ i∈Icc 2 q, f i := by
  have eq : Icc 1 q = insert 1 (Icc 2 q) := by
    ext i;simp only [mem_insert,mem_Icc];omega
  rw [eq,sum_insert (by simp)]

theorem endBounds (hq : 2 ≤ q) (hh : 2 ≤ h 1)
    (mono : ∀ i, 1 ≤ i → i < q → h i  ≤  h (i+1))
    (budget : (∑ i ∈ Icc 1 q, (h i-1))  ≤  k-1) :
    (∀ i ∈ Icc 2 q, h 1  ≤  h i) ∧ h 1+1  ≤  k ∧
    (∑ i ∈ Icc 2 q, ((h i:ℝ)-1))  ≤  (k:ℝ)-h 1 := by
  have grow (i : ℕ) (hi : 1 ≤ i) : i ≤ q → h 1 ≤ h i := by
    induction i,hi using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ i hi ih => exact fun le => (ih (by omega)).trans (mono i hi le)
  have high (i) (hi : i∈Icc 2 q) : h 1 ≤ h i :=
    grow i (le_trans (by decide : 1 ≤ 2) (mem_Icc.mp hi).1) (mem_Icc.mp hi).2
  rw [splitSum (by omega : 1 ≤ q)] at budget
  have h2 := grow 2 (by decide) hq
  have cnt : h 2-1  ≤  ∑ i ∈ Icc 2 q, (h i-1) :=
    single_le_sum (fun i _ => Nat.zero_le (h i-1)) (mem_Icc.mpr ⟨le_rfl,hq⟩)
  refine ⟨high,by omega,?_⟩
  have eq (i) (hi : i∈Icc 2 q) : (h i:ℝ)-1=((h i-1:ℕ):ℝ) := by
    have := high i hi
    rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [sum_congr rfl eq,←Nat.cast_sum,le_sub_iff_add_le]
  exact_mod_cast (show (∑ i ∈ Icc 2 q, (h i-1))+h 1  ≤  k by omega)

noncomputable def tail (q : ℕ) (h : ℕ → ℕ) := ∑ i∈Icc 2 q, ((h i:ℝ)-1)

theorem tailEq (hq : 2 ≤ q) (ha : a ≤ h 1-1) (hh : 2 ≤ h 1) (hk : h 1+1 ≤ k) :
    size k*(∑ i∈Icc 1 q, ratioF k (h i)) =
    size k-size (k-a)+size (k-a)*Dval k a q h+2*a*tail q h := by
  have l : 2 ≤ k-a := by omega
  have h1 := scaledHead l (h 1) (by omega)
  have each (i) : size k*ratioF k (h i) =
      size (k-a)*ratioF (k-a) (h i) + 2*a*((h i:ℝ)-1) := by
    rw [scaled (by omega : 2 ≤ k),scaled l,Nat.cast_sub (show a ≤ k by omega)]
    ring
  have sum := sum_congr (s₁:=Icc 2 q) rfl (fun i _ => each i)
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum] at sum
  rw [splitSum (by omega : 1 ≤ q),mul_add,Dval,tail]
  linarith

theorem tailLe (ha : a ≤ h 1-1) (hh : 2 ≤ h 1) (hk : h 1+1 ≤ k)
    (high : ∀ i∈Icc 2 q, h 1 ≤ h i) (budget : tail q h ≤ (k:ℝ)-h 1) :
    0 ≤ tail q h ∧
    size (k-a)*(Dval k a q h-1) ≤ tail q h*((k:ℝ)-2*a-1) := by
  have l : 2 ≤ k-a := by omega
  have h1 := scaledHead l (h 1) (by omega)
  rw [complement (by omega : 2 ≤ k)] at h1
  have high' (i) (hi : i∈Icc 2 q) : (h 1:ℝ) ≤ h i := Nat.cast_le.mpr (high i hi)
  have h2 : (2:ℝ) ≤ h 1 := by exact_mod_cast hh
  have each (i) (hi : i∈Icc 2 q) : size (k-a)*ratioF (k-a) (h i) ≤
      (2*((k:ℝ)-a)-h 1)*((h i:ℝ)-1) := by
    rw [scaled l,Nat.cast_sub (show a ≤ k by omega)]
    apply mul_le_mul_of_nonneg_right (by linarith [high' i hi]) (by linarith [high' i hi])
  have sum := sum_le_sum each
  rw [←mul_sum,←mul_sum] at sum
  have nn : 0 ≤ tail q h := sum_nonneg fun i hi => by linarith [high' i hi]
  refine ⟨nn,?_⟩
  have h3 := mul_le_mul_of_nonneg_left budget (show 0 ≤ (k:ℝ)-h 1+1 by linarith)
  unfold tail at h3 ⊢
  unfold Dval
  linarith

theorem ratioStep (hl : 2 ≤ k-a) :
    0 ≤ size k-size (k-a) ∧
    (size k-size (k-a))*((k:ℝ)-2*a-1) ≤ 2*a*size (k-a) ∧
    size k*(1-ratioF k (a+1)) = size (k-a) := by
  have qa : (a:ℝ)+2 ≤ k := by exact_mod_cast (by omega : a+2 ≤ k)
  have h : 0 ≤ (k:ℝ)-1 := by linarith [show 0 ≤ (a:ℝ) by positivity]
  refine ⟨?_,?_,?_⟩
  · unfold size
    rw [Nat.cast_sub (show a ≤ k by omega)]
    linarith [mul_nonneg (Nat.cast_nonneg a)
      (show 0 ≤ 2*(k:ℝ)-a-1 by linarith [show 0 ≤ (a:ℝ) by positivity])]
  · unfold size
    rw [Nat.cast_sub (show a ≤ k by omega)]
    linarith [mul_nonneg (show 0 ≤ (a:ℝ)*((a:ℝ)+1) by positivity) h]
  · rw [complement (by omega : 2 ≤ k),size,Nat.cast_sub (show a ≤ k by omega)]
    push_cast
    ring

theorem analytic (hq : 2 ≤ q) (hh : 2 ≤ h 1)
    (mono : ∀ i, 1 ≤ i → i < q → h i ≤ h (i+1))
    (ha : a ≤ h 1-1) (budget : (∑ i∈Icc 1 q, (h i-1)) ≤ k-1) :
    Fval k a q h ≤ ∑ i∈Icc 1 q, ratioF k (h i) := by
  obtain ⟨high,hk,upper⟩ := endBounds hq hh mono budget
  have hl : 2 ≤ k-a := by omega
  have P := sizePos (by omega : 2 ≤ k)
  have Q := sizePos hl
  obtain ⟨diff,step,prod⟩ := ratioStep hl
  have id := tailEq hq ha hh hk
  obtain ⟨nn,lim⟩ := tailLe ha hh hk high upper
  have bd : (size k-size (k-a))*(Dval k a q h-1) ≤ 2*a*tail q h := by
    apply le_of_mul_le_mul_left _ Q
    linarith [mul_le_mul_of_nonneg_left lim diff,mul_le_mul_of_nonneg_right step nn]
  refine max_le (le_of_mul_le_mul_left ?_ P) (le_of_mul_le_mul_left ?_ P)
  · linarith
  · linarith [congrArg (fun x => x*Dval k a q h) prod,mul_nonneg (Nat.cast_nonneg a) nn]

theorem prove_claim_4 : Audit.A4401.claim_4 := by
  intro q k a h hq hh mono ha budget
  exact analytic hq hh mono ha budget

open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  {A B S : Finset (Sym2 V)} {w : Sym2 V → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem cut_le (G : SimpleGraph V) (S : Finset (Sym2 V)) : cutGraph G S ≤ G :=
  deleteEdges_le _

omit [Fintype V] [DecidableEq V] in
theorem cut_mono (G : SimpleGraph V) (h : A ⊆ B) : cutGraph G B ≤ cutGraph G A :=
  deleteEdges_anti (show (A : Set (Sym2 V)) ⊆ B from h)

omit [Fintype V] in
theorem cut_cut (G : SimpleGraph V) (A B : Finset (Sym2 V)) :
    cutGraph (cutGraph G A) B = cutGraph G (A∪B) := by
  simp [cutGraph,deleteEdges_deleteEdges]

omit [Fintype V] in
theorem cut_diff (G : SimpleGraph V) (A B : Finset (Sym2 V)) :
    cutGraph (cutGraph G A) (B \ A) = cutGraph G (A∪B) := by
  rw [cut_cut,union_sdiff_self_eq_union]

omit [Fintype V] [DecidableEq V] in
theorem cut_edge {e : Sym2 V} : e∈(cutGraph G A).edgeSet ↔ e∈G.edgeSet ∧ e∉A := by
  simp [cutGraph,edgeSet_deleteEdges]

omit [DecidableEq V] in
theorem cc_mono (h : H ≤ G) : cc G ≤ cc H :=
  ConnectedComponent.card_le_card_of_le h

omit [DecidableEq V] in
theorem separated (h : H ≤ G) {x y : V} (old : G.Reachable x y)
    (gap : H.connectedComponentMk x ≠ H.connectedComponentMk y) :
    cc G < cc H := by
  let _ := Fintype.ofFinite G.ConnectedComponent
  let _ := Fintype.ofFinite H.ConnectedComponent
  simp only [cc,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_surjective_not_injective _
    (ConnectedComponent.surjective_map_ofLE h)
  exact fun inj => gap (inj (show G.connectedComponentMk x = G.connectedComponentMk y
    from ConnectedComponent.eq.mpr old))

omit [Fintype V] [DecidableEq V] in
theorem along {Z : Type*} (f : V → Z)
    (step : ∀ x y, G.Adj x y → f x=f y)
    {x y : V} (path : G.Reachable x y) : f x=f y := by
  obtain ⟨p⟩ := path
  induction p with
  | nil => rfl
  | cons h _ ih => exact (step _ _ h).trans ih

omit [DecidableEq V] in
theorem uncut (h : H ≤ G) (step : ∀ x y, G.Adj x y → H.Reachable x y) :
    cc H ≤ cc G := by
  apply Nat.card_le_card_of_injective (ConnectedComponent.map (Hom.ofLE h))
  intro a b
  induction a,b using ConnectedComponent.ind₂ with
  | h x y =>
    intro eq
    exact along H.connectedComponentMk (fun x y adj => ConnectedComponent.eq.mpr (step x y adj))
      (ConnectedComponent.eq.mp (show G.connectedComponentMk x=G.connectedComponentMk y from eq))

-- Deleting a single edge has gain zero or one, determined by
-- connectivity of its endpoints after deletion.
theorem oneEdge (G : SimpleGraph V) (e : Sym2 V) :
    cc (cutGraph G {e}) ≤ cc G + 1 := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    let H := cutGraph G {s(x,y)}
    let a := H.connectedComponentMk x
    let b := H.connectedComponentMk y
    let paint := fun i : H.ConnectedComponent => if i=a then b else i
    have same (u v : V) (uv : G.Adj u v) :
        paint (H.connectedComponentMk u) = paint (H.connectedComponentMk v) := by
      by_cases eq : s(u,v)=s(x,y)
      · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [paint,a,b]
      have e : H.Adj u v := deleteEdges_adj.mpr ⟨uv,by simpa using eq⟩
      exact congrArg paint (ConnectedComponent.eq.mpr e.reachable)
    let proj := ConnectedComponent.map (Hom.ofLE (show H ≤ G from cut_le _ _))
    have agrees (i j) (h : proj i=proj j) : paint i = paint j := by
      induction i,j using ConnectedComponent.ind₂ with
      | h u v =>
        exact along (fun z => paint (H.connectedComponentMk z)) same
          (ConnectedComponent.eq.mp (show G.connectedComponentMk u=G.connectedComponentMk v from h))
    let f := fun i => if i=a then none else some (proj i)
    have inj : Function.Injective f := by
      intro i j eq
      by_cases hi : i=a <;> by_cases hj : j=a
      · exact hi.trans hj.symm
      · simp [f,hi,hj] at eq
      · simp [f,hi,hj] at eq
      · have e : proj i=proj j := by simpa [f,hi,hj] using eq
        simpa [paint,hi,hj] using agrees i j e
    let _ := Fintype.ofFinite G.ConnectedComponent
    exact (Nat.card_le_card_of_injective f inj).trans_eq
      (by simp [Nat.card_eq_fintype_card,cc])

theorem destroys {x y : V}
    (gain : cc G < cc (cutGraph G {s(x,y)})) :
    G.Adj x y ∧ ¬(cutGraph G {s(x,y)}).Reachable x y := by
  let H := cutGraph G {s(x,y)}
  by_contra! bad
  apply gain.not_ge
  apply uncut (cut_le _ _)
  intro u v uv
  by_cases eq : s(u,v)=s(x,y)
  · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact bad uv
    · exact (bad uv.symm).symm
  exact (show H.Adj u v from deleteEdges_adj.mpr ⟨uv,by simpa using eq⟩).reachable

omit [Fintype V] in
theorem cut_insert (G : SimpleGraph V) (A : Finset (Sym2 V)) (e : Sym2 V) :
    cutGraph G (insert e A) = cutGraph (cutGraph G A) {e} := by
  rw [cut_cut,union_comm,singleton_union]

theorem gainStep (G : SimpleGraph V) (sub : A ⊆ B) {e : Sym2 V} (he : e∉B) :
    cc (cutGraph G (insert e A))+cc (cutGraph G B) ≤
    cc (cutGraph G (insert e B))+cc (cutGraph G A) := by
  rw [cut_insert,cut_insert]
  have ub := oneEdge (cutGraph G A) e
  have le := cc_mono (cut_le (cutGraph G B) {e})
  by_cases larger : cc (cutGraph G A)<cc (cutGraph (cutGraph G A) {e})
  · induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨adj,gap⟩ := destroys larger
      have keep : (cutGraph G B).Adj x y := deleteEdges_adj.mpr
        ⟨(deleteEdges_adj.mp adj).1,he⟩
      have mono := deleteEdges_mono (s:=(({s(x,y)} : Finset (Sym2 V)) : Set _)) (cut_mono G sub)
      have step := separated (cut_le (cutGraph G B) {s(x,y)}) keep.reachable
        (fun h => gap ((ConnectedComponent.eq.mp h).mono mono))
      omega
  · omega

theorem gainUnion (G : SimpleGraph V) (sub : A ⊆ B) (dis : Disjoint S B) :
    cc (cutGraph G (S∪A))+cc (cutGraph G B) ≤
    cc (cutGraph G (S∪B))+cc (cutGraph G A) := by
  induction S using Finset.induction_on with
  | empty => simp [add_comm]
  | @insert e S fresh ih =>
    rw [disjoint_insert_left] at dis
    specialize ih dis.2
    have step := gainStep G (union_subset_union (Subset.refl S) sub)
      (show e∉S∪B by simp [fresh,dis.1])
    rw [insert_union,insert_union]
    omega

theorem trim {j : ℕ} (sub : (S : Set (Sym2 V)) ⊆ G.edgeSet)
    (enough : cc G + (j-1) ≤ cc (cutGraph G S)) :
    ∃ T ⊆ S, IsSplit G j T := by
  induction S using Finset.induction_on with
  | empty =>
    have eq : cutGraph G ∅=G := by simp [cutGraph]
    exact ⟨∅,Subset.rfl,sub,by rw [eq] at enough ⊢;omega⟩
  | @insert e S fresh ih =>
    rcases le_or_gt (cc G+(j-1)) (cc (cutGraph G S)) with ok|small
    · obtain ⟨T,a,b⟩ := ih (fun _ h => sub (mem_insert_of_mem h)) ok
      exact ⟨T,a.trans (subset_insert _ _),b⟩
    · refine ⟨insert e S,Subset.rfl,sub,?_⟩
      rw [cut_insert] at enough ⊢
      have := oneEdge (cutGraph G S) e
      omega

-- In a k-split there are at least k pieces sharing their original
-- component with some other piece. This also handles disconnected G.
theorem active {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y)
    (hk : 2 ≤ k) (num : Fintype.card X = Fintype.card Y + (k-1)) :
    ∃ U : Finset X, k ≤ U.card ∧ ∀ x∈U, ∃ y, x≠y ∧ f x=f y := by
  let U := univ.filter fun x => ∃ y, x≠y ∧ f x=f y
  refine ⟨U,?_,fun x hx => (mem_filter.mp hx).2⟩
  have unique (x : ↥(Uᶜ)) (y : X) (e : f x=f y) : x.val=y := by
    by_contra ne
    exact mem_compl.mp x.property (mem_filter.mpr ⟨mem_univ _,y,ne,e⟩)
  have fail : ¬ Function.Injective f := fun inj => by
    have := Fintype.card_le_of_injective _ inj
    omega
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨a,b,eq,ne⟩ := fail
  let g := fun x : ↥(Uᶜ) => f x
  have inj : Function.Injective g := fun x y e => Subtype.ext (unique x y e)
  have miss : ¬Function.Surjective g := by
    intro surj
    obtain ⟨x,hx⟩ := surj (f a)
    exact ne ((unique x _ hx).symm.trans (unique x b (hx.trans eq)))
  have lt := Fintype.card_lt_of_injective_not_surjective g inj miss
  rw [Fintype.card_coe,card_compl] at lt
  omega

def incident (H : SimpleGraph V) (c : H.ConnectedComponent) (e : Sym2 V) : Prop :=
  ∃ x ∈ e, H.connectedComponentMk x=c

noncomputable def boundary (H : SimpleGraph V) (S : Finset (Sym2 V))
    (c : H.ConnectedComponent) := S.filter (incident H c)

theorem raises (c d : (cutGraph G S).ConnectedComponent) (ne : c≠d)
    (eq : c.map (Hom.ofLE (cut_le G S))=d.map (Hom.ofLE (cut_le G S))) :
    cc G < cc (cutGraph G (boundary (cutGraph G S) S c)) := by
  induction c,d using ConnectedComponent.ind₂ with
  | h x y =>
    let H := cutGraph G S
    let B := boundary H S (H.connectedComponentMk x)
    have reach := ConnectedComponent.eq.mp
      (show G.connectedComponentMk x=G.connectedComponentMk y from eq)
    apply separated (cut_le _ _) reach
    intro old
    have step (u v : V) (adj : (cutGraph G B).Adj u v) :
        (H.connectedComponentMk u=H.connectedComponentMk x) =
        (H.connectedComponentMk v=H.connectedComponentMk x) := by
      obtain ⟨a,off⟩ := deleteEdges_adj.mp adj
      by_cases h : s(u,v)∈S
      · have l : H.connectedComponentMk u≠H.connectedComponentMk x :=
          fun hu => off (mem_filter.mpr ⟨h,u,by simp,hu⟩)
        have r : H.connectedComponentMk v≠H.connectedComponentMk x :=
          fun hv => off (mem_filter.mpr ⟨h,v,by simp,hv⟩)
        simp [l,r]
      · have e : H.Adj u v := deleteEdges_adj.mpr ⟨a,h⟩
        rw [ConnectedComponent.eq.mpr e.reachable]
    have same := along (fun z => H.connectedComponentMk z=H.connectedComponentMk x)
      step (ConnectedComponent.eq.mp old)
    exact ne ((same.mp rfl).symm)

theorem totalCost (pos : ∀ e∈G.edgeSet, 0 < w e)
    (sub : (S : Set (Sym2 V)) ⊆ G.edgeSet)
    (H : SimpleGraph V) (U : Finset H.ConnectedComponent) :
    (∑ c∈U, ew w (boundary H S c)) ≤ 2*ew w S := by
  have count (e : Sym2 V) : (U.filter (fun c => incident H c e)).card ≤ 2 := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      apply le_trans (card_le_card
        (show U.filter (fun c => incident H c s(x,y)) ⊆
          {H.connectedComponentMk x,H.connectedComponentMk y} from ?_))
      · exact card_le_two
      · intro c hc
        obtain ⟨z,hz,rfl⟩ := (mem_filter.mp hc).2
        rcases Sym2.mem_iff.mp hz with rfl|rfl <;> simp
  unfold boundary ew
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum (fun e he => ?_)
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count e) (pos e (sub he)).le

theorem firstCut (pos : ∀ e∈G.edgeSet, 0 < w e) (hk : 2 ≤ k)
    (sp : IsSplit G k S) : ∃ A ⊆ S, cc G < cc (cutGraph G A) ∧
      (k:ℝ)*ew w A ≤ 2*ew w S := by
  let H := cutGraph G S
  let _ := Fintype.ofFinite G.ConnectedComponent
  let _ := Fintype.ofFinite H.ConnectedComponent
  let f := ConnectedComponent.map (Hom.ofLE (cut_le G S))
  have eq : Fintype.card H.ConnectedComponent = Fintype.card G.ConnectedComponent+(k-1) := by
    rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card];exact sp.2
  obtain ⟨U,count,neighbors⟩ := active f hk eq
  have atLeast := totalCost pos sp.1 H U
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<U.card by omega)
  obtain ⟨c,hc,least⟩ := exists_min_image U (fun c => ew w (boundary H S c)) ⟨x,hx⟩
  obtain ⟨d,ne,share⟩ := neighbors c hc
  refine ⟨boundary H S c,filter_subset _ _,raises _ _ ne share,?_⟩
  have nn : 0 ≤ ew w (boundary H S c) := sum_nonneg fun e he =>
    (pos e (sp.1 ((mem_filter.mp he).1))).le
  have lower := (sum_le_sum (s:=U) least).trans atLeast
  rw [sum_const,nsmul_eq_mul] at lower
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) nn).trans lower

theorem weightMono (pos : ∀ e∈G.edgeSet, 0 < w e)
    (sub : (S : Set (Sym2 V)) ⊆ G.edgeSet) (inc : A ⊆ S) : ew w A ≤ ew w S :=
  sum_le_sum_of_subset_of_nonneg inc (fun e he _ => (pos e (sub he)).le)

theorem weightNN (pos : ∀ e∈G.edgeSet, 0 < w e)
    (sub : (S : Set (Sym2 V)) ⊆ G.edgeSet) : 0 ≤ ew w S :=
  sum_nonneg fun e he => (pos e (sub he)).le

theorem weightSub (w : Sym2 V → ℝ) (inc : A ⊆ S) : ew w (S \ A)=ew w S-ew w A :=
  eq_sub_iff_add_eq.mpr (sum_sdiff inc)

theorem weightUnion (w : Sym2 V → ℝ) (dis : Disjoint A B) :
    ew w (A∪B) = ew w A+ew w B := sum_union dis

omit [Fintype V] [DecidableEq V] in
theorem posCut (A : Finset (Sym2 V)) (pos : ∀ e∈G.edgeSet, 0 < w e) :
    ∀ e∈(cutGraph G A).edgeSet, 0 < w e :=
  fun e he => pos e (cut_edge.mp he).1

omit [Fintype V] in
theorem diffSub (sub : (S : Set (Sym2 V)) ⊆ G.edgeSet) (A : Finset (Sym2 V)) :
    ((S \ A : Finset _) : Set (Sym2 V)) ⊆ (cutGraph G A).edgeSet := by
  intro e he
  exact cut_edge.mpr ⟨sub (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩

theorem ratioNN {j : ℕ} (hj : 1 ≤ j) (hk : 2 ≤ k) (jk : j ≤ k) :
    0 ≤ ratioF k j := by
  apply nonneg_of_mul_nonneg_right _ (sizePos hk)
  rw [scaled hk]
  have h : (j:ℝ) ≤ k := by exact_mod_cast jk
  have l : (1:ℝ) ≤ j := by exact_mod_cast hj
  exact mul_nonneg (by linarith) (by linarith)

theorem ratioSmall {j : ℕ} (hj : 2 ≤ j) (jk : j ≤ k) :
    2 ≤ (k:ℝ)*ratioF k j := by
  have h : (j:ℝ) ≤ k := by exact_mod_cast jk
  have l : (2:ℝ) ≤ j := by exact_mod_cast hj
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)-1 by linarith)
  have e := scaled (hj.trans jk) j
  unfold size at e
  linarith [mul_nonneg (show 0 ≤ (j:ℝ)-2 by linarith)
    (show 0 ≤ 2*(k:ℝ)-j-1 by linarith)]

theorem combine {j r : ℕ} (hj : 2 ≤ j) (jk : j ≤ k)
    (pr : 1 ≤ r) (lt : r < j-1) {x y : ℝ}
    (cheap : k*x ≤ 2*y) (nn : 0 ≤ y) :
    x + ratioF (k-r) (j-r)*(y-x) ≤ ratioF k j*y := by
  have hk := hj.trans jk
  have hl : 2 ≤ k-r := by omega
  have kr : (k:ℝ)-r ≥ 2 := by
    rw [ge_iff_le,le_sub_iff_add_le]
    exact_mod_cast (by omega : 2+r ≤ k)
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast pr
  have cap : size (k-r) ≤ ((k:ℝ)-1)*((k:ℝ)-2) := by
    rw [size,Nat.cast_sub (show r ≤ k by omega)]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have avail : size (k-r)*y ≤ size k*(y-x) := by
    unfold size at *
    linarith [mul_le_mul_of_nonneg_right cap nn,mul_le_mul_of_nonneg_left cheap
      (show 0 ≤ (k:ℝ)-1 by linarith)]
  have nn' : 0 ≤ 1-ratioF (k-r) (j-r) := by
    apply nonneg_of_mul_nonneg_right _ (sizePos hl)
    rw [scaledHead hl _ (by omega),complement hk]
    have le : (j:ℝ) ≤ k := by exact_mod_cast jk
    exact mul_nonneg (by linarith) (by linarith)
  apply le_of_mul_le_mul_left _ (sizePos hk)
  have e := scaledHead hl j (by omega)
  linarith [mul_le_mul_of_nonneg_right avail nn',congrArg (fun z => z*y) e]

-- Repeatedly isolate a low-cost piece. If this makes more components
-- than needed, trim the deletion set to get the exact target gain.
theorem smallSplit (pos : ∀ e∈G.edgeSet, 0 < w e)
    {j : ℕ} (hj : 1 ≤ j) (hk : 2 ≤ k) (jk : j ≤ k) (sp : IsSplit G k S) :
    ∃ T, IsSplit G j T ∧ ew w T ≤ ratioF k j*ew w S := by
  induction j using Nat.strong_induction_on generalizing G k S with
  | ind j ih =>
    by_cases e : j=1
    · subst j
      exact ⟨∅,⟨by simp,by simp [cutGraph]⟩,by simp [ew,ratioF]⟩
    have h2 : 2 ≤ j := by omega
    obtain ⟨A,sub,gain,cheap⟩ := firstCut pos hk sp
    have nn := weightNN pos sp.1
    have edge : (A : Set (Sym2 V)) ⊆ G.edgeSet := fun _ h => sp.1 (sub h)
    let r := cc (cutGraph G A)-cc G
    by_cases big : j-1 ≤ r
    · obtain ⟨B,b,split⟩ := trim (j:=j) edge (by unfold r at big;omega)
      refine ⟨B,split,(weightMono pos edge b).trans ?_⟩
      apply le_of_mul_le_mul_left _ (show 0<(k:ℝ) by exact_mod_cast (by omega : 0<k))
      linarith [mul_le_mul_of_nonneg_right (ratioSmall h2 jk) nn]
    have rem : IsSplit (cutGraph G A) (k-r) (S \ A) := by
      refine ⟨diffSub sp.1 A,?_⟩
      rw [cut_diff,union_eq_right.mpr sub,sp.2]
      unfold r at *
      omega
    have pr : 1 ≤ r := by unfold r;omega
    obtain ⟨B,hB,cost⟩ := ih (j-r) (by omega) (posCut A pos) (by omega)
      (by omega : 2 ≤ k-r) (by omega) rem
    have dis : Disjoint A B := disjoint_left.mpr (fun x xa xb =>
      (cut_edge.mp (hB.1 xb)).2 xa)
    refine ⟨A∪B,⟨?_,?_⟩,?_⟩
    · intro x hx
      exact (mem_union.mp hx).elim (fun a => edge a) (fun b => (cut_edge.mp (hB.1 b)).1)
    · rw [←cut_cut,hB.2]
      unfold r at *
      omega
    · rw [weightUnion w dis]
      rw [weightSub w sub] at cost
      exact (add_le_add le_rfl cost).trans (combine h2 jk pr (by omega) cheap nn)

theorem minBound (pos : ∀ e∈G.edgeSet, 0 < w e) {j : ℕ}
    (hj : 1 ≤ j) (hk : 2 ≤ k) (jk : j ≤ k)
    (best : IsMinSplit w G j B) (sp : IsSplit G k S) :
    ew w B ≤ ratioF k j*ew w S := by
  obtain ⟨T,split,le⟩ := smallSplit pos hj hk jk sp
  exact (best.2 _ split).trans le

theorem prove_claim_3 : Audit.A4401.claim_3 := by
  intro V inst deq G w pos j k B S hj hk best sp
  have k2 := (max_le_iff.mp hk).1
  have jk := (max_le_iff.mp hk).2
  have nn := weightNN pos sp.1
  rcases nn.eq_or_lt with e|p
  · rw [←e,div_zero]
    exact ratioNN hj k2 jk
  · exact (div_le_iff₀ p).mpr (minBound pos hj k2 jk best sp)

-- Contract the common part A of the first split and the benchmark.
-- On G minus A, minimum splits remain minimum after removing A from
-- their edge sets. On G minus the whole first split, gainUnion gives
-- enough components to trim the benchmark to the required order.
theorem remaining {j : ℕ} (sp : IsSplit G j B) (sub : A ⊆ B)
    (aj : a ≤ j-1) (num : cc (cutGraph G A)=cc G+a) :
    IsSplit (cutGraph G A) (j-a) (B \ A) := by
  refine ⟨diffSub sp.1 A,?_⟩
  rw [cut_diff,union_eq_right.mpr sub,sp.2,num]
  omega

theorem minRemaining {j : ℕ} (best : IsMinSplit w G j B) (sub : A ⊆ B)
    (aj : a ≤ j-1) (num : cc (cutGraph G A)=cc G+a) :
    IsMinSplit w (cutGraph G A) (j-a) (B \ A) := by
  refine ⟨remaining best.1 sub aj num,?_⟩
  intro T sp
  have inc : IsSplit G j (A∪T) := by
    constructor
    · intro e he
      rcases mem_union.mp he with u|v
      · exact best.1.1 (sub u)
      · exact (cut_edge.mp (sp.1 v)).1
    · rw [←cut_cut,sp.2,num]
      omega
  have dis : Disjoint A T := disjoint_left.mpr fun e u v => (cut_edge.mp (sp.1 v)).2 u
  have le := best.2 _ inc
  rw [weightUnion w dis] at le
  rw [weightSub w sub]
  linarith

theorem benchmark (pos : ∀ e∈G.edgeSet, 0 < w e) (sp : IsSplit G k S)
    (ak : a ≤ k-1) (num : cc (cutGraph G (B∩S))=cc G+a) :
    ∃ T, IsSplit (cutGraph G B) (k-a) T ∧ ew w T ≤ ew w S-ew w (B∩S) := by
  have gain := gainUnion G (show B∩S ⊆ B from inter_subset_left)
    (show Disjoint (S \ B) B from sdiff_disjoint)
  have eq : S \ B ∪ B∩S = S := by
    ext e;simp only [mem_union,mem_sdiff,mem_inter];tauto
  rw [eq,sp.2,num,union_comm (S \ B) B,union_sdiff_self_eq_union] at gain
  have enough : cc (cutGraph G B)+(k-a-1) ≤ cc (cutGraph (cutGraph G B) (S \ B)) := by
    rw [cut_diff]
    omega
  obtain ⟨T,sub,hT⟩ := trim (diffSub sp.1 B) enough
  refine ⟨T,hT, (weightMono (posCut B pos) (diffSub sp.1 B) sub).trans_eq ?_⟩
  rw [←weightSub w (show B∩S ⊆ S from inter_subset_right),sdiff_inter_self_right]

variable {C : ℕ → Finset (Sym2 V)}

theorem shiftSum {M : Type} [AddCommMonoid M] (q : ℕ) (f : ℕ → M) :
    (∑ i∈Icc 1 q, f (i+1)) = ∑ i∈Icc 2 (q+1), f i := by
  apply sum_nbij' (fun i => i+1) (fun i => i-1)
  · simp only [mem_Icc];omega
  · simp only [mem_Icc];omega
  · intro _ _;omega
  · simp only [mem_Icc];omega
  · intro _ _;rfl

omit [Fintype V] in
theorem shiftCuts (q : ℕ) (C : ℕ → Finset (Sym2 V)) :
    (Icc 1 (q+1)).biUnion C = C 1 ∪ (Icc 1 q).biUnion (fun i => C (i+1)) := by
  ext e
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp h
    rw [mem_Icc] at hi
    rcases eq_or_ne i 1 with rfl|ne
    · exact mem_union_left _ he
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨i-1,mem_Icc.mpr (by omega),by rwa [Nat.sub_add_cancel hi.1]⟩)
  · intro h
    rcases mem_union.mp h with u|v
    · exact mem_biUnion.mpr ⟨1,mem_Icc.mpr (by omega),u⟩
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp v
    rw [mem_Icc] at hi
    exact mem_biUnion.mpr ⟨i+1,mem_Icc.mpr (by omega),he⟩

theorem firstMin (seq : IsNondecreasingMinSeq w G q h C) :
    IsMinSplit w G (h 1) (C 1) := by
  have a := seq.2.2.2 1 (mem_Icc.mpr ⟨le_rfl,seq.1⟩)
  simpa [previousCuts,cutGraph] using a

theorem nextSeq (pq : 1 ≤ q) (seq : IsNondecreasingMinSeq w G (q+1) h C) :
    IsNondecreasingMinSeq w (cutGraph G (C 1)) q (fun i => h (i+1)) (fun i => C (i+1)) := by
  refine ⟨pq,?_,?_,?_⟩
  · intro i hi
    rw [mem_Icc] at hi
    exact seq.2.1 (i+1) (mem_Icc.mpr (by omega))
  · intro i j hi sub top
    exact seq.2.2.1 (i+1) (j+1) (by omega) (by omega) (by omega)
  · intro i hi
    rw [mem_Icc] at hi
    have eq : previousCuts C (i+1) = C 1 ∪ previousCuts (fun i => C (i+1)) i := by
      unfold previousCuts
      rw [show i+1-1=i-1+1 by omega,shiftCuts]
    rw [cut_cut,←eq]
    exact seq.2.2.2 (i+1) (mem_Icc.mpr (by omega))

theorem headDisjoint (seq : IsNondecreasingMinSeq w G (q+1) h C) :
    Disjoint (C 1) ((Icc 1 q).biUnion fun i => C (i+1)) := by
  apply Finset.disjoint_left.mpr
  intro e he h
  obtain ⟨i,hi,he'⟩ := mem_biUnion.mp h
  rw [mem_Icc] at hi
  have sp := seq.2.2.2 (i+1) (mem_Icc.mpr (by omega))
  exact (cut_edge.mp (sp.1.1 he')).2 (mem_biUnion.mpr ⟨1,mem_Icc.mpr (by omega),he⟩)

theorem blend {x y z u b t r m : ℝ} (ny : 0 ≤ y) (nx : 0 ≤ x) (nt : 0 ≤ t)
    (cap : z ≤ (r+(1-r)*b)*y) (extra : z-x ≤ b*(y-x)) (rest : u ≤ t*(y-x))
    (bound : max (b+t) (r+(1-r)*(b+t)) ≤ m) : z+u ≤ m*y := by
  have top := mul_le_mul_of_nonneg_right (max_le_iff.mp bound).2 ny
  rcases le_total (r*y) x with large|small
  · linarith [mul_le_mul_of_nonneg_left large nt]
  rcases le_total 1 (b+t) with high|low
  · linarith [mul_nonneg (sub_nonneg.mpr high) nx,
      mul_le_mul_of_nonneg_right (max_le_iff.mp bound).1 ny]
  · linarith [mul_le_mul_of_nonneg_left small (sub_nonneg.mpr low)]

theorem ratioHead {j : ℕ} (hk : 2 ≤ k-a) (ha : a ≤ j) :
    ratioF k j = ratioF k (a+1)+(1-ratioF k (a+1))*ratioF (k-a) (j-a) := by
  have p := (ratioStep hk).2.2
  have e := scaledHead hk j ha
  apply mul_left_cancel₀ (sizePos (show 2 ≤ k by omega)).ne'
  linarith [congrArg (fun x => x*ratioF (k-a) (j-a)) p]

theorem sequenceBound (pos : ∀ e∈G.edgeSet, 0 < w e)
    (seq : IsNondecreasingMinSeq w G q h C) (sp : IsSplit G k S)
    (budget : (∑ i∈Icc 1 q, (h i-1)) ≤ k-1) :
    ew w ((Icc 1 q).biUnion C) ≤ (∑ i∈Icc 1 q, ratioF k (h i))*ew w S := by
  induction q generalizing G k S h C with
  | zero => exact False.elim (by have := seq.1;omega)
  | succ q ih =>
    have first := firstMin seq
    have hh := seq.2.1 1 (mem_Icc.mpr ⟨le_rfl,seq.1⟩)
    by_cases eq : q=0
    · subst q
      simp only [Nat.zero_add,Icc_self,sum_singleton,Finset.singleton_biUnion] at budget ⊢
      exact minBound pos (by omega) (by omega) (by omega) first sp
    have hq : 2 ≤ q+1 := by omega
    have mono : ∀ i, 1 ≤ i → i < q+1 → h i ≤ h (i+1) :=
      fun i hi lt => seq.2.2.1 i (i+1) hi (by omega) lt
    have hk := (endBounds hq hh mono budget).2.1
    let A := C 1 ∩ S
    let a := cc (cutGraph G A)-cc G
    have sub : A ⊆ C 1 := inter_subset_left
    have sub' : A ⊆ S := inter_subset_right
    have num : cc (cutGraph G A)=cc G+a := by
      have := cc_mono (cut_le G A)
      unfold a;omega
    have ha : a ≤ h 1-1 := by
      have le := cc_mono (cut_mono G sub)
      rw [first.1.2] at le
      omega
    have ak : a ≤ k-1 := by omega
    have hl : 2 ≤ k-a := by omega
    have cap := minBound pos (by omega) (by omega) (by omega) first sp
    rw [ratioHead hl (by omega : a ≤ h 1)] at cap
    have extra := minBound (posCut A pos) (by omega) hl (by omega)
      (minRemaining first sub ha num) (remaining sp sub' ak num)
    rw [weightSub w sub,weightSub w sub'] at extra
    obtain ⟨T,rem,cheap⟩ := benchmark pos sp ak (B:=C 1) num
    have bd : (∑ i∈Icc 2 (q+1), (h i-1)) ≤ k-a-1 := by
      rw [splitSum seq.1] at budget
      omega
    have rest := ih (posCut _ pos) (nextSeq (by omega) seq) rem
      (by simpa only [shiftSum q (fun i => h i-1)] using bd)
    rw [shiftSum q (fun i => ratioF (k-a) (h i))] at rest
    have nt : 0 ≤ ∑ i∈Icc 2 (q+1), ratioF (k-a) (h i) := by
      refine sum_nonneg ?_
      intro i hi
      have hi' := mem_Icc.mp hi
      have l := seq.2.1 i (mem_Icc.mpr (by omega))
      have u : h i-1 ≤ k-a-1 :=
        (single_le_sum (fun i _ => Nat.zero_le (h i-1)) hi).trans bd
      exact ratioNN (by omega) hl (by omega)
    rw [shiftCuts,weightUnion w (headDisjoint seq)]
    exact blend (weightNN pos sp.1) (weightNN pos (fun _ hA => sp.1 (sub' hA))) nt
      cap extra (rest.trans (mul_le_mul_of_nonneg_left cheap nt))
      (analytic hq hh mono ha budget)

theorem prove_claim_5 : Audit.A4401.claim_5 := by
  intro V inst deq G w pos q k h C S seq sp budget
  exact sequenceBound pos seq sp budget

end Sub.S8018
