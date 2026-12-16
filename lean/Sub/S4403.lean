import Audit.A4292
import Audit.A4292s31

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4403

open Audit.A4292.Friedman0405020GraphReadback Finset
open Audit.A4292s31 hiding includes pruned componentOrder
open scoped Classical

variable {V E W F : Type} {n m l k : ℕ}

def doubled (G : Graph n m) : Net (Fin n) (Fin m × Bool) where
  tail a := if a.2 then G.dst a.1 else G.src a.1
  rev a := (a.1,!a.2)
  back := by rintro ⟨e,b⟩;simp

abbrev Orbs (G : Net V E) := Set.range (orbitE G)
def orb (G : Net V E) (a : E) : Orbs G := Set.rangeFactorization (orbitE G) a

theorem orb_surj (G : Net V E) : Function.Surjective (orb G) := Set.rangeFactorization_surjective

theorem rev_same (G : Net V E) (a : E) : orb G (G.rev a) = orb G a := by
  apply Subtype.ext
  change orbitE G (G.rev a) = orbitE G a
  ext b
  simp only [orbitE,Set.mem_insert_iff,Set.mem_singleton_iff,G.back a]
  exact or_comm

theorem same_pair (G : Net V E) (a b : E) :
    orb G a = orb G b ↔ a = b ∨ a = G.rev b := by
  constructor
  · intro h
    have e : orbitE G a = orbitE G b := congrArg Subtype.val h
    have m : a ∈ orbitE G a := by simp [orbitE]
    rw [e] at m
    simpa [orbitE] using m
  · rintro (rfl|rfl)
    · rfl
    · exact rev_same G b

noncomputable def pairIso (G : Graph n m) : Fin m ≃ Orbs (doubled G) :=
  Equiv.ofBijective (fun e => orb (doubled G) (e,false)) (by
    constructor
    · intro a b h
      rcases (same_pair _ _ _).mp h with eq|eq <;> exact congrArg Prod.fst eq
    · intro y
      obtain ⟨⟨e,b⟩,rfl⟩ := orb_surj _ y
      refine ⟨e,?_⟩
      cases b
      · rfl
      · exact (rev_same (doubled G) (e,false)).symm)

theorem degree_doubled (G : Graph n m) (x : Fin n) :
    degreeN (doubled G) x = degree G x := by
  unfold degreeN degree
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have e {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
      (univ.filter P).card = ∑ a, if P a then 1 else 0 := by simp
  rw [e,e,e]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,doubled,ite_true,Bool.false_eq_true,ite_false,sum_add_distrib]
  rw [add_comm]

theorem order_doubled (G : Graph n m) : ordG (doubled G) = order n m := by
  unfold ordG order
  rw [← Nat.card_congr (pairIso G),Nat.card_fin,Nat.card_fin]

structure Chart (G : Net V E) (n m : ℕ) where
  vertices : V ≃ Fin n
  edges : Orbs G ≃ Fin m
  rep : Orbs G → E
  eq_orb : ∀ q, orb G (rep q) = q
  tag : Fin m → Bool := fun _ => false

def flatten (G : Net V E) (c : Chart G n m) : Graph n m where
  src i := c.vertices (G.tail (c.rep (c.edges.symm i)))
  dst i := c.vertices (head G (c.rep (c.edges.symm i)))
  label := c.tag

theorem order_chart {G : Net V E} (c : Chart G n m) : ordG G = order n m := by
  unfold ordG order
  rw [Nat.card_congr c.edges,Nat.card_congr c.vertices,Nat.card_fin,Nat.card_fin]

def decodeArc {G : Net V E} (c : Chart G n m) (a : Fin m × Bool) :=
  let x := c.rep (c.edges.symm a.1)
  if a.2 then G.rev x else x

theorem decode_tail {G : Net V E} (c : Chart G n m) (a : Fin m × Bool) :
    (doubled (flatten G c)).tail a = c.vertices (G.tail (decodeArc c a)) := by
  rcases a with ⟨a,b⟩
  cases b <;> rfl

theorem decode_rev {G : Net V E} (c : Chart G n m) (a : Fin m × Bool) :
    decodeArc c ((doubled (flatten G c)).rev a) = G.rev (decodeArc c a) := by
  rcases a with ⟨a,b⟩
  cases b
  · rfl
  · exact (G.back _).symm

theorem decode_surj {G : Net V E} (c : Chart G n m) : Function.Surjective (decodeArc c) := by
  intro a
  rcases (same_pair G _ _).mp (c.eq_orb (orb G a)).symm with h|h
  · exact ⟨(c.edges (orb G a),false),by simp [decodeArc,←h]⟩
  · exact ⟨(c.edges (orb G a),true),by simp [decodeArc,←h]⟩

theorem chart_pruned {G : Net V E} (c : Chart G n m)
    (hp : Audit.A4292s31.pruned G) : pruned (flatten G c) := by
  intro v h
  rw [←degree_doubled,degreeN,Nat.card_eq_one_iff_unique] at h
  apply hp (c.vertices.symm v)
  rw [degreeN,Nat.card_eq_one_iff_unique]
  let W := {b // (doubled (flatten G c)).tail b = v}
  let f : W → {a // G.tail a = c.vertices.symm v} :=
    fun b => ⟨decodeArc c b.val,by rw [c.vertices.eq_symm_apply,←decode_tail,b.property]⟩
  have hs : Function.Surjective f := by
    rintro ⟨a,ha⟩
    obtain ⟨b,rfl⟩ := decode_surj c a
    refine ⟨⟨b,?_⟩,rfl⟩
    rw [decode_tail,ha,Equiv.apply_symm_apply]
  have : Subsingleton W := h.1
  exact ⟨hs.subsingleton,Nonempty.map f h.2⟩

noncomputable def canon [Finite V] [Finite E] (G : Net V E) :
    Chart G (Nat.card V) (Nat.card (Orbs G)) where
  vertices := Finite.equivFin _
  edges := Finite.equivFin _
  rep q := (orb_surj G q).choose
  eq_orb q := (orb_surj G q).choose_spec

theorem decode_proj {G : Net V E} (c : Chart G n m) (a : Fin m × Bool) :
    c.edges (orb G (decodeArc c a)) = a.1 := by
  rcases a with ⟨a,b⟩
  cases b <;> simp [decodeArc,rev_same,c.eq_orb]

theorem mem_pair (G : Net V E) (a b : E) : a ∈ orbitE G b ↔ orb G a = orb G b := by
  simp [orbitE,same_pair]

def cutIndex {G : Net V E} (c : Chart G n (m+1)) (e : E) : Fin (m+1) := c.edges (orb G e)

def afterCut {G : Net V E} (c : Chart G n (m+1)) (e : E) :=
  delete (flatten G c) (cutIndex c e)

def survivor {G : Net V E} (c : Chart G n (m+1)) (e : E) (i : Fin m) :=
  c.rep (c.edges.symm ((cutIndex c e).succAbove i))

theorem index_survives {G : Net V E} (c : Chart G n (m+1)) (e : E) (i : Fin m) :
    cutIndex c (survivor c e i) = (cutIndex c e).succAbove i := by
  simp [cutIndex,survivor,c.eq_orb]

theorem survives {G : Net V E} (c : Chart G n (m+1)) (e : E) (i : Fin m) :
    survivor c e i ∉ orbitE G e := by
  rw [mem_pair]
  intro eq
  apply Fin.succAbove_ne (cutIndex c e) i
  rw [←index_survives]
  exact congrArg c.edges eq

theorem surviving_orb {G : Net V E} (c : Chart G n (m+1)) (e a : E)
    (h : a ∉ orbitE G e) : ∃ i, orb G a = orb G (survivor c e i) := by
  have hi : cutIndex c a ≠ cutIndex c e := fun eq => h ((mem_pair _ _ _).mpr (c.edges.injective eq))
  obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq hi
  refine ⟨i,c.edges.injective ?_⟩
  change cutIndex c a = cutIndex c (survivor c e i)
  rw [index_survives,hi]

def stepAway (G : Net V E) (e : E) (u v : V) :=
  ∃ a, a ∉ orbitE G e ∧ G.tail a = u ∧ head G a = v

theorem backstep {G : Net V E} {e : E} {u v : V} (h : stepAway G e u v) :
    stepAway G e v u := by
  obtain ⟨a,ha,x,y⟩ := h
  exact ⟨G.rev a,by simpa only [mem_pair,rev_same] using ha,
    y,by rw [head,G.back];exact x⟩

theorem chart_step {G : Net V E} (c : Chart G n (m+1)) (e : E) (u v : V) :
    stepAway G e u v ↔ Adj (afterCut c e) (c.vertices u) (c.vertices v) := by
  constructor
  · rintro ⟨a,h,hu,hv⟩
    obtain ⟨i,hi⟩ := surviving_orb c e a h
    refine ⟨i,?_⟩
    change (c.vertices (G.tail (survivor c e i)) = _ ∧ c.vertices (head G (survivor c e i)) = _) ∨
      (c.vertices (G.tail (survivor c e i)) = _ ∧ c.vertices (head G (survivor c e i)) = _)
    rcases (same_pair _ _ _).mp hi with h1|h1
    · subst a
      exact Or.inl ⟨congrArg c.vertices hu,congrArg c.vertices hv⟩
    · subst a
      rw [head,G.back] at hv
      exact Or.inr ⟨congrArg c.vertices hv,congrArg c.vertices hu⟩
  · rintro ⟨i,⟨hu,hv⟩|⟨hv,hu⟩⟩
    · exact ⟨survivor c e i,survives _ _ _,c.vertices.injective hu,c.vertices.injective hv⟩
    · exact backstep ⟨survivor c e i,survives _ _ _,c.vertices.injective hv,c.vertices.injective hu⟩

theorem chart_path {G : Net V E} (c : Chart G n (m+1)) (e : E) (u v : V) :
    away G e u v ↔ Relation.ReflTransGen (Adj (afterCut c e)) (c.vertices u) (c.vertices v) := by
  change Relation.ReflTransGen (stepAway G e) u v ↔ _
  constructor
  · intro h
    exact Relation.ReflTransGen.lift c.vertices
      (fun a b => (chart_step c e a b).mp) u v h
  · intro h
    have aux : Adj (afterCut c e) ≤ Function.onFun (stepAway G e) c.vertices.symm := by
      intro a b ha
      apply (chart_step c e _ _).mpr
      simpa using ha
    have t := Relation.ReflTransGen.lift c.vertices.symm aux _ _ h
    simpa [Function.onFun] using t

theorem path_rev {G : Net V E} {e : E} {u v : V} (h : away G e u v) : away G e v u := by
  change Relation.ReflTransGen (stepAway G e) u v at h
  change Relation.ReflTransGen (stepAway G e) v u
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact .head (backstep s) ih

theorem path_add {G : Net V E} {e : E} {u v w : V} (h : away G e u v)
    (t : away G e v w) : away G e u w := Relation.ReflTransGen.trans h t

theorem color_path {G : Net V E} (c : Chart G n (m+1)) (e : E) (s : Fin n → Bool)
    (h : componentCondition (afterCut c e) s) (u v : V) :
    away G e u v ↔ s (c.vertices u) = s (c.vertices v) := by
  constructor
  · rw [chart_path c]
    intro hp
    generalize c.vertices v = j at hp ⊢
    induction hp with
    | refl => rfl
    | tail _ ad ih =>
      apply ih.trans
      rcases ad with ⟨i,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩
      · rw [←h₁,←h₂]
        exact h.2 _
      · rw [←h₁,←h₂]
        exact (h.2 _).symm
  · intro eq
    obtain ⟨x,y,_,_,hp⟩ := h.1
    have a := hp (c.vertices u)
    have b := hp (c.vertices v)
    rw [eq] at a
    let t := c.vertices.symm (if s (c.vertices v) then y else x)
    have au : away G e t u := (chart_path c e _ _).mpr (by simpa [t] using a)
    have bv : away G e t v := (chart_path c e _ _).mpr (by simpa [t] using b)
    exact path_add (path_rev au) bv

theorem two_to_color {G : Net V E} (c : Chart G n (m+1)) (e : E) (h : twoParts G e) :
    ∃ s, componentCondition (afterCut c e) s := by
  obtain ⟨x,y,hxy,cover⟩ := h
  let s := fun i => decide (¬away G e x (c.vertices.symm i))
  have valS (v : V) : s (c.vertices v) = true ↔ ¬away G e x v := by simp [s]
  refine ⟨s,⟨c.vertices x,c.vertices y,?_,(valS y).mpr hxy,?_⟩,?_⟩
  · have ax : away G e x x := Relation.ReflTransGen.refl
    simp [s,ax]
  · intro i
    obtain ⟨u,rfl⟩ := c.vertices.surjective i
    split
    · rename_i hs
      exact (chart_path c e y u).mp ((cover u).resolve_left ((valS u).mp hs))
    · rename_i hs
      exact (chart_path c e x u).mp (by_contra fun hu => hs ((valS _).mpr hu))
  · intro i
    let a := survivor c e i
    change s (c.vertices (G.tail a)) = s (c.vertices (head G a))
    rw [Bool.eq_iff_iff,valS,valS]
    have t : away G e (G.tail a) (head G a) :=
      Relation.ReflTransGen.single ⟨a,survives c e i,rfl,rfl⟩
    exact not_congr ⟨fun r => path_add r t,fun r => path_add r (path_rev t)⟩

theorem color_to_two {G : Net V E} (c : Chart G n (m+1)) (e : E) (s : Fin n → Bool)
    (h : componentCondition (afterCut c e) s) : twoParts G e := by
  obtain ⟨x,y,hx,hy,_⟩ := h.1
  refine ⟨c.vertices.symm x,c.vertices.symm y,?_,?_⟩
  · simp [color_path c e s h,hx,hy]
  · intro w
    simp only [color_path c e s h,Equiv.apply_symm_apply,hx,hy]
    cases s (c.vertices w) <;> simp

theorem edge_card {G : Net V E} (c : Chart G n (m+1)) (e : E) (s : Fin n → Bool)
    (h : componentCondition (afterCut c e) s) (u : V) :
    Nat.card ((orbitE G) '' {b : E | b ∉ orbitE G e ∧ away G e u (G.tail b)}) =
    (univ.filter fun i => s ((afterCut c e).src i) = s (c.vertices u)).card := by
  let I := univ.filter fun i => s ((afterCut c e).src i) = s (c.vertices u)
  let q := fun i => orbitE G (survivor c e i)
  have inj : Function.Injective q := by
    intro i j hq
    have hq' : orb G (survivor c e i) = orb G (survivor c e j) := Subtype.ext hq
    have hi : cutIndex c (survivor c e i) = cutIndex c (survivor c e j) := congrArg c.edges hq'
    rw [index_survives,index_survives] at hi
    exact Fin.succAbove_right_injective hi
  have eq : (orbitE G) '' {b : E | b ∉ orbitE G e ∧ away G e u (G.tail b)} =
      q '' (I : Set (Fin m)) := by
    ext z
    constructor
    · rintro ⟨a,⟨na,pa⟩,rfl⟩
      obtain ⟨i,hi⟩ := surviving_orb c e a na
      refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,congrArg Subtype.val hi.symm⟩
      apply Eq.trans _ ((color_path c e s h u _).mp pa).symm
      rcases (same_pair _ _ _).mp hi with e'|e'
      · subst a
        rfl
      · subst a
        exact h.2 i
    · rintro ⟨i,hi,rfl⟩
      exact ⟨survivor c e i,⟨survives _ _ _,(color_path c e s h u _).mpr
        (mem_filter.mp hi).2.symm⟩,rfl⟩
  rw [eq,Nat.card_image_of_injective inj,Nat.card_coe_set_eq,Set.ncard_coe_finset]

theorem order_transfer {G : Net V E} (c : Chart G n (m+1)) (e : E) (s : Fin n → Bool)
    (h : componentCondition (afterCut c e) s) (u : V) :
    Audit.A4292s31.componentOrder G e u = componentOrder (afterCut c e) s (s (c.vertices u)) := by
  have vtx : Nat.card {x // away G e u x} =
      (univ.filter fun x => s x = s (c.vertices u)).card := by
    let j := c.vertices.subtypeEquiv (p:=fun x => away G e u x) (q:=fun y => s y = s (c.vertices u))
      (fun x => (color_path c e s h u x).trans eq_comm)
    rw [Nat.card_congr j,Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold Audit.A4292s31.componentOrder componentOrder
  dsimp only
  rw [vtx,edge_card c e s h u]

noncomputable def double_chart (G : Graph n m) : Chart (doubled G) n m where
  vertices := Equiv.refl _
  edges := (pairIso G).symm
  rep q := ((pairIso G).symm q,false)
  eq_orb q := (pairIso G).apply_symm_apply q
  tag := G.label

theorem chart_flat_double (G : Graph n m) : flatten (doubled G) (double_chart G) = G := by
  unfold flatten double_chart
  simp only [Equiv.symm_symm,Equiv.symm_apply_apply,Equiv.refl_apply]
  rfl

theorem cut_flat_double (G : Graph n (m+1)) (i : Fin (m+1)) :
    afterCut (double_chart G) (i,false) = delete G i := by
  have ci : cutIndex (double_chart G) (i,false) = i := (pairIso G).symm_apply_apply i
  rw [afterCut,ci,chart_flat_double]

theorem from_graph (h : Audit.A4292.claim_31) : Audit.A4292s31.claim_1 := by
  intro V E _ _ G hg e hp v
  have hp' : 0 < Nat.card (Orbs G) := Nat.card_pos_iff.mpr ⟨⟨orb G e⟩,inferInstance⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hp'.ne'
  let c : Chart G (Nat.card V) (m+1) := by rw [←Nat.succ_eq_add_one,←hm]; exact canon G
  obtain ⟨s,hs⟩ := two_to_color c e hp
  rw [order_transfer c e s hs]
  exact h _ _ _ _ s (chart_pruned c hg) hs _

theorem from_net (h : Audit.A4292s31.claim_1) : Audit.A4292.claim_31 := by
  intro n m G e s hg hs b
  rw [←cut_flat_double G e] at hs ⊢
  have ht : Audit.A4292s31.pruned (doubled G) := by
    intro x; rw [degree_doubled];exact hg x
  obtain ⟨x,hx⟩ : ∃ x, s ((double_chart G).vertices x) = b := by
    obtain ⟨u,v,hu,hv,_⟩ := hs.1
    cases b
    · exact ⟨u,hu⟩
    · exact ⟨v,hv⟩
  have res := h _ _ _ ht (e,false) (color_to_two _ _ s hs) x
  rw [order_transfer _ _ s hs,hx] at res
  exact res

theorem solution : Audit.A4292.claim_31 ↔ Audit.A4292s31.claim_1 :=
  ⟨from_graph,from_net⟩

end Sub.S4403
