import Audit.A4292
import Audit.A4292s29

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4398

open Audit.A4292.Friedman0405020GraphReadback Finset
open Audit.A4292s29 hiding includes pruned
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

def flatten (G : Net V E) (c : Chart G n m) : Graph n m where
  src i := c.vertices (G.tail (c.rep (c.edges.symm i)))
  dst i := c.vertices (head G (c.rep (c.edges.symm i)))
  label _ := false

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
    (hp : Audit.A4292s29.pruned G) : pruned (flatten G c) := by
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

def transport {α β : Type} (u : α ≃ Fin n) (v : β ≃ Fin m) (f : α ↪ β) : Fin n ↪ Fin m :=
  (u.symm.toEmbedding.trans f).trans v.toEmbedding

theorem transport_onto {α β : Type} (u : α ≃ Fin n) (v : β ≃ Fin m) (f : α ↪ β)
    (h : Function.Surjective (transport u v f)) : Function.Surjective f := by
  intro y
  obtain ⟨x,hx⟩ := h (v y)
  exact ⟨u.symm x,v.injective hx⟩

theorem adapt_reps {T : Net V E} {G : Net W F} (f : V ↪ W) (g : E ↪ F)
    (h : Audit.A4292s29.includes T G f g) (c : Chart T n m) (s : Chart G l k) :
    ∃ (t : Chart T n m) (j : Orbs T ↪ Orbs G),
      (∀ q, g (t.rep q) = s.rep (j q)) ∧ (Function.Surjective j → Function.Surjective g) := by
  let j : Orbs T ↪ Orbs G :=
    ⟨fun q => orb G (g (c.rep q)),by
      intro a b eq
      have w : orb T (c.rep a) = orb T (c.rep b) := by
        apply (same_pair _ _ _).mpr
        rcases (same_pair G _ _).mp eq with e|e
        · exact Or.inl (g.injective e)
        · exact Or.inr (g.injective (e.trans (h _).2))
      simpa only [c.eq_orb] using w⟩
  have step (q : Orbs T) : ∃ e, orb T e = q ∧ g e = s.rep (j q) := by
    have eq : orb G (s.rep (j q)) = orb G (g (c.rep q)) := s.eq_orb _
    rcases (same_pair G _ _).mp eq with e|e
    · exact ⟨c.rep q,c.eq_orb _,e.symm⟩
    · exact ⟨T.rev (c.rep q),by rw [rev_same,c.eq_orb],((h _).2).symm.trans e.symm⟩
  choose r hr he using step
  refine ⟨{c with rep:=r,eq_orb:=hr},j,he,?_⟩
  intro onto a
  obtain ⟨q,hq⟩ := onto (orb G a)
  have eq : orb G a = orb G (g (r q)) := by rw [he,s.eq_orb,hq]
  rcases (same_pair G _ _).mp eq with e|e
  · exact ⟨r q,e.symm⟩
  · exact ⟨T.rev (r q),((h _).2).symm.trans e.symm⟩

theorem use_graph (h : Audit.A4292.claim_29) : Audit.A4292s29.claim_1 := by
  intro V E W F _ _ _ _ T G f g hg ht hs
  let s := canon G
  obtain ⟨t,j,hj,onto⟩ := adapt_reps f g hg (canon T) s
  let u := transport t.vertices s.vertices f
  let v := transport t.edges s.edges j
  have hi : includes (flatten T t) (flatten G s) u v := by
    intro e
    simp only [u,v,transport,flatten,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply,←hj,head,(hg _).1,(hg _).2]
    simp
  have a := h _ _ _ _ _ _ _ _ (chart_pruned t ht) (chart_pruned s hs) hi
  rw [order_chart t,order_chart s]
  refine ⟨a.1,fun bad => a.2 ?_⟩
  rcases bad with b|b
  · exact Or.inl fun k => b (transport_onto _ _ _ k)
  · exact Or.inr fun k => b (onto (transport_onto _ _ _ k))

theorem use_net (h : Audit.A4292s29.claim_1) : Audit.A4292.claim_29 := by
  intro n m l k T G f g ht hs hi
  let j : (Fin m × Bool) ↪ (Fin k × Bool) :=
    ⟨fun a => (g a.1,a.2),fun _ _ e => Prod.ext
      (g.injective (congrArg Prod.fst e)) (congrArg (Prod.snd (α:=Fin k)) e)⟩
  have hg : Audit.A4292s29.includes (doubled T) (doubled G) f j := by
    rintro ⟨a,b⟩
    refine ⟨?_,rfl⟩
    cases b
    · exact (hi a).1.symm
    · exact (hi a).2.1.symm
  have hT : Audit.A4292s29.pruned (doubled T) := by
    intro x; rw [degree_doubled]; exact ht x
  have hG : Audit.A4292s29.pruned (doubled G) := by
    intro x; rw [degree_doubled]; exact hs x
  have res := h _ _ _ _ _ _ _ _ hg hT hG
  rw [order_doubled,order_doubled] at res
  refine ⟨res.1,fun bad => res.2 ?_⟩
  rcases bad with b|b
  · exact Or.inl b
  · refine Or.inr fun onto => b fun e => ?_
    obtain ⟨a,ha⟩ := onto (e,false)
    exact ⟨a.1,congrArg Prod.fst ha⟩

theorem solution : Audit.A4292.claim_29 ↔ Audit.A4292s29.claim_1 :=
  ⟨use_graph,use_net⟩

end Sub.S4398
