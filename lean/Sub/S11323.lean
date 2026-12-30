import Audit.A11319
import Audit.A11319s21
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11323

open Audit.A11319 Audit.A11319s21
open scoped Classical
variable {V : Type} {X : Type} {G : SimpleGraph V} {n m r : ℕ}


theorem segment (p : ℕ → V) (k : ℕ)
    (h : ∀ j < k, G.Adj (p j) (p (j+1))) :
    ∃ w : G.Walk (p 0) (p k), w.length = k ∧ ∀ j ≤ k, w.getVert j = p j := by
  induction k generalizing p with
  | zero =>
    refine ⟨.nil,rfl,?_⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    simp
  | succ k ih =>
    obtain ⟨w,hw,hj⟩ := ih (fun i => p (i+1)) (fun j hle => h (j+1) (by omega))
    refine ⟨.cons (h 0 (by omega)) w,by simp [hw],?_⟩
    intro j hs
    cases j with
    | zero => simp
    | succ j =>
      rw [SimpleGraph.Walk.getVert_cons_succ]
      exact hj j (by omega)

theorem within_graph {x y : V} :
    nearBy G.Adj r x y ↔ closeBy G x y r := by
  constructor
  · rintro ⟨k,hk,p,rfl,rfl,hp⟩
    obtain ⟨w,hw,_⟩ := segment p k hp
    exact w.edist_le.trans (by rw [hw]; exact_mod_cast hk)
  · intro h
    unfold closeBy at h
    have ht : G.edist x y ≠ ⊤ := ne_of_lt (lt_of_le_of_lt h (by simp))
    obtain ⟨w,hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top ht
    refine ⟨w.length,?_, w.getVert,w.getVert_zero,w.getVert_length,fun j hj => w.adj_getVert_succ hj⟩
    exact_mod_cast hw.trans_le h


theorem circuitGraph (G : SimpleGraph V) : hasCircuit G.Adj ↔ ¬ G.IsAcyclic := by
  constructor
  · rintro ⟨m,hm,p,hc,hi,hp⟩ ha
    have h := (hp (m-1) (by omega)).symm
    rw [show m-1+1=m by omega,← hc] at h
    obtain ⟨w,hw,hwv⟩ := segment p (m-1) (fun j hj => hp j (by omega))
    have hw' : w.IsPath := by
      apply (SimpleGraph.Walk.IsPath.getVert_injOn_iff w).mp
      intro i hi' j hj' hq
      change i ≤ w.length at hi'
      change j ≤ w.length at hj'
      rw [hwv i (by omega),hwv j (by omega)] at hq
      exact hi i (by omega) j (by omega) hq
    have he := (ha.subsingleton_path (p 0) (p (m-1))).allEq ⟨w,hw'⟩ ⟨h.toWalk,by simp [h.ne]⟩
    have hf : w = h.toWalk := congrArg Subtype.val he
    rw [hf] at hw
    simp at hw
    omega
  · intro ha
    obtain ⟨v,w,hw⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp ha
    refine ⟨w.length,hw.three_le_length,w.getVert,by simp,?_,fun i hi => w.adj_getVert_succ hi⟩
    exact fun i hi j hj e => hw.getVert_injOn' (show i ≤ w.length - 1 by omega) (show j ≤ w.length - 1 by omega) e

theorem byIso {g : X → X → Prop} {h : V → V → Prop} (e : X ≃ V)
    (he : ∀ x y, g x y ↔ h (e x) (e y)) (x y : X) :
    nearBy g r x y ↔ nearBy h r (e x) (e y) := by
  constructor
  · rintro ⟨t,ht,p,hx,hy,hp⟩
    exact ⟨t,ht,e ∘ p,congrArg e hx,congrArg e hy,fun i hi => (he _ _).mp (hp i hi)⟩
  · rintro ⟨t,ht,p,hx,hy,hp⟩
    refine ⟨t,ht,e.symm ∘ p,by simp [hx],by simp [hy],?_⟩
    intro i hi
    exact (he _ _).mpr (by simpa using hp i hi)

theorem circIso {g : X → X → Prop} {h : V → V → Prop} (e : X ≃ V)
    (he : ∀ x y, g x y ↔ h (e x) (e y)) :
    hasCircuit g ↔ hasCircuit h := by
  constructor
  · rintro ⟨t,ht,p,hx,hi,hp⟩
    exact ⟨t,ht,e ∘ p,congrArg e hx,fun i h1 j h2 hh => hi i h1 j h2 (e.injective hh),
      fun i h1 => (he _ _).mp (hp i h1)⟩
  · rintro ⟨t,ht,p,hx,hi,hp⟩
    refine ⟨t,ht,e.symm ∘ p,congrArg e.symm hx,fun i h1 j h2 hh => hi i h1 j h2 (e.symm.injective hh),?_⟩
    intro i h1
    exact (he _ _).mpr (by simpa using hp i h1)


theorem setCard {α β : Type} [Finite α] [Finite β] (f : α → β)
    (hf : Function.Injective f) (D : Finset α) (H : Set β)
    (he : ∀ i, i ∈ D ↔ f i ∈ H) (hs : ∀ y ∈ H, ∃ x, f x = y) :
    D.card = H.ncard := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun x _ => f x) (fun x hx => (he x).mp hx)
    (fun _ _ _ _ h => hf h) ?_
  intro y hy
  obtain ⟨x,rfl⟩ := hs y hy
  exact ⟨x,(he x).mpr hy,rfl⟩

theorem filterCard {α β : Type} [Fintype α] [Finite β] (e : α ≃ β) (D : α → Prop)
    (H : Set β) (he : ∀ i, D i ↔ e i ∈ H) :
    (Finset.univ.filter D).card = H.ncard :=
  setCard e e.injective _ H (by simpa using he) (fun y _ => e.surjective y)

def edgeProject (e : X ≃ V) (p : X × X) : Sym2 V := s(e p.1, e p.2)
theorem pEdge (e : X ≃ V) (D : Finset (X × X)) (x y : X) :
    s(e x,e y) ∈ edgeProject e '' (D : Set (X × X)) ↔ (x,y) ∈ D ∨ (y,x) ∈ D := by
  constructor
  · rintro ⟨⟨i,j⟩,h,hp⟩
    change s(e i,e j) = s(e x,e y) at hp
    simp only [Sym2.eq_iff, e.injective.eq_iff] at hp
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl h
    · exact .inr h
  · rintro (h|h)
    · exact ⟨(x,y),h,rfl⟩
    · exact ⟨(y,x),h,Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)⟩


theorem fewMatch [Fintype X] [Fintype V] {g : X → X → Prop} (e : X ≃ V)
    (he : ∀ x y, g x y ↔ G.Adj (e x) (e y)) (w : ℕ) :
    (∃ D : Finset (X × X), D.card ≤ w ∧
      ¬hasCircuit (fun x y => g x y ∧ (x,y) ∉ D ∧ (y,x) ∉ D)) ↔ fewCycles G w := by
  constructor
  · rintro ⟨D,hD,hn⟩
    let S := edgeProject e '' (D : Set (X × X))
    refine ⟨G.deleteEdges S,SimpleGraph.deleteEdges_le _,?_,Set.toFinite _,?_⟩
    · by_contra ha
      apply hn
      refine (circIso (h:=(G.deleteEdges S).Adj) e ?_).mpr ((circuitGraph _).mpr ha)
      intro x y
      rw [SimpleGraph.deleteEdges_adj,he x y]
      simp only [S,pEdge,not_or]
    · have hs : G.edgeSet \ (G.deleteEdges S).edgeSet ⊆ S := by
        intro t
        induction t using Sym2.inductionOn with
        | _ x y =>
          intro ht
          by_contra hh
          exact ht.2 ((SimpleGraph.mem_edgeSet _).mpr
            (SimpleGraph.deleteEdges_adj.mpr ⟨(G.mem_edgeSet).mp ht.1,hh⟩))
      exact (Set.ncard_le_ncard hs).trans ((Set.ncard_image_le (Set.toFinite _)).trans (by simpa using hD))
  · rintro ⟨H,hsub,ha,_,hc⟩
    have hs : Function.Surjective (edgeProject e) := by
      intro t
      induction t using Sym2.inductionOn with
      | _ x y =>
        exact ⟨(e.symm x,e.symm y),by simp [edgeProject]⟩
    let S := G.edgeSet \ H.edgeSet
    let D := ((Function.surjInv hs) '' S).toFinset
    have heq : edgeProject e '' (D : Set (X × X)) = S := by
      simp only [D,Set.coe_toFinset,Set.image_image, Function.surjInv_eq,Set.image_id']
    have hd : D.card ≤ w := by
      rw [← Set.ncard_coe_finset]
      simp only [D,Set.coe_toFinset]
      exact (Set.ncard_image_le (Set.toFinite _)).trans hc
    refine ⟨D,hd,?_⟩
    have hh : ∀ x y, (g x y ∧ (x,y) ∉ D ∧ (y,x) ∉ D) ↔ H.Adj (e x) (e y) := by
      intro x y
      rw [he,← not_or,← pEdge e D,heq]
      simp only [S, Set.mem_sdiff,SimpleGraph.mem_edgeSet]
      exact ⟨fun h => Classical.byContradiction fun hn => h.2 ⟨h.1,hn⟩,fun h => ⟨hsub h,fun hn => hn.2 h⟩⟩
    rw [circIso e hh,circuitGraph]
    exact not_not.mpr ha

theorem keepAdj {U : Set V} (x y : V) :
    (keep G U).Adj x y ↔ x ∈ U ∧ y ∈ U ∧ G.Adj x y := by
  rw [keep,SimpleGraph.fromRel_adj]
  refine ⟨?_,fun h => ⟨h.2.2.ne,.inl h⟩⟩
  rintro ⟨_,(h|⟨a,b,c⟩)⟩
  · exact h
  · exact ⟨b,a,c.symm⟩

theorem ballRel {g : X → X → Prop} (e : X ≃ V)
    (he : ∀ x y, g x y ↔ G.Adj (e x) (e y)) (x y : X) :
    nearBy g r x y ↔ e y ∈ ballV G (e x) r :=
  (byIso e he x y).trans within_graph

theorem baseMatch (g : Fin n → Fin n → Prop) (H : Net n) (e : Equiv.Perm (Fin n))
    (he : ∀ x y, g x y ↔ H.Adj (e x) (e y)) (p : Params) :
    regularBase g p.d (p.R n) p.w p.δ ↔ p.bar H := by
  have hb (v x y : Fin n) : localGraph g (p.R n) v x y ↔
      (ballG H (e v) (p.R n)).Adj (e x) (e y) := by
    rw [localGraph,he,ballRel e he,ballRel e he,ballG,keepAdj]
    exact ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩,fun h => ⟨h.2.2,h.1,h.2.1⟩⟩
  have hd (x : Fin n) : (Finset.univ.filter (g x)).card = deg H (e x) :=
    filterCard e _ _ fun y => (he _ _).trans (H.mem_neighborSet _ _).symm
  have hc : (Finset.univ.filter fun x => hasCircuit (localGraph g (p.R n) x)).card =
      ({x | ¬ (ballG H x (p.R n)).IsAcyclic} : Set (Fin n)).ncard :=
    filterCard e _ _ fun v => (circIso e (hb v)).trans (circuitGraph _)
  unfold regularBase
  rw [hc]
  constructor
  · rintro ⟨_,_,hdg,hfc,hle⟩
    refine ⟨?_,?_,hle⟩
    · intro x
      obtain ⟨i,rfl⟩ := e.surjective x
      exact (hd i).symm.trans (hdg i)
    · intro x
      obtain ⟨i,rfl⟩ := e.surjective x
      exact (fewMatch e (hb i) p.w).mp (hfc i)
  · rintro ⟨hr,hfc,hle⟩
    exact ⟨fun x y h => (he _ _).mpr ((he _ _).mp h).symm,
      fun x h => ((he _ _).mp h).ne rfl,fun x => (hd x).trans (hr _),
      fun x => (fewMatch e (hb x) _).mpr (hfc _),hle⟩

def linked (u : Swap n) (e : Equiv.Perm (Fin n)) (K : Fin m → Edge n)
    (l a b c : Fin m → Fin n) : Prop :=
  Function.Injective K ∧ (∀ i, K i ∈ u.B) ∧ (∀ j ∈ u.B, ∃ i, K i = j) ∧
    (∀ i, K i = (e (l i),e (a i))) ∧ (∀ i, u.s (K i) = (e (b i),e (c i)))

variable {u : Swap n} {e : Equiv.Perm (Fin n)} {K : Fin m → Edge n}
  {l a b c : Fin m → Fin n} {g : Fin n → Fin n → Prop} {T : Fin n → Prop}

theorem keepExt (he : ∀ x y, g x y ↔ u.G.Adj (e x) (e y))
    (ht : ∀ x, T x ↔ e x ∈ u.T) (x y : Fin n) :
    Audit.A11319s21.outside g T x y ↔ u.D.Adj (e x) (e y) := by
  rw [Audit.A11319s21.outside,Swap.D,Audit.A11319.outside,keepAdj,
    Set.mem_compl_iff,Set.mem_compl_iff,← ht,← ht,← he]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩,fun h => ⟨h.2.2,h.1,h.2.1⟩⟩

theorem endpoints (h : linked u e K l a b c) (i : Fin m) :
    (K i).1 = e (l i) ∧ (K i).2 = e (a i) ∧ u.b (K i) = e (b i) ∧ u.c (K i) = e (c i) := by
  unfold Swap.b Swap.c
  rw [h.2.2.2.2 i,h.2.2.2.1 i]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem boundCard {Z : Type} [Finite Z] (S : Set Z) (f : Z → Prop)
    (v : Fin m → Z) (hv : Function.Injective v) (hS : ∀ i, v i ∈ S)
    (ht : ∀ j ∈ S, ∃ i, v i = j) (D : Finset (Fin m)) (hd : ∀ i, i ∈ D ↔ f (v i)) :
    D.card = ({j ∈ S | f j} : Set Z).ncard :=
  setCard v hv D _ (fun i => (hd i).trans ⟨fun h => ⟨hS i,h⟩,fun h => h.2⟩)
    fun j hj => ht j hj.1


theorem pairCopy (e : Equiv.Perm (Fin n)) (a b x y : Fin n) :
    swEdge a b x y ↔ pairEdge (e a,e b) (e x) (e y) := by
  simp only [swEdge,pairEdge,Prod.mk.injEq,e.injective.eq_iff]
  exact ⟨fun h => h.elim (fun v => .inl ⟨v.1.symm,v.2.symm⟩)
    (fun v => .inr ⟨v.2.symm,v.1.symm⟩),
    fun h => h.elim (fun v => .inl ⟨v.1.symm,v.2.symm⟩)
    (fun v => .inr ⟨v.2.symm,v.1.symm⟩)⟩

noncomputable def cSupport {Y : Type} (x y z w : Y) : Finset Y := {x,y,z,w}
noncomputable def cMeet {Y : Type} (U V' : Finset Y) := U ∩ V'
theorem cMeetMem {Y : Type} (U V' : Finset Y) (x : Y) :
    x ∈ cMeet U V' ↔ x ∈ U ∧ x ∈ V' := Finset.mem_inter

theorem wMatch (h : linked u e K l a b c)
    (he : ∀ x y, g x y ↔ u.G.Adj (e x) (e y)) (i : Fin m) :
    switchOK g l a b c i ↔ K i ∈ u.W := by
  let S := fun j => cSupport (l j) (a j) (b j) (c j)
  have hs (j : Fin m) (x : Fin n) : x ∈ S j ↔ e x ∈ u.support (K j) := by
    obtain ⟨h1,h2,h3,h4⟩ := endpoints h j
    simp [S,cSupport,Swap.support,h1,h2,h3,h4]
  have cnt := setCard e e.injective _ _ (hs i) (fun x _ => e.surjective x)
  have ci (j : Fin m) : (cMeet (S i) (S j)).card = (u.support (K i) ∩ u.support (K j)).ncard :=
    setCard e e.injective _ _ (by intro x; rw [cMeetMem,hs,hs,Set.mem_inter_iff])
      (fun x _ => e.surjective x)
  have el (x y : Fin n) :
      (g x y ↔ swEdge (l i) (a i) x y ∨ swEdge (b i) (c i) x y) ↔
      (u.G.Adj (e x) (e y) ↔
        pairEdge (K i) (e x) (e y) ∨ pairEdge (u.s (K i)) (e x) (e y)) := by
    rw [h.2.2.2.2 i,h.2.2.2.1 i,he,pairCopy e,pairCopy e]
  constructor
  · rintro ⟨hc,ha,hj⟩
    refine ⟨h.2.1 i,cnt.symm.trans hc,?_,?_⟩
    · intro x hx y hy
      obtain ⟨v,rfl⟩ := e.surjective x
      obtain ⟨w,rfl⟩ := e.surjective y
      exact (el v w).mp (ha _ ((hs _ _).mpr hx) _ ((hs _ _).mpr hy))
    · intro j hjb hji
      obtain ⟨k,rfl⟩ := h.2.2.1 j hjb
      exact (ci k).symm.trans_le (hj k (fun eq => hji (congrArg K eq)))
  · rintro ⟨_,hc,ha,hj⟩
    refine ⟨cnt.trans hc,?_,?_⟩
    · intro x hx y hy
      exact (el x y).mpr (ha _ ((hs _ _).mp hx) _ ((hs _ _).mp hy))
    · intro j hj'
      exact (ci j).trans_le (hj _ (h.2.1 j) (h.1.ne hj'))


theorem inOut (hu : u.valid) (i : Edge n) (hi : i ∈ u.B) :
    i.1 ∈ u.T ∧ i.2 ∉ u.T ∧ u.b i ∉ u.T ∧ u.c i ∉ u.T := by
  have h : u.D.Adj (u.b i) (u.c i) := hu.1 i hi
  rw [Swap.D,Audit.A11319.outside,keepAdj] at h
  exact ⟨hi.2.1,hi.2.2,h.1,h.2.1⟩

theorem distinctAB (i : Edge n) (hi : i ∈ u.W) : i.2 ≠ u.b i := by
  intro h
  have hx := hi.2.1
  unfold Swap.support at hx
  rw [h, Set.insert_idem] at hx
  have h1 := Set.ncard_insert_le i.1 ({u.b i,u.c i} : Set (Fin n))
  have h2 := Set.ncard_insert_le (u.b i) ({u.c i} : Set (Fin n))
  rw [Set.ncard_singleton] at h2
  omega

theorem changedMatch (hu : u.valid) (x y : Fin n) :
    u.tilde.Adj x y ↔
    (u.D.Adj x y ∧ ¬ ∃ i ∈ u.W, pairEdge (u.s i) x y) ∨
      ∃ i ∈ u.W, swEdge i.2 (u.b i) x y := by
  rw [Swap.tilde,Audit.A11319.outside,keepAdj,Swap.changed,SimpleGraph.fromRel_adj,
      Swap.D,Audit.A11319.outside,keepAdj]
  simp only [Set.mem_compl_iff]
  constructor
  · rintro ⟨hx,hy,_,(⟨h,he⟩|⟨i,hi,ha|ha⟩)|(⟨h,he⟩|⟨i,hi,ha|ha⟩)⟩
    · exact .inl ⟨⟨hx,hy,h⟩,fun ⟨j,hj,hv⟩ => he ⟨j,hj,.inr hv⟩⟩
    · exact (hx (ha.1.symm ▸ hi.1.2.1)).elim
    · exact .inr ⟨i,hi,.inl ha⟩
    · exact .inl ⟨⟨hx,hy,h.symm⟩,fun ⟨j,hj,hv⟩ => he ⟨j,hj,.inr (Or.symm hv)⟩⟩
    · exact (hy (ha.1.symm ▸ hi.1.2.1)).elim
    · exact .inr ⟨i,hi,.inr ⟨ha.2,ha.1⟩⟩
  · rintro (⟨⟨hx,hy,h⟩,he⟩|⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩)
    · refine ⟨hx,hy,h.ne,.inl (.inl ⟨h,?_⟩)⟩
      rintro ⟨j,hj,(hj'|hj')|hj'⟩
      · subst j
        exact hx hj.1.2.1
      · subst j
        exact hy hj.1.2.1
      · exact he ⟨j,hj,hj'⟩
    · have ht := inOut hu i hi.1
      exact ⟨ht.2.1,ht.2.2.1,distinctAB i hi,.inl (.inr ⟨i,hi,.inr ⟨rfl,rfl⟩⟩)⟩
    · have ht := inOut hu i hi.1
      exact ⟨ht.2.2.1,ht.2.1,(distinctAB i hi).symm,.inr (.inr ⟨i,hi,.inr ⟨rfl,rfl⟩⟩)⟩

theorem swLift (h : linked u e K l a b c)
    (he : ∀ x y, g x y ↔ u.G.Adj (e x) (e y)) (f : Fin m → Prop) (F : Edge n → Prop)
    (hf : ∀ i, f i ↔ F (K i)) : (∃ i, switchOK g l a b c i ∧ f i) ↔ ∃ j ∈ u.W, F j := by
  constructor
  · rintro ⟨i,hi,ht⟩
    exact ⟨_,(wMatch h he i).mp hi,(hf i).mp ht⟩
  · rintro ⟨j,hj,ht⟩
    obtain ⟨i,rfl⟩ := h.2.2.1 _ hj.1
    exact ⟨i,(wMatch h he i).mpr hj,(hf i).mpr ht⟩

theorem tildeMatch (hu : u.valid) (h : linked u e K l a b c)
    (he : ∀ x y, g x y ↔ u.G.Adj (e x) (e y))
    (ht : ∀ x, T x ↔ e x ∈ u.T) (x y : Fin n) :
    rewired (Audit.A11319s21.outside g T) a b c (switchOK g l a b c) x y ↔
      u.tilde.Adj (e x) (e y) := by
  rw [changedMatch hu,rewired,keepExt he ht]
  apply or_congr
  · apply and_congr_right
    intro _
    apply not_congr
    apply swLift h he
    intro i
    rw [h.2.2.2.2 i,pairCopy]
  · apply swLift h he
    intro i
    obtain ⟨_,ha,hb,_⟩ := endpoints h i
    simp [swEdge,ha,hb]

theorem defMatch {P : SimpleGraph (Fin n)} {A B : Edge n → Fin n}
    (h : linked u e K l a b c)
    (hp : ∀ x y, g x y ↔ P.Adj (e x) (e y))
    (v w : Fin m → Fin n) (hv : ∀ i, A (K i) = e (v i)) (hw : ∀ i, B (K i) = e (w i))
    (i : Fin m) :
    i ∈ defects g r v w ↔
      ∃ j ∈ u.B, (j ≠ K i ∧ closeBy P (A (K i)) (A j) (r/2)) ∨
        closeBy P (A (K i)) (B j) (r/2) := by
  have dist (x y : Fin n) : nearBy g (r/2) x y ↔ closeBy P (e x) (e y) (r/2) :=
    (byIso e hp x y).trans within_graph
  simp only [defects,Finset.mem_filter,Finset.mem_univ,true_and,dist]
  constructor
  · rintro (⟨j,hn,hj⟩|⟨j,hj⟩)
    · exact ⟨_,h.2.1 j,.inl ⟨h.1.ne hn,by rw [hv,hv]; exact hj⟩⟩
    · exact ⟨_,h.2.1 j,.inr (by rw [hv,hw]; exact hj)⟩
  · rintro ⟨j,hj,hb⟩
    obtain ⟨k,rfl⟩ := h.2.2.1 _ hj
    rw [hv,hv,hw] at hb
    exact hb.elim (fun t => .inl ⟨k,fun e' => t.1 (congrArg K e'),t.2⟩) (fun t => .inr ⟨k,t⟩)


theorem indexNear {H : SimpleGraph (Fin n)}
    (h : linked u e K l a b c) (hm : ∀ x y, g x y ↔ H.Adj (e x) (e y)) (i : Fin m)
    (x : Fin n) :
    (∃ y, endsAt a b i y ∧ nearBy g r x y) ↔ nearSets H {e x} (u.pair (K i)) r := by
  have hp (y : Fin n) : endsAt a b i y ↔ e y ∈ u.pair (K i) := by
    obtain ⟨_,ha,hb,_⟩ := endpoints h i
    simp [Swap.pair,endsAt,ha,hb]
  constructor
  · rintro ⟨y,hy,hd⟩
    exact ⟨e x,rfl,e y,(hp _).mp hy,within_graph.mp ((byIso e hm x y).mp hd)⟩
  · rintro ⟨x',hx,y,hy,hd⟩
    rw [Set.mem_singleton_iff] at hx
    subst x'
    obtain ⟨z,rfl⟩ := e.surjective y
    exact ⟨z,(hp _).mpr hy,(byIso e hm x z).mpr (within_graph.mpr hd)⟩

theorem twoNear {H : SimpleGraph (Fin n)}
    (h : linked u e K l a b c) (hm : ∀ x y, g x y ↔ H.Adj (e x) (e y)) (i j : Fin m) :
    (∀ x y, endsAt a b i x → endsAt a b j y → ¬nearBy g r x y) ↔
      ¬ nearSets H (u.pair (K i)) (u.pair (K j)) r := by
  have hp (i : Fin m) (y : Fin n) : endsAt a b i y ↔ e y ∈ u.pair (K i) := by
    obtain ⟨_,ha,hb,_⟩ := endpoints h i
    simp [Swap.pair,endsAt,ha,hb]
  constructor
  · rintro hi ⟨x,hx,y,hy,he⟩
    obtain ⟨z,rfl⟩ := e.surjective x
    obtain ⟨w,rfl⟩ := e.surjective y
    exact hi z w ((hp _ _).mpr hx) ((hp _ _).mpr hy)
      ((byIso e hm _ _).mpr (within_graph.mpr he))
  · intro hn x y hx hy he
    exact hn ⟨_,(hp _ _).mp hx,_,(hp _ _).mp hy,within_graph.mp ((byIso e hm _ _).mp he)⟩

def answerU (u : Swap n) (p : Params) : Prop :=
  u.nearBounds p →
    (∀ i ∈ u.B \ (u.badA (p.R n) ∪ u.badB (p.R n)),
      ∀ j ∈ u.B, j ≠ i → ¬ nearSets u.tilde (u.pair i) (u.pair j) (p.R n/2)) ∧
    ∀ x ∉ u.T, ({i ∈ u.B | nearSets u.tilde {x} (u.pair i) (p.R n/4)}).ncard ≤ 5*p.w


noncomputable def neighCount {Y : Type} (H : Y → Y → Prop) (a b : Fin m → Y) (x : Y) (r : ℕ) :=
  Finset.univ.filter fun i => ∃ y, endsAt a b i y ∧ nearBy H r x y
theorem memCount {Y : Type} (H : Y → Y → Prop) (a b : Fin m → Y) (x : Y) (r : ℕ) (i : Fin m) :
    i ∈ neighCount H a b x r ↔ ∃ y, endsAt a b i y ∧ nearBy H r x y := by
  simp only [neighCount,Finset.mem_filter,Finset.mem_univ,true_and]
theorem instanceMatch (p : Params) (hu : u.valid) (h : linked u e K l a b c)
    (he : ∀ x y, g x y ↔ u.G.Adj (e x) (e y))
    (ht : ∀ x, T x ↔ e x ∈ u.T) :
    bothDistances (Audit.A11319s21.outside g T)
      (rewired (Audit.A11319s21.outside g T) a b c (switchOK g l a b c)) (p.R n) p.w a b T
      ↔ answerU u p := by
  let F := Audit.A11319s21.outside g T
  let D := rewired F a b c (switchOK g l a b c)
  let A := defects F (p.R n) a b
  let B := defects F (p.R n) b a
  have ha (i : Fin m) := (endpoints h i).2.1
  have hb (i : Fin m) := (endpoints h i).2.2.1
  have ad := defMatch (r:=p.R n) (A:=Prod.snd) (B:=u.b) h (keepExt he ht) a b ha hb
  have bd := defMatch (r:=p.R n) (A:=u.b) (B:=Prod.snd) h (keepExt he ht) b a hb ha
  have hca : A.card = (u.badA (p.R n)).ncard :=
    boundCard u.B _ K h.1 h.2.1 h.2.2.1 A ad
  have hcb : B.card = (u.badB (p.R n)).ncard :=
    boundCard u.B _ K h.1 h.2.1 h.2.2.1 B bd
  have near : (A.card < 3 * p.w ∧ B.card < 2 * p.w) ↔ u.nearBounds p := by
    rw [hca,hcb]; rfl
  have good (i : Fin m) : i ∉ A ∪ B ↔ K i ∈ u.B \ (u.badA (p.R n) ∪ u.badB (p.R n)) := by
    rw [Set.mem_sdiff,Set.mem_union,Finset.mem_union]
    change ¬ (_ ∨ _) ↔ _ ∧ ¬ ((_ ∧ _) ∨ (_ ∧ _))
    simp only [h.2.1 i,true_and,← ad i,← bd i]
    rfl
  have hD := tildeMatch hu h he ht
  have count (x : Fin n) : (neighCount D a b x (p.R n/4)).card =
      ({j ∈ u.B | nearSets u.tilde {e x} (u.pair j) (p.R n/4)}).ncard := by
    apply boundCard u.B _ K h.1 h.2.1 h.2.2.1
    intro i
    rw [memCount]
    exact indexNear h hD i x
  constructor
  · intro hh nh
    obtain ⟨hA,hB⟩ := near.mpr nh
    obtain ⟨far,few⟩ := hh hA hB
    constructor
    · intro i hi j hj hji
      obtain ⟨x,rfl⟩ := h.2.2.1 i hi.1
      obtain ⟨y,rfl⟩ := h.2.2.1 j hj
      exact (twoNear h hD _ _).mp (far x ((good _).mpr hi) y (fun h' => hji (congrArg K h')))
    · intro y hy
      obtain ⟨x,rfl⟩ := e.surjective y
      exact (count x).symm.trans_le (few _ (fun hx => hy ((ht x).mp hx)))
  · intro hh ua ub
    obtain ⟨far,few⟩ := hh (near.mp ⟨ua,ub⟩)
    constructor
    · intro i hi j hji
      exact (twoNear h hD _ _).mpr (far _ ((good i).mp hi) _ (h.2.1 j) (h.1.ne hji))
    · intro x hx
      exact (count x).trans_le (few (e x) (fun h' => hx ((ht x).mpr h')))

theorem assemble (H : Net n) (o : Fin n) (t : ℕ)
    (ha : sampleData H.Adj (nearBy H.Adj t o) l a b c) :
    ∃ s : Draw n, (Swap.mk H o t s).valid ∧
      linked (Swap.mk H o t s) (Equiv.refl _) (fun i => (l i,a i)) l a b c := by
  let T := ballV H o t
  let K := fun i => (l i,a i)
  let B := boundaryE H T
  have hb (j : Edge n) : j ∈ B ↔ ∃ i, K i = j := by
    obtain ⟨x,y⟩ := j
    change H.Adj x y ∧ x ∈ T ∧ y ∉ T ↔ ∃ i, (l i,a i) = (x,y)
    simp only [Prod.mk.injEq,← ha.2.1]
    have ht (q : Fin n) : nearBy H.Adj t o q ↔ q ∈ T := within_graph
    rw [ht,ht]
    exact ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩,fun h => ⟨h.2.2,h.1,h.2.1⟩⟩
  let idx (j : Edge n) (hj : j ∈ B) : Fin m := ((hb j).mp hj).choose
  have spec (j : Edge n) (hj : j ∈ B) : K (idx j hj) = j := ((hb j).mp hj).choose_spec
  let s : Draw n := fun j => if hj : j ∈ B then (b (idx j hj),c (idx j hj)) else j
  have ss (i : Fin m) : s (K i) = (b i,c i) := by
    have hi := (hb _).mpr ⟨i,rfl⟩
    have he : idx (K i) hi = i := ha.1 (spec (K i) hi)
    simp [s,hi,he]
  refine ⟨s,⟨?_,?_⟩,ha.1,fun i => (hb _).mpr ⟨i,rfl⟩,fun j => (hb j).mp,fun i => rfl,ss⟩
  · intro j hj
    obtain ⟨i,rfl⟩ := (hb j).mp hj
    change (Audit.A11319.outside H T).Adj (s (K i)).1 (s (K i)).2
    rw [ss,Audit.A11319.outside,keepAdj]
    have hh := ha.2.2 i
    exact ⟨fun h' => hh.2.1 (within_graph.mpr h'),fun h' => hh.2.2 (within_graph.mpr h'),hh.1⟩
  · intro j hj
    exact dite_eq_right (show j ∉ B from hj)


theorem enumerateBoundary (hu : u.valid)
    (he : ∀ x y, g x y ↔ u.G.Adj (e x) (e y)) (ht : ∀ x, T x ↔ e x ∈ u.T) :
    ∃ (q : ℕ) (I : Fin q → Edge n) (L A B C : Fin q → Fin n), linked u e I L A B C ∧
      sampleData g T L A B C := by
  let q := Fintype.card u.B
  let E := (Fintype.equivFin u.B).symm
  let I : Fin q → Edge n := fun i => (E i).val
  let L := fun i => e.symm (I i).1
  let A := fun i => e.symm (I i).2
  let B := fun i => e.symm (u.b (I i))
  let C := fun i => e.symm (u.c (I i))
  have hi : Function.Injective I := fun _ _ h => E.injective (Subtype.ext h)
  have htI (j : Edge n) (hj : j ∈ u.B) : ∃ i, I i = j := by
    obtain ⟨i,h⟩ := E.surjective ⟨j,hj⟩
    exact ⟨i,congrArg Subtype.val h⟩
  have hj : ∀ i, I i = (e (L i),e (A i)) := by simp [L,A]
  have h : linked u e I L A B C :=
    ⟨hi,fun i => (E i).property,htI,hj,by simp [B,C,Swap.b,Swap.c]⟩
  refine ⟨q,I,L,A,B,C,h,?_,?_,?_⟩
  · intro i j heq
    apply hi
    rw [hj i,hj j]
    exact congrArg (fun t : Fin n × Fin n => (e t.1,e t.2)) heq
  · intro x y
    rw [he,ht,ht]
    constructor
    · rintro ⟨hx,hy,hg⟩
      obtain ⟨i,hs⟩ := htI (e x,e y) ⟨hg,hx,hy⟩
      exact ⟨i,by simp [L,hs],by simp [A,hs]⟩
    · rintro ⟨i,rfl,rfl⟩
      have hb := h.2.1 i
      rw [hj] at hb
      exact ⟨hb.2.1,hb.2.2,hb.1⟩
  · intro i
    rw [keepExt he ht,← (endpoints h i).2.2.1,← (endpoints h i).2.2.2]
    exact hu.1 (I i) (h.2.1 i)


theorem solution : Audit.A11319.claim_21 ↔ Audit.A11319s21.claim_1 := by
  constructor
  · intro h α δ κ d ω hα hω hδ hδ' hκ hκ' hd
    let p : Params := ⟨α,ω,d,δ,κ⟩
    have hok : p.ok := ⟨⟨hα,hδ,hδ',hκ,hκ'⟩,hα,hω,hd⟩
    obtain ⟨k,hk⟩ := h p hok
    refine ⟨(k+d+2)*d+1,?_⟩
    intro N hN heven hn
    have hl : k+d+2 < N := by
      by_contra! ht
      have := Nat.mul_le_mul_right d ht
      omega
    dsimp only
    intro t ht ht' graph hg μ L A B C hs
    let J : Net N := ⟨graph,⟨fun x y => hg.1 x y⟩,⟨fun x => hg.2.1 x⟩⟩
    let o : Fin N := ⟨0,hn⟩
    obtain ⟨s,hv,hK⟩ := assemble J o t hs
    let X := Swap.mk J o t s
    have hb : p.bar J :=
      (baseMatch graph J (Equiv.refl _) (fun _ _ => Iff.rfl) p).mp hg
    have ans : answerU X p :=
      hk N (by omega) (by omega) (show d < N by omega) heven X ⟨ht,ht'⟩ hb hv
    exact (instanceMatch (g:=graph) (T:=nearBy graph t o) p hv hK
      (fun x y => Iff.rfl) (fun x => within_graph (G:=J))).mpr ans
  · intro h p hp
    obtain ⟨k,hk⟩ := h p.a p.δ p.κ p.d p.w hp.1.1 hp.2.2.1 hp.1.2.1 hp.1.2.2.1
      hp.1.2.2.2.1 hp.1.2.2.2.2 hp.2.2.2
    have hd : 1 ≤ p.d := by
      by_contra! ht
      have hz : p.d = 0 := by omega
      have hx := hp.2.2.2
      rw [scale,hz,Nat.cast_zero,zero_sub,Real.sqrt_eq_zero_of_nonpos (by norm_num)] at hx
      exact (not_lt.mpr hx) (by positivity)
    refine ⟨k,?_⟩
    intro N hN hN' _ heven U ht hb hv
    let o : Fin N := ⟨0,by omega⟩
    let e := Equiv.swap o U.o
    let graph := fun x y => U.G.Adj (e x) (e y)
    let Y := nearBy graph U.l o
    have he : ∀ x y, graph x y ↔ U.G.Adj (e x) (e y) := fun _ _ => Iff.rfl
    have hY (x : Fin N) : Y x ↔ e x ∈ U.T := by
      change nearBy graph U.l o x ↔ e x ∈ ballV U.G U.o U.l
      rw [ballRel e he,show e o = U.o from Equiv.swap_apply_left _ _]
    obtain ⟨q,I,L,A,B,C,hI,hs⟩ := enumerateBoundary hv he hY
    have hn : k ≤ N * p.d := hN.trans (Nat.le_mul_of_pos_right N hd)
    have hg := (baseMatch graph U.G e he p).mpr hb
    exact (instanceMatch p hv hI he hY).mp
      (hk N hn heven (by omega) U.l ht.1 ht.2 graph hg q L A B C hs)

end Sub.S11323
