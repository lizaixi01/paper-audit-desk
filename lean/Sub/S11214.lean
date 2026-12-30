import Mathlib
import Audit.A7273

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11214

open scoped Classical
open Audit.A7273

def arcs {V : Type} (G : SimpleGraph V) : Set (V × V) := {e | G.Adj e.1 e.2}

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

theorem keep_iff {T : Set V} {x y : V} :
    (keep G T).Adj x y ↔ x ∈ T ∧ y ∈ T ∧ G.Adj x y := by
  rw [keep, SimpleGraph.fromRel_adj]
  exact ⟨fun h => h.2.elim id (fun e => ⟨e.2.1,e.1,e.2.2.symm⟩),
    fun h => ⟨h.2.2.ne, Or.inl h⟩⟩

theorem erase_iff {T : Set V} {x y : V} :
    (outside G T).Adj x y ↔ x ∉ T ∧ y ∉ T ∧ G.Adj x y := keep_iff


variable {k R : ℕ} {x y o : V}
theorem ballGrow (hx : x ∈ ballV G o k) (hxy : G.Adj x y) :
    y ∈ ballV G o (k+1) := by
  change G.edist o y ≤ ↑(k+1)
  calc
    _ ≤ G.edist o x + G.edist x y := SimpleGraph.edist_triangle
    _ ≤ _ := by
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr hxy, Nat.cast_add, Nat.cast_one]
      exact add_le_add hx le_rfl

theorem smallBall (h : k ≤ R) (hx : x ∈ ballV G o k) :
    x ∈ ballV G o R :=
  le_trans (show G.edist o x ≤ k from hx) (by exact_mod_cast h)


open SimpleGraph
variable {n : ℕ} {u : Swap n} {i j : Edge n} {x y : Fin n}

def touched (u : Swap n) (x y : Fin n) : Prop :=
  ∃ e ∈ u.W, x ∈ u.support e ∧ y ∈ u.support e

def pairBefore (u : Swap n) (i : Edge n) (x y : Fin n) : Prop :=
  pairEdge i x y ∨ pairEdge (u.s i) x y

def pairAfter (u : Swap n) (i : Edge n) (x y : Fin n) : Prop :=
  pairEdge (i.1,u.c i) x y ∨ pairEdge (i.2,u.b i) x y

theorem pairSym {e : Edge n} : pairEdge e x y ↔ pairEdge e y x := or_comm

theorem pairEq (e : Edge n) (a b : Fin n) :
    pairEdge e a b ↔ (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1) := by
  rcases e with ⟨r,s⟩
  simp only [pairEdge,Prod.mk.injEq]
  grind

theorem quadDistinct (hi : i ∈ u.W) :
    i.1 ≠ i.2 ∧ i.1 ≠ u.b i ∧ i.1 ≠ u.c i ∧
    i.2 ≠ u.b i ∧ i.2 ≠ u.c i ∧ u.b i ≠ u.c i := by
  let L := [i.1, i.2, u.b i, u.c i]
  have eq : L.toFinset = (u.support i).toFinset := by
    ext a
    rw [List.mem_toFinset,Set.mem_toFinset]
    simp [L,Swap.support]
  have hn : L.Nodup := by
    have hcard : L.toFinset.card = L.length := by
      rw [eq,← Set.ncard_eq_toFinset_card',hi.2.1]
      rfl
    exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (L : Multiset (Fin n)))).mp hcard
  simpa [L,and_assoc] using hn

theorem supportedBefore (h : pairBefore u i x y) : x ∈ u.support i ∧ y ∈ u.support i := by
  simp only [pairBefore,pairEq] at h
  simp only [Swap.support,Swap.b,Swap.c,Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

theorem supportedAfter (h : pairAfter u i x y) : x ∈ u.support i ∧ y ∈ u.support i := by
  simp only [pairAfter,pairEq] at h
  simp only [Swap.support,Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

theorem uniqueQuad (hi : i ∈ u.W) (hj : j ∈ u.B) (hne : x ≠ y)
    (ha : x ∈ u.support i) (hb : y ∈ u.support i)
    (hc : x ∈ u.support j) (hd : y ∈ u.support j) : i = j := by
  by_contra hh
  have h := hi.2.2.2 j hj (Ne.symm hh)
  exact hne ((Set.ncard_le_one (by toFinite_tac)).mp h _ ⟨ha,hc⟩ _ ⟨hb,hd⟩)

theorem swapEdge (u : Swap n) (x y : Fin n) :
    u.changed.Adj x y ↔
      (u.G.Adj x y ∧ ¬ ∃ k ∈ u.W, pairBefore u k x y) ∨
        ∃ k ∈ u.W, pairAfter u k x y := by
  have rev : (∃ k ∈ u.W, pairBefore u k x y) ↔ ∃ k ∈ u.W, pairBefore u k y x := by
    simp only [pairBefore,pairSym (x := x) (y := y)]
  have neq : ∀ k ∈ u.W, pairAfter u k x y → x ≠ y := by
    intro k hk h
    obtain ⟨_,_,h1,h2,_,_⟩ := quadDistinct hk
    simp only [pairAfter,pairEq] at h
    grind
  rw [Swap.changed,SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_,(⟨a,b⟩|⟨k,hk,h⟩)|(⟨a,b⟩|⟨k,hk,h⟩)⟩
    · exact Or.inl ⟨a,b⟩
    · refine Or.inr ⟨k,hk,?_⟩
      simp only [pairAfter,pairEq]; tauto
    · exact Or.inl ⟨a.symm,fun e => b (rev.mp e)⟩
    · refine Or.inr ⟨k,hk,?_⟩
      simp only [pairAfter,pairEq]; tauto
  · rintro (⟨a,b⟩|⟨k,hk,h⟩)
    · exact ⟨a.ne,.inl (.inl ⟨a,b⟩)⟩
    · refine ⟨neq k hk h,?_⟩
      simp only [pairAfter,pairEq] at h
      rcases h with (h|h)|(h|h)
      · exact .inl (.inr ⟨k,hk,.inl h⟩)
      · exact .inr (.inr ⟨k,hk,.inl h.symm⟩)
      · exact .inl (.inr ⟨k,hk,.inr h⟩)
      · exact .inr (.inr ⟨k,hk,.inr h.symm⟩)

theorem unchanged (h : ¬ touched u x y) : u.changed.Adj x y ↔ u.G.Adj x y := by
  rw [swapEdge]
  constructor
  · rintro (⟨a,_⟩|⟨i,hi,e⟩)
    · exact a
    · exact (h ⟨i,hi,supportedAfter e⟩).elim
  · refine fun he => Or.inl ⟨he,?_⟩
    rintro ⟨i,hi,e⟩
    exact h ⟨i,hi,supportedBefore e⟩

theorem activeEdges (hi : i ∈ u.W) (hx : x ∈ u.support i) (hy : y ∈ u.support i) :
    u.changed.Adj x y ↔ pairAfter u i x y := by
  refine ⟨fun h => ?_,fun h => (swapEdge u x y).mpr (.inr ⟨i,hi,h⟩)⟩
  rcases (swapEdge u x y).mp h with ⟨a,b⟩|⟨j,hj,e⟩
  · exact (b ⟨i,hi,(hi.2.2.1 x hx y hy).mp a⟩).elim
  · have eq := uniqueQuad hi hj.1 h.ne hx hy (supportedAfter e).1 (supportedAfter e).2
    exact eq.symm ▸ e

theorem passiveEdges (hi : i ∈ u.B) (h0 : i ∉ u.W) (hx : x ∈ u.support i)
    (hy : y ∈ u.support i) : u.changed.Adj x y ↔ u.G.Adj x y := by
  by_cases hxy : x = y
  · simp [hxy]
  apply unchanged
  rintro ⟨j,hj,ha,hb⟩
  exact h0 ((uniqueQuad hj hi hxy ha hb hx hy) ▸ hj)

theorem splitBall (G : Net n) (o y : Fin n) (k : ℕ) :
    y ∈ ballV G o (k+1) ↔ y ∈ ballV G o k ∨ ∃ x ∈ ballV G o k, G.Adj x y := by
  constructor
  · intro h
    have hl : G.edist y o ≤ ↑(k+1) := by rw [SimpleGraph.edist_comm]; exact h
    obtain ⟨q,hq⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (show G.edist y o ≠ ⊤ by intro he; rw [he] at hl; simp at hl)
    have hc : q.length ≤ k+1 := by exact_mod_cast hq.trans_le hl
    cases q with
    | nil => left; simp [ballV]
    | @cons _ a _ h p =>
      refine Or.inr ⟨a,?_,h.symm⟩
      rw [SimpleGraph.Walk.length_cons] at hc
      change G.edist o a ≤ ↑k
      rw [SimpleGraph.edist_comm]
      exact p.edist_le.trans (Nat.cast_le.mpr (by omega))
  · rintro (h|⟨a,h,h'⟩)
    · exact smallBall (Nat.le_succ _) h
    · exact ballGrow h h'

theorem insideSupport (hu : u.valid) (hi : i ∈ u.B)
    (hx : x ∈ u.T) (hs : x ∈ u.support i) : x = i.1 := by
  have he : u.b i ∉ u.T ∧ u.c i ∉ u.T ∧ u.G.Adj (u.b i) (u.c i) :=
    erase_iff.mp (hu.1 i hi)
  have h2 : i.2 ∉ u.T := hi.2.2
  simp only [Swap.support,Set.mem_insert_iff,Set.mem_singleton_iff] at hs
  grind

theorem innerEdges (hu : u.valid) {k : ℕ} (hk : k < u.l)
    (hx : x ∈ ballV u.G u.o k) (y : Fin n) :
    u.changed.Adj x y ↔ u.G.Adj x y := by
  apply unchanged
  rintro ⟨i,hi,hs,_⟩
  have he := insideSupport hu hi.1 (smallBall hk.le hx) hs
  have ha : u.G.Adj x i.2 := he.symm ▸ hi.1.1
  exact hi.1.2.2 (smallBall hk (ballGrow hx ha))

theorem sameBall (hu : u.valid) (k : ℕ) (hk : k ≤ u.l) :
    ballV u.changed u.o k = ballV u.G u.o k := by
  induction k with
  | zero => ext; simp [ballV]
  | succ k ih =>
    ext y
    rw [splitBall,splitBall,ih (by omega)]
    exact or_congr_right (exists_congr fun x =>
      and_congr_right fun hx => innerEdges hu hk hx y)

theorem crossingCriterion (hu : u.valid) (hx : x ∈ u.T) (hy : y ∉ u.T) :
    u.changed.Adj x y ↔ (u.G.Adj x y ∧ (x,y) ∉ u.W) ∨
      ∃ k ∈ u.W, x = k.1 ∧ y = u.c k := by
  have h1 : (∃ k ∈ u.W, pairBefore u k x y) ↔ (x,y) ∈ u.W := by
    constructor
    · rintro ⟨k,hk,h⟩
      have hxo := insideSupport hu hk.1 hx (supportedBefore h).1
      have hout : u.b k ∉ u.T ∧ u.c k ∉ u.T ∧ u.G.Adj (u.b k) (u.c k) :=
        erase_iff.mp (hu.1 k hk.1)
      have hks : k.1 ∈ u.T := hk.1.2.1
      change pairEdge k x y ∨ pairEdge (u.b k,u.c k) x y at h
      have eq : (x,y) = k := by
        simp only [pairEq] at h
        apply Prod.ext
        · exact hxo
        · grind
      exact eq.symm ▸ hk
    · exact fun h => ⟨_,h,.inl (.inl rfl)⟩
  have h2 : (∃ k ∈ u.W, pairAfter u k x y) ↔ ∃ k ∈ u.W, x = k.1 ∧ y = u.c k := by
    constructor
    · rintro ⟨k,hk,h⟩
      have hxo := insideSupport hu hk.1 hx (supportedAfter h).1
      have hq := quadDistinct hk
      refine ⟨k,hk,hxo,?_⟩
      simp only [pairAfter,pairEq] at h
      grind
    · rintro ⟨k,hk,rfl,rfl⟩
      exact ⟨k,hk,.inl (.inl rfl)⟩
  rw [swapEdge,h1,h2]

noncomputable def newEdge (u : Swap n) (i : Edge n) : Edge n := (i.1,u.aNew i)

theorem newSupport (u : Swap n) (i : Edge n) :
    (newEdge u i).1 ∈ u.support i ∧ (newEdge u i).2 ∈ u.support i := by
  by_cases h : i ∈ u.W <;> simp [newEdge,Swap.aNew,h,Swap.support]

theorem newCross (hu : u.valid) (hi : i ∈ u.B) :
    (newEdge u i).1 ∈ u.T ∧ (newEdge u i).2 ∉ u.T := by
  refine ⟨hi.2.1,?_⟩
  by_cases h : i ∈ u.W
  · have hh : u.c i ∉ u.T := (erase_iff.mp (hu.1 i hi)).2.1
    simpa [newEdge,Swap.aNew,h] using hh
  · simpa [newEdge,Swap.aNew,h] using (show i.2 ∉ u.T from hi.2.2)

theorem newInjective (hu : u.valid) : Set.InjOn (newEdge u) u.B := by
  intro a ha b hb he
  have h := newCross hu ha
  have hn : (newEdge u a).1 ≠ (newEdge u a).2 := fun eq => h.2 (eq ▸ h.1)
  have aa := newSupport u a
  have ab := newSupport u b
  rw [← he] at ab
  by_cases hwa : a ∈ u.W
  · exact uniqueQuad hwa hb hn aa.1 aa.2 ab.1 ab.2
  by_cases hwb : b ∈ u.W
  · exact (uniqueQuad hwb ha hn ab.1 ab.2 aa.1 aa.2).symm
  simpa [newEdge,Swap.aNew,hwa,hwb, Prod.ext_iff] using he

theorem boundaryImage (hu : u.valid) :
    boundaryE u.changed u.T = newEdge u '' u.B := by
  ext e
  constructor
  · rintro ⟨he,h1,h2⟩
    rcases (crossingCriterion hu h1 h2).mp he with ⟨a,b⟩|⟨k,hk,hh,hc⟩
    · have hn : e ∉ u.W := b
      exact ⟨e,⟨a,h1,h2⟩,by simp [newEdge,Swap.aNew,hn]⟩
    · exact ⟨k,hk.1,Prod.ext hh.symm (by simp [newEdge,Swap.aNew,hk,hc])⟩
  · rintro ⟨i,hi,rfl⟩
    have he := newCross hu hi
    refine ⟨(crossingCriterion hu he.1 he.2).mpr ?_,he⟩
    by_cases hw : i ∈ u.W
    · exact .inr ⟨i,hw,rfl,by simp [newEdge,Swap.aNew,hw]⟩
    · have hn : newEdge u i = i := by simp [newEdge,Swap.aNew,hw]
      rw [hn]
      exact .inl ⟨hi.1,hw⟩

/-- Parameter false records the ordered pair in (7.1). Parameter true
    keeps the same changed graph with the orientation for reversing it. -/
noncomputable def carried (r : Bool) (u : Swap n) (i : Edge n) : Edge n :=
  if i ∈ u.W then (if r then (u.b i,i.2) else (i.2,u.b i)) else u.s i

noncomputable def move (r : Bool) (u : Swap n) : Swap n :=
  ⟨u.changed,u.o,u.l,fun j => if h : ∃ i ∈ u.B, newEdge u i = j then
    carried r u h.choose else j⟩

theorem printedMove (u : Swap n) : move false u = u.nextSwap := by rfl

theorem sameT (r : Bool) (hu : u.valid) : (move r u).T = u.T := sameBall hu _ le_rfl

theorem moveB (r : Bool) (hu : u.valid) : (move r u).B = newEdge u '' u.B := by
  rw [Swap.B,sameT r hu]
  exact boundaryImage hu

theorem moveData (r : Bool) (hu : u.valid) (hi : i ∈ u.B) :
    (move r u).s (newEdge u i) = carried r u i := by
  have hex : ∃ j ∈ u.B, newEdge u j = newEdge u i := ⟨i,hi,rfl⟩
  have he := newInjective hu hex.choose_spec.1 hi hex.choose_spec.2
  simp only [move,hex,dite_true,he]

theorem passiveIndex (hi : i ∉ u.W) : newEdge u i = i := by simp [newEdge,Swap.aNew,hi]

theorem activeIndex (hi : i ∈ u.W) : newEdge u i = (i.1,u.c i) := by
  simp [newEdge,Swap.aNew,hi]

theorem moveSupport (r : Bool) (hu : u.valid) (hi : i ∈ u.B) :
    (move r u).support (newEdge u i) = u.support i := by
  ext x
  simp only [Swap.support,Swap.b,Swap.c,moveData r hu hi,Set.mem_insert_iff,Set.mem_singleton_iff]
  by_cases hw : i ∈ u.W
  · rw [activeIndex hw]
    cases r <;> simp only [carried,hw,ite_true, Bool.false_eq_true,ite_false,Swap.b,Swap.c] <;> tauto
  · simp [passiveIndex hw,carried,hw]

theorem moveOutside (r : Bool) (hu : u.valid) (hi : i ∈ u.B) :
    (carried r u i).1 ∉ u.T ∧ (carried r u i).2 ∉ u.T ∧
      u.changed.Adj (carried r u i).1 (carried r u i).2 := by
  have hout : u.b i ∉ u.T ∧ u.c i ∉ u.T ∧ u.G.Adj (u.b i) (u.c i) := erase_iff.mp (hu.1 i hi)
  have ha := hi.2.2
  have h1 : i.2 ∈ u.support i := by simp [Swap.support]
  have h2 : u.b i ∈ u.support i := by simp [Swap.support]
  have h3 : u.c i ∈ u.support i := by simp [Swap.support]
  by_cases hw : i ∈ u.W
  · have hadj := (activeEdges hw h1 h2).mpr (Or.inr (Or.inl rfl))
    cases r
    · simpa only [carried,hw,ite_true,Bool.false_eq_true,ite_false] using
        And.intro ha (And.intro hout.1 hadj)
    · simpa only [carried,hw,ite_true] using And.intro hout.1 (And.intro ha hadj.symm)
  · simp only [carried,hw,ite_false]
    exact ⟨hout.1,hout.2.1,(passiveEdges hi hw h2 h3).mpr hout.2.2⟩

theorem validMove (r : Bool) (hu : u.valid) : (move r u).valid := by
  constructor
  · intro e he
    change e ∈ (move r u).B at he
    change (outside u.changed (move r u).T).Adj _ _
    rw [moveB r hu] at he
    obtain ⟨i,hi,rfl⟩ := he
    rw [sameT r hu,moveData r hu hi]
    exact erase_iff.mpr (moveOutside r hu hi)
  · intro e he
    change e ∉ (move r u).B at he
    rw [moveB r hu] at he
    have hn : ¬ ∃ i ∈ u.B, newEdge u i = e := he
    simp only [move,hn,dite_false]

theorem carriedEdges (r : Bool) (hu : u.valid) (hi : i ∈ u.W) (x y : Fin n) :
    pairBefore (move r u) (newEdge u i) x y ↔ pairAfter u i x y := by
  rw [pairBefore,moveData r hu hi.1,activeIndex hi]
  cases r <;> simp only [carried,hi,ite_true,Bool.false_eq_true,ite_false,pairAfter,pairEq]
  tauto

theorem transferJ (r : Bool) (hu : u.valid) (hi : i ∈ u.B) :
    (∀ j ∈ (move r u).B, j ≠ newEdge u i →
      ((move r u).support (newEdge u i) ∩ (move r u).support j).ncard ≤ 1) ↔
    (∀ j ∈ u.B, j ≠ i → (u.support i ∩ u.support j).ncard ≤ 1) := by
  rw [moveB r hu,moveSupport r hu hi]
  constructor
  · intro h j hj hne
    simpa only [moveSupport r hu hj] using
      h _ (Set.mem_image_of_mem (newEdge u) hj) (fun e => hne (newInjective hu hj hi e))
  · rintro h _ ⟨j,hj,rfl⟩ hne
    rw [moveSupport r hu hj]
    exact h j hj (fun e => hne (congrArg (newEdge u) e))

theorem activeMove (r : Bool) (hu : u.valid) (hi : i ∈ u.B) :
    newEdge u i ∈ (move r u).W ↔ i ∈ u.W := by
  have he : newEdge u i ∈ (move r u).B := by rw [moveB r hu]; exact Set.mem_image_of_mem _ hi
  by_cases hw : i ∈ u.W
  · refine iff_of_true ⟨he,?_,?_,(transferJ r hu hi).mpr hw.2.2.2⟩ hw
    · rw [moveSupport r hu hi,hw.2.1]
    · rw [moveSupport r hu hi]
      intro x hx y hy
      exact (activeEdges hw hx hy).trans (carriedEdges r hu hw x y).symm
  · refine ⟨fun h => ?_,fun h => (hw h).elim⟩
    refine ⟨hi,by rw [← moveSupport r hu hi]; exact h.2.1,?_,(transferJ r hu hi).mp h.2.2.2⟩
    intro x hx y hy
    have hm := h.2.2.1 x ((moveSupport r hu hi).symm ▸ hx) y
      ((moveSupport r hu hi).symm ▸ hy)
    rw [moveData r hu hi,passiveIndex hw] at hm
    exact (passiveEdges hi hw hx hy).symm.trans (by simpa only [move,carried,hw,ite_false] using hm)

theorem touchedMove (r : Bool) (hu : u.valid) :
    touched (move r u) x y ↔ touched u x y := by
  constructor
  · rintro ⟨j,hj,hx,hy⟩
    have hb := hj.1
    rw [moveB r hu] at hb
    obtain ⟨i,hi,rfl⟩ := hb
    rw [moveSupport r hu hi] at hx hy
    exact ⟨i,(activeMove r hu hi).mp hj,hx,hy⟩
  · rintro ⟨i,hi,hx,hy⟩
    refine ⟨newEdge u i,(activeMove r hu hi.1).mpr hi,?_⟩
    rw [moveSupport r hu hi.1]
    exact ⟨hx,hy⟩

theorem backPairs (hu : u.valid) (hi : i ∈ u.W) (x y : Fin n) :
    pairAfter (move true u) (newEdge u i) x y ↔ pairBefore u i x y := by
  rw [pairAfter,Swap.c,Swap.b,moveData true hu hi.1,activeIndex hi]
  simp only [carried,hi,ite_true,pairBefore,pairEq,Swap.b,Swap.c]
  tauto

theorem backGraph (hu : u.valid) : (move true u).changed = u.G := by
  ext x y
  by_cases ht : touched u x y
  · obtain ⟨i,hi,hx,hy⟩ := ht
    have hm := (activeMove true hu hi.1).mpr hi
    have h1 : x ∈ (move true u).support (newEdge u i) := by rw [moveSupport true hu hi.1];exact hx
    have h2 : y ∈ (move true u).support (newEdge u i) := by rw [moveSupport true hu hi.1];exact hy
    exact ((activeEdges hm h1 h2).trans (backPairs hu hi x y)).trans (hi.2.2.1 x hx y hy).symm
  · exact (unchanged (mt (touchedMove true hu).mp ht)).trans (unchanged ht)

theorem backIndex (hu : u.valid) (hi : i ∈ u.B) :
    newEdge (move true u) (newEdge u i) = i := by
  by_cases h : i ∈ u.W
  · rw [activeIndex ((activeMove true hu hi).mpr h),Swap.c,moveData true hu hi]
    simp [newEdge,carried,h]
  · rw [passiveIndex (mt (activeMove true hu hi).mp h),passiveIndex h]

theorem backData (hu : u.valid) (hi : i ∈ u.B) :
    (move true (move true u)).s i = u.s i := by
  have hb : newEdge u i ∈ (move true u).B := by
    rw [moveB true hu]
    exact Set.mem_image_of_mem _ hi
  have hmain := moveData true (validMove true hu) hb
  rw [backIndex hu hi] at hmain
  rw [hmain,carried,Swap.b,moveData true hu hi]
  by_cases h : i ∈ u.W
  · simp only [(activeMove true hu hi).mpr h,ite_true,carried,h]
    simp [Swap.b,newEdge,Swap.aNew,h,Swap.c]
  · simp [activeMove true hu hi,h,carried]

theorem swapsEqual (v : Swap n) (hg : u.G = v.G) (ho : u.o = v.o)
    (hl : u.l = v.l) (hs : u.s = v.s) : u = v := by
  cases u; cases v
  simp_all

theorem backTwice (hu : u.valid) : move true (move true u) = u := by
  refine swapsEqual _ (backGraph hu) rfl rfl ?_
  funext e
  by_cases h : e ∈ u.B
  · exact backData hu h
  · have hn : e ∉ (move true (move true u)).B := by
      rw [Swap.B,sameT true (validMove true hu),sameT true hu]
      change e ∉ boundaryE (move true u).changed u.T
      rw [backGraph hu]
      exact h
    exact ((validMove true (validMove true hu)).2 e hn).trans (hu.2 e h).symm

noncomputable def resetOrientation (u : Swap n) : Swap n :=
  ⟨u.G,u.o,u.l,fun i => if i ∈ u.W then (u.s i).swap else u.s i⟩

theorem correctedFromPrinted (hu : u.valid) : resetOrientation (move false u) = move true u := by
  refine swapsEqual _ rfl rfl rfl ?_
  funext j
  change (if j ∈ (move false u).W then ((move false u).s j).swap else (move false u).s j) =
    (move true u).s j
  by_cases h : j ∈ newEdge u '' u.B
  · obtain ⟨i,hi,rfl⟩ := h
    rw [moveData false hu hi,moveData true hu hi]
    by_cases hw : i ∈ u.W <;> simp [activeMove false hu hi,carried,hw]
  · have hn : j ∉ (move false u).B := by rw [moveB false hu]; exact h
    have ht : j ∉ (move true u).B := by rw [moveB true hu]; exact h
    have hw : j ∉ (move false u).W := fun e => hn e.1
    simp only [hw,ite_false,(validMove true hu).2 j ht,(validMove false hu).2 j hn]

theorem moveInjective (r : Bool) {v : Swap n} (hu : u.valid) (hv : v.valid)
    (he : move r u = move r v) : u = v := by
  have eq : move true u = move true v := by
    cases r
    · rw [← correctedFromPrinted hu,← correctedFromPrinted hv,he]
    · exact he
  rw [← backTwice hu,← backTwice hv,eq]

theorem fibreCard {A B : Type} [Fintype A] [Finite B] (s : Set A) (f : A → Set B)
    (disj : s.PairwiseDisjoint f) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s.toFinset, (f i).ncard := by
  rw [(Set.toFinite s).ncard_biUnion (fun i _ => Set.toFinite (f i)) disj,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite s)]
  congr 1
  ext i
  simp only [Set.mem_toFinset,Set.Finite.mem_toFinset]


def localNbr (u : Swap n) (H : Net n) (x : Fin n) (i : Edge n) : Set (Fin n) :=
  {y ∈ u.support i | H.Adj x y}

theorem pairOne (a b c d : Fin n) (hn : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (x : Fin n) (hx : x ∈ ({a,b,c,d} : Set (Fin n))) :
    ({y : Fin n | pairEdge (a,b) x y ∨ pairEdge (c,d) x y}).ncard = 1 := by
  rw [Set.ncard_eq_one]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · refine ⟨b,?_⟩; ext; simp only [Set.mem_ofPred_eq,pairEq,Set.mem_singleton_iff]; grind
  · refine ⟨a,?_⟩; ext; simp only [Set.mem_ofPred_eq,pairEq,Set.mem_singleton_iff]; grind
  · refine ⟨d,?_⟩; ext; simp only [Set.mem_ofPred_eq,pairEq,Set.mem_singleton_iff]; grind
  · refine ⟨c,?_⟩; ext; simp only [Set.mem_ofPred_eq,pairEq,Set.mem_singleton_iff]; grind

theorem oldOne (hi : i ∈ u.W) (hx : x ∈ u.support i) :
    (localNbr u u.G x i).ncard = 1 := by
  have he : localNbr u u.G x i = {y | pairBefore u i x y} := by
    ext y
    constructor
    · exact fun h => (hi.2.2.1 x hx y h.1).mp h.2
    · exact fun h => ⟨(supportedBefore h).2,(hi.2.2.1 x hx y (supportedBefore h).2).mpr h⟩
  rw [he]
  exact pairOne _ _ _ _ (quadDistinct hi) x hx

theorem newOne (hi : i ∈ u.W) (hx : x ∈ u.support i) :
    (localNbr u u.changed x i).ncard = 1 := by
  have he : localNbr u u.changed x i = {y | pairAfter u i x y} := by
    ext y
    constructor
    · exact fun h => (activeEdges hi hx h.1).mp h.2
    · exact fun h => ⟨(supportedAfter h).2,(activeEdges hi hx (supportedAfter h).2).mpr h⟩
  rw [he]
  have hn := quadDistinct hi
  simp only [Swap.support,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  exact pairOne i.1 (u.c i) i.2 (u.b i) (by grind) x
    (by simp only [Set.mem_insert_iff,Set.mem_singleton_iff];tauto)

def activeAt (u : Swap n) (x : Fin n) := {i ∈ u.W | x ∈ u.support i}

def spared (u : Swap n) (x : Fin n) := {y | u.G.Adj x y ∧ ¬ touched u x y}

theorem nbrSplit (u : Swap n) (H : Net n) (x : Fin n)
    (out : ∀ y, ¬ touched u x y → (H.Adj x y ↔ u.G.Adj x y))
    (inside : ∀ i ∈ u.W, x ∈ u.support i → (localNbr u H x i).ncard = 1) :
    deg H x = (spared u x).ncard + (activeAt u x).ncard := by
  let A := activeAt u x
  let f := localNbr u H x
  have eq : H.neighborSet x = spared u x ∪ ⋃ i ∈ A, f i := by
    ext y
    constructor
    · intro h
      by_cases t : touched u x y
      · obtain ⟨i,hi,hx,hy⟩ := t
        exact .inr (Set.mem_iUnion₂.mpr ⟨i,⟨hi,hx⟩,hy,h⟩)
      · exact .inl ⟨(out y t).mp h,t⟩
    · rintro (h|h)
      · exact (out y h.2).mpr h.1
      · obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp h
        exact hi.2
  have ds : Disjoint (spared u x) (⋃ i ∈ A, f i) := by
    apply Set.disjoint_left.mpr
    intro y hy hu
    obtain ⟨i,hi,hy'⟩ := Set.mem_iUnion₂.mp hu
    exact hy.2 ⟨i,hi.1,hi.2,hy'.1⟩
  have dd : A.PairwiseDisjoint f := by
    intro i hi j hj hn
    apply Set.disjoint_left.mpr
    intro y hy hy'
    exact hn (uniqueQuad hi.1 hj.1.1 hy.2.ne hi.2 hy.1 hj.2 hy'.1)
  rw [deg,eq,Set.ncard_union_eq ds, fibreCard A f dd]
  congr 1
  calc
    _ = ∑ _i ∈ A.toFinset, 1 := by
      apply Finset.sum_congr rfl
      intro i hi
      have h : i ∈ A := Set.mem_toFinset.mp hi
      exact inside i h.1 h.2
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,mul_one,← Set.ncard_eq_toFinset_card']

theorem changedRegular {d : ℕ} (hr : regular u.G d) : regular u.changed d := by
  intro x
  rw [nbrSplit u u.changed x (fun _ h => unchanged h) (fun _ h hx => newOne h hx),
    ← nbrSplit u u.G x (fun _ _ => Iff.rfl) (fun _ h hx => oldOne h hx)]
  exact hr x

/-- Count an edge family by its second endpoint. -/
theorem countColumns (E : Set (Edge n)) (U : Set (Fin n)) (h : ∀ e ∈ E, e.2 ∈ U) :
    E.ncard = ∑ i ∈ U.toFinset, ({x | (x,i) ∈ E} : Set (Fin n)).ncard := by
  let f := fun i => (fun x => (x,i)) '' {x : Fin n | (x,i) ∈ E}
  have he : E = ⋃ i ∈ U, f i := by
    ext e
    constructor
    · intro he
      exact Set.mem_iUnion₂.mpr ⟨e.2,h e he,e.1,he,rfl⟩
    · intro he
      obtain ⟨i,_,x,hx,rfl⟩ := Set.mem_iUnion₂.mp he
      exact hx
  have hd : U.PairwiseDisjoint f := by
    intro i _ j _ hn
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,ha⟩
    exact hn (Prod.mk.inj ha).2.symm
  calc
    _ = (⋃ i ∈ U, f i).ncard := congrArg Set.ncard he
    _ = _ := by
      rw [fibreCard U f hd]
      apply Finset.sum_congr rfl
      intro i _
      have hi : Function.Injective (fun x : Fin n => (x,i)) := fun _ _ h => (Prod.mk.inj h).1
      exact hi.injOn.ncard_image

theorem columnSum (U : Set (Fin n)) (d : ℕ) (f : Fin n → ℕ)
    (h : ∀ i ∈ U, f i = d) : (∑ i ∈ U.toFinset, f i) = U.ncard * d := by
  calc
    _ = ∑ _i ∈ U.toFinset, d :=
      Finset.sum_congr rfl (fun i hi => h i (Set.mem_toFinset.mp hi))
    _ = _ := by rw [Finset.sum_const,smul_eq_mul, ← Set.ncard_eq_toFinset_card']

theorem divideArcs {d : ℕ} {G : Net n} (hG : regular G d) (T : Set (Fin n)) :
    (arcs (outside G T)).ncard + (boundaryE G T).ncard = Tᶜ.ncard * d := by
  rw [countColumns (arcs (outside G T)) Tᶜ (fun _ he => (erase_iff.mp he).2.1),
    countColumns (boundaryE G T) Tᶜ (fun _ he => he.2.2), ← Finset.sum_add_distrib]
  apply columnSum
  intro i hn
  change i ∉ T at hn
  have h1 : {x | (x,i) ∈ arcs (outside G T)} = G.neighborSet i \ T := by
    ext x
    simp only [arcs, Set.mem_ofPred_eq,erase_iff,Set.mem_sdiff,SimpleGraph.mem_neighborSet,
      SimpleGraph.adj_comm (u := x) (v := i)]
    tauto
  have h2 : {x | (x,i) ∈ boundaryE G T} = G.neighborSet i ∩ T := by
    ext x
    simp only [boundaryE,Set.mem_ofPred_eq,Set.mem_inter_iff,SimpleGraph.mem_neighborSet,
      SimpleGraph.adj_comm (u := x) (v := i)]
    tauto
  rw [h1,h2,add_comm,Set.ncard_inter_add_ncard_sdiff_eq_ncard]
  exact hG i


noncomputable def drawEquiv (G : Net n) (o : Fin n) (l : ℕ) :
    (samples G o l) ≃ ((boundaryE G (ballV G o l)) → arcs (outside G (ballV G o l))) where
  toFun s := fun i => ⟨s.val i.val,s.property.1 i.val i.property⟩
  invFun f := ⟨fun i => if h : i ∈ boundaryE G (ballV G o l) then (f ⟨i,h⟩).val else i,
    fun i hi => by simp only [hi,dite_true]; exact (f ⟨i,hi⟩).property,
    fun i hi => by simp only [hi,dite_false]⟩
  left_inv s := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ boundaryE G (ballV G o l)
    · simp only [h,dite_true]
    · simp only [h,dite_false]
      exact (s.property.2 i h).symm
  right_inv f := by
    funext i
    apply Subtype.ext
    simp only [i.property,dite_true]

theorem countDraws (G : Net n) (o : Fin n) (l : ℕ) :
    (samples G o l).ncard =
      (arcs (outside G (ballV G o l))).ncard ^ (boundaryE G (ballV G o l)).ncard := by
  rw [← Nat.card_coe_set_eq,Nat.card_congr (drawEquiv G o l),Nat.card_fun,
    Nat.card_coe_set_eq,Nat.card_coe_set_eq]

noncomputable def fibreSize (u : Swap n) := (samples u.G u.o u.l).ncard

theorem sameFibre {d : ℕ} (r : Bool) (h : inSpace d u) :
    fibreSize (move r u) = fibreSize u := by
  have hB : (boundaryE u.changed u.T).ncard = u.B.ncard := by
    rw [boundaryImage h.2,(newInjective h.2).ncard_image]
  have h1 := divideArcs (changedRegular (u := u) h.1) u.T
  have h2 := divideArcs h.1 u.T
  rw [hB] at h1
  have hd : (arcs (outside u.changed u.T)).ncard = (arcs (outside u.G u.T)).ncard :=
    Nat.add_right_cancel (h1.trans h2.symm)
  rw [fibreSize,fibreSize,countDraws,countDraws]
  change (arcs (outside u.changed (move r u).T)).ncard ^
    (boundaryE u.changed (move r u).T).ncard = _
  rw [sameT r h.2,hB,hd]
  rfl

abbrev World (d : ℕ) (o : Fin n) (l : ℕ) :=
  Σ G : graphs n d, samples G.val o l

variable {d l : ℕ} {o : Fin n}

def unpack (v : World d o l) : Swap n := ⟨v.1.val,o,l,v.2.val⟩

theorem unpackInjective : Function.Injective (unpack (d := d) (o := o) (l := l)) := by
  rintro ⟨⟨G,hG⟩,⟨s,hs⟩⟩ ⟨⟨H,hH⟩,⟨t,ht⟩⟩ he
  have h1 : G = H := congrArg Swap.G he
  have h2 : s = t := congrArg Swap.s he
  subst H
  subst t
  rfl

theorem unpackValid (v : World d o l) : inSpace d (unpack v) := ⟨v.1.property,v.2.property⟩

noncomputable def worldMap (r : Bool) (v : World d o l) : World d o l :=
  ⟨⟨(move r (unpack v)).G,changedRegular (u := unpack v) (unpackValid v).1⟩,
    ⟨(move r (unpack v)).s,validMove r (unpackValid v).2⟩⟩

theorem unpackMap (r : Bool) (v : World d o l) :
    unpack (worldMap r v) = move r (unpack v) := rfl

noncomputable def worldPerm (r : Bool) (d : ℕ) (o : Fin n) (l : ℕ) :
    World d o l ≃ World d o l := by
  refine Equiv.ofBijective (worldMap r) (Function.Injective.bijective_of_finite ?_)
  intro a b hab
  apply unpackInjective
  apply moveInjective r (unpackValid a).2 (unpackValid b).2
  exact congrArg unpack hab

noncomputable def mass (u : Swap n) (P : Swap n → Prop) : ℝ :=
  (if P u then (1 : ℝ) else 0) / (fibreSize u : ℝ)

theorem countIndicators {S : Type} [Fintype S] (U : Set S) (P : S → Prop) :
    chance U P = ∑ s : U, (if P s.val then (1 : ℝ) else 0) / U.ncard := by
  rw [chance,← Finset.sum_div]
  congr 1
  have h : ({x ∈ U | P x}.ncard : ℝ) =
      ∑ x ∈ U.toFinset, if P x then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole,Set.ncard_eq_toFinset_card']
    congr 2
    ext
    simp only [Finset.mem_filter,Set.mem_toFinset,Set.mem_ofPred_eq]
  rw [h]
  exact (Finset.sum_set_coe (f := fun x => if P x then (1 : ℝ) else 0) U).symm

theorem jointExpansion (d : ℕ) (o : Fin n) (l : ℕ) (P : Swap n → Prop) :
    joint d o l P = (∑ v : World d o l, mass (unpack v) P) / (graphs n d).ncard := by
  rw [joint,Fintype.sum_sigma]
  congr 1
  rw [← Finset.sum_set_coe]
  apply Finset.sum_congr rfl
  intro G _
  exact countIndicators (samples G.val o l) (fun s => P ⟨G.val,o,l,s⟩)

theorem changeLaw (r : Bool) (d : ℕ) (o : Fin n) (l : ℕ) (P : Swap n → Prop) :
    joint d o l (fun u => P (move r u)) = joint d o l P := by
  rw [jointExpansion,jointExpansion]
  congr 1
  refine Fintype.sum_equiv (worldPerm r d o l) _ _ (fun v => ?_)
  change mass (unpack v) (fun u => P (move r u)) = mass (unpack (worldMap r v)) P
  rw [unpackMap, mass, mass, sameFibre r (unpackValid v)]

/-- A finite uniform distribution gives probability one or zero
    to a constant predicate, including for a dependent fibre. -/
theorem constFibre {S : Type} [Finite S] (T : Set S) (hT : T.Nonempty) (p : Prop)
    [Decidable p] :
    (({x ∈ T | p}.ncard : ℝ) / T.ncard) = if p then 1 else 0 := by
  by_cases hp : p
  · have hc : 0 < T.ncard := (Set.ncard_pos (Set.toFinite T)).mpr hT
    rw [show {x ∈ T | p} = T by ext; simp [hp]]
    simp only [hp, ite_true]
    exact div_self (by positivity)
  · simp [hp]

theorem indicatorCount {S : Type} [Fintype S] (U A : Set S) :
    (∑ x ∈ U.toFinset, if x ∈ A then (1 : ℝ) else 0) = ({x ∈ U | x ∈ A}.ncard : ℝ) := by
  rw [Finset.sum_boole,Set.ncard_eq_toFinset_card']
  congr 2
  ext
  simp only [Finset.mem_filter, Set.mem_toFinset, Set.mem_ofPred_eq]

theorem normalisedFibreMean (n d : ℕ) (o : Fin n) (l : ℕ)
    (hexp : experiment d o l) (A : Set (Net n)) :
    (∑ G ∈ (graphs n d).toFinset, chance (samples G o l) (fun _ => G ∈ A)) =
    (({G ∈ graphs n d | G ∈ A}.ncard) : ℝ) := by
  rw [← indicatorCount]
  apply Finset.sum_congr rfl
  intro G hG
  exact constFibre _ (hexp.2 G (Set.mem_toFinset.mp hG)) _



theorem projectLaw (hh : experiment d o l) (A : Set (Net n)) :
    joint d o l (fun u => u.G ∈ A) = chance (graphs n d) (· ∈ A) := by
  unfold joint chance
  exact congrArg (· / ((graphs n d).ncard : ℝ)) (normalisedFibreMean n d o l hh A)

theorem changedLaw (hh : experiment d o l) (A : Set (Net n)) :
    joint d o l (fun u => u.changed ∈ A) = chance (graphs n d) (· ∈ A) :=
  (changeLaw true d o l (fun u => u.G ∈ A)).trans (projectLaw hh A)

theorem massNonnegative (u : Swap n) (P : Swap n → Prop) : 0 ≤ mass u P := by
  unfold mass
  split <;> positivity

theorem tripleBound (d : ℕ) (o : Fin n) (l : ℕ) (S A B C : Swap n → Prop)
    (cover : ∀ u, inSpace d u → S u → A u ∨ B u ∨ C u) :
    joint d o l S ≤ joint d o l A + joint d o l B + joint d o l C := by
  simp only [jointExpansion,← add_div,← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro v _
  have ha := massNonnegative (unpack v) A
  have hb := massNonnegative (unpack v) B
  have hc := massNonnegative (unpack v) C
  by_cases h : S (unpack v)
  · rcases cover _ (unpackValid v) h with h1|h2|h3
    · have eq : mass (unpack v) S = mass (unpack v) A := by simp [mass,h,h1]
      linarith
    · have eq : mass (unpack v) S = mass (unpack v) B := by simp [mass,h,h2]
      linarith
    · have eq : mass (unpack v) S = mass (unpack v) C := by simp [mass,h,h3]
      linarith
  · have eq : mass (unpack v) S = 0 := by simp [mass,h]
    linarith

theorem gatedBound (hh : experiment d o l) (A B : Set (Net n)) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ G ∈ A, switchedChance G o l B ≤ q) :
    joint d o l (fun u => u.G ∈ A ∧ u.changed ∈ B) ≤ q := by
  have hg : 0 < (graphs n d).ncard := (Set.ncard_pos (by toFinite_tac)).mpr hh.1
  unfold joint
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (graphs n d).ncard)).mpr
  refine le_trans (b := ∑ _G ∈ (graphs n d).toFinset, q) ?_ ?_
  · apply Finset.sum_le_sum
    intro G _
    by_cases ha : G ∈ A
    · simp only [ha,true_and]
      exact h G ha
    · simp [ha,chance,hq]
  · rw [Finset.sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card',mul_comm]

theorem gatedReverse (hh : experiment d o l) (A B : Set (Net n)) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ G ∈ A, switchedChance G o l B ≤ q) :
    joint d o l (fun u => u.changed ∈ A ∧ u.G ∈ B) ≤ q := by
  apply le_trans _ (gatedBound hh A B hq h)
  rw [← changeLaw true d o l (fun u => u.G ∈ A ∧ u.changed ∈ B)]
  rw [jointExpansion,jointExpansion]
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  have hb := backGraph (unpackValid v).2
  have h1 : (move true (unpack v)).G = (unpack v).changed := rfl
  simp only [mass,h1,hb]
  by_cases hc : (unpack v).changed ∈ A ∧ (unpack v).G ∈ B <;> simp only [hc,ite_false]

theorem transferProbability (hh : experiment d o l) (A B C D : Set (Net n))
    (hAB : A ⊆ B) (hBC : B ⊆ C) (q₀ q₁ q₂ : ℝ) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (h₀ : chance (graphs n d) (· ∉ C) ≤ q₀)
    (h₁ : ∀ G ∈ A, switchedChance G o l (C \ B) ≤ q₁)
    (h₂ : ∀ G ∈ B, switchedChance G o l (C \ D) ≤ q₂) :
    chance (graphs n d) (· ∈ A \ (A ∩ D)) ≤ q₀ + q₁ + q₂ := by
  rw [← changedLaw hh]
  have hzero : joint d o l (fun u => u.G ∈ Cᶜ) ≤ q₀ := (projectLaw hh Cᶜ).trans_le h₀
  apply le_trans _ (add_le_add (add_le_add hzero (gatedReverse hh A _ hq₁ h₁))
    (gatedBound hh B _ hq₂ h₂))
  apply tripleBound
  intro u _ he
  by_cases hc : u.G ∈ C
  · by_cases hb : u.G ∈ B
    · exact .inr (.inr ⟨hb,hBC (hAB he.1),fun t => he.2 ⟨he.1,t⟩⟩)
    · exact .inr (.inl ⟨he.1,hc,hb⟩)
  · exact .inl hc

/-- Proposition 7.4. The map with the printed orientation is a permutation.
    Reversing a chosen edge permits recovery of the input and preserves its weight. -/
-- [REPAIR] GUARD: The graph set and its sampling fibres are nonempty, as required to define the uniform probability laws at lines 2583-2596.
-- [REPAIR] GENERALIZATION: The centre may be any vertex and the radius any with a defined experiment. This includes centre 1 and the radii of Section 3.1.
-- [REPAIR] GENERALIZATION: The proof covers all feasible N,d. It does not require the lower bound on degree d, the excess bound ω ≥ 8, or sufficiently large N from lines 1355-1363. Regularity implies Nd is even.
theorem prove_claim_17 : Audit.A7273.claim_17 := by
  intro N d o l hh
  refine ⟨fun A => ?_, fun B => changedLaw hh B⟩
  simpa only [printedMove] using changeLaw false d o l (fun u => u ∈ A)

/-- Proposition 7.5. Decompose the bad event into three pieces and reverse the
    crossing from the complement of the intermediate event. -/
-- [REPAIR] GUARD: The uniform laws require nonempty spaces. The q parameters are nonnegative probability bounds, including for empty conditioning events (TeX lines 2731-2750).
-- [REPAIR] GENERALIZATION: Any choice of centre and radius defining these laws is covered, including the centre and radii of Section 3.1.
theorem prove_claim_18 : Audit.A7273.claim_18 := by
  intro N d o l hh A B C D hab hbc _ _ q₀ q₁ q₂ _ hq₁ hq₂ h₀ h₁ h₂
  exact transferProbability hh A B C D hab hbc q₀ q₁ q₂ hq₁ hq₂ h₀ h₁ h₂

end Sub.S11214
