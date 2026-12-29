import Mathlib
import Audit.A8986

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10868

open scoped Classical
open Audit.A8986

abbrev Net (n : ℕ) := SimpleGraph (Fin n)
abbrev Edge (n : ℕ) := Fin n × Fin n
def keep {V : Type} (G : SimpleGraph V) (U : Set V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => x ∈ U ∧ y ∈ U ∧ G.Adj x y
def outside {V : Type} (G : SimpleGraph V) (T : Set V) := keep G Tᶜ
def ballG {V : Type} (G : SimpleGraph V) (x : V) (r : ℕ) := keep G (ballV G x r)
def eraseInside {V : Type} (G : SimpleGraph V) (T : Set V) : SimpleGraph V :=
  SimpleGraph.fromRel fun i j => G.Adj i j ∧ ¬ (i ∈ T ∧ j ∈ T)
def withinRadius {V : Type} (G : SimpleGraph V) (x y : V) (r : ℕ) : Prop :=
  G.edist x y ≤ r
def annulusGroups {n : ℕ} (G : Net n) (o : Fin n) (R l : ℕ) :
    Set (Set (Fin n × Fin n)) :=
  let T := ballV G o l
  let B := boundaryE G T
  let D := outside (ballG G o R) T
  (fun e : Fin n × Fin n => {f ∈ B | D.Reachable e.2 f.2}) '' B

open SimpleGraph

variable {V : Type} {G H : SimpleGraph V} {w : ℕ}

theorem keep_iff {T : Set V} {x y : V} :
    (keep G T).Adj x y ↔ x ∈ T ∧ y ∈ T ∧ G.Adj x y := by
  rw [keep, SimpleGraph.fromRel_adj]
  exact ⟨fun h => h.2.elim id (fun e => ⟨e.2.1,e.1,e.2.2.symm⟩),
    fun h => ⟨h.2.2.ne, Or.inl h⟩⟩

theorem erase_iff {T : Set V} {x y : V} :
    (outside G T).Adj x y ↔ x ∉ T ∧ y ∉ T ∧ G.Adj x y := keep_iff

theorem sameConnected (le : H ≤ G)
    (sim : ∀ x y, G.Adj x y → H.Reachable x y) : H.Reachable = G.Reachable := by
  funext x y
  apply propext
  constructor
  · exact fun h => h.mono le
  · rintro ⟨p⟩
    induction p with
    | nil => exact .rfl
    | cons h _ ih => exact (sim _ _ h).trans ih

/-- The loss in edge count at unchanged connectivity is bounded by the
    excess. Compare two spanning forests with the same partition. -/
theorem preservedLoss [Finite V] (hf : fewCycles G w) (le : H ≤ G)
    (he : H.Reachable = G.Reachable) : (G.edgeSet \ H.edgeSet).ncard ≤ w := by
  obtain ⟨F,hFG,hF,_,hc⟩ := hf
  obtain ⟨F',hFF,hFG',hF',hRG⟩ :=
    SimpleGraph.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic hFG hF
  obtain ⟨T,hT,hA,hRT⟩ := H.exists_isAcyclic_reachable_eq_le
  have hsame : F'.ConnectedComponent = T.ConnectedComponent := by
    unfold SimpleGraph.ConnectedComponent
    rw [hRG,hRT,he]
  have hf' := hF'.ncard_edgeSet_add_card_connectedComponent
  rw [hsame] at hf'
  have ht' := hA.ncard_edgeSet_add_card_connectedComponent
  have hcard : F.edgeSet.ncard ≤ F'.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hFF)
  have hcard' : T.edgeSet.ncard ≤ H.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hT)
  rw [Set.ncard_sdiff (SimpleGraph.edgeSet_mono le)]
  rw [Set.ncard_sdiff (SimpleGraph.edgeSet_mono hFG)] at hc
  omega

def sn (e : V × V) := s(e.1,e.2)

theorem crossingInjective {T : Set V} {E : Set (V × V)}
    (cross : ∀ e ∈ E, e.1 ∈ T ∧ e.2 ∉ T) : Set.InjOn sn E := by
  intro a ha b hb he
  rcases Sym2.eq_iff.mp he with h|h
  · exact Prod.ext h.1 h.2
  · exact ((cross b hb).2 (h.1 ▸ (cross a ha).1)).elim

/-- Remove all but one edge of each label. Paths along either bank
    followed by a representative edge replace every removed crossing. -/
theorem crossCount [Finite V] {T : Set V} {E : Set (V × V)} {A : Type}
    (hf : fewCycles G w) (c : V × V → A)
    (cross : ∀ e ∈ E, e.1 ∈ T ∧ e.2 ∉ T ∧ G.Adj e.1 e.2)
    (agree : ∀ e ∈ E, ∀ f ∈ E, c e = c f →
      (keep G T).Reachable e.1 f.1 ∧ (outside G T).Reachable e.2 f.2) :
    E.ncard ≤ w + (c '' E).ncard := by
  have sur : Set.SurjOn c E (c '' E) := Set.Subset.refl _
  obtain ⟨L,hL,hi,hc⟩ := sur.exists_subset_injOn_image_eq
  let S := E \ L
  let H := G.deleteEdges (sn '' S)
  have hsn : Set.InjOn sn E := crossingInjective
    (T := T) (fun e h => ⟨(cross e h).1,(cross e h).2.1⟩)
  have left : keep G T ≤ H := by
    intro x y h
    obtain ⟨hx,hy,hxy⟩ := keep_iff.mp h
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxy, ?_⟩
    rintro ⟨e,he,hee⟩
    have hm := (cross e he.1).2.1
    rcases Sym2.eq_iff.mp hee with a | a
    · exact hm (a.2.symm ▸ hy)
    · exact hm (a.2.symm ▸ hx)
  have right : outside G T ≤ H := by
    intro x y h
    obtain ⟨hx,hy,hxy⟩ := erase_iff.mp h
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxy, ?_⟩
    rintro ⟨e,he,hee⟩
    have hm := (cross e he.1).1
    rcases Sym2.eq_iff.mp hee with a | a
    · exact hx (a.1 ▸ hm)
    · exact hy (a.1 ▸ hm)
  have alternate : ∀ e ∈ E, H.Reachable e.1 e.2 := by
    intro e he
    have hh : c e ∈ c '' L := hc.symm ▸ Set.mem_image_of_mem c he
    obtain ⟨f,hf',hfe⟩ := hh
    obtain ⟨hleft,hright⟩ := agree e he f (hL hf') hfe.symm
    have edge : H.Adj f.1 f.2 := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨(cross f (hL hf')).2.2, ?_⟩
      rintro ⟨g,hg,hg'⟩
      have hgF : g = f := hsn hg.1 (hL hf') hg'
      exact hg.2 (hgF.symm ▸ hf')
    exact (hleft.mono left).trans (edge.reachable.trans (hright.mono right).symm)
  have sub : H ≤ G := SimpleGraph.deleteEdges_le _
  have same : H.Reachable = G.Reachable := by
    apply sameConnected sub
    intro x y h
    by_cases hdel : s(x,y) ∈ sn '' S
    · obtain ⟨e,he,hee⟩ := hdel
      have path := alternate e he.1
      rcases Sym2.eq_iff.mp hee with ⟨a,b⟩|⟨a,b⟩
      · rwa [← a,← b]
      · rw [← b,← a]
        exact path.symm
    · exact (show H.Adj x y from SimpleGraph.deleteEdges_adj.mpr ⟨h,hdel⟩).reachable
  have loss := preservedLoss hf sub same
  have hcard : S.ncard ≤ (G.edgeSet \ H.edgeSet).ncard := by
    refine Set.ncard_le_ncard_of_injOn sn (fun e he => ?_) (hsn.mono Set.sdiff_subset)
    exact ⟨(cross e he.1).2.2, fun h => (SimpleGraph.deleteEdges_adj.mp h).2
      (Set.mem_image_of_mem sn he)⟩
  rw [← hc,hi.ncard_image,← Set.ncard_sdiff_add_ncard_of_subset hL]
  exact Nat.add_le_add_right (hcard.trans loss) _

variable {R k l : ℕ} {o x y : V}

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

theorem confinedWalk {D : SimpleGraph V} (p : H.Walk x y) (h : H ≤ G)
    (hx : x ∈ ballV G o k) (hlen : k+p.length ≤ R)
    (hm : ∀ a b, H.Adj a b → a ∈ ballV G o R → b ∈ ballV G o R → D.Adj a b) :
    D.Reachable x y := by
  induction p generalizing k with
  | nil => exact .rfl
  | cons e p ih =>
    rw [SimpleGraph.Walk.length_cons] at hlen
    have ht := ballGrow hx (h e)
    exact (hm _ _ e (smallBall (by omega) hx) (smallBall (by omega) ht)).reachable.trans
      (ih ht (by omega))

theorem confined {D : SimpleGraph V} (h : H ≤ G) (hx : x ∈ ballV G o k)
    (hl : H.edist x y ≤ l) (hle : k+l ≤ R)
    (hm : ∀ a b, H.Adj a b → a ∈ ballV G o R → b ∈ ballV G o R → D.Adj a b) :
    D.Reachable x y := by
  have ht : H.edist x y ≠ ⊤ := by
    intro he
    rw [he] at hl
    simp at hl
  obtain ⟨p,hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top ht
  have hlen : p.length ≤ l := by exact_mod_cast (hp.trans_le hl)
  exact confinedWalk p h hx (by omega : k+p.length ≤ R) hm

theorem centreReach (hx : x ∈ ballV G o R) (hx' : x ∈ ballV G o l) :
    (keep (ballG G o R) (ballV G o l)).Reachable o x := by
  have hb : o ∈ ballV G o 0 := by simp [ballV]
  have hm : G.edist o x ≤ ↑(min R l) := by
    rcases le_total R l with h | h
    · rw [min_eq_left h]; exact hx
    · rw [min_eq_right h]; exact hx'
  apply confined le_rfl hb hm (by simp : 0 + min R l ≤ min R l)
  intro a b hab ha hb'
  exact keep_iff.mpr ⟨smallBall (min_le_right _ _) ha,smallBall (min_le_right _ _) hb',
    keep_iff.mpr ⟨smallBall (min_le_left _ _) ha,smallBall (min_le_left _ _) hb',hab⟩⟩

theorem annulusPath {T : Set V} (hx : x ∈ ballV G o k)
    (hxy : (outside G T).edist x y ≤ l) (hlen : k+l ≤ R) :
    (outside (ballG G o R) T).Reachable x y := by
  have h : outside G T ≤ G := fun _ _ e => (erase_iff.mp e).2.2
  apply confined h hx hxy hlen
  intro a b e ha hb
  obtain ⟨a',b',e'⟩ := erase_iff.mp e
  exact erase_iff.mpr ⟨a',b',keep_iff.mpr ⟨ha,hb,e'⟩⟩

theorem fibreCard {A B : Type} [Fintype A] [Finite B] (s : Set A) (f : A → Set B)
    (disj : s.PairwiseDisjoint f) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s.toFinset, (f i).ncard := by
  rw [(Set.toFinite s).ncard_biUnion (fun i _ => Set.toFinite (f i)) disj,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite s)]
  congr 1
  ext i
  simp only [Set.mem_toFinset,Set.Finite.mem_toFinset]

variable {n : ℕ}

def boundaryClass (G : Net n) (o : Fin n) (R l : ℕ) (e : Edge n) : Set (Edge n) :=
  {f ∈ boundaryE G (ballV G o l) |
    (outside (ballG G o R) (ballV G o l)).Reachable e.2 f.2}

theorem boundarySelf {G : Net n} {o : Fin n} {e : Edge n}
    (h : e ∈ boundaryE G (ballV G o l)) :
    e ∈ boundaryClass G o R l e := ⟨h,.rfl⟩

theorem sameClass {G : Net n} {o : Fin n} {e f : Edge n}
    (h : (outside (ballG G o R) (ballV G o l)).Reachable e.2 f.2) :
    boundaryClass G o R l e = boundaryClass G o R l f := by
  ext j
  exact ⟨fun a => ⟨a.1,h.symm.trans a.2⟩,fun a => ⟨a.1,h.trans a.2⟩⟩

theorem boundaryCount {G : Net n} {o : Fin n} (hf : fewCycles (ballG G o R) w)
    (hr : l < R) (E : Set (Edge n)) (he : E ⊆ boundaryE G (ballV G o l)) :
    E.ncard ≤ w + (boundaryClass G o R l '' E).ncard := by
  apply crossCount (T := ballV G o l) hf
  · intro e h
    obtain ⟨ha,h1,h2⟩ := he h
    exact ⟨h1,h2,keep_iff.mpr ⟨smallBall hr.le h1,smallBall hr (ballGrow h1 ha),ha⟩⟩
  · intro e h f h' hc
    have a := (he h).2.1
    have b := (he h').2.1
    have hfe : f ∈ boundaryClass G o R l e := hc.symm ▸ boundarySelf (he h')
    exact ⟨(centreReach (smallBall hr.le a) a).symm.trans
      (centreReach (smallBall hr.le b) b), hfe.2⟩

theorem groupSize {G : Net n} {o : Fin n} (hf : fewCycles (ballG G o R) w)
    (hr : l < R) (S : Set (Edge n)) (hs : S ∈ annulusGroups G o R l) :
    S.ncard ≤ w+1 := by
  change S ∈ boundaryClass G o R l '' boundaryE G (ballV G o l) at hs
  obtain ⟨e,_,rfl⟩ := hs
  refine (boundaryCount hf hr (boundaryClass G o R l e) (fun i hi => hi.1)).trans (Nat.add_le_add_left ?_ _)
  apply (Set.ncard_le_one (by toFinite_tac)).mpr
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  exact sameClass (hi.2.symm.trans hj.2)

def bigGroups (G : Net n) (o : Fin n) (R l : ℕ) : Set (Set (Edge n)) :=
  {S ∈ annulusGroups G o R l | 1 < S.ncard}

theorem disjointGroups (G : Net n) (o : Fin n) (R l : ℕ) :
    (bigGroups G o R l).PairwiseDisjoint (fun S => S) := by
  intro A ha B hb hne
  obtain ⟨a,_,rfl⟩ : ∃ a ∈ boundaryE G (ballV G o l), boundaryClass G o R l a = A := ha.1
  obtain ⟨b,_,rfl⟩ : ∃ b ∈ boundaryE G (ballV G o l), boundaryClass G o R l b = B := hb.1
  apply Set.disjoint_left.mpr
  intro f hf hg
  exact hne (sameClass (hf.2.trans hg.2.symm))

theorem manyInBig (G : Net n) (o : Fin n) (R l : ℕ) :
    2 * (bigGroups G o R l).ncard ≤ (⋃₀ bigGroups G o R l).ncard := by
  let X := bigGroups G o R l
  change 2 * X.ncard ≤ (⋃₀ X).ncard
  have hu : ⋃₀ X = ⋃ A ∈ X, A := by ext; simp
  rw [hu, fibreCard X (fun A => A) (disjointGroups G o R l),Set.ncard_eq_toFinset_card']
  calc
    _ = ∑ _A ∈ X.toFinset, 2 := by rw [Finset.sum_const, smul_eq_mul,mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro A ha
      exact (show A ∈ X from Set.mem_toFinset.mp ha).2

theorem boundedBig {G : Net n} {o : Fin n} (hf : fewCycles (ballG G o R) w)
    (hr : l < R) :
    (bigGroups G o R l).ncard ≤ w ∧ (⋃₀ bigGroups G o R l).ncard ≤ 2*w := by
  let X := bigGroups G o R l
  have called : ∀ e ∈ ⋃₀ X, e ∈ boundaryE G (ballV G o l) ∧ boundaryClass G o R l e ∈ X := by
    intro e he
    obtain ⟨A,hA,hea⟩ := Set.mem_sUnion.mp he
    obtain ⟨a,_,rfl⟩ : ∃ a ∈ boundaryE G (ballV G o l), boundaryClass G o R l a = A := hA.1
    exact ⟨hea.1, (sameClass hea.2) ▸ hA⟩
  have hi : boundaryClass G o R l '' (⋃₀ X) ⊆ X := by
    rintro _ ⟨e,h,rfl⟩
    exact (called e h).2
  have hle : (⋃₀ X).ncard ≤ w + X.ncard :=
    (boundaryCount hf hr (⋃₀ X) (fun i hi => (called i hi).1)).trans
      (Nat.add_le_add_left (Set.ncard_le_ncard hi) _)
  have hm : 2 * X.ncard ≤ (⋃₀ X).ncard := manyInBig G o R l
  change X.ncard ≤ w ∧ (⋃₀ X).ncard ≤ 2*w
  omega

theorem nearThroughAnnulus {G : Net n} {o x : Fin n} {e : Edge n}
    (he : e ∈ boundaryE G (ballV G o l))
    (hx : withinRadius (outside G (ballV G o l)) x e.2 (R/2)) (hr : l+1+R/2 ≤ R) :
    (outside (ballG G o R) (ballV G o l)).Reachable e.2 x := by
  apply annulusPath (ballGrow he.2.1 he.1) _ hr
  rw [SimpleGraph.edist_comm]
  exact hx

theorem closeGroup {G : Net n} {o : Fin n}
    (hf : fewCycles (ballG G o R) w) (hr : l+1+R/2 ≤ R) :
    ({e ∈ boundaryE G (ballV G o l) | ∃ f ∈ boundaryE G (ballV G o l),
      f ≠ e ∧ withinRadius (outside G (ballV G o l)) e.2 f.2 (R/2)}).ncard ≤ 2*w := by
  apply le_trans _ (boundedBig hf (show l < R by omega)).2
  refine Set.ncard_le_ncard ?_
  intro e h
  obtain ⟨he,f,hf',hne,hcl⟩ := h
  have hm := boundarySelf (R := R) he
  refine Set.mem_sUnion.mpr ⟨boundaryClass G o R l e,⟨⟨e,he,rfl⟩,?_⟩,hm⟩
  apply (Set.one_lt_ncard (by toFinite_tac)).mpr
  exact ⟨f,⟨hf',(nearThroughAnnulus hf' hcl hr).symm⟩,e,hm,hne⟩

theorem closeToPoint {G : Net n} {o : Fin n}
    (hf : fewCycles (ballG G o R) w) (hr : l+1+R/2 ≤ R) (x : Fin n) :
    ({e ∈ boundaryE G (ballV G o l) |
      withinRadius (outside G (ballV G o l)) x e.2 (R/2)}).ncard ≤ w+1 := by
  let A := {e ∈ boundaryE G (ballV G o l) |
    withinRadius (outside G (ballV G o l)) x e.2 (R/2)}
  rcases A.eq_empty_or_nonempty with h|⟨e,he⟩
  · change A.ncard ≤ w+1
    simp [h]
  refine le_trans ?_ (groupSize hf (show l < R by omega) (boundaryClass G o R l e)
    ⟨e,he.1,rfl⟩)
  refine Set.ncard_le_ncard ?_
  intro f hf'
  exact ⟨hf'.1,(nearThroughAnnulus he.1 he.2 hr).trans
    (nearThroughAnnulus hf'.1 hf'.2 hr).symm⟩

theorem predecessorLayer {v : V} (hv : v ∈ layer G o (l+1)) :
    ∃ x : V, (x,v) ∈ boundaryE G (ballV G o l) := by
  change G.edist o v = ↑(l+1) at hv
  obtain ⟨p,hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe
    ((SimpleGraph.edist_comm (G := G) (u := v) (v := o)).trans hv)
  cases p with
  | nil => simp at hp
  | @cons _ a _ h q =>
    refine ⟨a,h.symm,?_,?_⟩
    · change G.edist o a ≤ ↑l
      rw [SimpleGraph.edist_comm, ← show q.length = l by simpa using hp]
      exact q.edist_le
    · change ¬ G.edist o v ≤ ↑l
      rw [hv]
      exact not_le_of_gt (by exact_mod_cast Nat.lt_succ_self l)

theorem inducedErasure (G : SimpleGraph V) (o : V) (l : ℕ) :
    eraseInside G (ballV G o (l+1)) ≤ outside G (ballV G o l) := by
  intro x y h
  rw [eraseInside,SimpleGraph.fromRel_adj] at h
  have hb : G.Adj x y ∧ ¬ (x ∈ ballV G o (l+1) ∧ y ∈ ballV G o (l+1)) :=
    h.2.elim id (fun a => ⟨a.1.symm,fun b => a.2 b.symm⟩)
  refine erase_iff.mpr ⟨fun hx => ?_, fun hy => ?_,hb.1⟩
  · exact hb.2 ⟨smallBall (Nat.le_succ _) hx,ballGrow hx hb.1⟩
  · exact hb.2 ⟨ballGrow hy hb.1.symm,smallBall (Nat.le_succ _) hy⟩

theorem closeToLayer {G : Net n} {o : Fin n}
    (hf : fewCycles (ballG G o R) w) (hr : l+1+R/2 ≤ R) (x : Fin n) :
    ({v ∈ layer G o l | withinRadius (eraseInside G (ballV G o l)) x v (R/2)}).ncard ≤ w+1 := by
  cases l with
  | zero =>
    apply le_trans _ (show 1 ≤ w+1 by omega)
    apply (Set.ncard_le_one (by toFinite_tac)).mpr
    intro a ha b hb
    have ha' : G.edist o a = 0 := by simpa [layer,eq_comm] using ha.1
    have hb' : G.edist o b = 0 := by simpa [layer,eq_comm] using hb.1
    exact (SimpleGraph.edist_eq_zero_iff.mp ha').symm.trans
      (SimpleGraph.edist_eq_zero_iff.mp hb')
  | succ l =>
    let E := {e ∈ boundaryE G (ballV G o l) |
      withinRadius (outside G (ballV G o l)) x e.2 (R/2)}
    refine le_trans (b := (Prod.snd '' E).ncard) ?_
      ((Set.ncard_image_le (s := E) (f := Prod.snd) (by toFinite_tac)).trans (closeToPoint (l := l) hf (by omega) x))
    refine Set.ncard_le_ncard ?_
    intro y hy
    obtain ⟨a,ha⟩ := predecessorLayer hy.1
    exact ⟨(a,y),⟨ha,le_trans (SimpleGraph.edist_anti (inducedErasure G o l)) hy.2⟩, rfl⟩

theorem halfDistance (G : SimpleGraph V) (x y : V) (R : ℕ) :
    closeBy G x y R ↔ withinRadius G x y (R/2) := by
  unfold closeBy withinRadius
  by_cases h : G.Reachable x y
  · rw [← h.coe_dist_eq_edist]
    have he : (2 : ℕ∞) * ↑(G.dist x y) = ↑(2 * G.dist x y) := by simp
    rw [he,ENat.coe_le_coe,ENat.coe_le_coe]
    omega
  · rw [SimpleGraph.edist_eq_top_of_not_reachable h]
    simp

/-- Proposition 4.3. The displayed finite bounds follow for every 2l < R.
    Each boundary edge retains its own index, even at shared endpoints. -/
-- [REPAIR] GENERALIZATION: The frozen finite bound 0 < l and 2*l < R holds eventually for the paper radii with l=o(R) and avoids imposing the full global degree and size bounds.
-- [REPAIR] GENERALIZATION: Every natural excess bound w is allowed, including w < 8. This drops the article’s standing ω ≥ 8 at line 1356. The centre is arbitrary by relabelling.
theorem prove_claim_1 : Audit.A8986.claim_1 := by
  intro N d w R l G o _ hR _ hf
  have h : fewCycles (ballG G o R) w := hf
  have hl : l+1+R/2 ≤ R := by omega
  simp only [halfDistance]
  exact ⟨closeGroup h hl,fun x _ => closeToPoint h hl x,fun x _ => closeToLayer h hl x⟩

end Sub.S10868
