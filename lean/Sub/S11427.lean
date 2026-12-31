import Mathlib
import Audit.A11319
import Audit.A11319s33

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11427

open scoped Classical
open Audit.A11319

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

theorem unionBoundNat {A B : Type} [Finite A] [Finite B]
    (S : Set A) (f : A → Set B) (m : ℕ) (h : ∀ a ∈ S, (f a).ncard ≤ m) :
    (⋃ i ∈ S, f i).ncard ≤ S.ncard * m := by
  have hf := Set.toFinite S
  have hs := hf.ncard_biUnion_le f
  rw [finsum_mem_eq_finite_toFinset_sum _ hf] at hs
  refine hs.trans ?_
  rw [Set.ncard_eq_toFinset_card _ hf, ← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ (fun a ha => h a (hf.mem_toFinset.mp ha))

theorem atLeastThree {p : Params} (hp : p.ok) : 3 ≤ p.d := by
  have hw : (8 : ℝ) ≤ p.w := by exact_mod_cast hp.2.2.1
  have ht : (1 : ℝ) ≤ 2 ^ (2*p.w+45) := one_le_pow₀ (by norm_num)
  have h := hp.2.2.2
  by_contra! hsmall
  have hd : (p.d : ℝ) ≤ 2 := by exact_mod_cast (show p.d ≤ 2 by omega)
  have hscale : scale p.d ≤ 1 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
  nlinarith

variable {a b d n : ℕ}

theorem layerBall (hx : x ∈ layer G o a) : x ∈ ballV G o a :=
  (show G.edist o x = a from hx).le

theorem layerInBall (hx : x ∈ layer G o a) (hb : x ∈ ballV G o b) : a ≤ b := by
  exact_mod_cast ((show G.edist o x = a from hx).symm.trans_le hb)

theorem layerPred (hx : x ∈ layer G o (a+1)) :
    ∃ y, G.Adj x y ∧ y ∈ layer G o a := by
  obtain ⟨y,hy⟩ := predecessorLayer hx
  have he : G.edist o y ≤ a := hy.2.1
  refine ⟨y,hy.1.symm,?_⟩
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp (show G.edist o y ≠ ⊤ from by
    intro h;rw [h] at he;simp at he)
  have h₁ : k ≤ a := by exact_mod_cast hk.trans_le he
  have h₂ := layerInBall hx (ballGrow (show y ∈ ballV G o k from hk.ge) hy.1)
  have : k = a := by omega
  exact this ▸ hk.symm

theorem inLargeBall (hx : x ∈ layer G o a) (ha : a ≤ R) :
    (ballG G o R).edist o x ≤ a := by
  induction a generalizing x with
  | zero =>
    have he : x = o := by simpa [layer] using hx
    subst x
    simp
  | succ a ih =>
    obtain ⟨y,hy,hly⟩ := layerPred hx
    have hxy : (ballG G o R).Adj y x := keep_iff.mpr
      ⟨smallBall (by omega) (layerBall hly),smallBall ha (layerBall hx),hy.symm⟩
    apply SimpleGraph.edist_triangle (v:=y) |>.trans
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr hxy,Nat.cast_add,Nat.cast_one]
    exact add_le_add (ih hly (by omega)) le_rfl

theorem lengthLower (p : H.Walk x y) (h : H ≤ G)
    (hx : x ∈ layer G o a) (hy : y ∈ layer G o l) : l ≤ a+p.length := by
  have hb : y ∈ ballV G o (a+p.length) := by
    generalize hx' : a = b
    have hin : x ∈ ballV G o b := hx' ▸ layerBall hx
    clear hx' hx hy
    induction p generalizing b with
    | nil => simpa using hin
    | cons he p ih =>
      have ht := ih (b+1) (ballGrow hin (h he))
      simpa only [SimpleGraph.Walk.length_cons,add_right_comm,add_assoc,add_comm,add_left_comm] using ht
  exact layerInBall hy hb

theorem shellDistance (hx : x ∈ layer G o a) (hy : y ∈ layer G o l)
    (ha : a ≤ l) (hr : l ≤ R) :
    l - a ≤ (ballG G o R).dist x y ∧ (ballG G o R).dist x y ≤ l + a := by
  have he : (ballG G o R).edist x y ≤ ↑(l+a) := by
    apply SimpleGraph.edist_triangle (v:=o) |>.trans
    rw [SimpleGraph.edist_comm (u:=x) (v:=o),add_comm l,Nat.cast_add]
    exact add_le_add (inLargeBall hx (ha.trans hr)) (inLargeBall hy hr)
  obtain ⟨p,hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top (show
    (ballG G o R).edist x y ≠ ⊤ by intro h;rw [h] at he;simp at he)
  have hn : p.length ≤ l+a := by exact_mod_cast hp.trans_le he
  have hl := lengthLower p (show ballG G o R ≤ G from fun _ _ h => (keep_iff.mp h).2.2) hx hy
  have hd : (ballG G o R).dist x y = p.length := by rw [SimpleGraph.dist,←hp];simp
  omega

theorem shellAvoid (p : H.Walk x y) (h : H ≤ G)
    (hx : x ∈ layer G o a) (hy : y ∈ layer G o l) (hs : 2*b + p.length < a+l) :
    (outside H (ballV G o b)).Reachable x y := by
  induction p generalizing a with
  | nil => exact .rfl
  | @cons u v y he p ih =>
    have hm := lengthLower (SimpleGraph.Walk.cons he p) h hx hy
    have hball : G.edist o v ≤ ↑(a+1) := ballGrow (layerBall hx) (h he)
    obtain ⟨i,hi⟩ := ENat.ne_top_iff_exists.mp (show G.edist o v ≠ ⊤ by
      intro h';rw [h'] at hball;simp at hball)
    have hv : v ∈ layer G o i := hi.symm
    have hg := layerInBall hx (ballGrow (layerBall hv) (h he).symm)
    have hu := lengthLower p h hv hy
    rw [SimpleGraph.Walk.length_cons] at hs hm
    have hs' : 2*b+p.length < i+l := by omega
    have ha' : u ∉ ballV G o b := fun ha => by have := layerInBall hx ha;omega
    have hv' : v ∉ ballV G o b := fun hb => by have := layerInBall hv hb;omega
    exact (erase_iff.mpr ⟨ha',hv',he⟩).reachable.trans (ih hv hy hs')

variable {G : Net n} {o x y : Fin n}

def cutLayer (G : Net n) (o x : Fin n) (R b k : ℕ) :=
  {y ∈ layer G o k | (outside (ballG G o R) (ballV G o b)).Reachable x y}

theorem smallCut (hf : fewCycles (ballG G o R) w) (hb : b < R) (x : Fin n) :
    (cutLayer G o x R b (b+1)).ncard ≤ w+1 := by
  let T := ballV G o b
  let E := {e : Edge n | e ∈ boundaryE G T ∧
    (outside (ballG G o R) T).Reachable x e.2}
  have hs : cutLayer G o x R b (b+1) ⊆ Prod.snd '' E := by
    rintro y ⟨hy,hh⟩
    obtain ⟨z,hz⟩ := predecessorLayer hy
    exact ⟨(z,y),⟨hz,hh⟩,rfl⟩
  have hc : E.ncard ≤ w + ((fun _ : Edge n => ()) '' E).ncard := by
    apply crossCount (T:=T) hf
    · rintro e ⟨⟨ha,h₁,h₂⟩,_⟩
      exact ⟨h₁,h₂,keep_iff.mpr ⟨smallBall hb.le h₁,smallBall hb (ballGrow h₁ ha),ha⟩⟩
    · intro e he f hf' _
      exact ⟨(centreReach (smallBall hb.le he.1.2.1) he.1.2.1).symm.trans
        (centreReach (smallBall hb.le hf'.1.2.1) hf'.1.2.1),he.2.symm.trans hf'.2⟩
  refine (Set.ncard_le_ncard hs).trans ((Set.ncard_image_le).trans (hc.trans ?_))
  apply Nat.add_le_add_left
  exact (Set.ncard_le_one (by toFinite_tac)).mpr (fun _ _ _ _ => Subsingleton.elim ..)

theorem layerSpread (hg : regular G d) {A B : Set (Fin n)}
    (ha : A ⊆ layer G o (k+1)) (hb : B ⊆ layer G o (k+2))
    (hm : ∀ y ∈ B, ∃ u ∈ A, G.Adj u y) :
    B.ncard ≤ A.ncard * (d-1) := by
  let f := fun u => G.neighborSet u ∩ layer G o (k+2)
  have hs : B ⊆ ⋃ u ∈ A, f u := by
    intro y hy
    obtain ⟨u,hu,he⟩ := hm y hy
    exact Set.mem_iUnion₂.mpr ⟨u,hu,he,hb hy⟩
  apply (Set.ncard_le_ncard hs).trans
  apply unionBoundNat
  intro u hu
  obtain ⟨z,hz,hz'⟩ := layerPred (ha hu)
  have hsub : f u ⊆ G.neighborSet u \ {z} := by
    rintro y ⟨hy,hly⟩
    refine ⟨hy,?_⟩
    rintro rfl
    have := layerInBall hly (layerBall hz')
    omega
  apply (Set.ncard_le_ncard hsub).trans
  rw [Set.ncard_sdiff_singleton_of_mem (show z ∈ G.neighborSet u from hz)]
  exact Nat.sub_le_sub_right (hg u).le 1

theorem cutBound (hf : fewCycles (ballG G o R) w) (hg : regular G d)
    (hb : b < l) (hl : l ≤ R) (x : Fin n) :
    (cutLayer G o x R b l).ncard ≤ (w+1) * (d-1)^(l-(b+1)) := by
  induction l, hb using Nat.le_induction with
  | base => simpa using smallCut hf (show b < R by omega) x
  | succ k hk ih =>
    have hstep : (cutLayer G o x R b (k+1)).ncard ≤
        (cutLayer G o x R b k).ncard * (d-1) := by
      cases k with
      | zero => omega
      | succ k =>
        apply layerSpread (o:=o) (k:=k) (A:=cutLayer G o x R b (k+1)) (B:=cutLayer G o x R b (k+2)) hg (fun _ h => h.1) (fun _ h => h.1)
        rintro y ⟨hy,hh⟩
        obtain ⟨u,hu,hlu⟩ := layerPred hy
        have hY : y ∉ ballV G o b := fun h => by have := layerInBall hy h;omega
        have hU : u ∉ ballV G o b := fun h => by have := layerInBall hlu h;omega
        have he : (outside (ballG G o R) (ballV G o b)).Adj y u :=
          erase_iff.mpr ⟨hY,hU,keep_iff.mpr
            ⟨smallBall hl (layerBall hy), smallBall (by omega) (layerBall hlu),hu⟩⟩
        exact ⟨u,⟨hlu,hh.trans he.reachable⟩,hu.symm⟩
    rw [show k+1-(b+1) = k-(b+1)+1 by omega,pow_succ,←mul_assoc]
    exact hstep.trans (Nat.mul_le_mul_right _ (ih (by omega)))

theorem sphereBound (hg : regular G d) (hd : 2 ≤ d) (o : Fin n) (l : ℕ) :
    (layer G o l).ncard ≤ 2*(d-1)^l := by
  have hp : ∀ k, (layer G o (k+1)).ncard ≤ d*(d-1)^k := by
    intro k
    induction k with
    | zero =>
      have hs : layer G o 1 = G.neighborSet o := by
        ext y; simp [layer,SimpleGraph.edist_eq_one_iff_adj]
      rw [zero_add,hs,pow_zero,mul_one]
      exact (hg o).le
    | succ k ih =>
      have hstep : (layer G o (k+2)).ncard ≤ (layer G o (k+1)).ncard * (d-1) := by
        apply layerSpread hg (Set.Subset.refl _) (Set.Subset.refl _)
        intro y hy
        obtain ⟨u,hu,he⟩ := layerPred hy
        exact ⟨u,he,hu.symm⟩
      rw [pow_succ,←mul_assoc]
      exact hstep.trans (Nat.mul_le_mul_right _ ih)
  cases l with
  | zero =>
    have he : layer G o 0 = {o} := by ext; simp [layer]
    simp [he]
  | succ l =>
    rw [pow_succ',←mul_assoc]
    exact (hp l).trans (Nat.mul_le_mul_right _ (by omega))

noncomputable def compareMass (w d l a : ℕ) (q t : ℝ) :=
  ∑ b ∈ Finset.range (a+1),
    if t ≤ q ^ (l+a-2*b) then 2*(w+1)*(d-1)^(l-b) else 0

theorem supportsMass {q t : ℝ} (hb : b ≤ a) (h : t ≤ q^(l+a-2*b)) :
    2*(w+1)*(d-1)^(l-b) ≤ compareMass w d l a q t := by
  let f := fun b : ℕ => if t ≤ q ^ (l+a-2*b) then 2*(w+1)*(d-1)^(l-b) else 0
  have h' := Finset.single_le_sum (s:=Finset.range (a+1)) (f:=f)
    (fun i _ => Nat.zero_le _) (a:=b) (Finset.mem_range.mpr (by omega))
  exact (show 2*(w+1)*(d-1)^(l-b) = f b by simp [f,h]).trans_le h'

theorem shellNear (hx : x ∈ layer G o a) (hy : y ∈ layer G o l)
    (ha : a ≤ l) (hr : l ≤ R) (h : (ballG G o R).dist x y < l+a-2*b) :
    (outside (ballG G o R) (ballV G o b)).Reachable x y := by
  have ht : (ballG G o R).edist x y ≤ ↑a + ↑l := by
    apply SimpleGraph.edist_triangle (v:=o) |>.trans
    rw [SimpleGraph.edist_comm (u:=x) (v:=o)]
    exact add_le_add (inLargeBall hx (ha.trans hr)) (inLargeBall hy hr)
  obtain ⟨p,hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top (show
    (ballG G o R).edist x y ≠ ⊤ by intro h;rw [h] at ht;simp at ht)
  have hd : (ballG G o R).dist x y = p.length := by rw [SimpleGraph.dist,←hp];simp
  exact shellAvoid p (fun _ _ he => (keep_iff.mp he).2.2) hx hy (by omega)

theorem comparison (hf : fewCycles (ballG G o R) w) (hg : regular G d)
    (hd : 2 ≤ d) (hx : x ∈ layer G o a) (ha : a ≤ l) (hr : l ≤ R)
    (q t : ℝ) (hq : 0 ≤ q) :
    ({i ∈ layer G o l | t ≤ q ^ (ballG G o R).dist x i}).ncard ≤
      compareMass w d l a q t := by
  let A := {i ∈ layer G o l | t ≤ q ^ (ballG G o R).dist x i}
  change A.ncard ≤ _
  by_cases hbase : t ≤ q^(l+a)
  · have hs : A ⊆ layer G o l := fun _ h => h.1
    have hMass := supportsMass (w:=w) (d:=d) (l:=l) (q:=q) (t:=t) (Nat.zero_le a)
      (by simpa using hbase)
    refine (Set.ncard_le_ncard hs).trans ((sphereBound hg hd o l).trans (le_trans ?_ hMass))
    rw [Nat.sub_zero]
    exact Nat.mul_le_mul_right _ (by omega)
  by_cases hA : A.Nonempty
  · obtain ⟨y,hy,hyt⟩ := hA
    have hdist := shellDistance hx hy ha hr
    have hq' : q ≤ 1 := le_of_not_gt (fun hh =>
      hbase (hyt.trans (pow_le_pow_right₀ hh.le hdist.2)))
    have hgood : ∃ b : ℕ, t ≤ q^(l+a-2*b) :=
      ⟨a,hyt.trans (pow_le_pow_of_le_one hq hq' (by omega))⟩
    have hba : Nat.find hgood ≤ a := Nat.find_min' hgood
      (hyt.trans (pow_le_pow_of_le_one hq hq' (by omega)))
    have he : t ≤ q^(l+a-2*Nat.find hgood) := Nat.find_spec hgood
    cases hfind : Nat.find hgood with
    | zero => rw [hfind] at he;exact (hbase (by simpa using he)).elim
    | succ b =>
      have hlt := Nat.find_min hgood (m:=b) (by omega)
      rw [hfind] at hba he
      have hsub : A ⊆ cutLayer G o x R b l := by
        rintro i ⟨hi,hti⟩
        refine ⟨hi,shellNear hx hi ha hr ?_⟩
        by_contra! hc
        exact hlt (hti.trans (pow_le_pow_of_le_one hq hq' hc))
      refine (Set.ncard_le_ncard hsub).trans
        ((cutBound hf hg (show b < l by omega) hr x).trans ?_)
      exact (Nat.mul_le_mul_right _ (show w+1 ≤ 2*(w+1) by omega)).trans
        (supportsMass hba he)
  · rw [Set.not_nonempty_iff_eq_empty.mp hA,Set.ncard_empty]
    exact Nat.zero_le _

open MeasureTheory
open Complex (I)


theorem scSupport (z : ℂ) :
    sc z = ∫ x : ℝ in Set.Icc (-2 : ℝ) 2, (semicircle x : ℂ) / (x-z) := by
  unfold sc
  symm
  apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hx' : 4 - x^2 ≤ 0 := by
    simp only [Set.mem_Icc] at hx
    rcases le_total x (-2) with h|h
    · nlinarith
    · have ht : 2 < x := lt_of_not_ge (fun t => hx ⟨h,t⟩)
      nlinarith
  simp [semicircle,max_eq_left hx']

theorem scCos (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) Real.pi) :
    semicircle (2 * Real.cos t) = Real.sin t / Real.pi := by
  rw [Set.uIcc_of_le Real.pi_pos.le] at ht
  have h := Real.sin_nonneg_of_mem_Icc ht
  have hi : 4 - (2*Real.cos t)^2 = (2*Real.sin t)^2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [semicircle,hi,max_eq_right (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring_nf

theorem integrateCos (g : ℝ → ℂ) :
    (∫ t : ℝ in (0 : ℝ)..Real.pi, (2 * -Real.sin t) • g (2 * Real.cos t)) =
      -(∫ x : ℝ in Set.Icc (-2 : ℝ) 2, g x) := by
  have he := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (a := 0) (b := Real.pi) (f := fun t => 2*Real.cos t)
    (f' := fun t => 2 * -Real.sin t) (g := g) (by fun_prop)
    (fun t _ => (Real.hasDerivAt_cos t).const_mul 2) (by
      intro t ht
      rw [min_eq_left Real.pi_pos.le,max_eq_right Real.pi_pos.le] at ht
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (neg_nonpos.mpr (Real.sin_nonneg_of_mem_Icc ⟨ht.1.le,ht.2.le⟩)))
  simp only [Function.comp_apply,Real.cos_zero,Real.cos_pi,mul_one,mul_neg] at he
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by norm_num : (-2 : ℝ) ≤ 2), ← intervalIntegral.integral_symm]
  simpa only [mul_neg] using he

theorem logArcPlane {w : ℂ} (hw : ‖w‖ < 1) (u : ℂ) (hu : ‖u‖ = 1) :
    1 + w*u ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have h := Complex.re_le_norm (-(w*u))
  rw [Complex.neg_re,norm_neg,norm_mul,hu,mul_one] at h
  rw [Complex.add_re, Complex.one_re]
  linarith

theorem logArcNZ {w : ℂ} (hw : ‖w‖ < 1) (u : ℂ) (hu : ‖u‖ = 1) :
    1 + w*u ≠ 0 := by
  have h := logArcPlane hw u hu
  intro he
  simp [he] at h

noncomputable def arcLog (w s v : ℂ) : ℂ := Complex.log (1 + w * Complex.exp (v*s))
noncomputable def arcSlope (w s v : ℂ) : ℂ :=
  w * (Complex.exp (v*s) * s) / (1 + w * Complex.exp (v*s))

theorem arcLogDeriv (w s v : ℂ) (hw : ‖w‖ < 1) (he : ‖Complex.exp (v*s)‖ = 1) :
    HasDerivAt (arcLog w s) (arcSlope w s v) v := by
  have ht : HasDerivAt (fun x : ℂ => x*s) s v := by simpa using (hasDerivAt_id' v).mul_const s
  exact (((ht.cexp.const_mul w).const_add 1).clog (logArcPlane hw _ he))

noncomputable def arcPrimitive (w v : ℂ) : ℂ :=
  (v*w - Complex.sin v + (1-w^2)/(2*w*I) * (arcLog w I v - arcLog w (-I) v)) / (Real.pi : ℂ)

noncomputable def arcIntegrand (z : ℂ) (t : ℝ) : ℂ :=
  (2 * (Real.sin t : ℂ)^2 / (Real.pi : ℂ)) / (2 * (Real.cos t : ℂ) - z)

theorem cosArc (t : ℝ) : (Real.cos t : ℂ) =
    (Complex.exp (t*I) + (Complex.exp (t*I))⁻¹)/2 := by
  rw [Complex.ofReal_cos, Complex.cos, ←Complex.exp_neg]
  simp [mul_comm]

theorem arcDenom {w : ℂ} (hw : ‖w‖ < 1) (h0 : w ≠ 0) (t : ℝ) :
    2 * (Real.cos t : ℂ) - jouk w ≠ 0 := by
  let e := Complex.exp (t*I)
  have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have h₁ := logArcNZ hw e he
  have h₂ := logArcNZ hw e⁻¹ (by rw [norm_inv,he,inv_one])
  have hn : e ≠ 0 := Complex.exp_ne_zero _
  intro h
  apply mul_ne_zero h₁ h₂
  calc
    _ = (2*(Real.cos t : ℂ) - jouk w)*w := by
      rw [cosArc,jouk]
      change (1+w*e)*(1+w*e⁻¹) = (2*((e+e⁻¹)/2)- -(w+w⁻¹))*w
      field_simp
      ring
    _ = 0 := by rw [h,zero_mul]

theorem arcIdentity {w : ℂ} (hw : ‖w‖ < 1) (h0 : w ≠ 0) (t : ℝ) :
    (w - Complex.cos t + (1-w^2)/(2*w*I) *
      (arcSlope w I t - arcSlope w (-I) t))/(Real.pi : ℂ) = arcIntegrand (jouk w) t := by
  let e := Complex.exp (t*I)
  have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have h₁ := logArcNZ hw e he
  have h₂ := logArcNZ hw e⁻¹ (by rw [norm_inv,he,inv_one])
  have hn : e ≠ 0 := Complex.exp_ne_zero _
  have hd := arcDenom hw h0 t
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : (Real.sin t : ℂ)^2 = 1 - (Real.cos t : ℂ)^2 := by
    rw [Complex.ofReal_sin,Complex.ofReal_cos]
    exact eq_sub_of_add_eq (Complex.sin_sq_add_cos_sq _)
  rw [arcIntegrand,eq_div_iff hd, ← Complex.ofReal_cos,hs,arcSlope,arcSlope,
    mul_neg (t : ℂ) I,Complex.exp_neg,cosArc,jouk]
  change (w - (e+e⁻¹)/2 + (1-w^2)/(2*w*I) *
    (w*(e*I)/(1+w*e) - w*(e⁻¹ * -I)/(1+w*e⁻¹))) / (Real.pi : ℂ) *
    (2*((e+e⁻¹)/2) - -(w+w⁻¹)) = 2*(1-((e+e⁻¹)/2)^2)/(Real.pi : ℂ)
  have hwe : w+e ≠ 0 := by
    rw [add_comm]
    simpa [add_mul, hn] using mul_ne_zero h₂ hn
  have hew : e+w ≠ 0 := by rwa [add_comm]
  field_simp
  ring

theorem primitiveDeriv {w : ℂ} (hw : ‖w‖ < 1) (h0 : w ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => arcPrimitive w s) (arcIntegrand (jouk w) t) t := by
  have hl := arcLogDeriv w I (t : ℂ) hw (Complex.norm_exp_ofReal_mul_I t)
  have hr := arcLogDeriv w (-I) (t : ℂ) hw (by
    rw [mul_neg,Complex.exp_neg,norm_inv,Complex.norm_exp_ofReal_mul_I,inv_one])
  have ht : HasDerivAt (fun v : ℂ => v*w) w t :=
    by simpa using (hasDerivAt_id' (t : ℂ)).mul_const w
  rw [← arcIdentity hw h0]
  exact (((ht.sub (Complex.hasDerivAt_sin t)).add
    ((hl.sub hr).const_mul ((1-w^2)/(2*w*I)))).div_const (Real.pi : ℂ)).comp_ofReal

theorem integralAngle {w : ℂ} (hw : ‖w‖ < 1) (h0 : w ≠ 0) :
    (∫ t : ℝ in (0 : ℝ)..Real.pi, arcIntegrand (jouk w) t) = w := by
  have hc : Continuous (arcIntegrand (jouk w)) := by
    have h₁ : Continuous (fun t : ℝ => 2*(Real.sin t : ℂ)^2 / (Real.pi : ℂ)) := by fun_prop
    have h₂ : Continuous (fun t : ℝ => 2*(Real.cos t : ℂ) - jouk w) := by fun_prop
    exact h₁.div h₂ (arcDenom hw h0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => primitiveDeriv hw h0 t) (hc.intervalIntegrable _ _)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp [arcPrimitive,arcLog,mul_neg,Complex.exp_pi_mul_I,Complex.exp_neg_pi_mul_I]

theorem scJouk {w : ℂ} (hw : ‖w‖ < 1) (h0 : w ≠ 0) : sc (jouk w) = w := by
  have h := integrateCos (fun x : ℝ => (semicircle x : ℂ)/(x - jouk w))
  rw [← scSupport] at h
  have h' : (∫ t : ℝ in (0 : ℝ)..Real.pi,
      (2 * - Real.sin t) • ((semicircle (2*Real.cos t) : ℂ) /
        (((2*Real.cos t : ℝ) : ℂ) - jouk w))) =
      ∫ t : ℝ in (0 : ℝ)..Real.pi, -arcIntegrand (jouk w) t := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [scCos t ht,Complex.real_smul,arcIntegrand]
    push_cast
    ring
  rw [h,intervalIntegral.integral_neg,integralAngle hw h0] at h'
  exact neg_injective h'
theorem inwardRoot (z : ℂ) : ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ 1 ∧ jouk w = z := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (z^2-4) (by decide : 0 < (2 : ℕ))
  let w := (s - z)/2
  have hw : w * (w + z) = -1 := by
    unfold w
    linear_combination hs / 4
  have hn : w ≠ 0 := by intro h; simp [h] at hw
  have he : jouk w = z := by
    rw [jouk]
    field_simp
    linear_combination -hw
  rcases le_total ‖w‖ 1 with h|h
  · exact ⟨w,hn,h,he⟩
  · refine ⟨w⁻¹,inv_ne_zero hn,?_,?_⟩
    · rw [norm_inv]; exact inv_le_one_of_one_le₀ h
    · simpa [jouk,add_comm] using he

theorem pointDisk (z : ℂ) (hz : 0 < z.im) : diskUp (sc z) ∧ jouk (sc z) = z := by
  obtain ⟨w,h0,h1,he⟩ := inwardRoot z
  have hp := norm_pos_iff.mpr h0
  have hidx : z.im * ‖w‖^2 = w.im * (1 - ‖w‖^2) := by
    rw [← he,jouk,Complex.neg_im,Complex.add_im,Complex.inv_im,Complex.normSq_eq_norm_sq]
    field_simp
    ring
  have hpr : 0 < w.im * (1 - ‖w‖^2) := by rw [← hidx]; positivity
  have hn : 0 ≤ 1 - ‖w‖^2 := by nlinarith
  have hm : 0 < w.im := pos_of_mul_pos_left hpr hn
  have ht : ‖w‖ < 1 := lt_of_le_of_ne h1 (by intro hh; rw [hh] at hpr; norm_num at hpr)
  have hsc : sc z = w := by rw [← he]; exact scJouk ht h0
  rw [hsc]
  exact ⟨⟨hm,ht⟩,he⟩

/-- Compare multisets by the counts of entries at or above a threshold. -/
def byRank (K L : Multiset ℝ) :=
  ∀ k : ℕ, 1 ≤ k → k ≤ K.card → ∃ u v : ℝ,
    Audit.A11319s33.kthLargest K k u ∧ Audit.A11319s33.kthLargest L k v ∧ u ≤ v

def byCount (K L : Multiset ℝ) :=
  ∀ t, (K.filter (fun y => t ≤ y)).card ≤ (L.filter (fun y => t ≤ y)).card

theorem cardAbove (K : Multiset ℝ) (p q : ℝ → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ x ∈ K, p x → q x) :
    (K.filter p).card ≤ (K.filter q).card := by
  have he : (K.filter p).filter q = K.filter p := by
    apply Multiset.filter_eq_self.mpr
    intro x hx
    exact (Multiset.mem_filter.mp hx).elim (h x)
  rw [←he]
  exact Multiset.card_le_card (Multiset.filter_le_filter _ (Multiset.filter_le _ _))

theorem rankExists (K : Multiset ℝ) (k : ℕ) (hp : 1 ≤ k) (hk : k ≤ K.card) :
    ∃ u, Audit.A11319s33.kthLargest K k u := by
  let A := K.toFinset.filter (fun t => k ≤ (K.filter (fun u => t ≤ u)).card)
  have hn : K.toFinset.Nonempty := by
    obtain ⟨u,hu⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (hp.trans hk))
    exact ⟨u,Multiset.mem_toFinset.mpr hu⟩
  have hm : K.toFinset.min' hn ∈ A := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.min'_mem _ _,?_⟩
    rw [Multiset.filter_eq_self.mpr (fun u hu => Finset.min'_le _
      _ (Multiset.mem_toFinset.mpr hu))]
    exact hk
  let v := A.max' ⟨_,hm⟩
  have hv : v ∈ A := Finset.max'_mem _ _
  refine ⟨v,?_,(Finset.mem_filter.mp hv).2⟩
  by_contra! h
  let B := K.toFinset.filter (fun u => v < u)
  have hB : B.Nonempty := by
    obtain ⟨u,hu⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (hp.trans h))
    exact ⟨u,Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp hu).1,
      (Multiset.mem_filter.mp hu).2⟩⟩
  let w := B.min' hB
  have hw : w ∈ B := Finset.min'_mem _ _
  have hw' : w ∈ A := by
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,h.trans (cardAbove _ _ _ ?_)⟩
    exact fun u hu hlt => Finset.min'_le B u (Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr hu,hlt⟩)
  exact (not_lt.mpr (Finset.le_max' A w hw')) (Finset.mem_filter.mp hw).2

theorem rankCountIff (K L : Multiset ℝ) : byRank K L ↔ byCount K L := by
  constructor
  · intro hr t
    let k := (K.filter (fun u => t ≤ u)).card
    by_cases h : 1 ≤ k
    · obtain ⟨a,b,ha,hb,hle⟩ := hr k h (Multiset.card_le_card (Multiset.filter_le _ _))
      have hta : t ≤ a := le_of_not_gt (by
        intro hat
        exact ha.1.not_ge (cardAbove _ _ _ (fun _ _ hu => lt_of_lt_of_le hat hu)))
      exact hb.2.trans (cardAbove _ _ _ (fun _ _ hu => (hta.trans hle).trans hu))
    · exact (Nat.eq_zero_of_not_pos h).trans_le (Nat.zero_le _)
  · intro h k hp hk
    obtain ⟨a,ha⟩ := rankExists K k hp hk
    have hs := ha.2.trans (h a)
    obtain ⟨b,hb⟩ := rankExists L k hp (hs.trans (Multiset.card_le_card (Multiset.filter_le _ _)))
    refine ⟨a,b,ha,hb,le_of_not_gt ?_⟩
    intro hba
    exact hb.1.not_ge (hs.trans (cardAbove _ _ _ (fun _ _ hu => lt_of_lt_of_le hba hu)))

theorem countCopies (m : ℕ) (x t : ℝ) :
    ((Multiset.replicate m x).filter (fun u => t ≤ u)).card =
      if t ≤ x then m else 0 := by
  split
  · rename_i h
    rw [Multiset.filter_eq_self.mpr (by
      intro y hy; exact (Multiset.mem_replicate.mp hy).2.symm ▸ h)]
    exact Multiset.card_replicate ..
  · rename_i h
    rw [Multiset.filter_eq_nil.mpr (by
      intro y hy; exact (Multiset.mem_replicate.mp hy).2.symm ▸ h)]
    rfl

theorem countCompare (w d l a : ℕ) (q t : ℝ) :
    ((Audit.A11319s33.comparisonMultiset d w l a q).filter (fun u => t ≤ u)).card =
    compareMass w d l a q t := by
  unfold Audit.A11319s33.comparisonMultiset compareMass
  rw [Multiset.filter_bind,Multiset.card_bind]
  simp only [Function.comp_def,countCopies]
  rfl

variable {A : Fin n → Fin n → Prop}

def Relates (G : Net n) (A : Fin n → Fin n → Prop) :=
  ∀ x y, A x y ↔ G.Adj x y

theorem graphChoice (h : Audit.A11319s33.regular A d) : ∃ G : Net n, Relates G A := by
  refine ⟨SimpleGraph.fromRel A,fun x y => ?_⟩
  rw [SimpleGraph.fromRel_adj]
  exact ⟨fun ha => ⟨by rintro rfl; exact h.1 x ha,.inl ha⟩,
    fun ha => ha.2.elim id (h.2.1 y x).mp⟩

theorem graphRegular (he : Relates G A) (hr : Audit.A11319s33.regular A d) : regular G d := by
  intro i
  have hs : G.neighborSet i = ↑(Finset.univ.filter (fun v => A i v)) := by
    ext v
    simp only [SimpleGraph.mem_neighborSet, Finset.mem_coe,Finset.mem_filter,
      Finset.mem_univ,true_and,he i v]
  rw [deg,hs,Set.ncard_coe_finset]
  exact hr.2.2 i

theorem rangeEdist (he : Relates G A) (k : ℕ) (x y : Fin n) :
    Audit.A11319s33.within A k x y ↔ G.edist x y ≤ k := by
  constructor
  · rintro ⟨i,hi,p,hx,hy,hp⟩
    have hs : ∀ j ≤ i, G.edist (p 0) (p j) ≤ j := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have ha := (he _ _).mp (hp j hj)
        apply SimpleGraph.edist_triangle (v:=p j) |>.trans
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha,Nat.cast_add,Nat.cast_one]
        exact add_le_add (ih (by omega)) le_rfl
    rw [←hx,←hy]
    exact (hs i le_rfl).trans (Nat.cast_le.mpr hi)
  · intro h
    obtain ⟨p,hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (show G.edist x y ≠ ⊤ by intro hh;rw [hh] at h;simp at h)
    exact ⟨p.length,by exact_mod_cast hp.trans_le h,p.getVert,p.getVert_zero,p.getVert_length,
      fun _ ht => (he _ _).mpr (p.adj_getVert_succ ht)⟩

theorem sameBallList (he : Relates G A) (o : Fin n) (R : ℕ) :
    (↑(Audit.A11319s33.ball A R o) : Set (Fin n)) = ballV G o R := by
  ext y
  simp [Audit.A11319s33.ball,rangeEdist he,ballV]

theorem layerList (he : Relates G A) (o : Fin n) (k : ℕ) (x : Fin n) :
    Audit.A11319s33.layer A o k x ↔ x ∈ layer G o k := by
  simp only [Audit.A11319s33.layer,rangeEdist he,layer,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h₁,h₂⟩
    obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp (show G.edist o x ≠ ⊤ by
      intro h;rw [h] at h₁;simp at h₁)
    have hl : m ≤ k := by exact_mod_cast hm.trans_le h₁
    have hk := le_of_not_gt (fun h => h₂ m h hm.ge)
    exact hm.symm.trans (congrArg _ (le_antisymm hl hk))
  · intro h
    rw [h]
    exact ⟨le_rfl,fun i hi hle => hi.not_ge (Nat.cast_le.mp hle)⟩

theorem distList (he : Relates G A) (x y : Fin n) :
    sInf {j : ℕ | Audit.A11319s33.within A j x y} = G.dist x y := by
  by_cases h : G.edist x y = ⊤
  · have hs : {j : ℕ | Audit.A11319s33.within A j x y} = ∅ := by
      ext j;simp [rangeEdist he,h]
    simp [hs,SimpleGraph.dist,h]
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp h
  rw [SimpleGraph.dist,←hk,ENat.toNat_natCast]
  have hm : k ∈ {j : ℕ | Audit.A11319s33.within A j x y} := (rangeEdist he _ _ _).mpr hk.ge
  apply le_antisymm (Nat.sInf_le hm)
  have hmin := Nat.sInf_mem (Set.nonempty_of_mem hm)
  exact Nat.cast_le.mp (hk.trans_le ((rangeEdist he _ _ _).mp hmin))

def inBallRel (A : Fin n → Fin n → Prop) (o : Fin n) (R : ℕ) (u v : Fin n) :=
  u ∈ Audit.A11319s33.ball A R o ∧ v ∈ Audit.A11319s33.ball A R o ∧ A u v

theorem keptRel (he : Relates G A) (o : Fin n) (R : ℕ) :
    Relates (ballG G o R) (inBallRel A o R) := by
  intro u v
  unfold inBallRel ballG
  rw [keep_iff,he u v,← sameBallList he o R]
  rfl

theorem countOrientedOnce (he : Relates G A) (o : Fin n) (R : ℕ) :
    let B := Audit.A11319s33.ball A R o
    let edges := Finset.univ.filter (fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ e.1 ∈ B ∧ e.2 ∈ B ∧ A e.1 e.2)
    edges.card = (ballG G o R).edgeSet.ncard := by
  intro B E
  let H := ballG G o R
  have hr := keptRel he o R
  have hmem : ∀ u v, (u,v) ∈ E ↔ u < v ∧ H.Adj u v := by
    intro u v
    simp only [E,B,Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_congr_right (fun _ => hr u v)
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun e _ => s(e.1,e.2))
  · rintro ⟨u,v⟩ h
    exact ((hmem u v).mp h).2
  · rintro ⟨u,v⟩ ⟨u',v'⟩ h h' he'
    have hlt := ((hmem u v).mp h).1
    have hlt' := ((hmem u' v').mp h').1
    rcases Sym2.eq_iff.mp he' with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact Prod.ext hx hy
    · simp only at hx hy
      omega
  · intro b
    induction b using Sym2.inductionOn with
    | _ u v =>
      intro hb
      have ha : H.Adj u v := hb
      rcases lt_or_gt_of_ne ha.ne with h|h
      · exact ⟨(u,v),(hmem u v).mpr ⟨h,ha⟩, rfl⟩
      · exact ⟨(v,u),(hmem v u).mpr ⟨h,ha.symm⟩,Sym2.eq_swap⟩

theorem componentBound (G : Net n) (o : Fin n) (R : ℕ) :
    Nat.card (ballG G o R).ConnectedComponent ≤ (ballV G o R)ᶜ.ncard + 1 := by
  let B := ballV G o R
  let H := ballG G o R
  let f : Option (↥(Bᶜ : Set (Fin n))) → H.ConnectedComponent :=
    fun q => H.connectedComponentMk (Option.elim q o Subtype.val)
  have sur : Function.Surjective f := by
    intro q
    induction q using SimpleGraph.ConnectedComponent.ind with
    | _ i =>
      by_cases h : i ∈ B
      · refine ⟨none,SimpleGraph.ConnectedComponent.sound ?_⟩
        have ht : keep H B ≤ H := fun _ _ e => (keep_iff.mp e).2.2
        exact (centreReach (G:=G) (o:=o) (R:=R) (l:=R) h h).mono ht
      · exact ⟨some ⟨i,h⟩,rfl⟩
  have hc := Nat.card_le_card_of_surjective f sur
  refine hc.trans_eq ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_option,←Nat.card_eq_fintype_card,Nat.card_coe_set_eq]

theorem lowerExcess (he : Relates G A) (h : Audit.A11319s33.ballExcess A R o ≤ w) :
    fewCycles (ballG G o R) w := by
  let H := ballG G o R
  obtain ⟨T,ht,ha,hc⟩ := H.exists_isAcyclic_reachable_eq_le
  refine ⟨T,ht,ha,Set.toFinite _,?_⟩
  have ht' : T.ConnectedComponent = H.ConnectedComponent := by
    unfold SimpleGraph.ConnectedComponent;rw [hc]
  have heq := ha.ncard_edgeSet_add_card_connectedComponent
  rw [ht',Nat.card_fin] at heq
  have hb := componentBound G o R
  have hsum := Set.ncard_add_ncard_compl (ballV G o R)
  rw [Nat.card_fin] at hsum
  have hin : Audit.A11319s33.ballExcess A R o = H.edgeSet.ncard + 1 - (ballV G o R).ncard := by
    have hec := countOrientedOnce he o R
    dsimp only [Audit.A11319s33.ballExcess] at hec ⊢
    rw [hec,← sameBallList he o R,Set.ncard_coe_finset]
  rw [hin] at h
  rw [Set.ncard_sdiff (SimpleGraph.edgeSet_mono ht)]
  unfold H at *
  omega

noncomputable def layerValues (A : Fin n → Fin n → Prop) (o x : Fin n)
    (R l : ℕ) (q : ℝ) :=
  (Finset.univ.filter (fun i => Audit.A11319s33.layer A o l i)).val.map (fun i =>
    q ^ (sInf {m : ℕ | Audit.A11319s33.within (inBallRel A o R) m x i}))

theorem countValues (he : Relates G A) (o x : Fin n) (R l : ℕ) (q t : ℝ) :
    ((layerValues A o x R l q).filter (fun u => t ≤ u)).card =
      ({i ∈ layer G o l | t ≤ q ^ (ballG G o R).dist x i}).ncard := by
  let B := Finset.univ.filter (fun i => Audit.A11319s33.layer A o l i)
  let d := fun i => sInf {m : ℕ | Audit.A11319s33.within (inBallRel A o R) m x i}
  let F := fun i => q ^ (d i)
  have hs : (↑(B.filter ((fun u => t ≤ u) ∘ F)) : Set (Fin n)) =
      {i ∈ layer G o l | t ≤ q ^ (ballG G o R).dist x i} := by
    ext i
    simp only [B,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and,layerList he,
      Set.mem_ofPred_eq,Function.comp_apply,F,d,distList (keptRel he o R)]
  unfold layerValues
  rw [Multiset.filter_map,Multiset.card_map,← hs,Set.ncard_coe_finset]
  rfl

theorem exactLayerOrder (he : Relates G A) (o x : Fin n) (R l a d w : ℕ) (q : ℝ) :
    byRank (layerValues A o x R l q) (Audit.A11319s33.comparisonMultiset d w l a q) ↔
      ∀ t : ℝ, ({i ∈ layer G o l | t ≤ q ^ (ballG G o R).dist x i}).ncard ≤
        compareMass w d l a q t := by
  rw [rankCountIff]
  simp only [byCount, countValues he, countCompare]

theorem paramsMatch (p : Params) :
    Audit.A11319s33.parameters p.a p.w p.d p.δ p.κ ↔ p.ok := by
  unfold Audit.A11319s33.parameters Params.ok Params.rangeOK hypotheses scale
  tauto

theorem semiMatch (z m : ℂ) :
    Audit.A11319s33.semicircle z m ↔ 0 < z.im ∧ m = sc z := by
  constructor
  · rintro ⟨hz,hi,hlt,he⟩
    have hne : m ≠ 0 := by rintro rfl;simp at he
    have hh : jouk m = z := by
      unfold jouk
      apply mul_left_cancel₀ hne
      rw [mul_neg,mul_add,mul_inv_cancel₀ hne]
      linear_combination -he
    exact ⟨hz,by rw [←hh,scJouk hlt hne]⟩
  · rintro ⟨hz,rfl⟩
    obtain ⟨⟨ha,hb⟩,he⟩ := pointDisk z hz
    have hn : sc z ≠ 0 := fun h => by rw [h] at ha;simp at ha
    refine ⟨hz,ha,hb,?_⟩
    unfold jouk at he
    have hs : z + sc z = -(sc z)⁻¹ := by linear_combination -he
    rw [hs,mul_neg,mul_inv_cancel₀ hn]

theorem fromFirst (h : Audit.A11319.claim_33) : Audit.A11319s33.claim_1 := by
  intro α w d δ κ hp
  let p : Params := ⟨α,w,d,δ,κ⟩
  have hp' : p.ok := (paramsMatch p).mp hp
  obtain ⟨n₀,h₀⟩ := h p hp'
  refine ⟨max n₀ (d+2),?_⟩
  intro n hn he L R l A o z m h₁ h₂ hG _ hm r hf B G₀ T q a x ha hx
  obtain ⟨hz,rfl⟩ := (semiMatch z m).mp hm
  obtain ⟨G,hA⟩ := graphChoice hG.1
  have had : p.admits n l := ⟨h₁,h₂⟩
  have hdx : p.d < n := by change d < n;omega
  have hh := h₀ n (by omega) (by omega) hdx he G o l z (graphRegular hA hG.1)
    had hz (lowerExcess hA hf) a ha x ((layerList hA _ _ _).mp hx)
  exact (exactLayerOrder hA o x (3*r) l a d w q).mpr hh

/-- The first version permits any centre and assumes only a bound on the
    excess of the local ball. Transfer the second version on its stated
    domain, and prove the extension by the annulus count above. -/
theorem fromSecond (h : Audit.A11319s33.claim_1) : Audit.A11319.claim_33 := by
  intro p hp
  obtain ⟨n₀,h₀⟩ := h p.a p.w p.d p.δ p.κ ((paramsMatch p).mpr hp)
  refine ⟨n₀,?_⟩
  intro n hn _ _ hn' G o l z hg hl hz H q hf a ha x hx
  by_cases hcase : Audit.A11319s33.barOmega G.Adj p.d p.w (Audit.A11319s33.largeRadius n p.d p.κ) p.δ ∧
      o.val = 0 ∧ Audit.A11319s33.ballExcess G.Adj (3*(2*l+1)) o ≤ p.w
  · have hr : Relates G G.Adj := fun _ _ => Iff.rfl
    have hm := (semiMatch z (sc z)).mpr ⟨hz,rfl⟩
    have hcomp := h₀ n hn hn' l G.Adj o z (sc z) hl.1 hl.2 hcase.1 hcase.2.1 hm hcase.2.2
      a x ha ((layerList hr o a x).mpr hx)
    exact (exactLayerOrder hr o x (3*(2*l+1)) l a p.d p.w q).mp hcomp
  · intro t
    exact comparison hf hg (le_trans (by decide : 2 ≤ 3) (atLeastThree hp)) hx ha
      (by omega) q t (by dsimp only [q,rate,scale];positivity)

/-- Lemma 13.4. The cardinal tests and order-statistic comparisons are
    equivalent for every multiset, including repetitions and empty layers.
    Extra local instances are handled by the direct graph estimate. -/
-- [REPAIR] GUARD (equivalence submission): 1 ≤ k ≤ |Kx| is exactly the domain of a rank of Kx. We prove existence of the corresponding rank in Lx, including ties. If Kx is empty there is no rank to compare.
-- [REPAIR] GENERALIZATION (equivalence submission): The first version covers arbitrary centres and regular graphs under only local excess. On the additional cases we prove the count directly.
theorem solution : Audit.A11319.claim_33 ↔ Audit.A11319s33.claim_1 := ⟨fromFirst,fromSecond⟩

end Sub.S11427
