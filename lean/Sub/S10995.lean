import Audit.A9224
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10995

-- Retain the first declarations of the two namespaces opened in A9224's
-- transitive source context. The inline compiler prunes those openings' dependencies.
open Audit.A9224.Friedman0405020PolynomialReadback (coefficientNorm)
open Audit.A9224.Friedman0405020LateReadback (outgoing)
open Audit.A9224 Audit.A9224.Friedman0405020TangleReadback
open Matrix Finset
open scoped Classical
variable {V E : Type}

private def turn (G : PairedGraph V E) (e f : E) : Prop :=
  G.target e = G.source f ∧ G.opposite e ≠ f

private noncomputable def fan (G : PairedGraph V E) (U : Finset E) (v : V) : Finset E :=
  U.filter fun e => G.source e = v

private noncomputable def afterE (G : PairedGraph V E) (S : Finset E) (e : E) : Finset E :=
  S.filter (turn G e)

private def shut (G : PairedGraph V E) (S U : Finset E) : Prop :=
  ∀ e ∈ S, ∀ f ∈ U, turn G e f → f ∈ S

private theorem smallClosed (G : PairedGraph V E) (U : Finset E)
    (hu : U.Nonempty) (hs : ∀ e ∈ U, ∃ f ∈ U, turn G e f) :
    ∃ S : Finset E, S.Nonempty ∧ S ⊆ U ∧ shut G S U ∧
      (∀ e ∈ S, ∃ f ∈ S, turn G e f) ∧ (∀ e ∈ S, ∃ f ∈ S, turn G f e) := by
  let R := U.powerset.filter (fun S => S.Nonempty ∧ shut G S U)
  have hr : U ∈ R := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hu,
    fun _ _ _ h _ => h⟩
  obtain ⟨S, hS, hmin⟩ := R.exists_min_image Finset.card ⟨U,hr⟩
  obtain ⟨hsub,hn,hc⟩ := mem_filter.mp hS
  have sub := mem_powerset.mp hsub
  have nextStep (e) (he : e ∈ S) : ∃ f ∈ S, turn G e f := by
    obtain ⟨f, hf, ht⟩ := hs _ (sub he)
    exact ⟨f, hc e he f hf ht, ht⟩
  let T := S.filter (fun e => ∃ f ∈ S, turn G f e)
  have hT : T ∈ R := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans (filter_subset _ S) sub),?_,?_⟩
    · obtain ⟨e,he⟩ := hn
      obtain ⟨f,hf,ht⟩ := nextStep e he
      exact ⟨f,mem_filter.mpr ⟨hf,e,he,ht⟩⟩
    · intro e he f hf ht
      have h := (mem_filter.mp he).1
      exact mem_filter.mpr ⟨hc _ h _ hf ht,e,h,ht⟩
  have te : T = S := eq_of_subset_of_card_le (filter_subset _ S) (hmin _ hT)
  exact ⟨S,hn,sub,hc,nextStep, fun e he => (mem_filter.mp (show e ∈ T by rwa [te])).2⟩

private noncomputable def closureEdges (G : PairedGraph V E) (S : Finset E) : Finset E :=
  S ∪ S.image G.opposite

private theorem closedRev (G : PairedGraph V E) (S : Finset E) (e : E)
    (he : e ∈ closureEdges G S) : G.opposite e ∈ closureEdges G S := by
  rcases mem_union.mp he with h | h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  obtain ⟨f,hf,rfl⟩ := mem_image.mp h
  rw [G.opposite_involutive f]
  exact mem_union_left _ hf

private theorem minDegree (G : PairedGraph V E) (S : Finset E)
    (hs : ∀ e ∈ S, ∃ f ∈ S, turn G e f) (hp : ∀ e ∈ S, ∃ f ∈ S, turn G f e)
    (v : V) (hv : v ∈ (closureEdges G S).image G.source) :
    2 ≤ (fan G (closureEdges G S) v).card := by
  obtain ⟨e, he, rfl⟩ := mem_image.mp hv
  apply Finset.one_lt_card.mpr
  refine ⟨e,mem_filter.mpr ⟨he,rfl⟩,?_⟩
  rcases mem_union.mp he with h | h
  · obtain ⟨f,hf,ht,hn⟩ := hp _ h
    exact ⟨G.opposite f,mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ hf),ht⟩,Ne.symm hn⟩
  obtain ⟨f,hf,ef⟩ := mem_image.mp h
  obtain ⟨g,hg,ht,hn⟩ := hs _ hf
  subst e
  exact ⟨g,mem_filter.mpr ⟨mem_union_left _ hg,ht.symm⟩,hn⟩

private theorem cutEdge (G : PairedGraph V E) (hc : G.connected) (W : Finset V)
    (hw : W.Nonempty) (h : ∃ v, v ∉ W) :
    ∃ e : E, G.source e ∈ W ∧ G.target e ∉ W := by
  by_contra! hn
  obtain ⟨a,ha⟩ := hc
  have stable (v : V) : a ∈ W ↔ v ∈ W := by
    have r := ha v
    induction r with
    | refl => exact Iff.rfl
    | @tail x y _ xy ih =>
      obtain ⟨e,rfl,rfl⟩ := xy
      refine ih.trans ⟨hn e,fun h => ?_⟩
      simpa only [PairedGraph.target,G.opposite_involutive e] using hn (G.opposite e) h
  obtain ⟨v,hv⟩ := hw
  obtain ⟨w,hw⟩ := h
  exact hw ((stable w).mp ((stable v).mpr hv))

private theorem dartWeight (G : PairedGraph V E) (U T : Finset E) (ht : T ⊆ U)
    (hf : ∀ e ∈ T, G.opposite e = e) :
    U.card + T.card ≤ 2 * (U.image (Quotient.mk G.edgePairSetoid)).card := by
  let q := Quotient.mk G.edgePairSetoid
  have su := sum_card_fiberwise_eq_card_filter U (U.image q) q
  have st := sum_card_fiberwise_eq_card_filter T (U.image q) q
  rw [filter_true_of_mem (fun i hi => mem_image_of_mem q hi)] at su
  rw [filter_true_of_mem (fun i hi => mem_image_of_mem q (ht hi))] at st
  rw [← su, ← st, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro b hb
  let F := T.filter (fun i => q i = b)
  by_cases hn : F.Nonempty
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨it,ib⟩ := mem_filter.mp hi
    have sub : ∀ S : Finset E, S.filter (fun j => q j = b) ⊆ {i} := by
      intro S j hj
      have h : j = i ∨ j = G.opposite i := Quotient.exact (ib.trans (mem_filter.mp hj).2.symm)
      rw [hf i it] at h
      exact mem_singleton.mpr (h.elim id id)
    simpa using Nat.add_le_add (card_le_card (sub U)) (card_le_card (sub T))
  · have h0 : (T.filter (fun i => q i = b)).card = 0 :=
      card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
    rw [h0,Nat.add_zero]
    obtain ⟨e,he,rfl⟩ := mem_image.mp hb
    have sub : U.filter (fun i => q i = q e) ⊆ {e,G.opposite e} := by
      intro x hx
      have t : x = e ∨ x = G.opposite e := Quotient.exact ((mem_filter.mp hx).2.symm)
      simpa only [mem_insert,mem_singleton] using t
    exact (card_le_card sub).trans card_le_two

private theorem extraEdges [Fintype V] [Fintype E] (G : PairedGraph V E)
    (hc : G.connected) (W : Finset V) (J : Finset (Quotient G.edgePairSetoid))
    (hw : W.Nonempty) (hj : ∀ e, Quotient.mk G.edgePairSetoid e ∈ J → G.source e ∈ W) :
    J.card + Fintype.card V ≤ Nat.card (Quotient G.edgePairSetoid) + W.card := by
  by_cases hx : ∃ v, v ∉ W
  · obtain ⟨e,he,ht⟩ := cutEdge G hc W hw hx
    let q := Quotient.mk G.edgePairSetoid
    have hn : q e ∉ J := by
      intro t
      have eq : q e = q (G.opposite e) := Quotient.sound (Or.inr rfl)
      have hh : q (G.opposite e) ∈ J := eq ▸ t
      exact ht (hj _ hh)
    have h' : ∀ f, q f ∈ insert (q e) J → G.source f ∈ insert (G.target e) W := by
      intro f hf
      rcases mem_insert.mp hf with u | u
      · have z : f = e ∨ f = G.opposite e := Quotient.exact u.symm
        rcases z with rfl | rfl
        · exact mem_insert_of_mem he
        · exact mem_insert_self _ _
      · exact mem_insert_of_mem (hj f u)
    have hi := extraEdges G hc (insert (G.target e) W) (insert (q e) J)
      (insert_nonempty _ _) h'
    rw [card_insert_of_notMem ht,card_insert_of_notMem hn] at hi
    omega
  · push Not at hx
    have w : W = univ := eq_univ_iff_forall.mpr hx
    rw [w,card_univ]
    exact Nat.add_le_add_right (by rw [Nat.card_eq_fintype_card]; exact card_le_univ _) _
termination_by Fintype.card V - W.card
decreasing_by
  have := card_le_univ (insert (G.target e) W)
  rw [card_insert_of_notMem ht] at this ⊢
  omega

private theorem loopCount [Fintype V] [Fintype E] (G : PairedGraph V E)
    (hc : G.connected) (T : Finset E) (v : V)
    (h : ∀ e ∈ T, G.source e = v ∧ G.opposite e = e) :
    (T.card : ℝ) ≤ (G.order:ℝ)+1 := by
  let q := Quotient.mk G.edgePairSetoid
  have he : Set.InjOn q ↑T := by
    intro i hi j hj eq
    have h0 : j = i ∨ j = G.opposite i := Quotient.exact eq
    rw [(h _ hi).2] at h0
    exact (h0.elim id id).symm
  have ec : ∀ e, q e ∈ T.image q → G.source e ∈ ({v} : Finset V) := by
    intro e he
    obtain ⟨i,hi,hq⟩ := mem_image.mp he
    have ht : e = i ∨ e = G.opposite i := Quotient.exact hq
    rw [(h _ hi).2] at ht
    rw [ht.elim id id,(h _ hi).1]
    exact mem_singleton_self _
  have a := extraEdges G hc {v} (T.image q) (singleton_nonempty v) ec
  rw [card_image_of_injOn he,card_singleton] at a
  have t : (T.card : ℤ) ≤ G.order + 1 := by
    rw [PairedGraph.order,Nat.card_eq_fintype_card (α:=V)]
    omega
  exact_mod_cast t

private theorem degreePair [Fintype V] [Fintype E] (G : PairedGraph V E)
    (hc : G.connected) (U : Finset E) (hu : ∀ e ∈ U, G.opposite e ∈ U)
    (T : Finset E) (ht : T ⊆ U) (hf : ∀ e ∈ T, G.opposite e = e)
    (hd : ∀ v ∈ U.image G.source, 2 ≤ (fan G U v).card)
    (v w : V) (hv : v ∈ U.image G.source) (hw : w ∈ U.image G.source) (ne : v ≠ w) :
    ((fan G U v).card : ℤ) + (fan G U w).card + T.card ≤ 2 * G.order + 4 := by
  let W := U.image G.source
  let q := Quotient.mk G.edgePairSetoid
  have hj : ∀ e, q e ∈ U.image q → G.source e ∈ W := by
    intro e he
    obtain ⟨f,hf,hq⟩ := mem_image.mp he
    have h : e = f ∨ e = G.opposite f := Quotient.exact hq
    rcases h with rfl | rfl
    · exact mem_image_of_mem _ hf
    · exact mem_image_of_mem _ (hu _ hf)
  have h1 := extraEdges G hc W (U.image q) ⟨v,hv⟩ hj
  have h2 := dartWeight G U T ht hf
  have h3 : (∑ a ∈ W, (fan G U a).card) = U.card := by
    rw [show (∑ a ∈ W, (fan G U a).card) = _ from sum_card_fiberwise_eq_card_filter U W G.source]
    rw [filter_true_of_mem (fun i hi => mem_image_of_mem _ hi)]
  have hwa : w ∈ W.erase v := mem_erase.mpr ⟨Ne.symm ne,hw⟩
  have h4 : (∑ _ ∈ (W.erase v).erase w, (2 : ℕ)) ≤
      ∑ a ∈ (W.erase v).erase w, (fan G U a).card :=
    sum_le_sum (fun i hi => hd i (mem_of_mem_erase (mem_of_mem_erase hi)))
  rw [sum_const,smul_eq_mul,card_erase_of_mem hwa,card_erase_of_mem hv] at h4
  rw [← add_sum_erase _ _ hv, ← add_sum_erase _ _ hwa] at h3
  unfold PairedGraph.order
  rw [Nat.card_eq_fintype_card (α:=V)]
  change U.card + T.card ≤ 2 * (U.image q).card at h2
  dsimp only [W] at h1 h3 h4
  omega

private theorem walkSum [Fintype E] (G : PairedGraph V E) (u : E → ℂ) (e : E) :
    (G.nonbacktracking *ᵥ u) e = ∑ f ∈ afterE G univ e, u f := by
  simp only [Matrix.mulVec,dotProduct,PairedGraph.nonbacktracking,afterE,turn,
    ite_mul,one_mul,zero_mul,sum_filter]
  apply sum_congr rfl
  intro a _
  have h (p : Prop) (d d' : Decidable p) (x y : ℂ) :
      @ite ℂ p d x y = @ite ℂ p d' x y := by rw [Subsingleton.elim d d']
  exact h _ _ _ _ _

private theorem supportStep [Fintype E] (G : PairedGraph V E) (u : E → ℂ)
    (z : ℂ) (hz : z ≠ 0) (hv : G.nonbacktracking *ᵥ u = z • u)
    (e : E) (he : u e ≠ 0) :
    ∃ f ∈ univ.filter (fun i => u i ≠ 0), turn G e f := by
  by_contra! hn
  have h : (G.nonbacktracking *ᵥ u) e = 0 := by
    rw [walkSum]
    refine sum_eq_zero (fun f hf => ?_)
    by_contra hu
    exact hn _ (mem_filter.mpr ⟨mem_univ _,hu⟩) (mem_filter.mp hf).2
  rw [hv,Pi.smul_apply,smul_eq_mul] at h
  exact (mul_ne_zero hz he) h

private theorem stepIneq [Fintype E] (G : PairedGraph V E) (S : Finset E) (u : E → ℂ)
    (z : ℂ) (hv : G.nonbacktracking *ᵥ u = z • u)
    (hc : shut G S (univ.filter (fun i => u i ≠ 0))) (e : E) (he : e ∈ S) :
    ‖z‖ * ‖u e‖ ≤ ∑ a ∈ afterE G S e, ‖u a‖ := by
  have h : (∑ a ∈ afterE G S e, u a) = (G.nonbacktracking *ᵥ u) e := by
    rw [walkSum]
    refine sum_subset (filter_subset_filter _ (subset_univ S)) ?_
    intro a ha ht
    have hw := (mem_filter.mp ha).2
    by_contra hne
    exact ht (mem_filter.mpr ⟨hc _ he _ (mem_filter.mpr ⟨mem_univ _,hne⟩) hw,hw⟩)
  rw [← norm_mul, ← smul_eq_mul, ← Pi.smul_apply, ← hv, ← h]
  exact norm_sum_le _ _

private theorem fanBound (G : PairedGraph V E) (S : Finset E) (e : E)
    (he : e ∈ S) :
    (afterE G S e).card + 1 ≤ (fan G (closureEdges G S) (G.target e)).card := by
  have sub : insert (G.opposite e) (afterE G S e) ⊆ fan G (closureEdges G S) (G.target e) := by
    intro f hf
    rcases mem_insert.mp hf with rfl | t
    · exact mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ he),rfl⟩
    obtain ⟨h,ht,hn⟩ := mem_filter.mp t
    exact mem_filter.mpr ⟨mem_union_left _ h,ht.symm⟩
  have hn : G.opposite e ∉ afterE G S e := fun h => (mem_filter.mp h).2.2 rfl
  simpa only [card_insert_of_notMem hn] using card_le_card sub

private theorem nextCount [Fintype V] [Fintype E] (G : PairedGraph V E)
    (hc : G.connected) (S : Finset E)
    (hs : ∀ e ∈ S, ∃ f ∈ S, turn G e f) (hp : ∀ e ∈ S, ∃ f ∈ S, turn G f e)
    (e f : E) (he : e ∈ S) (hf : f ∈ afterE G S e)
    (hne : G.source f ≠ G.target f) (T : Finset E) (ht : T ⊆ afterE G S e)
    (ht' : ∀ i ∈ T, G.opposite i = i) :
    ((afterE G S e).card : ℝ) + (afterE G S f).card + T.card ≤ 2 * ((G.order : ℝ) + 1) := by
  obtain ⟨hf',hturn,hn⟩ := mem_filter.mp hf
  have hw (x) (hx : x ∈ S) : G.target x ∈ (closureEdges G S).image G.source :=
    mem_image_of_mem _ (closedRev G S x (mem_union_left _ hx))
  have ht'' : T ⊆ closureEdges G S := fun i hi => mem_union_left _ (mem_filter.mp (ht hi)).1
  have hj := degreePair G hc _ (closedRev G S) T ht'' ht' (minDegree G S hs hp)
    _ _ (hw e he) (hw f hf') (hturn ▸ hne : G.target e ≠ G.target f)
  have ha := fanBound G S e he
  have hb := fanBound G S f hf'
  have q : ((afterE G S e).card : ℤ) + (afterE G S f).card + T.card ≤ 2 * (G.order + 1) := by omega
  exact_mod_cast q

private theorem peakWithLoops {a b t x y z R : ℝ} (hx : 0 < x) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hr : t ≤ R)
    (hx1 : z*x ≤ t*x + a*y) (hy1 : z*y ≤ b*x) (h : a+t+b+t ≤ 2 * R) :
    z ≤ R := by
  by_contra! hlt
  have h₁ : (z-t)*z ≤ a*b := by
    apply le_of_mul_le_mul_right _ hx
    linarith only [mul_le_mul_of_nonneg_left hx1 hz, mul_le_mul_of_nonneg_left hy1 ha]
  have h₂ : a*b ≤ (R-t)^2 := by
    nlinarith only [sq_nonneg (a-b),
      mul_self_le_mul_self (add_nonneg ha hb) (show a+b ≤ 2*(R-t) by linarith)]
  nlinarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr (le_trans hr hlt.le)) ht,
    mul_pos (sub_pos.mpr hlt) (show 0 < z+R-2*t by linarith)]

private noncomputable def spectrumSet [Fintype E] (G : PairedGraph V E) : Set ℝ :=
  insert 0 {r | ∃ (z : ℂ) (f : E → ℂ), f ≠ 0 ∧ G.nonbacktracking *ᵥ f = z • f ∧ r = ‖z‖}

private theorem spectrumBound [Fintype V] [Fintype E] (G : PairedGraph V E)
    (hc : G.connected) (loop : ∀ e, G.source e = G.target e → G.opposite e = e) :
    ∀ x ∈ spectrumSet G, x ≤ max 0 ((G.order:ℝ)+1) := by
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | ⟨z,u,hu,hvu,rfl⟩
  · exact le_max_left _ _
  by_cases hz : z = 0
  · rw [hz,norm_zero]
    exact le_max_left _ _
  let U := univ.filter (fun i => u i ≠ 0)
  have ne : U.Nonempty := by
    by_contra h
    apply hu
    funext e
    by_contra ht
    exact h ⟨e,mem_filter.mpr ⟨mem_univ _, ht⟩⟩
  obtain ⟨S,ns,ss,sh,hs,hp⟩ := smallClosed G U ne
    (fun e he => supportStep G u z hz hvu e (mem_filter.mp he).2)
  obtain ⟨e,he,hm⟩ := S.exists_max_image (fun i => ‖u i‖) ns
  let T := (afterE G S e).filter (fun i => G.opposite i = i)
  let N := afterE G S e \ T
  have ht : T ⊆ afterE G S e := filter_subset _ _
  have ht' (i) (hi : i ∈ T) := (mem_filter.mp hi).2
  have h₀ := loopCount G hc T (G.target e)
    (fun i hi => ⟨(mem_filter.mp (ht hi)).2.1.symm,ht' i hi⟩)
  have hsum := stepIneq G S u z hvu sh _ he
  rw [← sum_sdiff ht, add_comm] at hsum
  have tbound : (∑ i ∈ T, ‖u i‖) ≤ (T.card:ℝ)*‖u e‖ := by
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul T (fun i => ‖u i‖) ‖u e‖
      (fun i hi => hm _ (mem_filter.mp (ht hi)).1)
  have hp' : 0 < ‖u e‖ := norm_pos_iff.mpr (mem_filter.mp (ss he)).2
  apply le_max_of_le_right
  by_cases nh : N.Nonempty
  · obtain ⟨f,hf,hmf⟩ := N.exists_max_image (fun i => ‖u i‖) nh
    obtain ⟨hf0,hfT⟩ := mem_sdiff.mp hf
    have hne : G.source f ≠ G.target f := fun hh =>
      hfT (mem_filter.mpr ⟨hf0,loop _ hh⟩)
    have ha := hsum.trans (add_le_add tbound (sum_le_card_nsmul N _ _ hmf))
    have hb := (stepIneq G S u z hvu sh _ (mem_filter.mp hf0).1).trans
      (sum_le_card_nsmul _ _ _ (fun i hi => hm i (mem_filter.mp hi).1))
    rw [nsmul_eq_mul] at ha hb
    have hj := nextCount G hc S hs hp e f he hf0 hne T ht ht'
    refine peakWithLoops hp' (norm_nonneg z) (Nat.cast_nonneg N.card) (Nat.cast_nonneg _)
      (Nat.cast_nonneg T.card) h₀ ha hb ?_
    rw [← Nat.cast_add, show N.card + T.card = _ from card_sdiff_add_card_eq_card ht]
    exact hj
  · have nn : N = ∅ := not_nonempty_iff_eq_empty.mp nh
    change ‖z‖ * ‖u e‖ ≤ _ + ∑ i ∈ N, ‖u i‖ at hsum
    rw [nn, sum_empty, add_zero] at hsum
    exact (le_of_mul_le_mul_right (hsum.trans tbound) hp').trans h₀

private theorem specEstimate [Fintype V] [Fintype E] (G : PairedGraph V E)
    (hc : G.connected) (loop : ∀ e, G.source e = G.target e → G.opposite e = e) :
    G.irredRadius ≤ max 0 ((G.order:ℝ)+1) :=
  csSup_le (s := spectrumSet G) ⟨0,Set.mem_insert _ _⟩ (spectrumBound G hc loop)

private theorem halfOnly {d : ℕ} (G : PairedGraph V E) (h : realizable .nearMatchings d G)
    (e : E) : G.source e = G.target e → G.opposite e = e := by
  obtain ⟨n,p,hp,_,_,_,j,k,u,w⟩ := h
  intro he
  have he' := congrArg j he
  rw [PairedGraph.target, u, u, w] at he'
  apply k.injective
  rw [w]
  exact Prod.ext rfl he'.symm

private theorem orderMin (d : ℕ) (hd : 3 ≤ d) :
    ∀ q ∈ supercriticalOrders .nearMatchings d, ⌈Real.sqrt ((d:ℝ)-1)⌉ - 1 ≤ (q : ℤ) := by
  rintro q ⟨v,e,G,con,m,h,rfl⟩
  have ha : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have p := Real.sqrt_pos.mpr (sub_pos.mpr ha)
  have h0 := le_max_iff.mp (le_trans h (specEstimate G con (halfOnly G m)))
  have hi : ⌈Real.sqrt ((d:ℝ)-1)⌉ ≤ G.order + 1 := Int.ceil_le.mpr (by
    push_cast
    exact h0.resolve_left p.not_ge)
  omega

private def flipTwo : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private theorem flipTwice : Function.Involutive flipTwo := by
  intro i
  simp [flipTwo]

private theorem flipNe (i : Fin 2) : flipTwo i ≠ i := by
  fin_cases i <;> decide

private def book (k : ℕ) (a : Fin (k*2) ≃ Fin k × Fin 2) : PairedGraph (Fin 2) (Fin (k*2)) where
  source e := (a e).2
  opposite e := a.symm ((a e).1, flipTwo (a e).2)
  opposite_involutive := by
    intro e
    simp only [a.apply_symm_apply,flipTwice _,Prod.mk.eta,a.symm_apply_apply]

private theorem bookConnect (k : ℕ) (hk : 0 < k) (a : Fin (k*2) ≃ Fin k × Fin 2) :
    (book k a).connected := by
  refine ⟨0, fun v => ?_⟩
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    refine ⟨a.symm (⟨0,hk⟩,0), ?_, ?_⟩
    · simp [book]
    · simp [PairedGraph.target,book,flipTwo]

private def flipThree : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private theorem flipThreeInv : Function.Involutive flipThree := by
  intro i
  simp [flipThree]

private theorem flipSingle : ∃! i, flipThree i = i := by
  refine ⟨2, by decide, ?_⟩
  intro i h
  fin_cases i <;> first | rfl | (revert h; decide)

private def inc : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)
private theorem embedFlip (v : Fin 2) : inc (flipTwo v) = flipThree (inc v) := by
  fin_cases v <;> decide

private theorem bookReal {k d : ℕ} (hd : k ≤ d) (a : Fin (k*2) ≃ Fin k × Fin 2) :
    realizable .nearMatchings d (book k a) := by
  let g : Fin (k*2) → Fin d × Fin 3 := fun e => (Fin.castLE hd (a e).1,inc (a e).2)
  have gi : Function.Injective g := by
    intro i j h
    apply a.injective
    apply Prod.ext
    · exact Fin.ext (congrArg (fun p : Fin d × Fin 3 => p.1.val) h)
    · exact inc.injective (congrArg (fun r : Fin d × Fin 3 => r.2) h)
  refine ⟨3, fun _ => flipThree, fun _ => flipThreeInv, by decide, ⟨1,rfl⟩,
    fun _ => flipSingle, inc, ⟨g,gi⟩, fun _ => rfl, ?_⟩
  intro e
  change g (a.symm ((a e).1, flipTwo (a e).2)) = ((g e).1,flipThree (g e).2)
  simp [g,embedFlip]

private theorem bookOrder (k : ℕ) (a : Fin (k*2) ≃ Fin k × Fin 2) :
    (book k a).order = (k : ℤ) - 2 := by
  let q := Quotient.mk (book k a).edgePairSetoid
  let f := fun i : Fin k => q (a.symm (i,0))
  have inj : Function.Injective f := by
    intro i j h
    have p : a.symm (j,0) = a.symm (i,0) ∨ a.symm (j,0) =
        (book k a).opposite (a.symm (i,0)) := Quotient.exact h
    rcases p with p | p <;>
      simpa only [book,a.apply_symm_apply] using
        (congrArg Prod.fst (congrArg a p)).symm
  have surj : Function.Surjective f := by
    intro b
    obtain ⟨e,rfl⟩ := Quotient.mk_surjective b
    obtain ⟨⟨i,j⟩,rfl⟩ := a.symm.surjective e
    refine ⟨i,?_⟩
    apply Quotient.sound
    change a.symm (i,j) = a.symm (i,0) ∨ a.symm (i,j) =
        (book k a).opposite (a.symm (i,0))
    fin_cases j
    · exact Or.inl rfl
    · right
      simp [book,flipTwo]
  have eq := Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)
  rw [PairedGraph.order,← eq]
  simp

private theorem fanMem (G : PairedGraph V E) (v : V) (U : Finset E) (e : E) :
    e ∈ fan G U v ↔ e ∈ U ∧ G.source e = v := mem_filter

private theorem bookFan (k : ℕ) (a : Fin (k*2) ≃ Fin k × Fin 2) (v : Fin 2) :
    (fan (book k a) univ v).card = k := by
  refine Eq.trans ?_ (show (univ : Finset (Fin k)).card = k by simp)
  symm
  refine card_bij (fun i _ => a.symm (i,v)) ?_ ?_ ?_
  · intro i _
    exact (fanMem _ _ _ _).mpr ⟨mem_univ _, by simp [book]⟩
  · intro i _ j _ h
    exact congrArg Prod.fst (a.symm.injective h)
  · intro e he
    have h : (a e).2 = v := ((fanMem _ _ _ _).mp he).2
    exact ⟨(a e).1,mem_univ _,by rw [← h,Prod.mk.eta,a.symm_apply_apply]⟩

private theorem fanNext (G : PairedGraph V E) [Fintype E] (e : E) :
    (afterE G univ e).card = (fan G univ (G.target e)).card - 1 := by
  have h : afterE G univ e = (fan G univ (G.target e)).erase (G.opposite e) := by
    ext f
    simp [afterE,turn,fan,eq_comm,and_comm]
  rw [h,card_erase_of_mem]
  exact mem_filter.mpr ⟨mem_univ _,rfl⟩

private theorem bookRadius (k : ℕ) (a : Fin ((k+1)*2) ≃ Fin (k+1) × Fin 2) :
    (k:ℝ) ≤ (book (k+1) a).irredRadius := by
  let G := book (k+1) a
  have bound : BddAbove (spectrumSet G) :=
    ⟨max 0 ((G.order:ℝ)+1), fun _ hx => spectrumBound G (bookConnect _ (Nat.succ_pos _) a)
      (halfOnly G (bookReal le_rfl a)) _ hx⟩
  have ev : G.nonbacktracking *ᵥ (fun _ => (1:ℂ)) = (k:ℂ) • (fun _ => (1:ℂ)) := by
    funext e
    rw [walkSum,sum_const,nsmul_eq_mul,fanNext,bookFan]
    simp
  apply le_csSup bound
  exact Set.mem_insert_of_mem _ ⟨k,fun _ => 1,by
    intro h
    have he := congrFun h (a.symm (⟨0,Nat.succ_pos _⟩,0))
    exact one_ne_zero he, ev, by simp⟩

theorem solution : Audit.A9224.claim_57 := by
  intro d hd
  refine ⟨?_,orderMin d hd⟩
  let x := (d:ℝ)-1
  have hx : 1 ≤ x := by
    have a : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    unfold x
    linarith
  have hs : Real.sqrt x ≤ x := by
    have t : 0 ≤ x := by linarith
    nlinarith [Real.sq_sqrt t,Real.sqrt_nonneg x]
  let k := ⌈Real.sqrt x⌉₊
  have hk : k ≤ d-1 := by
    apply Nat.ceil_le.mpr
    rwa [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
  let a : Fin ((k+1)*2) ≃ Fin (k+1) × Fin 2 := finProdFinEquiv.symm
  refine ⟨2,(k+1)*2,book (k+1) a,bookConnect _ (by omega) a,
    bookReal (show k+1 ≤ d by omega) a,(Nat.le_ceil _).trans (bookRadius k a),?_⟩
  rw [bookOrder,Nat.cast_add,Nat.cast_one]
  have hz : (k:ℤ) = ⌈Real.sqrt ((d:ℝ)-1)⌉ := Int.natCast_ceil_eq_ceil (Real.sqrt_nonneg x)
  omega

end Sub.S10995
