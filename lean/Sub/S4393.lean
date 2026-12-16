import Audit.A4292
import Audit.A4292s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4393

open Audit.A4292.Friedman0405020LateReadback Audit.A4292.Friedman0405020TangleReadback
open Finset Filter MeasureTheory Matrix
open Audit.A4292s3 hiding adjacency
open scoped Classical Topology ENNReal

local instance obsSpace (n : ℕ) : MeasurableSpace (ObservedGraph n) :=
  Audit.A4292.observedMeasurable n

local instance obsSgl (n : ℕ) : MeasurableSingletonClass (ObservedGraph n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem obs_eq {n : ℕ} {E : Type} [Fintype E] (G : PairedGraph (Fin n) E) :
    observedAdjacency (observeGraph G) = adjacency G := by
  ext i j
  simp only [observedAdjacency,observeGraph,adjacency]
  congr 2
  ext e
  simp only [mem_filter]

theorem regular_observation {n d : ℕ} {E : Type} [Fintype E] (G : PairedGraph (Fin n) E)
    (deg : ∀ v, ∑ w, adjacency G v w = (d:ℝ)) : observedDRegular (observeGraph G) d := by
  refine ⟨?_,?_,?_⟩
  · intro u v
    have h := (adjacencyHermitian G).apply v u
    rw [star_trivial] at h
    rw [←obs_eq] at h
    exact Nat.cast_injective (R:=ℝ) h
  · intro v
    apply Nat.cast_injective (R:=ℝ)
    rw [Nat.cast_sum]
    simp_rw [←obs_eq] at deg
    exact deg v
  · intro v
    let S := (outgoing G v).filter fun e => G.target e = v
    let T := (outgoing G v).filter fun e => G.opposite e = e
    have sm (e) : e ∈ S ↔ G.source e = v ∧ G.source (G.opposite e) = v := by
      unfold S
      rw [Finset.mem_filter]
      simp [outgoing,PairedGraph.target]
    have tm (e) : e ∈ T ↔ G.source e = v ∧ G.opposite e = e := by
      simp [T,outgoing]
    have sub : T ⊆ S := by
      intro e he
      rw [tm] at he
      rw [sm,he.2]
      exact ⟨he.1,he.1⟩
    change T.card ≤ S.card ∧ Even (S.card-T.card)
    refine ⟨card_le_card sub,?_⟩
    rw [←card_sdiff_of_subset sub,even_iff_two_dvd,←ZMod.natCast_eq_zero_iff]
    have h : (∑ _e ∈ S \ T, (1 : ZMod 2)) = 0 := by
      refine sum_involution (fun e _ => G.opposite e) (fun _ _ => by decide) ?_ ?_
        (fun e _ => G.opposite_involutive e)
      · intro e he _
        rw [Finset.mem_sdiff,sm,tm] at he
        exact fun fix => he.2 ⟨he.1.1,fix⟩
      · intro e he
        rw [Finset.mem_sdiff,sm,tm] at he ⊢
        rw [G.opposite_involutive]
        exact ⟨And.symm he.1,fun r => he.2 ⟨he.1.1,r.2.symm⟩⟩
    simpa using h

theorem perm_cell {n d : ℕ} (g : Fin (d/2) → Equiv.Perm (Fin n)) (u w : Fin n) : adjacency (permutationGraph g) u w =
    ∑ j, ((if g j u = w then 1 else 0) + if g j w = u then 1 else 0 : ℝ) := by
  let H := permutationGraph g
  have goal : adjacency H u w = ((↑((univ.filter fun e =>
      H.source e = u ∧ H.target e = w).card)) : ℝ) := by
    unfold adjacency
    congr 2
    ext e
    simp only [outgoing,mem_filter,mem_univ,true_and]
  rw [sum_add_distrib]
  rw [goal,← sum_boole]
  rw [Fintype.sum_prod_type]
  simp only [H,Fintype.sum_bool,PairedGraph.target,permutationGraph,Bool.not_true,
    Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
  rw [sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type,add_comm]
  have inner (u w : Fin n) (j : Fin (d/2)) :
      (∑ x : Fin n, if x = u ∧ g j x = w then (1 : ℝ) else 0) =
        if g j u = w then 1 else 0 := by simp [ite_and]
  congr 1
  · exact sum_congr rfl (fun j _ => inner u w j)
  · refine sum_congr rfl (fun j _ => ?_)
    simp_rw [and_comm]
    exact inner w u j

theorem parity_sum {n d : ℕ} (g : Fin (d/2) → Equiv.Perm (Fin n)) (he : Even d)
    (v : Fin n) : ∑ w, adjacency (permutationGraph g) v w = (d:ℝ) := by
  have h : 2 * (d/2) = d := by have := Nat.even_iff.mp he; omega
  simp_rw [perm_cell (d:=d) g]
  rw [sum_comm]
  have one (j : Fin (d/2)) : (∑ w, ((if g j v = w then 1 else 0) +
      if g j w = v then 1 else 0 : ℝ)) = 2 := by
    rw [sum_add_distrib]
    simp_rw [← (g j).eq_symm_apply (x:=v)]
    norm_num
  simp_rw [one]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
  exact_mod_cast h

theorem cyclic_match {n : ℕ} (p : Equiv.Perm (Fin (n+2))) :
    isFullCycle p ↔ p.IsCycle ∧ ∀ x, p x ≠ x := by
  constructor
  · intro h
    have a (x) : p x ≠ x := by
      intro hfix
      obtain ⟨y,hy⟩ := exists_ne x
      obtain ⟨k,hk⟩ := h x y
      exact hy (hk.symm.trans (Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hfix k))
    refine ⟨⟨0,a _,?_⟩,a⟩
    intro y _
    obtain ⟨k,hk⟩ := h 0 y
    exact ⟨(k:ℤ),by simpa using hk⟩
  · rintro ⟨h,a⟩ x y
    obtain ⟨k,_,_,hk⟩ := (h.sameCycle (a x) (a y)).exists_pow_eq p
    exact ⟨k,hk⟩

theorem match_adjacency {n d : ℕ} (g : Fin d → Equiv.Perm (Fin n))
    (h : ∀ i, Function.Involutive (g i)) :
    adjacency (matchingGraph g h) = Matrix.of (fun x y => ∑ i, if g i x = y then 1 else 0) := by
  ext u v
  let H := matchingGraph g h
  have goal : adjacency H u v = ((↑((univ.filter fun e =>
      H.source e = u ∧ H.target e = v).card)) : ℝ) := by
    unfold adjacency
    congr 2
    ext e
    simp only [outgoing,mem_filter,mem_univ,true_and]
  rw [Matrix.of_apply,goal,← sum_boole,Fintype.sum_prod_type]
  simp [H,PairedGraph.target,matchingGraph,ite_and]

theorem uniform_compat {T : Type} [Fintype T] (U V P Q : T → Prop)
    (ok : ∀ x, U x ↔ V x) (ev : ∀ x, U x → (P x ↔ Q x)) :
    uniformOf U P = uniformOf V Q := by
  unfold uniformOf
  have h : U = V := funext fun x => propext (ok x)
  subst V
  dsimp only
  rw [filter_congr (s := univ.filter U) (p:=P) (q:=Q) (fun x hx => ev x (mem_filter.mp hx).2)]

theorem match_sum {n d : ℕ} (g : Fin d → Equiv.Perm (Fin n)) (h : ∀ i, Function.Involutive (g i))
    (v : Fin n) : ∑ w, adjacency (matchingGraph g h) v w = (d:ℝ) := by
  rw [match_adjacency]
  simp only [Matrix.of_apply]
  rw [sum_comm]
  simp

def modelIndex (m : Model) : Fin 4 := match m with
  | .permutations => 0
  | .cyclicPermutations => 1
  | .matchings => 2
  | .nearMatchings => 3

def degreeFits (m : Model) (d : ℕ) :=
  m = .permutations ∨ m = .cyclicPermutations → Even d

def realizes (m : Model) (d n : ℕ) (j : Fin 4) : Prop :=
  ∃ draw : Trial (n+2) d j → ObservedGraph (n+2),
    (∀ g, admissible (d:=d) (j:=j) g → observedDRegular (draw g) d ∧
      observedAdjacency (draw g) = Audit.A4292s3.adjacency (d:=d) (j:=j) g) ∧
    ∀ A : Set (ObservedGraph (n+2)), referenceProbability m d n A =
      uniformOf (admissible (d:=d) (j:=j)) (fun g => draw g ∈ A)

noncomputable def matchDraw {n d : ℕ} (g : Fin d → Equiv.Perm (Fin n)) : ObservedGraph n :=
  if h : ∀ i, Function.Involutive (g i) then observeGraph (matchingGraph g h)
  else ⟨0,fun _ => 0⟩

theorem realizes_all (m : Model) (d n : ℕ) (he : degreeFits m d) : realizes m d n (modelIndex m) := by
  cases m with
  | permutations =>
    change realizes .permutations d n 0
    refine ⟨fun g => observeGraph (permutationGraph g),?_,?_⟩
    · intro g _
      refine ⟨regular_observation _ (parity_sum g (he (by simp))),?_⟩
      rw [obs_eq]
      ext u v
      rw [perm_cell (d:=d)]
      simp [Audit.A4292s3.adjacency]
    · intro A
      unfold referenceProbability
      refine uniform_compat _ _ _ _ ?_ (fun _ _ => Iff.rfl)
      intro g
      simp [admissible]
  | cyclicPermutations =>
    change realizes .cyclicPermutations d n 1
    refine ⟨fun g => observeGraph (permutationGraph g),?_,?_⟩
    · intro g _
      refine ⟨regular_observation _ (parity_sum g (he (by simp))),?_⟩
      rw [obs_eq]
      ext u v
      rw [perm_cell (d:=d)]
      simp [Audit.A4292s3.adjacency]
    · intro A
      unfold referenceProbability
      refine uniform_compat _ _ _ _ ?_ (fun _ _ => Iff.rfl)
      intro g
      simp [admissible,cyclic_match]
  | matchings =>
    change realizes .matchings d n 2
    refine ⟨matchDraw,?_,?_⟩
    · intro g hg
      have h : ∀ i, Function.Involutive (g i) := fun i => ((hg i).2 (by decide)).1
      simp only [matchDraw,dite_eq_left h]
      refine ⟨regular_observation _ (match_sum g h),?_⟩
      rw [obs_eq,match_adjacency]
      ext u v
      simp [Audit.A4292s3.adjacency]
    · intro A
      unfold referenceProbability
      refine uniform_compat _ _ _ _ ?_ ?_
      · intro g
        simp [admissible,Finset.card_eq_zero,Finset.filter_eq_empty_iff,forall_and]
      · intro g hg
        change _ ↔ matchDraw (d:=d) g ∈ A
        rw [matchDraw,dite_eq_left hg.1]
        exact ⟨fun ⟨_,w⟩ => w,fun w => ⟨hg.1,w⟩⟩
  | nearMatchings =>
    change realizes .nearMatchings d n 3
    refine ⟨matchDraw,?_,?_⟩
    · intro g hg
      have h : ∀ i, Function.Involutive (g i) := fun i => ((hg i).2 (by decide)).1
      simp only [matchDraw,dite_eq_left h]
      refine ⟨regular_observation _ (match_sum g h),?_⟩
      rw [obs_eq,match_adjacency]
      ext u v
      simp [Audit.A4292s3.adjacency]
    · intro A
      unfold referenceProbability
      refine uniform_compat _ _ _ _ ?_ ?_
      · intro g
        simp [admissible,Finset.card_eq_one_iff_existsUnique,forall_and]
      · intro g hg
        change _ ↔ matchDraw (d:=d) g ∈ A
        rw [matchDraw,dite_eq_left hg.1]
        exact ⟨fun ⟨_,w⟩ => w,fun w => ⟨hg.1,w⟩⟩

theorem sample_law {X Y : Type} [Fintype X] (ok : X → Prop) (draw : X → Y)
    (ne : ∃ g, ok g) : ∃ p : PMF Y,
    (∀ y ∈ p.support, ∃ x, ok x ∧ draw x = y) ∧
    ∀ Q : Set Y, (p.toOuterMeasure Q).toReal = uniformOf ok (fun x => draw x ∈ Q) := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSingletonClass X := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let W := univ.filter ok
  have hp : 0 < W.card := card_pos.mpr (by simpa [W,Finset.Nonempty] using ne)
  let μ := Measure.uniformOfFinset W
  have hfull : μ W = 1 := by
    unfold μ
    rw [Measure.uniformOfFinset_apply]
    simp [ENNReal.div_self (by positivity : (W.card : ℝ≥0∞) ≠ 0) (by simp)]
  let _ : IsProbabilityMeasure μ := ⟨by
    unfold μ
    rw [Measure.uniformOfFinset_apply]
    simp [ENNReal.div_self (by positivity : (W.card : ℝ≥0∞) ≠ 0) (by simp)]⟩
  refine ⟨μ.toPMF.map draw,?_,?_⟩
  · intro y hy
    rw [PMF.support_map] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    have hw : μ.toPMF.support ⊆ (W:Set X) := by
      rw [←PMF.toMeasure_apply_eq_one_iff _ MeasurableSpace.measurableSet_top,Measure.toPMF_toMeasure]
      exact hfull
    exact ⟨x,(mem_filter.mp (hw hx)).2,rfl⟩
  · intro Q
    rw [PMF.toOuterMeasure_map_apply,←PMF.toMeasure_apply_eq_toOuterMeasure,Measure.toPMF_toMeasure]
    unfold μ
    rw [Measure.uniformOfFinset_apply,ENNReal.toReal_div]
    simp only [ENNReal.toReal_natCast,Set.mem_preimage,W,uniformOf]

def possible (d n : ℕ) (j : Fin 4) := ∃ g : Trial n d j, admissible (d:=d) (j:=j) g

theorem empty_mass {n d : ℕ} {j : Fin 4} (hn : ¬possible d n j) (P : AM n → Prop) :
    modelMass d j n P = 0 := by
  have emp : (univ.filter (admissible (n:=n) (d:=d) (j:=j))) = ∅ :=
    filter_eq_empty_iff.mpr (fun g _ w => hn ⟨g,w⟩)
  simp [modelMass,emp]

theorem underlying_reg {n d : ℕ} (g : ObservedGraph n) (h : observedDRegular g d) :
    regularAt (observedAdjacency g) d := by
  refine ⟨?_,fun x y => ⟨g.multiplicity x y,rfl⟩,?_⟩
  · ext u v
    simp [observedAdjacency,h.1 v u]
  · intro x
    unfold observedAdjacency
    exact_mod_cast h.2.1 x

theorem bad_iff {n d : ℕ} {ε : ℝ} (g : ObservedGraph (n+2)) (h : observedDRegular g d) :
    badSpectrum g (rootEdge d+ε) ↔ ¬goodAt (observedAdjacency g) d ε := by
  have hm := (underlying_reg g h).1
  constructor
  · rintro ⟨a,i,hi,hgt⟩ ⟨b,hb⟩
    exact hgt.not_ge (hb i hi.ne')
  · intro z
    refine ⟨hm,?_⟩
    by_contra hnone
    apply z
    refine ⟨hm,fun i hi => le_of_not_gt fun ht => ?_⟩
    exact hnone ⟨i,Nat.pos_of_ne_zero hi,ht⟩

theorem common_tail (m : Model) (d n : ℕ) (ε : ℝ) (he : degreeFits m d) :
    referenceProbability m d n {G | badSpectrum G (rootEdge d+ε)} =
    modelMass d (modelIndex m) (n+2) (fun A => ¬goodAt A d ε) := by
  obtain ⟨g,h,ev⟩ := realizes_all m d n he
  rw [ev]
  refine uniform_compat _ (admissible (d:=d) (j:=modelIndex m)) _
    (fun t => ¬goodAt (Audit.A4292s3.adjacency (d:=d) (j:=modelIndex m) t) d ε)
    (fun _ => Iff.rfl) ?_
  intro t ht
  rw [← (h t ht).2]
  exact bad_iff _ (h t ht).1

theorem obs_law {n d : ℕ} (m : Model) (he : degreeFits m d)
    (ne : possible d (n+2) (modelIndex m)) : ∃ μ : Measure (ObservedGraph (n+2)),
    (IsProbabilityMeasure μ ∧ μ {G | observedDRegular G d} = 1) ∧
      ∀ A, (μ A).toReal = referenceProbability m d n A := by
  obtain ⟨g,h,ev⟩ := realizes_all m d n he
  obtain ⟨p,sp,law⟩ := sample_law _ g ne
  refine ⟨p.toMeasure,⟨inferInstance,?_⟩,?_⟩
  · rw [PMF.toMeasure_apply_eq_toOuterMeasure,PMF.toOuterMeasure_apply_eq_one_iff]
    intro G hG
    obtain ⟨t,ht,rfl⟩ := sp G hG
    exact (h t ht).1
  · intro A
    rw [PMF.toMeasure_apply_eq_toOuterMeasure,law,ev]

theorem mat_law {n d : ℕ} (m : Model) (he : degreeFits m d)
    (ne : possible d (n+2) (modelIndex m)) : ∃ p : PMF (AM (n+2)),
    (∀ G ∈ p.support, regularAt G d) ∧
      ∀ P, mass p P = modelMass d (modelIndex m) (n+2) P := by
  obtain ⟨g,h,_⟩ := realizes_all m d n he
  obtain ⟨p,sp,law⟩ := sample_law _ (Audit.A4292s3.adjacency (d:=d) (j:=modelIndex m)) ne
  refine ⟨p,?_,?_⟩
  · intro G hG
    obtain ⟨t,ht,rfl⟩ := sp G hG
    rw [←(h t ht).2]
    exact underlying_reg _ (h t ht).1
  · intro P
    have e : mass p P = (p.toOuterMeasure {G | P G}).toReal := by
      rw [PMF.toOuterMeasure_apply]
      unfold mass
      congr 1
    rw [e,law]
    rfl

theorem mass_compl {n : ℕ} (p : PMF (AM n)) (P : AM n → Prop) :
    mass p (fun A => ¬P A) = 1 - mass p P := by
  let g (A) := if P A then p A else 0
  let b (A) := @ite ℝ≥0∞ (¬P A) (Classical.propDecidable _) (p A) 0
  have eq : (∑' A, b A) + (∑' A, g A) = 1 := by
    rw [←tsum_add,←p.tsum_coe]
    refine tsum_congr fun A => ?_
    by_cases h : P A <;> simp [b,g,h]
  have bfin : (∑' A, b A) ≠ ⊤ := by intro h; simp [h] at eq
  have gfin : (∑' A, g A) ≠ ⊤ := by intro h; simp [h] at eq
  apply eq_sub_of_add_eq
  change (∑' A, b A).toReal + (∑' A, g A).toReal = 1
  rw [← ENNReal.toReal_add bfin gfin,eq,ENNReal.toReal_one]

theorem flip_mass {d : ℕ} {ε : ℝ} {S : Set ℕ} {p : ∀ n, PMF (AM n)} :
    Tendsto (fun n => mass (p n) (fun A => goodAt A d ε)) (eventuallyOn S) (𝓝 1) ↔
    Tendsto (fun n => mass (p n) (fun A => ¬goodAt A d ε)) (eventuallyOn S) (𝓝 0) := by
  simp_rw [mass_compl]
  constructor
  · intro h
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub h
  · intro h
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub h

theorem in_domain (D : Set ℕ) : ∀ᶠ n in eventuallyOn D, n ∈ D :=
  (eventually_mem_principal D).filter_mono inf_le_right

theorem criterion {f : ℕ → ℝ} {D : Set ℕ} :
    Tendsto f (eventuallyOn D) (𝓝 0) ↔
    ∀ s ∈ 𝓝 (0:ℝ), ∃ N, ∀ n : ℕ, N ≤ n → n ∈ D → f n ∈ s := by
  simp only [tendsto_iff_forall_eventually_mem,eventuallyOn,eventually_inf_principal,eventually_atTop]

theorem on_tail {f : ℕ → ℝ} {D : Set ℕ} (P : ℕ → Prop)
    (z : ∀ n, ¬P n → f n = 0)
    (h : Tendsto f (eventuallyOn {n | n ∈ D ∧ P n}) (𝓝 0)) :
    Tendsto f (eventuallyOn D) (𝓝 0) := by
  refine criterion.mpr fun s hs => ?_
  obtain ⟨N,hN⟩ := criterion.mp h s hs
  refine ⟨N,fun n hn hd => ?_⟩
  by_cases hp : P n
  · exact hN n hn ⟨hd,hp⟩
  · rw [z n hp]
    exact mem_of_mem_nhds hs

def CoreStatement : Prop :=
  ∀ (d : ℕ) (ε : ℝ) (m : Model) (D : Set ℕ), 2 ≤ d → 0 < ε →
    (∀ n ∈ D, modelDomain m n) → degreeFits m d →
    Tendsto (fun n => modelMass d (modelIndex m) (n+2) (fun A => ¬goodAt A d ε)) (eventuallyOn D) (𝓝 0)

theorem graph_core : Audit.A4292.claim_3 ↔ CoreStatement := by
  constructor
  · intro h d ε m D hd he dom fit
    apply on_tail (fun n => possible d (n+2) (modelIndex m)) (fun _ no => empty_mass no _)
    let C := {n | n ∈ D ∧ possible d (n+2) (modelIndex m)}
    have aux (n : ℕ) : ∃ μ : Measure (ObservedGraph (n+2)), n ∈ C →
        (IsProbabilityMeasure μ ∧ μ {G | observedDRegular G d} = 1) ∧
          ∀ A, (μ A).toReal = referenceProbability m d n A := by
      by_cases hn : n ∈ C
      · obtain ⟨p,hp⟩ := obs_law m fit hn.2
        exact ⟨p,fun _ => hp⟩
      · exact ⟨0,fun e => (hn e).elim⟩
    choose L hL using aux
    have res := h d ε m C L hd he (fun n hn => dom n hn.1) fit
      (fun n hn => (hL n hn).1) (fun A ht =>
        ht.congr' ((in_domain C).mono fun n hn => ((hL n hn).2 (A n)).symm))
    apply res.congr'
    filter_upwards [in_domain C] with n hn
    exact ((hL n hn).2 _).trans (common_tail m d n ε fit)
  · intro h d ε m D L hd he dom fit _ hc
    apply hc (fun n => {G | badSpectrum G (rootEdge d+ε)})
    exact (h d ε m D hd he dom fit).congr (fun n =>
      (common_tail m d n ε fit).symm)

theorem shift_down {f : ℕ → ℝ} {D S : Set ℕ} (hs : ∀ n ∈ D, n+2 ∈ S)
    (h : Tendsto f (eventuallyOn S) (𝓝 0)) :
    Tendsto (fun n => f (n+2)) (eventuallyOn D) (𝓝 0) := by
  refine criterion.mpr fun s st => ?_
  obtain ⟨N,hN⟩ := criterion.mp h s st
  exact ⟨N,fun n hn hD => hN _ (by omega) (hs n hD)⟩

theorem shift_up {f : ℕ → ℝ} {S : Set ℕ}
    (h : Tendsto (fun n => f (n+2)) (eventuallyOn {n | n+2 ∈ S}) (𝓝 0)) :
    Tendsto f (eventuallyOn S) (𝓝 0) := by
  refine criterion.mpr fun s st => ?_
  obtain ⟨N,hN⟩ := criterion.mp h s st
  refine ⟨N+2,?_⟩
  intro n hn hs
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  exact hN k (by omega) hs

theorem valid_model {d : ℕ} {m : Model} {D : Set ℕ} (fit : degreeFits m d)
    (dom : ∀ n ∈ D, modelDomain m n) :
    valid d (modelIndex m) ((fun n => n+2) '' D) := by
  cases m <;> simp_all [valid,modelIndex,modelDomain,degreeFits]

theorem read_model {d : ℕ} {j : Fin 4} {S : Set ℕ} (v : valid d j S) :
    ∃ m, j = modelIndex m ∧ degreeFits m d ∧ ∀ n, n+2 ∈ S → modelDomain m n := by
  fin_cases j
  · exact ⟨.permutations,rfl,fun _ => v.1 (by decide),fun _ _ => trivial⟩
  · exact ⟨.cyclicPermutations,rfl,fun _ => v.1 (by decide),fun _ _ => trivial⟩
  · exact ⟨.matchings,rfl,by simp [degreeFits],fun n hn => v.2.1 rfl _ hn⟩
  · exact ⟨.nearMatchings,rfl,by simp [degreeFits],fun n hn => v.2.2 rfl _ hn⟩

theorem mat_core : Audit.A4292s3.claim_1 ↔ CoreStatement := by
  constructor
  · intro h d ε m D hd he dom fit
    apply on_tail (fun n => possible d (n+2) (modelIndex m)) (fun _ no => empty_mass no _)
    let C := {n | n ∈ D ∧ possible d (n+2) (modelIndex m)}
    let S : Set ℕ := (fun n => n+2) '' C
    have aux (n : ℕ) : ∃ p : PMF (AM n), n ∈ S →
        (∀ G ∈ p.support, regularAt G d) ∧
        ∀ P, mass p P = modelMass d (modelIndex m) n P := by
      by_cases hn : n ∈ S
      · obtain ⟨k,hk,rfl⟩ := hn
        obtain ⟨p,hp⟩ := mat_law m fit hk.2
        exact ⟨p,fun _ => hp⟩
      · exact ⟨PMF.pure 0,fun e => (hn e).elim⟩
    choose p hp using aux
    have v : valid d (modelIndex m) S := valid_model (D:=C) fit (fun n hn => dom n hn.1)
    have r := h ε he d hd S p (fun n hn => (hp n hn).1)
      ⟨modelIndex m,v,fun P ht =>
        ht.congr' ((in_domain S).mono fun n hn => ((hp n hn).2 (P n)).symm)⟩
    refine shift_down (S:=S) (f:=fun n => modelMass d (modelIndex m) n (fun A => ¬goodAt A d ε))
      (fun n hn => ⟨n,hn,rfl⟩) ?_
    exact (flip_mass.mp r).congr' ((in_domain S).mono fun n hn => (hp n hn).2 _)
  · intro h ε he d hd S p _ hdom
    obtain ⟨j,v,hj⟩ := hdom
    obtain ⟨m,rfl,fit,dom⟩ := read_model v
    refine flip_mass.mpr (hj (fun _ A => ¬goodAt A d ε) (shift_up ?_))
    exact h d ε m _ hd he dom fit

theorem solution : Audit.A4292.claim_3 ↔ Audit.A4292s3.claim_1 :=
  graph_core.trans mat_core.symm

end Sub.S4393
