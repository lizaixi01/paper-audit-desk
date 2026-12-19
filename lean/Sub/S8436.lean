import Mathlib
import Audit.A4292

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8436

open Audit.A4292

open Audit.A4292.Friedman0405020TangleReadback
open Finset
open scoped Classical

variable {V E : Type}

-- Contract a non-loop edge. The new vertices omit its source and
-- the new arcs omit the edge in both directions.
private noncomputable def mergeVertex (u v : V) (h : u ≠ v) (x : V) : {w : V // w ≠ u} :=
  if hx : x = u then ⟨v,h.symm⟩ else ⟨x,hx⟩

private lemma merge_onto {u v : V} (h : u ≠ v) : Function.Surjective (mergeVertex u v h) := by
  intro x
  exact ⟨x.val,by simp [mergeVertex,x.property]⟩

private lemma merge_rule {u v : V} (h : u ≠ v) (x y : V) :
    mergeVertex u v h x = mergeVertex u v h y ↔
    x = y ∨ x = u ∧ y = v ∨ x = v ∧ y = u := by
  by_cases hx : x = u <;> by_cases hy : y = u <;>
    simp [mergeVertex,hx,hy]
  grind

private abbrev keep (G : PairedGraph V E) (e : E) :=
  {b : E // b ≠ e ∧ b ≠ G.opposite e}

private def reversed (G : PairedGraph V E) (e : E) (d : keep G e) : keep G e :=
  ⟨G.opposite d.val,fun h => d.property.2
    ((G.opposite_involutive d.val).symm.trans (congrArg G.opposite h)),
    fun h => d.property.1 (G.opposite_involutive.injective h)⟩

private noncomputable def shrink (G : PairedGraph V E) (e : E) (h : G.source e ≠ G.target e) :
    PairedGraph {w : V // w ≠ G.source e} (keep G e) where
  source d := mergeVertex _ _ h (G.source d.val)
  opposite := reversed G e
  opposite_involutive d := Subtype.ext (G.opposite_involutive d.val)

private lemma fold_witness (G : PairedGraph V E) (e : E) (h : G.source e ≠ G.target e) :
    G.foldDeletion (shrink G e h) (G.source e) (G.target e) e := by
  refine ⟨mergeVertex _ _ h,Equiv.refl _,merge_onto h,merge_rule h,fun _ => rfl,?_⟩
  exact fun _ _ he => Subtype.ext he.symm

private lemma fold_connected {G : PairedGraph V E} (hG : G.connected)
    {e : E} (h : G.source e ≠ G.target e) : (shrink G e h).connected := by
  let H := shrink G e h
  let q := mergeVertex _ _ h
  have step (x y : V) (hxy : G.adjacent x y) : Relation.ReflTransGen H.adjacent (q x) (q y) := by
    obtain ⟨f,rfl,rfl⟩ := hxy
    by_cases hf : f = e
    · subst f
      have he := (merge_rule h (G.source e) (G.target e)).mpr (.inr (.inl ⟨rfl,rfl⟩))
      change q (G.source e) = q (G.target e) at he
      rw [he]
    by_cases hg : f = G.opposite e
    · subst f
      have he : q (G.source (G.opposite e)) = q (G.target (G.opposite e)) := by
        apply (merge_rule h _ _).mpr
        exact .inr (.inr ⟨rfl,congrArg G.source (G.opposite_involutive e)⟩)
      rw [he]
    exact .single ⟨⟨f,hf,hg⟩,rfl,rfl⟩
  obtain ⟨u,hu⟩ := hG
  refine ⟨q u,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := merge_onto h y
  have hx := hu x
  induction hx with
  | refl => exact .refl
  | tail hxy hy ih => exact ih.trans (step _ _ hy)

variable [Fintype E]

private lemma arc_bound (G : PairedGraph V E) :
    Fintype.card E ≤ 2*Nat.card (Quotient G.edgePairSetoid) := by
  let Q := Quotient G.edgePairSetoid
  let f := fun p : Q × Bool => if p.2 then G.opposite p.1.out else p.1.out
  have hf : Function.Surjective f := by
    intro e
    let a : Q := Quotient.mk G.edgePairSetoid e
    have he : e = a.out ∨ e = G.opposite a.out := Quotient.exact a.out_eq
    rcases he with h|h
    · exact ⟨(a,false),h.symm⟩
    exact ⟨(a,true),h.symm⟩
  have hc := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,
    Nat.card_eq_fintype_card (α := E),mul_comm] at hc
  exact hc

private lemma bouquet_radius (G : PairedGraph V E) [Subsingleton V] [Nonempty E] :
    G.irredRadius = (Fintype.card E:ℝ)-1 := by
  have he : (1:ℝ) ≤ Fintype.card E := by
    exact_mod_cast (show 1 ≤ Fintype.card E from Fintype.card_pos)
  apply G.irredRadius_of_positive_vector _ (by linarith) (fun _ => 1) (by intro; norm_num)
  intro i
  have hall : univ.filter (fun j => G.target i = G.source j ∧ G.opposite i ≠ j) =
      univ.erase (G.opposite i) := by
    ext j
    simp only [mem_filter,mem_erase,mem_univ,true_and,and_true,ne_comm (a := j),
      Subsingleton.elim (G.target i) (G.source j)]
  unfold PairedGraph.rowWeighted
  rw [← sum_filter,hall,sum_const,nsmul_eq_mul,mul_one,mul_one,
    card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub Fintype.card_pos,Nat.cast_one]

private lemma nonempty_arcs {G : PairedGraph V E} (hr : 0 < G.irredRadius) : Nonempty E := by
  by_contra h
  have hempty : IsEmpty E := not_nonempty_iff.mp h
  have hz : G.irredRadius ≤ 0 := by
    apply csSup_le
    · exact ⟨0,Set.mem_insert _ _⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|⟨z,f,hf,_⟩
    · exact le_rfl
    exact (hf (funext (fun e => isEmptyElim e))).elim
  exact hr.not_ge hz

private lemma size_keep (G : PairedGraph V E) {e : E} (h : G.source e ≠ G.target e) :
    Fintype.card (keep G e) + 2 = Fintype.card E := by
  have hn : e ≠ G.opposite e := fun h' => h (congrArg G.source h')
  have hs : univ.filter (fun b => b ≠ e ∧ b ≠ G.opposite e) = univ \ {e,G.opposite e} := by
    ext; simp
  unfold keep
  rw [Fintype.card_subtype,hs]
  have hc := card_sdiff_add_card_eq_card (subset_univ ({e,G.opposite e} : Finset E))
  simpa [hn] using hc

private lemma size_drop [Fintype V] (u : V) : Fintype.card {x // x ≠ u} + 1 = Fintype.card V := by
  have hs : univ.filter (fun x => x ≠ u) = univ.erase u := by ext; simp
  rw [Fintype.card_subtype,hs,card_erase_add_one (mem_univ u),card_univ]

-- The directed arc count loses two and the vertex count loses one at
-- each step. No realizability hypothesis is needed in the induction.
private lemma radius_order (folding : claim_50) (k : ℕ)
    (V E : Type) [Fintype V] [Fintype E] (G : PairedGraph V E)
    (hk : Fintype.card V = k) (hc : G.connected) (hp : 0 < G.irredRadius) :
    G.irredRadius ≤ (Fintype.card E:ℝ) - 2*(Fintype.card V:ℝ) + 1 := by
  induction k using Nat.strong_induction_on generalizing V E with
  | ind k ih =>
    by_cases h : ∃ e, G.source e ≠ G.target e
    · obtain ⟨e,he⟩ := h
      let H := shrink G e he
      have hr : G.irredRadius ≤ H.irredRadius := folding _ _ _ _ G H e he (fold_witness _ _ he)
      have h1 := size_drop (G.source e)
      have h2 := size_keep G he
      have hs := ih _ (by omega : Fintype.card {x // x ≠ G.source e} < k)
        _ _ H rfl (fold_connected hc he) (hp.trans_le hr)
      have hv : (Fintype.card {x // x ≠ G.source e}:ℝ)+1 = Fintype.card V := by exact_mod_cast h1
      have ha : (Fintype.card (keep G e):ℝ)+2 = Fintype.card E := by exact_mod_cast h2
      exact hr.trans (hs.trans (by linarith))
    push Not at h
    obtain ⟨u,hu⟩ := hc
    have hall (x : V) : x = u := by
      have hx := hu x
      induction hx with
      | refl => rfl
      | tail _ ha hi =>
        obtain ⟨d,hd,hd'⟩ := ha
        exact hd'.symm.trans ((h d).symm.trans (hd.trans hi))
    have _ : Subsingleton V := ⟨fun x y => (hall x).trans (hall y).symm⟩
    have _ := nonempty_arcs hp
    rw [bouquet_radius, Fintype.card_eq_one_iff.mpr ⟨u,hall⟩,Nat.cast_one]
    linarith

private lemma critical_bound (folding : claim_50) {d : ℕ} (hd : 4 ≤ d) [Fintype V]
    (G : PairedGraph V E) (hc : G.connected) (hs : G.supercritical d) :
    ⌈(Real.sqrt ((d:ℝ)-1)+1)/2⌉-1 ≤ G.order := by
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < G.irredRadius :=
    (Real.sqrt_pos.mpr (by linarith : (0:ℝ) < d-1)).trans_le hs
  have hu := radius_order folding _ _ _ G rfl hc hp
  have he : (Fintype.card E:ℝ) ≤ 2*Nat.card (Quotient G.edgePairSetoid) := by
    exact_mod_cast arc_bound G
  have hn : Real.sqrt ((d:ℝ)-1) ≤ G.irredRadius := hs
  unfold PairedGraph.order
  rw [Nat.card_eq_fintype_card (α := V),sub_le_iff_le_add,Int.ceil_le]
  push_cast
  linarith

-- The witness uses one vertex and m whole loops with distinct permutation labels.
private def bouquet {e m : ℕ} (a : Fin e ≃ Fin m × Bool) : PairedGraph (Fin 1) (Fin e) where
  source _ := 0
  opposite i := a.symm ((a i).1,!(a i).2)
  opposite_involutive i := by simp

private lemma bouquet_connect {e m : ℕ} (a : Fin e ≃ Fin m × Bool) :
    (bouquet a).connected := by
  refine ⟨0,?_⟩
  intro i
  rw [Subsingleton.elim i 0]

private lemma bouquet_order {e m : ℕ} (a : Fin e ≃ Fin m × Bool) :
    (bouquet a).order ≤ (m:ℤ)-1 := by
  let G := bouquet a
  let f := fun i : Fin m => Quotient.mk G.edgePairSetoid (a.symm (i,false))
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨j,rfl⟩ := Quotient.exists_rep q
    obtain ⟨⟨i,b⟩,rfl⟩ := a.symm.surjective j
    refine ⟨i,Quotient.sound ?_⟩
    change a.symm (i,b) = a.symm (i,false) ∨
      a.symm (i,b) = G.opposite (a.symm (i,false))
    cases b <;> simp [G,bouquet]
  have hn := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_fin] at hn
  change (Nat.card (Quotient G.edgePairSetoid):ℤ) - Nat.card (Fin 1) ≤ _
  rw [Nat.card_fin, Nat.cast_one]
  omega

private lemma bouquet_real {d m e : ℕ} (a : Fin e ≃ Fin m × Bool) (hm : m ≤ d/2) :
    realizable .permutations d (bouquet a) := by
  let p : Fin (d/2) → Equiv.Perm (Fin 1) := fun _ => Equiv.refl _
  let t := fun i : Fin e => ((Fin.castLE hm (a i).1,(0:Fin 1)),(a i).2)
  have ht : Function.Injective t := by
    intro i j he
    apply a.injective
    exact Prod.ext (Fin.ext (congrArg (fun z => z.1.1.val) he)) (congrArg (fun z : (Fin (d/2) × Fin 1) × Bool => z.2) he)
  refine ⟨1,p,by decide,Function.Embedding.refl _,⟨t,ht⟩,?_,?_⟩
  · exact fun _ => Subsingleton.elim _ _
  intro i
  change t ((bouquet a).opposite i) = (permutationGraph p).opposite (t i)
  simp [t,bouquet,permutationGraph]

private lemma least_order (folding : claim_50) : claim_52 := by
  intro d hd he
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  let z := ⌈(Real.sqrt ((d:ℝ)-1)+1)/2⌉
  have hz : 0 < z := Int.ceil_pos.mpr (by positivity)
  let m := z.toNat
  have hzm : (m:ℤ) = z := Int.toNat_of_nonneg hz.le
  have hp : 0 < m := by omega
  have hm : m ≤ d/2 := by
    have h0 := Real.sq_sqrt (by linarith : (0:ℝ) ≤ d-1)
    have h1 : Real.sqrt ((d:ℝ)-1)+1 ≤ d := by nlinarith
    have h2 : (2:ℝ)*((d/2:ℕ):ℝ) = d := by
      exact_mod_cast Nat.mul_div_cancel' he.two_dvd
    have h3 : z ≤ ((d/2:ℕ):ℤ) := Int.ceil_le.mpr (by rw [Int.cast_natCast]; linarith)
    omega
  refine ⟨?_,?_⟩
  · let a : Fin (2*m) ≃ Fin m × Bool := Fintype.equivOfCardEq (by simp [mul_comm])
    have _ : Nonempty (Fin (2*m)) := ⟨⟨0,by omega⟩⟩
    have hc := bouquet_connect a
    have hs : (bouquet a).supercritical d := by
      unfold PairedGraph.supercritical
      rw [bouquet_radius,Fintype.card_fin]
      have hh : (Real.sqrt ((d:ℝ)-1)+1)/2 ≤ ((m:ℤ):ℝ) := by rw [hzm]; exact Int.le_ceil _
      push_cast at hh ⊢
      linarith
    refine ⟨1,2*m,bouquet a,hc,bouquet_real a hm,hs,
      le_antisymm ?_ (critical_bound folding hd _ hc hs)⟩
    exact (bouquet_order a).trans (by rw [hzm])
  rintro r ⟨v,e,G,hc,_,hs,rfl⟩
  exact critical_bound folding hd G hc hs

open Audit.A4292.Friedman0405020LateReadback
open scoped Matrix Matrix.Norms.Operator

private noncomputable def outgoing (G : PairedGraph V E) (x : E → ℝ) (u : V) :=
  ∑ a, if G.source a = u then x a else 0

private def subWeight (G : PairedGraph V E) (x : E → ℝ) (r : ℝ) :=
  ∀ i, r*x i + x (G.opposite i) ≤ outgoing G x (G.target i)

private lemma row_total (G : PairedGraph V E) (x : E → ℝ) (i : E) :
    (∑ j, (arcCount67 G i j:ℝ)*x j) + x (G.opposite i) = outgoing G x (G.target i) := by
  have hm : x (G.opposite i) = ∑ j, if j = G.opposite i then x j else 0 := by simp
  rw [hm,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j = G.opposite i
  · subst j
    simp [arcCount67,nonbacktrackingStep,PairedGraph.target]
  by_cases ht : G.source j = G.target i
  · simp [arcCount67,nonbacktrackingStep,ht,h,Ne.symm h]
  simp [arcCount67,nonbacktrackingStep,ht,h,Ne.symm ht]

private lemma to_subWeight {G : PairedGraph V E} {x : E → ℝ} {r : ℝ}
    (h : ∀ i, r*x i ≤ ∑ j, (arcCount67 G i j:ℝ)*x j) : subWeight G x r := by
  intro i
  rw [← row_total]
  exact add_le_add_left (h i) _

private lemma weight_lower {G : PairedGraph V E} {x : E → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hx : ∀ i, 0 ≤ x i) (hp : ∃ i, 0 < x i) (h : subWeight G x r) :
    r ≤ G.irredRadius := by
  have ht (i) : r*x i ≤ ∑ j, (arcCount67 G i j:ℝ)*x j := by
    apply le_of_add_le_add_right (a := x (G.opposite i))
    rw [row_total]
    exact h i
  rw [irredRadius67]
  refine radiusLower67 _ r hr ?_
  intro k _
  simpa only [arcCount_complex67] using subsolutionNorm67 (arcCount67 G) x hx hp r hr ht k

-- If the eigenvalue modulus is below one, use its support indicator.
-- Every nonzero coordinate has a nonzero permitted successor.
private lemma from_eigen (G : PairedGraph V E) (z : ℂ) (v : E → ℂ) (hz : z ≠ 0)
    (hv : v ≠ 0) (he : G.nonbacktracking *ᵥ v = z • v) :
    ∃ (r : ℝ) (x : E → ℝ), 1 ≤ r ∧ ‖z‖ ≤ r ∧
      (∀ i, 0 ≤ x i) ∧ (∃ i, 0 < x i) ∧ subWeight G x r := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  change v j ≠ 0 at hj
  have h := absEigenCount67 G z v he
  by_cases hlt : 1 ≤ ‖z‖
  · exact ⟨‖z‖,fun i => ‖v i‖,hlt,le_rfl,fun i => norm_nonneg _,⟨j,norm_pos_iff.mpr hj⟩,
      to_subWeight h⟩
  let x := fun i => if v i = 0 then (0:ℝ) else 1
  have hx (i) : 0 ≤ x i := by unfold x; split <;> norm_num
  refine ⟨1,x,le_of_eq rfl,le_of_not_ge hlt,hx,⟨j,by simp [x,hj]⟩,to_subWeight ?_⟩
  intro i
  have hnn (a : E) (_ : a ∈ univ) : 0 ≤ (arcCount67 G i a : ℝ)*x a :=
    mul_nonneg (Nat.cast_nonneg _) (hx a)
  by_cases h0 : v i = 0
  · rw [show x i = 0 by simp [x,h0],mul_zero]
    exact sum_nonneg hnn
  have hpos := (mul_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr h0)).trans_le (h i)
  have hex : ∃ a, 0 < (arcCount67 G i a : ℝ)*‖v a‖ := by
    by_contra! h
    exact hpos.not_ge (sum_nonpos fun a _ => h a)
  obtain ⟨a,ha⟩ := hex
  have hn : v a ≠ 0 := by intro hv; simp [hv] at ha
  have he' : arcCount67 G i a ≠ 0 := by intro h; simp [h] at ha
  apply le_trans _ (single_le_sum hnn (mem_univ a))
  simp only [x,ite_eq_right hn,ite_eq_right h0,mul_one]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr he'

variable {W F : Type} [Fintype F]

private noncomputable def route (G : PairedGraph V E) (q : V → W) (x : E → ℝ) (z : W) :=
  ∑ a, if q (G.source a) = z then x a else 0

private lemma route_one (G : PairedGraph V E) (q : V → W)
    {x : E → ℝ} (hx : ∀ i, 0 ≤ x i) (z : V) : outgoing G x z ≤ route G q x (q z) := by
  apply sum_le_sum
  intro i _
  by_cases h : G.source i = z
  · simp [h]
  rw [ite_eq_right h]
  split <;> simp [hx]

private lemma route_two (G : PairedGraph V E) {q : V → W}
    {x : E → ℝ} (hx : ∀ i, 0 ≤ x i) {u v : V} (hn : u ≠ v) (he : q u = q v) :
    outgoing G x u + outgoing G x v ≤ route G q x (q u) := by
  unfold outgoing
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hu : G.source i = u
  · simp [hu,hn]
  by_cases hv : G.source i = v
  · simp [hv,hn.symm,he]
  rw [ite_eq_right hu,ite_eq_right hv,add_zero]
  split <;> simp [hx]

private lemma route_retained (G : PairedGraph V E) (H : PairedGraph W F) (q : V → W)
    {e : E} (hne : e ≠ G.opposite e) (a : keep G e ≃ F)
    (hs : ∀ i, H.source (a i) = q (G.source i.val)) (x : E → ℝ)
    (he : x e = 0) (he' : x (G.opposite e) = 0) (z : W) :
    outgoing H (fun i => x (a.symm i).val) z = route G q x z := by
  unfold outgoing route
  rw [← Equiv.sum_comp a,splitArcSum67 G e hne]
  simp only [hs,Equiv.symm_apply_apply,he,he',ite_self,add_zero]

-- Place the forward mass on the surviving arc. Its reverse will carry
-- the residual outgoing mass of the common source divided by the rate.
private noncomputable def redirected (G : PairedGraph V E) (e f : E)
    (x : E → ℝ) (b : ℝ) (i : E) :=
  x i - (if i = e then x e else 0) - (if i = G.opposite e then x (G.opposite e) else 0) +
    (if i = f then x e else 0) + (if i = G.opposite f then b-x (G.opposite f) else 0)

private lemma route_delta (G : PairedGraph V E) (q : V → W) (e f : E) (x : E → ℝ)
    (b : ℝ) (hs : G.source e = G.source f) (ht : q (G.target e) = q (G.target f))
    (z : W) :
    route G q (redirected G e f x b) z = route G q x z +
      if q (G.target e) = z then b-x (G.opposite e)-x (G.opposite f) else 0 := by
  let w := fun i d => if q (G.source i) = z then d else (0:ℝ)
  have h (i : E) : w i (redirected G e f x b i) =
      w i (x i) - (if i = e then w e (x e) else 0) -
      (if i = G.opposite e then w (G.opposite e) (x (G.opposite e)) else 0) +
      (if i = f then w f (x e) else 0) +
      (if i = G.opposite f then w (G.opposite f) (b-x (G.opposite f)) else 0) := by
    have wa (u v : ℝ) : w i (u+v) = w i u+w i v := by unfold w; split <;> simp
    have ws (u v : ℝ) : w i (u-v) = w i u-w i v := by unfold w; split <;> simp
    have wi (j : E) (d : ℝ) : w i (if i=j then d else 0) = if i=j then w j d else 0 := by
      by_cases h : i = j <;> simp [h,w]
    simp only [redirected,wa,ws,wi]
  change (∑ i, w i (redirected G e f x b i)) = (∑ i, w i (x i)) + _
  simp only [h,sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  unfold w
  unfold PairedGraph.target at ht ⊢
  rw [hs,ht]
  split_ifs <;> ring

private lemma residual_mass {G : PairedGraph V E} {e f : E} (he : e ≠ f)
    (hs : G.source e = G.source f) {x : E → ℝ} (hx : ∀ a, 0 ≤ x a) :
    x e + x f ≤ outgoing G x (G.source e) := by
  let F := fun i => if G.source i = G.source e then x i else 0
  have heq : ∑ i ∈ ({e,f} : Finset E), F i = x e+x f := by rw [sum_pair he]; simp [F,hs]
  rw [← heq]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => by unfold F; split <;> simp [hx])

private lemma fold_weight (G : PairedGraph V E) (H : PairedGraph W F)
    (e f : E) (hs : G.source e = G.source f) (he : G.target e ≠ G.source e)
    (hf : G.target f ≠ G.source e) (hn : G.target e ≠ G.target f)
    (q : V → W) (a : keep G e ≃ F)
    (hq : q (G.target e) = q (G.target f))
    (honly : ∀ z, q (G.target e) = q z → z = G.target e ∨ z = G.target f)
    (hsource : ∀ i, H.source (a i) = q (G.source i.val))
    (hopp : ∀ i j, j.val = G.opposite i.val → H.opposite (a i) = a j)
    (x : E → ℝ) (r : ℝ) (hr : 1 ≤ r) (hx : ∀ i, 0 ≤ x i)
    (hpos : ∃ i, 0 < x i) (hw : subWeight G x r) : r ≤ H.irredRadius := by
  have hr0 : 0 < r := by linarith
  have hef : e ≠ f := fun h => hn (congrArg G.target h)
  have hee : e ≠ G.opposite e := fun h => he (congrArg G.source h.symm)
  have hff : f ≠ G.opposite f := fun h => hf ((congrArg G.source h.symm).trans hs.symm)
  have hef' : e ≠ G.opposite f := fun h => hf (congrArg G.source h.symm)
  have hfe' : f ≠ G.opposite e := fun h => he ((congrArg G.source h.symm).trans hs.symm)
  have hrev : G.opposite e ≠ G.opposite f := G.opposite_involutive.injective.ne hef
  let b := (outgoing G x (G.source e)-x e-x f)/r
  have hb : 0 ≤ b := div_nonneg (by linarith [residual_mass hef hs hx]) hr0.le
  have hbr : r*b+x e+x f = outgoing G x (G.source e) := by
    unfold b
    rw [mul_div_cancel₀ _ hr0.ne']
    ring
  let X := redirected G e f x b
  have Xe : X e = 0 := by simp [X,redirected,hee,hef,hef']
  have Xer : X (G.opposite e) = 0 := by simp [X,redirected,hee.symm,hfe'.symm,hrev]
  have Xf : X f = x f+x e := by simp [X,redirected,hef.symm,hfe',hff]
  have Xfr : X (G.opposite f) = b := by
    simp [X,redirected,hef'.symm,hff.symm,hrev.symm]
  have same (i : keep G e) (h1 : i.val ≠ f) (h2 : i.val ≠ G.opposite f) : X i.val = x i.val := by
    simp [X,redirected,h1,h2,i.property.1,i.property.2]
  let y := fun i : F => X (a.symm i).val
  have hy (i : F) : 0 ≤ y i := by
    unfold y
    by_cases h1 : (a.symm i).val = f
    · rw [h1,Xf]; exact add_nonneg (hx _) (hx _)
    by_cases h2 : (a.symm i).val = G.opposite f
    · rwa [h2,Xfr]
    rw [same _ h1 h2]
    exact hx _
  have hsum (v : V) :
      outgoing H y (q v) = route G q x (q v) +
      if q (G.target e) = q v then b-x (G.opposite e)-x (G.opposite f) else 0 := by
    exact (route_retained G H q hee a hsource X Xe Xer _).trans (route_delta G q e f x b hs hq _)
  have hpe := hw (G.opposite e)
  have hpf := hw (G.opposite f)
  have hte : G.target (G.opposite e) = G.source e := congrArg G.source (G.opposite_involutive e)
  have htf : G.target (G.opposite f) = G.source e :=
    (congrArg G.source (G.opposite_involutive f)).trans hs.symm
  rw [hte,G.opposite_involutive] at hpe
  rw [htf,G.opposite_involutive] at hpf
  have hm : outgoing G x (G.target e) + outgoing G x (G.target f) +
      (b-x (G.opposite e)-x (G.opposite f)) ≤ outgoing H y (q (G.target e)) := by
    rw [hsum,ite_eq_left rfl]
    exact add_le_add_left (route_two G hx hn hq) _
  have hout (v : V) : outgoing G x v ≤ outgoing H y (q v) := by
    by_cases h : q (G.target e) = q v
    · rw [← h]
      rcases honly v h with h|h
      · rw [h]
        have he' : x (G.opposite e) ≤ b + x f := by
          apply le_of_mul_le_mul_left _ hr0
          linarith [mul_le_mul_of_nonneg_right hr (hx f)]
        linarith [hw f,mul_le_mul_of_nonneg_right hr (hx f)]
      rw [h]
      have hf' : x (G.opposite f) ≤ b + x e := by
        apply le_of_mul_le_mul_left _ hr0
        linarith [mul_le_mul_of_nonneg_right hr (hx e)]
      linarith [hw e,mul_le_mul_of_nonneg_right hr (hx e)]
    rw [hsum,ite_eq_right h,add_zero]
    exact route_one _ _ hx _
  have hypos : ∃ i, 0 < y i := by
    by_contra! h
    obtain ⟨i,hi⟩ := hpos
    have hy0 (j) : y j = 0 := le_antisymm (h j) (hy j)
    have hc := (hw i).trans (hout _)
    have hz : outgoing H y (q (G.target i)) = 0 := by simp [outgoing,hy0]
    linarith [hx (G.opposite i),mul_pos hr0 hi]
  apply weight_lower hr0.le hy hypos
  intro i
  obtain ⟨d,rfl⟩ := a.surjective i
  have ye (j : keep G e) : y (a j) = X j.val := by simp [y]
  have yo : H.opposite (a d) = a (reversed G e d) := hopp _ _ rfl
  have yt : H.target (a d) = q (G.target d.val) := by
    unfold PairedGraph.target
    rw [yo,hsource]
    rfl
  rw [yt,yo,ye,ye]
  change r*X d.val + X (G.opposite d.val) ≤ outgoing H y (q (G.target d.val))
  by_cases h1 : d.val = f
  · rw [h1,Xf,Xfr,← hq]
    linarith [hw e,hw f]
  by_cases h2 : d.val = G.opposite f
  · rw [h2,Xfr,G.opposite_involutive,Xf,htf]
    exact le_trans (le_of_eq (by linarith)) (hout (G.source e))
  have h3 : G.opposite d.val ≠ f := fun heq =>
    h2 ((G.opposite_involutive _).symm.trans (congrArg G.opposite heq))
  have h4 := G.opposite_involutive.injective.ne h1
  rw [same d h1 h2]
  have hs' : X (G.opposite d.val) = x (G.opposite d.val) := same (reversed G e d) h3 h4
  rw [hs']
  exact (hw d.val).trans (hout _)

omit [Fintype E] [Fintype F] in
private lemma reverse_deleted {G : PairedGraph V E} {H : PairedGraph W F}
    {u v : V} {e : E} (h : G.foldDeletion H u v (G.opposite e)) :
    G.foldDeletion H u v e := by
  obtain ⟨q,a,hq,hid,hs,ho⟩ := h
  let w : keep G e ≃ keep G (G.opposite e) := {
    toFun i := ⟨i.val,i.property.2,by rw [G.opposite_involutive]; exact i.property.1⟩
    invFun i := ⟨i.val,fun h => i.property.2 (h.trans (G.opposite_involutive e).symm),i.property.1⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  exact ⟨q,w.trans a,hq,hid,fun i => hs (w i),fun i j he => ho (w i) (w j) he⟩

omit [Fintype E] [Fintype F] in
private lemma reverse_merged {G : PairedGraph V E} {H : PairedGraph W F}
    {u v : V} {e : E} (h : G.foldDeletion H u v e) : G.foldDeletion H v u e := by
  obtain ⟨q,a,hq,hid,hs,ho⟩ := h
  exact ⟨q,a,hq,fun x y => (hid x y).trans (or_congr_right' (fun _ => or_comm)),hs,ho⟩

private lemma compare_fold {G : PairedGraph V E} {H : PairedGraph W F} (e f : E)
    (hs : G.source e = G.source f) (he : G.target e ≠ G.source e)
    (hf : G.target f ≠ G.source e) (hn : G.target e ≠ G.target f)
    (hdel : G.foldDeletion H (G.target e) (G.target f) e) :
    G.irredRadius ≤ H.irredRadius := by
  obtain ⟨q,a,_,heq,hsource,hopp⟩ := hdel
  have hq := (heq _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩) :
    G.target e = G.target f ∨ (G.target e = G.target e ∧ G.target f = G.target f) ∨
    (G.target e = G.target f ∧ G.target f = G.target e))
  have honly (z : V) (h : q (G.target e) = q z) : z = G.target e ∨ z = G.target f := by
    rcases (heq _ _).mp h with h|h|h
    · exact .inl h.symm
    · exact .inr h.2
    exact .inl h.2
  have h0 : 0 ≤ H.irredRadius := by rw [irredRadius67]; positivity
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  intro r hr
  rcases Set.mem_insert_iff.mp hr with rfl|⟨z,x,hx,h,rfl⟩
  · exact h0
  by_cases hz : z = 0
  · simpa [hz] using h0
  obtain ⟨r,w,hr,hle,hw,hpos,hsub⟩ := from_eigen G z x hz hx h
  exact hle.trans (fold_weight G H e f hs he hf hn q a hq honly hsource hopp w r hr hw hpos hsub)

theorem prove_claim_51 : Audit.A4292.claim_51 := by
  intro V E W F _ _ _ _ G H u v w e f drop huv huw hvw _ he he' hf hf' hd hp
  have hs := he.trans hf.symm
  have h1 : G.target e ≠ G.source e := by rwa [he',he]
  have h2 : G.target f ≠ G.source e := by rwa [hf',he]
  have h3 : G.target e ≠ G.target f := by rwa [he',hf']
  rw [← he',← hf'] at hp
  rcases hd with h|h|h|h <;> subst drop
  · exact compare_fold e f hs h1 h2 h3 hp
  · exact compare_fold e f hs h1 h2 h3 (reverse_deleted hp)
  · exact compare_fold f e hs.symm (by rwa [← hs]) (by rwa [← hs]) h3.symm
      (reverse_merged hp)
  exact compare_fold f e hs.symm (by rwa [← hs]) (by rwa [← hs]) h3.symm
    (reverse_deleted (reverse_merged hp))

theorem prove_claim_52 : Audit.A4292.claim_52 := least_order Audit.A4292.prove_claim_50

end Sub.S8436
