import Mathlib
import Audit.A9224

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11003

open Audit.A9224 Audit.A9224.Friedman0405020TangleReadback Finset
open scoped Classical BigOperators Matrix

def FoStep {V E : Type} (G : PairedGraph V E) (i j : E) : Prop :=
  G.target i = G.source j ∧ G.opposite i ≠ j

noncomputable def foArcs {V E : Type} [Fintype E] (G : PairedGraph V E) (U : Finset V) (x : V) : Finset E :=
  univ.filter (fun i => G.source i = x ∧ G.target i ∈ U)

noncomputable def foDeg {V E : Type} [Fintype E] (G : PairedGraph V E) (U : Finset V) (x : V) : ℕ :=
  (foArcs G U x).card

noncomputable def foFix {V E : Type} [Fintype E] (G : PairedGraph V E) (U : Finset V) (x : V) : ℕ :=
  ((foArcs G U x).filter fun i => G.opposite i = i).card

noncomputable def feWt {V E : Type} (G : PairedGraph V E) (e : E) : ℤ :=
  1 + if G.opposite e = e then 1 else 0

noncomputable def feInside {V E : Type} [Fintype E] (G : PairedGraph V E) (U : Finset V) :
    Finset E := univ.filter fun e => G.source e ∈ U ∧ G.target e ∈ U

noncomputable def feMass {V E : Type} [Fintype E] (G : PairedGraph V E) (U : Finset V) : ℤ :=
  (∑ e ∈ feInside G U, feWt G e) - 2*U.card

theorem feLocal {V E : Type} [Fintype E] (G : PairedGraph V E) (U : Finset V) :
    (∑ x ∈ U, ((foDeg G U x:ℤ) + foFix G U x - 2)) = feMass G U := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm (U.card:ℤ)]
  unfold feMass
  congr 1
  rw [← sum_fiberwise_of_maps_to (t := U) (g := G.source)
    (fun i hi => (mem_filter.mp hi).2.1) (feWt G)]
  refine sum_congr rfl fun x hx => ?_
  have hs : (feInside G U).filter (fun e => G.source e = x) = foArcs G U x := by
    ext e
    simp only [feInside,foArcs,mem_filter,mem_univ,true_and]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.symm ▸ hx,h.2⟩,h.1⟩⟩
  rw [hs]
  simp [feWt,sum_add_distrib,sum_boole,foDeg,foFix]

theorem feAll {V E : Type} [Fintype V] [Fintype E] (G : PairedGraph V E) :
    feMass G univ = 2 * G.order := by
  let Q := Quotient G.edgePairSetoid
  let f : E → Q := Quotient.mk G.edgePairSetoid
  let _ : Fintype Q := Fintype.ofFinite _
  have pair (a : Q) : (∑ e ∈ univ.filter (fun e => f e = a), feWt G e) = 2 := by
    obtain ⟨i,rfl⟩ := Quotient.exists_rep a
    have hm : (univ.filter fun e => f e = f i) = {i,G.opposite i} := by
      ext e
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      rw [eq_comm]
      exact Quotient.eq
    change (∑ e ∈ univ.filter (fun e => f e = f i), feWt G e) = 2
    rw [hm]
    by_cases h : G.opposite i = i
    · simp [h,feWt]
    · rw [sum_insert (by simpa using (Ne.symm h)), sum_singleton]
      simp [feWt,h,(Ne.symm h),G.opposite_involutive i]
  have hsum : (∑ e, feWt G e) = 2 * (Nat.card (Quotient G.edgePairSetoid) : ℤ) := by
    rw [← sum_fiberwise_of_maps_to (t := univ) (g := f) (fun _ _ => mem_univ _) (feWt G)]
    simp only [pair,sum_const,nsmul_eq_mul,card_univ]
    rw [mul_comm, Nat.card_eq_fintype_card]
  have hfull : feInside G univ = univ := by ext; simp [feInside]
  unfold feMass PairedGraph.order
  rw [hfull,hsum,card_univ,Nat.card_eq_fintype_card (α := V),mul_sub]

theorem feCross {V E : Type} (G : PairedGraph V E) (hc : G.connected)
    [Fintype V] (U : Finset V) (hne : U.Nonempty) (hu : U ≠ univ) :
    ∃ e, G.source e ∈ U ∧ G.target e ∉ U := by
  by_contra! h
  obtain ⟨r,hr⟩ := hc
  have step (x y : V) (hxy : G.adjacent x y) : x ∈ U ↔ y ∈ U := by
    obtain ⟨e,rfl,rfl⟩ := hxy
    refine ⟨h e,?_⟩
    intro ht
    have h' := h (G.opposite e) ht
    rwa [PairedGraph.target,G.opposite_involutive] at h'
  have reach (v : V) : r ∈ U ↔ v ∈ U := by
    induction hr v with
    | refl => rfl
    | tail _ he ih => exact ih.trans (step _ _ he)
  obtain ⟨u,hu'⟩ := hne
  exact hu (eq_univ_of_forall fun v => (reach v).mp ((reach u).mpr hu'))

theorem feIncrease {V E : Type} [Fintype E] (G : PairedGraph V E)
    (U : Finset V) (e : E) (hs : G.source e ∈ U) (ht : G.target e ∉ U) :
    feMass G U ≤ feMass G (insert (G.target e) U) := by
  let W := insert (G.target e) U
  have hs' : G.source e ∈ W := mem_insert_of_mem hs
  have ht' : G.target e ∈ W := mem_insert_self _ _
  have hi : G.opposite e ≠ e := by
    intro he
    exact ht (by rw [PairedGraph.target,he]; exact hs)
  have hsub : insert e (insert (G.opposite e) (feInside G U)) ⊆ feInside G W := by
    refine insert_subset (mem_filter.mpr ⟨mem_univ _,hs',ht'⟩) ?_
    refine insert_subset (mem_filter.mpr ⟨mem_univ _,ht',?_⟩) ?_
    · rwa [PairedGraph.target,G.opposite_involutive]
    · intro i h
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem h₁,mem_insert_of_mem h₂⟩
  have hin : e ∉ insert (G.opposite e) (feInside G U) := by
    intro h
    exact ht (mem_filter.mp ((mem_insert.mp h).resolve_left (Ne.symm hi))).2.2
  have hout : G.opposite e ∉ feInside G U :=
    fun h => ht (mem_filter.mp h).2.1
  have hsum := sum_le_sum_of_subset_of_nonneg (f := feWt G) hsub
    (fun i _ _ => by unfold feWt; split <;> norm_num)
  rw [sum_insert hin,sum_insert hout,show feWt G e = 1 by simp [feWt,hi],
    show feWt G (G.opposite e) = 1 by simp [feWt,G.opposite_involutive e,Ne.symm hi]] at hsum
  unfold feMass
  rw [card_insert_of_notMem ht,Nat.cast_add,Nat.cast_one]
  change _ ≤ (∑ i ∈ feInside G W, feWt G i) - 2*((U.card:ℤ)+1)
  linarith only [hsum]

theorem foCount {V E : Type} [Fintype V] [Fintype E] (G : PairedGraph V E) (hc : G.connected)
    (U : Finset V) (hne : U.Nonempty) :
    (∑ x ∈ U, ((foDeg G U x:ℤ) + foFix G U x - 2)) ≤ 2 * G.order := by
  let S := univ.filter (fun W : Finset V => U ⊆ W ∧ feMass G U ≤ feMass G W)
  have hu : U ∈ S := mem_filter.mpr ⟨mem_univ _,Subset.refl _,le_rfl⟩
  obtain ⟨W,hW,hmax⟩ := exists_max_image S card ⟨U,hu⟩
  obtain ⟨_,hsub,hbound⟩ := mem_filter.mp hW
  have hfull : W = univ := by
    by_contra h
    obtain ⟨e,hs,ht⟩ := feCross G hc W (hne.mono hsub) h
    have hmem : insert (G.target e) W ∈ S := mem_filter.mpr
      ⟨mem_univ _,hsub.trans (subset_insert _ _),hbound.trans (feIncrease G W e hs ht)⟩
    exact (not_le.mpr (card_lt_card (ssubset_insert ht))) (hmax _ hmem)
  rw [hfull,feAll] at hbound
  rw [feLocal]
  exact hbound

theorem foCore {V E : Type} [Fintype E] (G : PairedGraph V E) (f : E → ℝ)
    (hn : ∃ i, 0 < f i) (hs : ∀ i, 0 < f i → ∃ j, FoStep G i j ∧ 0 < f j) :
    ∃ (S : Finset E) (U : Finset V), S.Nonempty ∧ U.Nonempty ∧
    (∀ x ∈ U, 2 ≤ foDeg G U x) ∧
    (∀ i ∈ S, 0 < f i ∧ G.source i ∈ U ∧ G.target i ∈ U) ∧
    (∀ i ∈ S, ∀ j, FoStep G i j → 0 < f j → j ∈ S) := by
  classical
  let good (A : Finset E) := A.Nonempty ∧ (∀ i ∈ A, 0 < f i) ∧
    (∀ i ∈ A, ∀ j, FoStep G i j → 0 < f j → j ∈ A)
  have init : (univ.filter good).Nonempty := by
    obtain ⟨i,hi⟩ := hn
    refine ⟨univ.filter (fun j => 0 < f j),mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩⟩
    · exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ _ _ _ h => mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image _ Finset.card init
  obtain ⟨hnS,hp,hc⟩ := (mem_filter.mp hS).2
  let T := S.filter (fun j => ∃ i ∈ S, FoStep G i j)
  have ht : good T := by
    refine ⟨?_,fun i hi => hp i (mem_filter.mp hi).1,?_⟩
    · obtain ⟨i,hi⟩ := hnS
      obtain ⟨j,hij,hj⟩ := hs i (hp i hi)
      exact ⟨j,mem_filter.mpr ⟨hc i hi j hij hj,i,hi,hij⟩⟩
    · intro i hi j hij hj
      have h := (mem_filter.mp hi).1
      exact mem_filter.mpr ⟨hc i h j hij hj,i,h,hij⟩
  have he : T = S := eq_of_subset_of_card_le (filter_subset _ _)
    (hmin T (mem_filter.mpr ⟨mem_univ _,ht⟩))
  let U := S.image G.source
  have hsrc (i) (hi : i ∈ S) : G.source i ∈ U := mem_image_of_mem _ hi
  have htgt (i) (hi : i ∈ S) : G.target i ∈ U := by
    obtain ⟨j,hij,hj⟩ := hs i (hp i hi)
    exact mem_image.mpr ⟨j,hc i hi j hij hj,hij.1.symm⟩
  refine ⟨S,U,hnS,hnS.image _,?_,fun i hi => ⟨hp i hi,hsrc i hi,htgt i hi⟩,hc⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,hji⟩ := (mem_filter.mp (show i ∈ T from he.symm ▸ hi)).2
  have hi' : i ∈ foArcs G U (G.source i) :=
    mem_filter.mpr ⟨mem_univ _,rfl,htgt i hi⟩
  have hj' : G.opposite j ∈ foArcs G U (G.source i) := by
    refine mem_filter.mpr ⟨mem_univ _,hji.1,?_⟩
    rw [PairedGraph.target, G.opposite_involutive j]
    exact hsrc j hj
  have hpair : ({G.opposite j,i} : Finset E) ⊆ foArcs G U (G.source i) := by
    intro a ha
    rcases mem_insert.mp ha with rfl | h
    · exact hj'
    · exact (mem_singleton.mp h).symm ▸ hi'
  exact (show ({G.opposite j,i} : Finset E).card = 2 by simp [hji.2]).ge.trans
    (card_le_card hpair)

open Audit.A9224.Friedman0405020LateReadback in
theorem fwRadius {V E : Type} [Fintype E] [Nonempty E] (G : PairedGraph V E)
    (k : ℕ) (hk : 0 < k) (hr : regular G k) : (k:ℝ)-1 ≤ G.irredRadius := by
  have h0 : 0 ≤ (k:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hk)
  obtain ⟨w,hw,he⟩ := regularNonbacktrackingEigenvalue G hr hk
  apply le_csSup
  · refine ⟨(k:ℝ)-1, fun r h => ?_⟩
    rcases Set.mem_insert_iff.mp h with rfl | ⟨z,f,hf,hez,rfl⟩
    · exact h0
    · exact regularNonbacktrackingBound G hr hk ⟨f,hf,hez⟩
  · refine Set.mem_insert_of_mem _ ⟨(k:ℂ)-1,w,hw,he,?_⟩
    simpa [Real.norm_eq_abs,abs_of_nonneg h0] using (Complex.norm_real ((k:ℝ)-1)).symm

abbrev fwE (m : ℕ) := Fin (Fintype.card (Fin m × Bool))

noncomputable def fwR (m : ℕ) : fwE m ≃ (Fin m × Bool) := (Fintype.equivFin _).symm

noncomputable def fwG {n : ℕ} (m : ℕ) (s : Bool → Fin n) : PairedGraph (Fin n) (fwE m) where
  source a := s (fwR m a).2
  opposite a := (fwR m).symm ((fwR m a).1,!(fwR m a).2)
  opposite_involutive a := by simp

theorem fwOrder {n : ℕ} (m : ℕ) (s : Bool → Fin n) :
    (fwG m s).order = (m:ℤ)-n := by
  let L : Quotient (fwG m s).edgePairSetoid → Fin m :=
    Quotient.lift (fun a => (fwR m a).1) (by
      intro a b h
      rcases h with rfl | rfl
      · rfl
      · simp [fwG])
  let R : Fin m → Quotient (fwG m s).edgePairSetoid :=
    fun j => Quotient.mk _ ((fwR m).symm (j,false))
  have left : Function.LeftInverse R L := by
    intro x
    induction x using Quotient.inductionOn with
    | _ a =>
      apply Quotient.sound
      change a = (fwR m).symm ((fwR m a).1,false) ∨
        a = (fwG m s).opposite ((fwR m).symm ((fwR m a).1,false))
      rcases (fwR m).symm.surjective a with ⟨⟨j,b⟩,rfl⟩
      cases b <;> simp [fwG]
  have right : Function.RightInverse R L := by
    intro j
    change (fwR m ((fwR m).symm (j,false))).1 = j
    simp
  have he := Nat.card_congr (show Quotient (fwG m s).edgePairSetoid ≃ Fin m from ⟨L,R,left,right⟩)
  simp only [PairedGraph.order,he,Nat.card_fin]

open Audit.A9224.Friedman0405020LateReadback in
theorem foPerm (d m : ℕ) (hm : 1 ≤ m) (hl : m ≤ d/2) (h : Real.sqrt ((d:ℝ)-1) ≤ 2*(m:ℝ)-1) :
    (m:ℤ)-1 ∈ supercriticalOrders .permutations d := by
  let s : Bool → Fin 1 := fun _ => 0
  let : Nonempty (fwE m) := ⟨(fwR m).symm (⟨0,hm⟩,false)⟩
  refine ⟨1,_,fwG m s,⟨0,fun v => ?_⟩,?_,?_,fwOrder m s⟩
  · rw [Subsingleton.elim v 0]
  · let j : Fin m ↪ Fin (d/2) × Fin 1 :=
      ⟨fun i => (Fin.castLEEmb hl i,0),fun _ _ h => (Fin.castLEEmb hl).injective (congrArg Prod.fst h)⟩
    refine ⟨1,fun _ => 1,one_pos,Function.Embedding.refl _,
      (fwR m).toEmbedding.trans (j.prodMap (Function.Embedding.refl _)),
      fun _ => Subsingleton.elim _ _,fun a => ?_⟩
    change (j (fwR m ((fwG m s).opposite a)).1,(fwR m ((fwG m s).opposite a)).2) =
      (j (fwR m a).1,!(fwR m a).2)
    simp [fwG]
  · apply h.trans
    have reg : regular (fwG m s) (2*m) := by
      intro v
      simp [outgoing,fwG,fwE,Subsingleton.elim v 0,s,mul_comm]
    simpa using fwRadius (fwG m s) (2*m) (by omega) reg

theorem foRow {V E : Type} [Fintype E] (G : PairedGraph V E)
    (z : ℂ) (v : E → ℂ) (hv : G.nonbacktracking *ᵥ v = z • v) (i : E) :
    ‖z‖ * ‖v i‖ ≤ ∑ j ∈ univ.filter (fun j => FoStep G i j ∧ 0 < ‖v j‖), ‖v j‖ := by
  have e := congrFun hv i
  change (∑ j, G.nonbacktracking i j * v j) = z * v i at e
  rw [← norm_mul,← e,sum_filter]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  by_cases hj : v j = 0
  · simp [hj]
  simp [PairedGraph.nonbacktracking,FoStep,hj]
  split <;> simp

theorem foMax {V E : Type} [Fintype V] [Fintype E] (G : PairedGraph V E)
    (hc : G.connected) (z : ℂ) (v : E → ℂ) (hn : v ≠ 0)
    (hv : G.nonbacktracking *ᵥ v = z • v) (hp : 0 < ‖z‖) :
    ‖z‖ ≤ 2 * (G.order:ℝ) + 1 := by
  have hs : ∀ i, 0 < ‖v i‖ → ∃ j, FoStep G i j ∧ 0 < ‖v j‖ := by
    intro i hi
    have h := (mul_pos hp hi).trans_le (foRow G z v hv i)
    obtain ⟨j,hj⟩ := nonempty_of_sum_ne_zero h.ne'
    exact ⟨j,(mem_filter.mp hj).2⟩
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  obtain ⟨S,U,hS,hU,hd,ha,hb⟩ := foCore G (fun i => ‖v i‖) ⟨k,norm_pos_iff.mpr hk⟩ hs
  obtain ⟨i,hi,hmax⟩ := exists_max_image S (fun j => ‖v j‖) hS
  obtain ⟨hi',hsrc,htgt⟩ := ha i hi
  let x := G.target i
  let T := univ.filter (fun j => FoStep G i j ∧ 0 < ‖v j‖)
  have hT : insert (G.opposite i) T ⊆ foArcs G U x := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact mem_filter.mpr ⟨mem_univ _,rfl,by simpa [PairedGraph.target,G.opposite_involutive i] using hsrc⟩
    obtain ⟨hstep,hp'⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,hstep.1.symm,(ha j (hb i hi j hstep hp')).2.2⟩
  have hnot : G.opposite i ∉ T := fun hj => (mem_filter.mp hj).2.1.2 rfl
  have hcard : T.card + 1 ≤ foDeg G U x := (card_insert_of_notMem hnot) ▸ card_le_card hT
  have hdeg : (foDeg G U x:ℤ) + foFix G U x - 2 ≤ 2 * G.order := by
    refine le_trans (single_le_sum (f := fun y => (foDeg G U y:ℤ) + foFix G U y - 2) ?_ htgt) (foCount G hc U hU)
    intro y hy
    have := hd y hy
    omega
  have hbnd : (T.card:ℝ) ≤ 2 * (G.order:ℝ) + 1 := by
    have : (T.card:ℤ) ≤ 2 * G.order + 1 := by omega
    exact_mod_cast this
  apply le_of_mul_le_mul_right _ hi'
  calc
    _ ≤ ∑ j ∈ T, ‖v j‖ := foRow G z v hv i
    _ ≤ ∑ _j ∈ T, ‖v i‖ := sum_le_sum fun j hj =>
      hmax j (hb i hi j (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2)
    _ = (T.card:ℝ) * ‖v i‖ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbnd hi'.le
theorem foRadius {V E : Type} [Fintype V] [Fintype E] (G : PairedGraph V E)
    (hc : G.connected) :
    G.irredRadius ≤ max 0 (2 * (G.order:ℝ) + 1) := by
  apply csSup_le (Set.insert_nonempty _ _)
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl|⟨z,v,hn,hv,rfl⟩
  · exact le_max_left _ _
  rcases lt_or_ge 0 ‖z‖ with hp|hp
  · exact le_max_of_le_right (foMax G hc z v hn hv hp)
  exact le_max_of_le_left hp

theorem prove_claim_52 : claim_52 := by
  intro d hd he
  let r := Real.sqrt ((d:ℝ)-1)
  have h : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hrd : r ≤ (d:ℝ)-1 := by
    have eq : r^2 = (d:ℝ)-1 := Real.sq_sqrt (by linarith)
    nlinarith
  let t : ℤ := ⌈(r+1)/2⌉
  have ht : (r+1)/2 ≤ (t:ℝ) := Int.le_ceil _
  have ht0 : 0 < t := by exact_mod_cast (show (0:ℝ) < t by linarith)
  have ht' : t ≤ (↑(d/2:ℕ):ℤ) := by
    have hd2 : 2*(d/2) = d := by obtain ⟨a,ha⟩ := he; omega
    have heq : 2*((d/2:ℕ):ℝ) = d := by exact_mod_cast hd2
    apply Int.ceil_le.mpr
    rw [Int.cast_natCast]
    linarith
  constructor
  · have hreal : (t.toNat:ℝ) = t := by exact_mod_cast Int.toNat_of_nonneg ht0.le
    have hw := foPerm d t.toNat (by omega) (by omega) (by change r ≤ _; linarith)
    rwa [Int.toNat_of_nonneg ht0.le] at hw
  rintro x ⟨v,e,G,hc,_,hsc,rfl⟩
  have hb : r ≤ max 0 (2*(G.order:ℝ)+1) := le_trans hsc (foRadius G hc)
  have hle : t ≤ G.order + 1 := by
    apply Int.ceil_le.mpr
    push_cast
    have := (le_max_iff.mp hb).resolve_left hr.not_ge
    linarith
  exact sub_le_iff_le_add.mpr hle

end Sub.S11003
