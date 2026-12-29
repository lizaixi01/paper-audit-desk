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
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11032

-- Retain the first declarations of the two namespaces opened in A9224's
-- transitive source context. The inline compiler prunes those openings' dependencies.
open Audit.A9224.Friedman0405020PolynomialReadback (coefficientNorm)
open Audit.A9224.Friedman0405020LateReadback (outgoing)


open Audit.A9224 Audit.A9224.Friedman0405020TangleReadback
open Audit.A9224.Friedman0405020LateReadback Finset
open scoped Classical
variable {n s a t : ℕ}

-- Permutation images and a union bound conditioning on the first image.
private abbrev MapP (p : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :=
  A.map p.toEmbedding

private abbrev spreadSample (n : ℕ) := (univ : Finset (Equiv.Perm (Fin n)))

private def sendTo (A B : Finset (Fin n)) :=
  (spreadSample n).filter (fun p => MapP p A = B)

private theorem map_comp (p q : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    MapP (p.trans q) A = MapP q (MapP p A) := by
  unfold MapP
  rw [map_map]
  rfl

private theorem movePair {B D H : Finset (Fin n)}
    (d : Disjoint B D) (h : Disjoint B H) (e : D.card = H.card) :
    ∃ q : Equiv.Perm (Fin n), MapP q B = B ∧ MapP q D = H := by
  let g : D ≃ H := D.equivOfCardEq e
  let f : B ⊕ D → Fin n := Sum.elim Subtype.val Subtype.val
  let w : B ⊕ D → Fin n := Sum.elim Subtype.val (fun i => (g i).val)
  have fi : Function.Injective f := by
    rintro (x|x) (y|y) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · exact (disjoint_left.mp d x.property ((show x.val = y.val from he).symm ▸ y.property)).elim
    · exact (disjoint_left.mp d y.property ((show x.val = y.val from he) ▸ x.property)).elim
    · exact congrArg Sum.inr (Subtype.ext he)
  have wi : Function.Injective w := by
    rintro (x|x) (y|y) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · exact (disjoint_left.mp h x.property ((show x.val = (g y).val from he).symm ▸ (g y).property)).elim
    · exact (disjoint_left.mp h y.property ((show (g x).val = y.val from he) ▸ (g x).property)).elim
    · exact congrArg Sum.inr (g.injective (Subtype.ext he))
  obtain ⟨q,hq⟩ := Equiv.Perm.exists_extending_pair f w fi wi
  refine ⟨q,eq_of_subset_of_card_le ?_ (by simp [MapP]),eq_of_subset_of_card_le ?_ (by simp [MapP,e])⟩
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
    change q i ∈ B
    rwa [show q i = i from hq (.inl ⟨i,hi⟩)]
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
    change q i ∈ H
    rw [show q i = (g ⟨i,hi⟩).val from hq (.inr ⟨i,hi⟩)]
    exact (g ⟨i,hi⟩).property

private theorem byFiber {X Y : Type} [DecidableEq Y] (S : Finset X) (f : X → Y)
    (B : Finset Y) (c : ℕ) (h : ∀ b ∈ B, c ≤ (S.filter fun x => f x = b).card) :
    B.card * c ≤ S.card := by
  calc
    _ = ∑ _ ∈ B, c := by simp
    _ ≤ ∑ b ∈ B, (S.filter fun x => f x = b).card := sum_le_sum h
    _ ≤ S.card := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _

private theorem along {X Y : Type} [DecidableEq Y] (S : Finset X) (f : X → Y)
    (B : Finset Y) (m c : ℕ) (h : ∀ x ∈ S, f x ∈ B)
    (h' : ∀ b ∈ B, m * (S.filter fun x => f x = b).card ≤ c) :
    m * S.card ≤ B.card * c := by
  calc
    _ = ∑ b ∈ B, m * (S.filter fun x => f x = b).card := by
      rw [← mul_sum, sum_card_fiberwise_eq_card_filter, filter_true_of_mem h]
    _ ≤ ∑ _ ∈ B, c := sum_le_sum h'
    _ = _ := by simp

private theorem uniform (A B : Finset (Fin n)) :
    n.choose A.card * (sendTo A B).card ≤ (spreadSample n).card := by
  by_cases e : A.card = B.card
  · have c : n.choose A.card = (powersetCard A.card (univ : Finset (Fin n))).card := by simp
    rw [c]
    apply byFiber _ (fun p => MapP p A)
    intro H hH
    obtain ⟨q,hq⟩ := Equiv.Perm.exists_map_finset_eq B H
      (e.symm.trans (mem_powersetCard.mp hH).2.symm)
    apply card_le_card_of_injOn (fun p => p.trans q)
    · intro p hp
      exact mem_filter.mpr ⟨mem_univ _,by rw [map_comp,(mem_filter.mp hp).2];exact hq⟩
    · intro i _ j _ he
      exact Equiv.ext fun x => q.injective (DFunLike.congr_fun he x)
  · have hh : sendTo A B = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x h
      apply e
      rw [← (mem_filter.mp h).2]
      simp [MapP]
    simp [hh]

private theorem conditional (A B D H : Finset (Fin n)) (d : Disjoint A D) :
    (n - B.card).choose D.card *
      ((sendTo A B).filter fun p => MapP p D = H).card ≤ (sendTo A B).card := by
  let L := (sendTo A B).filter fun p => MapP p D = H
  by_cases hn : L.Nonempty
  · obtain ⟨p,hp⟩ := hn
    obtain ⟨ha,hd⟩ := mem_filter.mp hp
    have e := (mem_filter.mp ha).2
    have dh : Disjoint B H := by
      rw [← e,← hd]
      exact (disjoint_map p.toEmbedding).mpr d
    have c : (n - B.card).choose D.card = (powersetCard D.card Bᶜ).card := by simp [Finset.card_compl]
    rw [c]
    apply byFiber _ (fun x => MapP x D)
    intro J hJ
    obtain ⟨j,hj⟩ := mem_powersetCard.mp hJ
    obtain ⟨q,hb,hq⟩ := movePair dh (show Disjoint B J from disjoint_left.mpr
      (fun _ hb hj => (mem_compl.mp (j hj)) hb))
      (by rw [← hd,hj];simp [MapP])
    apply card_le_card_of_injOn (fun x => x.trans q)
    · intro x hx
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · rw [map_comp,(mem_filter.mp h1).2,hb]
      · rw [map_comp,h2,hq]
    · intro i _ j _ he
      exact Equiv.ext fun u => q.injective (DFunLike.congr_fun he u)
  · have hh := not_nonempty_iff_eq_empty.mp hn
    change _ * L.card ≤ _
    simp [hh]

private theorem monoChoose {i j : ℕ} (e : i ≤ j) (b : j ≤ n/2) :
    n.choose i ≤ n.choose j := by
  induction e with
  | refl => rfl
  | step e ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private def nearSet (D : Finset (Fin n)) (t : ℕ) :=
  ((D.powersetCard (D.card-t)) ×ˢ ((univ : Finset (Fin n)).powersetCard (min D.card t))).image
    (fun p => p.1 ∪ p.2)

private theorem near_mem {D H : Finset (Fin n)} (e : D.card = H.card)
    (h : (H \ D).card ≤ t) : H ∈ nearSet D t := by
  have hh := card_sdiff_add_card_inter H D
  obtain ⟨W,hW⟩ := powersetCard_nonempty.mpr (show D.card-t ≤ (H ∩ D).card by omega)
  obtain ⟨ws,wc⟩ := mem_powersetCard.mp hW
  have wh := ws.trans inter_subset_left
  apply mem_image.mpr
  refine ⟨(W,H \ W),mem_product.mpr ⟨mem_powersetCard.mpr ⟨ws.trans inter_subset_right,wc⟩,
    mem_powersetCard.mpr ⟨subset_univ _,?_⟩⟩,?_⟩
  · change (H \ W).card = _
    rw [card_sdiff_of_subset wh,wc]
    omega
  · change W ∪ (H \ W) = H
    rw [union_comm,sdiff_union_of_subset wh]

private theorem near_card (D : Finset (Fin n)) (ht : t ≤ n/2) :
    (nearSet D t).card ≤ n.choose t ^ 2 := by
  have hc : D.card ≤ n := by simpa using card_le_univ D
  refine card_image_le.trans ?_
  rw [card_product,card_powersetCard,card_powersetCard,card_univ,Fintype.card_fin,sq]
  refine Nat.mul_le_mul ?_ (monoChoose (min_le_right _ _) ht)
  have e : D.card-t = D.card - min D.card t := by omega
  rw [e,Nat.choose_symm (min_le_left _ _)]
  exact (Nat.choose_le_choose _ hc).trans (monoChoose (min_le_right _ _) ht)

private def followP (A B : Finset (Fin n)) (t : ℕ) :=
  (spreadSample n).filter (fun p => (MapP p A \ B).card ≤ t)

private def leadP (A B : Finset (Fin n)) (t : ℕ) :=
  (sendTo A B).filter (fun p => (MapP p (B \ A) \ (A \ B)).card ≤ t)

private theorem follow_bound {A B : Finset (Fin n)} (e : A.card = B.card) (ht : t ≤ n/2) :
    n.choose A.card * (followP A B t).card ≤ n.choose t ^ 2 * (spreadSample n).card := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (near_card B ht))
  apply along _ (fun p => MapP p A)
  · intro p hp
    exact near_mem (by simp [MapP,e]) (mem_filter.mp hp).2
  · intro D _
    exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (filter_subset _ _)))).trans
      (uniform A D)

private theorem lead_bound {A B : Finset (Fin n)} (e : A.card = B.card) (ht : t ≤ n/2) :
    (n-B.card).choose (B \ A).card * (leadP A B t).card ≤ n.choose t ^ 2 * (sendTo A B).card := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (near_card (A \ B) ht))
  apply along _ (fun p => MapP p (B \ A))
  · intro p hp
    exact near_mem (by simpa [MapP] using card_sdiff_comm e) (mem_filter.mp hp).2
  · intro D _
    refine le_trans ?_ (conditional A B (B \ A) D (disjoint_left.mpr (fun _ ha h => (mem_sdiff.mp h).2 ha)))
    exact Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (filter_subset _ _)))

private def around (s : ℕ) (A B : Finset (Fin n)) (t : ℕ) :=
  Fintype.piFinset (fun i : Fin (s+1) =>
    if i = 0 then leadP A B t else followP A B t)

private theorem around_bound {A B : Finset (Fin n)} (e : A.card = B.card)
    (ht : t ≤ n/2) (s : ℕ) :
    (n-B.card).choose (B \ A).card * (n.choose A.card ^ (s+1) * (around s A B t).card)
      ≤ (n.choose t ^ 2 * (spreadSample n).card) ^ (s+1) := by
  have c : (around s A B t).card = (leadP A B t).card * (followP A B t).card ^ s := by
    unfold around
    rw [Fintype.card_piFinset,Fin.prod_univ_succ]
    simp
  rw [c]
  have h :
      n.choose A.card * ((n-B.card).choose (B \ A).card * (leadP A B t).card)
        ≤ n.choose t ^ 2 * (spreadSample n).card := by
    refine (Nat.mul_le_mul_left _ (lead_bound e ht)).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (uniform A B)
  calc
    _ = n.choose A.card * ((n-B.card).choose (B \ A).card * (leadP A B t).card)
      * (n.choose A.card * (followP A B t).card) ^ s := by ring
    _ ≤ _ := by
      rw [pow_succ' (n.choose t ^ 2 * (spreadSample n).card) s]
      exact Nat.mul_le_mul h (Nat.pow_le_pow_left (follow_bound e ht) s)

private theorem uBound {X Y : Type} [DecidableEq X] (T : Finset Y)
    (F : Y → Finset X) (m c : ℕ) (h : ∀ i ∈ T, m * (F i).card ≤ c) :
    m * (T.biUnion F).card ≤ T.card * c := by
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [mul_sum]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum h

private def byCut (s : ℕ) (A U : Finset (Fin n)) (t : ℕ) :=
  (Aᶜ.powersetCard (A.card-U.card)).biUnion fun V => around s A (U ∪ V) t

private def byStart (s : ℕ) (A : Finset (Fin n)) (t : ℕ) :=
  A.powerset.biUnion fun U => byCut s A U t


private theorem start_bound (s : ℕ) (A : Finset (Fin n)) (ha : A.card ≤ n/2)
    (ht : t ≤ n/2) :
    n.choose A.card ^ (s+1) * (byStart s A t).card ≤
      2 ^ A.card * (n.choose t ^ 2 * (spreadSample n).card) ^ (s+1) := by
  let N := n.choose A.card ^ (s+1)
  let C := (n.choose t ^ 2 * (spreadSample n).card) ^ (s+1)
  suffices h : ∀ U ∈ A.powerset, N * (byCut s A U t).card ≤ C by
    simpa only [card_powerset,byStart,N,C] using uBound A.powerset (fun U => byCut s A U t) N C h
  intro U hU
  have us := mem_powerset.mp hU
  have uc := card_le_card us
  let S := powersetCard (A.card-U.card) Aᶜ
  have hs : S.card = (n-A.card).choose (A.card-U.card) := by simp [S,Finset.card_compl]
  have pos : 0 < S.card := by rw [hs];exact Nat.choose_pos (by omega)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← mul_assoc]
  apply uBound S (fun V => around s A (U ∪ V) t)
  intro V hv
  obtain ⟨vs,vc⟩ := mem_powersetCard.mp hv
  have d : Disjoint U V := disjoint_left.mpr fun _ hu hv => (mem_compl.mp (vs hv)) (us hu)
  have eq : A.card = (U ∪ V).card := by
    rw [card_union_of_disjoint d,vc];omega
  have ev : (U ∪ V) \ A = V := by
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun ⟨h,z⟩ => h.resolve_left (fun x => z (us x)),
      fun y => ⟨Or.inr y,mem_compl.mp (vs y)⟩⟩
  have h := around_bound eq ht s
  rw [ev,vc,← eq,← hs] at h
  rw [mul_assoc]
  exact h

private theorem start_mem {A B : Finset (Fin n)} {p : Fin (s+1) → Equiv.Perm (Fin n)}
    (e : A.card = B.card) (h : p ∈ around s A B t) :
    p ∈ byStart s A t := by
  apply mem_biUnion.mpr
  refine ⟨B ∩ A,mem_powerset.mpr inter_subset_right,mem_biUnion.mpr
    ⟨B \ A,mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩⟩
  · exact fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2
  · have := card_sdiff_add_card_inter B A
    omega
  · rw [union_comm,sdiff_union_inter]
    exact h

private theorem small_neighbors {A : Finset (Fin n)}
    {p : Fin (s+1) → Equiv.Perm (Fin n)}
    (h : (neighbors (permutationGraph p) A).card ≤ A.card+t) :
    p ∈ byStart s A t := by
  let N := neighbors (permutationGraph p) A
  let B := MapP (p 0) A
  have f (i : Fin (s+1)) : MapP (p i) A ⊆ N := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact mem_filter.mpr ⟨mem_univ _,x,hx,((i,x),false),rfl,rfl⟩
  have g (u : Fin n) (hu : p 0 u ∈ A) : u ∈ N :=
    mem_filter.mpr ⟨mem_univ _,p 0 u,hu,((0,u),true),rfl,rfl⟩
  have b : B.card = A.card := card_map _
  have nb : (N \ B).card ≤ t := by
    rw [card_sdiff_of_subset (f 0),b]
    change N.card ≤ _ at h
    omega
  apply start_mem b.symm
  apply Fintype.mem_piFinset.mpr
  intro i
  split
  · rename_i hi
    subst i
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,?_⟩
    have ce : (MapP (p 0) (B \ A)).card = (A \ B).card :=
      (card_map _).trans (card_sdiff_comm b)
    rw [card_sdiff_comm ce]
    have ss : (A \ B) \ MapP (p 0) (B \ A) ⊆ MapP (p 0) (N \ B) := by
      intro y hy
      obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
      obtain ⟨ya,yb⟩ := mem_sdiff.mp hy
      let x := (p 0).symm y
      have ex : p 0 x = y := (p 0).apply_symm_apply _
      have xa : x ∉ A := fun hx => yb (mem_map.mpr ⟨x,hx,ex⟩)
      have xb : x ∉ B := fun hx => hy' (mem_map.mpr ⟨x,mem_sdiff.mpr ⟨hx,xa⟩,ex⟩)
      exact mem_map.mpr ⟨x,mem_sdiff.mpr ⟨g x (ex.symm ▸ ya),xb⟩,ex⟩
    refine (card_le_card ss).trans ?_
    simpa [MapP] using nb
  · refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact (card_le_card (sdiff_subset_sdiff (f i) (Subset.refl B))).trans nb

-- A cycle forces a common image of A and its inverse image to cover the ground set together with A.
private noncomputable def cycles (n : ℕ) := (spreadSample n).filter (fun p => isFullCycle p)

private theorem cycle_bound (hn : 2 ≤ n) : (spreadSample n).card ≤ n*(cycles n).card := by
  let C := (spreadSample n).filter (fun p => p.cycleType = {n})
  have hc : C.card = (n-1).factorial := by
    simpa [C,spreadSample] using Equiv.Perm.card_of_cycleType_singleton (α:=Fin n) hn (by simp)
  have sub : C ⊆ cycles n := by
    intro p hp
    have typ := (mem_filter.mp hp).2
    have one : p.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp (by simp [typ])
    have whole : p.support = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [← Equiv.Perm.sum_cycleType,typ]
      simp
    have no (a) := Equiv.Perm.mem_support.mp (show a ∈ p.support by rw [whole];simp)
    exact mem_filter.mpr ⟨mem_univ _,fun a b => one.exists_pow_eq (no a) (no b)⟩
  calc
    _ = n*C.card := by simp [hc,spreadSample,Fintype.card_perm,Nat.mul_factorial_pred (by omega : n ≠ 0)]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card sub)

private theorem cy_large {p : Fin (s+1) → Equiv.Perm (Fin n)}
    (hc : isFullCycle (p 0)) {A : Finset (Fin n)} (ha : 1 ≤ A.card)
    (h : (neighbors (permutationGraph p) A).card ≤ A.card)
    (hn : 1024 ≤ n) : 512 ≤ A.card := by
  let N := neighbors (permutationGraph p) A
  have f (x : Fin n) (hx : x ∈ A) : p 0 x ∈ N :=
    mem_filter.mpr ⟨mem_univ _,x,hx,((0,x),false),rfl,rfl⟩
  have g : MapP (p 0).symm A ⊆ N := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact mem_filter.mpr ⟨mem_univ _,x,hx,((0,(p 0).symm x),true),
      (p 0).apply_symm_apply _,rfl⟩
  have ge : MapP (p 0).symm A = N := eq_of_subset_of_card_le g (by rwa [MapP,card_map])
  have inv (x) (hx : x ∈ A ∪ N) : p 0 x ∈ A ∪ N := by
    rcases mem_union.mp hx with h|h
    · exact mem_union_right _ (f _ h)
    rw [← ge] at h
    obtain ⟨z,hz,rfl⟩ := mem_map.mp h
    exact mem_union_left _ (by simpa using hz)
  obtain ⟨x,hx⟩ := card_pos.mp ha
  have cover : (univ : Finset (Fin n)) ⊆ A ∪ N := by
    intro y _
    obtain ⟨k,rfl⟩ := hc x y
    induction k with
    | zero => simpa using mem_union_left N hx
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact inv _ (ih (mem_univ _))
  have t := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin] at t
  change N.card ≤ _ at h
  omega

-- Uniform binomial bounds and a summable majorant. The expansion parameter used below is 1/512.
private theorem twiceChoose (h : 4*t ≤ n) :
    n.choose t ^ 2 ≤ 2 ^ (3*t) * n.choose (2*t) := by
  have large : n.choose t ≤ 2^t * (n-t).choose t := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos t)
    rw [← Nat.descFactorial_eq_factorial_mul_choose,mul_left_comm,
        ← Nat.descFactorial_eq_factorial_mul_choose]
    refine (Nat.descFactorial_le_pow _ _).trans ?_
    have e : n ≤ 2 * (n-t+1-t) := by omega
    exact (Nat.pow_le_pow_left e t).trans (by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial (n-t) t))
  have c := Nat.choose_mul (n:=n) (show t ≤ 2*t by omega)
  rw [show 2*t-t=t by omega] at c
  calc
    _ = n.choose t * n.choose t := sq _
    _ ≤ n.choose t * (2^t * (n-t).choose t) := Nat.mul_le_mul_left _ large
    _ = 2^t * (n.choose (2*t) * (2*t).choose t) := by rw [c];ring
    _ ≤ 2^t * (n.choose (2*t) * 2^(2*t)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _))
    _ = _ := by rw [show 3*t=t+2*t by omega,pow_add];ring

private theorem raiseChoose (b : ℕ) (h : (2^b*t) ≤ n/2) :
    n.choose t ^ (2^b) ≤ 2^(3*b*(2^b*t)) * n.choose (2^b*t) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ] at h ⊢
    have hh : 2^b*2*t = 2 * (2^b*t) := by ring
    rw [hh] at h
    specialize ih (by omega)
    rw [pow_mul]
    calc
      _ ≤ (2^(3*b*(2^b*t)) * n.choose (2^b*t)) ^ 2 := Nat.pow_le_pow_left ih 2
      _ ≤ (2^(3*b*(2^b*t)))^2 * (2^(3*(2^b*t)) * n.choose (2*(2^b*t))) := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (twiceChoose (by omega))
      _ ≤ _ := by
        rw [← mul_assoc,← pow_mul,← pow_add,show 2^b*2*t=2*(2^b*t) by ring]
        apply Nat.mul_le_mul_right
        apply Nat.pow_le_pow_right (by decide)
        nlinarith [Nat.zero_le ((2:ℕ)^b*t)]

private theorem binomGrowth (a : ℕ) :
    3^a ≤ 2 * a.centralBinom := by
  induction a with
  | zero => simp
  | succ a ih =>
    by_cases h : a = 0
    · subst a
      decide
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos a)
    rw [mul_left_comm _ 2,Nat.succ_mul_centralBinom_succ,pow_succ]
    have hc : 3 * (a+1) ≤ 2 * (2*a+1) := by omega
    calc
      _ = 3*(a+1)*3^a := by rw [Nat.succ_eq_add_one];ring
      _ ≤ (2*(2*a+1))*(2*a.centralBinom) := Nat.mul_le_mul hc ih
      _ = _ := by ring

private theorem bigChoose (r : ℕ) (ha : r ≤ a) (hn : a ≤ n/2) :
    n^r * 3^a ≤ 2*(3*a)^r * n.choose a := by
  induction r generalizing n a with
  | zero =>
    simp only [pow_zero,one_mul,mul_one]
    apply (binomGrowth a).trans
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
  | succ r ih =>
    cases a with
    | zero => omega
    | succ a =>
      cases n with
      | zero => omega
      | succ n =>
        have hi := ih (n:=n) (a:=a) (by omega) (by omega)
        by_cases h0 : a = 0
        · have hr : r = 0 := by omega
          subst a r
          simp
          omega
        have c : (n+1)^r * 3^a ≤ 2*(3*(a+1))^r * n.choose a := by
          apply Nat.le_of_mul_le_mul_left _ (show 0 < a^r from Nat.pow_pos (by omega))
          calc
            _ = (a*(n+1))^r * 3^a := by simp only [mul_pow]; ring
            _ ≤ ((a+1)*n)^r * 3^a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by nlinarith [show a ≤ n by omega]) _)
            _ = (a+1)^r*(n^r*3^a) := by simp only [mul_pow]; ring
            _ ≤ (a+1)^r*(2*(3*a)^r*n.choose a) := Nat.mul_le_mul_left _ hi
            _ = _ := by simp only [mul_pow]; ring
        calc
          _ = ((n+1)^r*3^a)*((n+1)*3) := by ring
          _ ≤ (2*(3*(a+1))^r*n.choose a)*((n+1)*3) := Nat.mul_le_mul_right _ c
          _ = 2*(3*(a+1))^r*3*((n+1)*n.choose a) := by simp only [mul_pow]; ring
          _ = 2*(3*(a+1))^r*3*((n+1).choose (a+1)*(a+1)) := by rw [Nat.add_one_mul_choose_eq]
          _ = _ := by rw [pow_succ];ring

private noncomputable def decay (a : ℕ) := 1458*(a:ℝ)^6 * ((9:ℝ)/10)^a

private theorem decay_nn (a : ℕ) : 0 ≤ decay a := by unfold decay; positivity

private theorem numerical (ha : 6 ≤ a) (hn : a ≤ n/2) :
    (n:ℝ)^4 * 2^a * (n.choose (a/512) : ℝ)^4 ≤ decay a * (n.choose a : ℝ) := by
  have np : 1 ≤ n := by omega
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast np
  let N := (n.choose a : ℝ)
  let T := (n.choose (a/512) : ℝ)
  let K := 1458*(a:ℝ)^6
  let q : ℝ := 9/10
  have nN : 0 ≤ N := by unfold N;positivity
  have k1 : 1 ≤ K := by
    have h : 1 ≤ (a:ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h)
  have ct : T^32 ≤ (2:ℝ)^a * N := by
    have c := raiseChoose (n:=n) (t:=a/512) 5 (by norm_num; omega)
    norm_num at c
    have d : (n.choose (a/512))^32 ≤ 2^a * n.choose a := by
      refine c.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (monoChoose (by omega) hn))
    unfold T N
    exact_mod_cast d
  have cn : (n:ℝ)^6 * 3^a ≤ K*N := by
    unfold K N
    convert (show (n:ℝ)^6 * 3^a ≤ 2*(3*(a:ℝ))^6 * (n.choose a:ℝ) by
      exact_mod_cast bigChoose 6 ha hn) using 1
    ring
  have t0 : 0 ≤ T := by unfold T; positivity
  have k0 := le_trans (by norm_num : (0:ℝ) ≤ 1) k1
  have q0 : 0 ≤ q := by norm_num [q]
  change (n:ℝ)^4*2^a*T^4 ≤ K*q^a*N
  apply (pow_le_pow_iff_left₀ (by positivity) (by unfold K q;positivity) (by decide : 8 ≠ 0)).mp
  have hp : ((2:ℝ)^9)^a ≤ (3^7 * q^8)^a := by
    apply pow_le_pow_left₀ (by norm_num)
    norm_num [q]
  calc
    _ = (n:ℝ)^32 * (2^a)^8 * T^32 := by ring
    _ ≤ (n:ℝ)^32 * (2^a)^8 * (2^a * N) := by gcongr
    _ = (n:ℝ)^32 * (2^9)^a * N := by rw [← pow_mul (2:ℝ) 9 a, mul_comm 9 a,pow_mul];ring
    _ ≤ ((n:ℝ)^6)^7 * (3^7*q^8)^a * N := by
      rw [← pow_mul (n:ℝ) 6 7]
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (pow_le_pow_right₀ nn (by decide : 32 ≤ 6*7)) hp (by positivity) (by positivity)) nN
    _ = ((n:ℝ)^6 * 3^a)^7 * (q^a)^8 * N := by rw [mul_pow (3^7:ℝ) (q^8), ← pow_mul 3 7 a, ← pow_mul q 8 a, mul_comm 7 a, mul_comm 8 a,pow_mul,pow_mul];ring
    _ ≤ (K*N)^7 * (q^a)^8 * N := by gcongr
    _ ≤ (K*N)^7 * (q^a)^8 * N * K := le_mul_of_one_le_right (by positivity) k1
    _ = _ := by ring

private def groupFail (n s a : ℕ) :=
  ((univ : Finset (Fin n)).powersetCard a).biUnion (fun A => byStart s A (a/512))

private theorem group_count (s : ℕ) (ha : a ≤ n/2) :
    n.choose a ^ s * (groupFail n s a).card ≤
      2^a * (n.choose (a/512) ^ 2 * (spreadSample n).card) ^ (s+1) := by
  let B := (univ : Finset (Fin n)).powersetCard a
  have ec : B.card = n.choose a := by simp [B]
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (show a ≤ n by omega))
  rw [← mul_assoc,← pow_succ']
  conv_rhs => lhs;rw [← ec]
  apply uBound B (fun A => byStart s A (a/512))
  intro A h
  have e := (mem_powersetCard.mp h).2
  simpa only [e] using start_bound s A (by omega) (show a/512 ≤ n/2 by omega)

private theorem group_prob (hs : 1 ≤ s) (ha : 6 ≤ a) (hn : a ≤ n/2) :
    ((n:ℝ)^4)^s * (groupFail n s a).card ≤ decay a ^ s * ((spreadSample n).card:ℝ) ^ (s+1) := by
  let T := (n.choose (a/512) : ℝ)
  let N := (n.choose a : ℝ)
  let M := ((spreadSample n).card:ℝ)
  let G := ((groupFail n s a).card:ℝ)
  have tp : 1 ≤ T := by
    unfold T
    exact_mod_cast Nat.choose_pos (show a/512 ≤ n by omega)
  have t0 : 0 ≤ T := by linarith
  have t2 : (1:ℝ) ≤ 2^a := one_le_pow₀ (by norm_num)
  have mp : 0 ≤ M := by unfold M;positivity
  have np : 0 < N := by
    unfold N
    exact_mod_cast Nat.choose_pos (show a ≤ n by omega)
  have g : N^s * G ≤ 2^a * (T^2*M)^(s+1) := by
    unfold N G T M
    exact_mod_cast group_count s hn
  have ti : (T^2)^(s+1) ≤ (T^4)^s := by
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ tp (by omega)
  have d : (2:ℝ)^a ≤ (2^a)^s := by simpa using pow_le_pow_right₀ t2 hs
  apply le_of_mul_le_mul_left _ (pow_pos np s)
  calc
    _ = ((n:ℝ)^4)^s * (N^s * G) := by unfold G;ring
    _ ≤ ((n:ℝ)^4)^s * (2^a * (T^2*M)^(s+1)) := by gcongr
    _ ≤ ((n:ℝ)^4)^s * ((2^a)^s * ((T^4)^s * M^(s+1))) := by
      rw [mul_pow (T^2) M]
      exact mul_le_mul_of_nonneg_left (mul_le_mul d (mul_le_mul_of_nonneg_right ti (by positivity))
        (by positivity) (by positivity)) (by positivity)
    _ = ((n:ℝ)^4*2^a*T^4)^s * M^(s+1) := by ring
    _ ≤ (decay a * N)^s * M^(s+1) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (numerical ha hn) s)
        (by positivity)
    _ = _ := by unfold M;ring

private theorem sum_decay (s : ℕ) (hs : 1 ≤ s) :
    Summable fun a => (decay a)^s := by
  have q : ‖((9:ℝ)/10)^s‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have h := (summable_pow_mul_geometric_of_norm_lt_one (6*s) q).mul_left ((1458:ℝ)^s)
  refine h.congr fun i => ?_
  unfold decay
  rw [pow_mul,← pow_mul _ s i, mul_comm s i, pow_mul]
  ring



private noncomputable def badSet (n s : ℕ) :=
  (univ : Finset (Fin (s+1) → Equiv.Perm (Fin n))).filter fun p =>
    (∀ i, isFullCycle (p i)) ∧ ¬ spreader (permutationGraph p) (1/512)

private theorem bad_cover (s n : ℕ) (hn : 1024 ≤ n) :
    badSet n s ⊆ (Icc 6 (n/2)).biUnion (groupFail n s) := by
  intro p hp
  obtain ⟨hc,he⟩ := (mem_filter.mp hp).2
  unfold spreader at he
  push Not at he
  obtain ⟨A,ha,h⟩ := he
  let V := neighbors (permutationGraph p) A
  change (V.card : ℝ) < _ at h
  have pos : 1 ≤ A.card := by
    by_contra! hn
    rw [show A.card = 0 by omega,Nat.cast_zero,mul_zero] at h
    exact not_lt.mpr (Nat.cast_nonneg _) h
  have k : 512*V.card < 513*A.card := by
    exact_mod_cast (show 512*(V.card:ℝ) < 513*(A.card:ℝ) by linarith)
  have six : 6 ≤ A.card := by
    by_contra! c
    have g := cy_large (hc 0) pos (show V.card ≤ A.card by omega) hn
    omega
  refine mem_biUnion.mpr ⟨A.card,mem_Icc.mpr ⟨six,ha⟩,
    mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,small_neighbors ?_⟩⟩
  change V.card ≤ _
  omega

private theorem spreading (hs : 1 ≤ s) (hn : 1024 ≤ n) :
    permutationSpreaderFailure true (s+1) n (1/512) ≤
      ((∑' a : ℕ, (decay a)^s) + 1) / (n:ℝ)^(2*s) := by
  let D := (spreadSample n).card
  let C := (cycles n).card
  let Z := (∑' a : ℕ, (decay a)^s)+1
  have zp : 0 ≤ Z := add_nonneg (tsum_nonneg (fun a => pow_nonneg (decay_nn a) s)) zero_le_one
  have dp : 0 < D := card_pos.mpr ⟨Equiv.refl _,mem_univ _⟩
  have cc : D ≤ n*C := cycle_bound (by omega)
  have cp : 0 < C := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at cc;omega)
  have eq : permutationSpreaderFailure true (s+1) n (1/512) = (badSet n s).card / (C:ℝ)^(s+1) := by
    let S := (univ : Finset (Fin (s+1) → Equiv.Perm (Fin n))).filter
      (fun p => ∀ i, isFullCycle (p i))
    have se : S = Fintype.piFinset (fun _ : Fin (s+1) => cycles n) := by
      ext p
      simp [S,Fintype.mem_piFinset,cycles,spreadSample]
    have sc : (S.card:ℝ) = (C:ℝ)^(s+1) := by rw [se];simp [C,Fintype.card_piFinset]
    rw [← sc]
    simp only [permutationSpreaderFailure,forall_const,filter_filter,badSet,S]
  let I := Icc 6 (n/2)
  have c : ((badSet n s).card:ℝ) ≤ ∑ a ∈ I, ((groupFail n s a).card:ℝ) := by
    exact_mod_cast (card_le_card (bad_cover s n hn)).trans card_biUnion_le
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have d : (D:ℝ) ≤ n*(C:ℝ) := by exact_mod_cast cc
  have mass : ((n:ℝ)^4)^s * (badSet n s).card ≤ Z * (D:ℝ)^(s+1) := by
    calc
      _ ≤ ((n:ℝ)^4)^s * ∑ a ∈ I, ((groupFail n s a).card:ℝ) := by gcongr
      _ ≤ ∑ a ∈ I, (decay a)^s * (D:ℝ)^(s+1) := by
        rw [mul_sum]
        exact sum_le_sum fun i h => group_prob hs (mem_Icc.mp h).1 (mem_Icc.mp h).2
      _ ≤ _ := by
        rw [← sum_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact ((sum_decay s hs).sum_le_tsum I (fun i _ => pow_nonneg (decay_nn i) s)).trans
          (le_add_of_nonneg_right (by norm_num))
  have pn : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one np
  rw [eq,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (pow_pos pn (s+1))
  calc
    _ = (n:ℝ)^(s+1+2*s) * (badSet n s).card := by rw [pow_add];ring
    _ ≤ ((n:ℝ)^4)^s * (badSet n s).card := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ np (by omega)) (by positivity)
    _ ≤ Z * (D:ℝ)^(s+1) := mass
    _ ≤ Z * ((n:ℝ)*C)^(s+1) := by gcongr
    _ = _ := by rw [mul_pow];unfold Z; ring

-- The two-vertex graph with d parallel edges is realizable and supercritical in all three models.
open scoped Matrix

private theorem lower_ev {V E : Type} [Fintype E] (G : PairedGraph V E) (z : ℂ) (f : E → ℂ)
    (hf : f ≠ 0) (he : G.nonbacktracking *ᵥ f = z • f) :
    ‖z‖ ≤ G.irredRadius := by
  let T : Module.End ℂ (E → ℂ) := Matrix.toLin' G.nonbacktracking
  unfold PairedGraph.irredRadius
  refine le_csSup ?_ (Set.mem_insert_of_mem _ ⟨z,f,hf,he,rfl⟩)
  refine (((Module.End.finite_hasEigenvalue T).image (fun x => ‖x‖)).insert 0).bddAbove.mono ?_
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | ⟨w,u,hu,hwu,rfl⟩
  · exact Set.mem_insert _ _
  apply Set.mem_insert_of_mem
  refine ⟨w,?_,rfl⟩
  have h : Module.End.HasEigenvector T w u := ⟨Module.End.mem_eigenspace_iff.mpr hwu,hu⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector h



variable {V E : Type}

private def turn (G : PairedGraph V E) (e f : E) : Prop :=
  G.target e = G.source f ∧ G.opposite e ≠ f

private noncomputable def fan (G : PairedGraph V E) (U : Finset E) (v : V) : Finset E :=
  U.filter fun e => G.source e = v

private noncomputable def afterE (G : PairedGraph V E) (S : Finset E) (e : E) : Finset E :=
  S.filter (turn G e)



private theorem walkSum [Fintype E] (G : PairedGraph V E) (u : E → ℂ) (e : E) :
    (G.nonbacktracking *ᵥ u) e = ∑ f ∈ afterE G univ e, u f := by
  simp only [Matrix.mulVec,dotProduct,PairedGraph.nonbacktracking,afterE,turn,
    ite_mul,one_mul,zero_mul,sum_filter]
  apply sum_congr rfl
  intro a _
  have h (p : Prop) (d d' : Decidable p) (x y : ℂ) :
      @ite ℂ p d x y = @ite ℂ p d' x y := by rw [Subsingleton.elim d d']
  exact h _ _ _ _ _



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

private theorem bookReal {k d : ℕ} (hd : k ≤ d) (a : Fin (k*2) ≃ Fin k × Fin 2) :
    realizable .matchings d (book k a) := by
  let g : Fin (k*2) → Fin d × Fin 2 := fun e => (Fin.castLE hd (a e).1,(a e).2)
  have gi : Function.Injective g := by
    intro i j h
    apply a.injective
    apply Prod.ext
    · exact Fin.ext (congrArg (fun p : Fin d × Fin 2 => p.1.val) h)
    · exact congrArg (fun r : Fin d × Fin 2 => r.2) h
  refine ⟨2, fun _ => flipTwo, fun _ => flipTwice, by decide, ⟨1,rfl⟩,
    fun _ => flipNe, Function.Embedding.refl _, ⟨g,gi⟩, fun _ => rfl, ?_⟩
  intro e
  change g (a.symm ((a e).1, flipTwo (a e).2)) = ((g e).1,flipTwo (g e).2)
  simp [g]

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

private theorem nearReal {k d : ℕ} (hd : k ≤ d) (a : Fin (k*2) ≃ Fin k × Fin 2) :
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



private theorem bookStrong {d : ℕ} (hd : 3 ≤ d) (a : Fin (d*2) ≃ Fin d × Fin 2) :
    (book d a).supercritical d := by
  let G := book d a
  let k := d-1
  have ev : G.nonbacktracking *ᵥ (fun _ => (1:ℂ)) = (k:ℂ) • (fun _ => (1:ℂ)) := by
    funext e
    rw [walkSum,sum_const,nsmul_eq_mul,fanNext,bookFan]
    simp [k]
  have nz : (fun _ : Fin (d*2) => (1:ℂ)) ≠ 0 := fun h => one_ne_zero
    (congrFun h ⟨0,by omega⟩)
  have tr := lower_ev G k _ nz ev
  rw [Complex.norm_natCast] at tr
  refine le_trans ?_ tr
  have eq : (d : ℝ) - 1 = k := by
    unfold k
    rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [eq]
  have kp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by unfold k;omega)
  exact Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩

private theorem cyReal (a : Fin (2*s*2) ≃ Fin (2*s) × Fin 2) :
    realizable .cyclicPermutations (2*s) (book (2*s) a) := by
  let b : Fin (2*s) ≃ Fin s × Fin 2 := Fintype.equivOfCardEq (by simp [mul_comm])
  let g : Fin (2*s*2) → (Fin s × Fin 2) × Bool := fun e =>
    (b (a e).1,decide ((a e).2 ≠ (b (a e).1).2))
  have inj : Function.Injective g := by
    intro i j h
    have h1 : (a i).1 = (a j).1 := b.injective (congrArg Prod.fst h)
    refine a.injective (Prod.ext h1 ?_)
    have h2 := congrArg Prod.snd h
    simp only [g,h1] at h2
    generalize (b (a j).1).2 = x at h2
    generalize (a i).2 = y at *
    generalize (a j).2 = z at *
    fin_cases x <;> fin_cases y <;> fin_cases z <;> first | rfl | (revert h2;decide)
  unfold realizable
  rw [show 2*s/2=s by omega]
  refine ⟨2,fun _ => flipTwo,by decide,?_,Function.Embedding.refl _,⟨g,inj⟩,?_,?_⟩
  · intro i v w
    fin_cases v <;> fin_cases w <;> first | exact ⟨0,rfl⟩ | exact ⟨1,by dsimp; decide⟩
  · intro e
    change (a e).2 = if decide ((a e).2 ≠ (b (a e).1).2) then flipTwo (b (a e).1).2 else (b (a e).1).2
    generalize (a e).2 = v
    generalize (b (a e).1).2 = w
    fin_cases v <;> fin_cases w <;> decide
  · intro e
    change g (a.symm ((a e).1, flipTwo (a e).2)) = ((g e).1,!(g e).2)
    simp only [g,a.apply_symm_apply]
    refine Prod.ext rfl ?_
    change decide (flipTwo (a e).2 ≠ (b (a e).1).2) = !(decide ((a e).2 ≠ (b (a e).1).2))
    generalize (a e).2 = v
    generalize (b (a e).1).2 = w
    fin_cases v <;> fin_cases w <;> decide

private theorem orderBound {d : ℕ} {m : Model} (hd : 3 ≤ d) {τ : ℤ}
    (h : IsLeast (supercriticalOrders m d) τ)
    (hr : ∀ a : Fin (d*2) ≃ Fin d × Fin 2, realizable m d (book d a)) :
    τ ≤ (d:ℤ)-2 := by
  let a : Fin (d*2) ≃ Fin d × Fin 2 := Fintype.equivOfCardEq (by simp)
  apply h.2
  exact ⟨2,d*2,book d a,bookConnect _ (by omega) a,hr a,bookStrong hd a,bookOrder d a⟩

private theorem cyCase (s : ℕ) (hs : 2 ≤ s) (τ : ℤ)
    (hτ : IsLeast (supercriticalOrders .cyclicPermutations (2*s)) τ) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, 0 < n → n₀ ≤ n →
      permutationSpreaderFailure true s n γ ≤ C*(n : ℝ)^(-τ) := by
  have h := orderBound (by omega : 3 ≤ 2*s) hτ cyReal
  cases s with
  | zero => omega
  | succ s =>
    have hs' : 1 ≤ s := by omega
    have hn : 0 ≤ ∑' a : ℕ, (decay a)^s := tsum_nonneg (fun a => pow_nonneg (decay_nn a) s)
    refine ⟨1/512,(∑' a : ℕ, (decay a)^s) + 1,by norm_num,by positivity,1024,?_⟩
    intro n np ng
    apply (spreading hs' ng).trans
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hp : 1 ≤ (n:ℝ) := by exact_mod_cast np
    have hx := zpow_le_zpow_right₀ hp (show -((2*s:ℕ):ℤ) ≤ -τ by omega)
    rwa [zpow_neg,zpow_natCast] at hx

-- Encode an involution by the lower endpoints of its two-cycles and its possible fixed point.
private abbrev SubV (n : ℕ) := Finset (Fin n)
private abbrev PP (n : ℕ) := Equiv.Perm (Fin n)
private abbrev VP (n : ℕ) := SubV n × SubV n

private def lower (p : PP n) : SubV n := univ.filter fun x => x < p x
private def fixedP (p : PP n) : SubV n := univ.filter fun x => p x = x

private def joint (p : PP n) (F U V : SubV n) := (U ∪ MapP p V) ∪ F

private theorem in_transport (p : PP n) (h : Function.Involutive p)
    (V : SubV n) (x : Fin n) : x ∈ MapP p V ↔ p x ∈ V := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    change p (p y) ∈ V
    rwa [h y]
  · exact fun hx => mem_map.mpr ⟨p x,hx,h x⟩

private theorem in_lower {p : PP n} {U : SubV n} (hu : U ⊆ lower p)
    {i : Fin n} (hi : i ∈ U) : i < p i := (mem_filter.mp (hu hi)).2

private theorem in_fixed {p : PP n} {F : SubV n} (hf : F ⊆ fixedP p)
    {i : Fin n} (hi : i ∈ F) : p i = i := (mem_filter.mp (hf hi)).2

private theorem joint_parts {p : PP n} (h : Function.Involutive p)
    {F U V : SubV n} (hf : F ⊆ fixedP p) (hu : U ⊆ lower p) (hv : V ⊆ lower p) :
    (joint p F U V).card = U.card+V.card+F.card ∧
    joint p F U V ∩ lower p = U ∧ MapP p (joint p F U V) ∩ lower p = V := by
  have d : Disjoint U (MapP p V) := by
    apply disjoint_left.mpr
    intro x a b
    have c := in_lower hv ((in_transport _ h _ _).mp b)
    rw [h x] at c
    exact not_lt_of_ge c.le (in_lower hu a)
  have e : Disjoint (U ∪ MapP p V) F := by
    apply disjoint_left.mpr
    intro x a b
    have c := in_fixed hf b
    rcases mem_union.mp a with a|a
    · exact (in_lower hu a).ne c.symm
    have hh := (in_transport _ h _ _).mp a
    rw [c] at hh
    exact (in_lower hv hh).ne c.symm
  refine ⟨by rw [joint,card_union_of_disjoint e,card_union_of_disjoint d,MapP,card_map],?_,?_⟩
  · ext x
    simp only [joint,mem_inter,mem_union,in_transport _ h,lower,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨(a|a)|a,b⟩
      · exact a
      · have c := in_lower hv a
        rw [h x] at c
        exact (b.not_ge c.le).elim
      · exact (b.ne (in_fixed hf a).symm).elim
    · exact fun a => ⟨Or.inl (Or.inl a),in_lower hu a⟩
  · ext x
    simp only [joint,mem_inter,mem_union,in_transport _ h,h x,lower,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨(a|a)|a,b⟩
      · have c := in_lower hu a
        rw [h x] at c
        exact (b.not_ge c.le).elim
      · exact a
      · have c := in_fixed hf a
        rw [h x] at c
        exact (b.ne c).elim
    · exact fun a => ⟨Or.inl (Or.inr a),in_lower hv a⟩

private theorem split_joint {p : PP n} (h : Function.Involutive p)
    (A : SubV n) :
    joint p (A ∩ fixedP p) (A ∩ lower p) (MapP p A ∩ lower p) = A := by
  ext x
  simp only [joint,mem_union,in_transport _ h,mem_inter,lower,fixedP,mem_filter,mem_univ,
    true_and,h x]
  rcases lt_trichotomy x (p x) with hx|hx|hx
  · simp [hx,hx.ne.symm,not_lt_of_ge hx.le]
  · simp [hx.symm]
  · simp [hx,hx.ne,not_lt_of_ge hx.le]

private theorem joint_diff {p : PP n} (h : Function.Involutive p)
    (F U V X Y : SubV n) (hu : U ⊆ lower p) (hv : V ⊆ lower p)
    (hx : X ⊆ lower p) (hy : Y ⊆ lower p) (hf : F ⊆ fixedP p) :
    joint p F U V \ joint p F X Y = joint p ∅ (U \ X) (V \ Y) := by
  ext i
  simp only [joint,mem_sdiff,mem_union,in_transport _ h,notMem_empty,or_false]
  rcases lt_trichotomy i (p i) with e|e|e
  · have g : p i ∉ V := fun a => e.not_ge (show p i < i from lt_of_lt_of_eq (in_lower hv a) (h i)).le
    have j : p i ∉ Y := fun a => e.not_ge (show p i < i from lt_of_lt_of_eq (in_lower hy a) (h i)).le
    have k : i ∉ F := fun a => e.ne (in_fixed hf a).symm
    simp [g,j,k]
  · have g : i ∉ U := fun a => (in_lower hu a).ne e
    have j : p i ∉ V := by rw [← e];exact fun a => (in_lower hv a).ne e
    simp [g,j];tauto
  · have g : i ∉ U := fun a => (in_lower hu a).not_ge e.le
    have j : i ∉ X := fun a => (in_lower hx a).not_ge e.le
    have k : i ∉ F := fun a => e.ne (in_fixed hf a)
    simp [g,j,k]

-- Record the split orbits and fully selected orbits, keeping orientation choices separate.
private def layers (p : PP n) (F : SubV n) (a t : ℕ) : Finset (VP n) :=
  univ.filter fun c => c.1 ⊆ lower p ∧ c.2 ⊆ lower p ∧ Disjoint c.1 c.2 ∧
    c.1.card = t ∧ 2*c.2.card+t+F.card = a

private def profile (p : PP n) (A : SubV n) : VP n :=
  let U := A ∩ lower p
  let V := MapP p A ∩ lower p
  ((U \ V) ∪ (V \ U),U ∩ V)

private def stratum (p : PP n) (F : SubV n) (a t : ℕ) :=
  (univ : Finset (SubV n)).filter (fun A =>
    A ∩ fixedP p = F ∧ A.card = a ∧ (A \ MapP p A).card = t)

private theorem layer_ok {p : PP n} (h : Function.Involutive p) {F A : SubV n}
    (hm : A ∈ stratum p F a t) : profile p A ∈ layers p F a t := by
  obtain ⟨hF,hA,ht⟩ := (mem_filter.mp hm).2
  let U := A ∩ lower p
  let V := MapP p A ∩ lower p
  have hu : U ⊆ lower p := inter_subset_right
  have hv : V ⊆ lower p := inter_subset_right
  have hf : F ⊆ fixedP p := hF ▸ inter_subset_right
  have he : joint p F U V = A := hF ▸ split_joint h A
  have he' : joint p F V U = MapP p A := by
    have hh : MapP p (MapP p A) = A := by
      ext x
      rw [in_transport p h,in_transport p h,h x]
    have h0 : MapP p A ∩ fixedP p = F := by
      rw [← hF]
      ext x
      simp only [mem_inter,in_transport p h]
      exact ⟨fun ⟨b,c⟩ => ⟨(in_fixed (Subset.refl _) c) ▸ b,c⟩,
             fun ⟨b,c⟩ => ⟨by rwa [in_fixed (Subset.refl _) c],c⟩⟩
    simpa only [hh,h0] using split_joint h (MapP p A)
  have cnt := (joint_parts h hf hu hv).1
  rw [he,hA] at cnt
  have cnt' := (joint_parts h (empty_subset _) (sdiff_subset.trans hu : U \ V ⊆ _)
      (sdiff_subset.trans hv : V \ U ⊆ _)).1
  rw [← joint_diff h F U V V U hu hv hv hu hf,he,he',ht,card_empty,add_zero] at cnt'
  have dis : Disjoint (U \ V) (V \ U) := by
    exact disjoint_left.mpr fun _ x y => (mem_sdiff.mp x).2 (mem_sdiff.mp y).1
  have hs : ((U \ V) ∪ (V \ U)).card = t := (card_union_of_disjoint dis).trans cnt'.symm
  refine mem_filter.mpr ⟨mem_univ _,union_subset (sdiff_subset.trans hu)
    (sdiff_subset.trans hv),inter_subset_left.trans hu,?_,hs,?_⟩
  · apply disjoint_left.mpr
    intro i x y
    rcases mem_union.mp x with x|x
    · exact (mem_sdiff.mp x).2 (mem_inter.mp y).2
    · exact (mem_sdiff.mp x).2 (mem_inter.mp y).1
  · change 2*(U ∩ V).card+t+F.card = a
    have h1 := card_sdiff_add_card_inter U V
    have h2 := card_sdiff_add_card_inter V U
    rw [inter_comm] at h2
    omega

private theorem stratum_size {p : PP n} (h : Function.Involutive p)
    (F : SubV n) (a t : ℕ) :
    (stratum p F a t).card ≤ (layers p F a t).card * 2^t := by
  rw [← one_mul (stratum p F a t).card]
  apply along _ (profile p) _ 1 _ (fun _ x => layer_ok h x)
  intro c hc
  have size : c.1.powerset.card = 2^t := by rw [card_powerset,(mem_filter.mp hc).2.2.2.2.1]
  rw [one_mul,← size]
  apply card_le_card_of_injOn (fun A => c.1 ∩ A)
  · exact fun _ _ => mem_powerset.mpr inter_subset_left
  · intro A hA B hB he
    have back (X : SubV n) (hx : X ∈ (stratum p F a t).filter (fun Z => profile p Z = c)) :
        joint p F (c.2 ∪ (c.1 ∩ X)) (c.2 ∪ (c.1 \ X)) = X := by
      obtain ⟨hx,hc⟩ := mem_filter.mp hx
      rw [← hc,← (mem_filter.mp hx).2.1]
      apply Eq.trans _ (split_joint h X)
      congr 1 <;> ext y <;> simp only [profile,mem_inter,mem_sdiff,mem_union] <;> tauto
    exact (back A hA).symm.trans ((congrArg₂ (fun D E => joint p F (c.2 ∪ D) (c.2 ∪ E)) he
       (by ext x;have g := Finset.ext_iff.mp he x; simp only [mem_inter,mem_sdiff] at *; tauto)).trans (back B hB))

-- Two such profiles with a balanced orientation give an ordered pair of a-subsets at distance t.
private def pairsT (n a t : ℕ) :=
  (univ : Finset (VP n)).filter fun z =>
    z.1.card = a ∧ z.2.card = a ∧ (z.1 \ z.2).card = t

private def pairCode (p : PP n) (z : VP n) : VP n × VP n :=
  let D := (z.1 \ z.2) ∪ (z.2 \ z.1)
  let E := z.1 ∩ z.2
  ((D ∩ lower p, E ∩ lower p), (MapP p D ∩ lower p, MapP p E ∩ lower p))

private theorem layers_count {p : PP n} (h : Function.Involutive p)
    {F : SubV n} (hf : F ⊆ fixedP p) (a t : ℕ) :
    (layers p F a t).card^2 * t.centralBinom ≤ (pairsT n a t).card := by
  rw [pow_two,← card_product]
  apply byFiber _ (pairCode p)
  rintro ⟨⟨U,V⟩,⟨X,Y⟩⟩ hz
  obtain ⟨hu,hv,duv,cu,cv⟩ := (mem_filter.mp (mem_product.mp hz).1).2
  obtain ⟨hx,hy,dxy,cx,cy⟩ := (mem_filter.mp (mem_product.mp hz).2).2
  dsimp only at hu hv duv cu cv hx hy dxy cx cy
  let I := joint p ∅ U X
  let J := joint p F V Y
  obtain ⟨ci,ri,si⟩ := joint_parts h (empty_subset _) hu hx
  obtain ⟨cj,rj,sj⟩ := joint_parts h hf hv hy
  have di : Disjoint I J := by
    have e := joint_diff h (∅ : SubV n) U X V Y hu hx hv hy (empty_subset _)
    rw [sdiff_eq_self_of_disjoint duv,sdiff_eq_self_of_disjoint dxy] at e
    have dis : Disjoint I (joint p ∅ V Y) := sdiff_eq_self_iff_disjoint.mp e
    apply disjoint_left.mpr
    intro i hi hj
    rcases mem_union.mp hj with b|b
    · exact disjoint_left.mp dis hi (mem_union_left _ b)
    have pi := in_fixed hf b
    simp only [I,joint,mem_union,in_transport _ h,pi,notMem_empty,or_false] at hi
    rcases hi with hi|hi
    · exact (in_lower hu hi).ne pi.symm
    · exact (in_lower hx hi).ne pi.symm
  have ki : I.card = 2*t := by unfold I;rw [ci,cu,cx,card_empty];omega
  have kj : J.card+t = a := by unfold J;rw [cj];omega
  rw [Nat.centralBinom_eq_two_mul_choose,← ki,← card_powersetCard]
  have shape (D : SubV n) (hd : D ⊆ I) :
      (D ∪ J) \ ((I \ D) ∪ J) = D ∧
      ((I \ D) ∪ J) \ (D ∪ J) = I \ D ∧ (D ∪ J) ∩ ((I \ D) ∪ J) = J := by
    have aux (x : Fin n) : x ∈ I → x ∉ J := fun a => disjoint_left.mp di a
    refine ⟨?_,?_,?_⟩ <;> ext x <;> simp only [mem_sdiff,mem_union,mem_inter] <;>
      have h1 := @hd x <;> have h2 := aux x <;> tauto
  apply card_le_card_of_injOn (fun D => (D ∪ J,(I \ D) ∪ J))
  · intro D hd
    obtain ⟨dd,td⟩ := mem_powersetCard.mp hd
    obtain ⟨x,y,z⟩ := shape D dd
    refine mem_filter.mpr ⟨?_,?_⟩
    · refine mem_filter.mpr ⟨mem_univ _,?_⟩
      dsimp only
      rw [x,td,card_union_of_disjoint (di.mono_left dd),
        card_union_of_disjoint (di.mono_left sdiff_subset),card_sdiff_of_subset dd,td]
      omega
    · have dy : D ∪ (I \ D) = I := by rw [union_comm,sdiff_union_of_subset dd]
      simp only [pairCode,x,y,z,dy]
      change ((I ∩ lower p, J ∩ lower p), (MapP p I ∩ lower p, MapP p J ∩ lower p)) = _
      exact Prod.ext (Prod.ext ri rj) (Prod.ext si sj)
  · intro D hd H hh e
    have ex := congrArg (fun w : VP n => w.1 \ w.2) e
    exact (shape D (mem_powersetCard.mp hd).1).1.symm.trans
      (ex.trans (shape H (mem_powersetCard.mp hh).1).1)

private def profilesAt (p : PP n) (a t : ℕ) :=
  (univ : Finset (SubV n)).filter fun A => A.card = a ∧ (A \ MapP p A).card = t

private theorem profile_bound {p : PP n} (h : Function.Involutive p)
    (hf : (fixedP p).card ≤ 1) (a t : ℕ) :
    (profilesAt p a t).card^2 ≤ 4*(t+1)*(pairsT n a t).card := by
  let K := (fixedP p).powerset
  obtain ⟨F,hF,hi⟩ := exists_max_image K (fun F => (stratum p F a t).card)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have e : (profilesAt p a t).card ≤ 2 * (stratum p F a t).card := by
    have H : (profilesAt p a t).card ≤ K.card * (stratum p F a t).card := by
      rw [← one_mul (profilesAt p a t).card]
      apply along _ (fun A => A ∩ fixedP p) K 1 _
        (fun _ _ => mem_powerset.mpr inter_subset_right)
      intro V hv
      rw [one_mul]
      refine le_trans ?_ (hi V hv)
      apply card_le_card
      intro A hx
      obtain ⟨x,y⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_univ _,y,(mem_filter.mp x).2⟩
    apply H.trans
    refine Nat.mul_le_mul_right _ ?_
    rw [show K = (fixedP p).powerset by rfl,card_powerset]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hf).trans (by decide)
  have u : 4^t ≤ (t+1)*t.centralBinom := by
    by_cases ht : 4 ≤ t
    · exact (Nat.four_pow_lt_mul_centralBinom t ht).le.trans (Nat.mul_le_mul_right _ (by omega))
    have ht' : t ≤ 3 := by omega
    interval_cases t <;> decide
  have j := stratum_size h F a t
  have k := layers_count h (mem_powerset.mp hF) a t
  calc
    _ ≤ (2*((layers p F a t).card*2^t))^2 :=
      Nat.pow_le_pow_left (e.trans (Nat.mul_le_mul_left _ j)) _
    _ = 4*(layers p F a t).card^2*4^t := by
      rw [show 4^t = (2^t:ℕ)^2 by rw [← pow_mul,mul_comm,pow_mul];rfl];ring
    _ ≤ 4*(layers p F a t).card^2*((t+1)*t.centralBinom) := Nat.mul_le_mul_left _ u
    _ = 4*(t+1)*((layers p F a t).card^2*t.centralBinom) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ k

-- Conjugation gives the same fibre size for pairs with identical three cell sizes.
private theorem moveFix {B D H : Finset (Fin n)}
    (d : Disjoint B D) (h : Disjoint B H) (e : D.card = H.card) :
    ∃ q : Equiv.Perm (Fin n), (∀ S : SubV n, S ⊆ B → MapP q S = S) ∧ MapP q D = H := by
  let g : D ≃ H := D.equivOfCardEq e
  let f : B ⊕ D → Fin n := Sum.elim Subtype.val Subtype.val
  let w : B ⊕ D → Fin n := Sum.elim Subtype.val (fun i => (g i).val)
  have fi : Function.Injective f := by
    rintro (x|x) (y|y) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · exact (disjoint_left.mp d x.property ((show x.val = y.val from he).symm ▸ y.property)).elim
    · exact (disjoint_left.mp d y.property ((show x.val = y.val from he) ▸ x.property)).elim
    · exact congrArg Sum.inr (Subtype.ext he)
  have wi : Function.Injective w := by
    rintro (x|x) (y|y) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · exact (disjoint_left.mp h x.property ((show x.val = (g y).val from he).symm ▸ (g y).property)).elim
    · exact (disjoint_left.mp h y.property ((show (g x).val = y.val from he) ▸ (g x).property)).elim
    · exact congrArg Sum.inr (g.injective (Subtype.ext he))
  obtain ⟨q,hq⟩ := Equiv.Perm.exists_extending_pair f w fi wi
  refine ⟨q,?_,eq_of_subset_of_card_le ?_ (by simp [MapP,e])⟩
  · intro S hs
    apply eq_of_subset_of_card_le _ (by simp [MapP])
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
    change q i ∈ S
    rwa [show q i = i from hq (.inl ⟨i,hs hi⟩)]
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
    change q i ∈ H
    rw [show q i = (g ⟨i,hi⟩).val from hq (.inr ⟨i,hi⟩)]
    exact (g ⟨i,hi⟩).property


private theorem map_disj (p : PP n) {U V : SubV n} (h : Disjoint U V) :
    Disjoint (MapP p U) (MapP p V) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  obtain ⟨j,hj,hji⟩ := mem_map.mp hy
  exact disjoint_left.mp h hi ((p.injective hji) ▸ hj)

private theorem transit {A B X Y : SubV n}
    (hx : (A,B) ∈ pairsT n a t) (hy : (X,Y) ∈ pairsT n a t) :
    ∃ q : PP n, MapP q A = X ∧ MapP q B = Y := by
  obtain ⟨ha,hb,hab⟩ := (mem_filter.mp hx).2
  obtain ⟨hx,hy,hxy⟩ := (mem_filter.mp hy).2
  dsimp only at ha hb hab hx hy hxy
  have e : (A ∩ B).card = (X ∩ Y).card := by
    have e1 := card_sdiff_add_card_inter A B
    have e2 := card_sdiff_add_card_inter X Y
    omega
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_map_finset_eq (A ∩ B) (X ∩ Y) e
  change MapP p _ = _ at hp
  have d : Disjoint (X ∩ Y) (MapP p (A \ B)) := by
    rw [← hp]
    exact map_disj p (disjoint_sdiff_inter _ _).symm
  have c : (MapP p (A \ B)).card = (X \ Y).card := by rw [MapP,card_map,hab,hxy]
  obtain ⟨r,hr,er⟩ := moveFix d (disjoint_sdiff_inter _ _).symm c
  let g := p.trans r
  have g1 : MapP g (A ∩ B) = X ∩ Y := by rw [map_comp,hp,hr _ (Subset.refl _)]
  have g2 : MapP g (A \ B) = X \ Y := by rw [map_comp,er]
  have g3 : MapP g A = X := by
    have u := congrArg (MapP g) (sdiff_union_inter A B)
    change MapP g ((A \ B) ∪ A ∩ B) = MapP g A at u
    rw [show MapP g ((A \ B) ∪ A ∩ B) = MapP g (A \ B) ∪ MapP g (A ∩ B) from
      map_union _ _,g1,g2,sdiff_union_inter] at u
    exact u.symm
  have d' : Disjoint X (MapP g (B \ A)) := by
    rw [← g3];exact map_disj g disjoint_sdiff
  have c' : (MapP g (B \ A)).card = (Y \ X).card := by
    rw [MapP,card_map,card_sdiff_comm (hb.trans ha.symm),card_sdiff_comm (hy.trans hx.symm),hab,hxy]
  obtain ⟨q,hq,eq⟩ := moveFix d' disjoint_sdiff c'
  refine ⟨g.trans q,by rw [map_comp,g3,hq _ (Subset.refl _)],?_⟩
  have g4 : MapP (g.trans q) (B ∩ A) = Y ∩ X := by
    rw [inter_comm,map_comp,g1,hq _ inter_subset_left,inter_comm]
  have g5 : MapP (g.trans q) (B \ A) = Y \ X := by rw [map_comp,eq]
  have u := congrArg (MapP (g.trans q)) (sdiff_union_inter B A)
  rw [show MapP (g.trans q) ((B \ A) ∪ B ∩ A) =
      MapP (g.trans q) (B \ A) ∪ MapP (g.trans q) (B ∩ A) from map_union _ _,
      g4,g5,sdiff_union_inter] at u
  exact u.symm

private def qualifies (near : Bool) (p : PP n) : Prop :=
  Function.Involutive p ∧ if near then (∃! i, p i = i) else (∀ i, p i ≠ i)

private noncomputable def matching (near : Bool) (n : ℕ) :=
  (spreadSample n).filter (qualifies near)

private noncomputable def takes (near : Bool) (A B : SubV n) :=
  (matching near n).filter fun p => MapP p A = B

private def conjP (q p : PP n) := (q.symm.trans p).trans q

private theorem conj_ok {near : Bool} {p : PP n} (q : PP n) (hp : qualifies near p) :
    qualifies near (conjP q p) := by
  obtain ⟨inv,free⟩ := hp
  have e (x) : conjP q p x = x ↔ p (q.symm x) = q.symm x := by
    change q (p (q.symm x)) = x ↔ _
    exact (q.eq_symm_apply).symm
  refine ⟨fun x => ?_,?_⟩
  · simp [conjP,inv _]
  split at free
  · rename_i h
    rw [ite_eq_left h]
    obtain ⟨x,hx,u⟩ := free
    refine ⟨q x,(e _).mpr (by simpa using hx),?_⟩
    intro y hy
    exact (q.symm_apply_eq.mp (u _ ((e y).mp hy)))
  · rename_i h
    rw [ite_eq_right h]
    exact fun i hi => free _ ((e i).mp hi)

private theorem matching_ok {near : Bool} {p : PP n} (hp : p ∈ matching near n) :
    Function.Involutive p ∧ (fixedP p).card ≤ 1 := by
  obtain ⟨h,hf⟩ := (mem_filter.mp hp).2
  refine ⟨h,card_le_one.mpr ?_⟩
  intro i hi j hj
  have h1 := in_fixed (Subset.refl _) hi
  have h2 := in_fixed (Subset.refl _) hj
  split at hf
  · exact ExistsUnique.unique hf h1 h2
  · exact (hf i h1).elim

private theorem trans_takes {near : Bool} {A B X Y : SubV n}
    (hx : (A,B) ∈ pairsT n a t) (hy : (X,Y) ∈ pairsT n a t) :
    (takes near A B).card ≤ (takes near X Y).card := by
  obtain ⟨q,rfl,rfl⟩ := transit hx hy
  apply card_le_card_of_injOn (conjP q)
  · intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,conj_ok q (mem_filter.mp hm).2⟩,?_⟩
    rw [← he,← map_comp,← map_comp]
    congr 1
    ext i
    simp [conjP]
  · intro p _ r _ e
    apply Equiv.ext
    intro i
    have he := DFunLike.congr_fun e (q i)
    simpa [conjP] using he

private theorem fibre_average {near : Bool} {A B : SubV n}
    (hab : (A,B) ∈ pairsT n a t) (k : ℕ)
    (bound : ∀ p ∈ matching near n, (profilesAt p a t).card ≤ k) :
    (pairsT n a t).card * (takes near A B).card ≤ (matching near n).card * k := by
  let S := (matching near n).sigma (fun p => profilesAt p a t)
  have sz : S.card ≤ (matching near n).card*k := by
    unfold S
    rw [card_sigma]
    exact (sum_le_sum bound).trans (by simp)
  apply le_trans _ sz
  apply byFiber S (fun z => (z.2,MapP z.1 z.2))
  rintro ⟨X,Y⟩ hx
  refine (trans_takes (near:=near) hab hx).trans ?_
  apply card_le_card_of_injOn (fun p => Sigma.mk p X)
  · intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_sigma.mpr ⟨hm,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,?_⟩
    · obtain ⟨j,_,h⟩ := (mem_filter.mp hx).2
      exact ⟨j,he.symm ▸ h⟩
    · exact Prod.ext rfl he
  · intro p _ q _ e
    exact congrArg Sigma.fst e

-- The squared fibre bound, then the sharper bound for a singleton (including the diagonal).
private theorem pair_mass {A B : SubV n}
    (hab : (A,B) ∈ pairsT n a t) :
    n.choose a ≤ (pairsT n a t).card := by
  let S := (univ : SubV n).powersetCard a
  have e : n.choose a = S.card*1 := by simp [S]
  rw [e]
  apply byFiber _ Prod.fst
  intro X hx
  obtain ⟨hA,hB,ht⟩ := (mem_filter.mp hab).2
  dsimp only at hA hB ht
  obtain ⟨q,hq⟩ := Equiv.Perm.exists_map_finset_eq A X (hA.trans (mem_powersetCard.mp hx).2.symm)
  refine card_pos.mpr ⟨(X, MapP q B),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩⟩
  dsimp only
  rw [← hq,MapP,card_map,card_map,← map_sdiff,card_map]
  exact ⟨hA,hB,ht⟩

private theorem takes_sq (near : Bool) {A B : SubV n}
    (hab : (A,B) ∈ pairsT n a t) :
    (pairsT n a t).card * (takes near A B).card^2 ≤
      4*(t+1)*(matching near n).card^2 := by
  have pp := card_pos.mpr (show (pairsT n a t).Nonempty from ⟨_,hab⟩)
  by_cases hv : (matching near n).Nonempty
  · obtain ⟨p,hp,hi⟩ := exists_max_image _ (fun p => (profilesAt p a t).card) hv
    have c := fibre_average hab _ hi
    obtain ⟨h,hf⟩ := matching_ok hp
    have k := profile_bound h hf a t
    apply Nat.le_of_mul_le_mul_left _ pp
    calc
      _ = ((pairsT n a t).card * (takes near A B).card)^2 := by ring
      _ ≤ ((matching near n).card * (profilesAt p a t).card)^2 := Nat.pow_le_pow_left c _
      _ = (matching near n).card^2 * (profilesAt p a t).card^2 := by ring
      _ ≤ (matching near n).card^2 * (4*(t+1)*(pairsT n a t).card) := Nat.mul_le_mul_left _ k
      _ = _ := by ring
  · simp [takes,not_nonempty_iff_eq_empty.mp hv]

private theorem sdiff_one {A B : SubV n} (ha : A.card = 1) (hb : B.card = 1)
    (ne : A ≠ B) : (A \ B).card = 1 := by
  have hi : (A \ B).card ≤ 1 := (card_le_card sdiff_subset).trans ha.le
  have hn : (A \ B).card ≠ 0 := by
    intro h
    exact ne (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h))
      (by rw [ha,hb]))
  omega

private theorem diff_pair_one (n : ℕ) :
    n * (n-1) ≤ (pairsT n 1 1).card := by
  let K := (univ : SubV n).powersetCard 1
  have e : n = K.card := by simp [K]
  conv_lhs => lhs; rw [e]
  apply byFiber _ Prod.fst
  intro X hx
  have k : n-1 = (K.erase X).card := by rw [card_erase_of_mem hx,← e]
  rw [k]
  apply card_le_card_of_injOn (fun Y => (X,Y))
  · intro Y hy
    obtain ⟨h,hY⟩ := mem_erase.mp hy
    have cx := (mem_powersetCard.mp hx).2
    have cy := (mem_powersetCard.mp hY).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cx,cy,sdiff_one cx cy h.symm⟩,rfl⟩
  · intro x _ y _ e
    exact congrArg Prod.snd e

private theorem diag_one {p : PP n} (hf : (fixedP p).card ≤ 1) :
    (profilesAt p 1 0).card ≤ 1 := by
  apply card_le_one.mpr
  have e (X) (hx : X ∈ profilesAt p 1 0) : X = fixedP p := by
    obtain ⟨cx,eq⟩ := (mem_filter.mp hx).2
    have eq' := eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp eq))
      (by rw [MapP,card_map])
    obtain ⟨x,rfl⟩ := card_eq_one.mp cx
    apply eq_of_subset_of_card_le _ (by simpa using hf)
    rw [singleton_subset_iff]
    exact mem_filter.mpr ⟨mem_univ _,by simpa [MapP] using eq'.symm⟩
  intro X hx Y hy
  rw [e X hx,e Y hy]

private theorem takes_one (near : Bool) (hn : 2 ≤ n) {A B : SubV n}
    (ha : A.card = 1) (hb : B.card = 1) :
    n*(takes near A B).card ≤ 2*(matching near n).card := by
  by_cases he : A = B
  · subst B
    have h0 : (A,A) ∈ pairsT n 1 0 :=
      mem_filter.mpr ⟨mem_univ _,ha,ha,by simp⟩
    have z := fibre_average (near:=near) h0 1 (fun _ h => diag_one (matching_ok h).2)
    have m : n ≤ (pairsT n 1 0).card := by simpa using pair_mass h0
    exact (Nat.mul_le_mul_right _ m).trans (z.trans (by omega))
  · have h1 : (A,B) ∈ pairsT n 1 1 :=
      mem_filter.mpr ⟨mem_univ _,ha,hb,sdiff_one ha hb he⟩
    have z := fibre_average (near:=near) h1 n (fun p _ => by
      let K := (univ : SubV n).powersetCard 1
      have c : K.card = n := by simp [K]
      conv_rhs => rw [← c]
      apply card_le_card
      exact fun A ha => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp ha).2.1⟩)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    calc
      _ = n*n*(takes near A B).card := by ring
      _ ≤ n*(2*(n-1))*(takes near A B).card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 2*(n*(n-1)*(takes near A B).card) := by ring
      _ ≤ 2*((matching near n).card*n) := Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_right _ (diff_pair_one n)).trans z)
      _ = _ := by ring

-- Charge the small variation in images to the remaining d-2 samples.
private theorem num_match (ha : 2 ≤ a) (hn : a ≤ n/2) :
    (n:ℝ)^2 * (n.choose (a/512) : ℝ)^12 ≤ decay a * (n.choose a : ℝ) := by
  let N := (n.choose a : ℝ)
  let T := (n.choose (a/512) : ℝ)
  let K := 1458*(a:ℝ)^6
  let q : ℝ := 9/10
  have nN : 0 ≤ N := by unfold N;positivity
  have h : 1 ≤ (a:ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
  have k1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h)
  have k0 := le_trans (by norm_num : (0:ℝ) ≤ 1) k1
  have q0 : 0 ≤ q := by norm_num [q]
  have tp : 1 ≤ T := by
    unfold T
    exact_mod_cast Nat.choose_pos (show a/512 ≤ n by omega)
  change (n:ℝ)^2*T^12 ≤ K*q^a*N
  by_cases hb : a < 6
  · have ei : T = 1 := by simp [T,show a/512 = 0 by omega]
    rw [ei,one_pow,mul_one]
    have le : (n:ℝ)^2 * 3^a ≤ K*N := by
      have b : (n:ℝ)^2 * 3^a ≤ 2*(3*(a:ℝ))^2 * N := by
        unfold N
        exact_mod_cast bigChoose 2 ha hn
      refine b.trans (mul_le_mul_of_nonneg_right ?_ nN)
      unfold K
      nlinarith [pow_le_pow_right₀ h (by decide : 2 ≤ 6)]
    have pq : 1 ≤ (3*q)^a := one_le_pow₀ (by norm_num [q])
    calc
      _ ≤ (n:ℝ)^2*(3*q)^a := le_mul_of_one_le_right (by positivity) pq
      _ = ((n:ℝ)^2 * 3^a) * q^a := by rw [mul_pow];ring
      _ ≤ K*N*q^a := by gcongr
      _ = _ := by ring
  have ct : T^32 ≤ (2:ℝ)^a * N := by
    have c := raiseChoose (n:=n) (t:=a/512) 5 (by norm_num; omega)
    norm_num at c
    have d : (n.choose (a/512))^32 ≤ 2^a * n.choose a := by
      refine c.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (monoChoose (by omega) hn))
    unfold T N
    exact_mod_cast d
  have cn : (n:ℝ)^4 * 3^a ≤ K*N := by
    have b : (n:ℝ)^4 * 3^a ≤ 2*(3*(a:ℝ))^4 * N := by
      unfold N
      exact_mod_cast bigChoose 4 (by omega) hn
    refine b.trans (mul_le_mul_of_nonneg_right ?_ nN)
    unfold K
    nlinarith [pow_le_pow_right₀ h (by decide : 4 ≤ 6)]
  have t0 : 0 ≤ T := by linarith
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  calc
    _ = (n:ℝ)^4 * T^24 := by ring
    _ ≤ (n:ℝ)^4 * (2^a * N) :=
      mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ tp (by decide : 24 ≤ 32)).trans ct) (by positivity)
    _ ≤ (n:ℝ)^4 * ((3*q^2)^a * N) := by
      gcongr;norm_num [q]
    _ = ((n:ℝ)^4 * 3^a)*(q^a)^2*N := by rw [mul_pow 3,← pow_mul q 2 a,mul_comm 2 a,pow_mul];ring
    _ ≤ K*N*(q^a)^2*N := by gcongr
    _ ≤ K*N*(q^a)^2*N*K := le_mul_of_one_le_right (by positivity) k1
    _ = _ := by ring

private noncomputable def falling (a : ℕ) : ℝ :=
  200*(a:ℝ)^4 * ((19:ℝ)/20)^a

private theorem fall_nn (a : ℕ) : 0 ≤ falling a := by unfold falling; positivity

private theorem max_alloc (near : Bool) (ha : 1 ≤ a) (hn : a ≤ n/2)
    {A B : SubV n} (hab : (A,B) ∈ pairsT n a t) :
    (n:ℝ) * (n.choose (a/512) : ℝ)^6 * (takes near A B).card ≤
      falling a * (matching near n).card := by
  obtain ⟨e1,e2,e3⟩ := (mem_filter.mp hab).2
  dsimp only at e1 e2 e3
  by_cases e : a = 1
  · rw [e] at ha hn e1 e2 ⊢
    have u : (n:ℝ) * (takes near A B).card ≤ 2*(matching near n).card := by
      exact_mod_cast takes_one near (by omega) e1 e2
    norm_num [falling]
    nlinarith [Nat.cast_nonneg (α:=ℝ) (matching near n).card]
  have hi : (t:ℝ)+1 ≤ 2*(a:ℝ) := by
    have hh := card_le_card (sdiff_subset : A \ B ⊆ A)
    exact_mod_cast (show t+1 ≤ 2*a by omega)
  let T := (n.choose (a/512) : ℝ)
  let N := (n.choose a : ℝ)
  let C := ((takes near A B).card:ℝ)
  let M := ((pairsT n a t).card : ℝ)
  let D := ((matching near n).card : ℝ)
  have hT : 0 ≤ T := by unfold T;positivity
  have hN : 0 ≤ N := by unfold N;positivity
  have hC : 0 ≤ C := by unfold C;positivity
  have hD : 0 ≤ D := by unfold D;positivity
  have g : M*C^2 ≤ 4*(t+1:ℝ)*D^2 := by
    unfold M C D
    exact_mod_cast takes_sq near hab
  have nn : N ≤ M := by unfold N M;exact_mod_cast pair_mass hab
  have cf : decay a * (4 * (t+1:ℝ)) ≤ falling a ^ 2 := by
    have kp : (a:ℝ) ≤ (a:ℝ)^2 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ (a:ℝ) by exact_mod_cast ha) (by decide : 1 ≤ 2)
    have qp : ((9:ℝ)/10)^a ≤ (((19:ℝ)/20)^2)^a :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have ki : 1458 * (4 * (t+1:ℝ)) ≤ (200:ℝ)^2 * (a:ℝ)^2 := by nlinarith
    calc
      _ = (a:ℝ)^6 * (1458 * (4*(t+1:ℝ))) * ((9:ℝ)/10)^a := by unfold decay;ring
      _ ≤ (a:ℝ)^6 * (200^2 * (a:ℝ)^2) * (((19:ℝ)/20)^2)^a := by gcongr
      _ = _ := by unfold falling;rw [← pow_mul _ 2 a,mul_comm 2 a,pow_mul];ring
  change (n:ℝ)*T^6*C ≤ falling a * D
  have fn := fall_nn a
  have dn := decay_nn a
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  have nT : (n:ℝ)^2*T^12 ≤ decay a*N := num_match (by omega) hn
  calc
    _ = (n:ℝ)^2*T^12 * C^2 := by ring
    _ ≤ decay a*N * C^2 := by gcongr
    _ ≤ decay a*M * C^2 := by gcongr
    _ = decay a*(M*C^2) := by ring
    _ ≤ decay a*(4*(t+1:ℝ)*D^2) := mul_le_mul_of_nonneg_left g dn
    _ = decay a*(4*(t+1:ℝ))*D^2 := by ring
    _ ≤ falling a ^ 2 * D^2 := by gcongr
    _ = _ := by ring

-- For a failure witness, take as centre an image with maximal fibre size among the d images.
private noncomputable def within (near : Bool) (A B : SubV n) (r : ℕ) :=
  (matching near n).filter (fun p =>
    MapP p A ∈ nearSet B r ∧
      (takes near A (MapP p A)).card ≤ (takes near A B).card)

private theorem within_bound (near : Bool) (A B : SubV n) (hr : t ≤ n/2) :
    (within near A B t).card ≤ n.choose t ^2 * (takes near A B).card := by
  have w : (within near A B t).card ≤ (nearSet B t).card * (takes near A B).card := by
    rw [← one_mul (within near A B t).card]
    apply along _ (fun p => MapP p A) _ 1 _ (fun _ h => (mem_filter.mp h).2.1)
    intro C _
    rw [one_mul]
    by_cases e : (takes near A C).card ≤ (takes near A B).card
    · apply le_trans _ e
      apply card_le_card
      intro p hp
      obtain ⟨h,g⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_filter.mp h).1,g⟩
    · have z : ((within near A B t).filter fun p => MapP p A = C) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨h,rfl⟩ := mem_filter.mp hp
        exact e (mem_filter.mp h).2.2
      rw [z,card_empty]
      exact Nat.zero_le _
  exact w.trans (Nat.mul_le_mul_right _ (near_card B hr))

private noncomputable def sphere (near : Bool) (d a : ℕ) (b : VP n) :=
  Fintype.piFinset (fun _ : Fin d => within near b.1 b.2 (a/512))

private noncomputable def aroundT (near : Bool) (n d a t : ℕ) :=
  (pairsT n a t).biUnion (sphere near d a)

private noncomputable def failure (near : Bool) (n d : ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => matching near n)).filter fun p =>
    ∃ h : ∀ j, Function.Involutive (p j), ¬ spreader (matchingGraph p h) (1/512)

private theorem match_cover (near : Bool) (n d : ℕ) (hd : 3 ≤ d) :
    failure near n d ⊆ (Icc 1 (n/2)).biUnion (fun a =>
      (range (a+1)).biUnion (aroundT near n d a)) := by
  intro p hp
  obtain ⟨ps,h,he⟩ := mem_filter.mp hp
  unfold spreader at he
  push Not at he
  obtain ⟨A,ha,g⟩ := he
  let N := neighbors (matchingGraph p h) A
  change (N.card : ℝ) < _ at g
  have pos : 1 ≤ A.card := by
    by_contra! hn
    rw [show A.card = 0 by omega,Nat.cast_zero,mul_zero] at g
    exact not_lt.mpr (Nat.cast_nonneg _) g
  have k : 512*N.card < 513*A.card := by
    exact_mod_cast (show 512*(N.card:ℝ) < 513*(A.card:ℝ) by linarith)
  have im (i : Fin d) : MapP (p i) A ⊆ N := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact mem_filter.mpr ⟨mem_univ _,x,hx,(i,x),rfl,rfl⟩
  obtain ⟨j,_,hm⟩ := exists_max_image univ (fun i => (takes near A (MapP (p i) A)).card)
    ⟨⟨0,by omega⟩,mem_univ _⟩
  let B := MapP (p j) A
  have cb : B.card = A.card := card_map _
  have hnb : (N \ B).card ≤ A.card/512 := by
    rw [card_sdiff_of_subset (im j),cb]
    omega
  have sub := card_le_card (sdiff_subset : A \ B ⊆ A)
  refine mem_biUnion.mpr ⟨A.card,mem_Icc.mpr ⟨pos,ha⟩,
    mem_biUnion.mpr ⟨(A \ B).card,mem_range.mpr (by omega),
      mem_biUnion.mpr ⟨(A,B),mem_filter.mpr ⟨mem_univ _,rfl,cb,rfl⟩,?_⟩⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mp ps i,?_,hm i (mem_univ _)⟩
  exact near_mem (cb.trans (card_map _).symm)
    ((card_le_card (sdiff_subset_sdiff (im i) (Subset.refl _))).trans hnb)

-- Sum the failures at fixed size and overlap, then over all overlaps and sizes.
private theorem aroundT_bound (near : Bool) (hs : 1 ≤ s)
    (ha : 1 ≤ a) (hn : a ≤ n/2) (ht : t ≤ a) :
    (n:ℝ)^s * (aroundT near n (s+2) a t).card ≤
      (4*((a:ℝ)+1) * (falling a)^s)*((matching near n).card : ℝ)^(s+2) := by
  by_cases hp : (pairsT n a t).Nonempty
  · obtain ⟨⟨A,B⟩,hab,hi⟩ := exists_max_image _ (fun b =>
      (sphere near (s+2) a b).card) hp
    let D := ((matching near n).card:ℝ)
    let C := ((takes near A B).card:ℝ)
    let M := ((pairsT n a t).card:ℝ)
    let T := (n.choose (a/512) : ℝ)
    have hD : 0 ≤ D := by unfold D;positivity
    have hC : 0 ≤ C := by unfold C;positivity
    have hM : 0 ≤ M := by unfold M;positivity
    have tp : 1 ≤ T := by
      unfold T
      exact_mod_cast Nat.choose_pos (show a/512 ≤ n by omega)
    have hT : 0 ≤ T := by linarith
    have w : ((aroundT near n (s+2) a t).card:ℝ) ≤ M*(T^2*C)^(s+2) := by
      have h : (aroundT near n (s+2) a t).card ≤
          (pairsT n a t).card*(n.choose (a/512)^2*(takes near A B).card)^(s+2) := by
        have bound : (sphere near (s+2) a (A,B)).card ≤
            (n.choose (a/512)^2*(takes near A B).card)^(s+2) := by
          simp only [sphere,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
          exact Nat.pow_le_pow_left (within_bound near A B (by omega)) _
        apply card_biUnion_le.trans
        apply (sum_le_sum fun i h => (hi i h).trans bound).trans
        simp
      unfold M T C
      exact_mod_cast h
    have g : M*C^2 ≤ 4*((a:ℝ)+1)*D^2 := by
      have y : M*C^2 ≤ 4*((t:ℝ)+1)*D^2 := by
        unfold M C D
        exact_mod_cast takes_sq near hab
      apply y.trans
      gcongr
    have hq : (n:ℝ)*T^6*C ≤ falling a*D := max_alloc near ha hn hab
    have ht' : (T^2)^(s+2) ≤ (T^6)^s := by
      rw [← pow_mul,← pow_mul]; exact pow_le_pow_right₀ tp (by omega)
    have fn := fall_nn a
    calc
      _ ≤ (n:ℝ)^s * (M*(T^2*C)^(s+2)) := by gcongr
      _ = (n:ℝ)^s * (M*((T^2)^(s+2)*C^(s+2))) := by rw [mul_pow (T^2)]
      _ ≤ (n:ℝ)^s * (M*((T^6)^s*C^(s+2))) := by gcongr
      _ = (M*C^2)*((n:ℝ)*T^6*C)^s := by rw [pow_add C];simp only [mul_pow];ring
      _ ≤ (4*((a:ℝ)+1)*D^2)*(falling a*D)^s := by gcongr
      _ = _ := by unfold D;rw [pow_add _ s 2,mul_pow];ring
  · simp [aroundT,not_nonempty_iff_eq_empty.mp hp]
    have := fall_nn a
    positivity

private noncomputable def expense (s a : ℕ) : ℝ :=
  16*(a:ℝ)^2 * (falling a)^s

private theorem expense_nn (s a : ℕ) : 0 ≤ expense s a := by
  have := fall_nn a
  unfold expense
  positivity

private theorem sum_expense (s : ℕ) (hs : 1 ≤ s) : Summable (expense s) := by
  have q : ‖((19:ℝ)/20)^s‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have h := (summable_pow_mul_geometric_of_norm_lt_one (2+4*s) q).mul_left (16*(200:ℝ)^s)
  refine h.congr fun i => ?_
  unfold expense falling
  rw [pow_add,pow_mul,← pow_mul _ s i, mul_comm s i, pow_mul]
  ring

private theorem failure_count (near : Bool) (n : ℕ) (hs : 1 ≤ s) :
    (n:ℝ)^s * (failure near n (s+2)).card ≤
      ((∑' a : ℕ, expense s a)+1) * ((matching near n).card:ℝ)^(s+2) := by
  let D := ((matching near n).card:ℝ)
  let K := Icc 1 (n/2)
  let groups (a : ℕ) := (range (a+1)).biUnion (aroundT near n (s+2) a)
  have dp : 0 ≤ D := by unfold D;positivity
  have p (a) (ha : a ∈ K) : (n:ℝ)^s * (groups a).card ≤ expense s a*D^(s+2) := by
    obtain ⟨ha,hn⟩ := mem_Icc.mp ha
    have q : ((groups a).card:ℝ) ≤
        ∑ t ∈ range (a+1), ((aroundT near n (s+2) a t).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s:=range (a+1)) (t:=aroundT near n (s+2) a))
    have fn := fall_nn a
    calc
      _ ≤ (n:ℝ)^s * ∑ t ∈ range (a+1), ((aroundT near n (s+2) a t).card:ℝ) := by gcongr
      _ ≤ ∑ _t ∈ range (a+1), (4*((a:ℝ)+1)*(falling a)^s)*D^(s+2) := by
        rw [mul_sum]
        apply sum_le_sum
        intro t ht
        exact aroundT_bound near hs ha hn (Nat.le_of_lt_succ (mem_range.mp ht))
      _ = (4*((a:ℝ)+1)^2)*(falling a)^s*D^(s+2) := by
        rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        ring
      _ ≤ _ := by
        unfold expense
        have u : 1 ≤ (a:ℝ) := by exact_mod_cast ha
        have v : 4*((a:ℝ)+1)^2 ≤ 16*(a:ℝ)^2 := by nlinarith
        gcongr
  have mc : ((failure near n (s+2)).card : ℝ) ≤ ∑ a ∈ K, ((groups a).card : ℝ) := by
    exact_mod_cast (card_le_card (match_cover near n (s+2) (by omega))).trans card_biUnion_le
  calc
    _ ≤ (n:ℝ)^s * ∑ a ∈ K, ((groups a).card : ℝ) := by gcongr
    _ ≤ ∑ a ∈ K, expense s a * D^(s+2) := by rw [mul_sum];exact sum_le_sum p
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact ((sum_expense s hs).sum_le_tsum K (fun i _ => expense_nn s i)).trans
        (le_add_of_nonneg_right (by norm_num))

private theorem failure_frac (near : Bool) (d n : ℕ) :
    matchingSpreaderFailure near d n (1/512) =
      (failure near n d).card / ((matching near n).card:ℝ)^d := by
  let Ω := (univ : Finset (Fin d → PP n)).filter fun p =>
    (∀ j, Function.Involutive (p j)) ∧
    if near then (∀ j, ∃! a, p j a = a) else (∀ j a, p j a ≠ a)
  have he : Ω = Fintype.piFinset (fun _ : Fin d => matching near n) := by
    ext p
    cases near <;> simp [Ω,Fintype.mem_piFinset,matching,spreadSample,qualifies,forall_and]
  have hc : ((Fintype.piFinset (fun _ : Fin d => matching near n)).card : ℝ) =
      ((matching near n).card:ℝ)^d := by simp [Fintype.card_piFinset]
  unfold matchingSpreaderFailure
  change ((Ω.filter _).card:ℝ) / Ω.card = _
  rw [he,hc]
  rfl

private theorem match_prob (near : Bool) (hs : 1 ≤ s) (hn : 0 < n) :
    matchingSpreaderFailure near (s+2) n (1/512) ≤
      ((∑' a : ℕ, expense s a)+1)/(n:ℝ)^s := by
  rw [failure_frac]
  have z : 0 ≤ ∑' a : ℕ, expense s a := tsum_nonneg (expense_nn s)
  by_cases e : (matching near n).card = 0
  · rw [e,Nat.cast_zero,zero_pow (by omega : s+2 ≠ 0),div_zero]
    positivity
  have d : 0 < (matching near n).card := Nat.pos_of_ne_zero e
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm]
  exact failure_count near n hs

theorem solution : Audit.A9224.claim_87 := by
  constructor
  · exact fun _ _ => cyCase
  intro ε _ d hd near τ hτ
  have h := orderBound hd hτ (by
    intro a
    cases near
    · exact bookReal le_rfl a
    · exact nearReal le_rfl a)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ d by omega)
  have hs : 1 ≤ s := by omega
  have hn : 0 ≤ ∑' a : ℕ, expense s a := tsum_nonneg (expense_nn s)
  refine ⟨1/512,(∑' a : ℕ, expense s a) + 1,by norm_num,by positivity,1,?_⟩
  intro n np _ _
  apply (match_prob near hs np).trans
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast np
  have hx := zpow_le_zpow_right₀ hp (show -(s:ℤ) ≤ -τ by omega)
  rwa [zpow_neg,zpow_natCast] at hx

end Sub.S11032
