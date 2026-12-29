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

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11005

-- Retain the first declarations of the two namespaces opened in A9224's
-- transitive source context. The inline compiler prunes those openings' dependencies.
open Audit.A9224.Friedman0405020PolynomialReadback (coefficientNorm)
open Audit.A9224.Friedman0405020LateReadback (outgoing)
open Audit.A9224 Audit.A9224.Friedman0405020TangleReadback
open Audit.A9224.Friedman0405020LateReadback Finset
open scoped Classical
variable {n s a t : ℕ}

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

private theorem largeChoose (ha : 2 ≤ a) (hn : a ≤ n/2) :
    n^2 * 3^a ≤ 36*a^2 * n.choose a := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  subst n
  have hj : 3^j ≤ 2 * i.choose j := by
    apply (binomGrowth j).trans
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
  have hi : (i+2)^2 ≤ 2*((i+2)*(i+1)) := by nlinarith
  calc
    _ = (i+2)^2 * (3^j * 9) := by rw [pow_add];rfl
    _ ≤ 2*((i+2)*(i+1)) * ((2*i.choose j)*9) :=
      Nat.mul_le_mul hi (Nat.mul_le_mul_right _ hj)
    _ = 36*(i+2)*((i+1)*i.choose j) := by ring
    _ = 36*((i+2)*(i+1).choose (j+1))*(j+1) := by
      rw [Nat.add_one_mul_choose_eq];ring
    _ = 36*((i+2).choose (j+2)*(j+2))*(j+1) := by
      rw [Nat.add_one_mul_choose_eq (i+1) (j+1)]
    _ ≤ _ := by
      calc
        _ ≤ 36*((i+2).choose (j+2)*(j+2))*(j+2) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring

private noncomputable def decay (a : ℕ) := 36*(a:ℝ)^2 * ((9:ℝ)/10)^a

private theorem decay_nn (a : ℕ) : 0 ≤ decay a := by unfold decay; positivity

private theorem numerical (ha : 1 ≤ a) (hn : a ≤ n/2) :
    (n:ℝ) * 2^a * (n.choose (a/512) : ℝ)^4 ≤ decay a * (n.choose a : ℝ) := by
  have np : 1 ≤ n := by omega
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast np
  by_cases e : a = 1
  · subst a
    norm_num [decay]
    linarith
  have aa : 2 ≤ a := by omega
  let N := (n.choose a : ℝ)
  let T := (n.choose (a/512) : ℝ)
  let K := 36*(a:ℝ)^2
  let q : ℝ := 9/10
  have nN : 0 ≤ N := by unfold N;positivity
  have k1 : 1 ≤ K := by
    have h : 2 ≤ (a:ℝ) := by exact_mod_cast aa
    unfold K
    nlinarith
  have ct : T^32 ≤ (2:ℝ)^a * N := by
    have c := raiseChoose (n:=n) (t:=a/512) 5 (by norm_num; omega)
    norm_num at c
    have d : (n.choose (a/512))^32 ≤ 2^a * n.choose a := by
      refine c.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (monoChoose (by omega) hn))
    unfold T N
    exact_mod_cast d
  have cn : (n:ℝ)^2 * 3^a ≤ K*N := by
    unfold K N
    exact_mod_cast largeChoose aa hn
  have t0 : 0 ≤ T := by unfold T; positivity
  have k0 := le_trans (by norm_num : (0:ℝ) ≤ 1) k1
  have q0 : 0 ≤ q := by norm_num [q]
  change (n:ℝ)*2^a*T^4 ≤ K*q^a*N
  apply (pow_le_pow_iff_left₀ (by positivity) (by unfold K q;positivity) (by decide : 8 ≠ 0)).mp
  have hp : ((2:ℝ)^9)^a ≤ (3^7 * q^8)^a := by
    apply pow_le_pow_left₀ (by norm_num)
    norm_num [q]
  calc
    _ = (n:ℝ)^8 * (2^a)^8 * T^32 := by ring
    _ ≤ (n:ℝ)^8 * (2^a)^8 * (2^a * N) := by gcongr
    _ = (n:ℝ)^8 * (2^9)^a * N := by rw [← pow_mul (2:ℝ) 9 a, mul_comm 9 a,pow_mul];ring
    _ ≤ ((n:ℝ)^2)^7 * (3^7*q^8)^a * N := by
      rw [← pow_mul (n:ℝ) 2 7]
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (pow_le_pow_right₀ nn (by decide : 8 ≤ 2*7)) hp (by positivity) (by positivity)) nN
    _ = ((n:ℝ)^2 * 3^a)^7 * (q^a)^8 * N := by rw [mul_pow (3^7:ℝ) (q^8), ← pow_mul 3 7 a, ← pow_mul q 8 a, mul_comm 7 a, mul_comm 8 a,pow_mul,pow_mul];ring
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

private theorem group_prob (hs : 1 ≤ s) (ha : 1 ≤ a) (hn : a ≤ n/2) :
    (n:ℝ)^s * (groupFail n s a).card ≤ decay a ^ s * ((spreadSample n).card:ℝ) ^ (s+1) := by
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
    _ = (n:ℝ)^s * (N^s * G) := by unfold G;ring
    _ ≤ (n:ℝ)^s * (2^a * (T^2*M)^(s+1)) := by gcongr
    _ ≤ (n:ℝ)^s * ((2^a)^s * ((T^4)^s * M^(s+1))) := by
      rw [mul_pow (T^2) M]
      exact mul_le_mul_of_nonneg_left (mul_le_mul d (mul_le_mul_of_nonneg_right ti (by positivity))
        (by positivity) (by positivity)) (by positivity)
    _ = ((n:ℝ)*2^a*T^4)^s * M^(s+1) := by ring
    _ ≤ (decay a * N)^s * M^(s+1) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (numerical ha hn) s)
        (by positivity)
    _ = _ := by unfold M;ring

private theorem sum_decay (s : ℕ) (hs : 1 ≤ s) :
    Summable fun a => (decay a)^s := by
  have q : ‖((9:ℝ)/10)^s‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have h := (summable_pow_mul_geometric_of_norm_lt_one (2*s) q).mul_left ((36:ℝ)^s)
  refine h.congr fun i => ?_
  unfold decay
  rw [pow_mul,← pow_mul _ s i, mul_comm s i, pow_mul]
  ring

private noncomputable def badSet (n s : ℕ) :=
  (univ : Finset (Fin (s+1) → Equiv.Perm (Fin n))).filter fun p =>
    ¬ spreader (permutationGraph p) (1/512)

private theorem bad_cover (s n : ℕ) :
    badSet n s ⊆ (Icc 1 (n/2)).biUnion (groupFail n s) := by
  intro p hp
  have he := (mem_filter.mp hp).2
  unfold spreader at he
  push Not at he
  obtain ⟨A,ha,h⟩ := he
  let V := neighbors (permutationGraph p) A
  change (V.card : ℝ) < _ at h
  have pos : 1 ≤ A.card := by
    by_contra! hn
    rw [show A.card = 0 by omega,Nat.cast_zero,mul_zero] at h
    exact not_lt.mpr (Nat.cast_nonneg _) h
  refine mem_biUnion.mpr ⟨A.card,mem_Icc.mpr ⟨pos,ha⟩,
    mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,small_neighbors ?_⟩⟩
  have k : 512*V.card < 513*A.card := by
    exact_mod_cast (show 512*(V.card:ℝ) < 513*(A.card:ℝ) by linarith)
  change V.card ≤ _
  omega

private theorem spreading (hs : 1 ≤ s) (hn : 1 ≤ n) :
    permutationSpreaderFailure false (s+1) n (1/512) ≤
      ((∑' a : ℕ, (decay a)^s) + 1) / (n:ℝ)^s := by
  let D := (spreadSample n).card
  have dp : 0 < D := card_pos.mpr ⟨Equiv.refl _,mem_univ _⟩
  have sample : ((univ : Finset (Fin (s+1) → Equiv.Perm (Fin n))).card : ℝ) = (D:ℝ)^(s+1) := by
    simp [D]
  have eq : permutationSpreaderFailure false (s+1) n (1/512) = (badSet n s).card / (D:ℝ)^(s+1) := by
    rw [← sample]
    simp only [permutationSpreaderFailure, Bool.false_eq_true, false_implies,
      filter_true,badSet]
  rw [eq,div_le_div_iff₀ (by positivity) (by positivity),mul_comm]
  let I := Icc 1 (n/2)
  have c : ((badSet n s).card:ℝ) ≤ ∑ a ∈ I, ((groupFail n s a).card:ℝ) := by
    exact_mod_cast (card_le_card (bad_cover s n)).trans card_biUnion_le
  calc
    _ ≤ (n:ℝ)^s * ∑ a ∈ I, ((groupFail n s a).card:ℝ) := by gcongr
    _ ≤ ∑ a ∈ I, (decay a)^s * (D:ℝ)^(s+1) := by
      rw [mul_sum]
      exact sum_le_sum fun i h => group_prob hs (mem_Icc.mp h).1 (mem_Icc.mp h).2
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact ((sum_decay s hs).sum_le_tsum I (fun i _ => pow_nonneg (decay_nn i) s)).trans
        (le_add_of_nonneg_right (by norm_num))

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

private def bouquet (a : Fin (s*2) ≃ Fin s × Bool) :
    PairedGraph (Fin 1) (Fin (s*2)) where
  source _ := 0
  opposite e := a.symm ((a e).1,!(a e).2)
  opposite_involutive e := by simp

private theorem bouquet_order (a : Fin (s*2) ≃ Fin s × Bool) :
    (bouquet a).order ≤ (s:ℤ)-1 := by
  let q := Quotient.mk (bouquet a).edgePairSetoid
  let f := fun i : Fin s => q (a.symm (i,false))
  have surj : Function.Surjective f := by
    intro b
    obtain ⟨e,rfl⟩ := Quotient.mk_surjective b
    obtain ⟨⟨i,j⟩,rfl⟩ := a.symm.surjective e
    refine ⟨i,?_⟩
    apply Quotient.sound
    change a.symm (i,j) = a.symm (i,false) ∨ a.symm (i,j) =
        (bouquet a).opposite (a.symm (i,false))
    cases j
    · exact Or.inl rfl
    · right
      simp [bouquet]
  have eq := Nat.card_le_card_of_surjective f surj
  rw [PairedGraph.order]
  simp only [Nat.card_fin] at eq ⊢
  exact sub_le_sub (Int.ofNat_le.mpr eq) le_rfl


private theorem bouquet_critical (hs : 2 ≤ s) (a : Fin (s*2) ≃ Fin s × Bool) :
    (bouquet a).supercritical (2*s) := by
  let G := bouquet a
  let k := s*2 - 1
  have ev : G.nonbacktracking *ᵥ (fun _ => (1:ℂ)) = (k:ℂ) • (fun _ => (1:ℂ)) := by
    funext e
    have hc : (univ.erase (G.opposite e)).card = k := by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    calc
      _ = ∑ f ∈ univ.erase (G.opposite e), (1:ℂ) := by
        have eq : univ.erase (G.opposite e) = univ.filter (fun f => G.opposite e ≠ f) := by
          ext f
          simp [eq_comm]
        rw [eq,sum_filter]
        simp only [Matrix.mulVec,dotProduct,PairedGraph.nonbacktracking,PairedGraph.target,
          G,bouquet,true_and,mul_one]
      _ = _ := by rw [sum_const,hc]; simp
  have nz : (fun _ : Fin (s*2) => (1:ℂ)) ≠ 0 := fun h => one_ne_zero
    (congrFun h ⟨0,by omega⟩)
  have tr := lower_ev G k _ nz ev
  rw [Complex.norm_natCast] at tr
  refine le_trans ?_ tr
  have eq : ((2*s:ℕ) : ℝ) - 1 = k := by
    unfold k
    rw [Nat.cast_sub (by omega),Nat.cast_one,mul_comm s 2]
  rw [eq]
  have kp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by unfold k;omega)
  exact Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩

private theorem fundBound (hs : 2 ≤ s) {τ : ℤ}
    (h : IsLeast (supercriticalOrders .permutations (2*s)) τ) :
    τ ≤ (s:ℤ)-1 := by
  let a : Fin (s*2) ≃ Fin s × Bool := Fintype.equivOfCardEq (by simp)
  apply le_trans _ (bouquet_order a)
  apply h.2
  refine ⟨1,s*2,bouquet a,⟨0,fun v => ?_⟩,?_,bouquet_critical hs a,rfl⟩
  · rw [Subsingleton.elim v 0]
  · unfold realizable
    rw [show 2*s/2=s by omega]
    refine ⟨1,fun _ => Equiv.refl _,by decide,Function.Embedding.refl _,
      ⟨fun e => (((a e).1,0),(a e).2),?_⟩,?_,?_⟩
    · intro i j e
      have f := congrArg (fun x : (Fin s × Fin 1) × Bool => (x.1.1,x.2)) e
      exact a.injective f
    · intro e
      exact Subsingleton.elim _ _
    · intro e
      change (((a (a.symm ((a e).1,!(a e).2))).1, (0 : Fin 1)),
        (a (a.symm ((a e).1,!(a e).2))).2) = (((a e).1,0),!(a e).2)
      simp

theorem solution : Audit.A9224.claim_82 := by
  intro ε _ s hs τ hτ
  have h := fundBound hs hτ
  cases s with
  | zero => omega
  | succ s =>
    have hs' : 1 ≤ s := by omega
    have hn : 0 ≤ ∑' a : ℕ, (decay a)^s := tsum_nonneg (fun a => pow_nonneg (decay_nn a) s)
    refine ⟨1/512,(∑' a : ℕ, (decay a)^s) + 1,by norm_num,by positivity,1,?_⟩
    intro n np _
    apply (spreading hs' np).trans
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hp : 1 ≤ (n:ℝ) := by exact_mod_cast np
    have hx := zpow_le_zpow_right₀ hp (show -(s:ℤ) ≤ -τ by omega)
    rwa [zpow_neg,zpow_natCast] at hx

end Sub.S11005
