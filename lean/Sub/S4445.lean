import Audit.A4292
import Audit.A4292s38

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4445

open Audit.A4292.Friedman0405020WalkReadback
open Audit.A4292.Friedman0405020LateReadback (walkFeasible)
open Audit.A4292s38 Finset
open scoped Classical

variable {d k n m : ℕ}

def other (w : WordD d k) : Word (d/2) k := fun i => ((w i).1,!(w i).2)

theorem other_source (w : WordD d k) (t : Visits k n) (i : Fin k) :
    source (other w) t i = t (entry w i) := by
  unfold source other entry
  cases (w i).2 <;> rfl

theorem other_target (w : WordD d k) (t : Visits k n) (i : Fin k) :
    target (other w) t i = t (exitPos w i) := by
  unfold target other exitPos
  cases (w i).2 <;> rfl

theorem other_feasible (w : WordD d k) (t : Visits k n) :
    walkFeasible (other w) t ↔ ∃ g, follows w t g := by
  unfold walkFeasible follows
  simp only [other_source,other_target]
  rfl

theorem same_rows (t : Visits k n) (i j : Fin (k+1)) :
    shape t i = shape t j ↔ t i = t j := by
  constructor
  · intro h
    exact (congrFun h j).mpr rfl
  · intro h
    funext l
    unfold shape
    rw [h]

theorem count_classes {ι α β : Type} (f : ι → α) (g : ι → β)
    (h : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ e : Set.range f ≃ Set.range g, ∀ i, e ⟨f i,i,rfl⟩ = ⟨g i,i,rfl⟩ := by
  choose idx hx using (show ∀ u : Set.range f, ∃ i, f i = u.val from fun u => u.property)
  let T : Set.range f → Set.range g := fun u => ⟨g (idx u),idx u,rfl⟩
  have app (i) : T ⟨f i,i,rfl⟩ = ⟨g i,i,rfl⟩ :=
    Subtype.ext ((h _ _).mp (hx _))
  have hj : Function.Injective T := by
    intro u v eq
    exact Subtype.ext ((hx _).symm.trans (((h _ _).mpr (congrArg Subtype.val eq)).trans (hx _)))
  have hs : Function.Surjective T := by
    rintro ⟨_,i,rfl⟩
    exact ⟨_,app i⟩
  exact ⟨Equiv.ofBijective T ⟨hj,hs⟩,app⟩

theorem count_image {ι α β : Type} [Fintype ι] [DecidableEq β]
    (f : ι → α) (g : ι → β) (h : ∀ i j, f i = f j ↔ g i = g j) (t : Finset ι) :
    Nat.card (f '' (t : Set ι)) = (t.image g).card := by
  obtain ⟨e,_⟩ := count_classes (fun i : t => f i) (fun i : t => g i) (fun a b => h _ _)
  have eq := Nat.card_congr e
  have a (Y : Type) (p : ι → Y) : Set.range (fun i : t => p i) = p '' (t:Set ι) := by
    ext x
    simp
  rw [a,a] at eq
  refine eq.trans ?_
  rw [←Finset.coe_image,Nat.card_coe_set_eq,Set.ncard_coe_finset]

theorem same_vertices (t : Visits k n) : vertices (shape t) = visited t := by
  have h := count_image (shape t) t (same_rows t) univ
  simpa [vertices,visited] using h

theorem same_inputs (w : WordD d k) (t : Visits k n) (j : Fin (d/2)) :
    inputs w (shape t) j = prescribed (other w) t j := by
  have h := count_image (fun i => shape t (entry w i)) (source (other w) t)
    (by intro i j; rw [other_source,other_source];exact same_rows _ _ _) (stepPositions (other w) j)
  have e : ({i | (w i).1 = j} : Set (Fin k)) = ↑(stepPositions (other w) j) := by
    ext i
    exact (show (w i).1 = j ↔ i ∈ stepPositions (other w) j from
      ⟨fun h => mem_filter.mpr ⟨mem_univ _,h⟩,fun h => (mem_filter.mp h).2⟩)
  unfold inputs
  rw [e]
  exact h

theorem same_order (w : WordD d k) (t : Visits k n) :
    orderW w (shape t) = order (other w) t := by
  simp only [orderW,edges,same_inputs,same_vertices,order,forced]

theorem same_prob (w : WordD d k) (t : Visits k n) : chance w t = walkProbability (other w) t := by
  let A := fun j => satisfying (other w) t j
  have mapOK (g : SymDraw d n) : follows w t g ↔ ∀ j, g j ∈ A j := by
    constructor
    · intro h j
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro i hi
      have a : (w i).1 = j := (mem_filter.mp hi).2
      rw [other_source,other_target,←a]
      exact h _
    · intro h i
      have b := (mem_filter.mp (h (w i).1)).2 i (mem_filter.mpr ⟨mem_univ _,rfl⟩)
      rw [other_source,other_target] at b
      exact b
  have eq : (univ.filter (follows w t)).card = ∏ j, (A j).card := by
    let e : {g // follows w t g} ≃ (∀ j, A j) :=
      ⟨fun g j => ⟨g.val j,(mapOK _).mp g.property j⟩,
        fun a => ⟨fun j => (a j).val,(mapOK _).mpr (fun j => (a j).property)⟩,
        fun _ => rfl,fun _ => rfl⟩
    rw [←Fintype.card_subtype,Fintype.card_congr e,Fintype.card_pi]
    exact prod_congr rfl (fun j _ => Fintype.card_coe (A j))
  unfold chance walkProbability
  rw [eq,Finset.prod_div_distrib]
  simp [SymDraw,Fintype.card_perm,A]

variable {s : ℕ}

def longer (w : Word s (k+1)) : Word s (k+2) :=
  Fin.cons (α:=fun _ => Letter s) (w 0).reverse w

def detour (t : Itinerary n (k+1)) : Itinerary n (k+2) :=
  Fin.cons (α:=fun _ => Fin n) (t (Fin.succ 0)) t

def oldStep (i : Fin (k+2)) : Fin (k+1) :=
  Fin.cons (α:=fun _ => Fin (k+1)) 0 id i

theorem detour_inj : Function.Injective (detour (n:=n) (k:=k)) := by
  intro a b e
  funext i
  simpa [detour] using congrFun e i.succ

theorem detour_slot (w : Word s (k+1)) (t : Itinerary n (k+1)) (i : Fin (k+2)) :
    (longer w i).1 = (w (oldStep i)).1 ∧
    source (longer w) (detour t) i = source w t (oldStep i) ∧
    target (longer w) (detour t) i = target w t (oldStep i) := by
  cases i using Fin.cases with
  | zero =>
    cases he : (w 0).2 <;>
      simp [source,target,longer,detour,oldStep,Letter.reverse,he]
  | succ i =>
    simp [source,target,longer,detour,oldStep,Fin.castSucc_succ]

theorem detour_visited (t : Itinerary n (k+1)) : visited (detour t) = visited t := by
  unfold visited
  congr 1
  ext x
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact ⟨Fin.succ 0,by simp [detour]⟩
    | succ i => exact ⟨i,by simp [detour]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.succ,by simp [detour]⟩

theorem detour_prescribed (w : Word s (k+1)) (t : Itinerary n (k+1)) (j : Fin s) :
    prescribed (longer w) (detour t) j = prescribed w t j := by
  unfold prescribed
  congr 1
  ext x
  simp only [stepPositions,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨ha,hb,_⟩ := detour_slot w t i
    exact ⟨oldStep i,ha.symm.trans hi,hb.symm⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨ha,hb,_⟩ := detour_slot w t i.succ
    simp only [oldStep,Fin.cons_succ,id] at ha hb
    exact ⟨i.succ,ha.trans hi,hb⟩

theorem detour_order (w : Word s (k+1)) (t : Itinerary n (k+1)) :
    order (longer w) (detour t) = order w t := by
  simp only [order,forced,detour_visited,detour_prescribed]

theorem detour_satisfying (w : Word s (k+1)) (t : Itinerary n (k+1)) (j : Fin s) :
    satisfying (longer w) (detour t) j = satisfying w t j := by
  ext p
  simp only [satisfying,stepPositions,mem_filter,mem_univ,true_and]
  constructor
  · intro h i hi
    obtain ⟨ha,hb,hc⟩ := detour_slot w t i.succ
    simp only [oldStep,Fin.cons_succ,id] at ha hb hc
    rw [←hb,←hc]
    exact h _ (ha.trans hi)
  · intro h i hi
    obtain ⟨ha,hb,hc⟩ := detour_slot w t i
    rw [hb,hc]
    exact h _ (ha.symm.trans hi)

theorem detour_prob (w : Word s (k+1)) (t : Itinerary n (k+1)) :
    walkProbability (longer w) (detour t) = walkProbability w t := by
  simp only [walkProbability,detour_satisfying]

theorem detour_le (w : Word s (k+1)) (r : ℕ) :
    highOrderSum (n:=n) w r ≤ highOrderSum (n:=n) (longer w) 0 := by
  let S := univ.filter (fun t : Itinerary n (k+1) => (r:ℤ) ≤ order w t)
  let T := univ.filter (fun t : Itinerary n (k+2) => ((0:ℕ):ℤ) ≤ order (longer w) t)
  have sub : S.image detour ⊆ T := by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [detour_order]
    exact le_trans (by simp) (mem_filter.mp ht).2
  have h := sum_le_sum_of_subset_of_nonneg (f:=walkProbability (longer w)) sub
    (fun u _ _ => by unfold walkProbability; positivity)
  rw [sum_image detour_inj.injOn] at h
  simp only [detour_prob] at h
  exact h

theorem sum_transfer (w : WordD d k) (r n : ℕ) :
    (∑ t : Visits k n with (r:ℤ) ≤ orderW w (shape t), chance w t) =
      highOrderSum (n:=n) (other w) r := by
  simp only [same_order,same_prob,highOrderSum]

theorem pos_range_bound (n k r : ℕ) (hk : 0 < k) (h : 2*k ≤ n) :
    orderTailBound n k r ≤ 2^((r:ℕ)+1) * (k:ℝ)^(2*r+2)/(n:ℝ)^r := by
  have hk' : 0 < (k:ℝ) := by positivity
  have h2 : (2:ℝ)*k ≤ n := by exact_mod_cast h
  have hn' : 0 < (n:ℝ) := by linarith
  have hL : 0 < (n:ℝ) - k := by linarith
  have a : (k.choose (r+1):ℝ) ≤ (k:ℝ)^(r+1) := by exact_mod_cast Nat.choose_le_pow _ _
  have b : (k:ℝ) / ((n:ℝ) - k) ≤ 2*k/(n:ℝ) := by
    rw [div_le_div_iff₀ hL hn']
    nlinarith [mul_le_mul_of_nonneg_left h2 hk'.le]
  unfold orderTailBound
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left a hn'.le)
    (pow_le_pow_left₀ (by positivity) b (r+1)) (by positivity) (by positivity))
  rw [div_pow,mul_pow,show 2*r+2=2*(r+1) by omega,pow_mul',pow_succ (n:ℝ) r]
  apply le_of_eq
  field_simp

theorem off_diag (h : Audit.A4292s38.claim_1) (r s n k : ℕ) (hs : 0 < s)
    (hn : 0 < n) (hk : 0 < k) (hkn : k ≠ n) (w : Word s k) :
    highOrderSum (n:=n) w r ≤ orderTailBound n k r := by
  obtain ⟨C,_,res⟩ := h r
  have aux (d : ℕ) (hd : 0 < d) (he : Even d) (u : Word (d/2) k) :
      highOrderSum (n:=n) u r ≤ orderTailBound n k r := by
    let v : WordD d k := fun i => ((u i).1,!(u i).2)
    have eq : other v = u := by funext i; simp [other,v]
    rw [←eq,←sum_transfer]
    exact (res d hd he k n hk hn hkn v).1
  have allW := aux (2*s) (by omega) (even_two_mul s)
  rw [show 2*s/2 = s by omega] at allW
  exact allW w

theorem diagonal_bound (h : Audit.A4292s38.claim_1) (r s k : ℕ) (hs : 0 < s)
    (w : Word s (k+1)) :
    highOrderSum (n:=k+1) w r ≤ orderTailBound (k+1) (k+1) r := by
  have key := off_diag h 0 s (k+1) (k+2) hs (by omega) (by omega) (by omega) (longer w)
  apply le_trans ((detour_le w r).trans key)
  have hn : ((k+1:ℕ):ℝ) - ((k+2:ℕ):ℝ) = -1 := by push_cast;ring
  unfold orderTailBound
  rw [hn,sub_self,div_zero,zero_pow (Nat.succ_ne_zero r),mul_zero,pow_one]
  rw [div_neg,div_one]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (by positivity))

theorem solution : Audit.A4292.claim_38 ↔ Audit.A4292s38.claim_1 := by
  constructor
  · intro h r
    refine ⟨2^(r+1),by positivity,?_⟩
    intro d hd he k n hk hn _ w
    have hs : 0 < d/2 := by have := Nat.even_iff.mp he;omega
    obtain ⟨C,_,z⟩ := h _ r hs
    refine ⟨?_,pos_range_bound _ _ _ hk⟩
    rw [sum_transfer]
    exact (z n k hn hk (other w)).1
  · intro h s r hs
    refine ⟨2^(r+1),by positivity,?_⟩
    intro n k hn hk w
    refine ⟨?_,?_⟩
    · by_cases e : k = n
      · subst n
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        exact diagonal_bound h r s j hs w
      · exact off_diag h r s n k hs hn hk e w
    · intro b
      rw [zpow_neg,zpow_natCast,←div_eq_mul_inv]
      exact pos_range_bound n k r hk (by omega)

end Sub.S4445
