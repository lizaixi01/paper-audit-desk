import Mathlib
import Audit.A4292

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8453

open Audit.A4292

open Audit.A4292.Friedman0405020WalkReadback
open Audit.A4292.Friedman0405020LateReadback
open Finset
open scoped Classical

variable {s k n : ℕ}

private noncomputable def selected (W : Collection s) (k : ℕ) :=
  (univ : Finset (WalkPair s (k+1) k)).filter fun x => x ∈ W (k+1) k ∧ initialNaming x.2

private lemma same_names {t u : Itinerary (k+1) k} (ht : initialNaming t)
    (hu : initialNaming u) (h : ∀ i j, t i = t j ↔ u i = u j) : t = u := by
  let D := univ.filter fun i => t i ≠ u i
  by_contra hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  have hd : D.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let i := D.min' hd
  have hi : t i ≠ u i := (mem_filter.mp (min'_mem D hd)).2
  have he (j : Fin (k+1)) (hl : j < i) : t j = u j := by
    by_contra hh
    exact hl.not_ge (min'_le D j (mem_filter.mpr ⟨mem_univ _,hh⟩))
  rcases lt_or_gt_of_ne hi with hlt|hlt
  · obtain ⟨j,hj,hj'⟩ := hu i _ hlt
    have hl : j < i := hj.lt_of_ne (fun ht => hi (by subst j; exact hj'.symm))
    have hu' := (h j i).mp ((he j hl).trans hj')
    exact hi (hj'.symm.trans hu')
  obtain ⟨j,hj,hj'⟩ := ht i _ hlt
  have hl : j < i := hj.lt_of_ne (fun h' => hi (by subst j; exact hj'))
  have ht' := (h j i).mpr ((he j hl).symm.trans hj')
  exact hi (ht'.symm.trans hj')

private lemma canonical {W : Collection s} (hW : isSSIIC W) (hn : k+1 ≤ n)
    (x : WalkPair s n k) (hx : x ∈ W n k) :
    ∃ y ∈ selected W k, ∃ a : Fin (k+1) ↪ Fin n, liftWalk24 y a = x := by
  let t := x.2
  have hm : (reps24 t).card ≤ k+1 := by simpa using card_le_univ (reps24 t)
  let j := Fin.castLEEmb hm
  let y : WalkPair s (k+1) k := (x.1,j ∘ index24 t)
  have hname : initialNaming y.2 := by
    intro i v hv
    change v.val < (index24 t i).val at hv
    let a : Fin (reps24 t).card := ⟨v.val,hv.trans (index24 t i).isLt⟩
    have ha : a < index24 t i := hv
    have h1 := (rep24 t).strictMono ha
    rw [repIndex24] at h1
    refine ⟨rep24 t a,(h1.le.trans (firstMinimal24 t i i rfl)),?_⟩
    change j (index24 t (rep24 t a)) = v
    rw [indexRep24]
    exact Fin.ext rfl
  let b := Fin.castLEEmb hn
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (b ∘ j) (naming24 t)
    (b.injective.comp j.injective) (naming24 t).injective
  let a := b.trans p.toEmbedding
  have ha : liftWalk24 y a = x := by
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    exact (hp (index24 t i)).trans (namingIndex24 t i)
  obtain ⟨q,hq⟩ := (positiveConstraints24 x).mp (hW.1 n k x hx)
  have hy := restrictPositive24 y a q (by rwa [ha])
  have hw := (selectedLift24 hW.2.1 hW.2.2.1 y a hy).mp (by rwa [ha])
  exact ⟨y,mem_filter.mpr ⟨mem_univ _,hw,hname⟩,a,ha⟩

private noncomputable def reassign (x : WalkPair s (k+1) k) (n : ℕ)
    (a : (univ.image x.2) ↪ Fin n) : WalkPair s n k :=
  (x.1,fun i => a ⟨x.2 i,mem_image_of_mem _ (mem_univ _)⟩)

private noncomputable def orbit (x : WalkPair s (k+1) k) (n : ℕ) :=
  univ.image (reassign x n)

private lemma orbit_card (x : WalkPair s (k+1) k) (n : ℕ) :
    (orbit x n).card = n.descFactorial (visited x.2) := by
  have hi : Function.Injective (reassign x n) := by
    intro a b he
    apply Function.Embedding.ext
    intro z
    obtain ⟨z,hz⟩ := z
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact congrFun (congrArg Prod.snd he) i
  rw [orbit,card_image_of_injective _ hi,card_univ,Fintype.card_embedding_eq,
    Fintype.card_coe,Fintype.card_fin]
  rfl

private lemma orbit_mem {x : WalkPair s (k+1) k} {y : WalkPair s n k} (hn : k+1 ≤ n) :
    y ∈ orbit x n ↔ ∃ a : Fin (k+1) ↪ Fin n, liftWalk24 x a = y := by
  constructor
  · intro hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    let b := Fin.castLEEmb hn
    let R := univ.image x.2
    obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (fun i : R => b i.val) a
      (fun _ _ h => Subtype.ext (b.injective h)) a.injective
    refine ⟨b.trans p.toEmbedding,?_⟩
    refine Prod.ext ?_ ?_
    · rfl
    exact funext fun i => hp ⟨x.2 i,mem_image_of_mem _ (mem_univ _)⟩
  rintro ⟨a,rfl⟩
  exact mem_image.mpr ⟨⟨fun i => a i.val,fun _ _ h => Subtype.ext (a.injective h)⟩,
    mem_univ _,rfl⟩

private lemma feasible_iff (x : WalkPair s n k) :
    0 < walkProbability x.1 x.2 ↔ walkFeasible x.1 x.2 := positiveConstraints24 x

private lemma embed_feasible {v : ℕ} {x : WalkPair s v k} (h : walkFeasible x.1 x.2)
    (e : Fin v ↪ Fin n) : walkFeasible (liftWalk24 x e).1 (liftWalk24 x e).2 := by
  obtain ⟨p,hp⟩ := h
  refine ⟨fun j => (p j).viaEmbedding e,?_⟩
  intro i
  rw [liftSource24,liftTarget24]
  change (p (x.1 i).1).viaEmbedding e (e _) = e _
  rw [Equiv.Perm.viaEmbedding_apply,hp]

private lemma embed_prescribed {v : ℕ} (x : WalkPair s v k) (e : Fin v ↪ Fin n) (j : Fin s) :
    prescribed (liftWalk24 x e).1 (liftWalk24 x e).2 j = prescribed x.1 x.2 j := by
  have he : source (liftWalk24 x e).1 (liftWalk24 x e).2 = e ∘ source x.1 x.2 :=
    funext (liftSource24 x e)
  unfold prescribed
  rw [he,← image_image,card_image_of_injective _ e.injective]
  rfl

private lemma name_weight (hs : 0 < s) (hk : 0 < k) (hn : k+1 ≤ n)
    (x : WalkPair s (k+1) k) (hx : walkFeasible x.1 x.2) (y : WalkPair s n k)
    (hy : y ∈ orbit x n) : walkProbability y.1 y.2 =
      walkProbability x.1 (Fin.castLE hn ∘ x.2) := by
  obtain ⟨e,rfl⟩ := (orbit_mem hn).mp hy
  have hn0 : 0 < n := by omega
  rw [proveEquation16 s n k hs hn0 hk _ _ (embed_feasible hx e),
    proveEquation16 s n k hs hn0 hk _ _ (liftedFeasible17 hn _ _ hx)]
  exact prod_congr rfl fun j _ => by rw [embed_prescribed,liftedPrescribed17]

private lemma class_sum (hs : 0 < s) (hk : 0 < k) (hn : k+1 ≤ n)
    {W : Collection s} (hW : isSSIIC W) :
    loopSum (fun x => x ∈ W n k) =
      ∑ x ∈ selected W k, symmetrized x.1 (Fin.castLE hn ∘ x.2) := by
  have hd : (↑(selected W k) : Set (WalkPair s (k+1) k)).PairwiseDisjoint (fun x => orbit x n) := by
    intro x hx y hy hne
    apply disjoint_left.mpr
    intro z hzx hzy
    obtain ⟨a,ha⟩ := (orbit_mem hn).mp hzx
    obtain ⟨b,hb⟩ := (orbit_mem hn).mp hzy
    have he := ha.trans hb.symm
    apply hne
    have hfirst := congrArg Prod.fst he
    refine Prod.ext hfirst ?_
    apply same_names (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.2
    intro i j
    have eq (i) : a (x.2 i) = b (y.2 i) := congrFun (congrArg Prod.snd he) i
    rw [← a.injective.eq_iff,eq,eq,b.injective.eq_iff]
  have hall : (univ : Finset (WalkPair s n k)).filter (fun x => x ∈ W n k) =
      (selected W k).biUnion (fun x => orbit x n) := by
    ext y
    rw [mem_filter,mem_biUnion]
    constructor
    · intro h
      obtain ⟨x,hx,he⟩ := canonical hW hn y h.2
      exact ⟨x,hx,(orbit_mem hn).mpr he⟩
    rintro ⟨x,hx,hy⟩
    obtain ⟨a,rfl⟩ := (orbit_mem hn).mp hy
    have hm := (mem_filter.mp hx).2.1
    exact ⟨mem_univ _,(selectedLift24 hW.2.1 hW.2.2.1 x a (hW.1 _ _ x hm)).mpr hm⟩
  unfold loopSum
  rw [hall,sum_biUnion hd]
  apply sum_congr rfl
  intro x hx
  have hfeas := (feasible_iff x).mp (hW.1 _ _ x (mem_filter.mp hx).2.1)
  calc
    _ = ∑ _y ∈ orbit x n, walkProbability x.1 (Fin.castLE hn ∘ x.2) :=
      sum_congr rfl (name_weight hs hk hn x hfeas)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,orbit_card,symmetrized,liftedVisited17]

private noncomputable def reducedWords (s k : ℕ) :=
  (univ : Finset (Word s k)).filter irreducible

private lemma word_count (s : ℕ) (k : ℕ) :
    (reducedWords s (k+1)).card ≤ 2*s*(2*s-1)^k := by
  induction k with
  | zero =>
    have h := card_le_univ (reducedWords s 1)
    simpa [Word,Letter,mul_comm] using h
  | succ k ih =>
    let S := reducedWords s (k+1)
    let D := fun w : Word s (k+1) => univ.erase (w (Fin.last k)).reverse
    let E := fun w : Word s (k+1) =>
      (D w).image (fun a => (Fin.snoc w a : Word s (k+2)))
    have hsub : reducedWords s (k+2) ⊆ S.biUnion E := by
      intro w hw
      have h := (mem_filter.mp hw).2
      let u : Word s (k+1) := fun i => w i.castSucc
      have hu : u ∈ S := mem_filter.mpr ⟨mem_univ _,fun i j hij => h i.castSucc j.castSucc hij⟩
      have ha : w (Fin.last (k+1)) ∈ D u :=
        mem_erase.mpr ⟨h (Fin.last k).castSucc (Fin.last (k+1)) rfl,mem_univ _⟩
      refine mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨_,ha,?_⟩⟩
      funext i
      cases i using Fin.lastCases <;> simp [u]
    have hc (w : Word s (k+1)) (_ : w ∈ S) : (E w).card ≤ 2*s-1 := by
      apply card_image_le.trans
      unfold D
      rw [card_erase_of_mem (mem_univ _),card_univ]
      simp [Letter,mul_comm]
    have hh := sum_le_sum hc
    rw [sum_const,smul_eq_mul] at hh
    rw [pow_succ,← mul_assoc]
    exact (card_le_card hsub).trans (card_biUnion_le.trans (hh.trans (Nat.mul_le_mul_right _ ih)))

private lemma word_count_real (hs : 0 < s) (hk : 0 < k) :
    ((reducedWords s k).card:ℝ) ≤ 2*((2*s:ℝ)-1)^k := by
  cases k with
  | zero => omega
  | succ k =>
    have h := Nat.cast_le (α := ℝ) |>.mpr (word_count s k)
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ 2*s),Nat.cast_one,
      Nat.cast_mul,Nat.cast_ofNat] at h
    have h1 : (1:ℝ) ≤ s := by exact_mod_cast hs
    apply h.trans
    rw [pow_succ',← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith)
      (pow_nonneg (by linarith) _)

private lemma follow_word (w : Word s k) (p : Fin s → Equiv.Perm (Fin n))
    (t u : Itinerary n k) (ht : walkConstraints24 p (w,t))
    (hu : walkConstraints24 p (w,u)) (h : t 0 = u 0) : t = u := by
  funext i
  induction i using Fin.induction with
  | zero => exact h
  | succ i ih =>
    have h1 := ht i
    have h2 := hu i
    change t i.castSucc = u i.castSucc at ih
    cases hstep : (w i).2
    · simp [source,target,hstep,ih] at h1 h2
      exact h1.symm.trans h2
    · simp [source,target,hstep,ih] at h1 h2
      exact (p (w i).1).injective (h1.trans h2.symm)

private lemma word_mass (w : Word s k) (n : ℕ) :
    (∑ t : Itinerary n k, walkProbability w t) ≤ (n:ℝ) := by
  let P := Fin s → Equiv.Perm (Fin n)
  let S := fun p : P => univ.filter fun t : Itinerary n k => walkConstraints24 p (w,t)
  have hs (p : P) : (S p).card ≤ n := by
    have hinj : Set.InjOn (fun t : Itinerary n k => t 0) (S p : Set (Itinerary n k)) :=
      fun t ht u hu => follow_word w p t u (mem_filter.mp ht).2 (mem_filter.mp hu).2
    have h := card_le_univ ((S p).image (fun t => t 0))
    rwa [card_image_of_injOn hinj,Fintype.card_fin] at h
  have he (t : Itinerary n k) :
      walkProbability w t * Fintype.card P =
       ∑ p : P, if walkConstraints24 p (w,t) then (1:ℝ) else 0 := by
    have h0 : (Fintype.card P:ℝ) ≠ 0 := by positivity
    have heq := probabilityUniform24 (w,t)
    rw [Fintype.card_subtype] at heq
    rw [heq,div_mul_cancel₀ _ h0,sum_boole]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < Fintype.card P)
  rw [sum_mul]
  simp only [he]
  rw [sum_comm]
  have hh : (∑ p : P, ∑ t : Itinerary n k, if walkConstraints24 p (w,t) then (1:ℝ) else 0)
      ≤ ∑ _p : P, (n:ℝ) := by
    apply sum_le_sum
    intro p _
    rw [sum_boole]
    exact_mod_cast hs p
  simpa only [sum_const,nsmul_eq_mul,card_univ,mul_comm (n:ℝ)] using hh

private lemma loop_bound {W : Collection s} (hW : isSSIIC W) (hs : 0 < s) (hk : 0 < k) (n : ℕ) :
    loopSum (fun x => x ∈ W n k) ≤ 2*((2*s:ℝ)-1)^k * n := by
  have hsub : (univ : Finset (WalkPair s n k)).filter (fun x => x ∈ W n k) ⊆
      reducedWords s k ×ˢ univ := fun x hx => mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,(hW.2.2.2 n k x (mem_filter.mp hx).2).1⟩,mem_univ _⟩
  apply (sum_le_sum_of_subset_of_nonneg (f := fun x => walkProbability x.1 x.2)
    hsub (fun _ _ _ => walkProbability_nonnegative _ _)).trans
  rw [sum_product]
  have h : (∑ w ∈ reducedWords s k, ∑ t : Itinerary n k, walkProbability w t) ≤
      ∑ _ ∈ reducedWords s k, (n:ℝ) := sum_le_sum fun w _ => word_mass w n
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (word_count_real hs hk) (Nat.cast_nonneg n))

-- At the first repeated vertex the arriving edge must be fresh.
-- Otherwise the walk either repeated a vertex earlier or just reversed a step.
private lemma first_return_order (hk : 0 < k) {W : Collection s} (hW : isSSIIC W)
    {x : WalkPair s (k+1) k} (hx : x ∈ selected W k) :
    0 ≤ order x.1 x.2 := by
  have hw := (mem_filter.mp hx).2.1
  obtain ⟨hir,hcl⟩ := hW.2.2.2 _ _ x hw
  obtain ⟨p,hp⟩ := (positiveConstraints24 x).mp (hW.1 _ _ x hw)
  let S := univ.filter fun i : Fin k => ∃ j < i.succ, x.2 j = x.2 i.succ
  let z : Fin k := ⟨k-1,by omega⟩
  have hz : z.succ = Fin.last k := Fin.ext (by simp [z]; omega)
  have hs : z ∈ S := mem_filter.mpr ⟨mem_univ _,0,by simp,by rwa [hz]⟩
  let i := S.min' ⟨z,hs⟩
  have hi : i ∈ S := min'_mem _ _
  have nodup (j : Fin (k+1)) (hl : j < i.castSucc) : x.2 j ≠ x.2 i.castSucc := by
    intro h
    have hpos : 0 < i.val := by change j.val < i.val at hl; omega
    let a : Fin k := ⟨i.val-1,by omega⟩
    have ha : a.succ = i.castSucc := Fin.ext (by simp [a]; omega)
    have hm : a ∈ S := mem_filter.mpr ⟨mem_univ _,j,by rwa [ha],by rwa [ha]⟩
    have hia : i ≤ a := min'_le S a hm
    change i.val ≤ i.val-1 at hia
    omega
  have he : i ∈ reps24 (edgeKey24 x) := by
    rw [memReps58,firstIff58]
    rintro ⟨j,hji,hkey⟩
    obtain ⟨h1,h2⟩ := numberedEndpoints24 hp hkey
    have hg := congrArg Prod.fst hkey
    change (x.1 j).1 = (x.1 i).1 at hg
    have step := (show j.succ ≤ i.castSucc from Nat.succ_le_of_lt hji).eq_or_lt
    by_cases hdir : (x.1 j).2 = (x.1 i).2
    · apply nodup j.castSucc hji
      cases h : (x.1 i).2
      · simpa [source,hdir,h] using h1
      · simpa [target,hdir,h] using h2
    rcases step with h|h
    · apply hir j i (congrArg Fin.val h).symm
      refine Prod.ext ?_ ?_
      · exact hg.symm
      have hb : ∀ a b : Bool, a ≠ b → b = !a := by decide
      exact hb _ _ hdir
    apply nodup j.succ h
    cases a : (x.1 j).2 <;> cases b : (x.1 i).2 <;>
      simp [source,target,a,b] at h1 h2 hdir <;> assumption
  have hnot : i ∉ newVertices58 x.2 := by
    intro h
    exact (firstIff58 _ _).mp (mem_filter.mp h).2 (mem_filter.mp hi).2
  have hlt := card_lt_card (show newVertices58 x.2 ⊂ reps24 (edgeKey24 x) from
    ⟨freshForNew58 hp,fun h => hnot (h he)⟩)
  rw [countEdgeKeys58] at hlt
  rw [order,countNewVertices58]
  omega

-- A product of series with geometric coefficient bounds has the sum
-- of their rates as a valid rate, by the binomial formula.
private def major (P : PowerSeries ℝ) (a : ℝ) :=
  0 ≤ a ∧ ∀ i, |PowerSeries.coeff i P| ≤ a^i

private lemma major_mul {P Q : PowerSeries ℝ} {a b : ℝ} (hp : major P a) (hq : major Q b) :
    major (P*Q) (a+b) := by
  refine ⟨add_nonneg hp.1 hq.1,?_⟩
  intro k
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,add_pow]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  have hchoose : (1:ℝ) ≤ k.choose i := by
    exact_mod_cast (show 1 ≤ k.choose i from Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [abs_mul]
  have hlo := pow_nonneg hp.1 i
  have hhi := pow_nonneg hq.1 (k-i)
  exact (mul_le_mul (hp.2 i) (hq.2 (k-i)) (abs_nonneg _) hlo).trans
    (le_mul_of_one_le_right (mul_nonneg hlo hhi) hchoose)

private lemma major_prod {ι : Type} (S : Finset ι) (P : ι → PowerSeries ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ S, major (P i) (a i)) : major (∏ i ∈ S, P i) (∑ i ∈ S, a i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    refine ⟨le_rfl,fun k => ?_⟩
    by_cases hk : k = 0 <;> simp [PowerSeries.coeff_one,hk]
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact major_mul (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

private lemma major_linear (k i : ℕ) (hi : i ≤ k) :
    major (linearFactor i) k ∧ major ((linearFactor i)⁻¹) k := by
  have h : (i:ℝ) ≤ k := by exact_mod_cast hi
  refine ⟨⟨Nat.cast_nonneg _,?_⟩,Nat.cast_nonneg _,?_⟩
  · intro r
    by_cases h0 : r = 0
    · simp [h0,linearFactor]
    by_cases h1 : r = 1
    · simpa [h1,linearFactor] using h
    simp [linearFactor,PowerSeries.coeff_one, PowerSeries.coeff_X,h0,h1]
  intro r
  rw [inverseLinearFactorCoefficients17,abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h _

private lemma forced_le (w : Word s k) (t : Itinerary n k) : forced w t ≤ k := by
  have h : forced w t ≤ ∑ j, (stepPositions w j).card := sum_le_sum fun _ _ => card_image_le
  have he : ∑ j, (stepPositions w j).card = k := by
    simpa [stepPositions] using sum_fiberwise univ (fun i => (w i).1) (fun _ => (1:ℕ))
  exact h.trans he.le

private lemma coeff_size (hk : 0 < k) (w : Word s k) (t : Itinerary n k) (r : ℕ) :
    |coefficient w t r| ≤ (4*(k:ℝ)^2)^r := by
  have h1 := major_prod (range (visited t)) linearFactor (fun _ => (k:ℝ))
    (fun i hi => (major_linear k i (by have := visitedBound17 t; have := mem_range.mp hi; omega)).1)
  let inv := fun i => (linearFactor i)⁻¹
  have h2 := major_prod (univ : Finset (Fin s))
    (fun j => ∏ i ∈ range (prescribed w t j), inv i)
    (fun j => ∑ _i ∈ range (prescribed w t j), (k:ℝ)) (fun j _ =>
      major_prod _ inv _ (fun i hi => (major_linear k i
        ((mem_range.mp hi).le.trans (prescribedBound17 w t j))).2))
  have h := major_mul h1 h2
  apply (h.2 r).trans
  apply pow_le_pow_left₀ h.1
  simp only [sum_const,card_range,nsmul_eq_mul,← sum_mul,← Nat.cast_sum]
  have h3 : (visited t:ℝ) ≤ k+1 := by exact_mod_cast visitedBound17 t
  have h4 : (forced w t:ℝ) ≤ k := by exact_mod_cast forced_le w t
  have h5 : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold forced at h4
  nlinarith

private lemma geo_sum (x : ℝ) :
    HasSum (fun i : ℕ => x*(1/2:ℝ)^i) (2*x) := by
  convert (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num)
    (by norm_num)).mul_left x using 1
  norm_num
  ring

private lemma series_tail {p : ℕ → ℝ} {L x : ℝ} (h : HasSum p L)
    (hx : 0 ≤ x) (r : ℕ) (hp : ∀ i, r ≤ i → |p i| ≤ x*(1/2:ℝ)^i) :
    |L - ∑ i ∈ range r, p i| ≤ 2*x := by
  rw [← Real.norm_eq_abs]
  apply ((hasSum_nat_add_iff' r).mpr h).norm_le_of_bounded (geo_sum x)
  intro i
  rw [Real.norm_eq_abs]
  exact (hp _ (Nat.le_add_left _ _)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right i r)) hx)

private lemma series_head {p : ℕ → ℝ} {x : ℝ} (hx : 0 ≤ x) (r : ℕ)
    (hp : ∀ i, i < r → |p i| ≤ x*(1/2:ℝ)^i) :
    |∑ i ∈ range r, p i| ≤ 2*x := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i hi => hp i (mem_range.mp hi))).trans
  rw [← (geo_sum x).tsum_eq]
  exact (geo_sum x).summable.sum_le_tsum _ (fun _ _ => by positivity)

private def reference (k : ℕ) := 32*k^2

private lemma reference_ge (hk : 0 < k) : k+1 ≤ reference k := by
  unfold reference
  nlinarith

private lemma reference_real (k : ℕ) : (reference k : ℝ) = 32 * (k:ℝ)^2 := by
  simp [reference]

private lemma reference_pos (hk : 0 < k) : 0 < (reference k : ℝ) := by
  rw [reference_real]
  positivity

private noncomputable def orderWeight (x : WalkPair s (k+1) k) : ℝ :=
  1 / (reference k : ℝ)^(order x.1 x.2).toNat

private lemma reference_lower (hs : 0 < s) (hk : 0 < k) {W : Collection s}
    (hW : isSSIIC W) {x : WalkPair s (k+1) k} (hx : x ∈ selected W k) :
    orderWeight x ≤ 2 * symmetrized x.1 (Fin.castLE (reference_ge hk) ∘ x.2) := by
  have hd := reference_pos hk
  have hf := (feasible_iff x).mp (hW.1 _ _ x (mem_filter.mp hx).2.1)
  have eq := coefficientHasSumEq17 hs hk (reference_ge hk) x.1 x.2 hf
  have ho := first_return_order hk hW hx
  have hcast : (reference k:ℝ)^(order x.1 x.2) =
      (reference k:ℝ)^(order x.1 x.2).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg ho]
  rw [hcast] at eq
  have he := series_tail eq (show (0:ℝ) ≤ 1/4 by norm_num) 1 (by
    intro i hi
    rw [abs_div,abs_of_pos (pow_pos hd i)]
    apply (div_le_div_of_nonneg_right (coeff_size hk x.1 x.2 i) (pow_pos hd i).le).trans
    rw [← div_pow, reference_real, show (4*(k:ℝ)^2)/(32*(k:ℝ)^2) = (1/4)*(1/2) by
      field_simp
      ring, mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) hi).trans
        (pow_one _).le) (by positivity))
  rw [sum_range_one,coefficient_zero,pow_zero,div_one] at he
  unfold orderWeight
  rw [div_le_iff₀ (pow_pos hd _)]
  linarith [(abs_le.mp he).1]

private noncomputable def walkTerm (x : WalkPair s (k+1) k) (n i : ℕ) : ℝ :=
  (if (order x.1 x.2).toNat ≤ i then
    coefficient x.1 x.2 (i - (order x.1 x.2).toNat) else 0) / (n:ℝ)^i

private lemma term_series (hs : 0 < s) (hk : 0 < k) (hn : k+1 ≤ n)
    {W : Collection s} (hW : isSSIIC W)
    {x : WalkPair s (k+1) k} (hx : x ∈ selected W k) :
    HasSum (walkTerm x n) (symmetrized x.1 (Fin.castLE hn ∘ x.2)) := by
  have hf := (feasible_iff x).mp (hW.1 _ _ x (mem_filter.mp hx).2.1)
  have ho := first_return_order hk hW hx
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let b := (order x.1 x.2).toNat
  have hcast : (n:ℝ)^(order x.1 x.2) = (n:ℝ)^b := by
    rw [← zpow_natCast, Int.toNat_of_nonneg ho]
  have eq := (coefficientHasSumEq17 hs hk hn x.1 x.2 hf).div_const ((n:ℝ)^b)
  rw [hcast,mul_div_cancel_right₀ _ (pow_pos hn' b).ne'] at eq
  apply (hasSum_nat_add_iff' b).mp
  have h0 : ∑ i ∈ range b, walkTerm x n i = 0 :=
    sum_eq_zero fun _ hi => by rw [walkTerm,ite_eq_right (not_le.mpr (mem_range.mp hi)),zero_div]
  rw [h0,sub_zero]
  have ht : (fun i => walkTerm x n (i+b)) =
      (fun i => coefficient x.1 x.2 i / (n:ℝ)^i / (n:ℝ)^b) := by
    funext i
    rw [walkTerm,ite_eq_left (Nat.le_add_left b i),Nat.add_sub_cancel,pow_add]
    simp only [div_eq_mul_inv,mul_inv,mul_assoc]
  rw [ht]
  exact eq

private lemma walk_head_eq {W : Collection s} (hW : isSSIIC W) (hk : 0 < k) (i n : ℕ) :
    walkCollectionCoefficient W i k/(n:ℝ)^i =
      ∑ x ∈ selected W k, walkTerm x n i := by
  unfold walkCollectionCoefficient selected walkTerm
  rw [← sum_div]
  congr 1
  rw [sum_filter, sum_filter]
  refine sum_congr rfl ?_
  intro x _
  by_cases hx : x ∈ W (k+1) k ∧ initialNaming x.2
  · rw [ite_eq_left hx]
    by_cases ho : 0 ≤ order x.1 x.2
    · by_cases h : order x.1 x.2 ≤ i
      · rw [ite_eq_left ⟨hx.1,hx.2,ho,h⟩,ite_eq_left (by omega),
          show ((i:ℤ)-order x.1 x.2).toNat = i-(order x.1 x.2).toNat by omega]
      · rw [ite_eq_right (fun h' => h h'.2.2.2),ite_eq_right (by omega)]
    · exact False.elim (ho (first_return_order hk hW (x := x) (mem_filter.mpr ⟨mem_univ _,hx⟩)))
  · rw [ite_eq_right hx,ite_eq_right (fun h => hx ⟨h.1,h.2.1⟩)]

private noncomputable def ratio (k n : ℕ) : ℝ := 2*(reference k:ℝ)/(n:ℝ)

private lemma ratio_pos (hk : 0 < k) (hn : 0 < n) : 0 < ratio k n := by
  unfold ratio
  have := reference_pos hk
  positivity

private lemma term_bound (hk : 0 < k) (hn : 0 < n) (x : WalkPair s (k+1) k)
    (i r : ℕ) (hi : ratio k n ^ i ≤ ratio k n ^ r) :
    |walkTerm x n i| ≤ orderWeight x * ratio k n ^ r * (1/2:ℝ)^i := by
  have hd := reference_pos hk
  have hr := ratio_pos hk hn
  have hw : 0 ≤ orderWeight x := by unfold orderWeight; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hw)
    (show (0:ℝ) ≤ (1/2)^i by positivity))
  unfold walkTerm
  split
  · rename_i hb
    rw [abs_div,abs_of_pos (show (0:ℝ) < (n:ℝ)^i by positivity)]
    have hc := (coeff_size hk x.1 x.2 (i - (order x.1 x.2).toNat)).trans
      (pow_le_pow_left₀ (by positivity) (show 4*(k:ℝ)^2 ≤ reference k by
        rw [reference_real]; nlinarith) _)
    apply (div_le_div_of_nonneg_right hc (show (0:ℝ) ≤ (n:ℝ)^i by positivity)).trans
    unfold orderWeight
    rw [mul_assoc,← mul_pow,show ratio k n * (1/2) = (reference k : ℝ)/n by
      unfold ratio
      ring,div_pow]
    rw [pow_sub₀ _ hd.ne' hb]
    exact le_of_eq (by ring)
  · rw [zero_div,abs_zero]
    positivity

private lemma total_weight (hs : 0 < s) (hk : 0 < k)
    {W : Collection s} (hW : isSSIIC W) :
    ∑ x ∈ selected W k, orderWeight x ≤ 4*((2*s:ℝ)-1)^k * reference k := by
  apply (sum_le_sum fun x hx => reference_lower hs hk hW hx).trans
  rw [← mul_sum,← class_sum hs hk (reference_ge hk) hW]
  linarith [loop_bound hW hs hk (reference k)]

private lemma all_terms (hk : 0 < k) {W : Collection s} (hW : isSSIIC W)
    (n r : ℕ) :
    (∑ i : Fin r, walkCollectionCoefficient W i.val k/(n:ℝ)^i.val) =
      ∑ x ∈ selected W k, ∑ i ∈ range r, walkTerm x n i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => walkCollectionCoefficient W i k/(n:ℝ)^i) r]
  simp_rw [walk_head_eq hW hk]
  rw [sum_comm]

private lemma weighted_sum_bound (hs : 0 < s) (hk : 0 < k) (hn : 0 < n)
    {W : Collection s} (hW : isSSIIC W) (r : ℕ)
    (p : WalkPair s (k+1) k → ℝ)
    (h : ∀ x ∈ selected W k, |p x| ≤ 2*(orderWeight x * ratio k n ^ r)) :
    |∑ x ∈ selected W k, p x| ≤ 8*((2*s:ℝ)-1)^k * reference k * ratio k n ^ r := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum h).trans
  rw [← mul_sum, ← sum_mul]
  have := ratio_pos hk hn
  linarith [mul_le_mul_of_nonneg_right (total_weight hs hk hW)
    (show 0 ≤ ratio k n ^ r by positivity)]

private lemma estimate_both (hs : 0 < s) (hk : 0 < k) (hn : 0 < n)
    {W : Collection s} (hW : isSSIIC W) (r : ℕ) :
    |loopSum (fun x => x ∈ W n k) -
      ∑ i : Fin r, walkCollectionCoefficient W i.val k/(n:ℝ)^i.val| ≤
      12*((2*s:ℝ)-1)^k * reference k * ratio k n ^ r := by
  have hd := reference_pos hk
  have hr := ratio_pos hk hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb : 0 < ((2*s:ℝ)-1)^k := pow_pos (by
    have : (1:ℝ) ≤ s := by exact_mod_cast hs
    linarith) _
  rw [all_terms hk hW]
  rcases le_total (ratio k n) 1 with h|h
  · have hd' : k+1 ≤ n := (reference_ge hk).trans (by
      have h1 := (div_le_one hn').mp h
      exact_mod_cast (show (reference k:ℝ) ≤ n by linarith))
    rw [class_sum hs hk hd' hW,← sum_sub_distrib]
    refine (weighted_sum_bound hs hk hn hW r _ ?_).trans ?_
    · intro x hx
      apply series_tail (term_series hs hk hd' hW hx) (by unfold orderWeight; positivity)
      intro i hi
      exact term_bound hk hn x i r (pow_le_pow_of_le_one hr.le h hi)
    · linarith [show (0:ℝ) ≤ ((2*s:ℝ)-1)^k * reference k * ratio k n ^ r by positivity]
  · apply (abs_sub _ _).trans
    have h1 : (n:ℝ) ≤ 2*reference k := (one_le_div hn').mp h
    have h2 : 1 ≤ ratio k n ^ r := one_le_pow₀ h
    have h3 : |loopSum (fun x => x ∈ W n k)| ≤
        4*((2*s:ℝ)-1)^k * reference k * ratio k n ^ r := by
      have h0 : 0 ≤ loopSum (fun x => x ∈ W n k) :=
        sum_nonneg fun x _ => walkProbability_nonnegative x.1 x.2
      rw [abs_of_nonneg h0]
      apply (loop_bound hW hs hk n).trans
      have h4 := h1.trans (le_mul_of_one_le_right (by positivity) h2)
      linarith [mul_le_mul_of_nonneg_left h4 hb.le]
    have h4 : |∑ x ∈ selected W k, ∑ i ∈ range r, walkTerm x n i| ≤
        8*((2*s:ℝ)-1)^k * reference k * ratio k n ^ r := by
      apply weighted_sum_bound hs hk hn hW r
      intro x _
      apply series_head (by unfold orderWeight; positivity)
      intro i hi
      exact term_bound hk hn x i r (pow_le_pow_right₀ h hi.le)
    linarith

private lemma expansion_bound (hs : 0 < s) (hk : 0 < k) (hn : 0 < n)
    {W : Collection s} (hW : isSSIIC W) {r : ℕ} (hr : 0 < r) :
    |loopSum (fun x => x ∈ W n k) -
      ∑ i : Fin r, walkCollectionCoefficient W i.val k/(n:ℝ)^i.val| ≤
      (384*64^r)*(k:ℝ)^(4*r)*((2*s:ℝ)-1)^k/(n:ℝ)^r := by
  have hb : 0 < (2*s:ℝ)-1 := by
    have : (1:ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  apply (estimate_both hs hk hn hW r).trans
  calc
    _ = (384*64^r)*(k:ℝ)^(2*r+2)*((2*s:ℝ)-1)^k/(n:ℝ)^r := by
      unfold ratio
      rw [reference_real,show 2*(32*(k:ℝ)^2) = 64*(k:ℝ)^2 by ring,
        div_pow,mul_pow,pow_add,pow_mul]
      ring
    _ ≤ _ := by
      gcongr
      omega

theorem prove_claim_40 : Audit.A4292.claim_40 := by
  intro r hr
  refine ⟨384*64^r,by positivity,?_⟩
  intro s hs W hW n k hn hk _
  exact expansion_bound hs hk hn hW hr

private lemma closed_isSSIIC (s : ℕ) :
    isSSIIC (irreducibleClosedCollection (s := s)) := by
  refine ⟨fun _ _ x hx => (feasible_iff x).mpr hx.1,?_,?_,fun _ _ _ hx => hx.2⟩
  · intro n k x p hx
    exact ⟨embed_feasible (x := x) hx.1 p.toEmbedding, hx.2.1, congrArg p hx.2.2⟩
  intro n N k h x hx
  let a : Fin n ↪ Fin N :=
    ⟨Fin.castLE h,fun _ _ h' => Fin.ext (congrArg (Fin.val : Fin N → ℕ) h')⟩
  constructor
  · intro he
    exact ⟨embed_feasible (x := x) he.1 a,he.2.1,congrArg a he.2.2⟩
  · intro he
    exact ⟨(feasible_iff x).mp hx,he.2.1,a.injective he.2.2⟩

theorem prove_claim_10 : Audit.A4292.claim_10 := by
  intro s r hs hr
  have hb : 0 < (2*s:ℝ)-1 := by
    have : (2:ℝ) ≤ s := by exact_mod_cast hs
    linarith
  refine ⟨384*64^r*((2*s:ℝ)-1),by positivity,?_⟩
  intro n k hn hk
  apply (expansion_bound (by omega : 0 < s) hk hn (closed_isSSIIC s) hr).trans
  have hpow : ((2*s:ℝ)-1)^k = ((2*s:ℝ)-1)^(k-1)*((2*s:ℝ)-1) := by
    rw [← pow_succ,Nat.sub_add_cancel hk]
  rw [hpow]
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  calc
    _ = 384*64^r*((2*s:ℝ)-1)*((2*s:ℝ)-1)^(k-1)*(k:ℝ)^(4*r)/(n:ℝ)^r := by ring
    _ ≤ _ := by
      gcongr
      omega

end Sub.S8453
