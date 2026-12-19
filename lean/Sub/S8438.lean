import Mathlib
import Audit.A4292

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8438

open Audit.A4292

open Finset
open scoped Classical
open Audit.A4292.Friedman0405020TangleReadback
open Audit.A4292.Friedman0405020LateReadback
open Audit.A4292.Friedman0405020SpectrumReadback
open Audit.A4292.Friedman0405020WalkReadback

private abbrev Batch (J V : Type) := J → Equiv.Perm V

variable {J V : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

private def fixes (I : Finset J) (T : Finset V) (p : Batch J V) :=
  ∀ i ∈ I, ∀ v ∈ T, p i v = v

private noncomputable def fixedSamples (I : Finset J) (T : Finset V) :=
  univ.filter (fixes I T)

private def invariantPair (I : Finset J) (p : Batch J V) :=
  ∃ T : Finset V, T.Nonempty ∧ T.card ≤ 2 ∧
    ∀ i ∈ I, ∀ v, p i v ∈ T ↔ v ∈ T

private def changeAt (I : Finset J) (x : V) (g : I → V) (p : Batch J V) : Batch J V :=
  fun i => if hi : i ∈ I then (p i).trans (Equiv.swap x (g ⟨i,hi⟩)) else p i

omit [Fintype V] [Fintype J] in
private lemma change_twice (I : Finset J) (x : V) (g : I → V) (p : Batch J V) :
    changeAt I x g (changeAt I x g p) = p := by
  ext i y
  by_cases hi : i ∈ I <;> simp [changeAt,hi]

omit [Fintype V] [Fintype J] in
private lemma change_fixed (I : Finset J) {x : V} {T : Finset V} (hx : x ∉ T)
    {g : I → V} (hg : ∀ i, g i ∉ T) {p : Batch J V} (hp : fixes I T p) :
    fixes I T (changeAt I x g p) := by
  intro i hi v hv
  have h1 : v ≠ x := fun h => hx (h ▸ hv)
  have h2 : v ≠ g ⟨i,hi⟩ := fun h => hg _ (h ▸ hv)
  simp [changeAt,hi,hp i hi v hv,Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma fixed_mem {I : Finset J} {T : Finset V} {p : Batch J V} :
    p ∈ fixedSamples I T ↔ fixes I T p := by simp [fixedSamples]

-- Expose a new fixed point in each of the chosen permutations. Its
-- old images independently range over the complement of T.
private lemma fix_one (I : Finset J) {T : Finset V} {x : V} (hx : x ∉ T) :
    (fixedSamples I (insert x T)).card * (Fintype.card V - T.card)^I.card =
      (fixedSamples I T).card := by
  let L := fixedSamples I (insert x T)
  let M := fixedSamples I T
  let h := fun g : I → ↥(Tᶜ : Finset V) => fun i => (g i).val
  let f := fun z : Batch J V × (I → ↥(Tᶜ : Finset V)) => changeAt I x (h z.2) z.1
  have he (p : Batch J V) (hp : p ∈ L) (g : I → ↥(Tᶜ : Finset V)) (i : I) :
      f (p,g) i.val x = (g i).val := by
    have hx' := fixed_mem.mp hp i.val i.property x (mem_insert_self _ _)
    simp [f,h,changeAt,i.property,hx']
  have hc : (L ×ˢ (univ : Finset (I → ↥(Tᶜ : Finset V)))).card = M.card := by
    apply card_bij (fun z _ => f z)
    · rintro ⟨p,g⟩ hz
      have hp := fixed_mem.mp (mem_product.mp hz).1
      apply fixed_mem.mpr
      exact change_fixed I hx (fun i => mem_compl.mp (g i).property)
        (fun i hi v hv => hp i hi v (mem_insert_of_mem hv))
    · rintro ⟨p,g⟩ hp ⟨q,k⟩ hq heq
      have hk : g = k := by
        funext i
        apply Subtype.ext
        rw [← he p (mem_product.mp hp).1,← he q (mem_product.mp hq).1,heq]
      subst k
      have eq := congrArg (changeAt I x (h g)) heq
      change changeAt _ _ _ (changeAt I x (h g) p) =
        changeAt _ _ _ (changeAt I x (h g) q) at eq
      rw [change_twice,change_twice] at eq
      rw [eq]
    intro p hp
    have hpt := fixed_mem.mp hp
    have hg (i : I) : p i.val x ∈ Tᶜ := by
      apply mem_compl.mpr
      intro hn
      exact hx ((p i.val).injective (hpt i.val i.property _ hn) ▸ hn)
    let g := fun i : I => (⟨p i.val x,hg i⟩ : ↥(Tᶜ : Finset V))
    let q := changeAt I x (h g) p
    have hq0 : fixes I T q :=
      change_fixed I hx (fun i => mem_compl.mp (g i).property) hpt
    have hq : q ∈ L := by
      apply fixed_mem.mpr
      intro i hi v hv
      rcases mem_insert.mp hv with rfl|hv
      · simp [q,changeAt,hi,h,g]
      exact hq0 i hi v hv
    exact ⟨(q,g),mem_product.mpr ⟨hq,mem_univ _⟩,change_twice I x (h g) p⟩
  simpa only [L,M,card_product,card_univ,Fintype.card_fun,Fintype.card_coe,card_compl] using hc

private noncomputable def commonFix (I : Finset J) (p : Batch J V) :=
  univ.filter fun v => ∀ i ∈ I, p i v = v

private noncomputable def singles (I : Finset J) (V : Type) [Fintype V] [DecidableEq V] :=
  univ.filter fun p : Batch J V => (commonFix I p).Nonempty

private noncomputable def witnesses (I : Finset J) (V : Type) [Fintype V] [DecidableEq V] :=
  univ.filter fun p : Batch J V => invariantPair I p

private lemma fixed_single (I : Finset J) (p : Batch J V) (v : V) :
    fixes I {v} p ↔ v ∈ commonFix I p := by simp [fixes,commonFix]

private lemma fixed_pair (I : Finset J) (p : Batch J V) (v w : V) :
    fixes I {v,w} p ↔ v ∈ commonFix I p ∧ w ∈ commonFix I p := by
  simp [fixes,commonFix,forall_and]

private lemma first_two (I : Finset J) (hn : 4 ≤ Fintype.card V) :
    ∃ a b : ℕ, a * (Fintype.card V)^I.card = Fintype.card (Batch J V) ∧
    b * (Fintype.card V - 1)^I.card = a ∧
    (∀ v : V, (fixedSamples I {v}).card = a) ∧
    (∀ v w : V, v ≠ w → (fixedSamples I {v,w}).card = b) := by
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [card_univ]; omega : 0 < (univ : Finset V).card)
  obtain ⟨y,_,hy⟩ := exists_mem_ne (by rw [card_univ]; omega : 1 < (univ : Finset V).card) x
  have h1 (v : V) :
      (fixedSamples I {v}).card * Fintype.card V ^ I.card = Fintype.card (Batch J V) := by
    have h0 : fixedSamples I (∅ : Finset V) = univ := by ext; simp [fixedSamples,fixes]
    simpa [h0] using fix_one I (T := ∅) (x := v) (by simp)
  have h2 (v w : V) (hne : v ≠ w) :
      (fixedSamples I {v,w}).card * (Fintype.card V - 1)^I.card = (fixedSamples I {w}).card := by
    simpa using fix_one I (x := v) (T := {w}) (by simp [hne])
  have hA (v : V) : (fixedSamples I {v}).card = (fixedSamples I {x}).card :=
    Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < Fintype.card V) I.card)
      ((h1 v).trans (h1 x).symm)
  refine ⟨_,_,h1 x,h2 y x hy,hA,?_⟩
  intro v w hn'
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < Fintype.card V-1) I.card)
    ((h2 v w hn').trans ((hA w).trans (h2 y x hy).symm))

private lemma first_moment (I : Finset J) {a : ℕ}
    (ha : ∀ v : V, (fixedSamples I {v}).card = a) :
    (∑ p : Batch J V, (commonFix I p).card) = Fintype.card V * a := by
  have e (p : Batch J V) :
      (commonFix I p).card = ∑ v, if fixes I {v} p then 1 else 0 := by
    simp only [fixed_single,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]
  simp only [e]
  rw [sum_comm]
  have hv (v : V) : (∑ p : Batch J V, if fixes I {v} p then 1 else 0) = a := by
    rw [sum_boole,Nat.cast_id]
    exact ha v
  simp only [hv,sum_const,card_univ,smul_eq_mul]

private lemma second_moment (I : Finset J) {b : ℕ}
    (hb : ∀ v w : V, v ≠ w → (fixedSamples I {v,w}).card = b) :
    (∑ p : Batch J V, (commonFix I p).card * ((commonFix I p).card-1)) =
      Fintype.card V * ((Fintype.card V-1)*b) := by
  have he (p : Batch J V) : (commonFix I p).card * ((commonFix I p).card-1) =
      ∑ v, ∑ w ∈ univ.erase v, if fixes I {v,w} p then 1 else 0 := by
    let S := commonFix I p
    have hv (v : V) : (∑ w ∈ univ.erase v, if fixes I {v,w} p then 1 else 0) =
        if v ∈ S then S.card-1 else 0 := by
      by_cases h : v ∈ S
      · have hh : (univ.erase v).filter (fun w => fixes I {v,w} p) = S.erase v := by
          ext w
          simp only [mem_filter,mem_erase,mem_univ,and_true,fixed_pair]
          simp [show v ∈ commonFix I p from h,S]
        rw [ite_eq_left h,sum_boole,hh,card_erase_of_mem h,Nat.cast_id]
      have hh : v ∉ commonFix I p := h
      simp [fixed_pair,h,hh]
    simp only [hv,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,S]
  simp only [he]
  rw [sum_comm]
  rw [← card_univ,← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  have h : (∑ w ∈ univ.erase v, ∑ p : Batch J V, if fixes I {v,w} p then 1 else 0) =
      ∑ _w ∈ univ.erase v, b := by
    apply sum_congr rfl
    intro w hw
    rw [sum_boole,Nat.cast_id]
    exact hb v w (mem_erase.mp hw).1.symm
  rw [h,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ v)]

private lemma single_lower (I : Finset J) {a b : ℕ}
    (ha : ∀ v : V, (fixedSamples I {v}).card = a)
    (hb : ∀ v w : V, v ≠ w → (fixedSamples I {v,w}).card = b) :
    2*(Fintype.card V*a) ≤ 2*(singles I V).card + Fintype.card V*((Fintype.card V-1)*b) := by
  rw [← first_moment I ha,← second_moment I hb]
  have hh (p : Batch J V) (_ : p ∈ univ) :
      2*(commonFix I p).card ≤ 2*(if (commonFix I p).Nonempty then 1 else 0) +
       (commonFix I p).card*((commonFix I p).card-1) := by
    let m := (commonFix I p).card
    split
    next h =>
      have hp : 0 < m := card_pos.mpr h
      change 2*m ≤ 2*1+m*(m-1)
      have he : m*(m-1)+m = m*m := by simpa only [Nat.mul_add,mul_one] using congrArg (m * ·) (Nat.sub_add_cancel (show 1 ≤ m from hp))
      by_cases hl : m ≤ 2
      · interval_cases m <;> decide
      nlinarith
    next h => simp [not_nonempty_iff_eq_empty.mp h]
  have h := sum_le_sum hh
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_boole,Nat.cast_id] at h
  exact h

private noncomputable def justTwo (I : Finset J) (x y : V) :=
  fixedSamples I {x,y} \ (({x,y} : Finset V)ᶜ.biUnion fun z => fixedSamples I {z,x,y})

private lemma two_many (I : Finset J) (hm : 2 ≤ I.card) (hn : 4 ≤ Fintype.card V)
    {x y : V} (_hne : x ≠ y) :
    (fixedSamples I {x,y}).card ≤ 2*(justTwo I x y).card := by
  let T : Finset V := {x,y}
  let U := Tᶜ
  let S := fixedSamples I T
  let W := fun z => fixedSamples I (insert z T)
  have hu : 2 ≤ U.card := by
    unfold U
    rw [card_compl]
    have ht : T.card ≤ 2 := card_le_two
    omega
  have hpow : 2*U.card ≤ U.card ^ I.card := by
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < U.card) hm)
    rw [sq]
    exact Nat.mul_le_mul_right _ hu
  have hw (z : V) (hz : z ∈ U) : 2 * (W z).card * U.card ≤ S.card := by
    have ht : (W z).card * U.card ^ I.card = S.card := by
      unfold U
      rw [card_compl]
      exact fix_one I (mem_compl.mp hz)
    rw [← ht,mul_comm 2,mul_assoc]
    exact Nat.mul_le_mul_left _ hpow
  have hs := sum_le_sum hw
  rw [← sum_mul,← mul_sum,sum_const,smul_eq_mul,mul_comm U.card S.card] at hs
  have h1 := Nat.le_of_mul_le_mul_right hs (by omega : 0 < U.card)
  have h2 := (Nat.mul_le_mul_left 2 (card_biUnion_le (s := U) (t := W))).trans h1
  have h3 := card_sdiff_add_card_inter S (U.biUnion W)
  have h4 := card_le_card (show S ∩ U.biUnion W ⊆ U.biUnion W from inter_subset_right)
  change S.card ≤ 2*(S \ U.biUnion W).card
  omega

private def swapLabel (i : J) (x y : V) (p : Batch J V) :=
  fun j => if j = i then (p j).trans (Equiv.swap x y) else p j

omit [Fintype J] [Fintype V] in
private lemma swap_involution (i : J) (x y : V) : Function.Involutive (swapLabel i x y) := by
  intro p
  ext j v
  by_cases h : j = i <;> simp [swapLabel,h]

private lemma action_at {I : Finset J} {x y : V} {p : Batch J V}
    (h : p ∈ justTwo I x y) {i j : J} (hj : j ∈ I) :
    swapLabel i x y p j x = if j = i then y else x := by
  have ht := fixed_mem.mp (mem_sdiff.mp h).1 j hj x (by simp)
  by_cases he : j = i
  · rw [swapLabel,ite_eq_left he,Equiv.trans_apply,ht,Equiv.swap_apply_left]
    simp [he]
  simp [swapLabel,he,ht]

private lemma swap_gives_pair {I : Finset J} {x y : V} {p : Batch J V}
    (h : p ∈ justTwo I x y) {i : J} (hi : i ∈ I) (hne : x ≠ y) :
    swapLabel i x y p ∈ witnesses I V \ singles I V := by
  let q := swapLabel i x y p
  have hfix := fixed_mem.mp (mem_sdiff.mp h).1
  have perm (j : J) (hj : j ∈ I) (v : V) :
      p j v ∈ ({x,y} : Finset V) ↔ v ∈ ({x,y} : Finset V) := by
    have h1 := hfix j hj x (by simp)
    have h2 := hfix j hj y (by simp)
    simp only [mem_insert,mem_singleton]
    exact or_congr ⟨fun e => (p j).injective (e.trans h1.symm),fun e => e ▸ h1⟩
      ⟨fun e => (p j).injective (e.trans h2.symm),fun e => e ▸ h2⟩
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,{x,y},by simp,card_le_two,?_⟩,?_⟩
  · intro j hj v
    by_cases hij : j = i
    · rw [swapLabel,ite_eq_left hij,Equiv.trans_apply,← perm j hj v]
      suffices ∀ z : V, Equiv.swap x y z ∈ ({x,y}:Finset V) ↔ z ∈ ({x,y}:Finset V) from this _
      intro z
      by_cases h1 : z = x
      · simp [h1]
      by_cases h2 : z = y
      · simp [h2]
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [swapLabel,ite_eq_right hij]
    exact perm _ hj _
  intro hq
  obtain ⟨z,hz⟩ := (mem_filter.mp hq).2
  have hq' : ∀ j ∈ I, q j z = z := (mem_filter.mp hz).2
  have h1 : z ≠ x := by
    intro he
    have ht := hq' i hi
    rw [he] at ht
    exact hne ((show q i x = x from ht).symm.trans (by simpa [q] using action_at (i := i) h hi))
  have h2 : z ≠ y := by
    intro he
    have ht := hq' i hi
    rw [he] at ht
    simp [q,swapLabel,hfix i hi y (by simp),hne] at ht
  apply (mem_sdiff.mp h).2
  refine mem_biUnion.mpr ⟨z,by simp [h1,h2],fixed_mem.mpr ?_⟩
  intro j hj v hv
  rcases mem_insert.mp hv with he|hv
  · subst v
    have hqz := hq' j hj
    by_cases hij : j = i
    · change swapLabel i x y p j z = z at hqz
      rw [swapLabel,ite_eq_left hij,Equiv.trans_apply] at hqz
      apply (Equiv.swap x y).injective
      rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
    simpa [q,swapLabel,hij] using hqz
  exact hfix j hj v hv

private lemma single_witness (I : Finset J) : singles I V ⊆ witnesses I V := by
  intro p hp
  obtain ⟨v,hv⟩ := (mem_filter.mp hp).2
  refine mem_filter.mpr ⟨mem_univ _,{v},singleton_nonempty _,by simp,?_⟩
  intro i hi x
  have h := (mem_filter.mp hv).2 i hi
  simp only [mem_singleton]
  exact ⟨fun he => (p i).injective (he.trans h.symm),fun he => he ▸ h⟩

-- The exact pair-intersection probability is slightly larger than N^(-2m).
-- Correct the difference with disjoint two-point invariant events, each
-- witnessed by a single distinguished transposition involving x.
private lemma bonus (I : Finset J) (hn : 4 ≤ Fintype.card V) (x : V) {b : ℕ}
    (hb : ∀ v w : V, v ≠ w → (fixedSamples I {v,w}).card = b) :
    (I.card-1)*((Fintype.card V-1)*b) ≤ 2*(witnesses I V \ singles I V).card := by
  by_cases hm : 2 ≤ I.card
  · let D := I ×ˢ (univ.erase x)
    let B := fun z : J × V => (justTwo I x z.2).image (swapLabel z.1 x z.2)
    have hsub : D.biUnion B ⊆ witnesses I V \ singles I V := by
      intro p hp
      obtain ⟨⟨i,y⟩,hi,hp⟩ := mem_biUnion.mp hp
      obtain ⟨hi,hy⟩ := mem_product.mp hi
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact swap_gives_pair hq hi (mem_erase.mp hy).1.symm
    have hd : (D : Set (J × V)).PairwiseDisjoint B := by
      rintro ⟨i,y⟩ hi ⟨j,z⟩ hj hne
      apply disjoint_left.mpr
      intro p hp hq
      obtain ⟨hi,hy⟩ := mem_product.mp hi
      obtain ⟨hj,hz⟩ := mem_product.mp hj
      obtain ⟨r,hr,hp⟩ := mem_image.mp hp
      obtain ⟨s,hs,hq⟩ := mem_image.mp hq
      have he : swapLabel i x y r i x = swapLabel j x z s i x :=
        congrArg (fun t : Batch J V => t i x) (hp.trans hq.symm)
      change i ∈ I at hi
      change r ∈ justTwo I x y at hr
      change s ∈ justTwo I x z at hs
      rw [action_at hr hi,action_at hs hi,ite_eq_left rfl] at he
      by_cases h : i = j
      · rw [ite_eq_left h] at he
        exact hne (Prod.ext h he)
      rw [ite_eq_right h] at he
      exact (mem_erase.mp hy).1 he
    have hsize (z : J × V) (hz : z ∈ D) : b ≤ 2*(B z).card := by
      have hne := (mem_erase.mp (mem_product.mp hz).2).1.symm
      unfold B
      rw [card_image_of_injective _ (swap_involution _ _ _).injective,← hb x z.2 hne]
      exact two_many I hm hn hne
    have hc := sum_le_sum hsize
    rw [← mul_sum,← card_biUnion hd,sum_const,smul_eq_mul] at hc
    have hs : D.card = I.card*(Fintype.card V - 1) := by
      rw [show D = _ from rfl,card_product,card_erase_of_mem (mem_univ x),card_univ]
    rw [hs,mul_assoc] at hc
    exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans
      (hc.trans (Nat.mul_le_mul_left _ (card_le_card hsub)))
  rw [show I.card-1 = 0 by omega,zero_mul]
  exact Nat.zero_le _

private lemma witness_count (I : Finset J) (hn : 4 ≤ Fintype.card V) :
    ∃ a b : ℕ, a * (Fintype.card V)^I.card = Fintype.card (Batch J V) ∧
      b * (Fintype.card V - 1)^I.card = a ∧
      2*(Fintype.card V*a)+(I.card-1)*((Fintype.card V-1)*b) ≤
      2*(witnesses I V).card + Fintype.card V*((Fintype.card V-1)*b) := by
  obtain ⟨a,b,h1,h2,ha,hb⟩ := first_two I hn
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have h3 := single_lower I ha hb
  have h4 := bonus I hn x hb
  have h5 := card_sdiff_add_card_eq_card (single_witness (V := V) I)
  exact ⟨a,b,h1,h2,by omega⟩

private lemma chance_arith {n a b w t : ℝ} (hn : 4 ≤ n) (hb : 0 ≤ b) (ht : 0 < t)
    (m : ℕ) (h1 : a*n^(m+1) = t) (h2 : b*(n-1)^(m+1) = a)
    (h3 : 2*(n*a)+m*((n-1)*b) ≤ 2*w+n*((n-1)*b)) :
    n^(1-((m+1:ℕ):ℤ)) - (1/2)*n^(2-2*((m+1:ℕ):ℤ)) ≤ w/t := by
  have hp : 0 < n := by linarith
  have hq : (0:ℝ) ≤ n-1 := by linarith
  have h4 : -2 ≤ -1/n := by rw [le_div_iff₀ hp]; linarith
  have h5 := one_add_mul_le_pow h4 m
  rw [show (1:ℝ)+ -1/n = (n-1)/n by field_simp; ring,div_pow] at h5
  have h6 : n-m ≤ n*((n-1)^m/n^m) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h5 hp.le)
    exact le_of_eq (by field_simp; ring)
  let p := n^(1-((m+1:ℕ):ℤ))
  have heq : p = 1/n^m := by
    unfold p
    rw [show (1:ℤ)-((m+1:ℕ):ℤ) = -(m:ℤ) by omega,zpow_neg,zpow_natCast,one_div]
  have hp1 : p*t = n*a := by rw [heq,← h1,pow_succ]; field_simp
  have hp2 : (n-m)*((n-1)*b) ≤ p*(n*a) := by
    apply (mul_le_mul_of_nonneg_right h6 (mul_nonneg hq hb)).trans
    rw [heq,← h2,pow_succ]
    exact le_of_eq (by ring)
  rw [show (2:ℤ)-2*((m+1:ℕ):ℤ) = (1-((m+1:ℕ):ℤ))*(2:ℕ) by omega,
    zpow_mul,zpow_natCast,le_div_iff₀ ht]
  change (p-1/2*p^2)*t ≤ w
  linarith [congrArg (fun z : ℝ => p*z) hp1]

private lemma witness_prob (I : Finset J) (hm : 1 ≤ I.card) (hn : 4 ≤ Fintype.card V) :
    (Fintype.card V:ℝ)^(1-(I.card:ℤ)) -
      (1/2)*(Fintype.card V:ℝ)^(2-2*(I.card:ℤ)) ≤
      (witnesses I V).card/(Fintype.card (Batch J V):ℝ) := by
  obtain ⟨a,b,h1,h2,h3⟩ := witness_count I hn
  let m := I.card-1
  have he : I.card = m+1 := by unfold m; omega
  rw [he] at h1 h2 h3 ⊢
  rw [Nat.add_sub_cancel] at h3
  have ht : 0 < Fintype.card (Batch J V) := Fintype.card_pos
  apply chance_arith (a := a) (b := b) (by exact_mod_cast hn) (Nat.cast_nonneg _)
    (by exact_mod_cast ht) m
  · exact_mod_cast h1
  · have h := congrArg (Nat.cast : ℕ → ℝ) h2
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ Fintype.card V),Nat.cast_one] using h
  have h := Nat.cast_le (α := ℝ) |>.mpr h3
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub
    (by omega : 1 ≤ Fintype.card V),Nat.cast_one] using h

variable {s n : ℕ}

private lemma probability_transfer {m : ℕ} (hm : 1 ≤ m) (hms : m ≤ s)
    (R : SpectralEvent) (K : ℕ)
    (hR : ∀ n : ℕ, K ≤ n+2 → ∀ p : Fin s → Equiv.Perm (Fin (n+2)),
      ∀ I : Finset (Fin s), I.card = m → invariantPair I p →
      R.admits n (sortedSpectrum (permutationGraph p))) :
    lowerFixedPointProbability (2*s) m R := by
  obtain ⟨I,_,hI⟩ := exists_subset_card_eq
    (show m ≤ (univ : Finset (Fin s)).card by simpa using hms)
  refine ⟨max K 4,?_⟩
  intro n hn
  have hn' : 4 ≤ Fintype.card (Fin (n+2)) := by rw [Fintype.card_fin]; omega
  have hb := witness_prob I (by rwa [hI]) hn'
  rw [hI,Fintype.card_fin] at hb
  push_cast at hb
  unfold modelEvent
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  unfold permutationEvent uniformOf
  simp only [Bool.false_eq_true,false_implies,filter_true,card_univ]
  apply hb.trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  exact mem_filter.mpr ⟨mem_univ _,hR n (by omega) p I hI (mem_filter.mp hp).2⟩

open scoped Matrix RealInnerProductSpace

private noncomputable def actP (p : Fin s → Equiv.Perm (Fin n)) (u : Fin n → ℝ) (v : Fin n) :=
  ∑ a : Letter s, u (letterAction3 p v a)

private lemma acts_as (p : Fin s → Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    adjacency (permutationGraph p) *ᵥ x = actP p x := by
  ext i
  change (∑ v, adjacency (permutationGraph p) i v * x v) =
    ∑ a : Letter s, x (letterAction3 p i a)
  rw [← sum_fiberwise univ (letterAction3 p i) (fun a => x (letterAction3 p i a))]
  apply sum_congr rfl
  intro v _
  rw [adjacencyLetterCount3,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro a ha
  rw [(mem_filter.mp ha).2]

private lemma labels_card (s : ℕ) : Fintype.card (Letter s) = 2*s := by
  simp [Letter,mul_comm]

private lemma inverse_letter (p : Fin s → Equiv.Perm (Fin n)) (a : Letter s) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, letterAction3 p i a = σ i := by
  rcases a with ⟨j,b⟩
  cases b
  · exact ⟨p j,fun _ => rfl⟩
  · exact ⟨(p j).symm,fun _ => rfl⟩

private lemma act_sum (p : Fin s → Equiv.Perm (Fin n)) (u : Fin n → ℝ) :
    ∑ i, actP p u i = (2*s:ℝ)*(∑ i, u i) := by
  unfold actP
  rw [sum_comm]
  have h (a : Letter s) : ∑ i, u (letterAction3 p i a) = ∑ i, u i := by
    obtain ⟨σ,hσ⟩ := inverse_letter p a
    simp only [hσ]
    exact Equiv.sum_comp σ u
  simp only [h,sum_const,nsmul_eq_mul,card_univ,labels_card,Nat.cast_mul,Nat.cast_ofNat]

private lemma second_test (p : Fin s → Equiv.Perm (Fin (n+2))) (r : ℝ)
    (u v : Fin (n+2) → ℝ) (hu : ∃ i, 0 < u i) (hv : ∃ i, 0 < v i)
    (hs : ∀ i, v i ≠ 0 → u i = 0 ∧ actP p u i = 0)
    (h1 : r*(∑ i, (u i)^2) ≤ ∑ i, u i * actP p u i)
    (h2 : r*(∑ i, (v i)^2) ≤ ∑ i, v i * actP p v i) :
    r ≤ sortedSpectrum (permutationGraph p) 1 := by
  let A := adjacency (permutationGraph p)
  let f := fun w : Fin (n+2) → ℝ => WithLp.toLp 2 w
  have hn (w : Fin (n+2) → ℝ) (hw : ∃ i, 0 < w i) : f w ≠ 0 := by
    intro h
    obtain ⟨i,hi⟩ := hw
    exact hi.ne' (congrArg (fun y : EuclideanSpace ℝ (Fin (n+2)) => y i) h)
  have inner (w z : Fin (n+2) → ℝ) :
      ⟪A.toEuclideanLin (f w),f z⟫ = ∑ i, z i * actP p w i := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,A,f,Matrix.toLpLin_apply,acts_as]
  have first : ⟪f u,f v⟫ = 0 := by
    simp only [f,PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
    apply sum_eq_zero
    intro i _
    by_cases h : v i = 0
    · rw [h,zero_mul]
    rw [(hs i h).1,mul_zero]
  have orth : ⟪A.toEuclideanLin (f u),f v⟫ = 0 := by
    rw [inner]
    apply sum_eq_zero
    intro i _
    by_cases h : v i = 0
    · rw [h,zero_mul]
    rw [(hs i h).2,mul_zero]
  have hbound (w : Fin (n+2) → ℝ) (hw : ∃ i, 0 < w i)
      (hh : r*(∑ i, w i^2) ≤ ∑ i, w i * actP p w i) :
      r ≤ rayleigh29 A.toEuclideanLin (f w) := by
    unfold rayleigh29
    apply (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (hn w hw)))).mpr
    rw [inner,EuclideanSpace.norm_sq_eq]
    simpa only [f,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs] using hh
  have hl := lemma29 n (adjacencyHermitian (permutationGraph p)) (hn u hu) (hn v hv) first orth
  have le := (le_min (hbound u hu h1) (hbound v hv h2)).trans hl
  let h := Matrix.isSymmetric_toEuclideanLin_iff.mpr (adjacencyHermitian (permutationGraph p))
  have cast_eq (k : ℕ) (e : n+2 = k)
      (hk : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+2))) = k) :
      h.eigenvalues hk (Fin.cast e 1) = h.eigenvalues finrank_euclideanSpace_fin 1 := by
    subst k
    rfl
  unfold sortedSpectrum Matrix.IsHermitian.eigenvalues₀
  rw [cast_eq]
  exact le

private def nearby (p : Fin s → Equiv.Perm (Fin n)) (T : Finset (Fin n)) :=
  T.biUnion fun v => univ.image (letterAction3 p v)

private lemma nearby_mem {p : Fin s → Equiv.Perm (Fin n)} {T : Finset (Fin n)}
    {u : Fin n} (hu : u ∈ T) (a : Letter s) : letterAction3 p u a ∈ nearby p T :=
  mem_biUnion.mpr ⟨u,hu,mem_image_of_mem _ (mem_univ a)⟩

private lemma nearby_size (p : Fin s → Equiv.Perm (Fin n)) (T : Finset (Fin n)) :
    (nearby p T).card ≤ T.card*(2*s) := by
  apply card_biUnion_le.trans
  have h (v : Fin n) (_ : v ∈ T) : (univ.image (letterAction3 p v)).card ≤ 2*s :=
    card_image_le.trans (by rw [card_univ,labels_card])
  simpa only [sum_const,smul_eq_mul] using sum_le_sum h

private lemma inner_bound {p : Fin s → Equiv.Perm (Fin n)} {L : ℝ} {x : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ x i) (he : ∀ i, L*x i ≤ actP p x i) :
    L*(∑ i, x i ^ 2) ≤ ∑ i, x i * actP p x i := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => by linarith [mul_le_mul_of_nonneg_left (he i) (hp i)]

private def outsideMark (T : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ T then 0 else 1

private lemma outside_energy (p : Fin s → Equiv.Perm (Fin n)) (T : Finset (Fin n))
    {L : ℝ} (h : 2*(s:ℝ)*T.card ≤ (2*s-L)*(n-T.card)) :
    L*(∑ i, outsideMark T i ^ 2) ≤ ∑ i, outsideMark T i * actP p (outsideMark T) i := by
  let v := outsideMark T
  have hv (i : Fin n) : v i = 0 ∨ v i = 1 := by unfold v outsideMark; split <;> simp
  have hi (i : Fin n) : actP p v i ≤ (2*s:ℝ) := by
    have hh : (∑ a, v (letterAction3 p i a)) ≤ ∑ _a : Letter s, (1:ℝ) :=
      sum_le_sum fun a _ => by rcases hv (letterAction3 p i a) with h|h <;> simp [h]
    simpa only [actP,sum_const,nsmul_eq_mul,card_univ,labels_card,Nat.cast_mul,Nat.cast_ofNat,mul_one] using hh
  have ht (i : Fin n) (_ : i ∈ univ) :
      actP p v i ≤ v i * actP p v i + if i ∈ T then 2*(s:ℝ) else 0 := by
    by_cases h : i ∈ T
    · simpa [v,outsideMark,h] using hi i
    simp [v,outsideMark,h]
  have hv1 : ∑ i, v i = (n:ℝ)-T.card := by
    have htmp (i) : v i = 1- if i ∈ T then 1 else 0 := by
      by_cases h : i ∈ T <;> simp [v,outsideMark,h]
    simp only [htmp,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,
      Fintype.card_fin,sum_boole,filter_mem_eq_inter,univ_inter]
  have hv2 : (∑ i, v i ^ 2) = ∑ i, v i :=
    sum_congr rfl fun i _ => by rcases hv i with h|h <;> simp [h]
  have h1 := sum_le_sum ht
  rw [act_sum,hv1,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul] at h1
  change L*(∑ i, v i^2) ≤ ∑ i, v i*actP p v i
  rw [hv2,hv1]
  linarith

-- A bounded test vector with a pointwise lower bound can be paired with
-- the indicator outside its closed neighbourhood, uniformly for large n.
private lemma local_test (s K : ℕ) {L : ℝ} (hL : L < 2*(s:ℝ)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n+2 → ∀ p : Fin s → Equiv.Perm (Fin (n+2)),
      ∀ (u : Fin (n+2) → ℝ) (T : Finset (Fin (n+2))),
      T.card ≤ K → (∀ i ∉ T, u i = 0) → (∀ i, 0 ≤ u i) → (∃ i, 0 < u i) →
      (∀ i, L*u i ≤ actP p u i) → L ≤ sortedSpectrum (permutationGraph p) 1 := by
  let B := K+K*(2*s)
  have hpos := sub_pos.mpr hL
  obtain ⟨N,hN⟩ := exists_nat_gt ((B:ℝ)+2*s*B/(2*s-L))
  refine ⟨N,?_⟩
  intro n hn p u T ht hzero hp hu he
  let S := T ∪ nearby p T
  have hs : S.card ≤ B := (card_union_le _ _).trans
    (Nat.add_le_add ht ((nearby_size p T).trans (Nat.mul_le_mul_right _ ht)))
  have hn' : (N:ℝ) ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast hn
  have hB : B < n+2 := by
    have hq : (0:ℝ) ≤ 2*s*B/(2*s-L) := by positivity
    exact_mod_cast (show (B:ℝ) < ((n+2:ℕ):ℝ) by linarith)
  obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset (Fin (n+2))).card by rw [card_univ,Fintype.card_fin]; omega)
  refine second_test p L u (outsideMark S) hu ⟨v,by simp [outsideMark,hv]⟩
    ?_ (inner_bound hp he) (outside_energy p S ?_)
  · intro i hi
    have hni : i ∉ S := by intro h; exact hi (by simp [outsideMark,h])
    refine ⟨hzero i (fun h => hni (mem_union_left _ h)),?_⟩
    apply sum_eq_zero
    intro a _
    apply hzero
    intro ha
    have h' := nearby_mem (p := p) ha (reverseLetter3 a)
    rw [undoLetter3] at h'
    exact hni (mem_union_right _ h')
  have hs' : (S.card:ℝ) ≤ B := by exact_mod_cast hs
  have hq := (div_lt_iff₀ hpos).mp ((lt_sub_iff_add_lt').mpr hN)
  linarith [mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ (s:ℝ)),
    mul_le_mul_of_nonneg_left hs' hpos.le,mul_le_mul_of_nonneg_left hn' hpos.le]

private def preserves (p : Fin s → Equiv.Perm (Fin n)) (I : Finset (Fin s)) (T : Finset (Fin n)) :=
  ∀ i ∈ I, ∀ v, p i v ∈ T ↔ v ∈ T

private lemma letter_fix {p : Fin s → Equiv.Perm (Fin n)} {I : Finset (Fin s)} {T : Finset (Fin n)}
    (h : preserves p I T) {a : Letter s} (ha : a.1 ∈ I) (u : Fin n) :
    letterAction3 p u a ∈ T ↔ u ∈ T := by
  rcases a with ⟨i,b⟩
  cases b
  · exact h i ha u
  change (p i).symm u ∈ T ↔ u ∈ T
  simpa using (h i ha ((p i).symm u)).symm

private lemma base_layer {p : Fin s → Equiv.Perm (Fin n)} {I : Finset (Fin s)}
    {T : Finset (Fin n)} (h : preserves p I T) {x : Fin n → ℝ} {v : Fin n} (hv : v ∈ T)
    {b c : ℝ} (hb : ∀ u ∈ T, b ≤ x u) (hc : ∀ a, c ≤ x (letterAction3 p v a)) :
    2*(I.card:ℝ)*b + (2*(s:ℝ)-2*I.card)*c ≤ actP p x v := by
  let S : Finset (Letter s) := I ×ˢ univ
  have hS : S.card = 2*I.card := by simp [S,mul_comm]
  have h1 : (∑ _a ∈ S, b) ≤ ∑ a ∈ S, x (letterAction3 p v a) :=
    sum_le_sum fun a ha => hb _ ((letter_fix h (mem_product.mp ha).1 v).mpr hv)
  have h2 : (∑ _a ∈ Sᶜ, c) ≤ ∑ a ∈ Sᶜ, x (letterAction3 p v a) :=
    sum_le_sum fun a _ => hc a
  have h3 := add_le_add h1 h2
  rw [S.sum_add_sum_compl,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_compl,
    Nat.cast_sub (card_le_univ _),labels_card,hS] at h3
  push_cast at h3
  exact h3

private def insideMark (T : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ T then 1 else 0

private lemma everywhere_fixed {p : Fin s → Equiv.Perm (Fin (n+2))}
    {T : Finset (Fin (n+2))} (hT : T.Nonempty) (hT' : T.card ≤ 2) (hn : 4 ≤ n+2)
    (h : preserves p univ T) : 2*(s:ℝ) ≤ sortedSpectrum (permutationGraph p) 1 := by
  obtain ⟨v,hv⟩ := hT
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < (univ : Finset (Fin (n+2))).card by rw [card_univ,Fintype.card_fin]; omega)
  have adj (f : Fin (n+2) → ℝ) (hf : ∀ i a, f (letterAction3 p i a) = f i) (i) :
      actP p f i = 2*(s:ℝ)*f i := by
    simp only [actP,hf,sum_const,nsmul_eq_mul,card_univ,labels_card,Nat.cast_mul,Nat.cast_ofNat]
  have ha := adj (insideMark T) (fun i a => by simp only [insideMark,letter_fix h (mem_univ a.1)])
  have hb := adj (outsideMark T) (fun i a => by simp only [outsideMark,letter_fix h (mem_univ a.1)])
  refine second_test p _ (insideMark T) (outsideMark T) ⟨v,by simp [insideMark,hv]⟩
    ⟨w,by simp [outsideMark,hw]⟩ ?_ (inner_bound ?_ (fun i => (ha i).ge))
      (inner_bound ?_ (fun i => (hb i).ge))
  · intro i hi
    have hh : i ∉ T := fun h => hi (by simp [outsideMark,h])
    simp [ha,insideMark,hh]
  · intro i; unfold insideMark; split <;> simp
  intro i; unfold outsideMark; split <;> simp

theorem prove_claim_14 : Audit.A4292.claim_14 := by
  intro s m _ hm hms
  rcases hms.eq_or_lt with he|hl
  · subst s
    refine probability_transfer hm le_rfl _ 4 ?_
    intro n hn p I hi hw
    obtain ⟨T,ht,ht',hh⟩ := hw
    have heq : I = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [hi])
    subst I
    exact everywhere_fixed ht ht' hn hh
  have hlt : 2*(m:ℝ) < 2*(s:ℝ) := by exact_mod_cast (by omega : 2*m < 2*s)
  obtain ⟨K,hK⟩ := local_test s 2 hlt
  refine probability_transfer hm hms _ K ?_
  intro n hn p I hi hw
  obtain ⟨T,ht,ht',hh⟩ := hw
  obtain ⟨v,hv⟩ := ht
  have h0 (i) : 0 ≤ insideMark T i := by unfold insideMark; split <;> simp
  refine hK n hn p (insideMark T) T ht' (fun i h => by simp [insideMark,h]) h0
    ⟨v,by simp [insideMark,hv]⟩ ?_
  intro i
  by_cases hit : i ∈ T
  · have hu := base_layer (p := p) (I := I) (T := T) (x := insideMark T) hh hit
      (b := 1) (fun u hu => by simp [insideMark,hu]) (c := 0) (fun a => h0 _)
    simpa [hi,insideMark,hit] using hu
  rw [show insideMark T i = 0 from ite_eq_right hit,mul_zero]
  exact sum_nonneg (fun _ _ => h0 _)

-- Two roots of the branch recurrence. Subtracting a sufficiently small
-- multiple of the slower decaying solution gives a finite stopping level.
private lemma radial_profile (d k : ℝ) (hd : 4 ≤ d) (hk : 2 ≤ k)
    (hle : k ≤ d) (hs : Real.sqrt (d-1) < k-1) :
    ∃ (L : ℝ) (K : ℕ) (f : ℕ → ℝ),
      2*Real.sqrt (d-1) < L ∧ L < d ∧ 0 < f 0 ∧ f (K+1) ≤ 0 ∧
      L*f 0 ≤ k*f 0 + (d-k)*f 1 ∧
      (∀ i : ℕ, 0 < f (i+1) → L*f (i+1) ≤ f i + (d-1)*f (i+2)) := by
  let q := k-1
  let a := 1/q
  let b := q/(d-1)
  let A := q+(d-1)/q
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d-1 := by linarith
  have hq : 0 < q := by unfold q; linarith
  have hb : 0 < b := by unfold b; positivity
  have ha : 0 < a := by unfold a; positivity
  have hb1 : b ≤ 1 := (div_le_one hd1).mpr (by unfold q; linarith)
  have ha1 : a ≤ 1 := (div_le_one hq).mpr (by unfold q; linarith)
  have hab : a < b := by
    apply (div_lt_div_iff₀ hq hd1).mpr
    have hu := pow_lt_pow_left₀ (by exact hs : Real.sqrt (d-1) < q)
      (Real.sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0)
    rw [Real.sq_sqrt hd1.le] at hu
    linarith
  have ha' : A*a = 1+(d-1)*a^2 := by unfold A a; field_simp
  have hb' : A*b = 1+(d-1)*b^2 := by unfold A b; field_simp; ring
  have hr : A = k+(d-k)*a := by
    unfold A a q
    have : 0 < k-1 := by linarith
    field_simp
    ring
  have hlow : 2*Real.sqrt (d-1) < A := by
    have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact hs.ne : Real.sqrt (d-1) ≠ q))
    unfold A
    apply lt_of_mul_lt_mul_right _ hq.le
    rw [add_mul,div_mul_cancel₀ _ hq.ne']
    linarith [Real.sq_sqrt hd1.le]
  have hhi : A ≤ d := by
    linarith [mul_le_mul_of_nonneg_left ha1 (sub_nonneg.mpr hle)]
  obtain ⟨L,hLo,hL⟩ := exists_between hlow
  have hL0 : 0 < L := lt_of_le_of_lt (by positivity) hLo
  have hq0 : 0 < (A-L)/d := div_pos (sub_pos.mpr hL) hd0
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min zero_lt_one hq0)
  obtain ⟨hc1,hc2⟩ := lt_min_iff.mp hc'
  let f := fun i : ℕ => a^i - c*b^i
  have hfrac : a/b < 1 := (div_lt_one hb).mpr hab
  obtain ⟨K,hK⟩ := exists_pow_lt_of_lt_one hc hfrac
  have hdec := pow_le_pow_of_le_one (div_nonneg ha.le hb.le) hfrac.le (Nat.le_succ K)
  have hstop := hdec.trans_lt hK
  rw [div_pow] at hstop
  refine ⟨L,K,f,hLo,hL.trans_le hhi,?_,?_,?_,?_⟩
  · simpa [f] using sub_pos.mpr hc1
  · exact sub_nonpos.mpr ((div_lt_iff₀ (by positivity)).mp hstop).le
  · have hcd := (lt_div_iff₀ hd0).mp hc2
    have ht := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb1 (sub_nonneg.mpr hle)) hc.le
    simp only [f,pow_zero,pow_one]
    linarith [mul_pos hc hL0]
  intro i hi
  have hrec (z : ℝ) (hz : A*z = 1+(d-1)*z^2) :
      A*z^(i+1) = z^i + (d-1)*z^(i+2) := by
    rw [pow_succ,pow_add]
    linarith [congrArg (fun t : ℝ => t*z^i) hz]
  apply (mul_le_mul_of_nonneg_right hL.le hi.le).trans
  unfold f
  linarith [hrec a ha',congrArg (fun z : ℝ => c*z) (hrec b hb')]

private def layerSet (p : Fin s → Equiv.Perm (Fin n)) (T : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => T
  | k+1 => nearby p (layerSet p T k)

private lemma layer_card (p : Fin s → Equiv.Perm (Fin n)) (T : Finset (Fin n))
    (hT : T.card ≤ 2) (k : ℕ) : (layerSet p T k).card ≤ 2*(2*s)^k := by
  induction k with
  | zero => simpa [layerSet]
  | succ k ih =>
    rw [layerSet,pow_succ,← mul_assoc]
    exact (nearby_size _ _).trans (Nat.mul_le_mul_right _ ih)

-- A vertex may be reached at several lengths. Take the largest candidate,
-- so no tree-likeness assumption on the ball is necessary.
private noncomputable def proposals (p : Fin s → Equiv.Perm (Fin n))
    (T : Finset (Fin n)) (K : ℕ) (f : ℕ → ℝ) (v : Fin n) :=
  insert 0 (((range (K+1)).filter fun i => v ∈ layerSet p T i).image f)

private noncomputable def wave (p : Fin s → Equiv.Perm (Fin n)) (T : Finset (Fin n))
    (K : ℕ) (f : ℕ → ℝ) (v : Fin n) :=
  (proposals p T K f v).max' (by exact ⟨0,mem_insert_self _ _⟩)

private lemma wave_nonnegative (p : Fin s → Equiv.Perm (Fin n)) (T : Finset (Fin n))
    (K : ℕ) (f : ℕ → ℝ) (v : Fin n) : 0 ≤ wave p T K f v :=
  le_max' _ 0 (mem_insert_self _ _)

private lemma wave_pick {p : Fin s → Equiv.Perm (Fin n)} {T : Finset (Fin n)}
    {K : ℕ} {f : ℕ → ℝ} {v : Fin n} (h : 0 < wave p T K f v) :
    ∃ i ≤ K, v ∈ layerSet p T i ∧ f i = wave p T K f v := by
  have hm : wave p T K f v ∈ proposals p T K f v := max'_mem _ _
  obtain ⟨i,hi,he⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left h.ne')
  obtain ⟨hi,hv⟩ := mem_filter.mp hi
  exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),hv,he⟩

private lemma wave_at {p : Fin s → Equiv.Perm (Fin n)} {T : Finset (Fin n)}
    {K : ℕ} {f : ℕ → ℝ} (hstop : f (K+1) ≤ 0) {i : ℕ} (hi : i ≤ K+1)
    {v : Fin n} (hv : v ∈ layerSet p T i) : f i ≤ wave p T K f v := by
  rcases hi.eq_or_lt with h|h
  · subst i
    exact hstop.trans (wave_nonnegative _ _ _ _ _)
  exact le_max' _ (f i) (mem_insert_of_mem
    (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr h,hv⟩,rfl⟩))

private lemma wave_energy {p : Fin s → Equiv.Perm (Fin n)} {I : Finset (Fin s)}
    {T : Finset (Fin n)} (h : preserves p I T) {K : ℕ} {f : ℕ → ℝ} {L : ℝ}
    (hstop : f (K+1) ≤ 0)
    (hfirst : L*f 0 ≤ 2*(I.card:ℝ)*f 0 + (2*(s:ℝ)-2*(I.card:ℝ))*f 1)
    (hrec : ∀ i : ℕ, 0 < f (i+1) → L*f (i+1) ≤ f i + (2*(s:ℝ)-1)*f (i+2)) :
    ∀ v, L*wave p T K f v ≤ actP p (wave p T K f) v := by
  intro v
  let x := wave p T K f
  by_cases hv : 0 < x v
  · obtain ⟨i,hi,hmem,hi'⟩ := wave_pick (show 0 < wave p T K f v from hv)
    have hnext (a : Letter s) : f (i+1) ≤ x (letterAction3 p v a) :=
      wave_at hstop (by omega) (by rw [layerSet]; exact nearby_mem hmem a)
    rw [← hi']
    cases i with
    | zero =>
      apply hfirst.trans
      apply base_layer h (show v ∈ T from hmem) _ hnext
      exact fun u hu => wave_at hstop (by omega) (show u ∈ layerSet p T 0 from hu)
    | succ i =>
      rw [layerSet] at hmem
      obtain ⟨u,hu,hv'⟩ := mem_biUnion.mp hmem
      obtain ⟨a,_,ha⟩ := mem_image.mp hv'
      let b := reverseLetter3 a
      have hu' : letterAction3 p v b = u := by rw [← ha]; exact undoLetter3 p u a
      have hprev : f i ≤ x (letterAction3 p v b) := by
        rw [hu']
        exact wave_at hstop (by omega) hu
      have htail : (∑ _j ∈ univ.erase b, f (i+2)) ≤
          ∑ j ∈ univ.erase b, x (letterAction3 p v j) :=
        sum_le_sum fun j _ => hnext j
      have hcard : 1 ≤ Fintype.card (Letter s) := Fintype.card_pos_iff.mpr ⟨b⟩
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ b),card_univ,
        Nat.cast_sub hcard,labels_card,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at htail
      apply (hrec i (hi'.symm ▸ (show 0 < wave p T K f v from hv))).trans
      rw [actP,← add_sum_erase _ _ (mem_univ b)]
      exact add_le_add hprev htail
  have hz : wave p T K f v = 0 := le_antisymm (le_of_not_gt hv) (wave_nonnegative _ _ _ _ _)
  rw [hz,mul_zero]
  exact sum_nonneg fun _ _ => wave_nonnegative _ _ _ _ _

theorem prove_claim_15 : Audit.A4292.claim_15 := by
  intro s m hs hm hms hroot
  have hd : (4:ℝ) ≤ 2*s := by exact_mod_cast (by omega : 4 ≤ 2*s)
  have hk : (2:ℝ) ≤ 2*m := by exact_mod_cast (by omega : 2 ≤ 2*m)
  have hle : 2*(m:ℝ) ≤ 2*s := by exact_mod_cast (by omega : 2*m ≤ 2*s)
  push_cast at hroot
  obtain ⟨L,K,f,hL,hupper,hf,hstop,hfirst,hrec⟩ := radial_profile _ _ hd hk hle hroot
  let B := ∑ i ∈ range (K+1), 2*(2*s)^i
  obtain ⟨N,hN⟩ := local_test s B hupper
  refine probability_transfer hm hms _ N ?_
  intro n hn p I hi hw
  obtain ⟨T,ht,ht',hh⟩ := hw
  let S := (range (K+1)).biUnion (layerSet p T)
  have hsize : S.card ≤ B := card_biUnion_le.trans
    (sum_le_sum fun i _ => layer_card p T ht' i)
  have hzero (v : Fin (n+2)) (hv : v ∉ S) : wave p T K f v = 0 := by
    apply le_antisymm _ (wave_nonnegative _ _ _ _ _)
    by_contra! hp
    obtain ⟨i,hk,hmem,_⟩ := wave_pick hp
    exact hv (mem_biUnion.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hk),hmem⟩)
  have hpos : ∃ v, 0 < wave p T K f v := by
    obtain ⟨v,hv⟩ := ht
    exact ⟨v,hf.trans_le (wave_at hstop (by omega) (show v ∈ layerSet p T 0 from hv))⟩
  have htest := hN n hn p (wave p T K f) S hsize hzero (wave_nonnegative _ _ _ _) hpos
    (wave_energy (I := I) hh hstop (by rw [hi]; exact hfirst) hrec)
  change rootEdge (2*s) < _
  unfold rootEdge
  push_cast
  exact hL.trans_le htest

end Sub.S8438
