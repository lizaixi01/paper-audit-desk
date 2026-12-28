import Audit.A10339
import Audit.A10339s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10547

open Finset Colex Audit.A10339
open scoped Classical
abbrev Bits (n : ℕ) := Fin n → Bool
variable {n : ℕ} (e : Fin n ↪o ℕ)
def ground := (univ : Finset (Fin n)).image e
def supp (x : Bits n) := (univ.filter fun i => x i = true).image e
def liftFam (A : Fam) : Set (Bits n) := {x | supp e x ∈ A}
def lowerB (x y : Bits n) := ∃ j, x j = false ∧ y j = true ∧ ∀ k, j < k → x k = y k
def sameB (J : Finset (Fin n)) (x y : Bits n) := ∀ i, i ∉ J → x i = y i
def compressB (A : Set (Bits n)) (J : Finset (Fin n)) :=
  {x : Bits n | {y | sameB J x y ∧ lowerB y x}.ncard < {y | sameB J x y ∧ y ∈ A}.ncard}
def packedB (A : Set (Bits n)) (r : ℕ) := ∀ J : Finset (Fin n), J.card ≤ r → compressB A J = A
def putB (x : Bits n) (i k : Fin n) := if k = i then true else x k
def downB (A : Set (Bits n)) := ∀ i (x : Bits n), x i = false → putB x i ∈ A → x ∈ A
def shiftB (A : Set (Bits n)) := ∀ i j (x : Bits n), i < j → x i = false → x j = false → putB x j ∈ A → putB x i ∈ A
def initialB (A : Set (Bits n)) := A = ∅ ∨ ∃ y : Bits n, A = {x | lowerB x y ∨ x = y}


theorem memS (x : Bits n) (i : Fin n) : e i ∈ supp e x ↔ x i = true := by
  simp [supp, e.injective.eq_iff]

theorem subS (x : Bits n) : supp e x ⊆ ground e := by
  unfold supp ground
  exact Finset.image_subset_image (Finset.filter_subset _ _)

theorem injS : Function.Injective (supp e) := by
  intro x y h
  funext i
  rw [Bool.eq_iff_iff, ← memS e x i, ← memS e y i, h]

theorem surS (s : Word) (hs : s ⊆ ground e) : ∃ x, supp e x = s := by
  let x : Bits n := fun i => decide (e i ∈ s)
  refine ⟨x, ?_⟩
  ext a
  by_cases ha : a ∈ ground e
  · unfold ground at ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    rw [memS]
    simp [x]
  · exact iff_of_false (fun h => ha (subS e x h)) (fun h => ha (hs h))

theorem putS (x : Bits n) (i : Fin n) : supp e (putB x i) = insert (e i) (supp e x) := by
  unfold supp
  rw [← Finset.image_insert]
  congr 1
  ext k
  by_cases hk : k = i <;> simp [putB, hk]

theorem sameS (J : Finset (Fin n)) (x y : Bits n) :
    sameB J x y ↔ supp e y \ J.image e = supp e x \ J.image e := by
  have him (i : Fin n) : e i ∈ J.image e ↔ i ∈ J := by
    simp [e.injective.eq_iff]
  constructor
  · intro h
    ext a
    rw [Finset.mem_sdiff, Finset.mem_sdiff]
    by_cases ha : a ∈ ground e
    · unfold ground at ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      rw [memS, memS, him]
      by_cases hi : i ∈ J
      · simp [hi]
      · rw [h i hi]
    · exact iff_of_false (fun hy => ha (subS e y hy.1)) (fun hx => ha (subS e x hx.1))
  · intro h i hi
    have he : e i ∈ supp e x \ J.image e ↔ e i ∈ supp e y \ J.image e := by rw [h]
    rw [Bool.eq_iff_iff]
    simpa only [Finset.mem_sdiff, memS, him, hi, not_false_eq_true, and_true] using he

theorem lowerS (x y : Bits n) :
    lowerB x y ↔ toColex (supp e x) < toColex (supp e y) := by
  unfold supp
  rw [Finset.Colex.toColex_image_lt_toColex_image e.strictMono,
    Finset.Colex.lt_iff_exists_filter_lt]
  simp only [mem_sdiff, filter_inj, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨j, hx, hy, heq⟩
    refine ⟨j, ⟨hy, by simp [hx]⟩, ?_⟩
    intro k hk
    rw [heq k hk]
  · rintro ⟨j, ⟨hy, hx⟩, heq⟩
    refine ⟨j, by simpa using hx, hy, ?_⟩
    intro k hk
    rw [Bool.eq_iff_iff]
    exact heq hk

theorem initS (A : Fam) (hA : A ⊆ (ground e).powerset) :
    initialB (liftFam e A) ↔ A = ∅ ∨ segment (ground e) A := by
  have cmp (x y : Bits n) :
      toColex (supp e x) ≤ toColex (supp e y) ↔ lowerB x y ∨ x = y := by
    rw [le_iff_lt_or_eq, toColex_inj, (injS e).eq_iff, lowerS e]
  constructor
  · rintro (hempty | ⟨y, hy⟩)
    · left
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨x, rfl⟩ := surS e s (mem_powerset.mp (hA hs))
      have hx : x ∈ liftFam e A := hs
      rw [hempty] at hx
      exact hx
    · right
      refine ⟨supp e y, subS e y, ?_⟩
      intro s
      by_cases hs : s ⊆ ground e
      · obtain ⟨x, rfl⟩ := surS e s hs
        rw [and_iff_right hs, cmp]
        change x ∈ liftFam e A ↔ x ∈ {z | lowerB z y ∨ z = y}
        rw [hy]
      · exact ⟨fun h => (hs (mem_powerset.mp (hA h))).elim, fun h => (hs h.1).elim⟩
  · rintro (rfl | ⟨s, hs, hseg⟩)
    · left
      ext x
      simp [liftFam]
    · obtain ⟨y, rfl⟩ := surS e s hs
      right
      refine ⟨y, ?_⟩
      apply Set.ext
      intro x
      change supp e x ∈ A ↔ lowerB x y ∨ x = y
      rw [hseg, and_iff_right (subS e x), cmp]

theorem downS (A : Fam) (hA : A ⊆ (ground e).powerset) :
    downB (liftFam e A) ↔ down A := by
  constructor
  · intro h s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro hs t ht
      by_cases he : t = s
      · exact he.symm ▸ hs
      obtain ⟨a, ha, hta⟩ := Finset.ssubset_iff_exists_subset_erase.mp
        (Finset.ssubset_iff_subset_ne.mpr ⟨ht, he⟩)
      refine ih (s.erase a) (Finset.erase_ssubset ha) ?_ t hta
      have hsG := Finset.mem_powerset.mp (hA hs)
      have haG := hsG ha
      unfold ground at haG
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp haG
      obtain ⟨x, hx⟩ := surS e (s.erase (e i)) ((Finset.erase_subset _ _).trans hsG)
      rw [← hx]
      change x ∈ liftFam e A
      apply h i x
      · rw [← Bool.not_eq_true, ← memS, hx]
        exact Finset.notMem_erase _ _
      · change supp e (putB x i) ∈ A
        rwa [putS, hx, Finset.insert_erase ha]
  · intro h i x _ hx
    change supp e (putB x i) ∈ A at hx
    rw [putS] at hx
    change supp e x ∈ A
    exact h _ hx _ (Finset.subset_insert _ _)

theorem shiftS (A : Fam) (hA : A ⊆ (ground e).powerset) :
    shiftB (liftFam e A) ↔ stable (ground e) A := by
  constructor
  · intro h s hs b hb a ha hab hna
    have hsG := Finset.mem_powerset.mp (hA hs)
    have hbG := hsG hb
    unfold ground at hbG ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hbG
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x, hx⟩ := surS e (s.erase (e j)) ((Finset.erase_subset _ _).trans hsG)
    have hi : x i = false := by
      rw [← Bool.not_eq_true, ← memS, hx]
      exact fun hm => hna (Finset.mem_erase.mp hm).2
    have hj : x j = false := by
      rw [← Bool.not_eq_true, ← memS, hx]
      exact Finset.notMem_erase _ _
    rw [← hx, ← putS]
    change putB x i ∈ liftFam e A
    apply h i j x (e.lt_iff_lt.mp hab) hi hj
    change supp e (putB x j) ∈ A
    rwa [putS, hx, Finset.insert_erase hb]
  · intro h i j x hij hi hj hx
    change supp e (putB x j) ∈ A at hx
    rw [putS] at hx
    have hlt : e i < e j := e.lt_iff_lt.mpr hij
    have hi' : e i ∉ insert (e j) (supp e x) := by
      simp [Finset.mem_insert, hlt.ne, memS, hi]
    have hj' : e j ∉ supp e x := by simp [memS, hj]
    have hiG : e i ∈ ground e := by
      unfold ground
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hs := h _ hx _ (Finset.mem_insert_self _ _) _ hiG hlt hi'
    change supp e (putB x i) ∈ A
    rw [putS]
    rwa [Finset.erase_insert hj'] at hs


theorem packS (A : Fam) (hA : A ⊆ (ground e).powerset) (r : ℕ) :
    packedB (liftFam e A) r ↔ packed (ground e) A r := by
  have count (S : Set (Bits n)) (T : Fam) (hT : T ⊆ (ground e).powerset)
      (h : ∀ y, y ∈ S ↔ supp e y ∈ T) : S.ncard = T.card := by
    have him : supp e '' S = (T : Set Word) := by
      apply Set.ext
      intro t
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (h y).mp hy
      · intro ht
        obtain ⟨y, rfl⟩ := surS e t (mem_powerset.mp (hT ht))
        exact ⟨y, (h y).mpr ht, rfl⟩
    rw [← Set.ncard_image_of_injective S (injS e), him, Set.ncard_coe_finset]
  have mem (J : Finset (Fin n)) (x : Bits n) :
      x ∈ compressB (liftFam e A) J ↔
        supp e x ∈ Audit.A10339.comp (ground e) (J.image e) A := by
    have hx : supp e x ∈ (ground e).powerset := mem_powerset.mpr (subS e x)
    have hb := count {y | sameB J x y ∧ lowerB y x}
      (before (J.image e) (ground e).powerset (supp e x))
      (fun _ ht => (mem_filter.mp (mem_filter.mp ht).1).1) (by
        intro y
        simp only [Set.mem_ofPred_eq, before, fiber, mem_filter, mem_powerset,
          subS e y, true_and, sameS e J x y, lowerS e y x])
    have hf := count {y | sameB J x y ∧ y ∈ liftFam e A}
      (fiber (J.image e) A (supp e x))
      (fun _ ht => hA (mem_filter.mp ht).1) (by
        intro y
        simp only [liftFam, Set.mem_ofPred_eq, fiber, mem_filter, sameS e J x y]
        exact and_comm)
    simp only [compressB, Set.mem_ofPred_eq, hb, hf, Audit.A10339.comp, mem_filter, hx,
      true_and]
  constructor
  · intro h K hK hr
    unfold ground at hK
    obtain ⟨J, _, rfl⟩ := Finset.subset_image_iff.mp hK
    rw [card_image_of_injective J e.injective] at hr
    apply Finset.ext
    intro t
    by_cases ht : t ∈ (ground e).powerset
    · obtain ⟨x, rfl⟩ := surS e t (mem_powerset.mp ht)
      exact (mem J x).symm.trans (Set.ext_iff.mp (h J hr) x)
    · exact iff_of_false (fun hc => ht (mem_filter.mp hc).1) (fun ha => ht (hA ha))
  · intro h J hr
    have hJ : J.image e ⊆ ground e :=
      Finset.image_subset_image (f := e) (Finset.subset_univ J)
    have hsize : (J.image e).card ≤ r := by
      rw [card_image_of_injective J e.injective]
      exact hr
    apply Set.ext
    intro x
    exact (mem J x).trans (Finset.ext_iff.mp (h (J.image e) hJ hsize) (supp e x))

def newAt (A : Set (Bits n)) :=
  packedB A 0 ∧ (packedB A 1 ↔ downB A) ∧
  (packedB A 2 ↔ downB A ∧ shiftB A) ∧ (packedB A n ↔ initialB A)
def oldAt (I : Word) (A : Fam) :=
  packed I A 0 ∧ (packed I A 1 ↔ down A) ∧ (packed I A 2 ↔ smd I A) ∧
  ((A.Nonempty ∧ packed I A I.card) ↔ segment I A) ∧
  (packed I A I.card ↔ A=∅ ∨ segment I A)

theorem transferS (A : Fam) (hA : A ⊆ (ground e).powerset) :
    newAt (liftFam e A) ↔ oldAt (ground e) A := by
  have hc : (ground e).card = n := by
    rw [ground, card_image_of_injective _ e.injective, card_univ, Fintype.card_fin]
  unfold newAt oldAt smd
  rw [packS e A hA 0, packS e A hA 1, packS e A hA 2, packS e A hA n,
    downS e A hA, shiftS e A hA, initS e A hA, hc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro ht
    refine ⟨⟨?_, ?_⟩, ht⟩
    · rintro ⟨hne, hp⟩
      exact (ht.mp hp).resolve_left hne.ne_empty
    · intro hs
      refine ⟨?_, ht.mpr (.inr hs)⟩
      obtain ⟨y, hy, hy'⟩ := hs
      exact ⟨y, (hy' y).mpr ⟨hy, le_rfl⟩⟩
  · exact fun h => h.2

theorem solution : Audit.A10339.claim_1 ↔ Audit.A10339s1.claim_1 := by
  change (∀ I : Word, ∀ A ⊆ I.powerset, oldAt I A) ↔
    (∀ (n : ℕ) (A : Set (Bits n)), newAt A)
  constructor
  · intro h k S
    let f : Fin k ↪o ℕ := (range k).orderEmbOfFin (card_range k)
    let A := (ground f).powerset.filter fun s => ∃ x ∈ S, supp f x = s
    have ha : A ⊆ (ground f).powerset := filter_subset _ _
    have he : liftFam f A = S := by
      ext y
      change supp f y ∈ A ↔ _
      unfold A
      rw [mem_filter]
      constructor
      · rintro ⟨_, x, hx, heq⟩
        exact injS f heq ▸ hx
      · exact fun hy => ⟨mem_powerset.mpr (subS f y), y, hy, rfl⟩
    rw [← he]
    exact (transferS f A ha).mpr (h _ _ ha)
  · intro h I A ha
    let f := I.orderEmbOfFin (k := I.card) rfl
    have he : ground f = I := I.image_orderEmbOfFin_univ rfl
    have ha' : A ⊆ (ground f).powerset := by rw [he]; exact ha
    rw [← he]
    exact (transferS f A ha').mp (h _ _)

end Sub.S10547
