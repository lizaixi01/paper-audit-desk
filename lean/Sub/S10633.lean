import Audit.A10339
import Audit.A10339s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10633

open Finset Audit.A10339
open scoped Classical symmDiff

abbrev V (n : ℕ) := Fin n → ZMod 2
variable {n : ℕ}

def enc (x : V n) : Word := (univ.filter fun i => x i = 1).image Fin.val

def unitV (i : Fin n) : V n := fun j => if j = i then 1 else 0

theorem memE (x : V n) (i : Fin n) : i.val ∈ enc x ↔ x i = 1 := by
  constructor
  · intro h
    obtain ⟨j, hj, hji⟩ := mem_image.mp h
    have e : j = i := Fin.ext hji
    subst j
    exact (mem_filter.mp hj).2
  · intro h
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

theorem subE (x : V n) : enc x ⊆ range n := by
  intro k hk
  obtain ⟨i, _, rfl⟩ := mem_image.mp hk
  exact mem_range.mpr i.isLt

theorem injE : Function.Injective (@enc n) := by
  intro x y h
  funext i
  have bit : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b := by decide
  apply bit
  rw [← memE x i, ← memE y i, h]

theorem surE (s : Word) (hs : s ⊆ range n) : ∃ x : V n, enc x = s := by
  let x : V n := fun i => if i.val ∈ s then 1 else 0
  refine ⟨x, Finset.ext fun k => ?_⟩
  constructor
  · intro hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    by_contra h
    have he : x i = 1 := (mem_filter.mp hi).2
    simp [x, h] at he
  · intro hk
    apply (memE x ⟨k, mem_range.mp (hs hk)⟩).mpr
    simp [x, hk]

theorem memImg (A : Finset (V n)) (x : V n) : enc x ∈ A.image enc ↔ x ∈ A := by
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := mem_image.mp h
    exact injE e ▸ hy
  · exact fun h => mem_image.mpr ⟨x, h, rfl⟩

theorem famE (B : Fam) (h : B ⊆ (range n).powerset) :
    ∃ A : Finset (V n), A.image enc = B := by
  refine ⟨univ.filter (fun x : V n => enc x ∈ B), Finset.ext fun s => ?_⟩
  constructor
  · intro hs
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp hx).2
  · intro hs
    obtain ⟨x, rfl⟩ := surE s (mem_powerset.mp (h hs))
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hs⟩, rfl⟩

theorem encAddCardE (x y : V n) : enc (x + y) = enc x ∆ enc y := by
  have bits : ∀ a b : ZMod 2, a + b = 1 ↔ (a = 1 ∧ b ≠ 1) ∨ (b = 1 ∧ a ≠ 1) := by
    decide
  apply Finset.ext
  intro j
  rw [Finset.mem_symmDiff]
  by_cases hj : j < n
  · let i : Fin n := ⟨j, hj⟩
    change i.val ∈ enc (x + y) ↔
      (i.val ∈ enc x ∧ i.val ∉ enc y) ∨ (i.val ∈ enc y ∧ i.val ∉ enc x)
    simp only [memE, Pi.add_apply, bits]
  · have out : ∀ z : V n, j ∉ enc z := fun z hz => hj (mem_range.mp (subE z hz))
    simp [out]

theorem plusE (A : Finset (V n)) :
    plus (A.image enc) (A.image enc) = ((A.product A).image fun p => p.1 + p.2).image enc := by
  apply Finset.ext
  intro z
  unfold plus
  constructor
  · intro hz
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hz
    have h : a ∈ A.image enc ∧ b ∈ A.image enc := mem_product.mp hab
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h.1
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h.2
    exact mem_image.mpr ⟨x + y, mem_image.mpr
      ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩, encAddCardE x y⟩
  · intro hz
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hu
    have h : x ∈ A ∧ y ∈ A := mem_product.mp hxy
    exact mem_image.mpr ⟨(enc x, enc y),
      mem_product.mpr ⟨(memImg A x).mpr h.1, (memImg A y).mpr h.2⟩,
      (encAddCardE x y).symm⟩

theorem boxE (A : Finset (V n)) (m : ℕ) :
    (A.image enc) ∩ (range m).powerset =
      (A.filter fun x => ∀ i : Fin n, m ≤ i.val → x i = 0).image enc := by
  apply Finset.ext
  intro z
  constructor
  · intro hz
    obtain ⟨ha, hb⟩ := mem_inter.mp hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    refine mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, ?_⟩, rfl⟩
    intro i hi
    have bit : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
    exact bit _ fun h => (not_lt_of_ge hi) (mem_range.mp
      (mem_powerset.mp hb ((memE x i).mpr h)))
  · intro hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨ha, hb⟩ := mem_filter.mp hx
    refine mem_inter.mpr ⟨(memImg A x).mpr ha, mem_powerset.mpr ?_⟩
    intro j hj
    let i : Fin n := ⟨j, mem_range.mp (subE x hj)⟩
    apply mem_range.mpr
    exact lt_of_not_ge fun h => zero_ne_one ((hb i h).symm.trans ((memE x i).mp hj))

def smdV (A : Finset (V n)) : Prop :=
  (∀ (i : Fin n) (x : V n), x i = 0 → x + unitV i ∈ A → x ∈ A) ∧
  (∀ (i j : Fin n) (x : V n),
    i < j → x i = 0 → x j = 0 → x + unitV j ∈ A → x + unitV i ∈ A)

theorem smdE (A : Finset (V n)) : smd (range n) (A.image enc) ↔ smdV A := by
  have missing (x : V n) (i : Fin n) (h : i.val ∉ enc x) : x i = 0 := by
    have binary : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by
      have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      exact fun z hne => (hz z).resolve_right hne
    exact binary (x i) (fun e => h ((memE x i).mpr e))
  have put (x : V n) (i : Fin n) (hi : x i = 0) :
      enc (x + unitV i) = insert i.val (enc x) := by
    ext k
    by_cases hk : k = i.val
    · subst k
      rw [memE, Pi.add_apply]
      simp [unitV, hi]
    rw [mem_insert, or_iff_right hk]
    by_cases hkn : k < n
    · let j : Fin n := ⟨k, hkn⟩
      have hji : j ≠ i := fun e => hk (congrArg Fin.val e)
      change j.val ∈ enc (x + unitV i) ↔ j.val ∈ enc x
      rw [memE, memE, Pi.add_apply]
      simp [unitV, hji]
    · exact iff_of_false (fun h => hkn (mem_range.mp (subE (x + unitV i) h)))
        (fun h => hkn (mem_range.mp (subE x h)))
  constructor
  · rintro ⟨hd, hs⟩
    constructor
    · intro i x hi hx
      have hm := (memImg A _).mpr hx
      rw [put x i hi] at hm
      exact (memImg A x).mp (hd _ hm _ (subset_insert _ _))
    · intro i j x hij hi hj hx
      have hm := (memImg A _).mpr hx
      rw [put x j hj] at hm
      have hlt : i.val < j.val := hij
      have hni : i.val ∉ insert j.val (enc x) := by
        rw [mem_insert, or_iff_right hlt.ne, memE, hi]
        exact zero_ne_one
      have hnj : j.val ∉ enc x := by rw [memE, hj]; exact zero_ne_one
      have he := hs _ hm _ (mem_insert_self _ _) _ (mem_range.mpr i.isLt) hlt hni
      rw [erase_insert hnj] at he
      rw [← memImg A (x + unitV i), put x i hi]
      exact he
  · rintro ⟨hd, hs⟩
    have removeBit (s : Word) (hs' : s ∈ A.image enc) (b : ℕ) (hb : b ∈ s) :
        ∃ (j : Fin n) (x : V n), j.val = b ∧ enc x = s.erase b ∧
          x j = 0 ∧ x + unitV j ∈ A := by
      have hsub : s ⊆ range n := by
        obtain ⟨y, _, rfl⟩ := mem_image.mp hs'
        exact subE y
      let j : Fin n := ⟨b, mem_range.mp (hsub hb)⟩
      obtain ⟨x, hx⟩ := surE (s.erase b) ((erase_subset _ _).trans hsub)
      have hj : x j = 0 := missing x j (by rw [hx]; exact notMem_erase _ _)
      refine ⟨j, x, rfl, hx, hj, (memImg A _).mp ?_⟩
      rw [put x j hj, hx, show j.val = b from rfl, insert_erase hb]
      exact hs'
    constructor
    · intro s
      induction s using Finset.strongInductionOn with
      | _ s ih =>
        intro hmem t ht
        by_cases he : t = s
        · exact he.symm ▸ hmem
        obtain ⟨b, hb, htb⟩ := Finset.ssubset_iff_exists_subset_erase.mp
          (Finset.ssubset_iff_subset_ne.mpr ⟨ht, he⟩)
        obtain ⟨j, x, _, hx, hj, hm⟩ := removeBit s hmem b hb
        refine ih (s.erase b) (erase_ssubset hb) ?_ t htb
        rw [← hx, memImg]
        exact hd j x hj hm
    · intro s hmem b hb a ha hab hna
      obtain ⟨j, x, hval, hx, hj, hm⟩ := removeBit s hmem b hb
      let i : Fin n := ⟨a, mem_range.mp ha⟩
      have hij : i < j := by
        change a < j.val
        rwa [hval]
      have hi : x i = 0 := by
        apply missing
        rw [hx]
        exact fun h => hna (mem_erase.mp h).2
      have he := (memImg A _).mpr (hs i j x hij hi hj hm)
      rw [put x i hi, hx] at he
      exact he

noncomputable def sigmaV (A : Finset (V n)) : ℝ :=
  ((((A.product A).image fun p => p.1 + p.2).card : ℝ) / A.card)

theorem cardE (A : Finset (V n)) : (A.image enc).card = A.card :=
  card_image_of_injective A injE

theorem sigmaE (A : Finset (V n)) : doubling (A.image enc) = sigmaV A := by
  rw [doubling, plusE, cardE, cardE]
  rfl

theorem positiveKE (A : Finset (V n)) (h : A.Nonempty) (K : ℝ) (hk : sigmaV A ≤ K) :
    0 < K := by
  apply lt_of_lt_of_le _ hk
  have ha : 0 < A.card := card_pos.mpr h
  obtain ⟨x,hx⟩ := h
  have hb : 0 < ((A.product A).image fun p => p.1 + p.2).card :=
    card_pos.mpr ⟨x+x, mem_image.mpr ⟨(x,x), mem_product.mpr ⟨hx,hx⟩, rfl⟩⟩
  exact div_pos (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr ha)

theorem scaleE (c K a b : ℝ) (hk : 0 < K) :
    c * a ≤ K^29 * b ↔ b ≥ c * K ^ (-29 : ℤ) * a := by
  have h : K ^ (-29 : ℤ) = (K ^ (29 : ℕ))⁻¹ := by
    rw [zpow_neg, show (29 : ℤ) = ((29 : ℕ) : ℤ) by rfl, zpow_natCast]
  rw [h, mul_comm (K ^ (29 : ℕ)) b, ← div_le_iff₀ (pow_pos hk 29), div_eq_mul_inv,
    mul_right_comm c a]

theorem solution : Audit.A10339.claim_3 ↔ Audit.A10339s3.claim_1 := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,?_⟩
    intro n A K ha
    dsimp only
    intro hd hk
    have sub : A.image enc ⊆ (range n).powerset := by
      intro s hs
      obtain ⟨x,_,rfl⟩ := mem_image.mp hs
      exact mem_powerset.mpr (subE x)
    have y := h K n _ sub (ha.image enc) ((smdE A).mpr hd) ((sigmaE A).trans_le hk)
    rw [boxE, cardE, cardE] at y
    exact (scaleE _ _ _ _ (positiveKE A ha K hk)).mp y
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,?_⟩
    intro K n B sub hb hd hk
    obtain ⟨A,rfl⟩ := famE B sub
    have ha := image_nonempty.mp hb
    rw [sigmaE] at hk
    rw [boxE, cardE, cardE]
    exact (scaleE _ _ _ _ (positiveKE A ha K hk)).mpr
      (h n A K ha ((smdE A).mp hd) hk)

end Sub.S10633
