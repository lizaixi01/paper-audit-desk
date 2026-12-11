import Mathlib
import Audit.A1633
import Audit.A1985

set_option autoImplicit false

namespace Sub.S2022

open Classical

theorem chi_transfer {L : Type} {K : Type} [Field L] [Field K] [Fintype L] [Fintype K] (e : L ≃+* K) (x : L) :
    Audit.A1633.quadChar x = Audit.A1633.quadChar (e x) := by
  by_cases hx : x = 0
  · subst x
    simp [Audit.A1633.quadChar]
  · have he : e x ≠ 0 := by simpa using hx
    simp only [Audit.A1633.quadChar, if_neg hx, if_neg he]
    congr 1
    simp only [IsSquare]
    apply propext
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨e r, by simp⟩
    · rintro ⟨r, hr⟩
      exact ⟨e.symm r, by simpa using congrArg e.symm hr⟩

theorem u10_transfer {L : Type} {K : Type} [Field L] [Field K] [Fintype L] [Fintype K] (e : L ≃+* K) (x : L) :
    x ∈ Audit.A1633.setU10 L ↔ e x ∈ Audit.A1633.setU10 K := by
  simp only [Audit.A1633.setU10, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [chi_transfer e (x + 1), chi_transfer e (x - 1), chi_transfer e (5 * x + 3)]
  simp only [map_add, map_sub, map_mul, map_ofNat, map_one]

theorem u11_transfer {L : Type} {K : Type} [Field L] [Field K] [Fintype L] [Fintype K] (e : L ≃+* K) (x : L) :
    x ∈ Audit.A1633.setU11 L ↔ e x ∈ Audit.A1633.setU11 K := by
  simp only [Audit.A1633.setU11, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [chi_transfer e (x + 1), chi_transfer e (x - 1), chi_transfer e (5 * x - 3)]
  simp only [map_add, map_sub, map_mul, map_ofNat, map_one]

theorem membership_transfer {L : Type} {K : Type} [Field L] [Field K] [Fintype L] [Fintype K] (e : L ≃+* K) (x : L) :
    x ∈ Audit.A1633.setU10 L ∪ Audit.A1633.setU11 L ↔
      e x ∈ Audit.A1633.setU10 K ∪ Audit.A1633.setU11 K := by
  simpa only [Finset.mem_union] using or_congr (u10_transfer e x) (u11_transfer e x)

theorem nh_map {L : Type} {K : Type} [Field L] [Field K] [Fintype L] [Fintype K]
    (e : L ≃+* K) (hcard : Fintype.card L = Fintype.card K) (u x : L) :
    Audit.A1633.genNessHelleseth u x =
      e.symm (Audit.A1633.genNessHelleseth (e u) (e x)) := by
  simp only [Audit.A1633.genNessHelleseth, hcard, map_add, map_mul, map_pow]
  simp

theorem diffCount_transfer {L : Type} {K : Type} [Field L] [Field K] [Fintype L] [Fintype K]
    (e : L ≃+* K) (hcard : Fintype.card L = Fintype.card K) (F : L → L) (G : K → K) (u : L)
    (hF : ∀ x, F x = e.symm (G (e x))) (a b : L) :
    Audit.A1633.diffCount F a b = Audit.A1633.diffCount G (e a) (e b) := by
  unfold Audit.A1633.diffCount
  apply Finset.card_bij (fun x _ => e x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    calc
      G (e x + e a) - G (e x) = G (e (x + a)) - G (e x) := by rw [map_add]
      _ = e (F (x + a)) - e (F x) := by simp only [hF, e.apply_symm_apply]
      _ = e (F (x + a) - F x) := (map_sub e _ _).symm
      _ = e b := congrArg e hx
  · intro x hx y hy hxy
    exact e.injective hxy
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨e.symm y, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    calc
      F (e.symm y + a) - F (e.symm y) = F (e.symm (y + e a)) - F (e.symm y) := by
        rw [map_add, e.symm_apply_apply]
      _ = e.symm (G (y + e a)) - e.symm (G y) := by
        simp only [hF, e.apply_symm_apply]
      _ = e.symm (G (y + e a) - G y) := (map_sub e.symm _ _).symm
      _ = b := by rw [hy, e.symm_apply_apply]

theorem filter_card_transfer {L : Type} {K : Type} [Field L] [Field K] [Fintype L] [Fintype K]
    (e : L ≃+* K) (P : L → Prop) (Q : K → Prop) (h : ∀ x, P x ↔ Q (e x)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  apply Finset.card_bij (fun x _ => e x)
  · intro x hx
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      (h x).mp (Finset.mem_filter.mp hx).2
  · intro x hx y hy hxy
    exact e.injective hxy
  · intro y hy
    have hy' : Q y := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hy
    exact ⟨e.symm y, by simpa using (h (e.symm y)).mpr (by simpa using hy'), by simp⟩

theorem t1_transfer {L : Type} {K : Type} [Field L] [Field K] [Fintype L] [Fintype K]
    (e : L ≃+* K) (u : L) :
    Audit.A1633.countT1 u = Audit.A1633.countT1 (e u) := by
  unfold Audit.A1633.countT1
  change Finset.card (Finset.univ.filter _) = Finset.card (Finset.univ.filter _)
  convert filter_card_transfer e
    (fun z : L => z ≠ 0 ∧ Audit.A1633.quadChar ((u + 1) * z) = -1 ∧
      Audit.A1633.quadChar (z ^ 2 - 4 * (u + 1) * z) = 1 ∧
      Audit.A1633.quadChar (z ^ 2 - 4 * z + 4 * u ^ 2) = 1)
    (fun z : K => z ≠ 0 ∧ Audit.A1633.quadChar ((e u + 1) * z) = -1 ∧
      Audit.A1633.quadChar (z ^ 2 - 4 * (e u + 1) * z) = 1 ∧
      Audit.A1633.quadChar (z ^ 2 - 4 * z + 4 * (e u) ^ 2) = 1) (by
    intro z
    have h1 : Audit.A1633.quadChar ((u + 1) * z) =
        Audit.A1633.quadChar ((e u + 1) * e z) := by
      simpa only [map_add, map_one, map_mul] using chi_transfer e ((u + 1) * z)
    have h2 : Audit.A1633.quadChar (z ^ 2 - 4 * (u + 1) * z) =
        Audit.A1633.quadChar (e z ^ 2 - 4 * (e u + 1) * e z) := by
      rw [chi_transfer e (z ^ 2 - 4 * (u + 1) * z)]
      congr 1
      simp only [map_sub e, map_mul e, map_pow e, map_add e, map_one e, map_ofNat e]
    have h3 : Audit.A1633.quadChar (z ^ 2 - 4 * z + 4 * u ^ 2) =
        Audit.A1633.quadChar (e z ^ 2 - 4 * e z + 4 * e u ^ 2) := by
      rw [chi_transfer e (z ^ 2 - 4 * z + 4 * u ^ 2)]
      congr 1
      simp only [map_sub e, map_add e, map_mul e, map_pow e, map_ofNat e]
    simp only [e.map_ne_zero_iff, h1, h2, h3])

theorem t2_transfer {L : Type} {K : Type} [Field L] [Field K] [Fintype L] [Fintype K]
    (e : L ≃+* K) (u : L) :
    Audit.A1633.countT2 u = Audit.A1633.countT2 (e u) := by
  unfold Audit.A1633.countT2
  change Finset.card (Finset.univ.filter _) = Finset.card (Finset.univ.filter _)
  convert filter_card_transfer e
    (fun z : L => z ≠ 0 ∧ Audit.A1633.quadChar ((u + 1) * z) = 1 ∧
      Audit.A1633.quadChar (z ^ 2 + 4 * (u - 1) * z) = 1 ∧
      Audit.A1633.quadChar (z ^ 2 - 4 * z + 4 * u ^ 2) = 1)
    (fun z : K => z ≠ 0 ∧ Audit.A1633.quadChar ((e u + 1) * z) = 1 ∧
      Audit.A1633.quadChar (z ^ 2 + 4 * (e u - 1) * z) = 1 ∧
      Audit.A1633.quadChar (z ^ 2 - 4 * z + 4 * (e u) ^ 2) = 1) (by
    intro z
    have h1 : Audit.A1633.quadChar ((u + 1) * z) =
        Audit.A1633.quadChar ((e u + 1) * e z) := by
      simpa only [map_add, map_one, map_mul] using chi_transfer e ((u + 1) * z)
    have h2 : Audit.A1633.quadChar (z ^ 2 + 4 * (u - 1) * z) =
        Audit.A1633.quadChar (e z ^ 2 + 4 * (e u - 1) * e z) := by
      rw [chi_transfer e (z ^ 2 + 4 * (u - 1) * z)]
      congr 1
      simp only [map_add e, map_sub e, map_mul e, map_pow e, map_one e, map_ofNat e]
    have h3 : Audit.A1633.quadChar (z ^ 2 - 4 * z + 4 * u ^ 2) =
        Audit.A1633.quadChar (e z ^ 2 - 4 * e z + 4 * e u ^ 2) := by
      rw [chi_transfer e (z ^ 2 - 4 * z + 4 * u ^ 2)]
      congr 1
      simp only [map_sub e, map_add e, map_mul e, map_pow e, map_ofNat e]
    simp only [e.map_ne_zero_iff, h1, h2, h3])

theorem totalT_transfer {L : Type} {K : Type} [Field L] [Field K] [Fintype L] [Fintype K]
    (e : L ≃+* K) (u : L) :
    Audit.A1633.countT u = Audit.A1633.countT (e u) := by
  simp only [Audit.A1633.countT]
  rw [t1_transfer e u, t2_transfer e u]

theorem differentialValue_eq {K : Type} [Field K] [Fintype K] (F : K → K) (a b : K) :
    Audit.A1985.differentialValue F a b = Audit.A1633.diffCount F a b := by
  simp [Audit.A1985.differentialValue, Audit.A1985.derivative, Audit.A1633.diffCount,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem differentialOmega_eq {K : Type} [Field K] [Fintype K] (F : K → K) (i : ℕ) :
    Audit.A1985.differentialOmega F i = Audit.A1633.diffSpecCount F i := by
  simp only [Audit.A1985.differentialOmega, Audit.A1633.diffSpecCount,
    Nat.card_eq_fintype_card, Fintype.card_subtype, differentialValue_eq]
  change Finset.card (Finset.univ.filter (fun x : {a : K // a ≠ 0} × K =>
    Audit.A1633.diffCount F x.1.val x.2 = i)) =
    Finset.card (((Finset.univ.filter (fun a : K => a ≠ 0)) ×ˢ Finset.univ).filter
      (fun p : K × K => Audit.A1633.diffCount F p.1 p.2 = i))
  apply Finset.card_bij (fun p _ => (p.1.val, p.2))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨⟨p.1.property, trivial⟩, hp⟩
  · intro p hp q hq hpq
    cases p with
    | mk a b =>
      cases q with
      | mk c d =>
        simp only [Prod.mk.injEq] at hpq
        have hac : a = c := Subtype.ext hpq.1
        subst c
        cases hpq.2
        rfl
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hne, hcount⟩
    exact ⟨(⟨p.1, hne.1⟩, p.2), by simpa using hcount, rfl⟩

theorem differentialUniformity_eq {K : Type} [Field K] [Fintype K] (F : K → K) :
    Audit.A1985.differentialUniformity F = Audit.A1633.diffUniformity F := by
  unfold Audit.A1985.differentialUniformity Audit.A1633.diffUniformity
  simp only [differentialValue_eq]
  have hs : (Finset.univ.filter (fun a : K => a ≠ 0)) ×ˢ (Finset.univ : Finset K) =
      Finset.univ.image (fun p : {a : K // a ≠ 0} × K => (p.1.val, p.2)) := by
    ext p
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨(⟨p.1, ha⟩, p.2), rfl⟩
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨a.property, trivial⟩
  rw [hs, Finset.sup_image]
  rfl

theorem diffUniformity_transfer {L : Type} {K : Type} [Field L] [Field K] [Fintype L] [Fintype K]
    (e : L ≃+* K) (hcard : Fintype.card L = Fintype.card K) (F : L → L) (G : K → K) (u : L)
    (hF : ∀ x, F x = e.symm (G (e x))) :
    Audit.A1633.diffUniformity F = Audit.A1633.diffUniformity G := by
  unfold Audit.A1633.diffUniformity
  apply le_antisymm
  · apply Finset.sup_le
    intro p hp
    have hp0 : p.1 ≠ 0 := by
      have hp' := hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp'
      exact hp'.1
    have hq : (e p.1, e p.2) ∈
        (Finset.univ.filter (fun a : K => a ≠ 0)) ×ˢ (Finset.univ : Finset K) := by
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨e.map_ne_zero_iff.mpr hp0, trivial⟩
    have hle := Finset.le_sup (f := fun p : K × K => Audit.A1633.diffCount G p.1 p.2) hq
    simpa only [diffCount_transfer e hcard F G u hF] using hle
  · apply Finset.sup_le
    intro p hp
    have hp0 : p.1 ≠ 0 := by
      have hp' := hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp'
      exact hp'.1
    have hq : (e.symm p.1, e.symm p.2) ∈
        (Finset.univ.filter (fun a : L => a ≠ 0)) ×ˢ (Finset.univ : Finset L) := by
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by simpa using hp0, trivial⟩
    have hle := Finset.le_sup (f := fun p : L × L => Audit.A1633.diffCount F p.1 p.2) hq
    simpa only [diffCount_transfer e hcard F G u hF, e.symm_apply_apply,
      e.apply_symm_apply] using hle

theorem diffSpecCount_transfer {L : Type} {K : Type} [Field L] [Field K] [Fintype L] [Fintype K]
    (e : L ≃+* K) (hcard : Fintype.card L = Fintype.card K) (F : L → L) (G : K → K) (u : L)
    (hF : ∀ x, F x = e.symm (G (e x))) (i : ℕ) :
    Audit.A1633.diffSpecCount F i = Audit.A1633.diffSpecCount G i := by
  unfold Audit.A1633.diffSpecCount
  apply Finset.card_bij (fun p _ => (e p.1, e p.2))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨⟨e.map_ne_zero_iff.mpr hp.1.1, trivial⟩,
      by simpa only [diffCount_transfer e hcard F G u hF] using hp.2⟩
  · intro p hp q hq hpq
    exact Prod.ext (e.injective (congrArg Prod.fst hpq)) (e.injective (congrArg Prod.snd hpq))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    refine ⟨(e.symm p.1, e.symm p.2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨⟨by simpa using hp.1.1, trivial⟩,
        by simpa only [diffCount_transfer e hcard F G u hF, e.symm_apply_apply,
          e.apply_symm_apply] using hp.2⟩
    · simp

theorem totalT_eq (p n : ℕ) [Fact p.Prime] (u : GaloisField p n) :
    Audit.A1985.totalT p n u = Audit.A1633.countT u := by
  have hchi (x : GaloisField p n) :
      Audit.A1985.quadraticCharacter x = Audit.A1633.quadChar x := by
    simp only [Audit.A1985.quadraticCharacter, Audit.A1633.quadChar]
    split_ifs <;> rfl
  simp [Audit.A1985.totalT, Audit.A1985.t1, Audit.A1985.t2,
    Audit.A1633.countT, Audit.A1633.countT1, Audit.A1633.countT2,
    Nat.card_eq_fintype_card, Fintype.card_subtype, hchi]

theorem toGalois (K : Type) [Field K] [Fintype K] (p n : ℕ) [Fact p.Prime]
    (hp : p.Prime) (hn : 0 < n) (hcard : Fintype.card K = p ^ n)
    (hmod : p ^ n % 4 = 3) (hsize : 7 ≤ p ^ n)
    (h : ∀ u : K, u ∈ Audit.A1633.setU10 K ∪ Audit.A1633.setU11 K →
      Audit.A1633.diffUniformity (Audit.A1633.genNessHelleseth u) = 2 ∧
      (Audit.A1633.diffSpecCount (Audit.A1633.genNessHelleseth u) 0 : ℤ) =
        ((p ^ n : ℤ) - 1) * (Audit.A1633.countT u : ℤ) ∧
      (Audit.A1633.diffSpecCount (Audit.A1633.genNessHelleseth u) 1 : ℤ) =
        ((p ^ n : ℤ) - 1) * ((p ^ n : ℤ) - 2 * (Audit.A1633.countT u : ℤ)) ∧
      (Audit.A1633.diffSpecCount (Audit.A1633.genNessHelleseth u) 2 : ℤ) =
        ((p ^ n : ℤ) - 1) * (Audit.A1633.countT u : ℤ)) :
    ∀ u : GaloisField p n, Audit.A1985.u10 p n u ∨ Audit.A1985.u11 p n u →
      Audit.A1985.differentialUniformity (Audit.A1985.nessHelleseth p n u) = 2 ∧
      ∀ i : ℕ, i ≤ 2 →
        (Audit.A1985.differentialOmega (Audit.A1985.nessHelleseth p n u) i : ℤ) =
          match i with
          | 0 => ((p ^ n - 1 : ℕ) : ℤ) * (Audit.A1985.totalT p n u : ℤ)
          | 1 => ((p ^ n - 1 : ℕ) : ℤ) *
              ((p ^ n : ℤ) - 2 * (Audit.A1985.totalT p n u : ℤ))
          | 2 => ((p ^ n - 1 : ℕ) : ℤ) * (Audit.A1985.totalT p n u : ℤ)
          | _ => 0 := by
  let G := GaloisField p n
  letI : Fintype G := Fintype.ofFinite G
  have hcardG : Fintype.card G = p ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n (Nat.ne_of_gt hn)]
  have hcardKG : Fintype.card K = Fintype.card G := hcard.trans hcardG.symm
  let e : G ≃+* K := FiniteField.ringEquivOfCardEq (by rw [hcardG, hcard])
  intro u hu
  have hness : Audit.A1985.nessHelleseth p n u = Audit.A1633.genNessHelleseth u := by
    funext x
    change u * x ^ ((p ^ n - 1) / 2 - 1) + x ^ (p ^ n - 2) =
      u * x ^ ((Fintype.card G - 1) / 2 - 1) + x ^ (Fintype.card G - 2)
    rw [hcardG]
  have hchi (x : G) : Audit.A1985.quadraticCharacter x = Audit.A1633.quadChar x := by
    simp only [Audit.A1985.quadraticCharacter, Audit.A1633.quadChar]
    split_ifs <;> rfl
  have huK : e u ∈ Audit.A1633.setU10 K ∪ Audit.A1633.setU11 K := by
    rcases hu with hu | hu
    · apply Finset.mem_union.mpr
      left
      apply (u10_transfer e u).mp
      simpa only [Audit.A1985.u10, Audit.A1633.setU10, Finset.mem_filter,
        Finset.mem_univ, true_and, hchi] using hu
    · apply Finset.mem_union.mpr
      right
      apply (u11_transfer e u).mp
      simpa only [Audit.A1985.u11, Audit.A1633.setU11, Finset.mem_filter,
        Finset.mem_univ, true_and, hchi] using hu
  have hc := h (e u) huK
  have hF (x : K) : Audit.A1633.genNessHelleseth (K := K) (e u) x =
      e (Audit.A1633.genNessHelleseth (K := G) u (e.symm x)) :=
    by simpa only [e.symm_apply_apply, RingEquiv.symm_symm] using
      nh_map e.symm hcardKG (e u) x
  have hU := diffUniformity_transfer e.symm hcardKG
    (Audit.A1633.genNessHelleseth (e u)) (Audit.A1633.genNessHelleseth u) (e u) hF
  have hS (i : ℕ) := diffSpecCount_transfer e.symm hcardKG
    (Audit.A1633.genNessHelleseth (e u)) (Audit.A1633.genNessHelleseth u) (e u) hF i
  have hT : Audit.A1633.countT (e u) = Audit.A1633.countT u :=
    (totalT_transfer e u).symm
  rw [hT] at hc
  rw [hness]
  change Audit.A1985.differentialUniformity (Audit.A1633.genNessHelleseth u) = 2 ∧ _
  refine ⟨?_, ?_⟩
  · rw [differentialUniformity_eq]
    exact hU.symm.trans hc.1
  · intro i hi
    rw [differentialOmega_eq, ← hS, totalT_eq]
    have hcast : ((p ^ n - 1 : ℕ) : ℤ) = (p ^ n : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p ^ n)]
      rfl
    interval_cases i
    · simpa only [hcast] using hc.2.1
    · simpa only [hcast] using hc.2.2.1
    · simpa only [hcast] using hc.2.2.2

theorem u10_iff (p n : ℕ) [Fact p.Prime] (u : GaloisField p n) :
    Audit.A1985.u10 p n u ↔ u ∈ Audit.A1633.setU10 (GaloisField p n) := by
  have hchi (x : GaloisField p n) :
      Audit.A1985.quadraticCharacter x = Audit.A1633.quadChar x := by
    simp only [Audit.A1985.quadraticCharacter, Audit.A1633.quadChar]
    split_ifs <;> rfl
  simp only [Audit.A1985.u10, Audit.A1633.setU10, Finset.mem_filter,
    Finset.mem_univ, true_and, hchi]

theorem u11_iff (p n : ℕ) [Fact p.Prime] (u : GaloisField p n) :
    Audit.A1985.u11 p n u ↔ u ∈ Audit.A1633.setU11 (GaloisField p n) := by
  have hchi (x : GaloisField p n) :
      Audit.A1985.quadraticCharacter x = Audit.A1633.quadChar x := by
    simp only [Audit.A1985.quadraticCharacter, Audit.A1633.quadChar]
    split_ifs <;> rfl
  simp only [Audit.A1985.u11, Audit.A1633.setU11, Finset.mem_filter,
    Finset.mem_univ, true_and, hchi]

theorem solution : Audit.A1633.claim_21 ↔ Audit.A1985.claim_1 := by
  classical
  constructor
  · intro h p n inst hp hn hmod hsize u hu
    have hcardG : Fintype.card (GaloisField p n) = p ^ n := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p n (Nat.ne_of_gt hn)]
    exact toGalois (GaloisField p n) p n inst.out hn hcardG hmod hsize
      (h (GaloisField p n) p n inst.out hn hcardG hmod hsize) u hu
  · intro h K _ _ p n hp hn hcard hmod hsize u hu
    letI : Fact p.Prime := ⟨hp⟩
    let G := GaloisField p n
    letI : Fintype G := Fintype.ofFinite G
    have hcardG : Fintype.card G = p ^ n := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p n (Nat.ne_of_gt hn)]
    have hcardKG : Fintype.card K = Fintype.card G := hcard.trans hcardG.symm
    let e : K ≃+* G := FiniteField.ringEquivOfCardEq (by rw [hcardKG])
    have hu' : u ∈ Audit.A1633.setU10 K ∨ u ∈ Audit.A1633.setU11 K := by
      simpa only [Finset.mem_union] using hu
    have huG : Audit.A1985.u10 p n (e u) ∨ Audit.A1985.u11 p n (e u) := by
      rcases hu' with hu | hu
      · left
        exact (u10_iff p n (e u)).mpr ((u10_transfer e u).mp hu)
      · right
        exact (u11_iff p n (e u)).mpr ((u11_transfer e u).mp hu)
    have hp2 : 2 < p := by
      have hpne : p ≠ 2 := by
        intro heq
        subst p
        have hd : 2 ∣ 2 ^ n := dvd_pow_self 2 (Nat.ne_of_gt hn)
        have hz : (2 ^ n) % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
        omega
      have := hp.two_le
      omega
    have hc := h p n hp2 hn hmod hsize (e u) huG
    dsimp only at hc
    have hness : Audit.A1985.nessHelleseth p n (e u) =
        Audit.A1633.genNessHelleseth (e u) := by
      funext x
      change e u * x ^ ((p ^ n - 1) / 2 - 1) + x ^ (p ^ n - 2) =
        e u * x ^ ((Fintype.card G - 1) / 2 - 1) + x ^ (Fintype.card G - 2)
      rw [hcardG]
    have hF (x : K) : Audit.A1633.genNessHelleseth (K := K) u x =
        e.symm (Audit.A1633.genNessHelleseth (K := G) (e u) (e x)) :=
      nh_map e hcardKG u x
    have hU := diffUniformity_transfer e hcardKG
      (Audit.A1633.genNessHelleseth u) (Audit.A1633.genNessHelleseth (e u)) u hF
    have hS (i : ℕ) := diffSpecCount_transfer e hcardKG
      (Audit.A1633.genNessHelleseth u) (Audit.A1633.genNessHelleseth (e u)) u hF i
    have hT : Audit.A1633.countT u = Audit.A1633.countT (e u) := totalT_transfer e u
    have hcast : ((p ^ n - 1 : ℕ) : ℤ) = (p ^ n : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p ^ n)]
      rfl
    have hcU : Audit.A1633.diffUniformity (Audit.A1633.genNessHelleseth (e u)) = 2 := by
      calc
        Audit.A1633.diffUniformity (Audit.A1633.genNessHelleseth (e u)) =
            Audit.A1985.differentialUniformity (Audit.A1633.genNessHelleseth (e u)) :=
          (differentialUniformity_eq (Audit.A1633.genNessHelleseth (e u))).symm
        Audit.A1985.differentialUniformity (Audit.A1633.genNessHelleseth (e u)) =
            Audit.A1985.differentialUniformity (Audit.A1985.nessHelleseth p n (e u)) :=
          congrArg Audit.A1985.differentialUniformity hness.symm
        _ = 2 := hc.1
    refine ⟨hU.trans hcU, ?_, ?_, ?_⟩
    · rw [hS]
      have hh := hc.2 0 (by omega)
      rw [differentialOmega_eq, totalT_eq, hness] at hh
      simpa only [hT, hcast, Nat.cast_pow] using hh
    · rw [hS]
      have hh := hc.2 1 (by omega)
      rw [differentialOmega_eq, totalT_eq, hness] at hh
      simpa only [hT, hcast, Nat.cast_pow] using hh
    · rw [hS]
      have hh := hc.2 2 (by omega)
      rw [differentialOmega_eq, totalT_eq, hness] at hh
      simpa only [hT, hcast, Nat.cast_pow] using hh

end Sub.S2022
