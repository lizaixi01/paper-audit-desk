import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7549

open scoped BigOperators

noncomputable def paCondR (R : Type*) [CommRing R] (k : ℕ) (c : ℤ) (e : ℕ)
    (x : Fin k → R) : Prop :=
  (∀ i, IsUnit (x i) ∧ IsUnit (1 - x i)) ∧
    ∑ i : Fin k, (x i) ^ e = (c : R)

lemma paCondR_map_iff {R S : Type*} [CommRing R] [CommRing S]
    (φ : R ≃+* S) (k : ℕ) (c : ℤ) (e : ℕ) (x : Fin k → R) :
    paCondR S k c e (fun i => φ (x i)) ↔ paCondR R k c e x := by
  unfold paCondR
  constructor
  · rintro ⟨hunit, hsum⟩
    constructor
    · intro i
      refine ⟨?_, ?_⟩
      · have h := (hunit i).1.map φ.symm.toRingHom
        simpa using h
      · have h := (hunit i).2.map φ.symm.toRingHom
        simpa [map_sub, map_one] using h
    · have hcancel : φ (∑ i, (x i) ^ e) = (c : S) := by
        calc
          φ (∑ i, (x i) ^ e) = ∑ i, φ ((x i) ^ e) := by rw [map_sum]
          _ = ∑ i, (φ (x i)) ^ e := by simp [map_pow]
          _ = (c : S) := hsum
      have h := congrArg φ.symm hcancel
      simpa using h
  · rintro ⟨hunit, hsum⟩
    constructor
    · intro i
      refine ⟨?_, ?_⟩
      · exact (hunit i).1.map φ.toRingHom
      · have h := (hunit i).2.map φ.toRingHom
        simpa [map_sub, map_one] using h
    · calc
        ∑ i, (φ (x i)) ^ e = ∑ i, φ ((x i) ^ e) := by simp [map_pow]
        _ = φ (∑ i, (x i) ^ e) := by rw [map_sum]
        _ = (c : S) := by rw [hsum]; simp

lemma paCondR_prod_iff {R S : Type*} [CommRing R] [CommRing S]
    (k : ℕ) (c : ℤ) (e : ℕ) (x : Fin k → R × S) :
    paCondR (R × S) k c e x ↔
      paCondR R k c e (fun i => (x i).1) ∧ paCondR S k c e (fun i => (x i).2) := by
  unfold paCondR
  constructor
  · rintro ⟨hunit, hsum⟩
    constructor
    · refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
      · exact (Prod.isUnit_iff.mp (hunit i).1).1
      · simpa using (Prod.isUnit_iff.mp (hunit i).2).1
      · have h := congrArg (RingHom.fst R S) hsum
        simpa [map_sum, map_pow] using h
    · refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
      · exact (Prod.isUnit_iff.mp (hunit i).1).2
      · simpa using (Prod.isUnit_iff.mp (hunit i).2).2
      · have h := congrArg (RingHom.snd R S) hsum
        simpa [map_sum, map_pow] using h
  · rintro ⟨h₁, h₂⟩
    constructor
    · intro i
      refine ⟨Prod.isUnit_iff.mpr ⟨(h₁.1 i).1, (h₂.1 i).1⟩, ?_⟩
      refine Prod.isUnit_iff.mpr ⟨?_, ?_⟩
      · simpa using (h₁.1 i).2
      · simpa using (h₂.1 i).2
    · apply Prod.ext
      · change (RingHom.fst R S) (∑ i, (x i) ^ e) = (RingHom.fst R S) (c : R × S)
        rw [map_sum]
        simp [map_pow, h₁.2]
      · change (RingHom.snd R S) (∑ i, (x i) ^ e) = (RingHom.snd R S) (c : R × S)
        rw [map_sum]
        simp [map_pow, h₂.2]

noncomputable def paProdSubtypeEquiv {A B : Type*} (P : A → Prop) (Q : B → Prop) :
    {p : A × B // P p.1 ∧ Q p.2} ≃ {a : A // P a} × {b : B // Q b} where
  toFun p := (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
  invFun q := ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2⟩⟩
  left_inv p := by rfl
  right_inv q := by rfl

noncomputable def paTupleEquiv (m n : ℕ) (hcop : Nat.Coprime m n) (k : ℕ) :
    (Fin k → ZMod (m * n)) ≃ (Fin k → ZMod m) × (Fin k → ZMod n) :=
  let crt := ZMod.chineseRemainder hcop
  { toFun := fun x => (fun i => (crt (x i)).1, fun i => (crt (x i)).2)
    invFun := fun p => fun i => crt.symm (p.1 i, p.2 i)
    left_inv := by intro x; funext i; simp
    right_inv := by intro p; ext i <;> simp }

noncomputable def paCRTSubtypeEquiv (m n k : ℕ) (c : ℤ) (e : ℕ)
    (hcop : Nat.Coprime m n) [NeZero m] [NeZero n] [NeZero (m * n)] :
    {x : Fin k → ZMod (m * n) // paCondR (ZMod (m * n)) k c e x} ≃
      {x : Fin k → ZMod m // paCondR (ZMod m) k c e x} ×
      {x : Fin k → ZMod n // paCondR (ZMod n) k c e x} := by
  let crt := ZMod.chineseRemainder hcop
  refine (Equiv.subtypeEquiv (paTupleEquiv m n hcop k) ?_).trans
    (paProdSubtypeEquiv (paCondR (ZMod m) k c e) (paCondR (ZMod n) k c e))
  intro x
  rw [← paCondR_map_iff crt]
  exact paCondR_prod_iff k c e (fun i => crt (x i))

noncomputable def paNpos (n : ℕ) [NeZero n] (k : ℕ) (c : ℤ) (e : ℕ) : ℕ := by
  classical
  exact Fintype.card {x : Fin k → ZMod n // paCondR (ZMod n) k c e x}

noncomputable def paN (n k : ℕ) (c : ℤ) (e : ℕ) : ℕ :=
  if h : 0 < n then
    letI : NeZero n := ⟨Nat.pos_iff_ne_zero.mp h⟩
    paNpos n k c e
  else 0

lemma paN_mul (m n k : ℕ) (c : ℤ) (e : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) :
    paN (m * n) k c e = paN m k c e * paN n k c e := by
  classical
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  haveI : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm⟩
  haveI : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  haveI : NeZero (m * n) := ⟨Nat.pos_iff_ne_zero.mp hmn⟩
  unfold paN
  rw [dif_pos hmn, dif_pos hm, dif_pos hn]
  unfold paNpos
  calc
    Fintype.card {x : Fin k → ZMod (m * n) // paCondR (ZMod (m * n)) k c e x}
        = Fintype.card ({x : Fin k → ZMod m // paCondR (ZMod m) k c e x} ×
            {x : Fin k → ZMod n // paCondR (ZMod n) k c e x}) :=
          Fintype.card_congr (paCRTSubtypeEquiv m n k c e hcop)
    _ = Fintype.card {x : Fin k → ZMod m // paCondR (ZMod m) k c e x} *
          Fintype.card {x : Fin k → ZMod n // paCondR (ZMod n) k c e x} :=
          Fintype.card_prod _ _

def claim_1 : Prop :=
  ∀ (k : ℕ) (c : ℤ) (e : ℕ), 2 ≤ k → 1 ≤ e →
    ∀ (m n : ℕ), 0 < m → 0 < n → Nat.Coprime m n →
      paN (m * n) k c e = paN m k c e * paN n k c e

theorem prove_claim_1 : claim_1 := by
  intro k c e hk he m n hm hn hcop
  exact paN_mul m n k c e hm hn hcop

end Audit.A7549
