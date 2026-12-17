import Mathlib
import Audit.A3818

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6447

open Audit.A3818
open scoped BigOperators Classical

-- ============================================================
-- Part 1: Laurent Polynomial Ring LR = AddMonoidAlgebra (ZMod 2) HaahSite
-- ============================================================

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma vec3_0 (a b c : ℤ) : (![a, b, c] : HaahSite) 0 = a := rfl
private lemma vec3_1 (a b c : ℤ) : (![a, b, c] : HaahSite) 1 = b := rfl
private lemma vec3_2 (a b c : ℤ) : (![a, b, c] : HaahSite) 2 = c := rfl

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 :=
  (zmod2_eq_zero_or_one x).resolve_left hx

private abbrev LR := AddMonoidAlgebra (ZMod 2) HaahSite

private noncomputable def mon (v : HaahSite) : LR :=
  AddMonoidAlgebra.single v (1 : ZMod 2)

private lemma lr_ext {a b : LR} (h : ∀ v : HaahSite, a.coeff v = b.coeff v) : a = b :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

private lemma lr_coeff_eq_zero_iff (a : LR) : a.coeff = 0 ↔ a = 0 := by
  constructor
  · intro h; exact AddMonoidAlgebra.ext (by simpa [AddMonoidAlgebra.coeff_zero] using h)
  · intro h; rw [h, AddMonoidAlgebra.coeff_zero]

private lemma lr_mon_coeff (u v : HaahSite) : (mon u).coeff v = if u = v then 1 else 0 := by
  unfold mon
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma lr_mon_coeff_self (u : HaahSite) : (mon u).coeff u = 1 := by
  simp [lr_mon_coeff]

private lemma lr_support_mon (u : HaahSite) : (mon u).coeff.support = {u} := by
  unfold mon
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.support_single u one_ne_zero

private lemma lr_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → LR) (v : HaahSite) :
    (∑ i ∈ s, f i).coeff v = ∑ i ∈ s, (f i).coeff v := by
  induction s using Finset.cons_induction with
  | empty => simp [AddMonoidAlgebra.coeff_zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

private lemma lr_support_add (a b : LR) {v : HaahSite} (hv : v ∈ (a + b).coeff.support) :
    v ∈ a.coeff.support ∨ v ∈ b.coeff.support := by
  rw [AddMonoidAlgebra.coeff_add] at hv
  exact Finset.mem_union.mp (Finsupp.support_add hv)

private lemma lr_support_sum {ι : Type*} (s : Finset ι) (f : ι → LR) {v : HaahSite}
    (hv : v ∈ (∑ i ∈ s, f i).coeff.support) : ∃ i ∈ s, v ∈ (f i).coeff.support := by
  by_contra h
  push Not at h
  have h0 : (∑ i ∈ s, f i).coeff v = 0 := by
    rw [lr_coeff_sum]
    exact Finset.sum_eq_zero (fun i hi => Finsupp.notMem_support_iff.mp (h i hi))
  exact Finsupp.mem_support_iff.mp hv h0

private lemma lr_sum_mon (a : LR) : a = ∑ u ∈ a.coeff.support, mon u := by
  apply lr_ext
  intro v
  rw [lr_coeff_sum]
  by_cases hv : v ∈ a.coeff.support
  · rw [Finset.sum_eq_single v]
    · rw [lr_mon_coeff_self]
      exact zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    · intro u _ huv; rw [lr_mon_coeff]; simp [huv]
    · intro hnot; exact (hnot hv).elim
  · rw [Finsupp.notMem_support_iff.mp hv, Finset.sum_eq_zero]
    intro u hu
    have huv : u ≠ v := fun h => hv (h ▸ hu)
    rw [lr_mon_coeff]; simp [huv]

private lemma mon_mul (u v : HaahSite) : mon u * mon v = mon (u + v) := by
  simp [mon, AddMonoidAlgebra.single_mul_single]

private lemma mon_zero : mon 0 = 1 := rfl

private lemma mon_pow (v : HaahSite) (n : ℕ) : (mon v) ^ n = mon (n • v) := by
  induction n with
  | zero => simp [mon_zero]
  | succ k ih =>
    rw [pow_succ, ih, mon_mul]
    congr 1; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

private lemma mon_inv_mul (u : HaahSite) : mon (-u) * mon u = 1 := by
  rw [mon_mul, neg_add_cancel, mon_zero]

private lemma mon_mul_inv (u : HaahSite) : mon u * mon (-u) = 1 := by
  rw [mon_mul, add_neg_cancel, mon_zero]

private lemma lr_add_self (a : LR) : a + a = 0 := by
  apply lr_ext
  intro v
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  rcases zmod2_eq_zero_or_one (a.coeff v) with h0 | h1
  · simp [h0]
  · rw [h1]; decide

private lemma lr_sub_eq_add (a b : LR) : a - b = a + b := by
  have h : a - b + b = a + b + b := by rw [sub_add_cancel, add_assoc, lr_add_self, add_zero]
  exact add_right_cancel h

private lemma lr_eq_of_add_eq_zero {a b : LR} (h : a + b = 0) : a = b := by
  have := congrArg (· + b) h
  simpa [add_assoc, lr_add_self] using this

private lemma lr_mul_apply (a b : LR) (v : HaahSite) :
    (a * b).coeff v = ∑ u ∈ a.coeff.support, a.coeff u * b.coeff (v - u) := by
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  have hsum : ∀ u ∈ a.coeff.support,
      (∑ w ∈ b.coeff.support, if u + w = v then a.coeff u * b.coeff w else 0) =
        a.coeff u * b.coeff (v - u) := by
    intro u _
    by_cases hmem : v - u ∈ b.coeff.support
    · rw [Finset.sum_eq_single (v - u)]
      · simp
      · intro w _ hw
        have hne : u + w ≠ v := fun h => hw (by rw [← h]; abel)
        simp [hne]
      · intro hnot; exact (hnot hmem).elim
    · have hb0 : b.coeff (v - u) = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [hb0, mul_zero]
      apply Finset.sum_eq_zero
      intro w hw
      have hne : u + w ≠ v := by
        intro h
        apply hmem
        have : w = v - u := by rw [← h]; abel
        rwa [← this]
      simp [hne]
  exact Finset.sum_congr rfl hsum

private lemma lr_support_mul (a b : LR) {v : HaahSite} (hv : v ∈ (a * b).coeff.support) :
    ∃ u ∈ a.coeff.support, ∃ w ∈ b.coeff.support, u + w = v := by
  by_contra h
  push Not at h
  have h0 : (a * b).coeff v = 0 := by
    rw [lr_mul_apply]
    apply Finset.sum_eq_zero
    intro u hu
    have hnot : v - u ∉ b.coeff.support := fun hw => h u hu (v - u) hw (add_sub_cancel u v)
    rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
  exact Finsupp.mem_support_iff.mp hv h0

private lemma mon_mul_apply (u : HaahSite) (a : LR) (v : HaahSite) :
    (mon u * a).coeff v = a.coeff (v - u) := by
  rw [lr_mul_apply, lr_support_mon, Finset.sum_singleton, lr_mon_coeff_self, one_mul]

private lemma lr_noZeroDivisors : ∀ a b : LR, a * b = 0 → a = 0 ∨ b = 0 := by
  intro a b hab
  by_contra hne
  push Not at hne
  obtain ⟨ha, hb⟩ := hne
  have ha_ne : a.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (mt (lr_coeff_eq_zero_iff a).mp ha)
  have hb_ne : b.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (mt (lr_coeff_eq_zero_iff b).mp hb)
  let lexA := a.coeff.support.image toLex
  let lexB := b.coeff.support.image toLex
  have hlexA : lexA.Nonempty := ha_ne.image toLex
  have hlexB : lexB.Nonempty := hb_ne.image toLex
  let uM : HaahSite := ofLex (lexA.max' hlexA)
  let vM : HaahSite := ofLex (lexB.max' hlexB)
  have huM_mem : uM ∈ a.coeff.support := by
    have hmem := Finset.max'_mem lexA hlexA
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
    have : uM = u := by dsimp [uM]; rw [← heq]; rfl
    rwa [this]
  have hvM_mem : vM ∈ b.coeff.support := by
    have hmem := Finset.max'_mem lexB hlexB
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hmem
    have : vM = v := by dsimp [vM]; rw [← heq]; rfl
    rwa [this]
  have huM_le : ∀ u ∈ a.coeff.support, toLex u ≤ toLex uM := by
    intro u hu
    simpa [uM] using Finset.le_max' lexA (toLex u) (Finset.mem_image_of_mem toLex hu)
  have hvM_le : ∀ v ∈ b.coeff.support, toLex v ≤ toLex vM := by
    intro v hv
    simpa [vM] using Finset.le_max' lexB (toLex v) (Finset.mem_image_of_mem toLex hv)
  have hval : (a * b).coeff (uM + vM) = a.coeff uM * b.coeff vM := by
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    rw [Finset.sum_eq_single uM]
    · rw [Finset.sum_eq_single vM]
      · simp
      · intro v _ hv
        have hne' : uM + v ≠ uM + vM := fun h => hv (add_left_cancel h)
        simp [hne']
      · intro hnot; exact (hnot hvM_mem).elim
    · intro u hu hu_ne
      apply Finset.sum_eq_zero
      intro v hv
      have hne' : u + v ≠ uM + vM := by
        intro heq
        have hle_u : toLex u < toLex uM := lt_of_le_of_ne (huM_le u hu) (fun h => hu_ne (by simpa using h))
        have hle_v : toLex v ≤ toLex vM := hvM_le v hv
        have hsum_lt : toLex u + toLex v < toLex uM + toLex vM := add_lt_add_of_lt_of_le hle_u hle_v
        have hsum_eq : toLex u + toLex v = toLex uM + toLex vM := congrArg toLex heq
        exact ne_of_lt hsum_lt hsum_eq
      simp [hne']
    · intro hnot; exact (hnot huM_mem).elim
  have h0 : (a * b).coeff (uM + vM) = 0 := by rw [hab, AddMonoidAlgebra.coeff_zero]; rfl
  rw [hval] at h0
  have ha1 : a.coeff uM ≠ 0 := Finsupp.mem_support_iff.mp huM_mem
  have hb1 : b.coeff vM ≠ 0 := Finsupp.mem_support_iff.mp hvM_mem
  exact mul_ne_zero ha1 hb1 h0

private noncomputable def evalLR {K : Type*} [CommRing K] (φ : ZMod 2 →+* K)
    (xK yK zK : Kˣ) : LR →+* K :=
  AddMonoidAlgebra.liftNCRingHom φ
    { toFun := fun v =>
        ((xK ^ (Multiplicative.toAdd v 0) * yK ^ (Multiplicative.toAdd v 1) *
          zK ^ (Multiplicative.toAdd v 2) : Kˣ) : K)
      map_one' := by simp
      map_mul' := fun u v => by
        simp only [toAdd_mul, Pi.add_apply, zpow_add, Units.val_mul]
        ring }
    (fun _ _ => Commute.all _ _)

private lemma evalLR_mon {K : Type*} [CommRing K] (φ : ZMod 2 →+* K)
    (xK yK zK : Kˣ) (v : HaahSite) :
    evalLR φ xK yK zK (mon v) =
      ((xK ^ (v 0) * yK ^ (v 1) * zK ^ (v 2) : Kˣ) : K) := by
  unfold evalLR mon
  simp [AddMonoidAlgebra.liftNCRingHom]

private noncomputable def monUnit (e : HaahSite) : LRˣ :=
  ⟨mon e, mon (-e), mon_mul_inv e, mon_inv_mul e⟩

private noncomputable def invHom : LR →+* LR :=
  evalLR AddMonoidAlgebra.singleZeroRingHom (monUnit ![-1, 0, 0]) (monUnit ![0, -1, 0]) (monUnit ![0, 0, -1])

private lemma zpow_mon_unit (e : HaahSite) (k : ℤ) :
    ((monUnit e ^ k : LRˣ) : LR) = mon (k • e) := by
  induction k using Int.induction_on with
  | zero => simp [mon_zero]
  | succ n ih =>
    rw [zpow_add, zpow_one, Units.val_mul, ih]
    change mon ((n : ℤ) • e) * mon e = mon (((n : ℤ) + 1) • e)
    rw [mon_mul]
    congr 1; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  | pred n ih =>
    rw [zpow_sub, zpow_one, Units.val_mul, ih]
    change mon ((-↑n : ℤ) • e) * mon (-e) = mon ((-↑n - 1 : ℤ) • e)
    rw [mon_mul]
    congr 1; funext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma invHom_mon (v : HaahSite) : invHom (mon v) = mon (-v) := by
  unfold invHom
  rw [evalLR_mon]
  simp only [Units.val_mul]
  rw [zpow_mon_unit, zpow_mon_unit, zpow_mon_unit, mon_mul, mon_mul]
  congr 1
  funext i
  fin_cases i <;> simp

private lemma invHom_invHom (a : LR) : invHom (invHom a) = a := by
  conv_lhs => rw [lr_sum_mon a]
  rw [map_sum, map_sum]
  conv_rhs => rw [lr_sum_mon a]
  apply Finset.sum_congr rfl
  intro v _
  rw [invHom_mon, invHom_mon, neg_neg]

private lemma invHom_apply (a : LR) (v : HaahSite) : (invHom a).coeff v = a.coeff (-v) := by
  conv_lhs => rw [lr_sum_mon a]
  rw [map_sum, lr_coeff_sum]
  have hterm : ∀ u ∈ a.coeff.support, (invHom (mon u)).coeff v =
      if u = -v then a.coeff u else 0 := by
    intro u hu
    have h1 : a.coeff u = 1 := zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hu)
    rw [invHom_mon, lr_mon_coeff, h1]
    by_cases h : -u = v
    · have h' : u = -v := by rw [← h, neg_neg]
      simp [h, h']
    · have h' : u ≠ -v := fun he => h (by rw [he, neg_neg])
      simp [h, h']
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : -v ∈ a.coeff.support
  · rw [Finset.sum_eq_single (-v)]
    · simp
    · intro u _ hu; simp [hu]
    · intro hnot; exact (hnot hmem).elim
  · rw [Finset.sum_eq_zero (fun u hu => by
      have hne : u ≠ -v := fun he => hmem (he ▸ hu)
      simp [hne])]
    exact (Finsupp.notMem_support_iff.mp hmem).symm

-- ============================================================
-- Part 2: Quadratic Extension Field QuadField A B C and Multiplicative Norm
-- ============================================================

private abbrev P2 := Polynomial (ZMod 2)
private abbrev F2x := FractionRing P2

private noncomputable def f2xOf : P2 →+* F2x := algebraMap P2 F2x

private lemma f2xOf_injective : Function.Injective f2xOf :=
  IsFractionRing.injective P2 F2x

private lemma f2xOf_eq_zero_iff {p : P2} : f2xOf p = 0 ↔ p = 0 :=
  ⟨fun h => f2xOf_injective (h.trans (map_zero f2xOf).symm), fun h => by rw [h, map_zero]⟩

private lemma f2x_charTwo : CharP F2x 2 := by
  constructor
  intro n
  have h1 : (n : F2x) = f2xOf (n : P2) := by simp [f2xOf]
  rw [h1, show (0 : F2x) = f2xOf 0 from (map_zero _).symm, f2xOf_injective.eq_iff]
  exact CharP.cast_eq_zero_iff P2 2 n

private lemma p2_add_self (p : P2) : p + p = 0 := by
  ext n; simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
  rcases zmod2_eq_zero_or_one (p.coeff n) with h0 | h1
  · simp [h0]
  · rw [h1]; decide

private lemma f2x_add_self (r : F2x) : r + r = 0 := by
  have : CharP F2x 2 := f2x_charTwo
  rw [← two_mul, show (2 : F2x) = 0 from CharP.cast_eq_zero F2x 2, zero_mul]

private noncomputable def quadPoly (A B C : P2) : Polynomial F2x :=
  Polynomial.C (f2xOf C) + Polynomial.C (f2xOf B) * Polynomial.X +
    Polynomial.C (f2xOf A) * Polynomial.X ^ 2

private lemma quadPoly_natDegree {A B C : P2} (hA : A ≠ 0) :
    (quadPoly A B C).natDegree = 2 := by
  have hA' : f2xOf A ≠ 0 := fun h => hA (f2xOf_injective (by simpa [f2xOf] using h))
  unfold quadPoly
  have hdeg0 : (Polynomial.C (f2xOf C) + Polynomial.C (f2xOf B) * Polynomial.X).natDegree < 2 := by
    have h1 : (Polynomial.C (f2xOf C)).natDegree ≤ 0 := by simp
    have h2 : (Polynomial.C (f2xOf B) * Polynomial.X).natDegree ≤ 1 := by
      exact (Polynomial.natDegree_mul_le).trans (by simp)
    exact (Polynomial.natDegree_add_le _ _).trans_lt (by omega)
  have hdeg2 : (Polynomial.C (f2xOf A) * Polynomial.X ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_C_mul hA', Polynomial.natDegree_X_pow]
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hdeg2]

private structure QuadField (A B C : P2) where
  re : F2x
  im : F2x

private lemma QuadField.ext {A B C : P2} {u v : QuadField A B C}
    (hre : u.re = v.re) (him : u.im = v.im) : u = v := by
  cases u; cases v; cases hre; cases him; rfl

private noncomputable instance quadFieldZero (A B C : P2) : Zero (QuadField A B C) := ⟨⟨0, 0⟩⟩
private noncomputable instance quadFieldOne (A B C : P2) : One (QuadField A B C) := ⟨⟨1, 0⟩⟩
private noncomputable instance quadFieldAdd (A B C : P2) : Add (QuadField A B C) :=
  ⟨fun u v => ⟨u.re + v.re, u.im + v.im⟩⟩
private noncomputable instance quadFieldNeg (A B C : P2) : Neg (QuadField A B C) := ⟨fun u => u⟩
private noncomputable instance quadFieldSub (A B C : P2) : Sub (QuadField A B C) :=
  ⟨fun u v => ⟨u.re + v.re, u.im + v.im⟩⟩
private noncomputable instance quadFieldMul (A B C : P2) : Mul (QuadField A B C) :=
  ⟨fun u v => ⟨u.re * v.re + u.im * v.im * (f2xOf C / f2xOf A),
    u.re * v.im + u.im * v.re + u.im * v.im * (f2xOf B / f2xOf A)⟩⟩

private noncomputable instance quadFieldCommRing (A B C : P2) : CommRing (QuadField A B C) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc u v w := by
    apply QuadField.ext
    · change (u.re + v.re) + w.re = u.re + (v.re + w.re); ring
    · change (u.im + v.im) + w.im = u.im + (v.im + w.im); ring
  zero_add u := by
    apply QuadField.ext
    · change 0 + u.re = u.re; ring
    · change 0 + u.im = u.im; ring
  add_zero u := by
    apply QuadField.ext
    · change u.re + 0 = u.re; ring
    · change u.im + 0 = u.im; ring
  add_comm u v := by
    apply QuadField.ext
    · change u.re + v.re = v.re + u.re; ring
    · change u.im + v.im = v.im + u.im; ring
  neg_add_cancel u := by
    apply QuadField.ext
    · exact f2x_add_self u.re
    · exact f2x_add_self u.im
  sub_eq_add_neg _ _ := rfl
  mul_assoc u v w := by
    apply QuadField.ext
    · change (u.re * v.re + u.im * v.im * (f2xOf C / f2xOf A)) * w.re +
          (u.re * v.im + u.im * v.re + u.im * v.im * (f2xOf B / f2xOf A)) * w.im * (f2xOf C / f2xOf A) =
          u.re * (v.re * w.re + v.im * w.im * (f2xOf C / f2xOf A)) +
          u.im * (v.re * w.im + v.im * w.re + v.im * w.im * (f2xOf B / f2xOf A)) * (f2xOf C / f2xOf A)
      ring
    · change (u.re * v.re + u.im * v.im * (f2xOf C / f2xOf A)) * w.im +
          (u.re * v.im + u.im * v.re + u.im * v.im * (f2xOf B / f2xOf A)) * w.re +
          (u.re * v.im + u.im * v.re + u.im * v.im * (f2xOf B / f2xOf A)) * w.im * (f2xOf B / f2xOf A) =
          u.re * (v.re * w.im + v.im * w.re + v.im * w.im * (f2xOf B / f2xOf A)) +
          u.im * (v.re * w.re + v.im * w.im * (f2xOf C / f2xOf A)) +
          u.im * (v.re * w.im + v.im * w.re + v.im * w.im * (f2xOf B / f2xOf A)) * (f2xOf B / f2xOf A)
      ring
  one_mul u := by
    apply QuadField.ext
    · change 1 * u.re + 0 * u.im * (f2xOf C / f2xOf A) = u.re; ring
    · change 1 * u.im + 0 * u.re + 0 * u.im * (f2xOf B / f2xOf A) = u.im; ring
  mul_one u := by
    apply QuadField.ext
    · change u.re * 1 + u.im * 0 * (f2xOf C / f2xOf A) = u.re; ring
    · change u.re * 0 + u.im * 1 + u.im * 0 * (f2xOf B / f2xOf A) = u.im; ring
  mul_comm u v := by
    apply QuadField.ext
    · change u.re * v.re + u.im * v.im * (f2xOf C / f2xOf A) =
          v.re * u.re + v.im * u.im * (f2xOf C / f2xOf A); ring
    · change u.re * v.im + u.im * v.re + u.im * v.im * (f2xOf B / f2xOf A) =
          v.re * u.im + v.im * u.re + v.im * u.im * (f2xOf B / f2xOf A); ring
  left_distrib u v w := by
    apply QuadField.ext
    · change u.re * (v.re + w.re) + u.im * (v.im + w.im) * (f2xOf C / f2xOf A) =
          (u.re * v.re + u.im * v.im * (f2xOf C / f2xOf A)) +
          (u.re * w.re + u.im * w.im * (f2xOf C / f2xOf A)); ring
    · change u.re * (v.im + w.im) + u.im * (v.re + w.re) + u.im * (v.im + w.im) * (f2xOf B / f2xOf A) =
          (u.re * v.im + u.im * v.re + u.im * v.im * (f2xOf B / f2xOf A)) +
          (u.re * w.im + u.im * w.re + u.im * w.im * (f2xOf B / f2xOf A)); ring
  right_distrib u v w := by
    apply QuadField.ext
    · change (u.re + v.re) * w.re + (u.im + v.im) * w.im * (f2xOf C / f2xOf A) =
          (u.re * w.re + u.im * w.im * (f2xOf C / f2xOf A)) +
          (v.re * w.re + v.im * w.im * (f2xOf C / f2xOf A)); ring
    · change (u.re + v.re) * w.im + (u.im + v.im) * w.re + (u.im + v.im) * w.im * (f2xOf B / f2xOf A) =
          (u.re * w.im + u.im * w.re + u.im * w.im * (f2xOf B / f2xOf A)) +
          (v.re * w.im + v.im * w.re + v.im * w.im * (f2xOf B / f2xOf A)); ring
  zero_mul u := by
    apply QuadField.ext
    · change 0 * u.re + 0 * u.im * (f2xOf C / f2xOf A) = 0; ring
    · change 0 * u.im + 0 * u.re + 0 * u.im * (f2xOf B / f2xOf A) = 0; ring
  mul_zero u := by
    apply QuadField.ext
    · change u.re * 0 + u.im * 0 * (f2xOf C / f2xOf A) = 0; ring
    · change u.re * 0 + u.im * 0 + u.im * 0 * (f2xOf B / f2xOf A) = 0; ring

private lemma quadField_add_self {A B C : P2} (z : QuadField A B C) : z + z = 0 := by
  apply QuadField.ext
  · exact f2x_add_self z.re
  · exact f2x_add_self z.im

private noncomputable def quadF {A B C : P2} : F2x →+* QuadField A B C where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' r s := by
    apply QuadField.ext
    · change r * s = r * s + 0 * 0 * (f2xOf C / f2xOf A); ring
    · change 0 = r * 0 + 0 * s + 0 * 0 * (f2xOf B / f2xOf A); ring
  map_zero' := rfl
  map_add' r s := by
    apply QuadField.ext
    · change r + s = r + s; rfl
    · change (0 : F2x) = 0 + 0; ring

private lemma quadF_injective {A B C : P2} : Function.Injective (quadF (A := A) (B := B) (C := C)) := by
  intro r s h
  exact congrArg QuadField.re h

private noncomputable def quadY (A B C : P2) : QuadField A B C := ⟨0, 1⟩

private noncomputable def evalQuad {A B C : P2} (xK yK zK : (QuadField A B C)ˣ) :
    LR →+* QuadField A B C :=
  evalLR ((quadF (A := A) (B := B) (C := C)).comp (f2xOf.comp Polynomial.C)) xK yK zK

private lemma evalQuad_mon {A B C : P2} (xK yK zK : (QuadField A B C)ˣ) (v : HaahSite) :
    evalQuad xK yK zK (mon v) =
      ((xK ^ (v 0) * yK ^ (v 1) * zK ^ (v 2) : (QuadField A B C)ˣ) : QuadField A B C) :=
  evalLR_mon _ xK yK zK v

private noncomputable def quadConj {A B C : P2} (_hA : A ≠ 0) :
    QuadField A B C →+* QuadField A B C where
  toFun z := ⟨z.re + z.im * (f2xOf B / f2xOf A), z.im⟩
  map_one' := by
    apply QuadField.ext
    · change (1 : F2x) + 0 * (f2xOf B / f2xOf A) = 1; ring
    · rfl
  map_zero' := by
    apply QuadField.ext
    · change (0 : F2x) + 0 * (f2xOf B / f2xOf A) = 0; ring
    · rfl
  map_add' u v := by
    apply QuadField.ext
    · change (u.re + v.re) + (u.im + v.im) * (f2xOf B / f2xOf A) =
          (u.re + u.im * (f2xOf B / f2xOf A)) + (v.re + v.im * (f2xOf B / f2xOf A)); ring
    · rfl
  map_mul' u v := by
    apply QuadField.ext
    · change (u.re * v.re + u.im * v.im * (f2xOf C / f2xOf A)) +
          (u.re * v.im + u.im * v.re + u.im * v.im * (f2xOf B / f2xOf A)) * (f2xOf B / f2xOf A) =
          (u.re + u.im * (f2xOf B / f2xOf A)) * (v.re + v.im * (f2xOf B / f2xOf A)) +
          u.im * v.im * (f2xOf C / f2xOf A)
      ring
    · change u.re * v.im + u.im * v.re + u.im * v.im * (f2xOf B / f2xOf A) =
          (u.re + u.im * (f2xOf B / f2xOf A)) * v.im + u.im * (v.re + v.im * (f2xOf B / f2xOf A)) +
          u.im * v.im * (f2xOf B / f2xOf A)
      have h2 := f2x_add_self (u.im * v.im * (f2xOf B / f2xOf A))
      linear_combination -h2

private lemma quadConj_quadF {A B C : P2} (hA : A ≠ 0) (r : F2x) :
    quadConj hA (quadF (A := A) (B := B) (C := C) r) = quadF r := by
  apply QuadField.ext
  · change r + 0 * (f2xOf B / f2xOf A) = r; ring
  · rfl

private lemma quadConj_quadY {A B C : P2} (hA : A ≠ 0) :
    quadConj hA (quadY A B C) = quadY A B C + quadF (f2xOf B / f2xOf A) := by
  apply QuadField.ext
  · change 0 + 1 * (f2xOf B / f2xOf A) = 0 + f2xOf B / f2xOf A; ring
  · change (1 : F2x) = 1 + 0; ring

private lemma quadY_sq {A B C : P2} (_hA : A ≠ 0) :
    (quadY A B C) ^ 2 =
      quadF (f2xOf B / f2xOf A) * quadY A B C + quadF (f2xOf C / f2xOf A) := by
  rw [sq]
  apply QuadField.ext
  · change 0 * 0 + 1 * 1 * (f2xOf C / f2xOf A) =
      (f2xOf B / f2xOf A * 0 + 0 * 1 * (f2xOf C / f2xOf A)) + f2xOf C / f2xOf A; ring
  · change 0 * 1 + 1 * 0 + 1 * 1 * (f2xOf B / f2xOf A) =
      (f2xOf B / f2xOf A * 1 + 0 * 0 + 0 * 1 * (f2xOf B / f2xOf A)) + 0; ring

private noncomputable def quadNorm {A B C : P2} (_hA : A ≠ 0) (z : QuadField A B C) : F2x :=
  z.re ^ 2 + z.re * z.im * (f2xOf B / f2xOf A) + z.im ^ 2 * (f2xOf C / f2xOf A)

private lemma quadF_quadNorm {A B C : P2} (hA : A ≠ 0) (z : QuadField A B C) :
    quadF (quadNorm hA z) = z * quadConj hA z := by
  apply QuadField.ext
  · change z.re ^ 2 + z.re * z.im * (f2xOf B / f2xOf A) + z.im ^ 2 * (f2xOf C / f2xOf A) =
      z.re * (z.re + z.im * (f2xOf B / f2xOf A)) + z.im * z.im * (f2xOf C / f2xOf A)
    ring
  · change 0 = z.re * z.im + z.im * (z.re + z.im * (f2xOf B / f2xOf A)) +
      z.im * z.im * (f2xOf B / f2xOf A)
    have h1 := f2x_add_self (z.re * z.im)
    have h2 := f2x_add_self (z.im * z.im * (f2xOf B / f2xOf A))
    linear_combination -h1 - h2

private lemma quadNorm_mul {A B C : P2} (hA : A ≠ 0)
    (_hno : ∀ p q : P2, q ≠ 0 → A * p ^ 2 + B * p * q + C * q ^ 2 ≠ 0)
    (u v : QuadField A B C) :
    quadNorm hA (u * v) = quadNorm hA u * quadNorm hA v := by
  apply quadF_injective (A := A) (B := B) (C := C)
  rw [map_mul, quadF_quadNorm, quadF_quadNorm, quadF_quadNorm, map_mul]
  ring

private lemma quadNorm_one {A B C : P2} (hA : A ≠ 0)
    (_hno : ∀ p q : P2, q ≠ 0 → A * p ^ 2 + B * p * q + C * q ^ 2 ≠ 0) :
    quadNorm hA (1 : QuadField A B C) = 1 := by
  change (1 : F2x) ^ 2 + 1 * 0 * (f2xOf B / f2xOf A) + 0 ^ 2 * (f2xOf C / f2xOf A) = 1
  ring

private lemma quadNorm_ne_zero {A B C : P2} (hA : A ≠ 0)
    (hno : ∀ p q : P2, q ≠ 0 → A * p ^ 2 + B * p * q + C * q ^ 2 ≠ 0)
    (z : QuadField A B C) (hz : z ≠ 0) : quadNorm hA z ≠ 0 := by
  intro h0
  unfold quadNorm at h0
  by_cases him : z.im = 0
  · rw [him] at h0
    have hre2 : z.re ^ 2 = 0 := by simpa using h0
    have hre : z.re = 0 := by
      rw [sq] at hre2; exact (mul_eq_zero.mp hre2).elim id id
    exact hz (QuadField.ext hre him)
  · have hA' : f2xOf A ≠ 0 := fun h => hA (f2xOf_injective (by simpa using h))
    obtain ⟨n1, d1, hd1, hre_eq⟩ := IsFractionRing.div_surjective (A := P2) z.re
    obtain ⟨n2, d2, hd2, him_eq⟩ := IsFractionRing.div_surjective (A := P2) z.im
    have hd1_ne : d1 ≠ 0 := nonZeroDivisors.ne_zero hd1
    have hd2_ne : d2 ≠ 0 := nonZeroDivisors.ne_zero hd2
    have hd1F : f2xOf d1 ≠ 0 := fun h => hd1_ne (f2xOf_injective (by simpa using h))
    have hd2F : f2xOf d2 ≠ 0 := fun h => hd2_ne (f2xOf_injective (by simpa using h))
    have hn2_ne : n2 ≠ 0 := by
      intro h; apply him; rw [← him_eq, h, map_zero, zero_div]
    have hq_ne : n2 * d1 ≠ 0 := mul_ne_zero hn2_ne hd1_ne
    have hclear : f2xOf (A * (n1 * d2) ^ 2 + B * (n1 * d2) * (n2 * d1) + C * (n2 * d1) ^ 2) = 0 := by
      have heq : f2xOf (A * (n1 * d2) ^ 2 + B * (n1 * d2) * (n2 * d1) + C * (n2 * d1) ^ 2) =
          (z.re ^ 2 + z.re * z.im * (f2xOf B / f2xOf A) + z.im ^ 2 * (f2xOf C / f2xOf A)) *
          (f2xOf A * f2xOf d1 ^ 2 * f2xOf d2 ^ 2) := by
        rw [← hre_eq, ← him_eq]
        change f2xOf (A * (n1 * d2) ^ 2 + B * (n1 * d2) * (n2 * d1) + C * (n2 * d1) ^ 2) =
          ((f2xOf n1 / f2xOf d1) ^ 2 + (f2xOf n1 / f2xOf d1) * (f2xOf n2 / f2xOf d2) * (f2xOf B / f2xOf A) +
            (f2xOf n2 / f2xOf d2) ^ 2 * (f2xOf C / f2xOf A)) *
          (f2xOf A * f2xOf d1 ^ 2 * f2xOf d2 ^ 2)
        simp only [map_add, map_mul, map_pow]
        field_simp [hA', hd1F, hd2F]
      rw [heq, h0, zero_mul]
    exact hno (n1 * d2) (n2 * d1) hq_ne (f2xOf_injective (by simpa using hclear))

private lemma quadField_mul_eq_zero {A B C : P2} (hA : A ≠ 0)
    (hno : ∀ p q : P2, q ≠ 0 → A * p ^ 2 + B * p * q + C * q ^ 2 ≠ 0)
    {u v : QuadField A B C} (h : u * v = 0) : u = 0 ∨ v = 0 := by
  have hn : quadNorm hA u * quadNorm hA v = 0 := by
    rw [← quadNorm_mul hA hno, h]
    change (0 : F2x) ^ 2 + 0 * 0 * (f2xOf B / f2xOf A) + 0 ^ 2 * (f2xOf C / f2xOf A) = 0
    ring
  rcases mul_eq_zero.mp hn with hu | hv
  · left; by_contra hne; exact quadNorm_ne_zero hA hno u hne hu
  · right; by_contra hne; exact quadNorm_ne_zero hA hno v hne hv

private lemma quadField_pow_eq_zero {A B C : P2} (hA : A ≠ 0)
    (hno : ∀ p q : P2, q ≠ 0 → A * p ^ 2 + B * p * q + C * q ^ 2 ≠ 0)
    {z : QuadField A B C} {n : ℕ} (h : z ^ n = 0) : z = 0 := by
  induction n with
  | zero =>
    rw [pow_zero] at h
    have := congrArg QuadField.re h
    exact absurd this one_ne_zero
  | succ k ih =>
    rw [pow_succ] at h
    rcases quadField_mul_eq_zero hA hno h with hk | hz
    · exact ih hk
    · exact hz

private noncomputable def quadUnit {A B C : P2} (hA : A ≠ 0)
    (hno : ∀ p q : P2, q ≠ 0 → A * p ^ 2 + B * p * q + C * q ^ 2 ≠ 0)
    (z : QuadField A B C) (hz : z ≠ 0) : (QuadField A B C)ˣ where
  val := z
  inv := quadConj hA z * quadF (quadNorm hA z)⁻¹
  val_inv := by
    rw [← mul_assoc, ← quadF_quadNorm hA, ← map_mul,
      mul_inv_cancel₀ (quadNorm_ne_zero hA hno z hz), map_one]
  inv_val := by
    rw [mul_comm, ← mul_assoc, ← quadF_quadNorm hA, ← map_mul,
      mul_inv_cancel₀ (quadNorm_ne_zero hA hno z hz), map_one]

private lemma quadNorm_zpow {A B C : P2} (hA : A ≠ 0)
    (hno : ∀ p q : P2, q ≠ 0 → A * p ^ 2 + B * p * q + C * q ^ 2 ≠ 0)
    (u : (QuadField A B C)ˣ) (k : ℤ) :
    quadNorm hA ((u ^ k : (QuadField A B C)ˣ) : QuadField A B C) =
      (quadNorm hA (u : QuadField A B C)) ^ k := by
  have hu_ne : (u : QuadField A B C) ≠ 0 := by
    intro h0
    have h1 := u.mul_inv
    rw [h0, zero_mul] at h1
    exact zero_ne_one (congrArg QuadField.re h1)
  have hu_norm_ne : quadNorm hA (u : QuadField A B C) ≠ 0 := quadNorm_ne_zero hA hno _ hu_ne
  induction k using Int.induction_on with
  | zero => simp [quadNorm_one hA hno]
  | succ n ih =>
    rw [zpow_add, zpow_one, Units.val_mul, quadNorm_mul hA hno, ih, zpow_add₀ hu_norm_ne, zpow_one]
  | pred n ih =>
    rw [zpow_sub, zpow_one, Units.val_mul, quadNorm_mul hA hno, ih, zpow_sub₀ hu_norm_ne, zpow_one,
      div_eq_mul_inv]
    congr 1
    apply mul_left_cancel₀ hu_norm_ne
    rw [← quadNorm_mul hA hno, Units.mul_inv, quadNorm_one hA hno, mul_inv_cancel₀ hu_norm_ne]

private lemma quadNorm_linear {A B C : P2} (hA : A ≠ 0)
    (_hno : ∀ p q : P2, q ≠ 0 → A * p ^ 2 + B * p * q + C * q ^ 2 ≠ 0) (p0 p1 : F2x) :
    quadNorm hA (quadF p0 + quadF p1 * quadY A B C) =
      p0 ^ 2 + p0 * p1 * (f2xOf B / f2xOf A) + p1 ^ 2 * (f2xOf C / f2xOf A) := by
  have hre : (quadF (A := A) (B := B) (C := C) p0 + quadF p1 * quadY A B C).re = p0 := by
    change p0 + (p1 * 0 + 0 * 1 * (f2xOf C / f2xOf A)) = p0; ring
  have him : (quadF (A := A) (B := B) (C := C) p0 + quadF p1 * quadY A B C).im = p1 := by
    change 0 + (p1 * 1 + 0 * 0 + 0 * 1 * (f2xOf B / f2xOf A)) = p1; ring
  unfold quadNorm
  rw [hre, him]

private noncomputable def quadMk {A B C : P2} : Polynomial F2x →+* QuadField A B C :=
  Polynomial.eval₂RingHom (quadF (A := A) (B := B) (C := C)) (quadY A B C)

private lemma quadMk_quadPoly_eq_zero {A B C : P2} (hA : A ≠ 0) :
    quadMk (A := A) (B := B) (C := C) (quadPoly A B C) = 0 := by
  have hA' : f2xOf A ≠ 0 := fun h => hA (f2xOf_injective (by simpa using h))
  unfold quadMk quadPoly
  rw [Polynomial.coe_eval₂RingHom]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_C, Polynomial.eval₂_X, quadY_sq hA]
  have h1 : quadF (A := A) (B := B) (C := C) (f2xOf A) * quadF (f2xOf B / f2xOf A) = quadF (f2xOf B) := by
    rw [← map_mul, mul_div_cancel₀ _ hA']
  have h2 : quadF (A := A) (B := B) (C := C) (f2xOf A) * quadF (f2xOf C / f2xOf A) = quadF (f2xOf C) := by
    rw [← map_mul, mul_div_cancel₀ _ hA']
  rw [mul_add, ← mul_assoc, h1, h2]
  have hsum : quadF (A := A) (B := B) (C := C) (f2xOf C) + quadF (f2xOf B) * quadY A B C +
      (quadF (f2xOf B) * quadY A B C + quadF (f2xOf C)) =
      (quadF (f2xOf C) + quadF (f2xOf C)) +
      (quadF (f2xOf B) * quadY A B C + quadF (f2xOf B) * quadY A B C) := by ring
  rw [hsum, quadField_add_self, quadField_add_self, add_zero]

private lemma quadMk_eq_zero_dvd {A B C : P2} (hA : A ≠ 0) (P : Polynomial F2x)
    (h0 : quadMk (A := A) (B := B) (C := C) P = 0) : quadPoly A B C ∣ P := by
  have hdeg : (quadPoly A B C).natDegree = 2 := quadPoly_natDegree hA
  have hne : quadPoly A B C ≠ 0 := by intro h; rw [h] at hdeg; simp at hdeg
  have hdiv := EuclideanDomain.div_add_mod P (quadPoly A B C)
  let R := P % quadPoly A B C
  have hR0 : quadMk (A := A) (B := B) (C := C) R = 0 := by
    have h1 := congrArg (quadMk (A := A) (B := B) (C := C)) hdiv
    rw [map_add, map_mul, quadMk_quadPoly_eq_zero hA, zero_mul, zero_add, h0] at h1
    exact h1
  have hR_zero : R = 0 := by
    by_contra hRne
    have hlt : R.degree < (quadPoly A B C).degree := Polynomial.degree_mod_lt P hne
    have hnatlt : R.natDegree < (quadPoly A B C).natDegree :=
      (Polynomial.natDegree_lt_natDegree_iff hRne).mpr hlt
    have hnatlt2 : R.natDegree < 2 := by omega
    have hR_lin : R = Polynomial.C (R.coeff 0) + Polynomial.C (R.coeff 1) * Polynomial.X := by
      apply Polynomial.ext
      intro k
      rcases k with _ | _ | k
      · simp
      · simp
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < k + 2)]
    rw [hR_lin] at hR0
    have hpair : quadMk (A := A) (B := B) (C := C) (Polynomial.C (R.coeff 0) + Polynomial.C (R.coeff 1) * Polynomial.X) =
        ⟨R.coeff 0, R.coeff 1⟩ := by
      unfold quadMk
      rw [Polynomial.coe_eval₂RingHom]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
      apply QuadField.ext
      · change R.coeff 0 + (R.coeff 1 * 0 + 0 * 1 * (f2xOf C / f2xOf A)) = R.coeff 0; ring
      · change 0 + (R.coeff 1 * 1 + 0 * 0 + 0 * 1 * (f2xOf B / f2xOf A)) = R.coeff 1; ring
    rw [hpair] at hR0
    have hc0 : R.coeff 0 = 0 := congrArg QuadField.re hR0
    have hc1 : R.coeff 1 = 0 := congrArg QuadField.im hR0
    apply hRne
    rw [hR_lin, hc0, hc1, map_zero, zero_mul, add_zero]
  refine ⟨P / quadPoly A B C, ?_⟩
  have : quadPoly A B C * (P / quadPoly A B C) + 0 = P := by
    simpa [R, hR_zero] using hdiv
  simpa using this.symm

-- ============================================================
-- Part 3: Primitivity Cancellation, Z-Division, Exactness, and All 4 Codes
-- ============================================================

private lemma poly_p2_coeff_sum (s : Finset ℕ) (f : ℕ → Polynomial P2) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]

private lemma primitive_dvd_of_mul_dvd {A B C : P2} {uA uB uC : P2}
    (hbez : uA * A + uB * B + uC * C = 1) :
    ∀ (n : ℕ) (D : P2) (Q S : Polynomial P2),
      D ≠ 0 → D.natDegree ≤ n →
      Polynomial.C D * Q = (Polynomial.C C + Polynomial.C B * Polynomial.X + Polynomial.C A * Polynomial.X ^ 2) * S →
      (Polynomial.C C + Polynomial.C B * Polynomial.X + Polynomial.C A * Polynomial.X ^ 2) ∣ Q := by
  intro n
  induction n with
  | zero =>
    intro D Q S hD hdeg hmul
    have hD1 : D = 1 := by
      have hC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
      have hc : D.coeff 0 = 1 :=
        zmod2_eq_one_of_ne_zero (fun h0 => hD (by rw [hC, h0, map_zero]))
      rw [hC, hc, map_one]
    rw [hD1, map_one, one_mul] at hmul
    exact ⟨S, hmul⟩
  | succ n ih =>
    intro D Q S hD hdeg hmul
    by_cases hD0 : D.natDegree = 0
    · exact ih D Q S hD (by omega) hmul
    · have hDnu : ¬ IsUnit D := fun hu => hD0 (Polynomial.natDegree_eq_zero_of_isUnit hu)
      obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hDnu hD
      obtain ⟨D', hD'⟩ := hπ_dvd
      have hπ_ne : π ≠ 0 := hπ_irr.ne_zero
      have hD'_ne : D' ≠ 0 := fun h => hD (by rw [hD', h, mul_zero])
      have hπ_deg : 1 ≤ π.natDegree := by
        by_contra h0
        have hπ0 : π.natDegree = 0 := by omega
        apply hπ_irr.not_isUnit
        rw [Polynomial.eq_C_of_natDegree_eq_zero hπ0]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h => hπ_ne (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hπ0, h, map_zero])))
      have hD'_deg : D'.natDegree ≤ n := by
        have := Polynomial.natDegree_mul hπ_ne hD'_ne
        rw [← hD'] at this
        omega
      have hmax : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ_irr
      have : (Ideal.span {π}).IsPrime := hmax.isPrime
      have : IsDomain (P2 ⧸ Ideal.span {π}) := Ideal.Quotient.isDomain (Ideal.span {π})
      let qmk : P2 →+* (P2 ⧸ Ideal.span {π}) := Ideal.Quotient.mk (Ideal.span {π})
      let H := Polynomial.C C + Polynomial.C B * Polynomial.X + Polynomial.C A * Polynomial.X ^ 2
      have hH_ne : H.map qmk ≠ 0 := by
        intro h0
        have hc0 : qmk C = 0 := by
          have := congrArg (fun P => P.coeff 0) h0
          simpa [H] using this
        have hc1 : qmk B = 0 := by
          have := congrArg (fun P => P.coeff 1) h0
          simpa [H] using this
        have hc2 : qmk A = 0 := by
          have := congrArg (fun P => P.coeff 2) h0
          simpa [H] using this
        have h1 := congrArg qmk hbez
        rw [map_add, map_add, map_mul, map_mul, map_mul, map_one, hc0, hc1, hc2,
          mul_zero, mul_zero, mul_zero, add_zero, add_zero] at h1
        exact zero_ne_one h1
      have hS_map : S.map qmk = 0 := by
        have hmul_map := congrArg (Polynomial.map qmk) hmul
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hD', map_mul] at hmul_map
        have hπ0 : qmk π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
        rw [hπ0, zero_mul, map_zero, zero_mul] at hmul_map
        exact (mul_eq_zero.mp hmul_map.symm).resolve_left hH_ne
      have hπ_dvd_S : ∀ k, π ∣ S.coeff k := by
        intro k
        have hk : qmk (S.coeff k) = 0 := by
          have := congrArg (fun P => P.coeff k) hS_map
          simpa using this
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hk)
      let S' : Polynomial P2 := ∑ k ∈ S.support, Polynomial.monomial k (S.coeff k / π)
      have hS_eq : S = Polynomial.C π * S' := by
        apply Polynomial.ext
        intro k
        rw [Polynomial.coeff_C_mul]
        dsimp [S']
        rw [poly_p2_coeff_sum]
        by_cases hk : k ∈ S.support
        · rw [Finset.sum_eq_single k]
          · simp only [Polynomial.coeff_monomial, ↓reduceIte, Finsupp.single_eq_same]
            obtain ⟨t, ht⟩ := hπ_dvd_S k
            rw [ht, mul_div_cancel_left₀ _ hπ_ne]
          · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
          · intro hnot; exact (hnot hk).elim
        · rw [Finset.sum_eq_zero (fun j hj => by
            have hjk : j ≠ k := fun h => hk (h ▸ hj)
            simp [Polynomial.coeff_monomial, hjk]), mul_zero]
          exact Finsupp.notMem_support_iff.mp hk
      have hmul' : Polynomial.C D' * Q = H * S' := by
        apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hπ_ne)
        rw [← mul_assoc, ← map_mul, ← hD', hmul, hS_eq]
        ring
      exact ih D' Q S' hD'_ne hD'_deg hmul'

private lemma lr_z_reduce {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (u : LR) (hu : ∀ v ∈ u.coeff.support, v 2 = 0) :
    ∀ P : LR, ∃ (N : ℕ) (q r : LR),
      (∀ v ∈ r.coeff.support, v 2 = 0) ∧
      mon (N • ![0, 0, σ]) * P = (mon ![0, 0, σ] + u) * q + r := by
  have hσ_mul : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hstep : ∀ (D : ℕ) (P : LR), (∀ v ∈ P.coeff.support, 0 ≤ σ * v 2 ∧ σ * v 2 ≤ (D : ℤ)) →
      ∃ q r : LR, (∀ v ∈ r.coeff.support, v 2 = 0) ∧ P = (mon ![0, 0, σ] + u) * q + r := by
    intro D
    induction D with
    | zero =>
      intro P hP
      refine ⟨0, P, ?_, by simp⟩
      intro v hv
      have h0 := hP v hv
      have : σ * v 2 = 0 := by omega
      rcases hσ with rfl | rfl <;> omega
    | succ d ih =>
      intro P hP
      let P_lo : LR := ∑ v ∈ P.coeff.support.filter (fun v => v 2 = 0), mon v
      let P_hi : LR := ∑ v ∈ P.coeff.support.filter (fun v => v 2 ≠ 0), mon (v - ![0, 0, σ])
      have hP_split : P = mon ![0, 0, σ] * P_hi + P_lo := by
        conv_lhs => rw [lr_sum_mon P]
        rw [← Finset.sum_filter_add_sum_filter_not P.coeff.support (fun v => v 2 ≠ 0)]
        simp only [not_not]
        congr 1
        dsimp [P_hi]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        rw [mon_mul, add_sub_cancel]
      have hP_rem : P = (mon ![0, 0, σ] + u) * P_hi + (u * P_hi + P_lo) := by
        rw [hP_split, add_mul, add_assoc, ← add_assoc (u * P_hi), lr_add_self, zero_add]
      have hrem_deg : ∀ v ∈ (u * P_hi + P_lo).coeff.support, 0 ≤ σ * v 2 ∧ σ * v 2 ≤ (d : ℤ) := by
        intro v hv
        rcases lr_support_add _ _ hv with hv1 | hv2
        · obtain ⟨a, ha, b, hb, rfl⟩ := lr_support_mul u P_hi hv1
          have ha2 : a 2 = 0 := hu a ha
          obtain ⟨w, hw, hbw⟩ := lr_support_sum _ _ hb
          rw [lr_support_mon, Finset.mem_singleton] at hbw
          rw [hbw]
          have hw_supp := (Finset.mem_filter.mp hw).1
          have hw_ne := (Finset.mem_filter.mp hw).2
          have hw_bnd := hP w hw_supp
          have hσw : 1 ≤ σ * w 2 := by
            have hne0 : σ * w 2 ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hw_ne
            omega
          simp only [Pi.add_apply, Pi.sub_apply, vec3_2, ha2, zero_add, mul_sub, hσ_mul]
          omega
        · obtain ⟨w, hw, hvw⟩ := lr_support_sum _ _ hv2
          rw [lr_support_mon, Finset.mem_singleton] at hvw
          rw [hvw, (Finset.mem_filter.mp hw).2, mul_zero]
          omega
      obtain ⟨q', r, hr, hqr⟩ := ih (u * P_hi + P_lo) hrem_deg
      refine ⟨P_hi + q', r, hr, ?_⟩
      rw [hP_rem, hqr, mul_add, add_assoc]
  intro P
  let M : ℕ := P.coeff.support.sup (fun v => (v 2).natAbs)
  have hshift_bnd : ∀ v ∈ (mon (M • ![0, 0, σ]) * P).coeff.support,
      0 ≤ σ * v 2 ∧ σ * v 2 ≤ ((2 * M : ℕ) : ℤ) := by
    intro v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := lr_support_mul (mon (M • ![0, 0, σ])) P hv
    rw [lr_support_mon, Finset.mem_singleton] at ha
    have hb_le : (b 2).natAbs ≤ M := Finset.le_sup (f := fun w : HaahSite => (w 2).natAbs) hb
    rw [ha]
    simp only [Pi.add_apply, Pi.smul_apply, vec3_2]
    rw [nsmul_eq_mul, mul_add]
    have : σ * ((M : ℤ) * σ) = (M : ℤ) := by
      rw [mul_left_comm, hσ_mul, mul_one]
    rw [this]
    have hσb : -(M : ℤ) ≤ σ * b 2 ∧ σ * b 2 ≤ (M : ℤ) := by
      rcases hσ with rfl | rfl <;> omega
    omega
  obtain ⟨q, r, hr, hqr⟩ := hstep (2 * M) (mon (M • ![0, 0, σ]) * P) hshift_bnd
  exact ⟨M, q, r, hr, hqr⟩

private lemma lr_no_z_mul_linear_eq_zero {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (u K R : LR) (hu : ∀ v ∈ u.coeff.support, v 2 = 0) (hu_ne : u ≠ 0)
    (hR : ∀ v ∈ R.coeff.support, v 2 = 0)
    (heq : (mon ![0, 0, σ] + u) * K = R) : K = 0 := by
  by_contra hKne
  have hσ_mul : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hK_ne : K.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (mt (lr_coeff_eq_zero_iff K).mp hKne)
  let Smax := K.coeff.support.image (fun v => σ * v 2)
  have hSmax : Smax.Nonempty := hK_ne.image _
  let dMax : ℤ := Smax.max' hSmax
  let dMin : ℤ := Smax.min' hSmax
  have hdMax_mem : ∃ v ∈ K.coeff.support, σ * v 2 = dMax := by
    obtain ⟨v, hv, h⟩ := Finset.mem_image.mp (Finset.max'_mem Smax hSmax)
    exact ⟨v, hv, h⟩
  have hdMin_mem : ∃ v ∈ K.coeff.support, σ * v 2 = dMin := by
    obtain ⟨v, hv, h⟩ := Finset.mem_image.mp (Finset.min'_mem Smax hSmax)
    exact ⟨v, hv, h⟩
  have hK_le : ∀ v ∈ K.coeff.support, dMin ≤ σ * v 2 ∧ σ * v 2 ≤ dMax := by
    intro v hv
    exact ⟨Finset.min'_le Smax _ (Finset.mem_image_of_mem _ hv),
      Finset.le_max' Smax _ (Finset.mem_image_of_mem _ hv)⟩
  obtain ⟨vTop, hvTop_supp, hvTop_eq⟩ := hdMax_mem
  have htop_ne : ((mon ![0, 0, σ] + u) * K).coeff (vTop + ![0, 0, σ]) ≠ 0 := by
    rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_comm vTop, mon_mul_apply, add_sub_cancel_left]
    have huK0 : (u * K).coeff (![0, 0, σ] + vTop) = 0 := by
      rw [lr_mul_apply]
      apply Finset.sum_eq_zero
      intro a ha
      have hnot : ![0, 0, σ] + vTop - a ∉ K.coeff.support := by
        intro hmem
        have hle := (hK_le _ hmem).2
        have ha2 : a 2 = 0 := hu a ha
        simp only [Pi.sub_apply, Pi.add_apply, vec3_2, ha2, sub_zero, mul_add, hσ_mul, hvTop_eq] at hle
        omega
      rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
    rw [huK0, add_zero]
    exact Finsupp.mem_support_iff.mp hvTop_supp
  have htop_z : (vTop + ![0, 0, σ]) 2 = 0 :=
    hR _ (Finsupp.mem_support_iff.mpr (heq ▸ htop_ne))
  have hdMax_val : dMax + 1 = 0 := by
    have : σ * (vTop + ![0, 0, σ]) 2 = 0 := by rw [htop_z, mul_zero]
    simp only [Pi.add_apply, vec3_2, mul_add, hσ_mul, hvTop_eq] at this
    exact this
  let K_bot : LR := ∑ v ∈ K.coeff.support.filter (fun v => σ * v 2 = dMin), mon v
  have hKbot_ne : K_bot ≠ 0 := by
    obtain ⟨vBot, hvBot_supp, hvBot_eq⟩ := hdMin_mem
    intro h0
    have hval := congrArg (fun f : LR => f.coeff vBot) h0
    dsimp [K_bot] at hval
    rw [lr_coeff_sum, Finset.sum_eq_single vBot] at hval
    · rw [lr_mon_coeff_self] at hval; exact one_ne_zero hval
    · intro w _ hw; rw [lr_mon_coeff]; simp [hw]
    · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hvBot_supp, hvBot_eq⟩)).elim
  have huKbot_ne : u * K_bot ≠ 0 := by
    intro h0
    rcases lr_noZeroDivisors u K_bot h0 with h | h
    · exact hu_ne h
    · exact hKbot_ne h
  obtain ⟨wBot, hwBot_supp⟩ := Finsupp.support_nonempty_iff.mpr (mt (lr_coeff_eq_zero_iff _).mp huKbot_ne)
  have hwBot_z : σ * wBot 2 = dMin := by
    obtain ⟨a, ha, b, hb, rfl⟩ := lr_support_mul u K_bot hwBot_supp
    obtain ⟨w, hw, hbw⟩ := lr_support_sum _ _ hb
    rw [lr_support_mon, Finset.mem_singleton] at hbw
    rw [hbw]
    have ha2 : a 2 = 0 := hu a ha
    have hw2 : σ * w 2 = dMin := (Finset.mem_filter.mp hw).2
    simp only [Pi.add_apply, ha2, zero_add, hw2]
  have hbot_eq : ((mon ![0, 0, σ] + u) * K).coeff wBot = (u * K_bot).coeff wBot := by
    rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mon_mul_apply]
    have hm0 : K.coeff (wBot - ![0, 0, σ]) = 0 := by
      apply Finsupp.notMem_support_iff.mp
      intro hmem
      have hge := (hK_le _ hmem).1
      simp only [Pi.sub_apply, vec3_2, mul_sub, hσ_mul, hwBot_z] at hge
      omega
    rw [hm0, zero_add, lr_mul_apply, lr_mul_apply]
    apply Finset.sum_congr rfl
    intro a ha
    congr 1
    have ha2 : a 2 = 0 := hu a ha
    have hw_sub : σ * (wBot - a) 2 = dMin := by
      simp only [Pi.sub_apply, ha2, sub_zero, hwBot_z]
    dsimp [K_bot]
    rw [lr_coeff_sum]
    by_cases hmem : wBot - a ∈ K.coeff.support
    · rw [Finset.sum_eq_single (wBot - a)]
      · rw [lr_mon_coeff_self]
        exact zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
      · intro w _ hw; rw [lr_mon_coeff]; simp [hw]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hmem, hw_sub⟩)).elim
    · rw [Finsupp.notMem_support_iff.mp hmem]
      symm
      apply Finset.sum_eq_zero
      intro w hw
      have hne : w ≠ wBot - a := fun h => hmem (h ▸ (Finset.mem_filter.mp hw).1)
      rw [lr_mon_coeff]; simp [hne]
  have hbot_ne : ((mon ![0, 0, σ] + u) * K).coeff wBot ≠ 0 := by
    rw [hbot_eq]; exact Finsupp.mem_support_iff.mp hwBot_supp
  have hbot_z0 : wBot 2 = 0 := hR _ (Finsupp.mem_support_iff.mpr (heq ▸ hbot_ne))
  have hdMin_val : dMin = 0 := by rw [← hwBot_z, hbot_z0, mul_zero]
  have hdMin_le_dMax : dMin ≤ dMax := Finset.min'_le Smax dMax (Finset.max'_mem Smax hSmax)
  omega

private noncomputable def embedXY : Polynomial P2 →+* LR :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom AddMonoidAlgebra.singleZeroRingHom (mon ![1, 0, 0]))
    (mon ![0, 1, 0])

private lemma embedXY_no_z (Q : Polynomial P2) :
    ∀ v ∈ (embedXY Q).coeff.support, v 2 = 0 := by
  have hP2 : ∀ p : P2, ∀ v ∈ (Polynomial.eval₂RingHom AddMonoidAlgebra.singleZeroRingHom
      (mon ![1, 0, 0]) p : LR).coeff.support, v 2 = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p1 p2 h1 h2 =>
      intro v hv
      rw [map_add] at hv
      rcases lr_support_add _ _ hv with hv1 | hv2
      · exact h1 v hv1
      · exact h2 v hv2
    | monomial n a =>
      intro v hv
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial] at hv
      have hpow : (mon ![1, 0, 0]) ^ n = mon ![(n : ℤ), 0, 0] := by
        rw [mon_pow]; congr 1; funext i; fin_cases i <;> simp [vec3_0, vec3_1, vec3_2]
      rw [hpow] at hv
      by_cases ha : a = 0
      · simp [ha, AddMonoidAlgebra.coeff_zero] at hv
      · have ha1 : a = 1 := zmod2_eq_one_of_ne_zero ha
        rw [ha1, map_one, one_mul, lr_support_mon, Finset.mem_singleton] at hv
        rw [hv]; rfl
  induction Q using Polynomial.induction_on' with
  | add q1 q2 h1 h2 =>
    intro v hv
    rw [map_add] at hv
    rcases lr_support_add _ _ hv with hv1 | hv2
    · exact h1 v hv1
    · exact h2 v hv2
  | monomial n p =>
    intro v hv
    unfold embedXY at hv
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial] at hv
    have hpow : (mon ![0, 1, 0]) ^ n = mon ![0, (n : ℤ), 0] := by
      rw [mon_pow]; congr 1; funext i; fin_cases i <;> simp [vec3_0, vec3_1, vec3_2]
    rw [hpow] at hv
    obtain ⟨a, ha, b, hb, rfl⟩ := lr_support_mul _ _ hv
    rw [lr_support_mon, Finset.mem_singleton] at hb
    rw [hb]
    simp only [Pi.add_apply, vec3_2, add_zero]
    exact hP2 p a ha

private lemma exists_shift_embedXY (r : LR) (hr : ∀ v ∈ r.coeff.support, v 2 = 0) :
    ∃ (kx ky : ℕ) (Q : Polynomial P2), mon ![(kx : ℤ), (ky : ℤ), 0] * r = embedXY Q := by
  let kx : ℕ := r.coeff.support.sup (fun v => (v 0).natAbs)
  let ky : ℕ := r.coeff.support.sup (fun v => (v 1).natAbs)
  let r' : LR := mon ![(kx : ℤ), (ky : ℤ), 0] * r
  have hr'_nonneg : ∀ v ∈ r'.coeff.support, 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 2 = 0 := by
    intro v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := lr_support_mul _ _ hv
    rw [lr_support_mon, Finset.mem_singleton] at ha
    have h0 : (b 0).natAbs ≤ kx := Finset.le_sup (f := fun w : HaahSite => (w 0).natAbs) hb
    have h1 : (b 1).natAbs ≤ ky := Finset.le_sup (f := fun w : HaahSite => (w 1).natAbs) hb
    have h2 : b 2 = 0 := hr b hb
    rw [ha]
    simp only [Pi.add_apply, vec3_0, vec3_1, vec3_2, zero_add, h2]
    refine ⟨?_, ?_, trivial⟩
    · rcases Int.natAbs_eq (b 0) with h | h <;> omega
    · rcases Int.natAbs_eq (b 1) with h | h <;> omega
  refine ⟨kx, ky, ∑ v ∈ r'.coeff.support, Polynomial.monomial (v 1).toNat (Polynomial.monomial (v 0).toNat 1), ?_⟩
  rw [map_sum]
  conv_lhs => rw [show mon ![(kx : ℤ), (ky : ℤ), 0] * r = r' from rfl, lr_sum_mon r']
  apply Finset.sum_congr rfl
  intro v hv
  obtain ⟨h0, h1, h2⟩ := hr'_nonneg v hv
  unfold embedXY
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
  have hxpow : (mon ![1, 0, 0]) ^ (v 0).toNat = mon ![((v 0).toNat : ℤ), 0, 0] := by
    rw [mon_pow]; congr 1; funext i; fin_cases i <;> simp [vec3_0, vec3_1, vec3_2]
  have hypow : (mon ![0, 1, 0]) ^ (v 1).toNat = mon ![0, ((v 1).toNat : ℤ), 0] := by
    rw [mon_pow]; congr 1; funext i; fin_cases i <;> simp [vec3_0, vec3_1, vec3_2]
  rw [map_one, one_mul, hxpow, hypow, mon_mul]
  congr 1
  funext i
  fin_cases i
  · simp [Int.toNat_of_nonneg h0]
  · simp [Int.toNat_of_nonneg h1]
  · simp [h2]

private lemma quadField_embedXY_eval {A B C : P2}
    (xK yK zK : (QuadField A B C)ˣ)
    (hx : (xK : QuadField A B C) = quadF (f2xOf Polynomial.X))
    (hy : (yK : QuadField A B C) = quadY A B C) (Q : Polynomial P2) :
    evalQuad xK yK zK (embedXY Q) = quadMk (Q.map f2xOf) := by
  induction Q using Polynomial.induction_on' with
  | add q1 q2 h1 h2 =>
    rw [map_add, map_add, Polynomial.map_add, map_add, h1, h2]
  | monomial n p =>
    unfold embedXY
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow,
      Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hYpow : (evalQuad xK yK zK (mon ![0, 1, 0])) ^ n = (quadY A B C) ^ n := by
      rw [evalQuad_mon]; simp [hy]
    have hYmk : quadMk (A := A) (B := B) (C := C) Polynomial.X = quadY A B C := by
      unfold quadMk; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have hCmk : quadMk (A := A) (B := B) (C := C) (Polynomial.C (f2xOf p)) = quadF (f2xOf p) := by
      unfold quadMk; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [hYpow, hYmk, hCmk]
    clear hCmk
    congr 1
    induction p using Polynomial.induction_on' with
    | add p1 p2 hp1 hp2 =>
      rw [Polynomial.coe_eval₂RingHom] at hp1 hp2 ⊢
      rw [Polynomial.eval₂_add, map_add, map_add, map_add, hp1, hp2]
    | monomial k a =>
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow,
        ← Polynomial.C_mul_X_pow_eq_monomial]
      have hXpow : (evalQuad xK yK zK (mon ![1, 0, 0])) ^ k = quadF (f2xOf Polynomial.X) ^ k := by
        rw [evalQuad_mon]; simp [hx]
      rw [hXpow]
      have ha_eq : evalQuad xK yK zK (AddMonoidAlgebra.singleZeroRingHom a) =
          quadF (f2xOf (Polynomial.C a)) := by
        rcases zmod2_eq_zero_or_one a with rfl | rfl
        · simp
        · simp only [map_one]
      rw [ha_eq]
      simp only [map_mul, map_pow]

private lemma quadField_embedXY_ker {A B C uA uB uC : P2} (hA : A ≠ 0)
    (_hno : ∀ p q : P2, q ≠ 0 → A * p ^ 2 + B * p * q + C * q ^ 2 ≠ 0)
    (hbez : uA * A + uB * B + uC * C = 1)
    (xK yK zK : (QuadField A B C)ˣ)
    (hx : (xK : QuadField A B C) = quadF (f2xOf Polynomial.X))
    (hy : (yK : QuadField A B C) = quadY A B C) (Q : Polynomial P2)
    (h0 : evalQuad xK yK zK (embedXY Q) = 0) :
    (Polynomial.C C + Polynomial.C B * Polynomial.X + Polynomial.C A * Polynomial.X ^ 2) ∣ Q := by
  rw [quadField_embedXY_eval xK yK zK hx hy] at h0
  have hdvd : quadPoly A B C ∣ Q.map f2xOf := quadMk_eq_zero_dvd hA _ h0
  obtain ⟨T, hT⟩ := hdvd
  -- Clear denominators of T : Polynomial F2x
  have hclear : ∃ (D : P2) (S : Polynomial P2), D ≠ 0 ∧ Polynomial.C (f2xOf D) * T = S.map f2xOf := by
    have hcoeff : ∀ k : ℕ, ∃ (n d : P2), d ≠ 0 ∧ T.coeff k = f2xOf n / f2xOf d := by
      intro k
      obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := P2) (T.coeff k)
      exact ⟨n, d, nonZeroDivisors.ne_zero hd, hnd.symm⟩
    choose n d hd_ne hTcoeff using hcoeff
    let D : P2 := ∏ k ∈ T.support, d k
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => hd_ne k)
    let S : Polynomial P2 := ∑ k ∈ T.support,
      Polynomial.monomial k (n k * ∏ j ∈ T.support.erase k, d j)
    refine ⟨D, S, hD_ne, ?_⟩
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    dsimp [S]
    rw [poly_p2_coeff_sum]
    by_cases hk : k ∈ T.support
    · rw [Finset.sum_eq_single k]
      · simp only [Polynomial.coeff_monomial, ↓reduceIte, Finsupp.single_eq_same]
        rw [hTcoeff k]
        have hD_split : D = d k * ∏ j ∈ T.support.erase k, d j :=
          (Finset.mul_prod_erase T.support d hk).symm
        rw [hD_split]
        simp only [f2xOf, map_mul]
        have hdk : algebraMap P2 F2x (d k) ≠ 0 :=
          fun h => hd_ne k (f2xOf_injective (by simpa [f2xOf] using h))
        field_simp [hdk]
      · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
      · intro hnot; exact (hnot hk).elim
    · rw [Finset.sum_eq_zero (fun j hj => by
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        simp [Polynomial.coeff_monomial, hjk]), map_zero]
      have hTk0 : T.coeff k = 0 := Finsupp.notMem_support_iff.mp hk
      rw [hTk0, mul_zero]
  obtain ⟨D, S, hD_ne, hDT⟩ := hclear
  have hH_map : (Polynomial.C C + Polynomial.C B * Polynomial.X + Polynomial.C A * Polynomial.X ^ 2).map f2xOf =
      quadPoly A B C := by
    unfold quadPoly
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
  have hmul_map : (Polynomial.C D * Q).map f2xOf =
      ((Polynomial.C C + Polynomial.C B * Polynomial.X + Polynomial.C A * Polynomial.X ^ 2) * S).map f2xOf := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, hH_map, ← hDT, hT]
    ring
  have hmul_P2 : Polynomial.C D * Q =
      (Polynomial.C C + Polynomial.C B * Polynomial.X + Polynomial.C A * Polynomial.X ^ 2) * S := by
    apply Polynomial.ext
    intro k
    apply f2xOf_injective
    have := congrArg (fun P => P.coeff k) hmul_map
    simp only [Polynomial.coeff_map] at this
    exact this
  exact primitive_dvd_of_mul_dvd hbez D.natDegree D Q S hD_ne le_rfl hmul_P2

-- ============================================================
-- Part 3b: Unified Ideal Theorem + Instantiations for Codes 1, 2, 3, 4
-- ============================================================

private lemma f2x_monomial_indep (e1 e2 e3 : ℤ)
    (h : (f2xOf Polynomial.X) ^ e1 * (f2xOf (Polynomial.X + 1)) ^ e2 *
      (f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1)) ^ e3 = 1) :
    e1 = 0 ∧ e2 = 0 ∧ e3 = 0 := by
  have hx0 : Polynomial.X ≠ (0 : P2) := Polynomial.X_ne_zero
  have hx1 : Polynomial.X + 1 ≠ (0 : P2) := by
    intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this
  have hx2 : Polynomial.X ^ 2 + Polynomial.X + 1 ≠ (0 : P2) := by
    intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this
  have hFx0 : f2xOf Polynomial.X ≠ 0 := fun h0 => hx0 (f2xOf_injective (by simpa [f2xOf] using h0))
  have hFx1 : f2xOf (Polynomial.X + 1) ≠ 0 := fun h0 => hx1 (f2xOf_injective (by simpa [f2xOf] using h0))
  have hFx2 : f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1) ≠ 0 :=
    fun h0 => hx2 (f2xOf_injective (by simpa [f2xOf] using h0))
  -- Split each integer exponent e into positive part e⁺ and negative part e⁻ (e = e⁺ - e⁻)
  let a1 : ℕ := e1.toNat
  let b1 : ℕ := (-e1).toNat
  let a2 : ℕ := e2.toNat
  let b2 : ℕ := (-e2).toNat
  let a3 : ℕ := e3.toNat
  let b3 : ℕ := (-e3).toNat
  have he1 : e1 = (a1 : ℤ) - (b1 : ℤ) := by dsimp [a1, b1]; omega
  have he2 : e2 = (a2 : ℤ) - (b2 : ℤ) := by dsimp [a2, b2]; omega
  have he3 : e3 = (a3 : ℤ) - (b3 : ℤ) := by dsimp [a3, b3]; omega
  have hpoly : (Polynomial.X : P2) ^ a1 * (Polynomial.X + 1) ^ a2 * (Polynomial.X ^ 2 + Polynomial.X + 1) ^ a3 =
      (Polynomial.X : P2) ^ b1 * (Polynomial.X + 1) ^ b2 * (Polynomial.X ^ 2 + Polynomial.X + 1) ^ b3 := by
    apply f2xOf_injective
    have hsplit : ∀ (r : F2x) (hr : r ≠ 0) (a b : ℕ), r ^ ((a : ℤ) - (b : ℤ)) = r ^ a / r ^ b := by
      intro r hr a b; rw [zpow_sub₀ hr, zpow_natCast, zpow_natCast]
    rw [he1, he2, he3, hsplit _ hFx0, hsplit _ hFx1, hsplit _ hFx2] at h
    have hd1 : f2xOf Polynomial.X ^ b1 ≠ 0 := pow_ne_zero _ hFx0
    have hd2 : f2xOf (Polynomial.X + 1) ^ b2 ≠ 0 := pow_ne_zero _ hFx1
    have hd3 : f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1) ^ b3 ≠ 0 := pow_ne_zero _ hFx2
    have hmul : (f2xOf Polynomial.X) ^ a1 * (f2xOf (Polynomial.X + 1)) ^ a2 *
        (f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1)) ^ a3 =
        (f2xOf Polynomial.X) ^ b1 * (f2xOf (Polynomial.X + 1)) ^ b2 *
        (f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1)) ^ b3 := by
      have h' := congrArg (· * ((f2xOf Polynomial.X) ^ b1 * (f2xOf (Polynomial.X + 1)) ^ b2 *
        (f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1)) ^ b3)) h
      field_simp [hd1, hd2, hd3] at h'
      linear_combination h'
    simpa [map_mul, map_pow] using hmul
  have hab1 : a1 = b1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (Polynomial.X : P2) ^ b1 = Polynomial.X ^ a1 * Polynomial.X ^ (b1 - a1) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [hpow, mul_assoc, mul_assoc] at hpoly
      have hcan := mul_left_cancel₀ (pow_ne_zero a1 hx0) (by simpa [mul_assoc] using hpoly)
      have hev := congrArg (Polynomial.eval 0) hcan
      have hpos : 0 < b1 - a1 := by omega
      simp [zero_pow hpos.ne'] at hev
    · have hpow : (Polynomial.X : P2) ^ a1 = Polynomial.X ^ b1 * Polynomial.X ^ (a1 - b1) := by
        rw [← pow_add, Nat.add_sub_cancel' hgt.le]
      rw [hpow, mul_assoc, mul_assoc] at hpoly
      have hcan := mul_left_cancel₀ (pow_ne_zero b1 hx0) (by simpa [mul_assoc] using hpoly)
      have hev := congrArg (Polynomial.eval 0) hcan
      have hpos : 0 < a1 - b1 := by omega
      simp [zero_pow hpos.ne'] at hev
  rw [hab1] at hpoly
  have hpoly2 : (Polynomial.X + 1 : P2) ^ a2 * (Polynomial.X ^ 2 + Polynomial.X + 1) ^ a3 =
      (Polynomial.X + 1 : P2) ^ b2 * (Polynomial.X ^ 2 + Polynomial.X + 1) ^ b3 := by
    apply mul_left_cancel₀ (pow_ne_zero b1 hx0)
    simpa [mul_assoc] using hpoly
  have hab2 : a2 = b2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (Polynomial.X + 1 : P2) ^ b2 = (Polynomial.X + 1) ^ a2 * (Polynomial.X + 1) ^ (b2 - a2) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [hpow, mul_assoc] at hpoly2
      have hcan := mul_left_cancel₀ (pow_ne_zero a2 hx1) hpoly2
      have hev := congrArg (Polynomial.eval (1 : ZMod 2)) hcan
      have hpos : 0 < b2 - a2 := by omega
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h111 : (1 : ZMod 2) ^ 2 + 1 + 1 = 1 := by decide
      simp [h11, h111, zero_pow hpos.ne'] at hev
    · have hpow : (Polynomial.X + 1 : P2) ^ a2 = (Polynomial.X + 1) ^ b2 * (Polynomial.X + 1) ^ (a2 - b2) := by
        rw [← pow_add, Nat.add_sub_cancel' hgt.le]
      rw [hpow, mul_assoc] at hpoly2
      have hcan := mul_left_cancel₀ (pow_ne_zero b2 hx1) hpoly2
      have hev := congrArg (Polynomial.eval (1 : ZMod 2)) hcan
      have hpos : 0 < a2 - b2 := by omega
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h111 : (1 : ZMod 2) ^ 2 + 1 + 1 = 1 := by decide
      simp [h11, h111, zero_pow hpos.ne'] at hev
  rw [hab2] at hpoly2
  have hpoly3 : (Polynomial.X ^ 2 + Polynomial.X + 1 : P2) ^ a3 =
      (Polynomial.X ^ 2 + Polynomial.X + 1 : P2) ^ b3 :=
    mul_left_cancel₀ (pow_ne_zero b2 hx1) hpoly2
  have hdeg2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : P2).natDegree = 2 := by
    have h1 : (Polynomial.X + 1 : P2).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    have h2 : (Polynomial.X ^ 2 : P2).natDegree = 2 := Polynomial.natDegree_X_pow 2
    have hlt : (Polynomial.X + 1 : P2).natDegree < (Polynomial.X ^ 2 : P2).natDegree := by omega
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h2]
  have hmonic2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : P2).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg2]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have hab3 : a3 = b3 := by
    have h1 := congrArg Polynomial.natDegree hpoly3
    rw [hmonic2.natDegree_pow, hmonic2.natDegree_pow, hdeg2] at h1
    omega
  omega

-- Helper: prove no root for the 5 quadratics H1, H2, H3, H4, H4_swap
private lemma p2_eval_zero_dvd_X {p : P2} (hp : p.eval 0 = 0) : Polynomial.X ∣ p := by
  simpa using Polynomial.dvd_iff_isRoot.mpr hp

private lemma p2_natDegree_sq (p : P2) : (p ^ 2).natDegree = 2 * p.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [sq, Polynomial.natDegree_mul hp hp, two_mul]

private lemma p2_leadingCoeff_eq_one {p : P2} (hp : p ≠ 0) : p.leadingCoeff = 1 :=
  zmod2_eq_one_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)

private lemma p2_noZero_strong {A B C : P2}
    (hstep : ∀ p q : P2, q ≠ 0 → A * p ^ 2 + B * p * q + C * q ^ 2 = 0 →
      (∃ r : P2, r.natDegree ≥ 1 ∧ r ∣ p ∧ r ∣ q) ∨ False) :
    ∀ p q : P2, q ≠ 0 → A * p ^ 2 + B * p * q + C * q ^ 2 ≠ 0 := by
  suffices h : ∀ (n : ℕ) (p q : P2), q.natDegree ≤ n → q ≠ 0 →
      A * p ^ 2 + B * p * q + C * q ^ 2 ≠ 0 by
    intro p q hq; exact h q.natDegree p q le_rfl hq
  intro n
  induction n with
  | zero =>
    intro p q hqn hq heq
    rcases hstep p q hq heq with ⟨r, hr_deg, _, hrq⟩ | hF
    · obtain ⟨q', hq'⟩ := hrq
      have hq'0 : q' ≠ 0 := fun h => hq (by rw [hq', h, mul_zero])
      have hr0 : r ≠ 0 := fun h => by rw [h] at hr_deg; simp at hr_deg
      have hd := Polynomial.natDegree_mul hr0 hq'0
      rw [← hq'] at hd
      omega
    · exact hF
  | succ n ih =>
    intro p q hqn hq heq
    rcases hstep p q hq heq with ⟨r, hr_deg, hrp, hrq⟩ | hF
    · obtain ⟨p', hp'⟩ := hrp
      obtain ⟨q', hq'⟩ := hrq
      have hr0 : r ≠ 0 := fun h => by rw [h] at hr_deg; simp at hr_deg
      have hq'0 : q' ≠ 0 := fun h => hq (by rw [hq', h, mul_zero])
      have hd := Polynomial.natDegree_mul hr0 hq'0
      rw [← hq'] at hd
      have hq'_le : q'.natDegree ≤ n := by omega
      have heq' : A * p' ^ 2 + B * p' * q' + C * q' ^ 2 = 0 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hr0)
        rw [mul_zero, ← heq, hp', hq']; ring
      exact ih p' q' hq'_le hq'0 heq'
    · exact hF

private lemma H1_no_root : ∀ p q : P2, q ≠ 0 →
    (Polynomial.X ^ 2 + Polynomial.X + 1) * p ^ 2 +
      (Polynomial.X ^ 2 + Polynomial.X) * p * q + Polynomial.X ^ 2 * q ^ 2 ≠ 0 := by
  apply p2_noZero_strong
  intro p q hq heq
  by_cases hp0 : p = 0
  · subst hp0; simp at heq
    exact Or.inr (hq heq)
  · have hpx : Polynomial.X ∣ p := by
      apply p2_eval_zero_dvd_X
      have h0 := congrArg (Polynomial.eval 0) heq
      simp at h0
      exact h0
    obtain ⟨p1, hp1⟩ := hpx
    have hp1_ne : p1 ≠ 0 := fun h => hp0 (by rw [hp1, h, mul_zero])
    have heq1 : (Polynomial.X ^ 2 + Polynomial.X + 1) * p1 ^ 2 +
        (Polynomial.X + 1) * p1 * q + q ^ 2 = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_ne_zero : (Polynomial.X : P2) ≠ 0))
      rw [mul_zero, ← heq, hp1]; ring
    let d1 := p1.natDegree
    let d2 := q.natDegree
    have hdegA : ((Polynomial.X ^ 2 + Polynomial.X + 1) * p1 ^ 2).natDegree = 2 + 2 * d1 := by
      have hX2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : P2) ≠ 0 := by
        intro h; have := congrArg (Polynomial.eval 0) h; simp at this
      have hX2d : (Polynomial.X ^ 2 + Polynomial.X + 1 : P2).natDegree = 2 := by
        rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow 2
        · exact (Polynomial.natDegree_add_le _ _).trans_lt (by simp)
      rw [Polynomial.natDegree_mul hX2 (pow_ne_zero 2 hp1_ne), hX2d, p2_natDegree_sq]
    have hdegB : ((Polynomial.X + 1) * p1 * q).natDegree = 1 + d1 + d2 := by
      have hX1 : (Polynomial.X + 1 : P2) ≠ 0 := by
        intro h; have := congrArg (Polynomial.eval 0) h; simp at this
      have hX1d : (Polynomial.X + 1 : P2).natDegree = 1 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X]
      rw [Polynomial.natDegree_mul (mul_ne_zero hX1 hp1_ne) hq,
        Polynomial.natDegree_mul hX1 hp1_ne, hX1d]
    have hdegC : (q ^ 2).natDegree = 2 * d2 := p2_natDegree_sq q
    right
    by_cases hcmp : d2 = d1 + 1
    · -- All three have exact degree 2 + 2 * d1, so leading coeffs sum to 1 + 1 + 1 = 1 ≠ 0!
      have hc := congrArg (fun P : P2 => P.coeff (2 + 2 * d1)) heq1
      simp only [Polynomial.coeff_add, Polynomial.coeff_zero] at hc
      have hcA : ((Polynomial.X ^ 2 + Polynomial.X + 1) * p1 ^ 2).coeff (2 + 2 * d1) = 1 := by
        rw [← hdegA]; exact p2_leadingCoeff_eq_one (mul_ne_zero (by
          intro h; have := congrArg (Polynomial.eval 0) h; simp at this) (pow_ne_zero 2 hp1_ne))
      have hcB : ((Polynomial.X + 1) * p1 * q).coeff (2 + 2 * d1) = 1 := by
        have hEq : 2 + 2 * d1 = ((Polynomial.X + 1) * p1 * q).natDegree := by omega
        rw [hEq]; exact p2_leadingCoeff_eq_one (mul_ne_zero (mul_ne_zero (by
          intro h; have := congrArg (Polynomial.eval 0) h; simp at this) hp1_ne) hq)
      have hcC : (q ^ 2).coeff (2 + 2 * d1) = 1 := by
        have hEq : 2 + 2 * d1 = (q ^ 2).natDegree := by omega
        rw [hEq]; exact p2_leadingCoeff_eq_one (pow_ne_zero 2 hq)
      rw [hcA, hcB, hcC] at hc
      exact absurd hc (by decide)
    · rcases lt_or_gt_of_ne hcmp with hlt | hgt
      · -- 2 + 2*d1 strictly dominates 1 + d1 + d2 and 2*d2
        have hc := congrArg (fun P : P2 => P.coeff (2 + 2 * d1)) heq1
        simp only [Polynomial.coeff_add, Polynomial.coeff_zero] at hc
        have hcA : ((Polynomial.X ^ 2 + Polynomial.X + 1) * p1 ^ 2).coeff (2 + 2 * d1) = 1 := by
          rw [← hdegA]; exact p2_leadingCoeff_eq_one (mul_ne_zero (by
            intro h; have := congrArg (Polynomial.eval 0) h; simp at this) (pow_ne_zero 2 hp1_ne))
        have hcB : ((Polynomial.X + 1) * p1 * q).coeff (2 + 2 * d1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hcC : (q ^ 2).coeff (2 + 2 * d1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hcA, hcB, hcC] at hc; simp at hc
      · -- 2*d2 strictly dominates 2 + 2*d1 and 1 + d1 + d2
        have hc := congrArg (fun P : P2 => P.coeff (2 * d2)) heq1
        simp only [Polynomial.coeff_add, Polynomial.coeff_zero] at hc
        have hcA : ((Polynomial.X ^ 2 + Polynomial.X + 1) * p1 ^ 2).coeff (2 * d2) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hcB : ((Polynomial.X + 1) * p1 * q).coeff (2 * d2) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hcC : (q ^ 2).coeff (2 * d2) = 1 := by
          rw [← hdegC]; exact p2_leadingCoeff_eq_one (pow_ne_zero 2 hq)
        rw [hcA, hcB, hcC] at hc; simp at hc

private lemma H2_no_root : ∀ p q : P2, q ≠ 0 →
    (Polynomial.X ^ 2 + 1) * p ^ 2 + 1 * p * q +
      (Polynomial.X ^ 2 + Polynomial.X + 1) * q ^ 2 ≠ 0 := by
  apply p2_noZero_strong
  intro p q _ heq
  have h0 := congrArg (Polynomial.eval 0) heq
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add,
    one_mul] at h0
  have hpq : p.eval 0 = 0 ∧ q.eval 0 = 0 := by
    rcases zmod2_eq_zero_or_one (p.eval 0) with hp | hp <;>
      rcases zmod2_eq_zero_or_one (q.eval 0) with hq' | hq' <;>
      simp [hp, hq'] at h0 ⊢
    exact absurd h0 (by decide)
  left
  exact ⟨Polynomial.X, by simp, p2_eval_zero_dvd_X hpq.1, p2_eval_zero_dvd_X hpq.2⟩

private lemma H3_no_root : ∀ p q : P2, q ≠ 0 →
    (Polynomial.X ^ 2 + Polynomial.X + 1) * p ^ 2 +
      (Polynomial.X ^ 2 + Polynomial.X + 1) * p * q +
      (Polynomial.X ^ 2 + Polynomial.X) * q ^ 2 ≠ 0 := by
  apply p2_noZero_strong
  intro p q hq heq
  right
  by_cases hp0 : p = 0
  · subst hp0; simp at heq
    have hne : (Polynomial.X ^ 2 + Polynomial.X : P2) ≠ 0 := by
      intro h; have := congrArg (fun P : P2 => P.coeff 1) h; simp at this
    exact heq.elim hne hq
  · have hX2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : P2) ≠ 0 := by
      intro h; have := congrArg (Polynomial.eval 0) h; simp at this
    have hX2d : (Polynomial.X ^ 2 + Polynomial.X + 1 : P2).natDegree = 2 := by
      rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 2
      · exact (Polynomial.natDegree_add_le _ _).trans_lt (by simp)
    have hX1 : (Polynomial.X ^ 2 + Polynomial.X : P2) ≠ 0 := by
      intro h; have := congrArg (fun P : P2 => P.coeff 1) h; simp at this
    have hX1d : (Polynomial.X ^ 2 + Polynomial.X : P2).natDegree = 2 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
    let d1 := p.natDegree
    let d2 := q.natDegree
    have hdegA : ((Polynomial.X ^ 2 + Polynomial.X + 1) * p ^ 2).natDegree = 2 + 2 * d1 := by
      rw [Polynomial.natDegree_mul hX2 (pow_ne_zero 2 hp0), hX2d, p2_natDegree_sq]
    have hdegB : ((Polynomial.X ^ 2 + Polynomial.X + 1) * p * q).natDegree = 2 + d1 + d2 := by
      rw [Polynomial.natDegree_mul (mul_ne_zero hX2 hp0) hq,
        Polynomial.natDegree_mul hX2 hp0, hX2d]
    have hdegC : ((Polynomial.X ^ 2 + Polynomial.X) * q ^ 2).natDegree = 2 + 2 * d2 := by
      rw [Polynomial.natDegree_mul hX1 (pow_ne_zero 2 hq), hX1d, p2_natDegree_sq]
    by_cases hcmp : d1 = d2
    · have hc := congrArg (fun P : P2 => P.coeff (2 + 2 * d1)) heq
      simp only [Polynomial.coeff_add, Polynomial.coeff_zero] at hc
      have hcA : ((Polynomial.X ^ 2 + Polynomial.X + 1) * p ^ 2).coeff (2 + 2 * d1) = 1 := by
        rw [← hdegA]; exact p2_leadingCoeff_eq_one (mul_ne_zero hX2 (pow_ne_zero 2 hp0))
      have hcB : ((Polynomial.X ^ 2 + Polynomial.X + 1) * p * q).coeff (2 + 2 * d1) = 1 := by
        have hEq : 2 + 2 * d1 = ((Polynomial.X ^ 2 + Polynomial.X + 1) * p * q).natDegree := by omega
        rw [hEq]; exact p2_leadingCoeff_eq_one (mul_ne_zero (mul_ne_zero hX2 hp0) hq)
      have hcC : ((Polynomial.X ^ 2 + Polynomial.X) * q ^ 2).coeff (2 + 2 * d1) = 1 := by
        have hEq : 2 + 2 * d1 = ((Polynomial.X ^ 2 + Polynomial.X) * q ^ 2).natDegree := by omega
        rw [hEq]; exact p2_leadingCoeff_eq_one (mul_ne_zero hX1 (pow_ne_zero 2 hq))
      rw [hcA, hcB, hcC] at hc
      exact absurd hc (by decide)
    · rcases lt_or_gt_of_ne hcmp with hlt | hgt
      · have hc := congrArg (fun P : P2 => P.coeff (2 + 2 * d2)) heq
        simp only [Polynomial.coeff_add, Polynomial.coeff_zero] at hc
        have hcA : ((Polynomial.X ^ 2 + Polynomial.X + 1) * p ^ 2).coeff (2 + 2 * d2) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hcB : ((Polynomial.X ^ 2 + Polynomial.X + 1) * p * q).coeff (2 + 2 * d2) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hcC : ((Polynomial.X ^ 2 + Polynomial.X) * q ^ 2).coeff (2 + 2 * d2) = 1 := by
          rw [← hdegC]; exact p2_leadingCoeff_eq_one (mul_ne_zero hX1 (pow_ne_zero 2 hq))
        rw [hcA, hcB, hcC] at hc; simp at hc
      · have hc := congrArg (fun P : P2 => P.coeff (2 + 2 * d1)) heq
        simp only [Polynomial.coeff_add, Polynomial.coeff_zero] at hc
        have hcA : ((Polynomial.X ^ 2 + Polynomial.X + 1) * p ^ 2).coeff (2 + 2 * d1) = 1 := by
          rw [← hdegA]; exact p2_leadingCoeff_eq_one (mul_ne_zero hX2 (pow_ne_zero 2 hp0))
        have hcB : ((Polynomial.X ^ 2 + Polynomial.X + 1) * p * q).coeff (2 + 2 * d1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hcC : ((Polynomial.X ^ 2 + Polynomial.X) * q ^ 2).coeff (2 + 2 * d1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hcA, hcB, hcC] at hc; simp at hc

private lemma H4_no_root : ∀ p q : P2, q ≠ 0 →
    Polynomial.X ^ 2 * p ^ 2 + (Polynomial.X + 1) * p * q + Polynomial.X ^ 2 * q ^ 2 ≠ 0 := by
  apply p2_noZero_strong
  intro p q _ heq
  have h1 : (p + q).eval (1 : ZMod 2) = 0 := by
    have hev := congrArg (Polynomial.eval (1 : ZMod 2)) heq
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_zero, one_pow, one_mul, h11, zero_mul, add_zero] at hev ⊢
    rcases zmod2_eq_zero_or_one (p.eval 1) with hp | hp <;>
      rcases zmod2_eq_zero_or_one (q.eval 1) with hq' | hq' <;>
      simp [hp, hq'] at hev ⊢
    exact h11
  have hdvd1 : Polynomial.X + 1 ∣ p + q := by
    have hsub : Polynomial.X - Polynomial.C (1 : ZMod 2) = Polynomial.X + 1 := by
      have hneg : (-1 : P2) = 1 := by rw [neg_eq_iff_add_eq_zero]; exact p2_add_self 1
      rw [map_one, sub_eq_add_neg, hneg]
    rw [← hsub]
    exact Polynomial.dvd_iff_isRoot.mpr h1
  obtain ⟨r, hr⟩ := hdvd1
  have hsq : Polynomial.X ^ 2 * (p + q) ^ 2 = (Polynomial.X + 1) * p * q := by
    have hadd : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
      have h2 : p * q + p * q = 0 := p2_add_self (p * q)
      linear_combination h2
    have h2 : (Polynomial.X + 1) * p * q + (Polynomial.X + 1) * p * q = 0 := p2_add_self _
    rw [hadd]
    linear_combination heq - h2
  rw [hr, mul_pow, sq (Polynomial.X + 1)] at hsq
  have hX1ne : (Polynomial.X + 1 : P2) ≠ 0 := by
    intro h; have := congrArg (Polynomial.eval 0) h; simp at this
  have hcan : (Polynomial.X + 1) * (Polynomial.X ^ 2 * r ^ 2) = p * q := by
    apply mul_left_cancel₀ hX1ne
    linear_combination hsq
  have hpq1 : p.eval (1 : ZMod 2) = 0 ∧ q.eval (1 : ZMod 2) = 0 := by
    have hev := congrArg (Polynomial.eval (1 : ZMod 2)) hcan
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X,
      h11, zero_mul] at hev
    have hpq0 : p.eval 1 = 0 ∨ q.eval 1 = 0 := mul_eq_zero.mp hev.symm
    rcases hpq0 with hp1 | hq1
    · refine ⟨hp1, ?_⟩
      simp only [Polynomial.eval_add, hp1, zero_add] at h1; exact h1
    · refine ⟨?_, hq1⟩
      simp only [Polynomial.eval_add, hq1, add_zero] at h1; exact h1
  have hdvd_sub : Polynomial.X - Polynomial.C (1 : ZMod 2) = Polynomial.X + 1 := by
    have hneg : (-1 : P2) = 1 := by rw [neg_eq_iff_add_eq_zero]; exact p2_add_self 1
    rw [map_one, sub_eq_add_neg, hneg]
  left
  refine ⟨Polynomial.X + 1, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X]
  · rw [← hdvd_sub]; exact Polynomial.dvd_iff_isRoot.mpr hpq1.1
  · rw [← hdvd_sub]; exact Polynomial.dvd_iff_isRoot.mpr hpq1.2

private lemma H4_swap_no_root : ∀ p q : P2, q ≠ 0 →
    (Polynomial.X ^ 2 + 1) * p ^ 2 + Polynomial.X * p * q + Polynomial.X * q ^ 2 ≠ 0 := by
  apply p2_noZero_strong
  intro p q _ heq
  have hp0 : p.eval 0 = 0 := by
    have h0 := congrArg (Polynomial.eval 0) heq
    simp at h0
    exact h0
  obtain ⟨p1, hp1⟩ := p2_eval_zero_dvd_X hp0
  have heq1 : Polynomial.X * (Polynomial.X ^ 2 + 1) * p1 ^ 2 +
      Polynomial.X * p1 * q + q ^ 2 = 0 := by
    apply mul_left_cancel₀ (Polynomial.X_ne_zero : (Polynomial.X : P2) ≠ 0)
    rw [mul_zero, ← heq, hp1]; ring
  have hq0 : q.eval 0 = 0 := by
    have h0 := congrArg (Polynomial.eval 0) heq1
    simp at h0
    exact h0
  left
  exact ⟨Polynomial.X, by simp, p2_eval_zero_dvd_X hp0, p2_eval_zero_dvd_X hq0⟩

-- Unified Algebraic Properties of a Cubic Code Ideal I = Ideal.span {f, g}
private structure CubicIdealProps (f g : LR) : Prop where
  isPrime : ∀ a b : LR, a * b ∈ Ideal.span ({f, g} : Set LR) →
    a ∈ Ideal.span ({f, g} : Set LR) ∨ b ∈ Ideal.span ({f, g} : Set LR)
  exact : ∀ p q : LR, f * p + g * q = 0 → ∃ h : LR, p = g * h ∧ q = f * h
  noBinom : ∀ d : HaahSite, mon d + 1 ∈ Ideal.span ({f, g} : Set LR) → d = 0

private lemma cubicIdealProps_swap {f g : LR} (h : CubicIdealProps f g) : CubicIdealProps g f := by
  have hset : ({g, f} : Set LR) = {f, g} := Set.pair_comm g f
  refine ⟨by rw [hset]; exact h.isPrime, ?_, by rw [hset]; exact h.noBinom⟩
  intro p q hpq
  obtain ⟨h0, h1, h2⟩ := h.exact q p (by rw [add_comm]; exact hpq)
  exact ⟨h0, h2, h1⟩

private lemma cubicIdealProps_invHom {f g : LR} (h : CubicIdealProps f g) :
    CubicIdealProps (invHom f) (invHom g) := by
  have hmem : ∀ a : LR, a ∈ Ideal.span ({invHom f, invHom g} : Set LR) ↔
      invHom a ∈ Ideal.span ({f, g} : Set LR) := by
    intro a
    rw [Ideal.mem_span_pair, Ideal.mem_span_pair]
    constructor
    · rintro ⟨p, q, hpq⟩
      refine ⟨invHom p, invHom q, ?_⟩
      have := congrArg invHom hpq
      simpa [map_add, map_mul, invHom_invHom] using this
    · rintro ⟨p, q, hpq⟩
      refine ⟨invHom p, invHom q, ?_⟩
      have := congrArg invHom hpq
      simpa [map_add, map_mul, invHom_invHom] using this
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    rw [hmem, map_mul] at hab
    rw [hmem, hmem]
    exact h.isPrime (invHom a) (invHom b) hab
  · intro p q hpq
    have h1 := congrArg invHom hpq
    simp only [map_add, map_mul, map_zero, invHom_invHom] at h1
    obtain ⟨h0, hp0, hq0⟩ := h.exact (invHom p) (invHom q) h1
    refine ⟨invHom h0, ?_, ?_⟩
    · have := congrArg invHom hp0; simpa [map_mul, invHom_invHom] using this
    · have := congrArg invHom hq0; simpa [map_mul, invHom_invHom] using this
  · intro d hd
    rw [hmem, map_add, invHom_mon, map_one] at hd
    have h0 := h.noBinom (-d) hd
    exact neg_eq_zero.mp h0

private lemma build_cubicIdealProps {f g : LR} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {m_f m_g m_H : HaahSite} {u w : LR}
    {A B C uA uB uC : P2}
    (hA : A ≠ 0)
    (hno : ∀ p q : P2, q ≠ 0 → A * p ^ 2 + B * p * q + C * q ^ 2 ≠ 0)
    (hbez : uA * A + uB * B + uC * C = 1)
    (hu_noz : ∀ v ∈ u.coeff.support, v 2 = 0)
    (hu_ne : u ≠ 0)
    (hf_eq : f = mon m_f * (mon ![0, 0, σ] + u))
    (hH_eq : mon m_g * g + w * f =
      mon m_H * embedXY (Polynomial.C C + Polynomial.C B * Polynomial.X + Polynomial.C A * Polynomial.X ^ 2))
    (xK yK zK : (QuadField A B C)ˣ)
    (hxK : (xK : QuadField A B C) = quadF (f2xOf Polynomial.X))
    (hyK : (yK : QuadField A B C) = quadY A B C)
    (hf_kill : evalQuad xK yK zK f = 0)
    (hg_kill : evalQuad xK yK zK g = 0)
    (hmon_indep : ∀ d : HaahSite, evalQuad xK yK zK (mon d) = 1 → d = 0) :
    CubicIdealProps f g := by
  let ψ : LR →+* QuadField A B C := evalQuad xK yK zK
  let HP2 : Polynomial P2 := Polynomial.C C + Polynomial.C B * Polynomial.X + Polynomial.C A * Polynomial.X ^ 2
  let I := Ideal.span ({f, g} : Set LR)
  have hf_mem : f ∈ I := Ideal.subset_span (Set.mem_insert f {g})
  have hg_mem : g ∈ I := Ideal.subset_span (Set.mem_insert_of_mem f (Set.mem_singleton g))
  have hlin_mem : mon ![0, 0, σ] + u ∈ I := by
    have : mon ![0, 0, σ] + u = mon (-m_f) * f := by
      rw [hf_eq, ← mul_assoc, mon_inv_mul, one_mul]
    rw [this]; exact Ideal.mul_mem_left I _ hf_mem
  have hH_mem : embedXY HP2 ∈ I := by
    have : embedXY HP2 = mon (-m_H) * (mon m_g * g + w * f) := by
      rw [hH_eq, ← mul_assoc, mon_inv_mul, one_mul]
    rw [this]
    exact Ideal.mul_mem_left I _ (Ideal.add_mem I (Ideal.mul_mem_left I _ hg_mem)
      (Ideal.mul_mem_left I _ hf_mem))
  have hker : ∀ P : LR, P ∈ I ↔ ψ P = 0 := by
    intro P
    constructor
    · intro hP
      rw [Ideal.mem_span_pair] at hP
      obtain ⟨p, q, rfl⟩ := hP
      simp only [map_add, map_mul, ψ, hf_kill, hg_kill, mul_zero, add_zero]
    · intro hP0
      obtain ⟨N, q, r, hr_noz, hred⟩ := lr_z_reduce hσ u hu_noz P
      have hlin_kill : ψ (mon ![0, 0, σ] + u) = 0 := by
        have : mon ![0, 0, σ] + u = mon (-m_f) * f := by
          rw [hf_eq, ← mul_assoc, mon_inv_mul, one_mul]
        rw [this, map_mul, show ψ f = 0 from hf_kill, mul_zero]
      have hr0 : ψ r = 0 := by
        have h1 := congrArg ψ hred
        rw [map_mul, map_add, map_mul, hP0, mul_zero, hlin_kill, zero_mul, zero_add] at h1
        exact h1.symm
      obtain ⟨kx, ky, Q, hQ⟩ := exists_shift_embedXY r hr_noz
      have hQ0 : ψ (embedXY Q) = 0 := by
        rw [← hQ, map_mul, hr0, mul_zero]
      obtain ⟨S, hQS⟩ := quadField_embedXY_ker hA hno hbez xK yK zK hxK hyK Q hQ0
      have hr_mem : r ∈ I := by
        have h1 : mon ![(kx : ℤ), (ky : ℤ), 0] * r = embedXY HP2 * embedXY S := by
          rw [hQ, hQS, map_mul]
        have h2 : r = mon (-![(kx : ℤ), (ky : ℤ), 0]) * (embedXY HP2 * embedXY S) := by
          rw [← h1, ← mul_assoc, mon_inv_mul, one_mul]
        rw [h2]
        exact Ideal.mul_mem_left I _ (Ideal.mul_mem_right _ I hH_mem)
      have hP_mem : mon (N • ![0, 0, σ]) * P ∈ I := by
        rw [hred]
        exact Ideal.add_mem I (Ideal.mul_mem_right _ I hlin_mem) hr_mem
      have hP_eq : P = mon (-(N • ![0, 0, σ])) * (mon (N • ![0, 0, σ]) * P) := by
        rw [← mul_assoc, mon_inv_mul, one_mul]
      rw [hP_eq]
      exact Ideal.mul_mem_left I _ hP_mem
  have hH_ne : embedXY HP2 ≠ 0 := by
    intro h0
    have hcoeff2 : ∃ v : HaahSite, (embedXY HP2).coeff v ≠ 0 := by
      have hA_supp : A.support.Nonempty := Polynomial.support_nonempty.mpr hA
      obtain ⟨k, hk⟩ := hA_supp
      refine ⟨![(k : ℤ), 2, 0], ?_⟩
      have hC_noz2 : ∀ (p : P2) (m : ℕ), m ≠ 2 →
          (embedXY (Polynomial.C p * Polynomial.X ^ m)).coeff ![(k : ℤ), 2, 0] = 0 := by
        intro p m hm
        unfold embedXY
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_pow, Polynomial.eval₂_X]
        have hYpow : (mon ![0, 1, 0]) ^ m = mon ![0, (m : ℤ), 0] := by
          rw [mon_pow]; congr 1; funext i; fin_cases i <;> simp [vec3_0, vec3_1, vec3_2]
        rw [hYpow, mul_comm, mon_mul_apply]
        have hnot : ![(k : ℤ), 2, 0] - ![0, (m : ℤ), 0] ∉
            (Polynomial.eval₂RingHom AddMonoidAlgebra.singleZeroRingHom (mon ![1, 0, 0]) p : LR).coeff.support := by
          intro hmem
          have h1 : ∀ q : P2, ∀ v ∈ (Polynomial.eval₂RingHom AddMonoidAlgebra.singleZeroRingHom
              (mon ![1, 0, 0]) q : LR).coeff.support, v 1 = 0 := by
            intro q
            induction q using Polynomial.induction_on' with
            | add q1 q2 h1 h2 =>
              intro v hv; rw [map_add] at hv
              rcases lr_support_add _ _ hv with hv1 | hv2
              · exact h1 v hv1
              · exact h2 v hv2
            | monomial n a =>
              intro v hv
              simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial] at hv
              have hXpow : (mon ![1, 0, 0]) ^ n = mon ![(n : ℤ), 0, 0] := by
                rw [mon_pow]; congr 1; funext i; fin_cases i <;> simp [vec3_0, vec3_1, vec3_2]
              rw [hXpow] at hv
              by_cases ha : a = 0
              · simp [ha, AddMonoidAlgebra.coeff_zero] at hv
              · have ha1 : a = 1 := zmod2_eq_one_of_ne_zero ha
                rw [ha1, map_one, one_mul, lr_support_mon, Finset.mem_singleton] at hv
                rw [hv]; rfl
          have hy0 := h1 p _ hmem
          simp at hy0
          omega
        exact Finsupp.notMem_support_iff.mp hnot
      have hterm0 : (embedXY (Polynomial.C C)).coeff ![(k : ℤ), 2, 0] = 0 := by
        simpa using hC_noz2 C 0 (by norm_num)
      have hterm1 : (embedXY (Polynomial.C B * Polynomial.X)).coeff ![(k : ℤ), 2, 0] = 0 := by
        simpa using hC_noz2 B 1 (by norm_num)
      have hterm2 : (embedXY (Polynomial.C A * Polynomial.X ^ 2)).coeff ![(k : ℤ), 2, 0] = A.coeff k := by
        unfold embedXY
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_pow, Polynomial.eval₂_X]
        have hY2 : (mon ![0, 1, 0]) ^ 2 = mon ![0, 2, 0] := by
          rw [sq, mon_mul]; congr 1; funext i; fin_cases i <;> decide
        rw [hY2, mul_comm, mon_mul_apply]
        have hsub : ![(k : ℤ), 2, 0] - ![0, 2, 0] = ![(k : ℤ), 0, 0] := by
          funext i; fin_cases i <;> simp
        rw [hsub]
        have heval_k : ∀ q : P2,
            (Polynomial.eval₂RingHom AddMonoidAlgebra.singleZeroRingHom (mon ![1, 0, 0]) q : LR).coeff
              ![(k : ℤ), 0, 0] = q.coeff k := by
          intro q
          induction q using Polynomial.induction_on' with
          | add q1 q2 h1 h2 =>
            rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2, Polynomial.coeff_add]
          | monomial n a =>
            simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
            have hXpow : (mon ![1, 0, 0]) ^ n = mon ![(n : ℤ), 0, 0] := by
              rw [mon_pow]; congr 1; funext i; fin_cases i <;> simp [vec3_0, vec3_1, vec3_2]
            rw [hXpow]
            by_cases ha : a = 0
            · simp [ha, AddMonoidAlgebra.coeff_zero]
            · have ha1 : a = 1 := zmod2_eq_one_of_ne_zero ha
              rw [ha1, map_one, one_mul, lr_mon_coeff, Polynomial.coeff_monomial]
              by_cases hnk : n = k
              · subst hnk; simp
              · have hne' : ![(n : ℤ), 0, 0] ≠ ![(k : ℤ), 0, 0] := by
                  intro h; apply hnk; have := congrFun h 0; simp at this; exact this
                simp [hne', hnk]
        exact heval_k A
      dsimp [HP2]
      rw [map_add, map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, Finsupp.add_apply, hterm0, hterm1, hterm2, zero_add, zero_add]
      exact Polynomial.mem_support_iff.mp hk
    obtain ⟨v, hv⟩ := hcoeff2
    rw [h0, AddMonoidAlgebra.coeff_zero] at hv
    exact hv rfl
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    rw [hker, map_mul] at hab
    rw [hker, hker]
    exact quadField_mul_eq_zero hA hno hab
  · intro p q hpq
    obtain ⟨N, h1, r, hr_noz, hred⟩ := lr_z_reduce hσ u hu_noz q
    have hmul0 : mon (N • ![0, 0, σ]) * (mon m_g * (f * p + g * q)) = 0 := by
      rw [hpq, mul_zero, mul_zero]
    have hcomb : (mon ![0, 0, σ] + u) *
        (mon (N • ![0, 0, σ]) * mon m_g * mon m_f * p + mon m_g * g * h1 +
          w * mon m_f * r) =
        mon m_H * (embedXY HP2 * r) := by
      have hmg : mon m_g * g = mon m_H * embedXY HP2 + w * f := by
        have := congrArg (· + w * f) hH_eq
        dsimp [HP2]
        simpa [add_assoc, lr_add_self] using this
      have heq1 : mon (N • ![0, 0, σ]) * (mon m_g * (f * p + g * q)) =
          (mon ![0, 0, σ] + u) *
            (mon (N • ![0, 0, σ]) * mon m_g * mon m_f * p + mon m_g * g * h1 +
              w * mon m_f * r) +
          mon m_H * (embedXY HP2 * r) := by
        have hstep1 : mon (N • ![0, 0, σ]) * (mon m_g * (f * p + g * q)) =
            mon (N • ![0, 0, σ]) * mon m_g * f * p +
            mon m_g * g * (mon (N • ![0, 0, σ]) * q) := by ring
        rw [hstep1, hred, mul_add]
        have hstep2 : mon m_g * g * r = mon m_H * (embedXY HP2 * r) + w * f * r := by
          rw [hmg, add_mul, mul_assoc]
        rw [hstep2, hf_eq]
        ring
      rw [heq1] at hmul0
      exact lr_eq_of_add_eq_zero hmul0
    let K' := mon (-m_H) *
      (mon (N • ![0, 0, σ]) * mon m_g * mon m_f * p + mon m_g * g * h1 + w * mon m_f * r)
    have hK'_eq : (mon ![0, 0, σ] + u) * K' = embedXY HP2 * r := by
      dsimp [K']
      rw [mul_left_comm, hcomb, ← mul_assoc, mon_inv_mul, one_mul]
    have hHr_noz : ∀ v ∈ (embedXY HP2 * r).coeff.support, v 2 = 0 := by
      intro v hv
      obtain ⟨a, ha, b, hb, rfl⟩ := lr_support_mul _ _ hv
      simp only [Pi.add_apply, embedXY_no_z HP2 a ha, hr_noz b hb, add_zero]
    have hK'0 : K' = 0 := lr_no_z_mul_linear_eq_zero hσ u K' (embedXY HP2 * r) hu_noz hu_ne hHr_noz hK'_eq
    have hHr0 : embedXY HP2 * r = 0 := by rw [← hK'_eq, hK'0, mul_zero]
    have hr0 : r = 0 := (lr_noZeroDivisors _ _ hHr0).resolve_left hH_ne
    rw [hr0, add_zero] at hred
    let h := mon (-(N • ![0, 0, σ])) * (mon (-m_f) * h1)
    have hq_eq : q = f * h := by
      have h1' : mon (N • ![0, 0, σ]) * q = f * (mon (-m_f) * h1) := by
        rw [hred, hf_eq]; calc
          (mon ![0, 0, σ] + u) * h1 = (mon (-m_f) * mon m_f) * ((mon ![0, 0, σ] + u) * h1) := by
            rw [mon_inv_mul, one_mul]
          _ = mon m_f * (mon ![0, 0, σ] + u) * (mon (-m_f) * h1) := by ring
      calc q = mon (-(N • ![0, 0, σ])) * (mon (N • ![0, 0, σ]) * q) := by
              rw [← mul_assoc, mon_inv_mul, one_mul]
        _ = f * h := by rw [h1']; dsimp [h]; ring
    have hf_ne : f ≠ 0 := by
      intro hf0
      have : mon ![0, 0, σ] + u = 0 := by
        rw [show mon ![0, 0, σ] + u = mon (-m_f) * f by rw [hf_eq, ← mul_assoc, mon_inv_mul, one_mul],
          hf0, mul_zero]
      have h10 : (1 : LR) = 0 :=
        lr_no_z_mul_linear_eq_zero hσ u 1 0 hu_noz hu_ne (by simp [AddMonoidAlgebra.coeff_zero]) (by rw [mul_one, this])
      have hval := congrArg (fun a : LR => a.coeff 0) h10
      rw [← mon_zero, lr_mon_coeff_self, AddMonoidAlgebra.coeff_zero] at hval
      exact one_ne_zero hval
    have hp_eq : p = g * h := by
      have hfp : f * (p + g * h) = 0 := by
        rw [mul_add, ← hpq, hq_eq]; ring
      exact lr_eq_of_add_eq_zero ((lr_noZeroDivisors _ _ hfp).resolve_left hf_ne)
    exact ⟨h, hp_eq, hq_eq⟩
  · intro d hd
    rw [hker, map_add, map_one] at hd
    have h1 : ψ (mon d) = 1 := by
      have := congrArg (· + 1) hd
      simpa [add_assoc, quadField_add_self] using this
    exact hmon_indep d h1

-- Seed polynomial definition for Haah cubic codes
private noncomputable def seedPoly (c : Fin 18) (q : Fin 2) : LR :=
  ∑ i : Fin 3 → Fin 2,
    if haahCubicSeed c 0 i 1 q = 1 then mon (fun a => ((i a : ℕ) : ℤ)) else 0

private lemma fin3_fin2_sum (F : (Fin 3 → Fin 2) → LR) :
    (∑ i : Fin 3 → Fin 2, F i) =
      F ![0, 0, 0] + F ![0, 0, 1] + F ![0, 1, 0] + F ![0, 1, 1] +
      F ![1, 0, 0] + F ![1, 0, 1] + F ![1, 1, 0] + F ![1, 1, 1] := by
  have hcard : (Finset.univ : Finset (Fin 3 → Fin 2)) =
      {![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1],
       ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]} := by decide
  rw [hcard]
  have hn1 : (![0, 0, 0] : Fin 3 → Fin 2) ∉ ({![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]} : Finset _) := by decide
  have hn2 : (![0, 0, 1] : Fin 3 → Fin 2) ∉ ({![0, 1, 0], ![0, 1, 1], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]} : Finset _) := by decide
  have hn3 : (![0, 1, 0] : Fin 3 → Fin 2) ∉ ({![0, 1, 1], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]} : Finset _) := by decide
  have hn4 : (![0, 1, 1] : Fin 3 → Fin 2) ∉ ({![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]} : Finset _) := by decide
  have hn5 : (![1, 0, 0] : Fin 3 → Fin 2) ∉ ({![1, 0, 1], ![1, 1, 0], ![1, 1, 1]} : Finset _) := by decide
  have hn6 : (![1, 0, 1] : Fin 3 → Fin 2) ∉ ({![1, 1, 0], ![1, 1, 1]} : Finset _) := by decide
  have hn7 : (![1, 1, 0] : Fin 3 → Fin 2) ∉ ({![1, 1, 1]} : Finset _) := by decide
  rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3, Finset.sum_insert hn4,
    Finset.sum_insert hn5, Finset.sum_insert hn6, Finset.sum_insert hn7, Finset.sum_singleton]
  abel

private lemma seedPoly_code1 :
    seedPoly 1 0 = mon ![0, 1, 1] + mon ![1, 0, 1] + mon ![1, 1, 0] + mon ![1, 1, 1] ∧
    seedPoly 1 1 = mon ![0, 0, 1] + mon ![0, 1, 0] + mon ![1, 0, 0] + mon ![1, 1, 1] := by
  have hvec : ∀ (a b c : Fin 2), (fun k : Fin 3 => ((![a, b, c] k : ℕ) : ℤ)) =
      ![((a : ℕ) : ℤ), ((b : ℕ) : ℤ), ((c : ℕ) : ℤ)] := by
    intro a b c; funext k; fin_cases k <;> rfl
  constructor
  · unfold seedPoly; rw [fin3_fin2_sum]
    simp only [show haahCubicSeed 1 0 ![0, 0, 0] 1 0 = 0 by decide,
      show haahCubicSeed 1 0 ![0, 0, 1] 1 0 = 0 by decide,
      show haahCubicSeed 1 0 ![0, 1, 0] 1 0 = 0 by decide,
      show haahCubicSeed 1 0 ![0, 1, 1] 1 0 = 1 by decide,
      show haahCubicSeed 1 0 ![1, 0, 0] 1 0 = 0 by decide,
      show haahCubicSeed 1 0 ![1, 0, 1] 1 0 = 1 by decide,
      show haahCubicSeed 1 0 ![1, 1, 0] 1 0 = 1 by decide,
      show haahCubicSeed 1 0 ![1, 1, 1] 1 0 = 1 by decide,
      ↓reduceIte, zero_ne_one, add_zero, zero_add, hvec, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one]
  · unfold seedPoly; rw [fin3_fin2_sum]
    simp only [show haahCubicSeed 1 0 ![0, 0, 0] 1 1 = 0 by decide,
      show haahCubicSeed 1 0 ![0, 0, 1] 1 1 = 1 by decide,
      show haahCubicSeed 1 0 ![0, 1, 0] 1 1 = 1 by decide,
      show haahCubicSeed 1 0 ![0, 1, 1] 1 1 = 0 by decide,
      show haahCubicSeed 1 0 ![1, 0, 0] 1 1 = 1 by decide,
      show haahCubicSeed 1 0 ![1, 0, 1] 1 1 = 0 by decide,
      show haahCubicSeed 1 0 ![1, 1, 0] 1 1 = 0 by decide,
      show haahCubicSeed 1 0 ![1, 1, 1] 1 1 = 1 by decide,
      ↓reduceIte, zero_ne_one, add_zero, zero_add, hvec, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one]

private lemma seedPoly_code2 :
    seedPoly 2 0 = mon ![0, 0, 0] + mon ![0, 0, 1] + mon ![0, 1, 0] + mon ![1, 0, 0] +
      mon ![1, 1, 0] + mon ![1, 1, 1] ∧
    seedPoly 2 1 = mon ![0, 0, 0] + mon ![0, 1, 1] + mon ![1, 0, 1] + mon ![1, 1, 1] := by
  have hvec : ∀ (a b c : Fin 2), (fun k : Fin 3 => ((![a, b, c] k : ℕ) : ℤ)) =
      ![((a : ℕ) : ℤ), ((b : ℕ) : ℤ), ((c : ℕ) : ℤ)] := by
    intro a b c; funext k; fin_cases k <;> rfl
  constructor
  · unfold seedPoly; rw [fin3_fin2_sum]
    simp only [show haahCubicSeed 2 0 ![0, 0, 0] 1 0 = 1 by decide,
      show haahCubicSeed 2 0 ![0, 0, 1] 1 0 = 1 by decide,
      show haahCubicSeed 2 0 ![0, 1, 0] 1 0 = 1 by decide,
      show haahCubicSeed 2 0 ![0, 1, 1] 1 0 = 0 by decide,
      show haahCubicSeed 2 0 ![1, 0, 0] 1 0 = 1 by decide,
      show haahCubicSeed 2 0 ![1, 0, 1] 1 0 = 0 by decide,
      show haahCubicSeed 2 0 ![1, 1, 0] 1 0 = 1 by decide,
      show haahCubicSeed 2 0 ![1, 1, 1] 1 0 = 1 by decide,
      ↓reduceIte, zero_ne_one, add_zero, zero_add, hvec, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one]
  · unfold seedPoly; rw [fin3_fin2_sum]
    simp only [show haahCubicSeed 2 0 ![0, 0, 0] 1 1 = 1 by decide,
      show haahCubicSeed 2 0 ![0, 0, 1] 1 1 = 0 by decide,
      show haahCubicSeed 2 0 ![0, 1, 0] 1 1 = 0 by decide,
      show haahCubicSeed 2 0 ![0, 1, 1] 1 1 = 1 by decide,
      show haahCubicSeed 2 0 ![1, 0, 0] 1 1 = 0 by decide,
      show haahCubicSeed 2 0 ![1, 0, 1] 1 1 = 1 by decide,
      show haahCubicSeed 2 0 ![1, 1, 0] 1 1 = 0 by decide,
      show haahCubicSeed 2 0 ![1, 1, 1] 1 1 = 1 by decide,
      ↓reduceIte, zero_ne_one, add_zero, zero_add, hvec, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one]

private lemma seedPoly_code3 :
    seedPoly 3 0 = mon ![0, 1, 0] + mon ![1, 0, 0] + mon ![1, 1, 0] + mon ![1, 1, 1] ∧
    seedPoly 3 1 = mon ![0, 0, 1] + mon ![0, 1, 0] + mon ![0, 1, 1] + mon ![1, 0, 0] +
      mon ![1, 0, 1] + mon ![1, 1, 1] := by
  have hvec : ∀ (a b c : Fin 2), (fun k : Fin 3 => ((![a, b, c] k : ℕ) : ℤ)) =
      ![((a : ℕ) : ℤ), ((b : ℕ) : ℤ), ((c : ℕ) : ℤ)] := by
    intro a b c; funext k; fin_cases k <;> rfl
  constructor
  · unfold seedPoly; rw [fin3_fin2_sum]
    simp only [show haahCubicSeed 3 0 ![0, 0, 0] 1 0 = 0 by decide,
      show haahCubicSeed 3 0 ![0, 0, 1] 1 0 = 0 by decide,
      show haahCubicSeed 3 0 ![0, 1, 0] 1 0 = 1 by decide,
      show haahCubicSeed 3 0 ![0, 1, 1] 1 0 = 0 by decide,
      show haahCubicSeed 3 0 ![1, 0, 0] 1 0 = 1 by decide,
      show haahCubicSeed 3 0 ![1, 0, 1] 1 0 = 0 by decide,
      show haahCubicSeed 3 0 ![1, 1, 0] 1 0 = 1 by decide,
      show haahCubicSeed 3 0 ![1, 1, 1] 1 0 = 1 by decide,
      ↓reduceIte, zero_ne_one, add_zero, zero_add, hvec, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one]
  · unfold seedPoly; rw [fin3_fin2_sum]
    simp only [show haahCubicSeed 3 0 ![0, 0, 0] 1 1 = 0 by decide,
      show haahCubicSeed 3 0 ![0, 0, 1] 1 1 = 1 by decide,
      show haahCubicSeed 3 0 ![0, 1, 0] 1 1 = 1 by decide,
      show haahCubicSeed 3 0 ![0, 1, 1] 1 1 = 1 by decide,
      show haahCubicSeed 3 0 ![1, 0, 0] 1 1 = 1 by decide,
      show haahCubicSeed 3 0 ![1, 0, 1] 1 1 = 1 by decide,
      show haahCubicSeed 3 0 ![1, 1, 0] 1 1 = 0 by decide,
      show haahCubicSeed 3 0 ![1, 1, 1] 1 1 = 1 by decide,
      ↓reduceIte, zero_ne_one, add_zero, zero_add, hvec, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one]

private lemma seedPoly_code4 :
    seedPoly 4 0 = mon ![0, 0, 1] + mon ![1, 0, 0] + mon ![1, 1, 0] + mon ![1, 1, 1] ∧
    seedPoly 4 1 = mon ![0, 1, 0] + mon ![0, 1, 1] + mon ![1, 0, 1] + mon ![1, 1, 1] := by
  have hvec : ∀ (a b c : Fin 2), (fun k : Fin 3 => ((![a, b, c] k : ℕ) : ℤ)) =
      ![((a : ℕ) : ℤ), ((b : ℕ) : ℤ), ((c : ℕ) : ℤ)] := by
    intro a b c; funext k; fin_cases k <;> rfl
  constructor
  · unfold seedPoly; rw [fin3_fin2_sum]
    simp only [show haahCubicSeed 4 0 ![0, 0, 0] 1 0 = 0 by decide,
      show haahCubicSeed 4 0 ![0, 0, 1] 1 0 = 1 by decide,
      show haahCubicSeed 4 0 ![0, 1, 0] 1 0 = 0 by decide,
      show haahCubicSeed 4 0 ![0, 1, 1] 1 0 = 0 by decide,
      show haahCubicSeed 4 0 ![1, 0, 0] 1 0 = 1 by decide,
      show haahCubicSeed 4 0 ![1, 0, 1] 1 0 = 0 by decide,
      show haahCubicSeed 4 0 ![1, 1, 0] 1 0 = 1 by decide,
      show haahCubicSeed 4 0 ![1, 1, 1] 1 0 = 1 by decide,
      ↓reduceIte, zero_ne_one, add_zero, zero_add, hvec, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one]
  · unfold seedPoly; rw [fin3_fin2_sum]
    simp only [show haahCubicSeed 4 0 ![0, 0, 0] 1 1 = 0 by decide,
      show haahCubicSeed 4 0 ![0, 0, 1] 1 1 = 0 by decide,
      show haahCubicSeed 4 0 ![0, 1, 0] 1 1 = 1 by decide,
      show haahCubicSeed 4 0 ![0, 1, 1] 1 1 = 1 by decide,
      show haahCubicSeed 4 0 ![1, 0, 0] 1 1 = 0 by decide,
      show haahCubicSeed 4 0 ![1, 0, 1] 1 1 = 1 by decide,
      show haahCubicSeed 4 0 ![1, 1, 0] 1 1 = 0 by decide,
      show haahCubicSeed 4 0 ![1, 1, 1] 1 1 = 1 by decide,
      ↓reduceIte, zero_ne_one, add_zero, zero_add, hvec, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one]

-- Helper to simplify embedXY on small polynomials in Polynomial P2
private lemma embedXY_C_X : embedXY (Polynomial.C (Polynomial.X : P2)) = mon ![1, 0, 0] := by
  simp [embedXY]

private lemma embedXY_X : embedXY (Polynomial.X : Polynomial P2) = mon ![0, 1, 0] := by
  simp [embedXY]

private lemma embedXY_1 : embedXY (1 : Polynomial P2) = mon ![0, 0, 0] := by
  rw [map_one, ← mon_zero]
  congr 1; funext i; fin_cases i <;> rfl

private lemma quadField_ne_zero_of_norm {A B C : P2} (hA : A ≠ 0)
    (_hno : ∀ p q : P2, q ≠ 0 → A * p ^ 2 + B * p * q + C * q ^ 2 ≠ 0)
    (z : QuadField A B C) (hn : quadNorm hA z ≠ 0) : z ≠ 0 := by
  intro h0
  apply hn
  apply quadF_injective (A := A) (B := B) (C := C)
  rw [quadF_quadNorm, h0, zero_mul, map_zero]

private lemma lr_list_sum_apply (L : List (ℤ × ℤ × ℤ)) (v : HaahSite) :
    ((L.map (fun t => mon ![t.1, t.2.1, t.2.2])).sum).coeff v =
      (L.count (v 0, v 1, v 2) : ZMod 2) := by
  induction L with
  | nil => simp [AddMonoidAlgebra.coeff_zero]
  | cons t tl ih =>
    simp only [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      ih, List.count_cons, Nat.cast_add]
    have hiff : (![t.1, t.2.1, t.2.2] : HaahSite) = v ↔ t = (v 0, v 1, v 2) := by
      constructor
      · intro h
        rcases t with ⟨a, b, c⟩
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        have h2 := congrFun h 2
        simp at h0 h1 h2
        rw [h0, h1, h2]
      · intro h
        rw [h]
        funext i; fin_cases i <;> rfl
    rw [lr_mon_coeff]
    by_cases heq : t = (v 0, v 1, v 2)
    · have hv : (![t.1, t.2.1, t.2.2] : HaahSite) = v := hiff.mpr heq
      have hbeq : (t == (v 0, v 1, v 2)) = true := beq_iff_eq.mpr heq
      simp only [hv, ↓reduceIte, hbeq, decide_true, Nat.cast_one]
      ring
    · have hv : (![t.1, t.2.1, t.2.2] : HaahSite) ≠ v := fun h => heq (hiff.mp h)
      have hbeq : (t == (v 0, v 1, v 2)) = false := beq_false_of_ne heq
      simp [hv, hbeq]

private lemma lr_sum_eq_of_count_mod2 (L1 L2 : List (ℤ × ℤ × ℤ))
    (h : ∀ t ∈ L1 ++ L2, (L1.count t : ZMod 2) = (L2.count t : ZMod 2)) :
    (L1.map (fun t => mon ![t.1, t.2.1, t.2.2])).sum =
    (L2.map (fun t => mon ![t.1, t.2.1, t.2.2])).sum := by
  apply lr_ext
  intro v
  rw [lr_list_sum_apply, lr_list_sum_apply]
  by_cases hmem : (v 0, v 1, v 2) ∈ L1 ++ L2
  · exact h _ hmem
  · have h1 : (v 0, v 1, v 2) ∉ L1 := fun hm => hmem (List.mem_append_left L2 hm)
    have h2 : (v 0, v 1, v 2) ∉ L2 := fun hm => hmem (List.mem_append_right L1 hm)
    rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]

private lemma quadField_eval_HP2_zero {A B C : P2} (hA : A ≠ 0)
    (xK yK zK : (QuadField A B C)ˣ)
    (hxK : (xK : QuadField A B C) = quadF (f2xOf Polynomial.X))
    (hyK : (yK : QuadField A B C) = quadY A B C) :
    evalQuad xK yK zK (embedXY (Polynomial.C C + Polynomial.C B * Polynomial.X + Polynomial.C A * Polynomial.X ^ 2)) = 0 := by
  rw [quadField_embedXY_eval xK yK zK hxK hyK]
  have hmap : (Polynomial.C C + Polynomial.C B * Polynomial.X + Polynomial.C A * Polynomial.X ^ 2).map f2xOf =
      quadPoly A B C := by
    unfold quadPoly
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
  rw [hmap]
  exact quadMk_quadPoly_eq_zero hA

private lemma evalQuad_mon_ne_zero {A B C : P2}
    (xK yK zK : (QuadField A B C)ˣ) (v : HaahSite) :
    evalQuad xK yK zK (mon v) ≠ 0 := by
  rw [evalQuad_mon]
  intro h0
  have h1 := (xK ^ v 0 * yK ^ v 1 * zK ^ v 2).mul_inv
  rw [h0, zero_mul] at h1
  exact zero_ne_one (congrArg QuadField.re h1)

private lemma quadField_notRootOfUnity {A B C : P2} (hA : A ≠ 0)
    (hno : ∀ p q : P2, q ≠ 0 → A * p ^ 2 + B * p * q + C * q ^ 2 ≠ 0)
    (w : (QuadField A B C)ˣ)
    (hnorm : quadNorm hA (w : QuadField A B C) = 1)
    {e : ℕ} (he : 1 ≤ e) {p0 q0 : P2} (hp0 : p0.eval 1 = 1) (hq0 : q0.eval 1 = 1)
    (htrace : (w : QuadField A B C) + quadConj hA (w : QuadField A B C) =
      quadF (f2xOf (Polynomial.X + 1) ^ e * f2xOf p0 / f2xOf q0)) :
    ∀ k : ℤ, ((w ^ k : (QuadField A B C)ˣ) : QuadField A B C) = 1 → k = 0 := by
  have h2 : ∀ z : QuadField A B C, z + z = 0 := quadField_add_self
  let wi : QuadField A B C := ((w⁻¹ : (QuadField A B C)ˣ) : QuadField A B C)
  have hwi : (w : QuadField A B C) * wi = 1 := w.mul_inv
  have hconj_eq_inv : quadConj hA (w : QuadField A B C) = wi := by
    have hmul : (w : QuadField A B C) * quadConj hA (w : QuadField A B C) = 1 := by
      rw [← quadF_quadNorm, hnorm, map_one]
    calc quadConj hA (w : QuadField A B C)
        = wi * ((w : QuadField A B C) * quadConj hA (w : QuadField A B C)) := by
            rw [← mul_assoc, mul_comm wi, hwi, one_mul]
      _ = wi := by rw [hmul, mul_one]
  have htr : (w : QuadField A B C) + wi =
      quadF (f2xOf (Polynomial.X + 1) ^ e * f2xOf p0 / f2xOf q0) := by
    rw [← hconj_eq_inv]; exact htrace
  have hcheb : ∀ k : ℕ, ∃ p q : P2, q.eval 1 = 1 ∧
      p.eval 1 = (if k % 2 = 1 then 1 else 0) ∧
      quadF (f2xOf (Polynomial.X + 1) ^ e * f2xOf p / f2xOf q) =
        (w : QuadField A B C) ^ k + wi ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 =>
        refine ⟨0, 1, by simp, by simp, ?_⟩
        simp [h2]
      | 1 =>
        refine ⟨p0, q0, hq0, by simp [hp0], ?_⟩
        simpa using htr.symm
      | k + 2 =>
        obtain ⟨p2, q2, hq2, hp2, ht2⟩ := ih k (by omega)
        obtain ⟨p1, q1, hq1, hp1, ht1⟩ := ih (k + 1) (by omega)
        let pNew : P2 := (Polynomial.X + 1) ^ e * p0 * p1 * q2 + p2 * q0 * q1
        let qNew : P2 := q0 * q1 * q2
        refine ⟨pNew, qNew, ?_, ?_, ?_⟩
        · simp [qNew, hq0, hq1, hq2]
        · have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
          have he0 : ((Polynomial.X + 1 : P2) ^ e).eval 1 = 0 := by
            simp [Polynomial.eval_pow, h11, zero_pow (by omega : e ≠ 0)]
          have hmod : (k + 2) % 2 = k % 2 := by omega
          simp [pNew, he0, hq0, hq1, hq2, hp2, hmod]
        · have hrec : (w : QuadField A B C) ^ (k + 2) + wi ^ (k + 2) =
              ((w : QuadField A B C) + wi) * ((w : QuadField A B C) ^ (k + 1) + wi ^ (k + 1)) +
              ((w : QuadField A B C) ^ k + wi ^ k) := by
            have hexp : ((w : QuadField A B C) + wi) * ((w : QuadField A B C) ^ (k + 1) + wi ^ (k + 1)) +
                ((w : QuadField A B C) ^ k + wi ^ k) =
                (w : QuadField A B C) ^ (k + 2) + wi ^ (k + 2) +
                (((w : QuadField A B C) * wi) * (w : QuadField A B C) ^ k + (w : QuadField A B C) ^ k) +
                (((w : QuadField A B C) * wi) * wi ^ k + wi ^ k) := by ring
            rw [hexp, hwi, one_mul, one_mul, h2, h2, add_zero, add_zero]
          rw [hrec, htr, ← ht1, ← ht2, ← map_mul, ← map_add]
          congr 1
          have hq0_ne : f2xOf q0 ≠ 0 := fun h => by
            have := congrArg (Polynomial.eval 1) (f2xOf_eq_zero_iff.mp h)
            simp [hq0] at this
          have hq1_ne : f2xOf q1 ≠ 0 := fun h => by
            have := congrArg (Polynomial.eval 1) (f2xOf_eq_zero_iff.mp h)
            simp [hq1] at this
          have hq2_ne : f2xOf q2 ≠ 0 := fun h => by
            have := congrArg (Polynomial.eval 1) (f2xOf_eq_zero_iff.mp h)
            simp [hq2] at this
          have hqNew_eq : f2xOf qNew = f2xOf q0 * f2xOf q1 * f2xOf q2 := by
            simp [qNew, map_mul]
          have hpNew_eq : f2xOf pNew = f2xOf (Polynomial.X + 1) ^ e * f2xOf p0 * f2xOf p1 * f2xOf q2 +
              f2xOf p2 * f2xOf q0 * f2xOf q1 := by
            simp [pNew, map_add, map_mul, map_pow]
          rw [hqNew_eq, hpNew_eq]
          field_simp [hq0_ne, hq1_ne, hq2_ne]
  have hnat : ∀ n : ℕ, n ≠ 0 → (w : QuadField A B C) ^ n ≠ 1 := by
    intro n hn hwn
    have hfactor : ∃ r m : ℕ, n = 2 ^ r * m ∧ m % 2 = 1 := by
      clear hwn
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases hodd : n % 2 = 1
        · exact ⟨0, n, by simp, hodd⟩
        · have hne2 : n / 2 ≠ 0 := by omega
          obtain ⟨r, m, hrm, hm⟩ := ih (n / 2) (by omega) hne2
          refine ⟨r + 1, m, ?_, hm⟩
          have : 2 * (n / 2) = n := by omega
          rw [pow_succ', mul_assoc, ← hrm, this]
    obtain ⟨r, m, hrm, hm_odd⟩ := hfactor
    have hpow2 : ∀ (s : ℕ) (z : QuadField A B C), (z + 1) ^ (2 ^ s) = z ^ (2 ^ s) + 1 := by
      intro s z
      induction s with
      | zero => rw [pow_zero, pow_one, pow_one]
      | succ s ih =>
        rw [pow_succ, pow_mul, ih, sq, add_mul, mul_add, mul_add, one_mul, mul_one, mul_one,
          ← sq, ← pow_mul, ← pow_succ]
        have hstep : z ^ (2 ^ (s + 1)) + z ^ (2 ^ s) + (z ^ (2 ^ s) + 1) =
            z ^ (2 ^ (s + 1)) + 1 + (z ^ (2 ^ s) + z ^ (2 ^ s)) := by ring
        rw [hstep, h2, add_zero]
    have hwm_pow : ((w : QuadField A B C) ^ m + 1) ^ (2 ^ r) = 0 := by
      rw [hpow2, ← pow_mul, mul_comm, ← hrm, hwn, h2]
    have hwm1 : (w : QuadField A B C) ^ m + 1 = 0 := quadField_pow_eq_zero hA hno hwm_pow
    have hwm : (w : QuadField A B C) ^ m = 1 := by
      have := congrArg (· + 1) hwm1
      simpa [add_assoc, h2] using this
    have hwm_inv : wi ^ m = 1 := by
      have hmul : (w : QuadField A B C) ^ m * wi ^ m = 1 := by
        rw [← mul_pow, hwi, one_pow]
      rw [hwm, one_mul] at hmul
      exact hmul
    obtain ⟨p, q, hq, hp, ht⟩ := hcheb m
    rw [hwm, hwm_inv, h2] at ht
    have hzero : f2xOf (Polynomial.X + 1) ^ e * f2xOf p / f2xOf q = 0 :=
      quadF_injective (A := A) (B := B) (C := C) (by rw [ht, map_zero])
    have hq_ne : f2xOf q ≠ 0 := fun h => by
      have := congrArg (Polynomial.eval 1) (f2xOf_eq_zero_iff.mp h)
      simp [hq] at this
    have hx1_ne : f2xOf (Polynomial.X + 1) ≠ 0 := fun h => by
      have := congrArg (Polynomial.eval 0) (f2xOf_eq_zero_iff.mp h)
      simp at this
    have hmul0 : f2xOf (Polynomial.X + 1) ^ e * f2xOf p = 0 := (div_eq_zero_iff.mp hzero).resolve_right hq_ne
    have hp0' : f2xOf p = 0 := (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero e hx1_ne)
    have hp_zero : p = 0 := f2xOf_eq_zero_iff.mp hp0'
    simp only [hp_zero, Polynomial.eval_zero, hm_odd, ↓reduceIte] at hp
    exact zero_ne_one hp
  intro k hk
  by_contra hk_ne
  have hk_nat : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk_ne
  apply hnat k.natAbs hk_nat
  rcases le_or_gt 0 k with hpos | hneg
  · have hk_eq : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hpos
    have h1 : ((w ^ (k.natAbs : ℤ) : (QuadField A B C)ˣ) : QuadField A B C) = 1 := by rw [hk_eq]; exact hk
    rw [zpow_natCast, Units.val_pow_eq_pow_val] at h1
    exact h1
  · have hk_eq : -(k.natAbs : ℤ) = k := by omega
    have h1 : ((w ^ (-(k.natAbs : ℤ)) : (QuadField A B C)ˣ) : QuadField A B C) = 1 := by rw [hk_eq]; exact hk
    have hmul : ((w ^ (k.natAbs : ℤ) : (QuadField A B C)ˣ) : QuadField A B C) *
        ((w ^ (-(k.natAbs : ℤ)) : (QuadField A B C)ˣ) : QuadField A B C) = 1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    rw [h1, mul_one, zpow_natCast, Units.val_pow_eq_pow_val] at hmul
    exact hmul

-- Standalone H_eq lemmas for Codes 1-4 (keeps heartbeat usage well within budget)
private lemma code1_H_eq :
    mon ![1, 1, 0] * seedPoly 1 1 + (mon ![1, 0, 0] + mon ![0, 1, 0]) * seedPoly 1 0 =
    mon ![0, 0, 1] * embedXY (Polynomial.C (Polynomial.X ^ 2 : P2) +
      Polynomial.C (Polynomial.X ^ 2 + Polynomial.X : P2) * Polynomial.X +
      Polynomial.C (Polynomial.X ^ 2 + Polynomial.X + 1 : P2) * Polynomial.X ^ 2) := by
  rw [seedPoly_code1.1, seedPoly_code1.2]
  simp only [map_add, map_mul, map_pow, map_one, embedXY_C_X, embedXY_X, embedXY_1,
    add_mul, mul_add, sq, mon_mul, one_mul, mul_one]
  have hm : ∀ (a1 b1 c1 a2 b2 c2 : ℤ),
      (![a1, b1, c1] : HaahSite) + ![a2, b2, c2] = ![a1 + a2, b1 + b2, c1 + c2] := by
    intro a1 b1 c1 a2 b2 c2; funext i; fin_cases i <;> rfl
  simp only [hm]; norm_num
  have hL' := lr_sum_eq_of_count_mod2
    [(1, 1, 1), (1, 2, 0), (2, 1, 0), (2, 2, 1),
     (1, 1, 1), (2, 0, 1), (2, 1, 0), (2, 1, 1),
     (0, 2, 1), (1, 1, 1), (1, 2, 0), (1, 2, 1)]
    [(2, 0, 1), (2, 1, 1), (1, 1, 1), (2, 2, 1), (1, 2, 1), (0, 2, 1)] (by decide)
  simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at hL'
  convert hL' using 1 <;> abel

private lemma code2_H_eq :
    mon ![0, 0, 0] * seedPoly 2 0 +
    (mon ![0, 0, 0] + mon ![1, 0, 0] + mon ![0, 1, 0] + mon ![1, 1, 0]) * seedPoly 2 1 =
    mon ![0, 0, 1] * embedXY (Polynomial.C (Polynomial.X ^ 2 + Polynomial.X + 1 : P2) +
      Polynomial.C (1 : P2) * Polynomial.X +
      Polynomial.C (Polynomial.X ^ 2 + 1 : P2) * Polynomial.X ^ 2) := by
  rw [seedPoly_code2.1, seedPoly_code2.2]
  simp only [map_add, map_mul, map_pow, map_one, embedXY_C_X, embedXY_X, embedXY_1,
    add_mul, mul_add, sq, mon_mul, one_mul, mul_one]
  have hm : ∀ (a1 b1 c1 a2 b2 c2 : ℤ),
      (![a1, b1, c1] : HaahSite) + ![a2, b2, c2] = ![a1 + a2, b1 + b2, c1 + c2] := by
    intro a1 b1 c1 a2 b2 c2; funext i; fin_cases i <;> rfl
  simp only [hm]; norm_num
  have hL := lr_sum_eq_of_count_mod2
    [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1),
     (0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 1),
     (1, 0, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1),
     (0, 1, 0), (0, 2, 1), (1, 1, 1), (1, 2, 1),
     (1, 1, 0), (1, 2, 1), (2, 1, 1), (2, 2, 1)]
    [(2, 0, 1), (1, 0, 1), (0, 0, 1), (0, 1, 1), (2, 2, 1), (0, 2, 1)] (by decide)
  simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at hL
  convert hL using 1 <;> abel

private lemma code3_H_eq :
    mon ![1, 1, 0] * seedPoly 3 1 +
    (mon ![0, 0, 0] + mon ![1, 0, 0] + mon ![0, 1, 0] + mon ![1, 1, 0]) * seedPoly 3 0 =
    mon ![0, 0, 0] * embedXY (Polynomial.C (Polynomial.X ^ 2 + Polynomial.X : P2) +
      Polynomial.C (Polynomial.X ^ 2 + Polynomial.X + 1 : P2) * Polynomial.X +
      Polynomial.C (Polynomial.X ^ 2 + Polynomial.X + 1 : P2) * Polynomial.X ^ 2) := by
  rw [seedPoly_code3.1, seedPoly_code3.2]
  simp only [map_add, map_mul, map_pow, map_one, embedXY_C_X, embedXY_X, embedXY_1,
    add_mul, mul_add, sq, mon_mul, one_mul, mul_one]
  have hm : ∀ (a1 b1 c1 a2 b2 c2 : ℤ),
      (![a1, b1, c1] : HaahSite) + ![a2, b2, c2] = ![a1 + a2, b1 + b2, c1 + c2] := by
    intro a1 b1 c1 a2 b2 c2; funext i; fin_cases i <;> rfl
  simp only [hm]; norm_num
  have hL := lr_sum_eq_of_count_mod2
    [(1, 1, 1), (1, 2, 0), (1, 2, 1), (2, 1, 0), (2, 1, 1), (2, 2, 1),
     (0, 1, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1),
     (1, 1, 0), (2, 0, 0), (2, 1, 0), (2, 1, 1),
     (0, 2, 0), (1, 1, 0), (1, 2, 0), (1, 2, 1),
     (1, 2, 0), (2, 1, 0), (2, 2, 0), (2, 2, 1)]
    [(2, 0, 0), (1, 0, 0), (2, 1, 0), (1, 1, 0), (0, 1, 0), (2, 2, 0), (1, 2, 0), (0, 2, 0)] (by decide)
  simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at hL
  convert hL using 1 <;> abel

private lemma code4_H_eq :
    mon ![0, 1, 0] * seedPoly 4 0 + (mon ![1, 0, 0] + mon ![1, 1, 0]) * seedPoly 4 1 =
    mon ![0, 0, 1] * embedXY (Polynomial.C (Polynomial.X ^ 2 : P2) +
      Polynomial.C (Polynomial.X + 1 : P2) * Polynomial.X +
      Polynomial.C (Polynomial.X ^ 2 : P2) * Polynomial.X ^ 2) := by
  rw [seedPoly_code4.1, seedPoly_code4.2]
  simp only [map_add, map_mul, map_pow, map_one, embedXY_C_X, embedXY_X, embedXY_1,
    add_mul, mul_add, sq, mon_mul, one_mul, mul_one]
  have hm : ∀ (a1 b1 c1 a2 b2 c2 : ℤ),
      (![a1, b1, c1] : HaahSite) + ![a2, b2, c2] = ![a1 + a2, b1 + b2, c1 + c2] := by
    intro a1 b1 c1 a2 b2 c2; funext i; fin_cases i <;> rfl
  simp only [hm]; norm_num
  have hL := lr_sum_eq_of_count_mod2
    [(0, 1, 1), (1, 1, 0), (1, 2, 0), (1, 2, 1),
     (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1),
     (1, 2, 0), (1, 2, 1), (2, 1, 1), (2, 2, 1)]
    [(2, 0, 1), (1, 1, 1), (0, 1, 1), (2, 2, 1)] (by decide)
  simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at hL
  convert hL using 1 <;> abel

-- Prove CubicIdealProps for Code 1
private lemma code1_idealProps : CubicIdealProps (seedPoly 1 0) (seedPoly 1 1) := by
  let A : P2 := Polynomial.X ^ 2 + Polynomial.X + 1
  let B : P2 := Polynomial.X ^ 2 + Polynomial.X
  let C : P2 := Polynomial.X ^ 2
  have hA : A ≠ 0 := by intro h; have := congrArg (Polynomial.eval 0) h; simp [A] at this
  have hno := H1_no_root
  have h2K : ∀ z : QuadField A B C, z + z = 0 := quadField_add_self
  have hbez : (Polynomial.X + 1 : P2) * A + 0 * B + Polynomial.X * C = 1 := by
    dsimp [A, B, C]
    have h3 : (Polynomial.X + 1 : P2) * (Polynomial.X ^ 2 + Polynomial.X + 1) +
        0 * (Polynomial.X ^ 2 + Polynomial.X) + Polynomial.X * Polynomial.X ^ 2 =
        1 + 2 * (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X) := by ring
    rw [h3, two_mul, p2_add_self, add_zero]
  have hxF_ne : f2xOf Polynomial.X ≠ 0 :=
    fun h => Polynomial.X_ne_zero (f2xOf_injective (by simpa using h))
  have hAF_ne : f2xOf A ≠ 0 :=
    fun h => hA (f2xOf_injective (by simpa using h))
  have hx_ne : quadF (A := A) (B := B) (C := C) (f2xOf Polynomial.X) ≠ 0 :=
    fun h => hxF_ne (quadF_injective (by simpa using h))
  have hy_norm : quadNorm hA (quadY A B C) = f2xOf Polynomial.X ^ 2 / f2xOf A := by
    have h := quadNorm_linear hA hno 0 1
    rw [map_zero, map_one, zero_add, one_mul] at h
    rw [h]; simp [C]
  have hy_ne : quadY A B C ≠ 0 :=
    quadField_ne_zero_of_norm hA hno _ (by rw [hy_norm]; exact div_ne_zero (pow_ne_zero 2 hxF_ne) hAF_ne)
  let xK : (QuadField A B C)ˣ := quadUnit hA hno (quadF (f2xOf Polynomial.X)) hx_ne
  let yK : (QuadField A B C)ˣ := quadUnit hA hno (quadY A B C) hy_ne
  let u1K : QuadField A B C := 1 + ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) +
    ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C)
  have hu1_eq : u1K = ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) *
      ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) *
      (quadF (f2xOf Polynomial.X) + quadF (f2xOf (Polynomial.X + 1)) * quadY A B C) := by
    have h1 : quadF (A := A) (B := B) (C := C) (f2xOf (Polynomial.X + 1)) =
        (xK : QuadField A B C) + 1 := by
      change quadF (f2xOf (Polynomial.X + 1)) = quadF (f2xOf Polynomial.X) + 1
      simp [map_add, map_one]
    have hx_val : quadF (A := A) (B := B) (C := C) (f2xOf Polynomial.X) = (xK : QuadField A B C) := rfl
    have hy_val : quadY A B C = (yK : QuadField A B C) := rfl
    rw [h1, hx_val, hy_val]
    have hxi : ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) * (xK : QuadField A B C) = 1 := xK.inv_mul
    have hyi : ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) * (yK : QuadField A B C) = 1 := yK.inv_mul
    dsimp [u1K]
    calc 1 + ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) + ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C)
        = (1 * 1) + ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) * 1 +
            1 * ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) := by ring
      _ = (((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) * (xK : QuadField A B C)) *
            (((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) * (yK : QuadField A B C)) +
          ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) *
            (((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) * (yK : QuadField A B C)) +
          (((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) * (xK : QuadField A B C)) *
            ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) := by rw [hxi, hyi]
      _ = ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) *
            ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) *
            ((xK : QuadField A B C) + ((xK : QuadField A B C) + 1) * (yK : QuadField A B C)) := by ring
  have hlin_norm : quadNorm hA (quadF (f2xOf Polynomial.X) + quadF (f2xOf (Polynomial.X + 1)) * quadY A B C) =
      f2xOf Polynomial.X ^ 2 := by
    rw [quadNorm_linear hA hno]
    have hnum : f2xOf A * f2xOf Polynomial.X ^ 2 + f2xOf B * f2xOf Polynomial.X * f2xOf (Polynomial.X + 1) +
        f2xOf C * f2xOf (Polynomial.X + 1) ^ 2 = f2xOf A * f2xOf Polynomial.X ^ 2 := by
      have hP : A * Polynomial.X ^ 2 + B * Polynomial.X * (Polynomial.X + 1) + C * (Polynomial.X + 1) ^ 2 =
          A * Polynomial.X ^ 2 := by
        dsimp [A, B, C]
        have he : (Polynomial.X ^ 2 + Polynomial.X + 1 : P2) * Polynomial.X ^ 2 +
            (Polynomial.X ^ 2 + Polynomial.X) * Polynomial.X * (Polynomial.X + 1) +
            Polynomial.X ^ 2 * (Polynomial.X + 1) ^ 2 =
            (Polynomial.X ^ 2 + Polynomial.X + 1) * Polynomial.X ^ 2 +
            2 * (Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2) := by ring
        rw [he, two_mul, p2_add_self, add_zero]
      have := congrArg f2xOf hP
      simpa [map_add, map_mul, map_pow] using this
    field_simp [hAF_ne]
    linear_combination hnum
  have hx_norm : quadNorm hA (xK : QuadField A B C) = f2xOf Polynomial.X ^ 2 := by
    have h := quadNorm_linear hA hno (f2xOf Polynomial.X) 0
    rw [map_zero, zero_mul, add_zero] at h
    simpa [xK, quadUnit] using h
  have hu1_norm : quadNorm hA u1K = f2xOf A / f2xOf Polynomial.X ^ 2 := by
    rw [hu1_eq, quadNorm_mul hA hno, quadNorm_mul hA hno, hlin_norm]
    have hxinv : quadNorm hA ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) = (f2xOf Polynomial.X ^ 2)⁻¹ := by
      have := quadNorm_zpow hA hno xK (-1)
      simpa [hx_norm] using this
    have hyinv : quadNorm hA ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) = (f2xOf Polynomial.X ^ 2 / f2xOf A)⁻¹ := by
      have := quadNorm_zpow hA hno yK (-1)
      simpa [yK, quadUnit, hy_norm] using this
    rw [hxinv, hyinv]
    field_simp [hxF_ne, hAF_ne]
  have hu1_ne : u1K ≠ 0 :=
    quadField_ne_zero_of_norm hA hno _ (by rw [hu1_norm]; exact div_ne_zero hAF_ne (pow_ne_zero 2 hxF_ne))
  let zK : (QuadField A B C)ˣ := (quadUnit hA hno u1K hu1_ne)⁻¹
  have hz_norm : quadNorm hA (zK : QuadField A B C) = f2xOf Polynomial.X ^ 2 / f2xOf A := by
    have := quadNorm_zpow hA hno (quadUnit hA hno u1K hu1_ne) (-1)
    simpa [zK, quadUnit, hu1_norm] using this
  let u1 : LR := mon ![0, 0, 0] + mon ![-1, 0, 0] + mon ![0, -1, 0]
  have hu1_noz : ∀ v ∈ u1.coeff.support, v 2 = 0 := by
    intro v hv
    rcases lr_support_add _ _ hv with hv1 | hv2
    · rcases lr_support_add _ _ hv1 with hv3 | hv4
      · rw [lr_support_mon, Finset.mem_singleton] at hv3; rw [hv3]; rfl
      · rw [lr_support_mon, Finset.mem_singleton] at hv4; rw [hv4]; rfl
    · rw [lr_support_mon, Finset.mem_singleton] at hv2; rw [hv2]; rfl
  have hu1_ne_lr : u1 ≠ 0 := by
    intro h0; have := congrArg (fun a : LR => a.coeff ![0, 0, 0]) h0
    simp only [u1, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
      Finsupp.zero_apply, lr_mon_coeff] at this
    have h1 : (![-1, 0, 0] : HaahSite) ≠ ![0, 0, 0] := by intro h; have := congrFun h 0; simp at this
    have h2 : (![0, -1, 0] : HaahSite) ≠ ![0, 0, 0] := by intro h; have := congrFun h 1; simp at this
    simp [h1, h2] at this
  have hf_eq : seedPoly 1 0 = mon ![1, 1, 1] * (mon ![0, 0, -1] + u1) := by
    rw [seedPoly_code1.1]; dsimp [u1]
    simp only [mul_add, mon_mul]
    have hm : ∀ (a1 b1 c1 a2 b2 c2 : ℤ),
        (![a1, b1, c1] : HaahSite) + ![a2, b2, c2] = ![a1 + a2, b1 + b2, c1 + c2] := by
      intro a1 b1 c1 a2 b2 c2; funext i; fin_cases i <;> rfl
    simp only [hm]; norm_num
    have hL := lr_sum_eq_of_count_mod2
      [(0, 1, 1), (1, 0, 1), (1, 1, 0), (1, 1, 1)]
      [(1, 1, 0), (1, 1, 1), (0, 1, 1), (1, 0, 1)] (by decide)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at hL
    convert hL using 1 <;> abel
  have hH_eq : mon ![1, 1, 0] * seedPoly 1 1 + (mon ![1, 0, 0] + mon ![0, 1, 0]) * seedPoly 1 0 =
      mon ![0, 0, 1] * embedXY (Polynomial.C C + Polynomial.C B * Polynomial.X + Polynomial.C A * Polynomial.X ^ 2) :=
    code1_H_eq
  have hf_kill : evalQuad xK yK zK (seedPoly 1 0) = 0 := by
    rw [hf_eq, map_mul, map_add, evalQuad_mon, evalQuad_mon]
    simp only [vec3_0, vec3_1, vec3_2]
    have hu1_ev : evalQuad xK yK zK u1 = u1K := by
      dsimp [u1, u1K]
      simp only [map_add, evalQuad_mon, vec3_0, vec3_1, vec3_2]
      simp [zpow_neg, zpow_one]
    rw [hu1_ev]
    have hz_inv : ((xK ^ (0 : ℤ) * yK ^ (0 : ℤ) * zK ^ (-1 : ℤ) : (QuadField A B C)ˣ) : QuadField A B C) = u1K := by
      simp [zK, quadUnit, zpow_neg, zpow_one]
    rw [hz_inv, h2K, mul_zero]
  have hg_kill : evalQuad xK yK zK (seedPoly 1 1) = 0 := by
    have h1 := congrArg (evalQuad xK yK zK) hH_eq
    rw [map_add, map_mul, map_mul, map_mul, hf_kill, mul_zero, add_zero,
      quadField_eval_HP2_zero hA xK yK zK rfl rfl, mul_zero] at h1
    exact (quadField_mul_eq_zero hA hno h1).resolve_left (evalQuad_mon_ne_zero xK yK zK _)
  have hmon_indep : ∀ d : HaahSite, evalQuad xK yK zK (mon d) = 1 → d = 0 := by
    intro d hd
    rw [evalQuad_mon] at hd
    have hnd := congrArg (quadNorm hA) hd
    rw [quadNorm_one hA hno, Units.val_mul, Units.val_mul, quadNorm_mul hA hno, quadNorm_mul hA hno,
      quadNorm_zpow hA hno, quadNorm_zpow hA hno, quadNorm_zpow hA hno,
      hx_norm, show quadNorm hA (yK : QuadField A B C) = f2xOf Polynomial.X ^ 2 / f2xOf A from hy_norm,
      hz_norm] at hnd
    have hx2_ne : f2xOf Polynomial.X ^ 2 ≠ 0 := pow_ne_zero 2 hxF_ne
    have hnorm_simp : (f2xOf Polynomial.X) ^ (2 * d 0 + 2 * d 1 + 2 * d 2) *
        (f2xOf (Polynomial.X + 1)) ^ (0 : ℤ) *
        (f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1)) ^ (-d 1 - d 2) = 1 := by
      have hdiv : ∀ k : ℤ, (f2xOf Polynomial.X ^ 2 / f2xOf A) ^ k =
          f2xOf Polynomial.X ^ (2 * k) * f2xOf A ^ (-k) := fun k => by
        rw [div_zpow, ← zpow_natCast (f2xOf Polynomial.X) 2, ← zpow_mul, div_eq_mul_inv, ← zpow_neg]
        rfl
      have hpowx : (f2xOf Polynomial.X ^ 2) ^ d 0 = f2xOf Polynomial.X ^ (2 * d 0) := by
        rw [← zpow_natCast (f2xOf Polynomial.X) 2, ← zpow_mul]; rfl
      rw [hpowx, hdiv (d 1), hdiv (d 2)] at hnd
      rw [zpow_zero, mul_one]
      dsimp [A] at hnd
      rw [zpow_add₀ hxF_ne, zpow_add₀ hxF_ne, sub_eq_add_neg, zpow_add₀ hAF_ne]
      calc f2xOf Polynomial.X ^ (2 * d 0) * f2xOf Polynomial.X ^ (2 * d 1) *
            f2xOf Polynomial.X ^ (2 * d 2) * (f2xOf A ^ (-d 1) * f2xOf A ^ (-d 2))
          = f2xOf Polynomial.X ^ (2 * d 0) * (f2xOf Polynomial.X ^ (2 * d 1) * f2xOf A ^ (-d 1)) *
            (f2xOf Polynomial.X ^ (2 * d 2) * f2xOf A ^ (-d 2)) := by ring
        _ = 1 := hnd
    obtain ⟨he1, _, he3⟩ := f2x_monomial_indep _ _ _ hnorm_simp
    have hd0 : d 0 = 0 := by omega
    have hd2 : d 2 = -d 1 := by omega
    let w : (QuadField A B C)ˣ := yK * zK⁻¹
    have hw_pow : ((w ^ d 1 : (QuadField A B C)ˣ) : QuadField A B C) = 1 := by
      rw [hd0, hd2, zpow_zero, one_mul] at hd
      dsimp [w]
      rw [mul_zpow, inv_zpow, ← zpow_neg]
      exact hd
    have hw_norm : quadNorm hA (w : QuadField A B C) = 1 := by
      change quadNorm hA ((yK : QuadField A B C) * ((zK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C)) = 1
      rw [quadNorm_mul hA hno]
      have hzinv : quadNorm hA ((zK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) = (f2xOf Polynomial.X ^ 2 / f2xOf A)⁻¹ := by
        have := quadNorm_zpow hA hno zK (-1)
        simpa [hz_norm] using this
      rw [show quadNorm hA (yK : QuadField A B C) = f2xOf Polynomial.X ^ 2 / f2xOf A from hy_norm,
        hzinv, mul_inv_cancel₀ (div_ne_zero hx2_ne hAF_ne)]
    have hw_val : (w : QuadField A B C) = 1 + quadF (f2xOf (Polynomial.X + 1) / f2xOf Polynomial.X) * quadY A B C := by
      have hzinv : ((zK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) = u1K := by simp [zK, quadUnit]
      change (yK : QuadField A B C) * ((zK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) = _
      rw [hzinv]
      have hy_val : (yK : QuadField A B C) = quadY A B C := rfl
      have hyi : (yK : QuadField A B C) * ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) = 1 := yK.mul_inv
      have hratio : quadF (A := A) (B := B) (C := C) (f2xOf (Polynomial.X + 1) / f2xOf Polynomial.X) =
          1 + ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) := by
        have hmul : quadF (A := A) (B := B) (C := C) (f2xOf (Polynomial.X + 1) / f2xOf Polynomial.X) *
            (xK : QuadField A B C) =
            (1 + ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C)) * (xK : QuadField A B C) := by
          rw [add_mul, one_mul, xK.inv_mul]
          change quadF (f2xOf (Polynomial.X + 1) / f2xOf Polynomial.X) * quadF (f2xOf Polynomial.X) =
            quadF (f2xOf Polynomial.X) + 1
          rw [← map_mul, div_mul_cancel₀ _ hxF_ne, map_add, map_one, map_add, map_one]
        calc quadF (f2xOf (Polynomial.X + 1) / f2xOf Polynomial.X)
            = (quadF (f2xOf (Polynomial.X + 1) / f2xOf Polynomial.X) * (xK : QuadField A B C)) *
                ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) := by
                rw [mul_assoc, xK.mul_inv, mul_one]
          _ = ((1 + ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C)) * (xK : QuadField A B C)) *
                ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) := by rw [hmul]
          _ = 1 + ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) := by
                rw [mul_assoc, xK.mul_inv, mul_one]
      rw [hratio, ← hy_val]
      dsimp [u1K]
      calc (yK : QuadField A B C) *
            (1 + ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) + ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C))
          = (yK : QuadField A B C) * ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) +
            (1 + ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C)) * (yK : QuadField A B C) := by ring
        _ = 1 + (1 + ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C)) * (yK : QuadField A B C) := by rw [hyi]
    have hw_trace : (w : QuadField A B C) + quadConj hA (w : QuadField A B C) =
        quadF (f2xOf (Polynomial.X + 1) ^ 2 * f2xOf 1 / f2xOf A) := by
      rw [hw_val]
      rw [map_add (quadConj hA), map_one (quadConj hA), map_mul (quadConj hA), quadConj_quadF, quadConj_quadY]
      have hexp : (1 + quadF (f2xOf (Polynomial.X + 1) / f2xOf Polynomial.X) * quadY A B C) +
          (1 + quadF (f2xOf (Polynomial.X + 1) / f2xOf Polynomial.X) *
            (quadY A B C + quadF (f2xOf B / f2xOf A))) =
          quadF (f2xOf (Polynomial.X + 1) / f2xOf Polynomial.X) * quadF (f2xOf B / f2xOf A) +
          ((1 + 1) +
            (quadF (f2xOf (Polynomial.X + 1) / f2xOf Polynomial.X) * quadY A B C +
             quadF (f2xOf (Polynomial.X + 1) / f2xOf Polynomial.X) * quadY A B C)) := by ring
      rw [hexp, h2K, h2K, add_zero, add_zero, ← map_mul]
      congr 1
      have hB_fac : f2xOf B = f2xOf Polynomial.X * f2xOf (Polynomial.X + 1) := by
        have : B = Polynomial.X * (Polynomial.X + 1) := by dsimp [B]; ring
        rw [this, map_mul]
      rw [hB_fac]
      simp only [map_one, mul_one]
      field_simp [hxF_ne, hAF_ne]
    have hA_eval1 : A.eval 1 = 1 := by
      dsimp [A]; simp; decide
    have hd1 : d 1 = 0 :=
      quadField_notRootOfUnity hA hno w hw_norm (e := 2) (by norm_num) (by simp) hA_eval1 hw_trace (d 1) hw_pow
    funext i; fin_cases i <;> simp [hd0, hd1, hd2]
  exact build_cubicIdealProps (Or.inr rfl) hA hno hbez hu1_noz hu1_ne_lr hf_eq hH_eq
    xK yK zK rfl rfl hf_kill hg_kill hmon_indep

-- Prove CubicIdealProps for Code 2
private lemma code2_idealProps : CubicIdealProps (seedPoly 2 0) (seedPoly 2 1) := by
  apply cubicIdealProps_swap
  let A : P2 := Polynomial.X ^ 2 + 1
  let B : P2 := 1
  let C : P2 := Polynomial.X ^ 2 + Polynomial.X + 1
  have hA : A ≠ 0 := by intro h; have := congrArg (Polynomial.eval 0) h; simp [A] at this
  have hno := H2_no_root
  have h2K : ∀ z : QuadField A B C, z + z = 0 := quadField_add_self
  have hbez : (0 : P2) * A + 1 * B + 0 * C = 1 := by simp [B]
  have hxF_ne : f2xOf Polynomial.X ≠ 0 :=
    fun h => Polynomial.X_ne_zero (f2xOf_injective (by simpa using h))
  have hx1F_ne : f2xOf (Polynomial.X + 1) ≠ 0 := fun h => by
    have h0 : Polynomial.X + 1 = (0 : P2) := f2xOf_injective (by simpa using h)
    have := congrArg (Polynomial.eval 0) h0; simp at this
  have hCF_ne : f2xOf C ≠ 0 := fun h => by
    have h0 : C = 0 := f2xOf_injective (by simpa using h)
    have := congrArg (Polynomial.eval 0) h0; simp [C] at this
  have hAF_eq : f2xOf A = f2xOf (Polynomial.X + 1) ^ 2 := by
    have hP : A = (Polynomial.X + 1) ^ 2 := by
      dsimp [A]
      have h2 := p2_add_self Polynomial.X
      have : (Polynomial.X + 1 : P2) ^ 2 = Polynomial.X ^ 2 + 1 + (Polynomial.X + Polynomial.X) := by ring
      rw [this, h2, add_zero]
    rw [hP, map_pow]
  have hAF_ne : f2xOf A ≠ 0 := by rw [hAF_eq]; exact pow_ne_zero 2 hx1F_ne
  have hx_ne : quadF (A := A) (B := B) (C := C) (f2xOf Polynomial.X) ≠ 0 :=
    fun h => hxF_ne (quadF_injective (by simpa using h))
  have hy_norm : quadNorm hA (quadY A B C) = f2xOf C / f2xOf (Polynomial.X + 1) ^ 2 := by
    have h := quadNorm_linear hA hno 0 1
    rw [map_zero, map_one, zero_add, one_mul] at h
    rw [h, hAF_eq]; ring
  have hy_ne : quadY A B C ≠ 0 :=
    quadField_ne_zero_of_norm hA hno _ (by rw [hy_norm]; exact div_ne_zero hCF_ne (pow_ne_zero 2 hx1F_ne))
  let xK : (QuadField A B C)ˣ := quadUnit hA hno (quadF (f2xOf Polynomial.X)) hx_ne
  let yK : (QuadField A B C)ˣ := quadUnit hA hno (quadY A B C) hy_ne
  let u2K : QuadField A B C := quadF (f2xOf Polynomial.X) + quadF (f2xOf (Polynomial.X + 1)) * quadY A B C
  have hu2_norm : quadNorm hA u2K = f2xOf C / f2xOf (Polynomial.X + 1) := by
    dsimp [u2K]
    rw [quadNorm_linear hA hno]
    have hnum : f2xOf A * f2xOf Polynomial.X ^ 2 + f2xOf B * f2xOf Polynomial.X * f2xOf (Polynomial.X + 1) +
        f2xOf C * f2xOf (Polynomial.X + 1) ^ 2 = f2xOf (Polynomial.X + 1) * f2xOf C := by
      have hP : A * Polynomial.X ^ 2 + B * Polynomial.X * (Polynomial.X + 1) + C * (Polynomial.X + 1) ^ 2 =
          (Polynomial.X + 1) * C := by
        dsimp [A, B, C]
        have he : (Polynomial.X ^ 2 + 1 : P2) * Polynomial.X ^ 2 + 1 * Polynomial.X * (Polynomial.X + 1) +
            (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X + 1) ^ 2 =
            (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) +
            2 * (Polynomial.X ^ 4 + Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X) := by ring
        rw [he, two_mul, p2_add_self, add_zero]
      have := congrArg f2xOf hP
      simpa [map_add, map_mul, map_pow] using this
    have hclear : f2xOf Polynomial.X ^ 2 + f2xOf Polynomial.X * f2xOf (Polynomial.X + 1) * (f2xOf B / f2xOf A) +
        f2xOf (Polynomial.X + 1) ^ 2 * (f2xOf C / f2xOf A) = f2xOf C / f2xOf (Polynomial.X + 1) := by
      have hmul : (f2xOf Polynomial.X ^ 2 + f2xOf Polynomial.X * f2xOf (Polynomial.X + 1) * (f2xOf B / f2xOf A) +
          f2xOf (Polynomial.X + 1) ^ 2 * (f2xOf C / f2xOf A)) * f2xOf A =
          (f2xOf C / f2xOf (Polynomial.X + 1)) * f2xOf A := by
        have hL : (f2xOf Polynomial.X ^ 2 + f2xOf Polynomial.X * f2xOf (Polynomial.X + 1) * (f2xOf B / f2xOf A) +
            f2xOf (Polynomial.X + 1) ^ 2 * (f2xOf C / f2xOf A)) * f2xOf A =
            f2xOf A * f2xOf Polynomial.X ^ 2 + f2xOf B * f2xOf Polynomial.X * f2xOf (Polynomial.X + 1) +
            f2xOf C * f2xOf (Polynomial.X + 1) ^ 2 := by field_simp [hAF_ne]
        have hR : (f2xOf C / f2xOf (Polynomial.X + 1)) * f2xOf A = f2xOf (Polynomial.X + 1) * f2xOf C := by
          rw [hAF_eq]; field_simp [hx1F_ne]
        rw [hL, hR, hnum]
      exact mul_right_cancel₀ hAF_ne hmul
    exact hclear
  have hu2_ne : u2K ≠ 0 :=
    quadField_ne_zero_of_norm hA hno _ (by rw [hu2_norm]; exact div_ne_zero hCF_ne hx1F_ne)
  let zK : (QuadField A B C)ˣ := (quadUnit hA hno u2K hu2_ne)⁻¹
  have hz_norm : quadNorm hA (zK : QuadField A B C) = f2xOf (Polynomial.X + 1) / f2xOf C := by
    have := quadNorm_zpow hA hno (quadUnit hA hno u2K hu2_ne) (-1)
    simpa [zK, quadUnit, hu2_norm] using this
  have hx_norm : quadNorm hA (xK : QuadField A B C) = f2xOf Polynomial.X ^ 2 := by
    have h := quadNorm_linear hA hno (f2xOf Polynomial.X) 0
    rw [map_zero, zero_mul, add_zero] at h
    simpa [xK, quadUnit] using h
  let u2 : LR := mon ![1, 0, 0] + mon ![0, 1, 0] + mon ![1, 1, 0]
  have hu2_noz : ∀ v ∈ u2.coeff.support, v 2 = 0 := by
    intro v hv
    rcases lr_support_add _ _ hv with hv1 | hv2
    · rcases lr_support_add _ _ hv1 with hv3 | hv4
      · rw [lr_support_mon, Finset.mem_singleton] at hv3; rw [hv3]; rfl
      · rw [lr_support_mon, Finset.mem_singleton] at hv4; rw [hv4]; rfl
    · rw [lr_support_mon, Finset.mem_singleton] at hv2; rw [hv2]; rfl
  have hu2_ne_lr : u2 ≠ 0 := by
    intro h0; have := congrArg (fun a : LR => a.coeff ![1, 0, 0]) h0
    simp only [u2, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
      Finsupp.zero_apply, lr_mon_coeff] at this
    have h1 : (![0, 1, 0] : HaahSite) ≠ ![1, 0, 0] := by intro h; have := congrFun h 0; simp at this
    have h2 : (![1, 1, 0] : HaahSite) ≠ ![1, 0, 0] := by intro h; have := congrFun h 1; simp at this
    simp [h1, h2] at this
  have hf_eq : seedPoly 2 1 = mon ![0, 0, 1] * (mon ![0, 0, -1] + u2) := by
    rw [seedPoly_code2.2]; dsimp [u2]
    simp only [mul_add, mon_mul]
    have hm : ∀ (a1 b1 c1 a2 b2 c2 : ℤ),
        (![a1, b1, c1] : HaahSite) + ![a2, b2, c2] = ![a1 + a2, b1 + b2, c1 + c2] := by
      intro a1 b1 c1 a2 b2 c2; funext i; fin_cases i <;> rfl
    simp only [hm]; norm_num
    have hL := lr_sum_eq_of_count_mod2
      [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 1)]
      [(0, 0, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1)] (by decide)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at hL
    convert hL using 1 <;> abel
  have hH_eq : mon ![0, 0, 0] * seedPoly 2 0 +
      (mon ![0, 0, 0] + mon ![1, 0, 0] + mon ![0, 1, 0] + mon ![1, 1, 0]) * seedPoly 2 1 =
      mon ![0, 0, 1] * embedXY (Polynomial.C C + Polynomial.C B * Polynomial.X + Polynomial.C A * Polynomial.X ^ 2) :=
    code2_H_eq
  have hf_kill : evalQuad xK yK zK (seedPoly 2 1) = 0 := by
    rw [hf_eq, map_mul, map_add, evalQuad_mon, evalQuad_mon]
    simp only [vec3_0, vec3_1, vec3_2]
    have hu2_ev : evalQuad xK yK zK u2 = u2K := by
      dsimp [u2, u2K]
      simp only [map_add, evalQuad_mon, vec3_0, vec3_1, vec3_2]
      simp [xK, yK, quadUnit, map_one]; ring
    rw [hu2_ev]
    have hz_inv : ((xK ^ (0 : ℤ) * yK ^ (0 : ℤ) * zK ^ (-1 : ℤ) : (QuadField A B C)ˣ) : QuadField A B C) = u2K := by
      simp [zK, quadUnit, zpow_neg, zpow_one]
    rw [hz_inv, h2K, mul_zero]
  have hg_kill : evalQuad xK yK zK (seedPoly 2 0) = 0 := by
    have h1 := congrArg (evalQuad xK yK zK) hH_eq
    rw [map_add, map_mul, map_mul, map_mul, hf_kill, mul_zero, add_zero,
      quadField_eval_HP2_zero hA xK yK zK rfl rfl, mul_zero] at h1
    exact (quadField_mul_eq_zero hA hno h1).resolve_left (evalQuad_mon_ne_zero xK yK zK _)
  have hmon_indep : ∀ d : HaahSite, evalQuad xK yK zK (mon d) = 1 → d = 0 := by
    intro d hd
    rw [evalQuad_mon] at hd
    have hnd := congrArg (quadNorm hA) hd
    rw [quadNorm_one hA hno, Units.val_mul, Units.val_mul, quadNorm_mul hA hno, quadNorm_mul hA hno,
      quadNorm_zpow hA hno, quadNorm_zpow hA hno, quadNorm_zpow hA hno,
      hx_norm, show quadNorm hA (yK : QuadField A B C) = f2xOf C / f2xOf (Polynomial.X + 1) ^ 2 from hy_norm,
      hz_norm] at hnd
    have hnorm_simp : (f2xOf Polynomial.X) ^ (2 * d 0) *
        (f2xOf (Polynomial.X + 1)) ^ (-2 * d 1 + d 2) *
        (f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1)) ^ (d 1 - d 2) = 1 := by
      have hpowx : (f2xOf Polynomial.X ^ 2) ^ d 0 = f2xOf Polynomial.X ^ (2 * d 0) := by
        rw [← zpow_natCast (f2xOf Polynomial.X) 2, ← zpow_mul]; rfl
      have hpowy : (f2xOf C / f2xOf (Polynomial.X + 1) ^ 2) ^ d 1 =
          f2xOf C ^ d 1 * f2xOf (Polynomial.X + 1) ^ (-2 * d 1) := by
        rw [div_zpow, ← zpow_natCast (f2xOf (Polynomial.X + 1)) 2, ← zpow_mul, div_eq_mul_inv, ← zpow_neg]
        congr 2; ring
      have hpowz : (f2xOf (Polynomial.X + 1) / f2xOf C) ^ d 2 =
          f2xOf (Polynomial.X + 1) ^ d 2 * f2xOf C ^ (-d 2) := by
        rw [div_zpow, div_eq_mul_inv, ← zpow_neg]
      rw [hpowx, hpowy, hpowz] at hnd
      dsimp [C] at hnd ⊢
      rw [zpow_add₀ hx1F_ne, sub_eq_add_neg, zpow_add₀ hCF_ne]
      calc f2xOf Polynomial.X ^ (2 * d 0) * (f2xOf (Polynomial.X + 1) ^ (-2 * d 1) *
            f2xOf (Polynomial.X + 1) ^ d 2) * (f2xOf C ^ d 1 * f2xOf C ^ (-d 2))
          = f2xOf Polynomial.X ^ (2 * d 0) * (f2xOf C ^ d 1 * f2xOf (Polynomial.X + 1) ^ (-2 * d 1)) *
            (f2xOf (Polynomial.X + 1) ^ d 2 * f2xOf C ^ (-d 2)) := by ring
        _ = 1 := hnd
    obtain ⟨he1, he2, he3⟩ := f2x_monomial_indep _ _ _ hnorm_simp
    funext i; fin_cases i <;> simp <;> omega
  exact build_cubicIdealProps (Or.inr rfl) hA hno hbez hu2_noz hu2_ne_lr hf_eq hH_eq
    xK yK zK rfl rfl hf_kill hg_kill hmon_indep

-- Prove CubicIdealProps for Code 3
private lemma code3_idealProps : CubicIdealProps (seedPoly 3 0) (seedPoly 3 1) := by
  let A : P2 := Polynomial.X ^ 2 + Polynomial.X + 1
  let B : P2 := Polynomial.X ^ 2 + Polynomial.X + 1
  let C : P2 := Polynomial.X ^ 2 + Polynomial.X
  have hA : A ≠ 0 := by intro h; have := congrArg (Polynomial.eval 0) h; simp [A] at this
  have hno := H3_no_root
  have h2K : ∀ z : QuadField A B C, z + z = 0 := quadField_add_self
  have hbez : (1 : P2) * A + 0 * B + 1 * C = 1 := by
    dsimp [A, B, C]
    have h2 := p2_add_self (Polynomial.X ^ 2 + Polynomial.X)
    have h3 : (1 : P2) * (Polynomial.X ^ 2 + Polynomial.X + 1) + 0 * (Polynomial.X ^ 2 + Polynomial.X + 1) +
        1 * (Polynomial.X ^ 2 + Polynomial.X) =
        1 + ((Polynomial.X ^ 2 + Polynomial.X) + (Polynomial.X ^ 2 + Polynomial.X)) := by ring
    rw [h3, h2, add_zero]
  have hxF_ne : f2xOf Polynomial.X ≠ 0 :=
    fun h => Polynomial.X_ne_zero (f2xOf_injective (by simpa using h))
  have hx1F_ne : f2xOf (Polynomial.X + 1) ≠ 0 := fun h => by
    have h0 : Polynomial.X + 1 = (0 : P2) := f2xOf_injective (by simpa using h)
    have := congrArg (Polynomial.eval 0) h0; simp at this
  have hAF_ne : f2xOf A ≠ 0 :=
    fun h => hA (f2xOf_injective (by simpa using h))
  have hCF_eq : f2xOf C = f2xOf Polynomial.X * f2xOf (Polynomial.X + 1) := by
    have : C = Polynomial.X * (Polynomial.X + 1) := by dsimp [C]; ring
    rw [this, map_mul]
  have hx_ne : quadF (A := A) (B := B) (C := C) (f2xOf Polynomial.X) ≠ 0 :=
    fun h => hxF_ne (quadF_injective (by simpa using h))
  have hy_norm : quadNorm hA (quadY A B C) = f2xOf Polynomial.X * f2xOf (Polynomial.X + 1) / f2xOf A := by
    have h := quadNorm_linear hA hno 0 1
    rw [map_zero, map_one, zero_add, one_mul] at h
    rw [h, hCF_eq]; simp
  have hy_ne : quadY A B C ≠ 0 :=
    quadField_ne_zero_of_norm hA hno _ (by rw [hy_norm]; exact div_ne_zero (mul_ne_zero hxF_ne hx1F_ne) hAF_ne)
  let xK : (QuadField A B C)ˣ := quadUnit hA hno (quadF (f2xOf Polynomial.X)) hx_ne
  let yK : (QuadField A B C)ˣ := quadUnit hA hno (quadY A B C) hy_ne
  let u3K : QuadField A B C := 1 + ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) +
    ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C)
  have hu3_eq : u3K = ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) *
      ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) *
      (quadF (f2xOf Polynomial.X) + quadF (f2xOf (Polynomial.X + 1)) * quadY A B C) := by
    have h1 : quadF (A := A) (B := B) (C := C) (f2xOf (Polynomial.X + 1)) =
        (xK : QuadField A B C) + 1 := by
      change quadF (f2xOf (Polynomial.X + 1)) = quadF (f2xOf Polynomial.X) + 1
      simp [map_add, map_one]
    have hx_val : quadF (A := A) (B := B) (C := C) (f2xOf Polynomial.X) = (xK : QuadField A B C) := rfl
    have hy_val : quadY A B C = (yK : QuadField A B C) := rfl
    rw [h1, hx_val, hy_val]
    have hxi : ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) * (xK : QuadField A B C) = 1 := xK.inv_mul
    have hyi : ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) * (yK : QuadField A B C) = 1 := yK.inv_mul
    dsimp [u3K]
    calc 1 + ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) + ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C)
        = (1 * 1) + ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) * 1 +
            1 * ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) := by ring
      _ = (((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) * (xK : QuadField A B C)) *
            (((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) * (yK : QuadField A B C)) +
          ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) *
            (((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) * (yK : QuadField A B C)) +
          (((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) * (xK : QuadField A B C)) *
            ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) := by rw [hxi, hyi]
      _ = ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) *
            ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) *
            ((xK : QuadField A B C) + ((xK : QuadField A B C) + 1) * (yK : QuadField A B C)) := by ring
  have hlin_norm : quadNorm hA (quadF (f2xOf Polynomial.X) + quadF (f2xOf (Polynomial.X + 1)) * quadY A B C) =
      f2xOf Polynomial.X ^ 4 / f2xOf A := by
    rw [quadNorm_linear hA hno]
    have hnum : f2xOf A * f2xOf Polynomial.X ^ 2 + f2xOf B * f2xOf Polynomial.X * f2xOf (Polynomial.X + 1) +
        f2xOf C * f2xOf (Polynomial.X + 1) ^ 2 = f2xOf Polynomial.X ^ 4 := by
      have hP : A * Polynomial.X ^ 2 + B * Polynomial.X * (Polynomial.X + 1) + C * (Polynomial.X + 1) ^ 2 =
          Polynomial.X ^ 4 := by
        dsimp [A, B, C]
        have he : (Polynomial.X ^ 2 + Polynomial.X + 1 : P2) * Polynomial.X ^ 2 +
            (Polynomial.X ^ 2 + Polynomial.X + 1) * Polynomial.X * (Polynomial.X + 1) +
            (Polynomial.X ^ 2 + Polynomial.X) * (Polynomial.X + 1) ^ 2 =
            Polynomial.X ^ 4 +
            2 * (Polynomial.X ^ 4 + 3 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + Polynomial.X) := by ring
        rw [he, two_mul, p2_add_self, add_zero]
      have := congrArg f2xOf hP
      simpa [map_add, map_mul, map_pow] using this
    field_simp [hAF_ne]
    linear_combination hnum
  have hx_norm : quadNorm hA (xK : QuadField A B C) = f2xOf Polynomial.X ^ 2 := by
    have h := quadNorm_linear hA hno (f2xOf Polynomial.X) 0
    rw [map_zero, zero_mul, add_zero] at h
    simpa [xK, quadUnit] using h
  have hu3_norm : quadNorm hA u3K = f2xOf Polynomial.X / f2xOf (Polynomial.X + 1) := by
    rw [hu3_eq, quadNorm_mul hA hno, quadNorm_mul hA hno, hlin_norm]
    have hxinv : quadNorm hA ((xK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) = (f2xOf Polynomial.X ^ 2)⁻¹ := by
      have := quadNorm_zpow hA hno xK (-1)
      simpa [hx_norm] using this
    have hyinv : quadNorm hA ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) =
        (f2xOf Polynomial.X * f2xOf (Polynomial.X + 1) / f2xOf A)⁻¹ := by
      have := quadNorm_zpow hA hno yK (-1)
      simpa [yK, quadUnit, hy_norm] using this
    rw [hxinv, hyinv]
    field_simp [hxF_ne, hx1F_ne, hAF_ne]
  have hu3_ne : u3K ≠ 0 :=
    quadField_ne_zero_of_norm hA hno _ (by rw [hu3_norm]; exact div_ne_zero hxF_ne hx1F_ne)
  let zK : (QuadField A B C)ˣ := quadUnit hA hno u3K hu3_ne
  have hz_norm : quadNorm hA (zK : QuadField A B C) = f2xOf Polynomial.X / f2xOf (Polynomial.X + 1) :=
    hu3_norm
  let u3 : LR := mon ![0, 0, 0] + mon ![-1, 0, 0] + mon ![0, -1, 0]
  have hu3_noz : ∀ v ∈ u3.coeff.support, v 2 = 0 := by
    intro v hv
    rcases lr_support_add _ _ hv with hv1 | hv2
    · rcases lr_support_add _ _ hv1 with hv3 | hv4
      · rw [lr_support_mon, Finset.mem_singleton] at hv3; rw [hv3]; rfl
      · rw [lr_support_mon, Finset.mem_singleton] at hv4; rw [hv4]; rfl
    · rw [lr_support_mon, Finset.mem_singleton] at hv2; rw [hv2]; rfl
  have hu3_ne_lr : u3 ≠ 0 := by
    intro h0; have := congrArg (fun a : LR => a.coeff ![0, 0, 0]) h0
    simp only [u3, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
      Finsupp.zero_apply, lr_mon_coeff] at this
    have h1 : (![-1, 0, 0] : HaahSite) ≠ ![0, 0, 0] := by intro h; have := congrFun h 0; simp at this
    have h2 : (![0, -1, 0] : HaahSite) ≠ ![0, 0, 0] := by intro h; have := congrFun h 1; simp at this
    simp [h1, h2] at this
  have hf_eq : seedPoly 3 0 = mon ![1, 1, 0] * (mon ![0, 0, 1] + u3) := by
    rw [seedPoly_code3.1]; dsimp [u3]
    simp only [mul_add, mon_mul]
    have hm : ∀ (a1 b1 c1 a2 b2 c2 : ℤ),
        (![a1, b1, c1] : HaahSite) + ![a2, b2, c2] = ![a1 + a2, b1 + b2, c1 + c2] := by
      intro a1 b1 c1 a2 b2 c2; funext i; fin_cases i <;> rfl
    simp only [hm]; norm_num
    have hL := lr_sum_eq_of_count_mod2
      [(0, 1, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1)]
      [(1, 1, 1), (1, 1, 0), (0, 1, 0), (1, 0, 0)] (by decide)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at hL
    convert hL using 1 <;> abel
  have hH_eq : mon ![1, 1, 0] * seedPoly 3 1 +
      (mon ![0, 0, 0] + mon ![1, 0, 0] + mon ![0, 1, 0] + mon ![1, 1, 0]) * seedPoly 3 0 =
      mon ![0, 0, 0] * embedXY (Polynomial.C C + Polynomial.C B * Polynomial.X + Polynomial.C A * Polynomial.X ^ 2) :=
    code3_H_eq
  have hf_kill : evalQuad xK yK zK (seedPoly 3 0) = 0 := by
    rw [hf_eq, map_mul, map_add, evalQuad_mon, evalQuad_mon]
    simp only [vec3_0, vec3_1, vec3_2]
    have hu3_ev : evalQuad xK yK zK u3 = u3K := by
      dsimp [u3, u3K]
      simp only [map_add, evalQuad_mon, vec3_0, vec3_1, vec3_2]
      simp [zpow_neg, zpow_one]
    rw [hu3_ev]
    have hz_val : ((xK ^ (0 : ℤ) * yK ^ (0 : ℤ) * zK ^ (1 : ℤ) : (QuadField A B C)ˣ) : QuadField A B C) = u3K := by
      simp [zK, quadUnit]
    rw [hz_val, h2K, mul_zero]
  have hg_kill : evalQuad xK yK zK (seedPoly 3 1) = 0 := by
    have h1 := congrArg (evalQuad xK yK zK) hH_eq
    rw [map_add, map_mul, map_mul, map_mul, hf_kill, mul_zero, add_zero,
      quadField_eval_HP2_zero hA xK yK zK rfl rfl, mul_zero] at h1
    exact (quadField_mul_eq_zero hA hno h1).resolve_left (evalQuad_mon_ne_zero xK yK zK _)
  have hmon_indep : ∀ d : HaahSite, evalQuad xK yK zK (mon d) = 1 → d = 0 := by
    intro d hd
    rw [evalQuad_mon] at hd
    have hnd := congrArg (quadNorm hA) hd
    rw [quadNorm_one hA hno, Units.val_mul, Units.val_mul, quadNorm_mul hA hno, quadNorm_mul hA hno,
      quadNorm_zpow hA hno, quadNorm_zpow hA hno, quadNorm_zpow hA hno,
      hx_norm, show quadNorm hA (yK : QuadField A B C) = f2xOf Polynomial.X * f2xOf (Polynomial.X + 1) / f2xOf A from hy_norm,
      hz_norm] at hnd
    have hnorm_simp : (f2xOf Polynomial.X) ^ (2 * d 0 + d 1 + d 2) *
        (f2xOf (Polynomial.X + 1)) ^ (d 1 - d 2) *
        (f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1)) ^ (-d 1) = 1 := by
      have hpowx : (f2xOf Polynomial.X ^ 2) ^ d 0 = f2xOf Polynomial.X ^ (2 * d 0) := by
        rw [← zpow_natCast (f2xOf Polynomial.X) 2, ← zpow_mul]; rfl
      have hpowy : (f2xOf Polynomial.X * f2xOf (Polynomial.X + 1) / f2xOf A) ^ d 1 =
          f2xOf Polynomial.X ^ d 1 * f2xOf (Polynomial.X + 1) ^ d 1 * f2xOf A ^ (-d 1) := by
        rw [div_zpow, mul_zpow, div_eq_mul_inv, ← zpow_neg]
      have hpowz : (f2xOf Polynomial.X / f2xOf (Polynomial.X + 1)) ^ d 2 =
          f2xOf Polynomial.X ^ d 2 * f2xOf (Polynomial.X + 1) ^ (-d 2) := by
        rw [div_zpow, div_eq_mul_inv, ← zpow_neg]
      rw [hpowx, hpowy, hpowz] at hnd
      dsimp [A] at hnd ⊢
      rw [zpow_add₀ hxF_ne, zpow_add₀ hxF_ne, sub_eq_add_neg, zpow_add₀ hx1F_ne]
      calc f2xOf Polynomial.X ^ (2 * d 0) * f2xOf Polynomial.X ^ d 1 * f2xOf Polynomial.X ^ d 2 *
            (f2xOf (Polynomial.X + 1) ^ d 1 * f2xOf (Polynomial.X + 1) ^ (-d 2)) * f2xOf A ^ (-d 1)
          = f2xOf Polynomial.X ^ (2 * d 0) *
            (f2xOf Polynomial.X ^ d 1 * f2xOf (Polynomial.X + 1) ^ d 1 * f2xOf A ^ (-d 1)) *
            (f2xOf Polynomial.X ^ d 2 * f2xOf (Polynomial.X + 1) ^ (-d 2)) := by ring
        _ = 1 := hnd
    obtain ⟨he1, he2, he3⟩ := f2x_monomial_indep _ _ _ hnorm_simp
    funext i; fin_cases i <;> simp <;> omega
  exact build_cubicIdealProps (Or.inl rfl) hA hno hbez hu3_noz hu3_ne_lr hf_eq hH_eq
    xK yK zK rfl rfl hf_kill hg_kill hmon_indep

-- Prove CubicIdealProps for Code 4
private lemma code4_idealProps : CubicIdealProps (seedPoly 4 0) (seedPoly 4 1) := by
  apply cubicIdealProps_swap
  let A : P2 := Polynomial.X ^ 2
  let B : P2 := Polynomial.X + 1
  let C : P2 := Polynomial.X ^ 2
  have hA : A ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have hno := H4_no_root
  have h2K : ∀ z : QuadField A B C, z + z = 0 := quadField_add_self
  have hbez : (1 : P2) * A + (Polynomial.X + 1) * B + 0 * C = 1 := by
    dsimp [A, B, C]
    have h2 : ∀ p : P2, p + p = 0 := p2_add_self
    have h3 : (1 : P2) * Polynomial.X ^ 2 + (Polynomial.X + 1) * (Polynomial.X + 1) + 0 * Polynomial.X ^ 2 =
        1 + ((Polynomial.X ^ 2 + Polynomial.X ^ 2) + (Polynomial.X + Polynomial.X)) := by ring
    rw [h3, h2, h2]; simp
  have hxF_ne : f2xOf Polynomial.X ≠ 0 :=
    fun h => Polynomial.X_ne_zero (f2xOf_injective (by simpa using h))
  have hx21F_ne : f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1) ≠ 0 := fun h => by
    have h0 : Polynomial.X ^ 2 + Polynomial.X + 1 = (0 : P2) := f2xOf_injective (by simpa using h)
    have := congrArg (Polynomial.eval 0) h0; simp at this
  have hAF_eq : f2xOf A = f2xOf Polynomial.X ^ 2 := by simp [A, map_pow]
  have hAF_ne : f2xOf A ≠ 0 := by rw [hAF_eq]; exact pow_ne_zero 2 hxF_ne
  have hx_ne : quadF (A := A) (B := B) (C := C) (f2xOf Polynomial.X) ≠ 0 :=
    fun h => hxF_ne (quadF_injective (by simpa using h))
  have hy_norm : quadNorm hA (quadY A B C) = 1 := by
    have h := quadNorm_linear hA hno 0 1
    rw [map_zero, map_one, zero_add, one_mul] at h
    rw [h]; dsimp [A, C]; rw [div_self hAF_ne]; ring
  have hy_ne : quadY A B C ≠ 0 :=
    quadField_ne_zero_of_norm hA hno _ (by rw [hy_norm]; exact one_ne_zero)
  let xK : (QuadField A B C)ˣ := quadUnit hA hno (quadF (f2xOf Polynomial.X)) hx_ne
  let yK : (QuadField A B C)ˣ := quadUnit hA hno (quadY A B C) hy_ne
  let u4K : QuadField A B C := 1 + (xK : QuadField A B C) +
    (xK : QuadField A B C) * ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C)
  have hu4_eq : u4K = ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) *
      (quadF (f2xOf Polynomial.X) + quadF (f2xOf (Polynomial.X + 1)) * quadY A B C) := by
    have h1 : quadF (A := A) (B := B) (C := C) (f2xOf (Polynomial.X + 1)) =
        (xK : QuadField A B C) + 1 := by
      change quadF (f2xOf (Polynomial.X + 1)) = quadF (f2xOf Polynomial.X) + 1
      simp [map_add, map_one]
    have hx_val : quadF (A := A) (B := B) (C := C) (f2xOf Polynomial.X) = (xK : QuadField A B C) := rfl
    have hy_val : quadY A B C = (yK : QuadField A B C) := rfl
    rw [h1, hx_val, hy_val]
    have hyi : ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) * (yK : QuadField A B C) = 1 := yK.inv_mul
    dsimp [u4K]
    calc 1 + (xK : QuadField A B C) + (xK : QuadField A B C) * ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C)
        = ((xK : QuadField A B C) + 1) * 1 +
            ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) * (xK : QuadField A B C) := by ring
      _ = ((xK : QuadField A B C) + 1) *
            (((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) * (yK : QuadField A B C)) +
            ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) * (xK : QuadField A B C) := by rw [hyi]
      _ = ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) *
            ((xK : QuadField A B C) + ((xK : QuadField A B C) + 1) * (yK : QuadField A B C)) := by ring
  have hlin_norm : quadNorm hA (quadF (f2xOf Polynomial.X) + quadF (f2xOf (Polynomial.X + 1)) * quadY A B C) =
      f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1) / f2xOf Polynomial.X := by
    rw [quadNorm_linear hA hno]
    have hnum : f2xOf A * f2xOf Polynomial.X ^ 2 + f2xOf B * f2xOf Polynomial.X * f2xOf (Polynomial.X + 1) +
        f2xOf C * f2xOf (Polynomial.X + 1) ^ 2 = f2xOf Polynomial.X * f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1) := by
      have hP : A * Polynomial.X ^ 2 + B * Polynomial.X * (Polynomial.X + 1) + C * (Polynomial.X + 1) ^ 2 =
          Polynomial.X * (Polynomial.X ^ 2 + Polynomial.X + 1) := by
        dsimp [A, B, C]
        have he : (Polynomial.X : P2) ^ 2 * Polynomial.X ^ 2 +
            (Polynomial.X + 1) * Polynomial.X * (Polynomial.X + 1) +
            Polynomial.X ^ 2 * (Polynomial.X + 1) ^ 2 =
            Polynomial.X * (Polynomial.X ^ 2 + Polynomial.X + 1) +
            2 * (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2) := by ring
        rw [he, two_mul, p2_add_self, add_zero]
      have := congrArg f2xOf hP
      simpa [map_add, map_mul, map_pow] using this
    have hmul : (f2xOf Polynomial.X ^ 2 + f2xOf Polynomial.X * f2xOf (Polynomial.X + 1) * (f2xOf B / f2xOf A) +
        f2xOf (Polynomial.X + 1) ^ 2 * (f2xOf C / f2xOf A)) * f2xOf A =
        (f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1) / f2xOf Polynomial.X) * f2xOf A := by
      have hL : (f2xOf Polynomial.X ^ 2 + f2xOf Polynomial.X * f2xOf (Polynomial.X + 1) * (f2xOf B / f2xOf A) +
          f2xOf (Polynomial.X + 1) ^ 2 * (f2xOf C / f2xOf A)) * f2xOf A =
          f2xOf A * f2xOf Polynomial.X ^ 2 + f2xOf B * f2xOf Polynomial.X * f2xOf (Polynomial.X + 1) +
          f2xOf C * f2xOf (Polynomial.X + 1) ^ 2 := by field_simp [hAF_ne]
      have hR : (f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1) / f2xOf Polynomial.X) * f2xOf A =
          f2xOf Polynomial.X * f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1) := by
        rw [hAF_eq]; field_simp [hxF_ne]
      rw [hL, hR, hnum]
    exact mul_right_cancel₀ hAF_ne hmul
  have hx_norm : quadNorm hA (xK : QuadField A B C) = f2xOf Polynomial.X ^ 2 := by
    have h := quadNorm_linear hA hno (f2xOf Polynomial.X) 0
    rw [map_zero, zero_mul, add_zero] at h
    simpa [xK, quadUnit] using h
  have hu4_norm : quadNorm hA u4K = f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1) / f2xOf Polynomial.X := by
    rw [hu4_eq, quadNorm_mul hA hno, hlin_norm]
    have hyinv : quadNorm hA ((yK⁻¹ : (QuadField A B C)ˣ) : QuadField A B C) = 1 := by
      have := quadNorm_zpow hA hno yK (-1)
      simpa [yK, quadUnit, hy_norm] using this
    rw [hyinv, one_mul]
  have hu4_ne : u4K ≠ 0 :=
    quadField_ne_zero_of_norm hA hno _ (by rw [hu4_norm]; exact div_ne_zero hx21F_ne hxF_ne)
  let zK : (QuadField A B C)ˣ := (quadUnit hA hno u4K hu4_ne)⁻¹
  have hz_norm : quadNorm hA (zK : QuadField A B C) =
      f2xOf Polynomial.X / f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1) := by
    have := quadNorm_zpow hA hno (quadUnit hA hno u4K hu4_ne) (-1)
    simpa [zK, quadUnit, hu4_norm] using this
  let u4 : LR := mon ![0, 0, 0] + mon ![1, 0, 0] + mon ![1, -1, 0]
  have hu4_noz : ∀ v ∈ u4.coeff.support, v 2 = 0 := by
    intro v hv
    rcases lr_support_add _ _ hv with hv1 | hv2
    · rcases lr_support_add _ _ hv1 with hv3 | hv4
      · rw [lr_support_mon, Finset.mem_singleton] at hv3; rw [hv3]; rfl
      · rw [lr_support_mon, Finset.mem_singleton] at hv4; rw [hv4]; rfl
    · rw [lr_support_mon, Finset.mem_singleton] at hv2; rw [hv2]; rfl
  have hu4_ne_lr : u4 ≠ 0 := by
    intro h0; have := congrArg (fun a : LR => a.coeff ![0, 0, 0]) h0
    simp only [u4, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
      Finsupp.zero_apply, lr_mon_coeff] at this
    have h1 : (![1, 0, 0] : HaahSite) ≠ ![0, 0, 0] := by intro h; have := congrFun h 0; simp at this
    have h2 : (![1, -1, 0] : HaahSite) ≠ ![0, 0, 0] := by intro h; have := congrFun h 0; simp at this
    simp [h1, h2] at this
  have hf_eq : seedPoly 4 1 = mon ![0, 1, 1] * (mon ![0, 0, -1] + u4) := by
    rw [seedPoly_code4.2]; dsimp [u4]
    simp only [mul_add, mon_mul]
    have hm : ∀ (a1 b1 c1 a2 b2 c2 : ℤ),
        (![a1, b1, c1] : HaahSite) + ![a2, b2, c2] = ![a1 + a2, b1 + b2, c1 + c2] := by
      intro a1 b1 c1 a2 b2 c2; funext i; fin_cases i <;> rfl
    simp only [hm]; norm_num
    have hL := lr_sum_eq_of_count_mod2
      [(0, 1, 0), (0, 1, 1), (1, 0, 1), (1, 1, 1)]
      [(0, 1, 0), (0, 1, 1), (1, 1, 1), (1, 0, 1)] (by decide)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at hL
    convert hL using 1 <;> abel
  have hH_eq : mon ![0, 1, 0] * seedPoly 4 0 + (mon ![1, 0, 0] + mon ![1, 1, 0]) * seedPoly 4 1 =
      mon ![0, 0, 1] * embedXY (Polynomial.C C + Polynomial.C B * Polynomial.X + Polynomial.C A * Polynomial.X ^ 2) :=
    code4_H_eq
  have hf_kill : evalQuad xK yK zK (seedPoly 4 1) = 0 := by
    rw [hf_eq, map_mul, map_add, evalQuad_mon, evalQuad_mon]
    simp only [vec3_0, vec3_1, vec3_2]
    have hu4_ev : evalQuad xK yK zK u4 = u4K := by
      dsimp [u4, u4K]
      simp only [map_add, evalQuad_mon, vec3_0, vec3_1, vec3_2]
      simp [zpow_neg, zpow_one]
    rw [hu4_ev]
    have hz_inv : ((xK ^ (0 : ℤ) * yK ^ (0 : ℤ) * zK ^ (-1 : ℤ) : (QuadField A B C)ˣ) : QuadField A B C) = u4K := by
      simp [zK, quadUnit, zpow_neg, zpow_one]
    rw [hz_inv, h2K, mul_zero]
  have hg_kill : evalQuad xK yK zK (seedPoly 4 0) = 0 := by
    have h1 := congrArg (evalQuad xK yK zK) hH_eq
    rw [map_add, map_mul, map_mul, map_mul, hf_kill, mul_zero, add_zero,
      quadField_eval_HP2_zero hA xK yK zK rfl rfl, mul_zero] at h1
    exact (quadField_mul_eq_zero hA hno h1).resolve_left (evalQuad_mon_ne_zero xK yK zK _)
  have hmon_indep : ∀ d : HaahSite, evalQuad xK yK zK (mon d) = 1 → d = 0 := by
    intro d hd
    rw [evalQuad_mon] at hd
    have hnd := congrArg (quadNorm hA) hd
    rw [quadNorm_one hA hno, Units.val_mul, Units.val_mul, quadNorm_mul hA hno, quadNorm_mul hA hno,
      quadNorm_zpow hA hno, quadNorm_zpow hA hno, quadNorm_zpow hA hno,
      hx_norm, show quadNorm hA (yK : QuadField A B C) = 1 from hy_norm,
      hz_norm, one_zpow, mul_one] at hnd
    have hnorm_simp : (f2xOf Polynomial.X) ^ (2 * d 0 + d 2) *
        (f2xOf (Polynomial.X + 1)) ^ (0 : ℤ) *
        (f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1)) ^ (-d 2) = 1 := by
      have hpowx : (f2xOf Polynomial.X ^ 2) ^ d 0 = f2xOf Polynomial.X ^ (2 * d 0) := by
        rw [← zpow_natCast (f2xOf Polynomial.X) 2, ← zpow_mul]; rfl
      have hpowz : (f2xOf Polynomial.X / f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1)) ^ d 2 =
          f2xOf Polynomial.X ^ d 2 * f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1) ^ (-d 2) := by
        rw [div_zpow, div_eq_mul_inv, ← zpow_neg]
      rw [hpowx, hpowz] at hnd
      rw [zpow_zero, mul_one, zpow_add₀ hxF_ne]
      calc f2xOf Polynomial.X ^ (2 * d 0) * f2xOf Polynomial.X ^ d 2 *
            f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1) ^ (-d 2)
          = f2xOf Polynomial.X ^ (2 * d 0) *
            (f2xOf Polynomial.X ^ d 2 * f2xOf (Polynomial.X ^ 2 + Polynomial.X + 1) ^ (-d 2)) := by ring
        _ = 1 := hnd
    obtain ⟨he1, _, he3⟩ := f2x_monomial_indep _ _ _ hnorm_simp
    have hd2 : d 2 = 0 := by omega
    have hd0 : d 0 = 0 := by omega
    have hy_pow : ((yK ^ d 1 : (QuadField A B C)ˣ) : QuadField A B C) = 1 := by
      rw [hd0, hd2, zpow_zero, zpow_zero, one_mul, mul_one] at hd
      exact hd
    have hy_trace : (yK : QuadField A B C) + quadConj hA (yK : QuadField A B C) =
        quadF (f2xOf (Polynomial.X + 1) ^ 1 * f2xOf 1 / f2xOf A) := by
      dsimp [yK, quadUnit]
      rw [quadConj_quadY]
      have hstep : quadY A B C + (quadY A B C + quadF (f2xOf B / f2xOf A)) =
          quadF (f2xOf B / f2xOf A) + (quadY A B C + quadY A B C) := by ring
      rw [hstep, h2K, add_zero]
      simp [B]
    have hA_eval1 : A.eval 1 = 1 := by simp [A]
    have hd1 : d 1 = 0 :=
      quadField_notRootOfUnity hA hno yK hy_norm (e := 1) (by norm_num) (by simp) hA_eval1 hy_trace (d 1) hy_pow
    funext i; fin_cases i <;> simp [hd0, hd1, hd2]
  exact build_cubicIdealProps (Or.inr rfl) hA hno hbez hu4_noz hu4_ne_lr hf_eq hH_eq
    xK yK zK rfl rfl hf_kill hg_kill hmon_indep

private lemma cubic_idealProps (c : Fin 18) (hc1 : 1 ≤ (c : ℕ)) (hc4 : (c : ℕ) ≤ 4) :
    CubicIdealProps (seedPoly c 0) (seedPoly c 1) := by
  have hcases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by
    have : (c : ℕ) = 1 ∨ (c : ℕ) = 2 ∨ (c : ℕ) = 3 ∨ (c : ℕ) = 4 := by omega
    rcases this with h | h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; left; exact Fin.ext h
    · right; right; right; exact Fin.ext h
  rcases hcases with rfl | rfl | rfl | rfl
  · exact code1_idealProps
  · exact code2_idealProps
  · exact code3_idealProps
  · exact code4_idealProps

-- ============================================================
-- Part 4: Syndrome-to-Polynomial Bridge, Box Splitting, and Uniform Bounds
-- ============================================================

private noncomputable def toPoly (O : HaahConfiguration 3 2 ℤ) (hO : haahFiniteSupport O)
    (b q : Fin 2) : LR :=
  ∑ v ∈ hO.toFinset, AddMonoidAlgebra.single v (O v b q)

private lemma toPoly_apply (O : HaahConfiguration 3 2 ℤ) (hO : haahFiniteSupport O)
    (b q : Fin 2) (v : HaahSite) : (toPoly O hO b q).coeff v = O v b q := by
  unfold toPoly
  rw [lr_coeff_sum]
  by_cases hv : v ∈ hO.toFinset
  · rw [Finset.sum_eq_single v]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro u _ huv
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg huv]
    · intro hnot; exact (hnot hv).elim
  · rw [Finset.sum_eq_zero]
    · have hv0 : O v = 0 := by
        by_contra hne
        exact hv (hO.mem_toFinset.mpr hne)
      rw [hv0]; rfl
    · intro u hu
      have huv : u ≠ v := fun h => hv (h ▸ hu)
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg huv]

private def fromPoly (pX0 pX1 pZ0 pZ1 : LR) : HaahConfiguration 3 2 ℤ :=
  fun v b q => if b = 0 then (if q = 0 then pX0.coeff v else pX1.coeff v) else (if q = 0 then pZ0.coeff v else pZ1.coeff v)

private lemma fromPoly_finiteSupport (pX0 pX1 pZ0 pZ1 : LR) :
    haahFiniteSupport (fromPoly pX0 pX1 pZ0 pZ1) := by
  unfold haahFiniteSupport
  have hsub : {v : HaahSite | fromPoly pX0 pX1 pZ0 pZ1 v ≠ 0} ⊆
      ((pX0.coeff.support ∪ pX1.coeff.support ∪ pZ0.coeff.support ∪ pZ1.coeff.support : Finset HaahSite) : Set HaahSite) := by
    intro v hv
    simp only [Set.mem_setOf_eq] at hv
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff]
    by_contra hall
    push Not at hall
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hall
    apply hv
    funext b q
    fin_cases b <;> fin_cases q <;> simp [fromPoly, h1, h2, h3, h4]
  exact (Finset.finite_toSet _).subset hsub

private lemma fromPoly_add (a0 a1 a2 a3 b0 b1 b2 b3 : LR) :
    fromPoly (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) =
      fromPoly a0 a1 a2 a3 + fromPoly b0 b1 b2 b3 := by
  funext v b q
  fin_cases b <;> fin_cases q <;> simp [fromPoly, AddMonoidAlgebra.coeff_add]

private lemma fromPoly_toPoly (O : HaahConfiguration 3 2 ℤ) (hO : haahFiniteSupport O) :
    fromPoly (toPoly O hO 0 0) (toPoly O hO 0 1) (toPoly O hO 1 0) (toPoly O hO 1 1) = O := by
  funext v b q
  fin_cases b <;> fin_cases q <;> simp [fromPoly, toPoly_apply]

private lemma haahConfig_sub_eq_add (O1 O2 : HaahConfiguration 3 2 ℤ) :
    O1 - O2 = O1 + O2 := by
  funext v b q
  change O1 v b q - O2 v b q = O1 v b q + O2 v b q
  rcases zmod2_eq_zero_or_one (O1 v b q) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (O2 v b q) with h2 | h2 <;>
    rw [h1, h2] <;> decide

private lemma cubicSeed_g0_pureZ (c : Fin 18) (hc1 : 1 ≤ (c : ℕ)) (hc4 : (c : ℕ) ≤ 4)
    (i : Fin 3 → Fin 2) (q : Fin 2) : haahCubicSeed c 0 i 0 q = 0 := by
  have hcases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by
    have : (c : ℕ) = 1 ∨ (c : ℕ) = 2 ∨ (c : ℕ) = 3 ∨ (c : ℕ) = 4 := by omega
    rcases this with h | h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; left; exact Fin.ext h
    · right; right; right; exact Fin.ext h
  rcases hcases with rfl | rfl | rfl | rfl <;> (revert i q; decide)

private lemma cubicSeed_g1_pureX (c : Fin 18) (hc1 : 1 ≤ (c : ℕ)) (hc4 : (c : ℕ) ≤ 4)
    (i : Fin 3 → Fin 2) (q : Fin 2) : haahCubicSeed c 1 i 1 q = 0 := by
  have hcases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by
    have : (c : ℕ) = 1 ∨ (c : ℕ) = 2 ∨ (c : ℕ) = 3 ∨ (c : ℕ) = 4 := by omega
    rcases this with h | h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; left; exact Fin.ext h
    · right; right; right; exact Fin.ext h
  rcases hcases with rfl | rfl | rfl | rfl <;> (revert i q; decide)

private lemma cubicSeed_g1_eq (c : Fin 18) (hc1 : 1 ≤ (c : ℕ)) (hc4 : (c : ℕ) ≤ 4)
    (i : Fin 3 → Fin 2) (q : Fin 2) :
    haahCubicSeed c 1 i 0 q = haahCubicSeed c 0 (fun a => 1 - i a) 1 (1 - q) := by
  have hcases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by
    have : (c : ℕ) = 1 ∨ (c : ℕ) = 2 ∨ (c : ℕ) = 3 ∨ (c : ℕ) = 4 := by omega
    rcases this with h | h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; left; exact Fin.ext h
    · right; right; right; exact Fin.ext h
  rcases hcases with rfl | rfl | rfl | rfl <;> (revert i q; decide)

private def cornerSite (i : Fin 3 → Fin 2) : HaahSite := fun a => ((i a : ℕ) : ℤ)

private lemma cornerSite_injective : Function.Injective cornerSite := by
  intro i j hij
  funext a
  have h := congrFun hij a
  simp only [cornerSite, Nat.cast_inj] at h
  exact Fin.ext h

private lemma cornerSite_complement (i : Fin 3 → Fin 2) :
    cornerSite (fun a => 1 - i a) = ![1, 1, 1] - cornerSite i := by
  funext a
  fin_cases a <;> (dsimp [cornerSite]; generalize hx : i _ = x; fin_cases x <;> decide)

private lemma seedPoly_apply_corner (c : Fin 18) (q : Fin 2) (i : Fin 3 → Fin 2) :
    (seedPoly c q).coeff (cornerSite i) = haahCubicSeed c 0 i 1 q := by
  unfold seedPoly
  rw [lr_coeff_sum, Finset.sum_eq_single i]
  · by_cases h1 : haahCubicSeed c 0 i 1 q = 1
    · simp only [h1, ↓reduceIte]
      change (mon (cornerSite i)).coeff (cornerSite i) = 1
      rw [lr_mon_coeff_self]
    · have h0 : haahCubicSeed c 0 i 1 q = 0 :=
        (zmod2_eq_zero_or_one _).resolve_right h1
      simp [h1, h0, AddMonoidAlgebra.coeff_zero]
  · intro j _ hji
    by_cases h1 : haahCubicSeed c 0 j 1 q = 1
    · simp only [h1, ↓reduceIte]
      have hne : cornerSite j ≠ cornerSite i := fun h => hji (cornerSite_injective h)
      change (mon (cornerSite j)).coeff (cornerSite i) = 0
      rw [lr_mon_coeff]; simp [hne]
    · simp [h1, AddMonoidAlgebra.coeff_zero]
  · intro hnot; exact (hnot (Finset.mem_univ i)).elim

private lemma seedPoly_apply_of_not_corner (c : Fin 18) (q : Fin 2) (v : HaahSite)
    (hv : ∀ i : Fin 3 → Fin 2, v ≠ cornerSite i) : (seedPoly c q).coeff v = 0 := by
  unfold seedPoly
  rw [lr_coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h1 : haahCubicSeed c 0 i 1 q = 1
  · simp only [h1, ↓reduceIte]
    have hne : cornerSite i ≠ v := (hv i).symm
    change (mon (cornerSite i)).coeff v = 0
    rw [lr_mon_coeff]; simp [hne]
  · simp [h1, AddMonoidAlgebra.coeff_zero]

private lemma syndrome0_eq (c : Fin 18) (hc1 : 1 ≤ (c : ℕ)) (hc4 : (c : ℕ) ≤ 4)
    (O : HaahConfiguration 3 2 ℤ) (hO : haahFiniteSupport O) (p : HaahSite) :
    haahSyndromeAt (haahCubicSeed c 0) p O =
      (invHom (seedPoly c 0) * toPoly O hO 0 0 + invHom (seedPoly c 1) * toPoly O hO 0 1).coeff p := by
  have hpart : ∀ q : Fin 2,
      (invHom (seedPoly c q) * toPoly O hO 0 q).coeff p =
        ∑ i : Fin 3 → Fin 2, haahCubicSeed c 0 i 1 q * O (p + cornerSite i) 0 q := by
    intro q
    rw [lr_mul_apply]
    let S : Finset HaahSite := Finset.univ.image (fun i : Fin 3 → Fin 2 => -cornerSite i)
    have hsub : (invHom (seedPoly c q)).coeff.support ⊆ S := by
      intro a ha
      have hne : (seedPoly c q).coeff (-a) ≠ 0 := by
        rw [← invHom_apply]; exact Finsupp.mem_support_iff.mp ha
      by_contra hnot
      apply hne
      apply seedPoly_apply_of_not_corner
      intro i hi
      apply hnot
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by rw [← hi, neg_neg]⟩
    rw [Finset.sum_subset hsub (fun a _ ha => by rw [Finsupp.notMem_support_iff.mp ha, zero_mul])]
    rw [Finset.sum_image (fun i _ j _ hij => cornerSite_injective (neg_inj.mp hij))]
    apply Finset.sum_congr rfl
    intro i _
    rw [invHom_apply, neg_neg, seedPoly_apply_corner, toPoly_apply, sub_neg_eq_add]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hpart 0, hpart 1, ← Finset.sum_add_distrib]
  unfold haahSyndromeAt haahVectorPairing
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two]
  simp only [cubicSeed_g0_pureZ c hc1 hc4, zero_mul, zero_add]
  rfl

private lemma syndrome1_eq (c : Fin 18) (hc1 : 1 ≤ (c : ℕ)) (hc4 : (c : ℕ) ≤ 4)
    (O : HaahConfiguration 3 2 ℤ) (hO : haahFiniteSupport O) (p : HaahSite) :
    haahSyndromeAt (haahCubicSeed c 1) p O =
      (mon ![-1, -1, -1] * (seedPoly c 1 * toPoly O hO 1 0 + seedPoly c 0 * toPoly O hO 1 1)).coeff p := by
  have hshift : p - ![-1, -1, -1] = p + ![1, 1, 1] := by
    funext a; fin_cases a <;> simp [sub_eq_add_neg]
  have hpart : ∀ q : Fin 2,
      (seedPoly c (1 - q) * toPoly O hO 1 q).coeff (p + ![1, 1, 1]) =
        ∑ i : Fin 3 → Fin 2, haahCubicSeed c 1 i 0 q * O (p + cornerSite i) 1 q := by
    intro q
    rw [lr_mul_apply]
    let f : (Fin 3 → Fin 2) → HaahSite := fun i => cornerSite (fun a => 1 - i a)
    have hf_inj : Function.Injective f := by
      intro i j hij
      have h1 := cornerSite_injective hij
      funext a
      have ha := congrFun h1 a
      generalize hia : i a = xi
      generalize hja : j a = xj
      rw [hia, hja] at ha
      fin_cases xi <;> fin_cases xj <;> simp_all
    let S : Finset HaahSite := Finset.univ.image f
    have hsub : (seedPoly c (1 - q)).coeff.support ⊆ S := by
      intro a ha
      have hne : (seedPoly c (1 - q)).coeff a ≠ 0 := Finsupp.mem_support_iff.mp ha
      by_contra hnot
      apply hne
      apply seedPoly_apply_of_not_corner
      intro j hj
      apply hnot
      refine Finset.mem_image.mpr ⟨fun b => 1 - j b, Finset.mem_univ _, ?_⟩
      rw [hj]
      dsimp [f]
      congr 1; funext b; generalize hjb : j b = xj; fin_cases xj <;> decide
    rw [Finset.sum_subset hsub (fun a _ ha => by rw [Finsupp.notMem_support_iff.mp ha, zero_mul])]
    rw [Finset.sum_image (fun i _ j _ hij => hf_inj hij)]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [f]
    rw [seedPoly_apply_corner, ← cubicSeed_g1_eq c hc1 hc4, toPoly_apply, cornerSite_complement]
    congr 2
    funext a; fin_cases a <;> (simp only [Pi.add_apply, Pi.sub_apply, vec3_0, vec3_1, vec3_2]; omega)
  rw [mon_mul_apply, hshift, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have h0 := hpart 0
  have h1 := hpart 1
  have h10 : (1 : Fin 2) - 0 = 1 := by decide
  have h11 : (1 : Fin 2) - 1 = 0 := by decide
  rw [h10] at h0
  rw [h11] at h1
  rw [h0, h1, ← Finset.sum_add_distrib]
  unfold haahSyndromeAt haahVectorPairing
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two]
  simp only [cubicSeed_g1_pureX c hc1 hc4, zero_mul, add_zero]
  rfl

private lemma translatedSeed0_eq (c : Fin 18) (hc1 : 1 ≤ (c : ℕ)) (hc4 : (c : ℕ) ≤ 4)
    (u : HaahSite) :
    haahTranslatedSeed (haahCubicSeed c 0) u =
      fromPoly 0 0 (mon u * seedPoly c 0) (mon u * seedPoly c 1) := by
  funext v b q
  unfold haahTranslatedSeed fromPoly
  fin_cases b
  · simp only [↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ite_self]
    apply Finset.sum_eq_zero
    intro i _
    split_ifs
    · exact cubicSeed_g0_pureZ c hc1 hc4 i q
    · rfl
  · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    have hq : (if q = 0 then (mon u * seedPoly c 0).coeff v else (mon u * seedPoly c 1).coeff v) =
        (seedPoly c q).coeff (v - u) := by
      fin_cases q <;> simp [mon_mul_apply]
    rw [hq]
    by_cases hex : ∃ i : Fin 3 → Fin 2, v = u + cornerSite i
    · obtain ⟨i, hi⟩ := hex
      have hvu : v - u = cornerSite i := by rw [hi, add_sub_cancel_left]
      rw [hvu, seedPoly_apply_corner, Finset.sum_eq_single i]
      · simp only [show (fun a : Fin 3 => ((i a : ℕ) : ℤ)) = cornerSite i from rfl, hi, ↓reduceIte]
        simp
      · intro j _ hji
        have hne : v ≠ u + cornerSite j := fun h => hji (cornerSite_injective (add_left_cancel (hi.symm.trans h))).symm
        simp only [show (fun a : Fin 3 => ((j a : ℕ) : ℤ)) = cornerSite j from rfl, hne, ↓reduceIte]
      · intro hnot; exact (hnot (Finset.mem_univ i)).elim
    · push Not at hex
      rw [seedPoly_apply_of_not_corner c q (v - u) (fun i hi => hex i (by rw [← hi]; abel))]
      apply Finset.sum_eq_zero
      intro i _
      have hne : v ≠ u + cornerSite i := hex i
      simp only [show (fun a : Fin 3 => ((i a : ℕ) : ℤ)) = cornerSite i from rfl, hne, ↓reduceIte]

private lemma translatedSeed1_eq (c : Fin 18) (hc1 : 1 ≤ (c : ℕ)) (hc4 : (c : ℕ) ≤ 4)
    (u : HaahSite) :
    haahTranslatedSeed (haahCubicSeed c 1) u =
      fromPoly (mon (u + ![1, 1, 1]) * invHom (seedPoly c 1))
        (mon (u + ![1, 1, 1]) * invHom (seedPoly c 0)) 0 0 := by
  funext v b q
  unfold haahTranslatedSeed fromPoly
  fin_cases b
  · simp only [↓reduceIte]
    have hq : (if q = 0 then (mon (u + ![1, 1, 1]) * invHom (seedPoly c 1)).coeff v
        else (mon (u + ![1, 1, 1]) * invHom (seedPoly c 0)).coeff v) =
        (seedPoly c (1 - q)).coeff (u + ![1, 1, 1] - v) := by
      fin_cases q <;> simp [mon_mul_apply, invHom_apply, neg_sub]
    rw [hq]
    by_cases hex : ∃ i : Fin 3 → Fin 2, v = u + cornerSite i
    · obtain ⟨i, hi⟩ := hex
      have hdiff : u + ![1, 1, 1] - v = cornerSite (fun a => 1 - i a) := by
        rw [hi, cornerSite_complement]
        funext a; simp only [Pi.add_apply, Pi.sub_apply]; omega
      rw [hdiff, seedPoly_apply_corner, ← cubicSeed_g1_eq c hc1 hc4, Finset.sum_eq_single i]
      · simp only [show (fun a : Fin 3 => ((i a : ℕ) : ℤ)) = cornerSite i from rfl, hi, ↓reduceIte]
        simp
      · intro j _ hji
        have hne : v ≠ u + cornerSite j := fun h => hji (cornerSite_injective (add_left_cancel (hi.symm.trans h))).symm
        simp only [show (fun a : Fin 3 => ((j a : ℕ) : ℤ)) = cornerSite j from rfl, hne, ↓reduceIte]
      · intro hnot; exact (hnot (Finset.mem_univ i)).elim
    · push Not at hex
      have hnot : ∀ j : Fin 3 → Fin 2, u + ![1, 1, 1] - v ≠ cornerSite j := by
        intro j hj
        apply hex (fun a => 1 - j a)
        rw [cornerSite_complement]
        funext a
        have ha := congrFun hj a
        simp only [Pi.add_apply, Pi.sub_apply] at ha ⊢
        omega
      rw [seedPoly_apply_of_not_corner c (1 - q) _ hnot]
      apply Finset.sum_eq_zero
      intro i _
      have hne : v ≠ u + cornerSite i := hex i
      simp only [show (fun a : Fin 3 => ((i a : ℕ) : ℤ)) = cornerSite i from rfl, hne, ↓reduceIte]
  · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ite_self]
    apply Finset.sum_eq_zero
    intro i _
    split_ifs
    · exact cubicSeed_g1_pureX c hc1 hc4 i q
    · rfl

private lemma stabilizer_of_poly (c : Fin 18) (hc1 : 1 ≤ (c : ℕ)) (hc4 : (c : ℕ) ≤ 4)
    (hX hZ : LR) :
    fromPoly (mon ![1, 1, 1] * invHom (seedPoly c 1) * hX)
      (mon ![1, 1, 1] * invHom (seedPoly c 0) * hX)
      (seedPoly c 0 * hZ) (seedPoly c 1 * hZ) ∈ haahStabilizer (haahCubicSeed c) := by
  have hZ_mem : fromPoly 0 0 (seedPoly c 0 * hZ) (seedPoly c 1 * hZ) ∈
      haahStabilizer (haahCubicSeed c) := by
    have heq : fromPoly 0 0 (seedPoly c 0 * hZ) (seedPoly c 1 * hZ) =
        ∑ u ∈ hZ.coeff.support, haahTranslatedSeed (haahCubicSeed c 0) u := by
      funext v b q
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
      conv_lhs => rw [lr_sum_mon hZ]
      simp only [Finset.mul_sum, translatedSeed0_eq c hc1 hc4, fromPoly]
      fin_cases b <;> fin_cases q <;> simp [lr_coeff_sum, AddMonoidAlgebra.coeff_zero, mul_comm]
    rw [heq]
    exact Submodule.sum_mem _ (fun u _ => Submodule.subset_span ⟨0, u, rfl⟩)
  have hX_mem : fromPoly (mon ![1, 1, 1] * invHom (seedPoly c 1) * hX)
      (mon ![1, 1, 1] * invHom (seedPoly c 0) * hX) 0 0 ∈
      haahStabilizer (haahCubicSeed c) := by
    have heq : fromPoly (mon ![1, 1, 1] * invHom (seedPoly c 1) * hX)
        (mon ![1, 1, 1] * invHom (seedPoly c 0) * hX) 0 0 =
        ∑ u ∈ hX.coeff.support, haahTranslatedSeed (haahCubicSeed c 1) u := by
      funext v b q
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
      conv_lhs => rw [lr_sum_mon hX]
      simp only [Finset.mul_sum, translatedSeed1_eq c hc1 hc4, fromPoly]
      have hcomm : ∀ (p : LR) (u : HaahSite),
          mon ![1, 1, 1] * p * mon u = mon (u + ![1, 1, 1]) * p := fun p u => by
        rw [← mon_mul]; ring
      fin_cases b <;> fin_cases q <;> simp [lr_coeff_sum, AddMonoidAlgebra.coeff_zero, hcomm]
    rw [heq]
    exact Submodule.sum_mem _ (fun u _ => Submodule.subset_span ⟨1, u, rfl⟩)
  have htot := Submodule.add_mem (haahStabilizer (haahCubicSeed c)) hX_mem hZ_mem
  rw [← fromPoly_add, add_zero, add_zero, zero_add, zero_add] at htot
  exact htot

-- Syndrome box around 0 for width w
private def synBoxFinset (w : ℕ) : Finset HaahSite :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Ico (-1 : ℤ) (w : ℤ))

private lemma mem_synBoxFinset_iff (w : ℕ) (p : HaahSite) :
    p ∈ synBoxFinset w ↔ ∀ a : Fin 3, -1 ≤ p a ∧ p a < (w : ℤ) := by
  unfold synBoxFinset
  simp [Fintype.mem_piFinset, Finset.mem_Ico]

private lemma syndrome_in_synBox (c : Fin 18) (O : HaahConfiguration 3 2 ℤ)
    (u v : HaahSite) (w : ℕ) (hseg : haahIsSegmentFor (haahCubicSeed c) O u v w)
    (g : Fin 2) (p : HaahSite)
    (hnu : p - u ∉ synBoxFinset w) (hnv : p - v ∉ synBoxFinset w) :
    haahSyndromeAt (haahCubicSeed c g) p O = 0 := by
  apply hseg.2 g p
  intro x hx
  funext b q
  unfold haahTranslatedSeed
  apply Finset.sum_eq_zero
  intro i _
  split_ifs with hxi
  · exfalso
    rcases hx with hxu | hxv
    · apply hnu
      rw [mem_synBoxFinset_iff]
      intro a
      have hx1 := hxu a
      have hxa := congrFun hxi a
      simp only [Pi.sub_apply, Pi.add_apply] at hx1 hxa ⊢
      have hi_lo : (0 : ℤ) ≤ ((i a : ℕ) : ℤ) := Nat.cast_nonneg _
      have hi_hi : ((i a : ℕ) : ℤ) ≤ 1 := by
        have := (i a).isLt; omega
      omega
    · apply hnv
      rw [mem_synBoxFinset_iff]
      intro a
      have hx1 := hxv a
      have hxa := congrFun hxi a
      simp only [Pi.sub_apply, Pi.add_apply] at hx1 hxa ⊢
      have hi_lo : (0 : ℤ) ≤ ((i a : ℕ) : ℤ) := Nat.cast_nonneg _
      have hi_hi : ((i a : ℕ) : ℤ) ≤ 1 := by
        have := (i a).isLt; omega
      omega
  · rfl

private lemma synBox_disjoint_of_length_gt (u v : HaahSite) (w : ℕ)
    (hlen : 3 * w < haahSegmentLength u v) (p : HaahSite)
    (hu : p - u ∈ synBoxFinset w) (hv : p - v ∈ synBoxFinset w) : False := by
  rw [mem_synBoxFinset_iff] at hu hv
  have hcoord : ∀ a : Fin 3, (u a - v a).natAbs ≤ w := by
    intro a
    have ha1 := hu a
    have ha2 := hv a
    simp only [Pi.sub_apply] at ha1 ha2
    omega
  have hsum : haahSegmentLength u v ≤ 3 * w := by
    unfold haahSegmentLength
    calc ∑ a : Fin 3, (u a - v a).natAbs
        ≤ ∑ _a : Fin 3, w := Finset.sum_le_sum (fun a _ => hcoord a)
      _ = 3 * w := by simp
  omega

private noncomputable def boxPoly (w : ℕ) (b : synBoxFinset w → ZMod 2) : LR :=
  ∑ t ∈ (synBoxFinset w).attach, if b t = 1 then mon t.1 else 0

private lemma boxPoly_apply (w : ℕ) (b : synBoxFinset w → ZMod 2) (x : HaahSite) :
    (boxPoly w b).coeff x = if hx : x ∈ synBoxFinset w then b ⟨x, hx⟩ else 0 := by
  unfold boxPoly
  rw [lr_coeff_sum]
  by_cases hx : x ∈ synBoxFinset w
  · simp only [hx, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨x, hx⟩]
    · by_cases hb : b ⟨x, hx⟩ = 1
      · simp only [hb, ↓reduceIte]; rw [lr_mon_coeff_self]
      · have hb0 : b ⟨x, hx⟩ = 0 := (zmod2_eq_zero_or_one _).resolve_right hb
        simp [hb, hb0, AddMonoidAlgebra.coeff_zero]
    · intro t _ htx
      have hne : t.1 ≠ x := fun h => htx (Subtype.ext h)
      by_cases hb : b t = 1
      · simp only [hb, ↓reduceIte]; rw [lr_mon_coeff]; simp [hne]
      · simp [hb, AddMonoidAlgebra.coeff_zero]
    · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
  · simp only [hx, ↓reduceDIte]
    apply Finset.sum_eq_zero
    intro t _
    have hne : t.1 ≠ x := fun h => hx (h ▸ t.2)
    by_cases hb : b t = 1
    · simp only [hb, ↓reduceIte]; rw [lr_mon_coeff]; simp [hne]
    · simp [hb, AddMonoidAlgebra.coeff_zero]

private lemma split_box_poly (s : LR) (u v : HaahSite) (w : ℕ)
    (hlen : 3 * w < haahSegmentLength u v)
    (hsupp : ∀ p ∈ s.coeff.support, p - u ∈ synBoxFinset w ∨ p - v ∈ synBoxFinset w) :
    ∃ b1 b2 : synBoxFinset w → ZMod 2,
      s = mon u * boxPoly w b1 + mon v * boxPoly w b2 := by
  let b1 : synBoxFinset w → ZMod 2 := fun t => s.coeff (u + t.1)
  let b2 : synBoxFinset w → ZMod 2 := fun t => s.coeff (v + t.1)
  refine ⟨b1, b2, ?_⟩
  apply lr_ext
  intro p
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mon_mul_apply, mon_mul_apply, boxPoly_apply, boxPoly_apply]
  by_cases hpu : p - u ∈ synBoxFinset w
  · have hpv : p - v ∉ synBoxFinset w := fun hv => synBox_disjoint_of_length_gt u v w hlen p hpu hv
    simp only [hpu, hpv, ↓reduceDIte, add_zero, b1, add_sub_cancel]
  · by_cases hpv : p - v ∈ synBoxFinset w
    · simp only [hpu, hpv, ↓reduceDIte, zero_add, b2, add_sub_cancel]
    · simp only [hpu, hpv, ↓reduceDIte, add_zero]
      by_contra hne
      rcases hsupp p (Finsupp.mem_support_iff.mpr hne) with h | h
      · exact hpu h
      · exact hpv h

-- Unique shift bound M_ideal and uniform witness radius R_ideal
private noncomputable def shiftLenOfPair (f g : LR) (w : ℕ)
    (pair : (synBoxFinset w → ZMod 2) × (synBoxFinset w → ZMod 2)) : ℕ :=
  if h : boxPoly w pair.1 ∉ Ideal.span ({f, g} : Set LR) ∧
      ∃ d : HaahSite, boxPoly w pair.1 + mon d * boxPoly w pair.2 ∈ Ideal.span ({f, g} : Set LR)
  then haahSegmentLength 0 (Classical.choose h.2)
  else 0

private noncomputable def M_ideal (f g : LR) (w : ℕ) : ℕ :=
  Finset.univ.sup (shiftLenOfPair f g w)

private lemma ideal_split_of_length_gt {f g : LR} (hp : CubicIdealProps f g) (w : ℕ)
    (b1 b2 : synBoxFinset w → ZMod 2) (u v : HaahSite)
    (hlen : M_ideal f g w < haahSegmentLength u v)
    (hmem : mon u * boxPoly w b1 + mon v * boxPoly w b2 ∈ Ideal.span ({f, g} : Set LR)) :
    boxPoly w b1 ∈ Ideal.span ({f, g} : Set LR) ∧
      boxPoly w b2 ∈ Ideal.span ({f, g} : Set LR) := by
  let I := Ideal.span ({f, g} : Set LR)
  have hshift : boxPoly w b1 + mon (v - u) * boxPoly w b2 ∈ I := by
    have hmul := Ideal.mul_mem_left I (mon (-u)) hmem
    have heq : mon (-u) * (mon u * boxPoly w b1 + mon v * boxPoly w b2) =
        boxPoly w b1 + mon (v - u) * boxPoly w b2 := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, mon_inv_mul, one_mul, mon_mul, neg_add_eq_sub]
    rwa [heq] at hmul
  have hb1 : boxPoly w b1 ∈ I := by
    by_contra hnot
    have hex : ∃ d : HaahSite, boxPoly w b1 + mon d * boxPoly w b2 ∈ I := ⟨v - u, hshift⟩
    have hcond : boxPoly w b1 ∉ I ∧
        ∃ d : HaahSite, boxPoly w b1 + mon d * boxPoly w b2 ∈ I := ⟨hnot, hex⟩
    let d0 : HaahSite := Classical.choose hcond.2
    have hd0_mem : boxPoly w b1 + mon d0 * boxPoly w b2 ∈ I := Classical.choose_spec hcond.2
    have hdiff : (mon (v - u) + mon d0) * boxPoly w b2 ∈ I := by
      have hadd := Ideal.add_mem I hshift hd0_mem
      have heq : (boxPoly w b1 + mon (v - u) * boxPoly w b2) +
          (boxPoly w b1 + mon d0 * boxPoly w b2) = (mon (v - u) + mon d0) * boxPoly w b2 := by
        have hstep : (boxPoly w b1 + mon (v - u) * boxPoly w b2) +
            (boxPoly w b1 + mon d0 * boxPoly w b2) =
            (mon (v - u) + mon d0) * boxPoly w b2 + (boxPoly w b1 + boxPoly w b1) := by ring
        rw [hstep, lr_add_self, add_zero]
      rwa [heq] at hadd
    rcases hp.isPrime _ _ hdiff with hfac | hb2_mem
    · have hbin : mon (v - u - d0) + 1 ∈ I := by
        have hmul := Ideal.mul_mem_left I (mon (-d0)) hfac
        have heq : mon (-d0) * (mon (v - u) + mon d0) = mon (v - u - d0) + 1 := by
          rw [mul_add, mon_mul, mon_inv_mul, neg_add_eq_sub]
        rwa [heq] at hmul
      have hsub0 : v - u - d0 = 0 := hp.noBinom (v - u - d0) hbin
      have hvu_eq : v - u = d0 := sub_eq_zero.mp hsub0
      have hle : haahSegmentLength 0 d0 ≤ M_ideal f g w := by
        have hsup : shiftLenOfPair f g w (b1, b2) ≤ M_ideal f g w :=
          Finset.le_sup (f := shiftLenOfPair f g w) (Finset.mem_univ (b1, b2))
        dsimp only [shiftLenOfPair] at hsup
        rw [dif_pos hcond] at hsup
        exact hsup
      have hlen_eq : haahSegmentLength u v = haahSegmentLength 0 d0 := by
        rw [← hvu_eq]
        unfold haahSegmentLength
        apply Finset.sum_congr rfl
        intro a _
        simp only [Pi.zero_apply, Pi.sub_apply, zero_sub, Int.natAbs_neg]
        rw [← Int.natAbs_neg (u a - v a)]
        congr 1
        omega
      omega
    · apply hnot
      have hadd := Ideal.add_mem I hshift (Ideal.mul_mem_left I (mon (v - u)) hb2_mem)
      have heq : boxPoly w b1 + mon (v - u) * boxPoly w b2 + mon (v - u) * boxPoly w b2 =
          boxPoly w b1 := by rw [add_assoc, lr_add_self, add_zero]
      rwa [heq] at hadd
  refine ⟨hb1, ?_⟩
  have hterm : mon (v - u) * boxPoly w b2 ∈ I := by
    have hadd := Ideal.add_mem I hshift hb1
    have heq : boxPoly w b1 + mon (v - u) * boxPoly w b2 + boxPoly w b1 =
        mon (v - u) * boxPoly w b2 := by
      rw [add_comm (boxPoly w b1), add_assoc, lr_add_self, add_zero]
    rwa [heq] at hadd
  have hmul := Ideal.mul_mem_left I (mon (-(v - u))) hterm
  rwa [← mul_assoc, mon_inv_mul, one_mul] at hmul

private def polyRadius (p : LR) : ℕ :=
  p.coeff.support.sup (fun x : HaahSite => max (max (x 0).natAbs (x 1).natAbs) (x 2).natAbs)

private lemma polyRadius_bound (p : LR) (x : HaahSite) (hx : x ∈ p.coeff.support) (a : Fin 3) :
    (x a).natAbs ≤ polyRadius p := by
  have h1 := Finset.le_sup (f := fun x : HaahSite => max (max (x 0).natAbs (x 1).natAbs) (x 2).natAbs) hx
  fin_cases a
  · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h1
  · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h1
  · exact le_trans (le_max_right _ _) h1

private noncomputable def witnessRadiusOfBox (f g : LR) (w : ℕ) (b : synBoxFinset w → ZMod 2) : ℕ :=
  if h : ∃ p q : LR, f * p + g * q = boxPoly w b
  then max (polyRadius (Classical.choose h)) (polyRadius (Classical.choose (Classical.choose_spec h)))
  else 0

private noncomputable def R_ideal (f g : LR) (w : ℕ) : ℕ :=
  Finset.univ.sup (witnessRadiusOfBox f g w)

private lemma exists_bounded_witness (f g : LR) (w : ℕ) (b : synBoxFinset w → ZMod 2)
    (hmem : boxPoly w b ∈ Ideal.span ({f, g} : Set LR)) :
    ∃ p q : LR, f * p + g * q = boxPoly w b ∧
      (∀ x ∈ p.coeff.support, ∀ a : Fin 3, (x a).natAbs ≤ R_ideal f g w) ∧
      (∀ x ∈ q.coeff.support, ∀ a : Fin 3, (x a).natAbs ≤ R_ideal f g w) := by
  have hex : ∃ p q : LR, f * p + g * q = boxPoly w b := by
    rw [Ideal.mem_span_pair] at hmem
    obtain ⟨p, q, hpq⟩ := hmem
    exact ⟨p, q, by simpa [mul_comm] using hpq⟩
  let p := Classical.choose hex
  let q := Classical.choose (Classical.choose_spec hex)
  have hpq : f * p + g * q = boxPoly w b := Classical.choose_spec (Classical.choose_spec hex)
  have hle : max (polyRadius p) (polyRadius q) ≤ R_ideal f g w := by
    have hsup : witnessRadiusOfBox f g w b ≤ R_ideal f g w :=
      Finset.le_sup (f := witnessRadiusOfBox f g w) (Finset.mem_univ b)
    dsimp only [witnessRadiusOfBox] at hsup
    rw [dif_pos hex] at hsup
    exact hsup
  refine ⟨p, q, hpq, ?_, ?_⟩
  · intro x hx a
    exact (polyRadius_bound p x hx a).trans ((le_max_left _ _).trans hle)
  · intro x hx a
    exact (polyRadius_bound q x hx a).trans ((le_max_right _ _).trans hle)

-- ============================================================
-- Part 5: Disconnection Lemma and Proof of Audit.A3818.claim_4
-- ============================================================

private lemma haahSiteAdjacent_dist_le_one (c : Fin 18) (x y : HaahSite)
    (hadj : haahSiteAdjacent c x y) (a : Fin 3) : (x a - y a).natAbs ≤ 1 := by
  obtain ⟨g, p, hx, hy⟩ := hadj
  have hbox : ∀ z : HaahSite, haahTranslatedSeed (haahCubicSeed c g) p z ≠ 0 →
      p a ≤ z a ∧ z a ≤ p a + 1 := by
    intro z hz
    by_contra hnot
    apply hz
    funext b q
    unfold haahTranslatedSeed
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hzi
    · exfalso
      apply hnot
      have hza := congrFun hzi a
      simp only [Pi.add_apply] at hza
      have hi0 : (0 : ℤ) ≤ ((i a : ℕ) : ℤ) := Nat.cast_nonneg _
      have hi1 : ((i a : ℕ) : ℤ) ≤ 1 := by have := (i a).isLt; omega
      omega
    · rfl
  have hx' := hbox x hx
  have hy' := hbox y hy
  omega

private lemma not_connected_of_separated (c : Fin 18) (O' : HaahConfiguration 3 2 ℤ)
    (u v : HaahSite) (w K : ℕ) (hwK : w ≤ K)
    (hO' : ∀ x ∈ haahConfigurationSupport O',
      (∀ a : Fin 3, (x a - u a).natAbs ≤ K) ∨ (∀ a : Fin 3, (x a - v a).natAbs ≤ K))
    (hlen : 3 * (2 * K + 2) < haahSegmentLength u v) :
    ¬ haahConnectedSegmentFor (haahCubicSeed c) O' u v w := by
  have hex_coord : ∃ a0 : Fin 3, 2 * K + 2 < (u a0 - v a0).natAbs := by
    by_contra hall
    push Not at hall
    have hsum : haahSegmentLength u v ≤ 3 * (2 * K + 2) := by
      unfold haahSegmentLength
      calc ∑ a : Fin 3, (u a - v a).natAbs
          ≤ ∑ _a : Fin 3, (2 * K + 2) := Finset.sum_le_sum (fun a _ => hall a)
        _ = 3 * (2 * K + 2) := by simp
    omega
  obtain ⟨a0, ha0⟩ := hex_coord
  rintro ⟨a, ha_mem, b, hb_mem, hpath⟩
  have ha_near : (a a0 - u a0).natAbs ≤ K := by
    have h := ha_mem a0; omega
  have hb_nearV : (b a0 - v a0).natAbs ≤ K := by
    have h := hb_mem a0; omega
  have hb_not_nearU : ¬ (b a0 - u a0).natAbs ≤ K := by
    intro hbU; omega
  have hmem_dichot : ∀ x ∈ haahConfigurationSupport O' ∪ {a, b},
      (x a0 - u a0).natAbs ≤ K ∨ (x a0 - v a0).natAbs ≤ K := by
    intro x hx
    rcases hx with hO | hab
    · rcases hO' x hO with hu' | hv'
      · exact Or.inl (hu' a0)
      · exact Or.inr (hv' a0)
    · rcases hab with rfl | rfl
      · exact Or.inl ha_near
      · exact Or.inr hb_nearV
  have hreach : ∀ x, Relation.ReflTransGen
      (fun x y => x ∈ haahConfigurationSupport O' ∪ {a, b} ∧
        y ∈ haahConfigurationSupport O' ∪ {a, b} ∧
        haahSiteAdjacentFor (haahCubicSeed c) x y) x b →
      (x a0 - u a0).natAbs ≤ K → (b a0 - u a0).natAbs ≤ K := by
    intro x hrx
    induction hrx using Relation.ReflTransGen.head_induction_on with
    | refl => intro h; exact h
    | head hstep _ ih =>
      intro hxU
      apply ih
      rcases hmem_dichot _ hstep.2.1 with hyU | hyV
      · exact hyU
      · exfalso
        have hdist := haahSiteAdjacent_dist_le_one c _ _ hstep.2.2 a0
        omega
  exact hb_not_nearU (hreach a hpath ha_near)

theorem solution : Audit.A3818.claim_4 := by
  intro c hc1 hc4 w hw
  have hpZ : CubicIdealProps (seedPoly c 0) (seedPoly c 1) := cubic_idealProps c hc1 hc4
  have hpX : CubicIdealProps (invHom (seedPoly c 0)) (invHom (seedPoly c 1)) :=
    cubicIdealProps_invHom hpZ
  let R : ℕ := max (R_ideal (invHom (seedPoly c 0)) (invHom (seedPoly c 1)) w)
    (R_ideal (seedPoly c 0) (seedPoly c 1) w) + 1
  let K : ℕ := max R w
  let M : ℕ := max (3 * w)
    (max (M_ideal (invHom (seedPoly c 0)) (invHom (seedPoly c 1)) w)
      (max (M_ideal (seedPoly c 0) (seedPoly c 1) w) (3 * (2 * K + 2))))
  refine ⟨M, ?_⟩
  intro O u v hnt
  by_contra hgt
  push Not at hgt
  have hlen_3w : 3 * w < haahSegmentLength u v := lt_of_le_of_lt (le_max_left _ _) hgt
  have hlen_MX : M_ideal (invHom (seedPoly c 0)) (invHom (seedPoly c 1)) w < haahSegmentLength u v :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hgt
  have hlen_MZ : M_ideal (seedPoly c 0) (seedPoly c 1) w < haahSegmentLength u v :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hgt
  have hlen_sep : 3 * (2 * K + 2) < haahSegmentLength u v :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hgt
  have hseg : haahIsSegmentFor (haahCubicSeed c) O u v w := hnt.1
  have hO : haahFiniteSupport O := hseg.1
  let pX0 : LR := toPoly O hO 0 0
  let pX1 : LR := toPoly O hO 0 1
  let pZ0 : LR := toPoly O hO 1 0
  let pZ1 : LR := toPoly O hO 1 1
  let sZ : LR := invHom (seedPoly c 0) * pX0 + invHom (seedPoly c 1) * pX1
  let sX : LR := mon ![-1, -1, -1] * (seedPoly c 1 * pZ0 + seedPoly c 0 * pZ1)
  have hsZ_supp : ∀ p ∈ sZ.coeff.support, p - u ∈ synBoxFinset w ∨ p - v ∈ synBoxFinset w := by
    intro p hp
    by_contra hnot
    push Not at hnot
    have h0 := syndrome_in_synBox c O u v w hseg 0 p hnot.1 hnot.2
    rw [syndrome0_eq c hc1 hc4 O hO p] at h0
    exact Finsupp.mem_support_iff.mp hp h0
  have hsX_supp : ∀ p ∈ sX.coeff.support, p - u ∈ synBoxFinset w ∨ p - v ∈ synBoxFinset w := by
    intro p hp
    by_contra hnot
    push Not at hnot
    have h0 := syndrome_in_synBox c O u v w hseg 1 p hnot.1 hnot.2
    rw [syndrome1_eq c hc1 hc4 O hO p] at h0
    exact Finsupp.mem_support_iff.mp hp h0
  obtain ⟨bZ1, bZ2, hsZ_split⟩ := split_box_poly sZ u v w hlen_3w hsZ_supp
  obtain ⟨bX1, bX2, hsX_split⟩ := split_box_poly sX u v w hlen_3w hsX_supp
  have hsZ_mem : mon u * boxPoly w bZ1 + mon v * boxPoly w bZ2 ∈
      Ideal.span ({invHom (seedPoly c 0), invHom (seedPoly c 1)} : Set LR) := by
    rw [← hsZ_split, Ideal.mem_span_pair]
    exact ⟨pX0, pX1, by dsimp [sZ]; ring⟩
  have hsX_mem : mon u * boxPoly w bX1 + mon v * boxPoly w bX2 ∈
      Ideal.span ({seedPoly c 0, seedPoly c 1} : Set LR) := by
    rw [← hsX_split, Ideal.mem_span_pair]
    refine ⟨mon ![-1, -1, -1] * pZ1, mon ![-1, -1, -1] * pZ0, ?_⟩
    dsimp [sX]; ring
  obtain ⟨hbZ1, hbZ2⟩ := ideal_split_of_length_gt hpX w bZ1 bZ2 u v hlen_MX hsZ_mem
  obtain ⟨hbX1, hbX2⟩ := ideal_split_of_length_gt hpZ w bX1 bX2 u v hlen_MZ hsX_mem
  obtain ⟨qX0u, qX1u, hqXu, hqX0u_bnd, hqX1u_bnd⟩ :=
    exists_bounded_witness (invHom (seedPoly c 0)) (invHom (seedPoly c 1)) w bZ1 hbZ1
  obtain ⟨qX0v, qX1v, hqXv, hqX0v_bnd, hqX1v_bnd⟩ :=
    exists_bounded_witness (invHom (seedPoly c 0)) (invHom (seedPoly c 1)) w bZ2 hbZ2
  obtain ⟨rZ1u, rZ0u, hrZu, hrZ1u_bnd, hrZ0u_bnd⟩ :=
    exists_bounded_witness (seedPoly c 0) (seedPoly c 1) w bX1 hbX1
  obtain ⟨rZ1v, rZ0v, hrZv, hrZ1v_bnd, hrZ0v_bnd⟩ :=
    exists_bounded_witness (seedPoly c 0) (seedPoly c 1) w bX2 hbX2
  let qZ0u : LR := mon ![1, 1, 1] * rZ0u
  let qZ1u : LR := mon ![1, 1, 1] * rZ1u
  let qZ0v : LR := mon ![1, 1, 1] * rZ0v
  let qZ1v : LR := mon ![1, 1, 1] * rZ1v
  let pX0' : LR := mon u * qX0u + mon v * qX0v
  let pX1' : LR := mon u * qX1u + mon v * qX1v
  let pZ0' : LR := mon u * qZ0u + mon v * qZ0v
  let pZ1' : LR := mon u * qZ1u + mon v * qZ1v
  let O' : HaahConfiguration 3 2 ℤ := fromPoly pX0' pX1' pZ0' pZ1'
  have hO'_fin : haahFiniteSupport O' := fromPoly_finiteSupport pX0' pX1' pZ0' pZ1'
  have htoPoly' : toPoly O' hO'_fin 0 0 = pX0' ∧ toPoly O' hO'_fin 0 1 = pX1' ∧
      toPoly O' hO'_fin 1 0 = pZ0' ∧ toPoly O' hO'_fin 1 1 = pZ1' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply lr_ext; intro x; simp [toPoly_apply, O', fromPoly])
  have hsZ_eq : invHom (seedPoly c 0) * pX0' + invHom (seedPoly c 1) * pX1' = sZ := by
    rw [hsZ_split]
    dsimp [pX0', pX1']
    calc invHom (seedPoly c 0) * (mon u * qX0u + mon v * qX0v) +
          invHom (seedPoly c 1) * (mon u * qX1u + mon v * qX1v)
        = mon u * (invHom (seedPoly c 0) * qX0u + invHom (seedPoly c 1) * qX1u) +
          mon v * (invHom (seedPoly c 0) * qX0v + invHom (seedPoly c 1) * qX1v) := by ring
      _ = mon u * boxPoly w bZ1 + mon v * boxPoly w bZ2 := by rw [hqXu, hqXv]
  have hsX_eq : mon ![-1, -1, -1] * (seedPoly c 1 * pZ0' + seedPoly c 0 * pZ1') = sX := by
    rw [hsX_split]
    dsimp [pZ0', pZ1', qZ0u, qZ1u, qZ0v, qZ1v]
    have hinv1 : mon ![-1, -1, -1] * mon ![1, 1, 1] = 1 := by
      have : (![-1, -1, -1] : HaahSite) = -![1, 1, 1] := by funext a; fin_cases a <;> decide
      rw [this, mon_inv_mul]
    calc mon ![-1, -1, -1] *
          (seedPoly c 1 * (mon u * (mon ![1, 1, 1] * rZ0u) + mon v * (mon ![1, 1, 1] * rZ0v)) +
           seedPoly c 0 * (mon u * (mon ![1, 1, 1] * rZ1u) + mon v * (mon ![1, 1, 1] * rZ1v)))
        = (mon ![-1, -1, -1] * mon ![1, 1, 1]) *
          (mon u * (seedPoly c 0 * rZ1u + seedPoly c 1 * rZ0u) +
           mon v * (seedPoly c 0 * rZ1v + seedPoly c 1 * rZ0v)) := by ring
      _ = mon u * boxPoly w bX1 + mon v * boxPoly w bX2 := by rw [hinv1, one_mul, hrZu, hrZv]
  have hO'_seg : haahIsSegmentFor (haahCubicSeed c) O' u v w := by
    refine ⟨hO'_fin, ?_⟩
    intro g p htr
    have h0 := hseg.2 g p htr
    fin_cases g
    · change haahSyndromeAt (haahCubicSeed c 0) p O' = 0
      change haahSyndromeAt (haahCubicSeed c 0) p O = 0 at h0
      rw [syndrome0_eq c hc1 hc4 O' hO'_fin p, htoPoly'.1, htoPoly'.2.1, hsZ_eq]
      rw [syndrome0_eq c hc1 hc4 O hO p] at h0
      exact h0
    · change haahSyndromeAt (haahCubicSeed c 1) p O' = 0
      change haahSyndromeAt (haahCubicSeed c 1) p O = 0 at h0
      rw [syndrome1_eq c hc1 hc4 O' hO'_fin p, htoPoly'.2.2.1, htoPoly'.2.2.2, hsX_eq]
      rw [syndrome1_eq c hc1 hc4 O hO p] at h0
      exact h0
  have hO'_stab : O' - O ∈ haahStabilizer (haahCubicSeed c) := by
    have hkerX : invHom (seedPoly c 0) * (pX0' + pX0) + invHom (seedPoly c 1) * (pX1' + pX1) = 0 := by
      calc invHom (seedPoly c 0) * (pX0' + pX0) + invHom (seedPoly c 1) * (pX1' + pX1)
          = (invHom (seedPoly c 0) * pX0' + invHom (seedPoly c 1) * pX1') + sZ := by dsimp [sZ]; ring
        _ = 0 := by rw [hsZ_eq, lr_add_self]
    obtain ⟨hX', hpX0_diff, hpX1_diff⟩ := hpX.exact (pX0' + pX0) (pX1' + pX1) hkerX
    have hkerZ : seedPoly c 0 * (pZ1' + pZ1) + seedPoly c 1 * (pZ0' + pZ0) = 0 := by
      have h1 : mon ![-1, -1, -1] * (seedPoly c 1 * (pZ0' + pZ0) + seedPoly c 0 * (pZ1' + pZ1)) = 0 := by
        calc mon ![-1, -1, -1] * (seedPoly c 1 * (pZ0' + pZ0) + seedPoly c 0 * (pZ1' + pZ1))
            = mon ![-1, -1, -1] * (seedPoly c 1 * pZ0' + seedPoly c 0 * pZ1') + sX := by dsimp [sX]; ring
          _ = 0 := by rw [hsX_eq, lr_add_self]
      have h2 := congrArg (mon ![1, 1, 1] * ·) h1
      have hinv1 : mon ![1, 1, 1] * mon ![-1, -1, -1] = 1 := by
        have : (![-1, -1, -1] : HaahSite) = -![1, 1, 1] := by funext a; fin_cases a <;> decide
        rw [this, mul_comm, mon_inv_mul]
      rw [← mul_assoc, hinv1, one_mul, mul_zero, add_comm] at h2
      exact h2
    obtain ⟨hZ, hpZ1_diff, hpZ0_diff⟩ := hpZ.exact (pZ1' + pZ1) (pZ0' + pZ0) hkerZ
    let hX : LR := mon ![-1, -1, -1] * hX'
    have hX0_eq : pX0' + pX0 = mon ![1, 1, 1] * invHom (seedPoly c 1) * hX := by
      rw [hpX0_diff]
      dsimp [hX]
      have hinv1 : mon ![1, 1, 1] * mon ![-1, -1, -1] = 1 := by
        have : (![-1, -1, -1] : HaahSite) = -![1, 1, 1] := by funext a; fin_cases a <;> decide
        rw [this, mul_comm, mon_inv_mul]
      calc invHom (seedPoly c 1) * hX'
          = (mon ![1, 1, 1] * mon ![-1, -1, -1]) * (invHom (seedPoly c 1) * hX') := by rw [hinv1, one_mul]
        _ = mon ![1, 1, 1] * invHom (seedPoly c 1) * (mon ![-1, -1, -1] * hX') := by ring
    have hX1_eq : pX1' + pX1 = mon ![1, 1, 1] * invHom (seedPoly c 0) * hX := by
      rw [hpX1_diff]
      dsimp [hX]
      have hinv1 : mon ![1, 1, 1] * mon ![-1, -1, -1] = 1 := by
        have : (![-1, -1, -1] : HaahSite) = -![1, 1, 1] := by funext a; fin_cases a <;> decide
        rw [this, mul_comm, mon_inv_mul]
      calc invHom (seedPoly c 0) * hX'
          = (mon ![1, 1, 1] * mon ![-1, -1, -1]) * (invHom (seedPoly c 0) * hX') := by rw [hinv1, one_mul]
        _ = mon ![1, 1, 1] * invHom (seedPoly c 0) * (mon ![-1, -1, -1] * hX') := by ring
    have hsub_eq : O' - O =
        fromPoly (mon ![1, 1, 1] * invHom (seedPoly c 1) * hX)
          (mon ![1, 1, 1] * invHom (seedPoly c 0) * hX)
          (seedPoly c 0 * hZ) (seedPoly c 1 * hZ) := by
      rw [haahConfig_sub_eq_add]
      conv_lhs => rw [← fromPoly_toPoly O hO]
      dsimp [O', pX0, pX1, pZ0, pZ1]
      rw [← fromPoly_add, hX0_eq, hX1_eq, hpZ0_diff, hpZ1_diff]
    rw [hsub_eq]
    exact stabilizer_of_poly c hc1 hc4 hX hZ
  have hO'_supp : ∀ x ∈ haahConfigurationSupport O',
      (∀ a : Fin 3, (x a - u a).natAbs ≤ K) ∨ (∀ a : Fin 3, (x a - v a).natAbs ≤ K) := by
    have hmon_bnd : ∀ (s : HaahSite) (q : LR) (B : ℕ),
        (∀ y ∈ q.coeff.support, ∀ a : Fin 3, (y a).natAbs ≤ B) →
        ∀ x ∈ (mon s * q).coeff.support, ∀ a : Fin 3, (x a - s a).natAbs ≤ B := by
      intro s q B hq x hx a
      have hx' : x - s ∈ q.coeff.support := by
        rw [Finsupp.mem_support_iff] at hx ⊢
        rwa [mon_mul_apply] at hx
      exact hq (x - s) hx' a
    have hshift1_bnd : ∀ (q : LR) (B : ℕ),
        (∀ y ∈ q.coeff.support, ∀ a : Fin 3, (y a).natAbs ≤ B) →
        ∀ y ∈ (mon ![1, 1, 1] * q).coeff.support, ∀ a : Fin 3, (y a).natAbs ≤ B + 1 := by
      intro q B hq y hy a
      have h1 := hmon_bnd ![1, 1, 1] q B hq y hy a
      have h1a : (![1, 1, 1] : HaahSite) a = 1 := by fin_cases a <;> rfl
      rw [h1a] at h1
      omega
    have hRX : R_ideal (invHom (seedPoly c 0)) (invHom (seedPoly c 1)) w ≤ K :=
      le_trans (le_trans (le_max_left _ _) (Nat.le_succ _)) (le_max_left R w)
    have hRZ : R_ideal (seedPoly c 0) (seedPoly c 1) w + 1 ≤ K :=
      le_trans (Nat.add_le_add_right (le_max_right _ _) 1) (le_max_left R w)
    intro x hx
    have hmem : x ∈ pX0'.coeff.support ∨ x ∈ pX1'.coeff.support ∨ x ∈ pZ0'.coeff.support ∨ x ∈ pZ1'.coeff.support := by
      by_contra hall
      push Not at hall
      obtain ⟨h1, h2, h3, h4⟩ := hall
      rw [Finsupp.notMem_support_iff] at h1 h2 h3 h4
      apply hx
      funext b q
      fin_cases b <;> fin_cases q <;> simp [O', fromPoly, h1, h2, h3, h4]
    rcases hmem with hx' | hx' | hx' | hx'
    · rcases lr_support_add _ _ hx' with hu' | hv'
      · exact Or.inl (fun a => (hmon_bnd u qX0u _ hqX0u_bnd x hu' a).trans hRX)
      · exact Or.inr (fun a => (hmon_bnd v qX0v _ hqX0v_bnd x hv' a).trans hRX)
    · rcases lr_support_add _ _ hx' with hu' | hv'
      · exact Or.inl (fun a => (hmon_bnd u qX1u _ hqX1u_bnd x hu' a).trans hRX)
      · exact Or.inr (fun a => (hmon_bnd v qX1v _ hqX1v_bnd x hv' a).trans hRX)
    · rcases lr_support_add _ _ hx' with hu' | hv'
      · exact Or.inl (fun a => (hmon_bnd u qZ0u _ (hshift1_bnd rZ0u _ hrZ0u_bnd) x hu' a).trans hRZ)
      · exact Or.inr (fun a => (hmon_bnd v qZ0v _ (hshift1_bnd rZ0v _ hrZ0v_bnd) x hv' a).trans hRZ)
    · rcases lr_support_add _ _ hx' with hu' | hv'
      · exact Or.inl (fun a => (hmon_bnd u qZ1u _ (hshift1_bnd rZ1u _ hrZ1u_bnd) x hu' a).trans hRZ)
      · exact Or.inr (fun a => (hmon_bnd v qZ1v _ (hshift1_bnd rZ1v _ hrZ1v_bnd) x hv' a).trans hRZ)
  have hconn := hnt.2 O' hO'_seg hO'_stab
  exact not_connected_of_separated c O' u v w K (le_max_right R w) hO'_supp hlen_sep hconn

end Sub.S6447
