import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7735

noncomputable def mulSub {n : ℕ} (c : GaloisField 2 n)
    (B : Submodule (ZMod 2) (GaloisField 2 n)) : Submodule (ZMod 2) (GaloisField 2 n) :=
  B.map (LinearMap.mulLeft (ZMod 2) c)

theorem mulSub_one {n : ℕ} (B : Submodule (ZMod 2) (GaloisField 2 n)) : mulSub 1 B = B := by
  rw [mulSub, show LinearMap.mulLeft (ZMod 2) (1 : GaloisField 2 n) = LinearMap.id by
    ext x
    simp, Submodule.map_id]

theorem mulSub_mul {n : ℕ} (c d : GaloisField 2 n)
    (B : Submodule (ZMod 2) (GaloisField 2 n)) :
    mulSub c (mulSub d B) = mulSub (c * d) B := by
  ext x
  simp only [mulSub, Submodule.mem_map, LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by rw [mul_assoc]⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨d * z, ⟨z, hz, rfl⟩, by rw [mul_assoc]⟩

theorem mulSub_injective {n : ℕ} {c : GaloisField 2 n} (hc : c ≠ 0) :
    Function.Injective (mulSub c) := by
  intro A B h
  have h' := congrArg (mulSub c⁻¹) h
  rwa [mulSub_mul, mulSub_mul, inv_mul_cancel₀ hc, mulSub_one, mulSub_one] at h'

theorem mulSub_span {n : ℕ} (c x y : GaloisField 2 n) :
    mulSub c (Submodule.span (ZMod 2) {x, y}) = Submodule.span (ZMod 2) {c * x, c * y} := by
  rw [mulSub, Submodule.map_span]
  congr 1
  ext z
  simp [LinearMap.mulLeft_apply, eq_comm]

theorem mulSub_mono {n : ℕ} (c : GaloisField 2 n)
    {A B : Submodule (ZMod 2) (GaloisField 2 n)} (h : A ≤ B) : mulSub c A ≤ mulSub c B :=
  Submodule.map_mono h

theorem mulSub_mem {n : ℕ} {c : GaloisField 2 n} (hc : c ≠ 0)
    (x : GaloisField 2 n) (B : Submodule (ZMod 2) (GaloisField 2 n)) :
    c * x ∈ mulSub c B ↔ x ∈ B := by
  rw [mulSub, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rw [← mul_left_cancel₀ hc hxy]
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem pow_mod_of_pow_eq_one {E : Type*} [Monoid E] {α : E} {m : ℕ}
    (hα : α ^ m = 1) (a : ℕ) : α ^ (a % m) = α ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a m]
  rw [pow_add, pow_mul, hα, one_pow, one_mul]

theorem two_pow_sub_one_ne_zero {n : ℕ} (hn : 1 ≤ n) : 2 ^ n - 1 ≠ 0 := by
  have h : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

theorem primPow_ne_zero {n : ℕ} {α : GaloisField 2 n}
    (hα : IsPrimitiveRoot α (2 ^ n - 1)) (hn : 1 ≤ n) (i : ZMod (2 ^ n - 1)) :
    α ^ i.val ≠ 0 :=
  pow_ne_zero _ (hα.ne_zero (two_pow_sub_one_ne_zero hn))

theorem primPow_add {n : ℕ} {α : GaloisField 2 n}
    (hα : IsPrimitiveRoot α (2 ^ n - 1)) (hn : 1 ≤ n) (a b : ZMod (2 ^ n - 1)) :
    α ^ (a + b).val = α ^ a.val * α ^ b.val := by
  haveI : NeZero (2 ^ n - 1) := ⟨two_pow_sub_one_ne_zero hn⟩
  rw [ZMod.val_add, pow_mod_of_pow_eq_one hα.pow_eq_one, pow_add]

theorem primPow_ne_one {n : ℕ} {α : GaloisField 2 n}
    (hα : IsPrimitiveRoot α (2 ^ n - 1)) (hn : 1 ≤ n) {a : ZMod (2 ^ n - 1)}
    (ha : a ≠ 0) : α ^ a.val ≠ 1 := by
  intro h
  haveI : NeZero (2 ^ n - 1) := ⟨two_pow_sub_one_ne_zero hn⟩
  have hdvd := (hα.pow_eq_one_iff_dvd a.val).mp h
  have hlt := ZMod.val_lt a
  have hpos : 0 < a.val := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact ha ((ZMod.val_eq_zero a).mp h0)
  have hk : 0 < 2 ^ n - 1 := Nat.pos_of_ne_zero (two_pow_sub_one_ne_zero hn)
  have hle := Nat.le_of_dvd hpos hdvd
  omega

def IsSingerSteiner {n : ℕ} (k : ℕ) (α : GaloisField 2 n)
    (D : Finset (Submodule (ZMod 2) (GaloisField 2 n))) : Prop :=
  (∀ B ∈ D, Module.finrank (ZMod 2) B = k) ∧
  (∀ U : Submodule (ZMod 2) (GaloisField 2 n), Module.finrank (ZMod 2) U = 2 →
    ∃! B, B ∈ D ∧ U ≤ B) ∧
  (∀ B ∈ D, ∀ i : ZMod (2 ^ n - 1), mulSub (α ^ i.val) B ∈ D)

def IsTransversal {n : ℕ} (α : GaloisField 2 n)
    (D R : Finset (Submodule (ZMod 2) (GaloisField 2 n))) : Prop :=
  (∀ r ∈ R, r ∈ D) ∧
  (∀ B ∈ D, ∃ r ∈ R, ∃ i : ZMod (2 ^ n - 1), B = mulSub (α ^ i.val) r) ∧
  (∀ r1 ∈ R, ∀ r2 ∈ R, r1 ≠ r2 → ∀ i : ZMod (2 ^ n - 1), mulSub (α ^ i.val) r1 ≠ r2)

theorem zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  haveI : NeZero 2 := ⟨by norm_num⟩
  have hv := ZMod.val_lt c
  have h : c.val = 0 ∨ c.val = 1 := by omega
  rcases h with h | h
  · left
    exact (ZMod.val_eq_zero c).mp h
  · right
    apply ZMod.val_injective 2
    rw [h]
    decide

theorem occurs_in_representative {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {α : GaloisField 2 n} (hα : IsPrimitiveRoot α (2 ^ n - 1))
    {D R : Finset (Submodule (ZMod 2) (GaloisField 2 n))}
    (hD : IsSingerSteiner k α D) (hR : IsTransversal α D R)
    (a : ZMod (2 ^ n - 1)) (ha : a ≠ 0) :
    ∃ r ∈ R, ∃ x ∈ r, ∃ y ∈ r, x ≠ y ∧
      ∃ i : ZMod (2 ^ n - 1), x = α ^ (a + i).val ∧ y = α ^ i.val := by
  have hn1 : 1 ≤ n := by omega
  haveI : NeZero (2 ^ n - 1) := ⟨two_pow_sub_one_ne_zero hn1⟩
  classical
  have hli : LinearIndependent (ZMod 2) ![1, α ^ a.val] := by
    rw [linearIndependent_fin2]
    refine ⟨primPow_ne_zero hα hn1 a, ?_⟩
    intro c hc
    rcases zmod2_eq_zero_or_one c with h0 | h1
    · rw [h0, zero_smul] at hc
      exact zero_ne_one hc
    · rw [h1, one_smul] at hc
      exact primPow_ne_one hα hn1 ha hc
  set U0 : Submodule (ZMod 2) (GaloisField 2 n) :=
    Submodule.span (ZMod 2) {(1 : GaloisField 2 n), α ^ a.val} with hU0
  have hdim : Module.finrank (ZMod 2) U0 = 2 := by
    have h2 : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range ![1, α ^ a.val])) = 2 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hrange : Set.range ![1, α ^ a.val] = ({(1 : GaloisField 2 n), α ^ a.val} : Set _) := by
      ext z
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [hrange] at h2
    exact h2
  obtain ⟨K0, hK0, huniq⟩ := hD.2.1 U0 hdim
  obtain ⟨r, hrR, i, hi⟩ := hR.2.1 K0 hK0.1
  have hK0' : U0 ≤ mulSub (α ^ i.val) r := by
    rw [← hi]
    exact hK0.2
  have hcancel : α ^ (-i).val * α ^ i.val = 1 := by
    have h := primPow_add hα hn1 (-i) i
    rw [neg_add_cancel, ZMod.val_zero, pow_zero] at h
    exact h.symm
  have hspan : mulSub (α ^ (-i).val) U0 =
      Submodule.span (ZMod 2) {α ^ (-i).val * 1, α ^ (-i).val * α ^ a.val} := by
    rw [hU0, mulSub_span]
  have hle : mulSub (α ^ (-i).val) U0 ≤ r := by
    have h := mulSub_mono (α ^ (-i).val) hK0'
    rwa [mulSub_mul, hcancel, mulSub_one] at h
  have hy : α ^ (-i).val ∈ r := by
    apply hle
    rw [hspan]
    have h1 : α ^ (-i).val * 1 = α ^ (-i).val := mul_one _
    rw [h1]
    exact Submodule.subset_span (by simp)
  have hx : α ^ (a + -i).val ∈ r := by
    apply hle
    rw [hspan]
    have hcomm : a + -i = -i + a := add_comm a (-i)
    rw [hcomm, primPow_add hα hn1 (-i) a]
    exact Submodule.subset_span (by simp)
  refine ⟨r, hrR, α ^ (a + -i).val, hx, α ^ (-i).val, hy, ?_, -i, rfl, rfl⟩
  intro hxy
  have hmul : α ^ a.val * α ^ (-i).val = α ^ (-i).val := by
    rw [mul_comm, ← primPow_add hα hn1 (-i) a, add_comm (-i) a, hxy]
  have hne : α ^ (-i).val ≠ 0 := primPow_ne_zero hα hn1 (-i)
  have h1 : α ^ a.val = 1 := by
    have h2 : α ^ a.val * α ^ (-i).val = 1 * α ^ (-i).val := by
      rw [one_mul]
      exact hmul
    exact mul_right_cancel₀ hne h2
  exact primPow_ne_one hα hn1 ha h1

theorem orderOf_dvd_card_sub_one {n : ℕ} (hn : 1 ≤ n) {β : GaloisField 2 n} (hβ : β ≠ 0)
    {B : Submodule (ZMod 2) (GaloisField 2 n)} (hB : mulSub β B = B) :
    orderOf β ∣ 2 ^ Module.finrank (ZMod 2) B - 1 := by
  classical
  letI : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hBinv : ∀ x : GaloisField 2 n, β * x ∈ B ↔ x ∈ B := by
    intro x
    have h := mulSub_mem hβ x B
    rwa [hB] at h
  have hpowmem : ∀ j : ℕ, ∀ x : GaloisField 2 n, x ∈ B → β ^ j * x ∈ B := by
    intro j
    induction j with
    | zero =>
        intro x hx
        simpa using hx
    | succ j ih =>
        intro x hx
        rw [pow_succ', mul_assoc]
        exact (hBinv _).mpr (ih x hx)
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 n)
    rw [ZMod.card] at h
    rw [h, GaloisField.finrank 2 (by omega)]
  have hpow : β ^ (2 ^ n - 1) = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one β hβ
    rwa [hcard] at h
  have hdpos : 0 < orderOf β :=
    Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hpow)
      (Nat.pos_of_ne_zero (two_pow_sub_one_ne_zero hn))
  have hdpow : β ^ orderOf β = 1 := pow_orderOf_eq_one β
  haveI : NeZero (orderOf β) := ⟨by omega⟩
  let act : MulAction (Multiplicative (ZMod (orderOf β))) B :=
    { smul := fun g x => ⟨β ^ g.toAdd.val * x.val, hpowmem _ _ x.2⟩
      one_smul := by
        intro x
        ext
        show β ^ (Multiplicative.toAdd (1 : Multiplicative (ZMod (orderOf β)))).val * x.val = x.val
        simp
      mul_smul := by
        intro g h x
        ext
        show β ^ (Multiplicative.toAdd (g * h)).val * x.val
            = β ^ (Multiplicative.toAdd g).val * (β ^ (Multiplicative.toAdd h).val * x.val)
        rw [show Multiplicative.toAdd (g * h) = Multiplicative.toAdd g + Multiplicative.toAdd h from rfl,
          ZMod.val_add, pow_mod_of_pow_eq_one hdpow,
          pow_add, mul_assoc] }
  letI := act
  haveI hfin : ∀ g : Multiplicative (ZMod (orderOf β)), Fintype ↥(MulAction.fixedBy B g) :=
    fun g => Fintype.ofFinite _
  haveI hq : Fintype (Quotient (MulAction.orbitRel (Multiplicative (ZMod (orderOf β))) B)) :=
    Fintype.ofFinite _
  have hfix1 : Nat.card ↥(MulAction.fixedBy B (1 : Multiplicative (ZMod (orderOf β))))
      = Nat.card B := by
    have h : MulAction.fixedBy B (1 : Multiplicative (ZMod (orderOf β))) = Set.univ := by
      ext x
      simp
    rw [h]
    simp
  have hfix : ∀ g : Multiplicative (ZMod (orderOf β)), g ≠ 1 →
      Nat.card ↥(MulAction.fixedBy B g) = 1 := by
    intro g hg
    have hgval : g.toAdd.val ≠ 0 := by
      intro h
      have h0 : g.toAdd = 0 := (ZMod.val_eq_zero g.toAdd).mp h
      have hg1 : g = 1 := by
        have h1 := congrArg Multiplicative.ofAdd h0
        simpa using h1
      exact hg hg1
    have hlt : g.toAdd.val < orderOf β := ZMod.val_lt g.toAdd
    have hsub : MulAction.fixedBy B g = {0} := by
      ext x
      rw [MulAction.mem_fixedBy, Set.mem_singleton_iff, Subtype.ext_iff]
      constructor
      · intro hx
        by_contra hne
        have hx0 : x.val ≠ 0 := fun h => hne (Subtype.ext h)
        have hβj : β ^ g.toAdd.val = 1 := by
          have h2 : β ^ g.toAdd.val * x.val = x.val := hx
          exact mul_right_cancel₀ hx0 (by rw [h2, one_mul])
        have hdvd := orderOf_dvd_of_pow_eq_one hβj
        have h0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact hgval h0
      · intro hx
        rw [hx]
        show β ^ g.toAdd.val * (0 : GaloisField 2 n) = 0
        rw [mul_zero]
    rw [hsub]
    simp
  have hburnside := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Multiplicative (ZMod (orderOf β))) B
  have hGcard : Fintype.card (Multiplicative (ZMod (orderOf β))) = orderOf β := by
    simp [ZMod.card]
  rw [hGcard] at hburnside
  have hsumNat : ∑ g : Multiplicative (ZMod (orderOf β)), Nat.card ↥(MulAction.fixedBy B g)
      = Nat.card B + (orderOf β - 1) := by
    rw [Finset.sum_eq_add_sum_sdiff_singleton (1 : Multiplicative (ZMod (orderOf β))) _
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [hfix1]
    have h1 : ∑ g ∈ (Finset.univ \ {1} : Finset (Multiplicative (ZMod (orderOf β)))), Nat.card ↥(MulAction.fixedBy B g)
        = ∑ _g ∈ (Finset.univ \ {1} : Finset (Multiplicative (ZMod (orderOf β)))), (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hg
      exact hfix g hg.2
    rw [h1, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    rw [Finset.card_sdiff]
    simp
  have hsum : ∑ g : Multiplicative (ZMod (orderOf β)), Fintype.card ↥(MulAction.fixedBy B g)
      = Fintype.card B + (orderOf β - 1) := by
    simpa only [Nat.card_eq_fintype_card] using hsumNat
  rw [hsum] at hburnside
  have hcardB : Fintype.card B = 2 ^ Module.finrank (ZMod 2) B := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := B)
    rw [ZMod.card] at h
    exact h
  rw [hcardB] at hburnside
  have hpos : 0 < Fintype.card (Quotient (MulAction.orbitRel (Multiplicative (ZMod (orderOf β))) B)) := by
    by_contra h
    have h0 : Fintype.card (Quotient (MulAction.orbitRel (Multiplicative (ZMod (orderOf β))) B)) = 0 := by
      omega
    rw [h0, zero_mul] at hburnside
    have : 0 < 2 ^ Module.finrank (ZMod 2) B := Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))
    omega
  refine ⟨Fintype.card (Quotient (MulAction.orbitRel (Multiplicative (ZMod (orderOf β))) B)) - 1, ?_⟩
  have hX : 2 ^ Module.finrank (ZMod 2) B - 1 =
      Fintype.card (Quotient (MulAction.orbitRel (Multiplicative (ZMod (orderOf β))) B)) * orderOf β
        - orderOf β := by
    omega
  rw [hX, mul_comm (orderOf β) (Fintype.card (Quotient (MulAction.orbitRel (Multiplicative (ZMod (orderOf β))) B)) - 1), Nat.sub_mul, one_mul]
theorem primPow_mul {n : ℕ} {α : GaloisField 2 n} (hα : IsPrimitiveRoot α (2 ^ n - 1))
    (hn : 1 ≤ n) (i j : ZMod (2 ^ n - 1)) : α ^ i.val * α ^ j.val = α ^ (i + j).val :=
  (primPow_add hα hn i j).symm

theorem mulSub_stabilizer {n k : ℕ} (hn : 1 ≤ n) (hcop : Nat.Coprime k n)
    {α : GaloisField 2 n} (hα : IsPrimitiveRoot α (2 ^ n - 1))
    {B : Submodule (ZMod 2) (GaloisField 2 n)} (hBk : Module.finrank (ZMod 2) B = k)
    {t : ZMod (2 ^ n - 1)} (ht : mulSub (α ^ t.val) B = B) : t = 0 := by
  haveI : NeZero (2 ^ n - 1) := ⟨two_pow_sub_one_ne_zero hn⟩
  have hα0 : α ≠ 0 := hα.ne_zero (two_pow_sub_one_ne_zero hn)
  have hβ : α ^ t.val ≠ 0 := pow_ne_zero _ hα0
  have hdvd1 : orderOf (α ^ t.val) ∣ 2 ^ k - 1 := by
    have h := orderOf_dvd_card_sub_one hn hβ ht
    rwa [hBk] at h
  have hdvd2 : orderOf (α ^ t.val) ∣ 2 ^ n - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
  have hgcd : (2 ^ k - 1).gcd (2 ^ n - 1) = 1 := by
    rw [Nat.pow_sub_one_gcd_pow_sub_one]
    have h : k.gcd n = 1 := hcop
    rw [h]
    norm_num
  have hdvd : orderOf (α ^ t.val) ∣ 1 := by
    have h : orderOf (α ^ t.val) ∣ (2 ^ k - 1).gcd (2 ^ n - 1) := Nat.dvd_gcd hdvd1 hdvd2
    rwa [hgcd] at h
  have hone : orderOf (α ^ t.val) = 1 := Nat.dvd_one.mp hdvd
  have hβ1 : α ^ t.val = 1 := orderOf_eq_one_iff.mp hone
  have hd : 2 ^ n - 1 ∣ t.val := (hα.pow_eq_one_iff_dvd t.val).mp hβ1
  have hlt : t.val < 2 ^ n - 1 := ZMod.val_lt t
  have h0 : t.val = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
  exact (ZMod.val_eq_zero t).mp h0
theorem card_eq_transversal {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hcop : Nat.Coprime k n)
    {α : GaloisField 2 n} (hα : IsPrimitiveRoot α (2 ^ n - 1))
    {D R : Finset (Submodule (ZMod 2) (GaloisField 2 n))}
    (hD : IsSingerSteiner k α D) (hR : IsTransversal α D R) :
    D.card = R.card * (2 ^ n - 1) := by
  classical
  have hn1 : 1 ≤ n := by omega
  haveI : NeZero (2 ^ n - 1) := ⟨two_pow_sub_one_ne_zero hn1⟩
  have hcard : (R ×ˢ (Finset.univ : Finset (ZMod (2 ^ n - 1)))).card = D.card := by
    apply Finset.card_bij (fun q _ => mulSub (α ^ q.2.val) q.1)
    · intro q hq
      rw [Finset.mem_product] at hq
      exact hD.2.2 q.1 (hR.1 q.1 hq.1) q.2
    · intro q1 hq1 q2 hq2 heq
      have hq1' := Finset.mem_product.mp hq1
      have hq2' := Finset.mem_product.mp hq2
      obtain ⟨r1, i1⟩ := q1
      obtain ⟨r2, i2⟩ := q2
      have hr1 : r1 ∈ D := hR.1 r1 hq1'.1
      have hr2 : r2 ∈ D := hR.1 r2 hq2'.1
      have h1 : mulSub (α ^ (-i2 + i1).val) r1 = r2 := by
        have h := congrArg (mulSub (α ^ (-i2).val)) heq
        rw [mulSub_mul, mulSub_mul, primPow_mul hα hn1, primPow_mul hα hn1,
          neg_add_cancel, ZMod.val_zero, pow_zero, mulSub_one] at h
        exact h
      have h2 : r1 = r2 := by
        by_contra hne
        exact hR.2.2 r1 hq1'.1 r2 hq2'.1 hne (-i2 + i1) h1
      have h3 : i1 = i2 := by
        have heq' : mulSub (α ^ i1.val) r1 = mulSub (α ^ i2.val) r1 := by
          have h2' : r2 = r1 := h2.symm
          rw [h2'] at heq
          exact heq
        have h4 : mulSub (α ^ (i1 - i2).val) r1 = r1 := by
          have h := congrArg (mulSub (α ^ (-i2).val)) heq'
          rw [mulSub_mul, mulSub_mul, primPow_mul hα hn1, primPow_mul hα hn1,
            neg_add_cancel, ZMod.val_zero, pow_zero, mulSub_one] at h
          rwa [show -i2 + i1 = i1 - i2 from by abel] at h
        have h5 := mulSub_stabilizer hn1 hcop hα (hD.1 r1 hr1) h4
        have h6 : i1 - i2 = 0 := h5
        exact sub_eq_zero.mp h6
      exact Prod.ext h2 h3
    · intro B hB
      obtain ⟨r, hr, i, hi⟩ := hR.2.1 B hB
      exact ⟨(r, i), by simp [hr], hi.symm⟩
  rw [← hcard, Finset.card_product, Finset.card_univ, ZMod.card]
theorem finrank_span_pair {n : ℕ} {x y : GaloisField 2 n} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {x, y}) = 2 := by
  have hli : LinearIndependent (ZMod 2) ![x, y] := by
    rw [linearIndependent_fin2]
    refine ⟨hy, ?_⟩
    intro c hc
    rcases zmod2_eq_zero_or_one c with h | h
    · rw [h, zero_smul] at hc
      exact hx hc.symm
    · rw [h, one_smul] at hc
      exact hxy hc.symm
  have h2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range ![x, y])) = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hrange : Set.range ![x, y] = ({x, y} : Set (GaloisField 2 n)) := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rwa [hrange] at h2
theorem card_mul_transversal {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {α : GaloisField 2 n} {D : Finset (Submodule (ZMod 2) (GaloisField 2 n))}
    (hD : IsSingerSteiner k α D) :
    D.card * ((2 ^ k - 1) * (2 ^ k - 2)) = (2 ^ n - 1) * (2 ^ n - 2) := by
  classical
  letI : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  haveI : DecidableEq (GaloisField 2 n) := Classical.decEq _
  have hcardF : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 n)
    rw [ZMod.card] at h
    rw [h, GaloisField.finrank 2 (by omega)]
  set P : Finset (GaloisField 2 n × GaloisField 2 n) :=
    Finset.univ.filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2) with hP
  have hPdiag : P = (Finset.univ.erase 0).offDiag := by
    rw [hP]
    ext p
    simp [Finset.mem_offDiag, and_assoc]
  have hPcard : P.card = (2 ^ n - 1) * (2 ^ n - 2) := by
    have hX : (Finset.univ.erase (0 : GaloisField 2 n)).card = 2 ^ n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardF]
    rw [hPdiag, Finset.offDiag_card, hX]
    have h1 : 1 ≤ 2 ^ n - 1 := by
      have : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h2 : (2 ^ n - 1) * (2 ^ n - 2) = (2 ^ n - 1) * (2 ^ n - 1) - (2 ^ n - 1) := by
      rw [show 2 ^ n - 2 = (2 ^ n - 1) - 1 by omega, Nat.mul_sub_left_distrib, mul_one]
    exact h2.symm
  have hDk : ∀ B ∈ D, Fintype.card ↥B = 2 ^ k := by
    intro B hB
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥B)
    rw [ZMod.card] at h
    rw [h, hD.1 B hB]
  have hfiber1 : ∀ B ∈ D, (P.filter (fun p => p.1 ∈ B ∧ p.2 ∈ B)).card
      = (2 ^ k - 1) * (2 ^ k - 2) := by
    intro B hB
    have hAB : (Finset.univ.filter (fun x : GaloisField 2 n => x ∈ B)).card = 2 ^ k := by
      rw [← Fintype.card_subtype]
      exact hDk B hB
    have hEq : P.filter (fun p => p.1 ∈ B ∧ p.2 ∈ B)
        = ((Finset.univ.filter (fun x : GaloisField 2 n => x ∈ B)).erase 0).offDiag := by
      rw [hP]
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag,
        Finset.mem_erase]
      tauto
    have hzero : (0 : GaloisField 2 n) ∈ Finset.univ.filter (fun x => x ∈ B) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.zero_mem⟩
    rw [hEq, Finset.offDiag_card, Finset.card_erase_of_mem hzero, hAB]
    have h1 : 1 ≤ 2 ^ k - 1 := by
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ k)
      omega
    have h2 : (2 ^ k - 1) * (2 ^ k - 2) = (2 ^ k - 1) * (2 ^ k - 1) - (2 ^ k - 1) := by
      rw [show 2 ^ k - 2 = (2 ^ k - 1) - 1 by omega, Nat.mul_sub_left_distrib, mul_one]
    exact h2.symm
  have hfiber2 : ∀ p ∈ P, (D.filter (fun B => p.1 ∈ B ∧ p.2 ∈ B)).card = 1 := by
    intro p hp
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hp1, hp2, hp12⟩ := hp
    have hU : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {p.1, p.2}) = 2 :=
      finrank_span_pair hp1 hp2 hp12
    obtain ⟨B0, hB0, huniq⟩ := hD.2.1 _ hU
    have hsingle : D.filter (fun B => p.1 ∈ B ∧ p.2 ∈ B) = {B0} := by
      ext B
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hBD, hx, hy⟩
        exact huniq B ⟨hBD, Submodule.span_le.mpr (by
          rintro z (rfl | rfl)
          · exact hx
          · exact hy)⟩
      · rintro rfl
        exact ⟨hB0.1, hB0.2 (Submodule.subset_span (by simp)),
          hB0.2 (Submodule.subset_span (by simp))⟩
    rw [hsingle]
    simp
  have hswap : ∑ B ∈ D, (P.filter (fun p => p.1 ∈ B ∧ p.2 ∈ B)).card
      = ∑ p ∈ P, (D.filter (fun B => p.1 ∈ B ∧ p.2 ∈ B)).card := by
    have h1 : ∀ B ∈ D, (P.filter (fun p => p.1 ∈ B ∧ p.2 ∈ B)).card
        = ∑ p ∈ P, if p.1 ∈ B ∧ p.2 ∈ B then 1 else 0 := by
      intro B hB
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have h2 : ∀ p ∈ P, (D.filter (fun B => p.1 ∈ B ∧ p.2 ∈ B)).card
        = ∑ B ∈ D, if p.1 ∈ B ∧ p.2 ∈ B then 1 else 0 := by
      intro p hp
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    calc ∑ B ∈ D, (P.filter (fun p => p.1 ∈ B ∧ p.2 ∈ B)).card
        = ∑ B ∈ D, ∑ p ∈ P, if p.1 ∈ B ∧ p.2 ∈ B then 1 else 0 :=
          Finset.sum_congr rfl h1
      _ = ∑ p ∈ P, ∑ B ∈ D, if p.1 ∈ B ∧ p.2 ∈ B then 1 else 0 := Finset.sum_comm
      _ = ∑ p ∈ P, (D.filter (fun B => p.1 ∈ B ∧ p.2 ∈ B)).card := by
          apply Finset.sum_congr rfl
          intro p hp
          exact (h2 p hp).symm
  have hsum1 : ∑ B ∈ D, (P.filter (fun p => p.1 ∈ B ∧ p.2 ∈ B)).card
      = D.card * ((2 ^ k - 1) * (2 ^ k - 2)) := by
    calc ∑ B ∈ D, (P.filter (fun p => p.1 ∈ B ∧ p.2 ∈ B)).card
        = ∑ _B ∈ D, ((2 ^ k - 1) * (2 ^ k - 2)) := Finset.sum_congr rfl hfiber1
      _ = D.card * ((2 ^ k - 1) * (2 ^ k - 2)) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hsum2 : ∑ p ∈ P, (D.filter (fun B => p.1 ∈ B ∧ p.2 ∈ B)).card = P.card := by
    calc ∑ p ∈ P, (D.filter (fun B => p.1 ∈ B ∧ p.2 ∈ B)).card
        = ∑ _p ∈ P, 1 := Finset.sum_congr rfl hfiber2
      _ = P.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  rw [hswap, hsum2, hPcard] at hsum1
  exact hsum1.symm
noncomputable def claim_17 : Prop :=
  ∀ (n k : ℕ), 2 ≤ n → 2 ≤ k → Nat.Coprime k n →
  ∀ (α : GaloisField 2 n), IsPrimitiveRoot α (2 ^ n - 1) →
  ∀ (D R : Finset (Submodule (ZMod 2) (GaloisField 2 n))),
    IsSingerSteiner k α D → IsTransversal α D R →
    (∀ a : ZMod (2 ^ n - 1), a ≠ 0 →
      (∃ r ∈ R, ∃ x ∈ r, ∃ y ∈ r, x ≠ y ∧
        ∃ i : ZMod (2 ^ n - 1), x = α ^ (a + i).val ∧ y = α ^ i.val) ∧
      R.card * ((2 ^ k - 1) * (2 ^ k - 2)) = 2 ^ n - 2)

theorem prove_claim_17 : claim_17 := by
  intro n k hn hk hcop α hα D R hD hR a ha
  constructor
  · exact occurs_in_representative hn hk hα hD hR a ha
  · have h1 : D.card = R.card * (2 ^ n - 1) := card_eq_transversal hn hk hcop hα hD hR
    have h2 : D.card * ((2 ^ k - 1) * (2 ^ k - 2)) = (2 ^ n - 1) * (2 ^ n - 2) :=
      card_mul_transversal hn hk hD
    rw [h1] at h2
    have h3 : 0 < 2 ^ n - 1 := Nat.pos_of_ne_zero (two_pow_sub_one_ne_zero (by omega))
    apply Nat.eq_of_mul_eq_mul_left h3
    calc (2 ^ n - 1) * (R.card * ((2 ^ k - 1) * (2 ^ k - 2)))
        = R.card * (2 ^ n - 1) * ((2 ^ k - 1) * (2 ^ k - 2)) := by ring
      _ = (2 ^ n - 1) * (2 ^ n - 2) := h2

end Audit.A7735
