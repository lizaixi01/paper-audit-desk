import Mathlib
import Audit.A2489
import Audit.A2489s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2489s6

universe u v

private def noRoot (F : Type u) [Field F] (k r : ℕ) :=
  ∀ x : F, x^(2*k) + x^k * (x^r)^k + (x^r)^(2*k) = 0 → x = 0

set_option maxHeartbeats 100000 in
private theorem map_expression {K : Type u} {F : Type v} [Field K] [Field F]
    (e : K ≃+* F) (x : K) (k r : ℕ) :
    e (x^(2*k) + x^k * (x^r)^k + (x^r)^(2*k)) =
      (e x)^(2*k) + (e x)^k * ((e x)^r)^k + ((e x)^r)^(2*k) := by
  rw [map_add, map_add, map_mul, map_pow e x (2*k), map_pow e x k,
    map_pow e (x^r) k, map_pow e (x^r) (2*k), map_pow e x r]

set_option maxHeartbeats 100000 in
private theorem transfer_root {K : Type u} {F : Type v} [Field K] [Field F]
    (e : K ≃+* F) (k r : ℕ) (h : noRoot K k r) : noRoot F k r := by
  intro x hx
  have pre : (e.symm x)^(2*k) + (e.symm x)^k * ((e.symm x)^r)^k +
      ((e.symm x)^r)^(2*k) = 0 := by
    apply e.injective
    rw [map_expression, e.apply_symm_apply, hx, map_zero]
  have hz := h (e.symm x) pre
  exact e.symm.injective (hz.trans (map_zero e.symm).symm)

private theorem compare_fields {K : Type u} {F : Type v} [Field K] [Field F]
    (e : K ≃+* F) (k r : ℕ) : noRoot F k r ↔ noRoot K k r :=
  ⟨transfer_root e.symm k r, transfer_root e k r⟩

private structure SmallCarrier (n : ℕ) where
  index : Fin n

private def smallEquiv (n : ℕ) : SmallCarrier n ≃ Fin n where
  toFun := SmallCarrier.index
  invFun := SmallCarrier.mk
  left_inv := fun x => by cases x; rfl
  right_inv := fun _ => rfl

private theorem residue_condition (m q k : ℕ) :
    (4 ∣ m ∨ q % 3 = 1 ∨ (m % 4 = 2 ∧ q % 3 = 2 ∧
      (q^(m/2) + 1).factorization 3 ≤ k.factorization 3)) ↔
    (m % 4 = 0 ∨ q % 3 = 1 ∨ (m % 4 = 2 ∧ q % 3 = 2 ∧
      k.factorization 3 ≥ (q^(m/2) + 1).factorization 3)) := by
  rw [Nat.dvd_iff_mod_eq_zero]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2489.claim_6 ↔ Audit.A2489s6.claim_1.{u} := by
  unfold Audit.A2489.claim_6 Audit.A2489s6.claim_1
  constructor
  · intro first k hk q p n hp hn hq h3 m hm heven F _ _ cardF
    let K := SmallCarrier (Fintype.card F)
    let asFin : K ≃ Fin (Fintype.card F) := smallEquiv _
    letI : Fintype K := Fintype.ofEquiv _ asFin.symm
    let e : K ≃ F := asFin.trans (Fintype.equivFin F).symm
    letI : Field K := e.field
    have primePower : IsPrimePow q := ⟨p,n,Nat.prime_iff.mp hp,hn,hq.symm⟩
    have noThree : ¬ 3 ∣ q := fun h => h3 (Nat.dvd_iff_mod_eq_zero.mp h)
    have cardK : Fintype.card K = q^m :=
      (Fintype.card_congr asFin).trans ((Fintype.card_fin _).trans cardF)
    have h := first k q m hk primePower noThree hm heven K cardK
    have transRoot := compare_fields e.ringEquiv k (q^(m/2))
    exact transRoot.trans (h.trans (residue_condition m q k))
  · intro second k q m hk hq h3 hm heven F _ _ cardF
    obtain ⟨p, n, hp, hn, hq⟩ := hq
    have noThree : q % 3 ≠ 0 := fun h => h3 (Nat.dvd_iff_mod_eq_zero.mpr h)
    let K := ULift.{u} F
    let e : K ≃+* F := ULift.ringEquiv
    have cardK : Fintype.card K = q^m := (Fintype.card_congr e.toEquiv).trans cardF
    have h := second k hk q p n (Nat.prime_iff.mpr hp) hn hq.symm noThree m hm heven K cardK
    have transRoot := compare_fields e k (q^(m/2))
    exact transRoot.trans (h.trans (residue_condition m q k).symm)

end Sub.S2489s6
