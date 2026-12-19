import Mathlib
import Audit.A3077

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7835

open Audit.A3077

open Finset

noncomputable def countU (k : ℕ) (R : Type) [CommRing R] [DecidableEq R] [Fintype Rˣ] : ℚ := by
  classical
  exact ∑ a : Fin k → Rˣ, if IsUnit (∑ i, (a i : R)) then 1 else 0

theorem countUCard (k : ℕ) (R : Type) [CommRing R] [DecidableEq R] [Fintype Rˣ] :
    countU k R = by
      classical
      exact ((univ.filter (fun a : Fin k → Rˣ => IsUnit (∑ i, (a i:R)))).card:ℚ) := by
  classical
  exact sum_boole (fun a : Fin k → Rˣ => IsUnit (∑ i, (a i:R))) univ

theorem countUZ (k n : ℕ) [NeZero n] : countU k (ZMod n) = (phiK k n : ℚ) := by
  classical
  have hi (x : ZMod n) : IsUnit x ↔ Nat.Coprime x.val n := by
    simpa only [ZMod.natCast_zmod_val] using ZMod.isUnit_iff_coprime x.val n
  rw [phiK_eq_zT k n, countUCard, zT]
  apply congrArg (Nat.cast : ℕ → ℚ)
  refine card_bij (fun (x : Fin k → (ZMod n)ˣ) _ i => (x i : ZMod n)) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, fun i => (hi _).mp (x i).isUnit,
      (hi _).mp (mem_filter.mp hx).2⟩
  · intro x _ y _ he
    exact funext fun i => Units.ext (congrFun he i)
  · intro b hb
    obtain ⟨hu,hs⟩ := (mem_filter.mp hb).2
    let a (i : Fin k) := ((hi (b i)).mpr (hu i)).unit
    have he : (fun i => (a i : ZMod n)) = b := rfl
    refine ⟨a, mem_filter.mpr ⟨mem_univ _, ?_⟩, he⟩
    exact (hi (zSum b)).mpr hs

theorem countUProd (k : ℕ) {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [DecidableEq R] [DecidableEq S] [DecidableEq T]
    [Fintype Rˣ] [Fintype Sˣ] [Fintype Tˣ] (e : R ≃+* S × T) :
    countU k R = countU k S * countU k T := by
  classical
  let u : Rˣ ≃ Sˣ × Tˣ := ((Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits).toEquiv
  let E : (Fin k → Rˣ) ≃ (Fin k → Sˣ) × (Fin k → Tˣ) :=
    (Equiv.piCongrRight (fun _ : Fin k => u)).trans
      (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Sˣ) (fun _ => Tˣ))
  unfold countU
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv E
  intro a
  have h : IsUnit (∑ i, (a i : R)) ↔
      IsUnit (∑ i, (((E a).1 i):S)) ∧ IsUnit (∑ i, (((E a).2 i):T)) := by
    rw [← MulEquiv.isUnit_map e, map_sum, Prod.isUnit_iff, Prod.fst_sum, Prod.snd_sum]
    rfl
  simp only [h]
  split_ifs <;> simp_all

theorem shiftUnit {R : Type} [CommRing R] [IsLocalRing R] {x y : R}
    (hx : IsUnit x) (hy : ¬ IsUnit y) : IsUnit (x+y) := by
  have h : IsUnit (x+y + -y) := by simpa using hx
  apply (IsLocalRing.isUnit_or_isUnit_of_isUnit_add h).resolve_right
  simpa using hy

theorem nonunitCount (R : Type) [CommRing R] [Fintype R] [DecidableEq R] :
    ((univ.filter (fun x : R => ¬ IsUnit x)).card : ℚ) =
      (Fintype.card R:ℚ) - Fintype.card Rˣ := by
  have h : (univ.filter (fun x : R => IsUnit x)).card = Fintype.card Rˣ := by
    rw [← card_univ]
    symm
    apply card_bij (fun (u : Rˣ) _ => u.val)
    · exact fun u _ => mem_filter.mpr ⟨mem_univ _, u.isUnit⟩
    · exact fun _ _ _ _ he => Units.ext he
    · intro x hx
      exact ⟨(mem_filter.mp hx).2.unit, mem_univ _, rfl⟩
  have he := card_filter_add_card_filter_not (s := univ) (fun x : R => IsUnit x)
  rw [h, card_univ] at he
  rw [eq_sub_iff_add_eq, add_comm]
  exact_mod_cast he

-- If the first k units add to a unit, the forbidden last terms are in bijection
-- with the nonunits. Otherwise every unit can be appended.
theorem lastUnit {R : Type} [CommRing R] [Fintype R] [DecidableEq R] [IsLocalRing R] (x : R) :
    (∑ u : Rˣ, if IsUnit ((u:R)+x) then (1:ℚ) else 0) =
    (Fintype.card Rˣ : ℚ) - ((Fintype.card R:ℚ) - Fintype.card Rˣ) *
      (if IsUnit x then 1 else 0) := by
  by_cases hx : IsUnit x
  · have he : (univ.filter (fun u : Rˣ => ¬ IsUnit ((u:R)+x))).card =
        (univ.filter (fun y : R => ¬ IsUnit y)).card := by
      apply card_bij (fun (u : Rˣ) _ => (u:R)+x)
      · exact fun _ hu => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
      · exact fun _ _ _ _ e => Units.ext (add_right_cancel e)
      · intro y hy
        have hn := (mem_filter.mp hy).2
        have hh : IsUnit (y-x) := by rw [sub_eq_add_neg, add_comm]; exact shiftUnit hx.neg hn
        refine ⟨hh.unit, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · simpa using hn
        · simp
    have ht := card_filter_add_card_filter_not (s := univ) (fun u : Rˣ => IsUnit ((u:R)+x))
    rw [he, card_univ] at ht
    rw [ite_eq_left hx, mul_one, ← nonunitCount R, eq_sub_iff_add_eq, sum_boole]
    exact_mod_cast ht
  · have h (u : Rˣ) := shiftUnit u.isUnit hx
    simp [h,hx]

theorem localStep (k : ℕ) (R : Type) [CommRing R] [Fintype R] [DecidableEq R] [IsLocalRing R] :
    countU (k+1) R = (Fintype.card Rˣ : ℚ)^(k+1) -
      ((Fintype.card R:ℚ) - Fintype.card Rˣ) * countU k R := by
  classical
  let E := Fin.consEquiv (fun _ : Fin (k+1) => Rˣ)
  unfold countU
  rw [← Equiv.sum_comp E, Fintype.sum_prod_type, sum_comm]
  have he (f : Fin k → Rˣ) (u : Rˣ) :
      (∑ i, ((E (u,f) i):R)) = (u:R) + ∑ i, (f i:R) := by
    rw [Fin.sum_univ_succ]
    simp [E, Fin.consEquiv]
  simp_rw [he, lastUnit]
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, pow_succ]

theorem firstRecurrence (p k : ℕ) :
    prodTerm1 p (k+1) = 1 - prodTerm1 p k / ((p:ℚ)-1) := by
  rw [prodTerm1, prodTerm1, sum_range_succ', pow_zero, pow_zero, div_one,
    sum_div, sub_eq_neg_add 1, ← sum_neg_distrib]
  apply congrArg (· + 1)
  apply sum_congr rfl
  intro i _
  rw [pow_succ, pow_succ, div_mul_eq_div_div]
  ring

theorem secondRecurrence (p k : ℕ) :
    prodTerm2 p (k+1) = (1-1/(p:ℚ))^(k+1) - prodTerm2 p k / p := by
  rw [prodTerm2, prodTerm2, pow_succ, pow_succ (-1:ℚ), pow_succ (p:ℚ)]
  ring

theorem primeCount (p e k : ℕ) (hp : p.Prime) (he : 0 < e) :
    (phiK k (p^e):ℚ) = ((p^e).totient:ℚ)^k * prodTerm1 p k ∧
    (phiK k (p^e):ℚ) = ((p^e:ℕ):ℚ)^k * prodTerm2 p k := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero e := ⟨he.ne'⟩
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p:ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  let q : ℚ := (p^e:ℕ)
  let t : ℚ := (p^e).totient
  have ht : t = q*(1-1/(p:ℚ)) := by
    unfold t q
    rw [Nat.totient_prime_pow hp he, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one,
      Nat.cast_pow, Nat.cast_pow, show (p:ℚ)^e = (p:ℚ)^(e-1)*p by rw [← pow_succ, Nat.sub_add_cancel he]]
    field_simp
  have hs : t / ((p:ℚ)-1) = q-t := by
    rw [ht]
    field_simp
    ring
  have hu : q / (p:ℚ) = q-t := by rw [ht]; ring
  rw [← countUZ]
  induction k with
  | zero =>
    have hn : ¬ IsUnit (0 : ZMod (p^e)) := not_isUnit_zero
    simp [countU, prodTerm1, prodTerm2, hn]
  | succ k ih =>
    rw [localStep, ZMod.card, ZMod.card_units_eq_totient]
    change t^(k+1) - (q-t) * countU k (ZMod (p^e)) = t^(k+1)*prodTerm1 p (k+1) ∧
      t^(k+1) - (q-t) * countU k (ZMod (p^e)) = q^(k+1)*prodTerm2 p (k+1)
    constructor
    · rw [firstRecurrence, ih.1, ← hs, pow_succ]
      change t^k*t - t/((p:ℚ)-1)*(t^k*_) = _
      ring
    · rw [secondRecurrence, ih.2, ← hu]
      change t^(k+1) - q/(p:ℚ)*(q^k*_) = _
      rw [ht, mul_pow, pow_succ q k]
      ring

theorem prove_claim_1 : Audit.A3077.claim_1 := by
  intro k n _
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    intro _
    rw [Nat.primeFactors_prime_pow he.ne' hp, prod_singleton, prod_singleton]
    exact primeCount p e k hp he
  | zero => intro h; omega
  | one =>
    intro _
    have hi (x : ZMod 1) : IsUnit x := by rw [Subsingleton.elim x 1]; exact isUnit_one
    rw [← countUZ]
    simp only [countU, ite_eq_left (hi _), sum_const, nsmul_eq_mul, card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card_units_eq_totient]
    simp
  | coprime a b ha hb hab ia ib =>
    intro _
    have ha0 := Nat.lt_trans Nat.zero_lt_one ha
    have hb0 := Nat.lt_trans Nat.zero_lt_one hb
    have _ : NeZero a := ⟨ha0.ne'⟩
    have _ : NeZero b := ⟨hb0.ne'⟩
    rw [← countUZ, countUProd k (ZMod.chineseRemainder hab), countUZ, countUZ,
      Nat.primeFactors_mul ha0.ne' hb0.ne', prod_union hab.disjoint_primeFactors,
      prod_union hab.disjoint_primeFactors, Nat.totient_mul hab, Nat.cast_mul, Nat.cast_mul]
    constructor
    · rw [(ia ha0).1, (ib hb0).1, mul_pow]
      ring
    · rw [(ia ha0).2, (ib hb0).2, mul_pow]
      ring

end Sub.S7835
