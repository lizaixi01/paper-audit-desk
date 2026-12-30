import Mathlib
import Audit.A2706

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11088

open Audit.A2706
open scoped Classical

abbrev LbGL (p n : ℕ) [Fact p.Prime] := GaloisField p n ≃ₗ[ZMod p] GaloisField p n

noncomputable def lbT {p n : ℕ} [Fact p.Prime] (u : (GaloisField p n)ˣ) (i : Fin n) : LbGL p n :=
  mulUnitsHom u * frobLE i.val i.isLt.le

theorem lbTAp {p n : ℕ} [Fact p.Prime] (u : (GaloisField p n)ˣ) (i : Fin n)
    (x : GaloisField p n) : lbT u i x = u.val * x^(p^i.val) := rfl

noncomputable def lbC (p n : ℕ) [Fact p.Prime] : Subgroup (LbGL p n) :=
  (mulUnitsHom (p:=p) (n:=n)).range

noncomputable def lbN (p n : ℕ) [Fact p.Prime] : Subgroup (LbGL p n) :=
  Subgroup.normalizer (lbC p n : Set (LbGL p n))

theorem lbTwist {p n : ℕ} [Fact p.Prime] (u v : (GaloisField p n)ˣ) (i : Fin n) :
    lbT u i * mulUnitsHom v * (lbT u i)⁻¹ = mulUnitsHom (v ^ (p ^ i.val)) := by
  apply Eq.symm
  apply eq_mul_inv_iff_mul_eq.mpr
  ext x
  change (v ^ (p ^ i.val)).val * lbT u i x = lbT u i (v.val * x)
  rw [lbTAp, lbTAp, mul_pow, Units.val_pow_eq_pow_val, mul_left_comm]

theorem lbNormMul {p n : ℕ} [Fact p.Prime] (f : LbGL p n) (hf : f ∈ lbN p n)
    (h1 : f 1 = 1) (x y : GaloisField p n) : f (x * y) = f x * f y := by
  by_cases hx : x = 0
  · simp [hx]
  let u := Units.mk0 x hx
  have hc : mulUnitsHom u ∈ lbC p n := ⟨u,rfl⟩
  obtain ⟨v,hv⟩ := (Subgroup.mem_normalizer_iff.mp hf _).mp hc
  have e (t : GaloisField p n) : v.val * f t = f (x * t) :=
    congrArg (fun a : LbGL p n => a t) (eq_mul_inv_iff_mul_eq.mp hv)
  have h := e 1
  rw [h1, mul_one, mul_one] at h
  rw [← e, h]

theorem lbNorm {p n : ℕ} [Fact p.Prime] (hn : n ≠ 0) (g : LbGL p n) :
    g ∈ lbN p n ↔ ∃ (u : (GaloisField p n)ˣ) (i : Fin n), g = lbT u i := by
  constructor
  · intro hg
    have hu : g 1 ≠ 0 := by simp
    let u := Units.mk0 (g 1) hu
    let f := mulUnitsHom u⁻¹ * g
    have hf : f ∈ lbN p n :=
      (lbN p n).mul_mem ((lbC p n).le_normalizer (show mulUnitsHom u⁻¹ ∈ lbC p n from
        ⟨u⁻¹, rfl⟩)) hg
    have h1 : f 1 = 1 := inv_mul_cancel₀ hu
    let σ := AlgEquiv.ofLinearEquiv f h1 (lbNormMul f hf h1)
    obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
      (ZMod p) (GaloisField p n)).surjective σ
    let j : Fin n := ⟨i.val, by simpa only [GaloisField.finrank p hn] using i.isLt⟩
    have he : frobLE (p := p) j.val j.isLt.le = f := by
      ext x
      have h := congrArg (fun e : GaloisField p n ≃ₐ[ZMod p] GaloisField p n => e x) hi
      dsimp only at h
      rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
        ZMod.card] at h
      exact h
    refine ⟨u,j,?_⟩
    rw [lbT, he]
    unfold f
    rw [map_inv, mul_inv_cancel_left]
  · rintro ⟨u,i,rfl⟩
    have : Finite (lbC p n) := Set.finite_range (mulUnitsHom (p:=p) (n:=n))
    apply Subgroup.mem_normalizer_fintype
    rintro _ ⟨v,rfl⟩
    exact ⟨v ^ (p ^ i.val),(lbTwist u v i).symm⟩

theorem lbSinger {p n : ℕ} [Fact p.Prime] {α : GaloisField p n} (hα : isPrimElem α) :
    Subgroup.zpowers (mulLE α hα.1) = lbC p n := by
  apply le_antisymm
  · exact Subgroup.zpowers_le.mpr ⟨Units.mk0 α hα.1, rfl⟩
  · rintro _ ⟨u, rfl⟩
    obtain ⟨i, _, hi⟩ := hα.2 u.val u.ne_zero
    have hu : Units.mk0 α hα.1 ^ i = u := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val]
      exact hi
    rw [← hu, map_pow]
    exact (Subgroup.zpowers (mulLE α hα.1)).pow_mem (Subgroup.mem_zpowers _) _

theorem lbGen {p n : ℕ} [Fact p.Prime] {α : GaloisField p n} (hα : isPrimElem α)
    (hn : 1 ≤ n) :
    lbN p n = Subgroup.closure {mulLE α hα.1, frobLE 1 hn} ∧
    Disjoint (lbC p n) (Subgroup.zpowers (frobLE 1 hn : LbGL p n)) := by
  have hpow (i : ℕ) (hi : i ≤ n) :
      (frobLE 1 hn : LbGL p n) ^ i = frobLE i hi := by
    induction i with
    | zero =>
      ext x
      simp [frobLE_apply]
    | succ i ih =>
      rw [pow_succ', ih (by omega)]
      ext x
      rw [mul_apply_eq_comp, frobLE_apply, frobLE_apply, frobLE_apply, pow_one,
        ← pow_mul, pow_succ]
  have hn0 : n ≠ 0 := by omega
  constructor
  · apply le_antisymm
    · intro g hg
      obtain ⟨u, i, rfl⟩ := (lbNorm hn0 g).mp hg
      let K := Subgroup.closure {mulLE α hα.1, frobLE 1 hn}
      have hC : lbC p n ≤ K := by
        rw [← lbSinger hα, Subgroup.zpowers_le]
        exact Subgroup.subset_closure (by simp)
      unfold lbT
      rw [← hpow i.val i.isLt.le]
      have hF : frobLE 1 hn ∈ K := Subgroup.subset_closure (by simp)
      exact K.mul_mem (hC ⟨u, rfl⟩) (K.pow_mem hF _)
    · rw [Subgroup.closure_le, Set.pair_subset_iff]
      constructor
      · exact Subgroup.le_normalizer (H := lbC p n) ⟨Units.mk0 α hα.1, rfl⟩
      · rcases Nat.eq_or_lt_of_le hn with he | hlt
        · have h : (frobLE 1 hn : LbGL p n) = 1 := by
            ext x
            rw [frobLE_apply, he]
            exact gf_pow_card x
          rw [h]
          exact (lbN p n).one_mem
        · apply (lbNorm hn0 _).mpr
          exact ⟨1, ⟨1, hlt⟩, by simp [lbT]⟩
  · have hfix : Subgroup.zpowers (frobLE 1 hn : LbGL p n) ≤
        MulAction.stabilizer (LbGL p n) (1 : GaloisField p n) := by
      rw [Subgroup.zpowers_le, MulAction.mem_stabilizer_iff, LinearEquiv.smul_def,
        frobLE_apply, one_pow]
    rw [Subgroup.disjoint_def]
    rintro _ ⟨u, rfl⟩ hu
    have he := MulAction.mem_stabilizer_iff.mp (hfix hu)
    change u.val * 1 = 1 at he
    have he' : u = 1 := Units.ext (by simpa using he)
    rw [he', map_one]

theorem lbMIter {p n : ℕ} [Fact p.Prime] (u : (GaloisField p n)ˣ) (i : Fin n)
    (k : ℕ) (x : GaloisField p n) :
    (lbT u i ^ k) x = (lbT u i ^ k) 1 * x ^ (p ^ (i.val * k)) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.mul_zero, pow_zero, pow_one]
    exact (one_mul x).symm
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, lbTAp, lbTAp, ih,
      mul_pow, mul_assoc, ← pow_mul, ← pow_add, Nat.mul_succ]

theorem lbMScalar {p n : ℕ} [Fact p.Prime] (u : (GaloisField p n)ˣ) (i : Fin n)
    (x : GaloisField p n) : (lbT u i ^ n) x = (lbT u i ^ n) 1 * x := by
  have h : ∀ k : ℕ, x ^ (p ^ (k * n)) = x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, pow_add, pow_mul, ih, gf_pow_card]
  rw [lbMIter u i n x, h]

theorem lbMBound {p n j : ℕ} (hp : 1 < p) (hn : 1 < n) (hj : 2 * j ≤ n) :
    n * (p ^ j - 1) < p ^ n - 1 := by
  have h1 : n ≤ p ^ (n - j) := by
    calc
      n ≤ 2 * (n - j) := by omega
      _ ≤ 2 ^ (n - j) := by
        have h := Nat.lt_two_pow_self (n := n - j - 1)
        have h' : 2 ^ (n - j - 1) * 2 = 2 ^ (n - j) := by
          rw [← pow_succ, show (n - j - 1) + 1 = n - j by omega]
        omega
      _ ≤ p ^ (n - j) := Nat.pow_le_pow_left hp _
  have h2 := Nat.mul_le_mul_right (p ^ j) h1
  rw [← pow_add, Nat.sub_add_cancel (show j ≤ n by omega)] at h2
  have hpn : 1 < p ^ n := Nat.one_lt_pow (by omega) hp
  rw [Nat.mul_sub, Nat.mul_one]
  omega

theorem lbMax {p n : ℕ} [Fact p.Prime] (u : (GaloisField p n)ˣ) (i : Fin n)
    (ho : orderOf (lbT u i) = p^n-1) : lbT u i ∈ lbC p n := by
  by_cases hi : i.val = 0
  · refine ⟨u, LinearEquiv.ext fun x => ?_⟩
    rw [lbTAp, hi, pow_zero, pow_one]
    rfl
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hn : 1 < n := by omega
  let g := lbT u i
  let c := (g ^ n) (1 : GaloisField p n)
  have hc0 : c ≠ 0 := (LinearEquiv.map_ne_zero_iff (g ^ n)).2 one_ne_zero
  have hs : ∀ x, (g ^ n) x = c * x := lbMScalar u i
  have hci : c ^ (p ^ i.val) = c := by
    have hcomm : g * g ^ n = g ^ n * g := by rw [← pow_succ', pow_succ]
    have h := congrArg (fun e : LbGL p n => e 1) hcomm
    change g c = (g ^ n) (g 1) at h
    rw [hs, show g c = _ from lbTAp u i c, show g 1 = _ from lbTAp u i 1,
      one_pow, mul_one, mul_comm c] at h
    exact mul_left_cancel₀ u.ne_zero h
  let j := min i.val (n - i.val)
  have hj : 0 < j := by
    unfold j
    omega
  have hj' : 2 * j ≤ n := by
    unfold j
    omega
  have hcj : c ^ (p ^ j) = c := by
    unfold j
    rcases le_total i.val (n - i.val) with h | h
    · rw [min_eq_left h, hci]
    · rw [min_eq_right h]
      calc
        c ^ (p ^ (n - i.val)) = (c ^ (p ^ i.val)) ^ (p ^ (n - i.val)) := by rw [hci]
        _ = c := by rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' i.isLt.le, gf_pow_card]
  have hpj : 1 < p ^ j := Nat.one_lt_pow hj.ne' hp
  have hc1 : c ^ (p ^ j - 1) = 1 := by
    apply mul_right_cancel₀ hc0
    rw [← pow_succ, Nat.sub_add_cancel hpj.le, hcj, one_mul]
  have hscalar : ∀ (k : ℕ) (x : GaloisField p n), ((g ^ n) ^ k) x = c ^ k * x := by
    intro k x
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, one_mul]
      rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, hs, ih, pow_succ', mul_assoc]
  have hpow : g ^ (n * (p ^ j - 1)) = 1 := by
    rw [pow_mul]
    refine LinearEquiv.ext fun x => ?_
    rw [hscalar, hc1, one_mul]
    rfl
  have hd := orderOf_dvd_iff_pow_eq_one.mpr hpow
  change orderOf g = _ at ho
  rw [ho] at hd
  have hpos : 0 < n * (p ^ j - 1) := Nat.mul_pos (by omega) (by omega)
  exact False.elim ((Nat.not_le_of_lt (lbMBound hp hn hj')) (Nat.le_of_dvd hpos hd))

theorem lbBij {p n : ℕ} [Fact p.Prime] (hn : n ≠ 0) :
    Function.Bijective (fun z : (GaloisField p n)ˣ × Fin n =>
      (⟨lbT z.1 z.2,(lbNorm hn _).mpr ⟨_,_,rfl⟩⟩ : lbN p n)) := by
  constructor
  · rintro ⟨u,i⟩ ⟨v,j⟩ h
    have t : lbT u i = lbT v j := congrArg Subtype.val h
    have he (x : GaloisField p n) : u.val * x ^ (p ^ i.val) = v.val * x ^ (p ^ j.val) :=
      DFunLike.congr_fun t x
    have huv : u = v := Units.ext (by simpa using he 1)
    subst v
    have hdim := GaloisField.finrank p hn
    refine Prod.ext rfl ?_
    apply Fin.cast_injective hdim.symm
    apply (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) (GaloisField p n)).injective
    ext x
    dsimp only
    rw [AlgEquiv.coe_pow, AlgEquiv.coe_pow,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
    exact mul_left_cancel₀ u.ne_zero (he x)
  · rintro ⟨g,hg⟩
    obtain ⟨u,i,rfl⟩ := (lbNorm hn g).mp hg
    exact ⟨(u,i),rfl⟩

-- [REPAIR] L319-322 assumes a prime base field. GaloisField p n models the vector space by L358-367. The primitive element hypothesis forces positive dimension.
-- L372-389: lbBij gives unique factors, lbTwist gives the Galois action by conjugation. Together with generation and trivial intersection this is the internal semidirect product.
theorem prove_claim_2 : claim_2 := by
  intro p n _ α hα
  have hn := primElem_ne_zero_n hα
  dsimp only
  rw [lbSinger hα]
  refine ⟨?_,lbGen hα (Nat.one_le_iff_ne_zero.mpr hn)⟩
  have hc := (Nat.card_congr (Equiv.ofBijective _ (lbBij (p:=p) hn))).symm
  rw [Nat.card_prod, Nat.card_fin, Nat.card_units, GaloisField.card p n hn, Nat.mul_comm] at hc
  exact hc

-- [REPAIR] L319-322 and L424-443: p is prime by the standing convention. We do not need n to be an odd prime. lbMax proves directly the uniqueness needed in the conjugation argument.
theorem prove_claim_4 : claim_4 := by
  intro p n _ α hα
  have hn := primElem_ne_zero_n hα
  dsimp only
  rw [lbSinger hα]
  refine le_antisymm ?_ Subgroup.le_normalizer
  intro g hg
  let a := mulLE α hα.1
  have hma : a ∈ lbC p n := ⟨Units.mk0 α hα.1,rfl⟩
  have hna : a ∈ lbN p n := Subgroup.le_normalizer hma
  have ho : orderOf a = p^n-1 :=
    (orderOf_injective mulUnitsHom mulUnitsHom_injective (Units.mk0 α hα.1)).trans
      (primElem_orderOf hα)
  have hc : MulAut.conj g a ∈ lbC p n := by
    obtain ⟨u,i,he⟩ := (lbNorm hn (MulAut.conj g a)).mp
      ((Subgroup.mem_normalizer_iff.mp hg a).mp hna)
    rw [he]
    apply lbMax
    rw [← he, MulEquiv.orderOf_eq, ho]
  have : Finite (lbC p n) := Set.finite_range (mulUnitsHom (p:=p) (n:=n))
  apply Subgroup.mem_normalizer_fintype
  intro h hh
  rw [← lbSinger hα] at hh
  obtain ⟨z,rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  change MulAut.conj g (a ^ z) ∈ lbC p n
  rw [map_zpow]
  exact (lbC p n).zpow_mem hc z

open Finset

abbrev LcG (n : ℕ) := ZMod (2^n-1)

noncomputable def lcD {n : ℕ} [NeZero (2^n-1)] (α : GaloisField 2 n)
    (X : Submodule (ZMod 2) (GaloisField 2 n)) : Finset (LcG n) :=
  univ.filter fun i => α ^ i.val ∈ X

theorem lcSize {k n : ℕ} [NeZero (2^n-1)] {α : GaloisField 2 n} (hα : isPrimElem α)
    (X : Submodule (ZMod 2) (GaloisField 2 n)) (hx : Module.finrank (ZMod 2) X = k) :
    (lcD α X).card = 2^k-1 := by
  let _ := Fintype.ofFinite X
  have hs : (univ.erase (0 : X)).card = 2^k-1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ,
      Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hx]
  rw [← hs]
  refine card_bij (fun i hi => ⟨α ^ i.val, (mem_filter.mp hi).2⟩) ?_ ?_ ?_
  · intro i hi
    apply mem_erase_of_ne_of_mem _ (mem_univ _)
    exact fun h => pow_ne_zero i.val hα.1 (Submodule.coe_eq_zero.mpr h)
  · intro i hi j hj he
    exact expZ_injective hα (congrArg (fun y : X => y.val) he)
  · intro y hy
    have hn : y.val ≠ 0 := mt Submodule.coe_eq_zero.mp (mem_erase.mp hy).1
    obtain ⟨i, hi⟩ := expZ_surjective_ne_zero hα y.val hn
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi.symm ▸ y.property⟩, Subtype.ext hi⟩

theorem lcTranslate {n : ℕ} [NeZero (2^n-1)] {α : GaloisField 2 n} (hα : isPrimElem α)
    (X : Submodule (ZMod 2) (GaloisField 2 n)) (t : LcG n) :
    lcD α (X.map (mulLE (α ^ t.val) (pow_ne_zero t.val hα.1)).toLinearMap) =
      (lcD α X).image (fun x => x+t) := by
  have hadd (i : LcG n) : α ^ (i + t).val = α ^ t.val * α ^ i.val := by
    rw [ZMod.val_add, pow_mod_of_pow_eq_one (primElem_pow_eq_one hα), pow_add, mul_comm]
  ext j
  simp only [lcD, mem_filter, mem_univ, true_and, Submodule.mem_map,
    LinearEquiv.coe_coe, mulLE_apply, mem_image]
  constructor
  · rintro ⟨y, hy, he⟩
    refine ⟨j - t, ?_, sub_add_cancel j t⟩
    have h := hadd (j - t)
    rw [sub_add_cancel, ← he] at h
    exact mul_left_cancel₀ (pow_ne_zero t.val hα.1) h ▸ hy
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, hi, (hadd i).symm⟩

theorem lcDiff {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) (hc : Nat.Coprime k (Fintype.card G)) (S : Set (Finset G))
    (hs : ∀ B ∈ S, B.card = k)
    (ht : ∀ B ∈ S, ∀ t : G, B.image (fun x => x+t) ∈ S)
    (hu : ∀ a : G, a ≠ 0 → ∃! B : Finset G, B ∈ S ∧ 0 ∈ B ∧ a ∈ B) :
    ∃ (s : ℕ) (B : Fin s → Finset G), (∀ j : Fin s, (B j).card = k) ∧
      ∀ a : G, a ≠ 0 → (univ.filter (fun q : Fin s × G × G =>
        q.2.1 ∈ B q.1 ∧ q.2.2 ∈ B q.1 ∧ q.2.1 ≠ q.2.2 ∧ q.2.1 - q.2.2 = a)).card = 1 := by
  have hk : Function.Bijective (fun a : G => k • a) := by
    apply Nat.Coprime.nsmul_right_bijective
    rw [Nat.card_eq_fintype_card]
    exact hc.symm
  have hsum : ∀ C ∈ S, ∀ t : G,
      (∑ x ∈ C.image (fun z => z + t), x) = (∑ x ∈ C, x) + k • t := by
    intro C hC t
    rw [Finset.sum_image (add_left_injective t).injOn,
      Finset.sum_add_distrib, Finset.sum_const, hs C hC]
  let U := {C : Finset G // C ∈ S ∧ (∑ x ∈ C, x) = 0}
  let e : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
  let B : Fin (Fintype.card U) → Finset G := fun j => (e j).1
  refine ⟨Fintype.card U, B, fun j => hs _ (e j).2.1, ?_⟩
  intro a ha
  obtain ⟨C, ⟨hC, h0, haC⟩, huniq⟩ := hu a ha
  obtain ⟨t, ht'⟩ := hk.2 (-(∑ x ∈ C, x))
  change k • t = -(∑ x ∈ C, x) at ht'
  have hzero : (∑ x ∈ C.image (fun z => z + t), x) = 0 := by
    rw [hsum C hC, ht', add_neg_cancel]
  let D : U := ⟨C.image (fun z => z + t), ht C hC t, hzero⟩
  rw [Finset.card_eq_one_iff_existsUnique]
  refine ⟨(e.symm D, a + t, t), ?_, ?_⟩
  · have hB : B (e.symm D) = C.image (fun z => z + t) := by
      unfold B
      rw [e.apply_symm_apply]
    refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
    change a + t ∈ B (e.symm D) ∧ t ∈ B (e.symm D) ∧ a + t ≠ t ∧ a + t - t = a
    rw [hB]
    exact ⟨Finset.mem_image.mpr ⟨a, haC, rfl⟩, Finset.mem_image.mpr ⟨0, h0, zero_add t⟩,
      add_ne_right.mpr ha, add_sub_cancel_right a t⟩
  · rintro ⟨j, x, y⟩ h
    obtain ⟨hx, hy, _, hxy⟩ := (Finset.mem_filter.mp h).2
    change x - y = a at hxy
    have hC' : (B j).image (fun z => z + -y) = C := by
      refine huniq _ ⟨ht _ (e j).2.1 (-y), ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨y, hy, add_neg_cancel y⟩
      · exact Finset.mem_image.mpr ⟨x, hx, (sub_eq_add_neg x y).symm.trans hxy⟩
    have hB : B j = C.image (fun z => z + y) := by
      rw [← hC', Finset.image_image]
      simp [Function.comp_def]
    have hy' : y = t := by
      apply hk.1
      change k • y = k • t
      apply add_left_cancel (a := ∑ z ∈ C, z)
      rw [← hsum C hC, ← hsum C hC, ← hB, hzero]
      exact (e j).2.2
    subst y
    have hj : j = e.symm D := e.eq_symm_apply.mpr (Subtype.ext hB)
    exact Prod.ext hj (Prod.ext (eq_add_of_sub_eq hxy) rfl)

-- [REPAIR] L784-805: the binary vector space is the extension field. Positive n gives the nonzero modulus and the powers of the primitive element give the Singer action.
-- We choose orbit representatives by zero sum, using that 2^k-1 and 2^n-1 are coprime. We count ordered pairs of distinct points as in L778-783.
theorem prove_claim_9 : claim_9 := by
  intro k n _ hkn _ α hα S hs hmul
  have hc : Nat.Coprime (2^k-1) (Fintype.card (LcG n)) := by
    rw [Nat.coprime_iff_gcd_eq_one, ZMod.card, Nat.pow_sub_one_gcd_pow_sub_one, hkn.gcd_eq_one]
    decide
  refine lcDiff _ hc (lcD α '' S) ?_ ?_ ?_
  · rintro _ ⟨X,hX,rfl⟩
    exact lcSize hα X (hs.1 X hX)
  · rintro _ ⟨X,hX,rfl⟩ t
    refine ⟨_,?_,lcTranslate hα X t⟩
    exact (hmul t.val) ▸ (show X.map (mulLE (α ^ t.val) (pow_ne_zero t.val hα.1)).toLinearMap ∈
      imageSub (mulLE (α ^ t.val) (pow_ne_zero t.val hα.1)) S from ⟨X,hX,rfl⟩)
  · intro a ha
    have h := prove_claim_21 n α hα 0 a ha
    rw [zero_add] at h
    obtain ⟨X,⟨hx,hx'⟩,huniq⟩ := hs.2 _ h
    have hzero := hx' (Submodule.subset_span (by simp : α ^ (0 : LcG n).val ∈
      ({α ^ (0 : LcG n).val, α ^ a.val} : Set (GaloisField 2 n))))
    have hone := hx' (Submodule.subset_span (by simp : α ^ a.val ∈
      ({α ^ (0 : LcG n).val, α ^ a.val} : Set (GaloisField 2 n))))
    refine ⟨lcD α X, ⟨⟨X,hx,rfl⟩,mem_filter.mpr ⟨mem_univ _,hzero⟩,
      mem_filter.mpr ⟨mem_univ _,hone⟩⟩,?_⟩
    rintro _ ⟨⟨Y,hy,rfl⟩,h0,ha'⟩
    apply congrArg (lcD α)
    exact huniq Y ⟨hy,Submodule.span_le.mpr
      (Set.pair_subset (mem_filter.mp h0).2 (mem_filter.mp ha').2)⟩

end Sub.S11088
