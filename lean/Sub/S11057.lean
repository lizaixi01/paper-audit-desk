import Mathlib
import Audit.A8665

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11057

open Audit.A8665 Finset Polynomial
open scoped Classical

noncomputable def kdPoly {G : Type} [AddCommGroup G] [Fintype G] (χ : AddChar G ℂ) : ℂ[X] :=
  ∏ x : G, (1 - C (χ x) * X)

noncomputable def kdVal (n d k : ℕ) : ℤ :=
  if d ∣ k then (-1 : ℤ) ^ (k + k/d) * (n/d).choose (k/d) else 0

theorem kdPImagePow {G : Type} [AddCommGroup G] [Fintype G] (χ : AddChar G ℂ) :
    χ ^ (univ.image χ).card = 1 := by
  let S := univ.image χ
  have hn : (∏ z ∈ S, z) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun z hz => ?_
    obtain ⟨y, _, rfl⟩ := mem_image.mp hz
    exact (χ.val_isUnit y).ne_zero
  refine AddChar.eq_one_iff.mpr fun x => ?_
  change χ x ^ S.card = 1
  apply (mul_eq_right₀ hn).mp
  rw [← prod_const, ← prod_mul_distrib]
  refine prod_nbij (fun z => χ x * z) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨y, _, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨x + y, mem_univ _, χ.map_add_eq_mul x y⟩
  · exact fun _ _ _ _ he => mul_left_cancel₀ (χ.val_isUnit x).ne_zero he
  · intro z hz
    obtain ⟨y, _, rfl⟩ := mem_image.mp hz
    refine ⟨χ (y-x), mem_image_of_mem χ (mem_univ _), ?_⟩
    simp only [← χ.map_add_eq_mul, add_comm x, sub_add_cancel]

theorem kdPImage {G : Type} [AddCommGroup G] [Fintype G] (χ : AddChar G ℂ) :
    univ.image χ = nthRootsFinset (orderOf χ) (1 : ℂ) := by
  have hd : 0 < orderOf χ := orderOf_pos χ
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    apply (mem_nthRootsFinset hd _).mpr
    exact AddChar.eq_one_iff.mp (pow_orderOf_eq_one χ) x
  · rw [(Complex.isPrimitiveRoot_exp _ hd.ne').card_nthRootsFinset]
    exact orderOf_le_of_pow_eq_one (card_pos.mpr ⟨χ 0, mem_image_of_mem χ (mem_univ _)⟩)
      (kdPImagePow χ)

theorem kdPFiber {G : Type} [AddCommGroup G] [Fintype G] (χ : AddChar G ℂ) :
    ∀ z ∈ univ.image χ,
      (univ.filter fun x => χ x = z).card = Fintype.card G / orderOf χ := by
  let m := (univ.filter fun x => χ x = 1).card
  have he : ∀ z ∈ univ.image χ, (univ.filter fun x => χ x = z).card = m := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    symm
    refine Finset.card_equiv (Equiv.addRight x) fun y => ?_
    simp [χ.map_add_eq_mul, mul_eq_right₀ (χ.val_isUnit x).ne_zero]
  have hc : Fintype.card G = orderOf χ * m := by
    rw [← card_univ, card_eq_sum_card_image χ, sum_congr rfl he, sum_const, smul_eq_mul,
      kdPImage χ, (Complex.isPrimitiveRoot_exp _ (orderOf_pos χ).ne').card_nthRootsFinset]
  intro z hz
  rw [he z hz, hc, Nat.mul_div_cancel_left _ (orderOf_pos χ)]

theorem kdProd {G : Type} [AddCommGroup G] [Fintype G] (χ : AddChar G ℂ) :
    kdPoly χ = (1 - X ^ orderOf χ) ^ (Fintype.card G / orderOf χ) := by
  have he : ∀ x ∈ univ, χ x ∈ univ.image χ := fun x hx => mem_image_of_mem χ hx
  have hp : (∏ z ∈ univ.image χ, (1 - C z * X)) = 1 - X ^ orderOf χ := by
    rw [kdPImage χ]
    refine Polynomial.funext fun y => ?_
    have hd := orderOf_pos χ
    have hr := Complex.isPrimitiveRoot_exp _ hd.ne'
    simpa only [eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow, one_pow]
      using (hr.pow_sub_pow_eq_prod_sub_mul 1 y hd).symm
  rw [kdPoly, ← prod_fiberwise_of_maps_to' he (fun z => (1 - C z * X)), ← hp, ← prod_pow]
  refine prod_congr rfl fun z hz => ?_
  rw [prod_const, kdPFiber χ z hz]

theorem kdCTerm {G : Type} [AddCommGroup G] [DecidableEq G] (χ : AddChar G ℂ)
    (S : Finset G) :
    (∏ x ∈ S, -(C (χ x) * X : ℂ[X])) =
      C ((-1 : ℂ)^S.card * χ (∑ x ∈ S, x)) * X ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [prod_insert hx, ih, card_insert_of_notMem hx, sum_insert hx, χ.map_add_eq_mul]
    simp only [pow_succ, map_mul, map_pow, map_neg, map_one]
    ring

theorem kdCCoeff {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (χ : AddChar G ℂ) (k : ℕ) :
    (-1 : ℂ)^k * (kdPoly χ).coeff k =
      ∑ S ∈ univ.powersetCard k, χ (∑ x ∈ S, x) := by
  unfold kdPoly
  simp only [sub_eq_add_neg]
  rw [prod_one_add, finsetSum_coeff, mul_sum, powersetCard_eq_filter, sum_filter]
  apply sum_congr rfl
  intro S _
  rw [kdCTerm, coeff_C_mul_X_pow]
  by_cases h : S.card = k
  · rw [h, ite_eq_left rfl, ite_eq_left rfl, ← mul_assoc, ← mul_pow]
    simp
  · simp [h, Ne.symm h]

theorem kdCount (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (k : ℕ) :
    (∑ χ : AddChar G ℂ, ((-1:ℂ)^k * (kdPoly χ).coeff k)) =
      (Fintype.card G:ℂ) * (zeroSumSubsetCount G k : ℂ) := by
  simp_rw [kdCCoeff]
  rw [sum_comm]
  simp_rw [AddChar.sum_apply_eq_ite]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

theorem kdGCard {r : ℕ} {n : Fin r → ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (e : G ≃+ (∀ i, ZMod (n i))) (hn : ∀ i, 1 < n i) :
    Fintype.card G = ∏ i, n i := by
  let : ∀ i, NeZero (n i) := fun i => ⟨(zero_lt_one.trans (hn i)).ne'⟩
  rw [Fintype.card_congr e.toEquiv, Fintype.card_pi]
  exact prod_congr rfl fun i _ => ZMod.card _

theorem kdGOrder {r : ℕ} {n : Fin r → ℕ} {G : Type} [AddCommGroup G]
    (e : G ≃+ (∀ i, ZMod (n i))) (m : ℕ) (hm : ∀ i, n i ∣ m)
    (χ : AddChar G ℂ) : orderOf χ ∣ m := by
  apply orderOf_dvd_iff_pow_eq_one.mpr
  refine AddChar.ext _ _ fun x => ?_
  have hz : m • x = 0 := by
    apply e.injective
    rw [map_nsmul, map_zero]
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr (hm i), zero_mul]
    rfl
  rw [pow_apply, ← AddChar.map_nsmul_eq_pow, hz, AddChar.map_zero_eq_one,
    one_apply]

theorem kdGExists {r : ℕ} {n : Fin r → ℕ} {G : Type} [AddCommGroup G]
    (e : G ≃+ (∀ i, ZMod (n i))) (j : Fin r) (d : ℕ) (hd : 0 < d) (h : d ∣ n j) :
    ∃ χ : AddChar G ℂ, orderOf χ = d := by
  let : NeZero d := ⟨hd.ne'⟩
  let f : G →+ ZMod d := (ZMod.castHom h (ZMod d)).toAddMonoidHom.comp
    ((Pi.evalAddMonoidHom (fun i => ZMod (n i)) j).comp e.toAddMonoidHom)
  let χ := ZMod.stdAddChar.compAddMonoidHom f
  have hpow (a : ℕ) (x : G) : (χ^a) x = ZMod.stdAddChar ((a : ZMod d) * f x) := by
    rw [pow_apply, show χ x = ZMod.stdAddChar (f x) from rfl,
      ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  refine ⟨χ, Nat.dvd_antisymm ?_ ?_⟩
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    refine AddChar.ext _ _ fun x => ?_
    rw [hpow, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one, one_apply]
  · let x := e.symm (fun _ => 1)
    have hx : f x = 1 := by
      change ZMod.castHom h (ZMod d) (e (e.symm (fun _ => 1)) j) = 1
      rw [e.apply_symm_apply, map_one]
    have hχ := hpow (orderOf χ) x
    rw [pow_orderOf_eq_one, one_apply, hx, mul_one,
      ← (ZMod.stdAddChar (N := d)).map_zero_eq_one] at hχ
    exact (ZMod.natCast_eq_zero_iff _ _).mp (ZMod.injective_stdAddChar hχ.symm)

theorem kdGEven {r : ℕ} (n : Fin (r+1) → ℕ)
    (hd : ∀ i j : Fin (r+1), i ≤ j → n i ∣ n j) :
    Even (∏ i : Fin r, n i.castSucc) ↔
      ∃ i : Fin (r+1), i.val + 2 = r+1 ∧ Even (n i) := by
  constructor
  · intro he
    by_contra h
    apply (Nat.not_even_iff_odd.mpr ?_) he
    refine prod_induction _ Odd (fun _ _ a b => Nat.odd_mul.mpr ⟨a, b⟩) (by simp) ?_
    intro i _
    apply Nat.not_even_iff_odd.mp
    intro hi
    have hr : 0 < r := Nat.zero_lt_of_lt i.isLt
    let j : Fin (r+1) := ⟨r-1, by omega⟩
    have hij : i.castSucc ≤ j := by
      change i.val ≤ r-1
      omega
    exact h ⟨j, by change r-1+2 = r+1; omega,
      even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hi).trans (hd _ _ hij))⟩
  · rintro ⟨i, hi, he⟩
    let j : Fin r := ⟨i.val, by omega⟩
    have hji : j.castSucc = i := Fin.ext rfl
    have hp := dvd_prod_of_mem (fun a : Fin r => n a.castSucc) (mem_univ j)
    rw [hji] at hp
    exact even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans hp)

theorem kdGCriterion {G : Type} [AddCommGroup G] [Fintype G]
    (m A k : ℕ) (hm : 0 < m) (hk : 0 < k) (hc : Fintype.card G = A*m)
    (hord : ∀ χ : AddChar G ℂ, orderOf χ ∣ m)
    (hex : ∀ d : ℕ, 0 < d → d ∣ m → ∃ χ : AddChar G ℂ, orderOf χ = d) :
    (¬ ∃ χ : AddChar G ℂ, Even (orderOf χ) ∧ Odd (Fintype.card G / orderOf χ) ∧ orderOf χ ∣ k) ↔
      Odd (Fintype.card G) ∨ Even A ∨ padicValNat 2 k < padicValNat 2 m := by
  simp only [hc, Nat.padicValNat_def]
  constructor
  · intro h
    by_contra hbad
    obtain ⟨hn, hrest⟩ := not_or.mp hbad
    obtain ⟨ha, hv⟩ := not_or.mp hrest
    have hao : Odd A := Nat.not_even_iff_odd.mp ha
    have hem : Even m := (Nat.even_mul.mp (Nat.not_odd_iff_even.mp hn)).resolve_left ha
    let d := 2 ^ multiplicity 2 m
    have hd : d ∣ m := pow_multiplicity_dvd 2 m
    have hdk : d ∣ k := (multiplicity_dvd_iff_le hk.ne').mpr (le_of_not_gt hv)
    have hde : Even d := by
      have hv' := one_le_multiplicity_of_dvd hm.ne' (even_iff_two_dvd.mp hem)
      exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    have hodd : Odd (m/d) := by
      apply Nat.not_even_iff_odd.mp
      intro he
      apply pow_succ_multiplicity_not_dvd (p := 2) hm.ne'
      rw [pow_succ]
      exact (mul_dvd_mul_left d (even_iff_two_dvd.mp he)).trans (Nat.mul_div_cancel' hd).dvd
    obtain ⟨χ, hχ⟩ := hex d (by unfold d; positivity) hd
    apply h
    refine ⟨χ, ?_⟩
    rw [hχ, Nat.mul_div_assoc _ hd]
    exact ⟨hde, Nat.odd_mul.mpr ⟨hao, hodd⟩, hdk⟩
  · rintro h ⟨χ, he, ho, hk'⟩
    have hm' := hord χ
    rw [Nat.mul_div_assoc _ hm', Nat.odd_mul] at ho
    rcases h with h | h | h
    · exact (Nat.not_even_iff_odd.mpr (Nat.odd_mul.mp h).2)
        (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans hm'))
    · exact (Nat.not_even_iff_odd.mpr ho.1) h
    · have hv : multiplicity 2 (m / orderOf χ) = 0 :=
        multiplicity_eq_zero_of_not_dvd (fun ht => Nat.not_even_iff_odd.mpr ho.2
          (even_iff_two_dvd.mpr ht))
      rw [Nat.multiplicity_div_of_dvd hm'] at hv
      have hd : 2 ^ multiplicity 2 (orderOf χ) ∣ k :=
        (pow_multiplicity_dvd _ _).trans hk'
      have := (multiplicity_dvd_iff_le hk.ne').mp hd
      omega

theorem kdGroup (r : ℕ) (n : Fin r → ℕ) (G : Type) [AddCommGroup G] [Fintype G]
    (e : Nonempty (G ≃+ (∀ i, ZMod (n i)))) (hn : ∀ i, 1 < n i)
    (hd : ∀ i j : Fin r, i ≤ j → n i ∣ n j) (k : ℕ) (hk : 0 < k) :
    (¬ ∃ χ : AddChar G ℂ, Even (orderOf χ) ∧ Odd (Fintype.card G / orderOf χ) ∧ orderOf χ ∣ k) ↔
        Odd (Fintype.card G) ∨
        (∃ i : Fin r, i.val + 2 = r ∧ Even (n i)) ∨
        (∃ i : Fin r, i.val + 1 = r ∧
          padicValNat 2 k < padicValNat 2 (n i)) := by
  obtain ⟨e⟩ := e
  have hc := kdGCard e hn
  cases r with
  | zero =>
    have hone : Fintype.card G = 1 := by simpa using hc
    refine ⟨fun _ => Or.inl (by simp [hone]), ?_⟩
    rintro _ ⟨χ, hχ, _⟩
    have ho := Nat.eq_one_of_dvd_one (kdGOrder e 1 (fun i => Fin.elim0 i) χ)
    simp [ho] at hχ
  | succ r =>
    rw [Fin.prod_univ_castSucc] at hc
    have hl : (∃ i : Fin (r+1), i.val+1 = r+1 ∧ padicValNat 2 k < padicValNat 2 (n i)) ↔
        padicValNat 2 k < padicValNat 2 (n (Fin.last r)) := by
      constructor
      · rintro ⟨i, hi, hv⟩
        have he : i = Fin.last r := Fin.ext (Nat.succ.inj hi)
        rwa [← he]
      · exact fun hv => ⟨Fin.last r, rfl, hv⟩
    rw [hl, ← kdGEven n hd]
    exact kdGCriterion _ _ k (zero_lt_one.trans (hn _)) hk hc
      (kdGOrder e _ (fun i => hd i _ (Fin.le_last i))) (kdGExists e (Fin.last r))

theorem kdCoefAux (n k : ℕ) :
    ((1 - X:ℂ[X]) ^ n).coeff k = (-1:ℂ)^k * n.choose k := by
  rw [sub_eq_add_neg,add_comm,add_pow,finsetSum_coeff]
  have h (i : ℕ) : ((-X:ℂ[X]) ^ i * 1 ^ (n-i) * ↑(n.choose i)).coeff k =
      if k=i then (-1:ℂ)^i * n.choose i else 0 := by
    rw [one_pow,mul_one,neg_pow,mul_comm _ (↑(n.choose i):ℂ[X]),← mul_assoc]
    have he : (↑(n.choose i):ℂ[X]) * (-1)^i = C ((-1:ℂ)^i * n.choose i) := by
      simp [mul_comm]
    rw [he,coeff_C_mul_X_pow]
  simp_rw [h]
  by_cases hk : k ≤ n
  · simp [Nat.lt_succ_of_le hk]
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]

theorem kdCoeff {G : Type} [AddCommGroup G] [Fintype G] (χ : AddChar G ℂ) (k : ℕ) :
    (-1:ℂ)^k * (kdPoly χ).coeff k =
    (kdVal (Fintype.card G) (orderOf χ) k : ℂ) := by
  have hd : 0 < orderOf χ := orderOf_pos χ
  have hp : kdPoly χ =
      Polynomial.expand ℂ (orderOf χ) ((1-X)^(Fintype.card G / orderOf χ)) := by
    rw [kdProd,map_pow,map_sub,map_one,expand_X]
  rw [hp,coeff_expand hd,kdVal]
  split <;> simp [kdCoefAux,pow_add,mul_assoc]

theorem kdTotal (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (k : ℕ) :
    (∑ χ : AddChar G ℂ, kdVal (Fintype.card G) (orderOf χ) k) =
      (Fintype.card G:ℤ) * zeroSumSubsetCount G k := by
  have hh := kdCount G k
  simp_rw [kdCoeff] at hh
  exact_mod_cast hh

theorem kdSign {n d k : ℕ} (hd : 0 < d) (hdn : d ∣ n) (hk : k ≤ n) :
    kdVal n d k - kdVal n d (n-k) =
    if Even d ∧ Odd (n/d) ∧ d ∣ k then 2 * kdVal n d k else 0 := by
  have hn' := Nat.mul_div_cancel' hdn
  by_cases hv : d ∣ k
  swap
  · have hv' := mt (Nat.dvd_sub_iff_right hk hdn).mp hv
    simp [kdVal,hv,hv']
  have he : (n-k)/d = n/d - k/d := by
    rw [← Nat.mul_div_cancel_left (n/d-k/d) hd, Nat.mul_sub, hn', Nat.mul_div_cancel' hv]
  have hle : k/d ≤ n/d := Nat.div_le_div_right hk
  have hp : Even n ↔ Even d ∨ Even (n/d) :=
    (congrArg Even hn'.symm).to_iff.trans Nat.even_mul
  simp only [kdVal,ite_eq_left hv,ite_eq_left ((Nat.dvd_sub_iff_right hk hdn).mpr hv),he,
    Nat.choose_symm hle]
  simp only [neg_one_pow_eq_ite, Nat.even_iff, Nat.odd_iff] at *
  split_ifs <;> first | ring1 | omega

theorem kdAlign {n k d e : ℕ} (he : 0 < e) (hd : d ∣ n) (he' : e ∣ n)
    (hdn : Odd (n/d)) (hen : Odd (n/e)) (hdk : d ∣ k) (hek : e ∣ k) :
    (-1:ℤ) ^ (k+k/d) = (-1:ℤ) ^ (k+k/e) := by
  have hmul : k/d * (n/e) = k/e * (n/d) := by
    apply Nat.eq_of_mul_eq_mul_left he
    calc
      _ = k/d * (e * (n/e)) := by ring
      _ = k/d * n := by rw [Nat.mul_div_cancel' he']
      _ = k/d * (d * (n/d)) := by rw [Nat.mul_div_cancel' hd]
      _ = (d*(k/d)) * (n/d) := by ring
      _ = k * (n/d) := by rw [Nat.mul_div_cancel' hdk]
      _ = _ := by rw [← mul_assoc, Nat.mul_div_cancel' hek]
  have hp := (congrArg Odd hmul).to_iff
  simp only [Nat.odd_mul,hdn,hen,and_true] at hp
  rw [Nat.odd_iff,Nat.odd_iff] at hp
  rw [neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two (k+k/e)]
  congr 1
  omega

theorem kdGood {n k d e : ℕ} (hd : 0 < d) (he : 0 < e) (hd' : d ∣ n) (he' : e ∣ n)
    (hen : Odd (n/e)) (hek : e ∣ k) (hk : k ≤ n) :
    (-1:ℤ) ^ (k+k/e) * (kdVal n d k - kdVal n d (n-k)) =
    if Even d ∧ Odd (n/d) ∧ d ∣ k then 2 * ((n/d).choose (k/d):ℤ) else 0 := by
  rw [kdSign hd hd' hk]
  split
  · rename_i hp
    rw [kdVal, ite_eq_left hp.2.2,kdAlign he hd' he' hp.2.1 hen hp.2.2 hek]
    rw [neg_one_pow_eq_ite]
    split <;> ring
  · rw [mul_zero]

theorem kdChar {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {k : ℕ} (hk : k ≤ Fintype.card G) :
    zeroSumSubsetCount G k = zeroSumSubsetCount G (Fintype.card G - k) ↔
    ¬ ∃ χ : AddChar G ℂ, Even (orderOf χ) ∧ Odd (Fintype.card G / orderOf χ) ∧ orderOf χ ∣ k := by
  let n := Fintype.card G
  have hn : (n:ℤ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
  have hd (χ : AddChar G ℂ) : orderOf χ ∣ n := by
    simpa only [AddChar.card_eq] using (orderOf_dvd_card (x := χ))
  rw [← Nat.cast_inj (R := ℤ), ← mul_right_inj' hn, ← kdTotal, ← kdTotal,
    ← sub_eq_zero, ← sum_sub_distrib]
  constructor
  · rintro he ⟨ψ,hψ,hψ',hψk⟩
    let M := (-1:ℤ) ^ (k+k/orderOf ψ)
    have hg (χ : AddChar G ℂ) := kdGood (orderOf_pos χ) (orderOf_pos ψ) (hd χ) (hd ψ) hψ' hψk hk
    have hp : 0 < ∑ χ : AddChar G ℂ, M * (kdVal n (orderOf χ) k - kdVal n (orderOf χ) (n-k)) := by
      refine sum_pos' ?_ ⟨ψ,mem_univ _,?_⟩
      · intro χ _
        unfold M
        rw [hg]
        split <;> positivity
      · unfold M
        rw [hg ψ, ite_eq_left ⟨hψ,hψ',hψk⟩]
        have ht : 0 < (n / orderOf ψ).choose (k / orderOf ψ) :=
          Nat.choose_pos (Nat.div_le_div_right hk)
        positivity
    rw [← mul_sum,he,mul_zero] at hp
    exact lt_irrefl _ hp
  · intro he
    refine sum_eq_zero fun χ _ => ?_
    rw [kdSign (orderOf_pos χ) (hd χ) hk, ite_eq_right (fun h => he ⟨χ,h⟩)]

-- [NOTE] L112-123, L455-474. Positions are zero-based. We compare the two counts by summing over individual characters. All nonzero differences share the same sign by kdAlign.
theorem prove_claim_4 : claim_4 := by
  intro r n G _ _ _ e hn hd k hk hkn
  exact (kdChar (by omega)).trans (kdGroup r n G e hn hd k hk)

end Sub.S11057
