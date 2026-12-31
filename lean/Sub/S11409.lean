import Mathlib
import Audit.A8981

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11409

open Polynomial Finset

noncomputable def dsPoly (F : ℤ[X]) (q b : ℕ) : ℤ[X] :=
  F.scaleRoots (q : ℤ) + C (b : ℤ)

noncomputable def dsReal (F : ℤ[X]) : ℝ[X] := F.map (Int.castRingHom ℝ)

def dsValue {m : ℕ} (c d : Fin m → ℤ) (T b : ℕ) : ℤ :=
  ∏ i, (c i * (b : ℤ) + d i * (T : ℤ))

def dsOK (S : Finset ℕ) (z : ℤ) : Prop :=
  Squarefree z ∧ ∀ p ∈ S, ¬ (p : ℤ) ∣ z

def dsLocal {m : ℕ} (c d : Fin m → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ b : ℕ, ∀ i, ¬ (p : ℤ) ∣ c i * (b : ℤ) + d i

def dsDistinct {m : ℕ} (c d : Fin m → ℤ) : Prop :=
  ∀ i j, i ≠ j → c i * d j ≠ c j * d i

def dsShape (n : ℕ) (F : ℤ[X]) (t : Fin (n - 1) → ℝ) : Prop :=
  F.Monic ∧ F.natDegree = n ∧ F.eval 0 = 0 ∧
  (∀ i, 0 < t i) ∧
  (∀ i j, i < j → (16 * 4^n : ℝ) * t i < t j) ∧
  (dsReal F).derivative = C (n : ℝ) * ∏ i, (X - C (t i))

def dsSigns (n : ℕ) (F : ℤ[X]) (t : Fin (n - 1) → ℝ) : Prop :=
  StrictMono t ∧ StrictMono (fun i => |(dsReal F).eval (t i)|) ∧
    ∀ i, 0 < (-1 : ℝ) ^ (n - 1 - i.val) * (dsReal F).eval (t i)

def dsValues (n : ℕ) (F : ℤ[X]) (t : Fin (n - 1) → ℝ)
    (c d : Fin (n - 1) → ℤ) : Prop :=
  (∀ i, 0 < c i) ∧ (∏ i, c i) = (n : ℤ)^n ∧
    ∀ i, (d i : ℝ) = (c i : ℝ) * (dsReal F).eval (t i)

open Polynomial Finset Filter

def dsConstruct : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ (F : ℤ[X]) (t : Fin (n - 1) → ℝ) (c d : Fin (n - 1) → ℤ),
      dsShape n F t ∧ dsValues n F t c d ∧ dsLocal c d

def dsSignsBound : Prop :=
  ∀ (n : ℕ) (F : ℤ[X]) (t : Fin (n - 1) → ℝ), 2 ≤ n → dsShape n F t → dsSigns n F t

def dsRootWindow : Prop :=
  ∀ (n : ℕ) (F : ℤ[X]) (t : Fin (n - 1) → ℝ), 2 ≤ n → dsShape n F t → dsSigns n F t →
    ∀ r s : ℕ, r + 2*s = n → ∃ L U : ℝ, 0 < L ∧ L < U ∧
      ∀ B : ℝ, L < B → B < U → ((dsReal F + C B).roots.toFinset.card = r)

def dsRealScale : Prop :=
  ∀ (n : ℕ) (F : ℤ[X]) (q b : ℕ), 2 ≤ n → F.Monic → F.natDegree = n → 0 < q →
    (dsReal (dsPoly F q b)).roots.toFinset.card =
      (dsReal F + C ((b : ℝ) / (q : ℝ)^n)).roots.toFinset.card

def dsDisc : Prop :=
  ∀ (n : ℕ) (F : ℤ[X]) (t : Fin (n - 1) → ℝ) (c d : Fin (n - 1) → ℤ),
    2 ≤ n → dsShape n F t → dsValues n F t c d → ∀ q b : ℕ, 0 < q →
    (dsPoly F q b).discr = dsValue c d (q^n) b ∨
    (dsPoly F q b).discr = - dsValue c d (q^n) b

def dsIrr : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ ℓ b₀ : ℕ, n < ℓ ∧ ℓ.Prime ∧ ¬ ℓ ∣ b₀ ∧
    ∀ (F : ℤ[X]) (q b : ℕ), F.Monic → F.natDegree = n → ℓ ∣ q →
      b ≡ b₀ [MOD ℓ] → Irreducible (dsPoly F q b)

def dsSieve : Prop :=
  ∀ (m : ℕ) (c d : Fin m → ℤ), 0 < m → (∀ i, 0 < c i) → dsDistinct c d → dsLocal c d →
    ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
    ∀ (ℓ b₀ : ℕ), ℓ.Prime → (∀ i, ¬ (ℓ : ℤ) ∣ c i) → ¬ ℓ ∣ b₀ →
    ∀ L U : ℝ, 0 < L → L < U →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℕ in atTop, ℓ ∣ T → (∀ p : ℕ, p.Prime → p ∣ T → p = ℓ) →
       ∃ H : Finset ℕ, δ * (T : ℝ) ≤ H.card ∧
         ∀ b ∈ H, L * (T : ℝ) < b ∧ (b : ℝ) < U * (T : ℝ) ∧
            b ≡ b₀ [MOD ℓ] ∧ dsOK S (dsValue c d T b)

def dsProductCount : Prop :=
  ∀ (m : ℕ) (c d : Fin m → ℤ), 0 < m → (∀ i, 0 < c i) →
    ∀ U : ℝ, 0 < U → ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (T : ℕ) (H : Finset ℕ) (v : ℕ → ℤ),
     (∀ b ∈ H, (b : ℝ) < U * (T : ℝ)) →
     (∀ b ∈ H, v b = dsValue c d T b ∨ v b = -dsValue c d T b) →
     (∀ b ∈ H, |(v b : ℝ)| ≤ C₀ * (T : ℝ)^m) ∧ H.card ≤ 2*m*(H.image v).card

def dsPowerSelect : Prop :=
  ∀ (ℓ n m : ℕ), 1 < ℓ → 0 < n → 0 < m →
    ∀ C₀ : ℝ, 0 < C₀ →
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℕ, ∀ᶠ N : ℕ in atTop,
      ∃ k : ℕ, 0 < k ∧ K ≤ (ℓ ^ k)^n ∧
      C₀ * (((ℓ : ℝ)^k)^n)^m ≤ N ∧ δ * (N : ℝ)^((1:ℝ)/(m:ℝ)) ≤ ((ℓ : ℝ)^k)^n

open Polynomial Finset

theorem dsShP_div (k : ℕ) (a : ℤ) (u : Fin k → ℤ)
    (ha : (↑(k+1 : ℕ) : ℤ) ∣ a)
    (hu : ∀ j, (↑(Nat.factorial (k+2)) : ℤ) ∣ u j)
    (i : ℕ) (hi : i < k+2) :
    (↑(i+1 : ℕ) : ℤ) ∣
      ((C (↑(k+2 : ℕ) : ℤ) * X - C a) * ∏ j, (X - C (u j))).coeff i := by
  have hmod : ∀ j, (u j : ZMod (i+1)) = 0 := by
    intro j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact dvd_trans (Int.natCast_dvd_natCast.mpr
      (Nat.dvd_factorial (Nat.succ_pos i) hi)) (hu j)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change (Int.castRingHom (ZMod (i+1)))
    (((C (↑(k+2 : ℕ) : ℤ) * X - C a) * ∏ j, (X - C (u j))).coeff i) = 0
  rw [← coeff_map]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_prod, map_X, map_C,
    Int.coe_castRingHom, Int.cast_natCast, hmod, C_0, sub_zero, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [sub_mul, mul_assoc, ← pow_succ', coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  by_cases hi₁ : i = k+1
  · subst i
    rw [ite_eq_left rfl, ite_eq_right (Nat.succ_ne_self k), sub_zero]
    exact ZMod.natCast_self (k+2)
  rw [ite_eq_right hi₁]
  by_cases hi₀ : i = k
  · subst i
    rw [ite_eq_left rfl, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha, sub_zero]
  rw [ite_eq_right hi₀, sub_zero]

theorem dsSh_prim (k : ℕ) (a : ℤ) (u : Fin k → ℤ)
    (ha : (↑(k+1 : ℕ) : ℤ) ∣ a)
    (hu : ∀ i, (↑(Nat.factorial (k+2)) : ℤ) ∣ u i) :
    ∃ F : ℤ[X], F.Monic ∧ F.natDegree = k+2 ∧ F.eval 0 = 0 ∧
      F.derivative = (C (↑(k+2 : ℕ) : ℤ) * X - C a) * ∏ i, (X - C (u i)) := by
  let P : ℤ[X] := C (↑(k+2 : ℕ) : ℤ) * X - C a
  let Q : ℤ[X] := ∏ i, (X - C (u i))
  let D := P * Q
  have hn : (↑(k+2 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k+1)
  have hp : P.leadingCoeff = (↑(k+2 : ℕ) : ℤ) := by
    dsimp only [P]
    rw [sub_eq_add_neg, ← map_neg C a, leadingCoeff_linear hn]
  have hq : Q.leadingCoeff = 1 := (monic_prod_X_sub_C u univ).leadingCoeff
  have hl : D.leadingCoeff = (↑(k+2 : ℕ) : ℤ) := by
    dsimp only [D]
    rw [leadingCoeff_mul, hp, hq, mul_one]
  have hd : D.natDegree = k+1 := by
    have hprod : P.leadingCoeff * Q.leadingCoeff ≠ 0 := by
      rw [hp, hq, mul_one]
      exact hn
    change (P * Q).natDegree = k+1
    rw [natDegree_mul' hprod]
    dsimp only [P, Q]
    rw [natDegree_sub_C, natDegree_C_mul_X _ hn, natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_univ, Fintype.card_fin, Nat.add_comm]
  let F : ℤ[X] := ∑ i ∈ range (k+2), monomial (i+1) (D.coeff i / (↑(i+1 : ℕ) : ℤ))
  have hf : F.derivative = D := by
    refine Eq.trans ?_ (D.as_sum_range' (k+2) (by omega)).symm
    dsimp only [F]
    rw [derivative_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hdiv : (↑(i+1 : ℕ) : ℤ) ∣ D.coeff i :=
      dsShP_div k a u ha hu i (Finset.mem_range.mp hi)
    rw [derivative_monomial, Nat.add_sub_cancel, Int.ediv_mul_cancel hdiv]
  have hdeg : F.natDegree = k+2 := by
    have h := natDegree_derivative F
    rw [hf, hd] at h
    omega
  refine ⟨F, ?_, hdeg, ?_, hf⟩
  · have h := leadingCoeff_derivative F
    rw [hf, hl, hdeg] at h
    exact Monic.def.mpr (mul_right_cancel₀ hn (h.symm.trans (one_mul _).symm))
  · simp [F, eval_finsetSum, eval_monomial]

open Polynomial Finset

theorem dsSh_val (n : ℕ) (hn : 2 ≤ n) (a : ℤ) (F : ℤ[X])
    (hm : F.Monic) (hd : F.natDegree = n) (h0 : F.eval 0 = 0) :
    ∃ d : ℤ, (d : ℝ) = (n : ℝ)^n * (dsReal F).eval ((a : ℝ) / n) ∧
      a ∣ d ∧ (n : ℤ) ∣ d - a^n := by
  refine ⟨∑ j ∈ Finset.range (n + 1), F.coeff j * a^j * (n : ℤ)^(n-j), ?_, ?_, ?_⟩
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.ne_of_gt (lt_of_lt_of_le (Nat.zero_lt_succ 1) hn))
    rw [Int.cast_sum, dsReal, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, hd,
      Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    change (F.coeff j : ℝ) * (a : ℝ)^j * (n : ℝ)^(n-j) =
      (n : ℝ)^n * ((F.coeff j : ℝ) * ((a : ℝ) / n)^j)
    rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, eq_div_iff (pow_ne_zero j hnR),
      mul_assoc ((F.coeff j : ℝ) * (a : ℝ)^j), pow_sub_mul_pow _ hjn, mul_comm]
  · apply Finset.dvd_sum
    intro j _
    by_cases hj : j = 0
    · subst j
      rw [Polynomial.coeff_zero_eq_eval_zero, h0, zero_mul, zero_mul]
      exact dvd_zero _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self a hj) _) _
  · have hc : F.coeff n = 1 := hd ▸ hm.coeff_natDegree
    rw [Finset.sum_range_succ, hc, one_mul, Nat.sub_self, pow_zero, mul_one,
      add_sub_cancel_right]
    apply Finset.dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_right
      (dvd_pow_self (n : ℤ) (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hj))) _

open Finset

theorem dsSh_a (n : ℕ) (hn : 2 ≤ n) :
    ∃ a : ℤ, 0 < a ∧ (↑(n-1 : ℕ) : ℤ) ∣ a ∧
      ∀ p : ℕ, p.Prime → p ≤ n →
        (p ∣ n → ¬(p : ℤ) ∣ a) ∧ (¬ p ∣ n → (p : ℤ) ∣ a) := by
  let S := (range (n + 1)).filter (fun q => q.Prime ∧ ¬ q ∣ n)
  let A := (n - 1) * ∏ q ∈ S, q
  have hA : 0 < A := by
    apply Nat.mul_pos (Nat.sub_pos_of_lt (show 1 < n from hn))
    exact Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.1.pos
  refine ⟨(A : ℤ), Int.natCast_pos.mpr hA,
    Int.natCast_dvd_natCast.mpr (dvd_mul_right (n - 1) (∏ q ∈ S, q)), ?_⟩
  intro p hp hle
  constructor
  · intro hpn hd
    have hdiv : p ∣ (n - 1) * ∏ q ∈ S, q := Int.natCast_dvd_natCast.mp hd
    rcases hp.dvd_mul.mp hdiv with hpred | hprod
    · have h := Nat.dvd_sub hpn hpred
      rw [Nat.sub_sub_self (le_trans (by decide : 1 ≤ 2) hn)] at h
      exact hp.not_dvd_one h
    · obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod
      obtain ⟨hqprime, hqn⟩ := (Finset.mem_filter.mp hq).2
      have heq := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp hpq
      exact hqn (heq ▸ hpn)
  · intro hpn
    have hmem : p ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hp, hpn⟩
    exact Int.natCast_dvd_natCast.mpr
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q) hmem).mul_left (n - 1))

theorem dsSh_local (m n : ℕ) (hm : m < n) (c d : Fin m → ℤ)
    (hc : ∀ i, c i ∣ (n : ℤ)^n)
    (hs : ∀ p : ℕ, p.Prime → p ≤ n → ∀ i, ¬ (p : ℤ) ∣ c i + d i) :
    dsLocal c d := by
  intro p hp
  by_cases hpn : p ≤ n
  · exact ⟨1, fun i => by simpa only [Nat.cast_one, mul_one] using hs p hp hpn i⟩
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hunit (i : Fin m) : (c i : ZMod p) ≠ 0 := by
    intro hi
    have hd := dvd_trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hi) (hc i)
    rw [← Nat.cast_pow, Int.natCast_dvd_natCast] at hd
    exact hpn (Nat.le_of_dvd (lt_of_le_of_lt (Nat.zero_le m) hm) (hp.dvd_of_dvd_pow hd))
  let bad : Fin m → ZMod p := fun i => -(d i : ZMod p) / (c i : ZMod p)
  have hmiss : ¬ Function.Surjective bad := by
    intro hsurj
    have h := Fintype.card_le_of_surjective bad hsurj
    rw [ZMod.card, Fintype.card_fin] at h
    exact hpn (le_trans h hm.le)
  obtain ⟨x, hx⟩ := not_forall.mp hmiss
  refine ⟨x.val, ?_⟩
  intro i hi
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hi
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at he
  refine hx ⟨i, ?_⟩
  change -(d i : ZMod p) / (c i : ZMod p) = x
  rw [div_eq_iff (hunit i), mul_comm]
  exact (eq_neg_of_add_eq_zero_left he).symm

open Polynomial Finset

noncomputable def dsSh_t (k n : ℕ) (a : ℤ) (u : Fin k → ℤ) : Fin (k+1) → ℝ :=
  Fin.cons (α := fun _ : Fin (k+1) => ℝ) ((a : ℝ) / n) (fun i => (u i : ℝ))

theorem dsSh_nodes (k n : ℕ) (hn : 2 ≤ n) (a : ℤ) (ha : 0 < a) :
    ∃ u : Fin k → ℤ, (∀ i, (n.factorial : ℤ) ∣ u i) ∧
      (∀ i, 0 < dsSh_t k n a u i) ∧
      ∀ i j, i < j → (16 * 4^n : ℝ) * dsSh_t k n a u i < dsSh_t k n a u j := by
  let H : ℝ := 16 * 4^n
  let Q : ℤ := 16 * 4^n + 1
  let w (l : ℕ) : ℝ := (n.factorial : ℝ) * (a : ℝ) * (Q : ℝ)^l
  let u (i : Fin k) : ℤ := (n.factorial : ℤ) * a * Q^(i.val + 1)
  have hH : 0 < H := by unfold H; positivity
  have hQ : (Q : ℝ) = H + 1 := by simp [Q, H]
  have hQ1 : 1 ≤ (Q : ℝ) := by rw [hQ]; exact le_add_of_nonneg_left hH.le
  have hHQ : H < (Q : ℝ) := by rw [hQ]; exact lt_add_one H
  have hft : 1 ≤ (n.factorial : ℝ) := by
    exact_mod_cast (show 1 ≤ n.factorial from Nat.factorial_pos n)
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hQpos : 0 < (Q : ℝ) := hH.trans hHQ
  have hfpos : 0 < (n.factorial : ℝ) := zero_lt_one.trans_le hft
  have wpos (l : ℕ) : 0 < w l := mul_pos (mul_pos hfpos haR) (pow_pos hQpos l)
  have ucast (i : Fin k) : (u i : ℝ) = w (i.val + 1) := by
    simp only [u, w, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
  have step (i j : ℕ) (hij : i < j) : H * w i < w j := by
    calc
      H * w i < (Q : ℝ) * w i := mul_lt_mul_of_pos_right hHQ (wpos i)
      _ = w (i + 1) := by unfold w; rw [pow_succ]; ring
      _ ≤ w j := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ1 (show i+1 ≤ j from hij))
        (mul_pos hfpos haR).le
  refine ⟨u, fun i => dvd_mul_of_dvd_left (dvd_mul_right _ _) _, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [dsSh_t, Fin.cons_zero]
      exact div_pos haR (zero_lt_one.trans_le hnR)
    | succ i =>
      rw [dsSh_t, Fin.cons_succ, ucast]
      exact wpos _
  · intro i j hij
    cases j using Fin.cases with
    | zero => exact False.elim (Fin.not_lt_zero i hij)
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        simp only [dsSh_t, Fin.cons_zero, Fin.cons_succ, ucast]
        have hle : (a : ℝ) / n ≤ w 0 := by
          simp only [w, pow_zero, mul_one]
          exact (div_le_self haR.le hnR).trans (le_mul_of_one_le_left haR.le hft)
        exact (mul_le_mul_of_nonneg_left hle hH.le).trans_lt (step 0 _ (Nat.succ_pos _))
      | succ i =>
        simp only [dsSh_t, Fin.cons_succ, ucast]
        exact step (i.val + 1) (j.val + 1) hij

theorem dsSh_der (k n : ℕ) (hn : 2 ≤ n) (a : ℤ) (u : Fin k → ℤ) (F : ℤ[X])
    (h : F.derivative = (C (n : ℤ) * X - C a) * ∏ i, (X - C (u i))) :
    (dsReal F).derivative = C (n : ℝ) * ∏ i, (X - C (dsSh_t k n a u i)) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlin : C (n : ℝ) * X - C (a : ℝ) = C (n : ℝ) * (X - C ((a : ℝ) / n)) := by
    rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hnR]
  rw [dsReal, derivative_map, h, Fin.prod_univ_succ (fun i => X - C (dsSh_t k n a u i)),
    ← mul_assoc]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_prod, map_X, map_C,
    Int.coe_castRingHom, Int.cast_natCast, dsSh_t, Fin.cons_zero, Fin.cons_succ, hlin]

theorem dsSh_coeffs (k n : ℕ) (hn : 2 ≤ n) (hk : k + 1 < n) (a : ℤ) (u : Fin k → ℤ)
    (ha : ∀ p : ℕ, p.Prime → p ≤ n →
      (p ∣ n → ¬(p : ℤ) ∣ a) ∧ (¬ p ∣ n → (p : ℤ) ∣ a))
    (hu : ∀ i, (n.factorial : ℤ) ∣ u i)
    (F : ℤ[X]) (hm : F.Monic) (hd : F.natDegree = n) (h0 : F.eval 0 = 0) :
    ∃ c d : Fin (k+1) → ℤ, (∀ i, 0 < c i) ∧ (∏ i, c i) = (n : ℤ)^n ∧
      (∀ i, (d i : ℝ) = (c i : ℝ) * (dsReal F).eval (dsSh_t k n a u i)) ∧ dsLocal c d := by
  obtain ⟨v, hv, hva, hvn⟩ := dsSh_val n hn a F hm hd h0
  let c := Fin.cons (α := fun _ : Fin (k+1) => ℤ) ((n : ℤ)^n) (fun _ => 1)
  let d := Fin.cons (α := fun _ : Fin (k+1) => ℤ) v (fun i => F.eval (u i))
  refine ⟨c, d, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      simp only [c, Fin.cons_zero]
      exact pow_pos (Nat.cast_pos.mpr (by omega)) n
    | succ i => simp [c]
  · rw [Fin.prod_univ_succ]
    simp [c]
  · intro i
    cases i using Fin.cases with
    | zero => simpa only [d, c, dsSh_t, Fin.cons_zero, Int.cast_pow, Int.cast_natCast] using hv
    | succ i =>
      simp only [d, c, dsSh_t, Fin.cons_succ, Int.cast_one, one_mul, dsReal,
        Polynomial.eval_intCast_map, Int.coe_castRingHom, Int.cast_id]
  · apply dsSh_local (k+1) n hk c d
    · intro i
      cases i using Fin.cases with
      | zero => simp [c]
      | succ i => simp [c]
    intro p hp hpn i
    have hpZ := Nat.prime_iff_prime_int.mp hp
    cases i using Fin.cases with
    | zero =>
      simp only [c, d, Fin.cons_zero]
      intro hdvd
      by_cases h : p ∣ n
      · have hZ : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr h
        have hvd := (dvd_add_right (dvd_pow hZ (show n ≠ 0 by omega))).mp hdvd
        have hpow : (p : ℤ) ∣ a^n := (dvd_sub_right hvd).mp (hZ.trans hvn)
        exact (ha p hp hpn).1 h (hpZ.dvd_of_dvd_pow hpow)
      · have hvd := ((ha p hp hpn).2 h).trans hva
        have hpow := (dvd_add_left hvd).mp hdvd
        exact h (Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow hpow))
    | succ i =>
      simp only [c, d, Fin.cons_succ]
      have hpu : (p : ℤ) ∣ u i :=
        (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hpn)).trans (hu i)
      have hus : u i ∣ F.eval (u i) := by
        simpa only [h0, sub_zero] using Polynomial.sub_dvd_eval_sub (u i) 0 F
      exact fun hx => hpZ.not_dvd_one ((dvd_add_left (hpu.trans hus)).mp hx)

theorem ds_construct : dsConstruct := by
  intro n hn
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + 2 := ⟨n-2, by omega⟩
  subst n
  obtain ⟨a, ha, had, hap⟩ := dsSh_a (k+2) hn
  obtain ⟨u, hu, ht, hgap⟩ := dsSh_nodes k (k+2) hn a ha
  obtain ⟨F, hm, hd, h0, hder⟩ := dsSh_prim k a u had hu
  obtain ⟨c, d, hc, hprod, heval, hloc⟩ :=
    dsSh_coeffs k (k+2) hn (by omega) a u hap hu F hm hd h0
  exact ⟨F, dsSh_t k (k+2) a u, c, d,
    ⟨hm, hd, h0, ht, hgap, dsSh_der k (k+2) hn a u F hder⟩, ⟨hc, hprod, heval⟩, hloc⟩

open Polynomial Finset

lemma dsSg_mvt (p : ℝ[X]) {a b : ℝ} (hab : a < b) :
    ∃ x, a < x ∧ x < b ∧ p.eval b - p.eval a = p.derivative.eval x * (b - a) := by
  obtain ⟨x, hx, h⟩ := exists_hasDerivAt_eq_slope
    (fun z => p.eval z) (fun z => p.derivative.eval z) hab
    p.differentiable.continuous.continuousOn (fun z _ => p.hasDerivAt z)
  exact ⟨x, hx.1, hx.2, ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp h).symm⟩

-- A signed increase on the middle quarter dominates all values near zero.
lemma dsSg_gain {p : ℝ[X]} {a c K s : ℝ}
    (h0 : p.eval 0 = 0) (ha : 0 < a) (hc : 0 < c) (has : 16 * a ≤ c)
    (hgap : 16 * K * a = c) (hs : |s| = 1)
    (hd : ∀ x : ℝ, a < x → x < c → 0 < s * p.derivative.eval x)
    (hbd : ∀ u v : ℝ, 0 < u → u < a → c / 2 < v → v < 3 * c / 4 →
      |p.derivative.eval u| ≤ K * |p.derivative.eval v|) :
    ∀ b : ℝ, 0 < b → b ≤ a → |p.eval b| < s * p.eval c := by
  have hinc : ∀ x y : ℝ, a ≤ x → x < y → y ≤ c → s * p.eval x < s * p.eval y := by
    intro x y hx hxy hy
    obtain ⟨z, hz₁, hz₂, hz⟩ := dsSg_mvt p hxy
    apply sub_pos.mp
    rw [← mul_sub, hz, ← mul_assoc]
    exact mul_pos (hd z (hx.trans_lt hz₁) (hz₂.trans_le hy)) (sub_pos.mpr hxy)
  have hL : a < c / 2 := by linarith only [ha, has]
  have hR : 3 * c / 4 < c := by linarith only [hc]
  obtain ⟨v, hv₁, hv₂, hv⟩ := dsSg_mvt p (show c / 2 < 3 * c / 4 by linarith only [hc])
  have hpos := hd v (hL.trans hv₁) (hv₂.trans hR)
  have habs : |p.derivative.eval v| = s * p.derivative.eval v := by
    simpa only [abs_mul, hs, one_mul] using abs_of_pos hpos
  have hvpos : 0 < |p.derivative.eval v| * c := by
    rw [habs]
    exact mul_pos hpos hc
  have hm : s * p.eval (3 * c / 4) - s * p.eval (c / 2) =
      |p.derivative.eval v| * c / 4 := by
    rw [← mul_sub, hv, habs]
    ring
  have hsmall : ∀ x : ℝ, 0 < x → x ≤ a → |p.eval x| ≤ |p.derivative.eval v| * c / 16 := by
    intro x hx hxa
    obtain ⟨u, hu₁, hu₂, hu⟩ := dsSg_mvt p hx
    rw [h0, sub_zero, sub_zero] at hu
    rw [hu, abs_mul, abs_of_pos hx]
    calc
      _ ≤ |p.derivative.eval u| * a := mul_le_mul_of_nonneg_left hxa (abs_nonneg _)
      _ ≤ K * |p.derivative.eval v| * a :=
        mul_le_mul_of_nonneg_right (hbd u v hu₁ (hu₂.trans_le hxa) hv₁ hv₂) ha.le
      _ = |p.derivative.eval v| * c / 16 := by rw [← hgap]; ring
  have hlo : -|p.eval a| ≤ s * p.eval a := by
    simpa only [abs_mul, hs, one_mul] using neg_abs_le (s * p.eval a)
  intro b hb hba
  linarith only [hinc a (c / 2) le_rfl hL (by linarith only [hc]),
    hinc (3 * c / 4) c (by linarith only [ha, has]) hR le_rfl, hm, hvpos, hlo,
    hsmall a ha le_rfl, hsmall b hb hba]

-- Each factor changes by at most a factor of four between the two samples.
lemma dsSg_distance {x a c u v : ℝ}
    (_hx : 0 < x) (hside : x ≤ a ∨ c ≤ x) (has : 16 * a ≤ c)
    (hu : 0 < u) (hua : u < a) (hv : c / 2 < v) (hvc : v < 3 * c / 4) :
    |u - x| ≤ 4 * |v - x| := by
  rcases hside with h | h
  · rw [abs_of_pos (show 0 < v - x by linarith)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [abs_of_neg (show v - x < 0 by linarith)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma dsSg_prod_bound {n : ℕ} {t : Fin (n - 1) → ℝ} {p : ℝ[X]}
    (he : ∀ x : ℝ, p.derivative.eval x = (n : ℝ) * ∏ j, (x - t j))
    {u v : ℝ} (h : ∀ j, |u - t j| ≤ 4 * |v - t j|) :
    |p.derivative.eval u| ≤ 4 ^ n * |p.derivative.eval v| := by
  have hprod : (∏ j, |u - t j|) ≤ (∏ j, 4 * |v - t j|) :=
    Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => h j)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  have hpow : (4 : ℝ) ^ (n - 1) ≤ 4 ^ n :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hprod' : (∏ j, |u - t j|) ≤ 4 ^ n * ∏ j, |v - t j| :=
    hprod.trans (mul_le_mul_of_nonneg_right hpow
      (Finset.prod_nonneg (fun j _ => abs_nonneg (v - t j))))
  simp only [he, abs_mul, Finset.abs_prod]
  rw [mul_left_comm (4 ^ n : ℝ) |(n : ℝ)|]
  exact mul_le_mul_of_nonneg_left hprod' (abs_nonneg _)

lemma dsSg_prod_sign {m : ℕ} (t : Fin m → ℝ) (i : Fin m) {x : ℝ}
    (hl : ∀ j, j < i → t j < x) (hr : ∀ j, i ≤ j → x < t j) :
    0 < (-1 : ℝ) ^ (m - i.val) * ∏ j, (x - t j) := by
  have hsg : (∏ j : Fin m, if j ∈ Finset.Ici i then (-1 : ℝ) else 1) =
      (-1 : ℝ) ^ (m - i.val) := by
    simpa only [Finset.prod_const, Fin.card_Ici] using
      (Fintype.prod_ite_mem (Finset.Ici i) (fun _ => (-1 : ℝ)))
  rw [← hsg, ← Finset.prod_mul_distrib]
  apply Finset.prod_pos
  intro j _
  by_cases hj : i ≤ j
  · rw [ite_eq_left (Finset.mem_Ici.mpr hj), neg_one_mul]
    exact neg_pos.mpr (sub_neg.mpr (hr j hj))
  · rw [ite_eq_right (fun h => hj (Finset.mem_Ici.mp h)), one_mul]
    exact sub_pos.mpr (hl j (lt_of_not_ge hj))

theorem ds_signs : dsSignsBound := by
  intro n F t hn hshape
  obtain ⟨_, _, hF, ht, hsep, hd⟩ := hshape
  have h0 : (dsReal F).eval 0 = 0 := by
    simpa only [dsReal, hF, map_zero] using
      (Polynomial.eval_map_apply (p := F) (Int.castRingHom ℝ) (0 : ℤ))
  have he : ∀ x : ℝ, (dsReal F).derivative.eval x = (n : ℝ) * ∏ j, (x - t j) := by
    intro x
    simp only [hd, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
  have hK : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have hden : (0 : ℝ) < 16 * 4 ^ n := by linarith only [hK]
  have hmono : StrictMono t := by
    intro i j hij
    have hmul : t i ≤ 16 * 4 ^ n * t i :=
      le_mul_of_one_le_left (ht i).le (by linarith only [hK])
    exact hmul.trans_lt (hsep i j hij)
  have hstep (i : Fin (n - 1)) :
      ∀ b : ℝ, 0 < b → b ≤ t i / (16 * 4 ^ n) →
      |(dsReal F).eval b| < (-1 : ℝ) ^ (n - 1 - i.val) * (dsReal F).eval (t i) := by
    let a := t i / (16 * 4 ^ n)
    have ha : 0 < a := div_pos (ht i) hden
    have hgap : 16 * 4 ^ n * a = t i := mul_div_cancel₀ _ hden.ne'
    have has : 16 * a ≤ t i := by
      rw [← hgap, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ha.le hK) (by norm_num)
    have left (j : Fin (n - 1)) (hj : j < i) : t j < a := by
      apply (lt_div_iff₀ hden).mpr
      rw [mul_comm]
      exact hsep j i hj
    refine dsSg_gain h0 ha (ht i) has hgap (by simp [abs_pow]) ?_ ?_
    · intro x hx hxi
      rw [he, mul_left_comm]
      have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      exact mul_pos hn' (dsSg_prod_sign t i (fun j hj => (left j hj).trans hx)
        (fun j hj => hxi.trans_le (hmono.monotone hj)))
    · intro u v hu hua hv hvc
      apply dsSg_prod_bound he
      intro j
      refine dsSg_distance (ht j) ?_ has hu hua hv hvc
      rcases lt_or_ge j i with h | h
      · exact Or.inl (left j h).le
      · exact Or.inr (hmono.monotone h)
  refine ⟨hmono, ?_, ?_⟩
  · intro j i hj
    have hb : t j ≤ t i / (16 * 4 ^ n) := by
      apply (le_div_iff₀ hden).mpr
      rw [mul_comm]
      exact (hsep j i hj).le
    have hs := hstep i (t j) (ht j) hb
    apply hs.trans_le
    simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
      le_abs_self ((-1 : ℝ) ^ (n - 1 - i.val) * (dsReal F).eval (t i))
  · intro i
    exact (abs_nonneg _).trans_lt (hstep i _ (div_pos (ht i) hden) le_rfl)

open Polynomial Finset Filter

theorem dsWe_edges (n : ℕ) (P : ℝ[X]) (hP : P.Monic) (hd : P.natDegree = n)
    (t : Fin (n-1) → ℝ) :
    ∃ a b : ℝ, a < b ∧ (∀ i, a < t i) ∧ (∀ i, t i < b) ∧
      (∀ z : ℝ, P.eval z = 0 → a < z ∧ z < b) ∧
      0 < (-1 : ℝ)^n * P.eval a ∧ 0 < P.eval b := by
  have hleft : ∀ᶠ z : ℝ in atBot, 0 < (-1 : ℝ)^n * P.eval z := by
    have he := (Asymptotics.IsEquivalent.refl (u := fun _ : ℝ => (-1 : ℝ)^n)
      (l := atBot)).mul P.isEquivalent_atBot_lead
    apply he.eventually_pos
    refine (eventually_lt_atBot (0 : ℝ)).mono ?_
    intro z hz
    change 0 < (-1 : ℝ)^n * (P.leadingCoeff * z ^ P.natDegree)
    rw [hP.leadingCoeff, hd, one_mul, ← mul_pow, neg_one_mul]
    exact pow_pos (neg_pos.mpr hz) _
  have hright : ∀ᶠ z : ℝ in atTop, 0 < P.eval z := by
    apply P.isEquivalent_atTop_lead.eventually_pos
    refine (eventually_gt_atTop (0 : ℝ)).mono ?_
    intro z hz
    change 0 < P.leadingCoeff * z ^ P.natDegree
    rw [hP.leadingCoeff, one_mul]
    exact pow_pos hz _
  have hlo : ∀ᶠ z : ℝ in atBot, ∀ i, z < t i :=
    Filter.eventually_all.mpr fun i => eventually_lt_atBot (t i)
  obtain ⟨a, ha⟩ := eventually_atBot.mp (hleft.and hlo)
  have hhi : ∀ᶠ z : ℝ in atTop, ∀ i, t i < z :=
    Filter.eventually_all.mpr fun i => eventually_gt_atTop (t i)
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hright.and ((eventually_gt_atTop a).and hhi))
  refine ⟨a, b, (hb b le_rfl).2.1, (ha a le_rfl).2, (hb b le_rfl).2.2, ?_,
    (ha a le_rfl).1, (hb b le_rfl).1⟩
  intro z hz
  constructor
  · apply lt_of_not_ge
    intro hza
    have hp := (ha z hza).1
    rw [hz, mul_zero] at hp
    exact lt_irrefl _ hp
  · exact lt_of_not_ge fun hbz => (hb z hbz).1.ne' hz

theorem dsWe_endpoints (n : ℕ) (F : ℤ[X]) (t : Fin (n-1) → ℝ) (hn : 2 ≤ n)
    (h : dsShape n F t) (ht : StrictMono t) (B : ℝ) :
    let P := dsReal F + C B
    P ≠ 0 ∧ ∃ x : ℕ → ℝ,
      (∀ i j : ℕ, i < j → j ≤ n → x i < x j) ∧
      (∀ z : ℝ, P.eval z = 0 → x 0 < z ∧ z < x n) ∧
      (∀ i : ℕ, i < n → ∀ z : ℝ, x i < z → z < x (i+1) → P.derivative.eval z ≠ 0) ∧
      (∀ i : Fin (n-1), x (i.val+1) = t i) ∧
      0 < (-1 : ℝ)^n * P.eval (x 0) ∧ 0 < P.eval (x n) := by
  intro P
  have hdeg : (dsReal F).natDegree = n :=
    (h.1.natDegree_map (Int.castRingHom ℝ)).trans h.2.1
  have hpos : 0 < (dsReal F).degree := by
    rw [← natDegree_pos_iff_degree_pos, hdeg]
    omega
  have hf : (dsReal F).Monic := h.1.map (Int.castRingHom ℝ)
  have hp : P.Monic := hf.add_of_left (degree_C_le.trans_lt hpos)
  have hpd : P.natDegree = n := natDegree_add_C.trans hdeg
  obtain ⟨a, b, hab, ha, hb, hr, hal, hbr⟩ := dsWe_edges n P hp hpd t
  let x : ℕ → ℝ := fun i =>
    if i = 0 then a else if hi : i < n then t ⟨i - 1, by omega⟩ else b
  have hx0 : x 0 = a := by simp [x]
  have hxn : x n = b := by simp [x, show n ≠ 0 by omega]
  have hxt : ∀ i : Fin (n-1), x (i.val+1) = t i := by
    intro i
    simp [x, show i.val + 1 < n by omega]
  have hx : ∀ i j : ℕ, i < j → j ≤ n → x i < x j := by
    intro i j hij hj
    by_cases hi0 : i = 0
    · rw [hi0, hx0]
      by_cases hjn : j = n
      · rwa [hjn, hxn]
      · simp only [x, ite_eq_right (show j ≠ 0 by omega), dite_eq_left (show j < n by omega)]
        exact ha _
    · have hin : i < n := hij.trans_le hj
      by_cases hjn : j = n
      · rw [hjn, hxn]
        simp only [x, ite_eq_right hi0, dite_eq_left hin]
        exact hb _
      · simp only [x, ite_eq_right hi0, ite_eq_right (show j ≠ 0 by omega), dite_eq_left hin,
          dite_eq_left (show j < n by omega)]
        apply ht
        change i - 1 < j - 1
        omega
  refine ⟨hp.ne_zero, x, hx, ?_, ?_, hxt, ?_, ?_⟩
  · rw [hx0, hxn]
    exact hr
  · intro i hi z hl hu
    have hle : ∀ j k : ℕ, j ≤ k → k ≤ n → x j ≤ x k := by
      intro j k hjk hk
      rcases hjk.eq_or_lt with he | hlt
      · exact (congrArg x he).le
      · exact (hx j k hlt hk).le
    have hder : P.derivative = C (n : ℝ) * ∏ j, (X - C (t j)) := by
      rw [show P = dsReal F + C B from rfl, derivative_add, derivative_C, add_zero]
      exact h.2.2.2.2.2
    rw [hder, eval_mul, eval_C, eval_prod]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine mul_ne_zero hn0 (Finset.prod_ne_zero_iff.mpr ?_)
    intro j _
    rw [eval_sub, eval_X, eval_C, ← hxt j]
    apply sub_ne_zero.mpr
    by_cases hj : j.val + 1 ≤ i
    · exact ((hle _ _ hj hi.le).trans_lt hl).ne'
    · exact (hu.trans_le (hle (i+1) (j.val+1) (by omega) (by omega))).ne
  · rwa [hx0]
  · rwa [hxn]

open Polynomial Finset

theorem dsWi_inj (P : ℝ[X]) {a b : ℝ}
    (hd : ∀ z : ℝ, a < z → z < b → P.derivative.eval z ≠ 0) :
    Set.InjOn (fun z => P.eval z) (Set.Icc a b) := by
  have hne : ∀ u v : ℝ, a ≤ u → v ≤ b → u < v → P.eval u ≠ P.eval v := by
    intro u v hu hv huv heq
    obtain ⟨z, hz, hz0⟩ := exists_hasDerivAt_eq_zero
      (f' := fun y => P.derivative.eval y) huv P.continuousOn heq (fun y _ => P.hasDerivAt y)
    exact hd z (hu.trans_lt hz.1) (hz.2.trans_le hv) hz0
  intro u hu v hv heq
  rcases lt_trichotomy u v with h | h | h
  · exact (hne u v hu.1 hv.2 h heq).elim
  · exact h
  · exact (hne v u hv.1 hu.2 h heq.symm).elim

theorem dsWi_flip (P : ℝ[X]) {a b z : ℝ}
    (hinj : Set.InjOn (fun y => P.eval y) (Set.Icc a b))
    (hz : z ∈ Set.Ioo a b) (hz0 : P.eval z = 0) :
    P.eval a * P.eval b < 0 := by
  have hab := (hz.1.trans hz.2).le
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hc : z ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hz
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hab P.continuousOn hinj with h | h
  · exact mul_neg_of_neg_of_pos ((h ha hc hz.1).trans_eq hz0)
      (hz0.symm.trans_lt (h hc hb hz.2))
  · exact mul_neg_of_pos_of_neg (hz0.symm.trans_lt (h ha hc hz.1))
      ((h hc hb hz.2).trans_eq hz0)

theorem dsWi_segment (n : ℕ) (x : ℕ → ℝ) (z : ℝ)
    (h0 : x 0 < z) (hn : z < x n) (hne : ∀ i : ℕ, i ≤ n → x i ≠ z) :
    ∃ i : ℕ, i < n ∧ z ∈ Set.Ioo (x i) (x (i+1)) := by
  induction n with
  | zero => exact (h0.not_gt hn).elim
  | succ k ih =>
    rcases lt_or_gt_of_ne (hne k (Nat.le_succ k)) with h | h
    · exact ⟨k, Nat.lt_succ_self k, h, hn⟩
    · obtain ⟨i, hi, hi'⟩ := ih h (fun j hj => hne j (hj.trans (Nat.le_succ k)))
      exact ⟨i, hi.trans (Nat.lt_succ_self k), hi'⟩

theorem dsWi_count (P : ℝ[X]) (hP : P ≠ 0) (n : ℕ) (x : ℕ → ℝ)
    (hx : ∀ i j : ℕ, i < j → j ≤ n → x i < x j)
    (he : ∀ z : ℝ, P.eval z = 0 → x 0 < z ∧ z < x n)
    (hnz : ∀ i : ℕ, i ≤ n → P.eval (x i) ≠ 0)
    (hd : ∀ i : ℕ, i < n → ∀ z : ℝ, x i < z → z < x (i+1) → P.derivative.eval z ≠ 0) :
    P.roots.toFinset.card = ((range n).filter fun i => P.eval (x i) * P.eval (x (i+1)) < 0).card := by
  let S := (range n).filter fun i => P.eval (x i) * P.eval (x (i+1)) < 0
  have hindex : ∀ i ∈ S, i < n := fun i hi => mem_range.mp (mem_filter.mp hi).1
  have hex : ∀ i ∈ S, ∃ z : ℝ, z ∈ Set.Ioo (x i) (x (i+1)) ∧ P.eval z = 0 := by
    intro i hi
    have hle := (hx i (i+1) (Nat.lt_succ_self i) (hindex i hi)).le
    rcases mul_neg_iff.mp (mem_filter.mp hi).2 with h | h
    · exact intermediate_value_Ioo' hle P.continuousOn ⟨h.2, h.1⟩
    · exact intermediate_value_Ioo hle P.continuousOn ⟨h.1, h.2⟩
  let f : ∀ i ∈ S, ℝ := fun i hi => (hex i hi).choose
  have hf : ∀ i (hi : i ∈ S), f i hi ∈ Set.Ioo (x i) (x (i+1)) ∧ P.eval (f i hi) = 0 :=
    fun i hi => (hex i hi).choose_spec
  have hmono : ∀ i (hi : i ∈ S) j (hj : j ∈ S), i < j → f i hi < f j hj := by
    intro i hi j hj hij
    have hle : x (i+1) ≤ x j := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hij) with h | h
      · exact (hx (i+1) j h (hindex j hj).le).le
      · exact le_of_eq (congrArg x h)
    exact (hf i hi).1.2.trans (hle.trans_lt (hf j hj).1.1)
  symm
  refine Finset.card_bij f ?_ ?_ ?_
  · intro i hi
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact (hf i hi).2
  · intro i hi j hj heq
    rcases lt_trichotomy i j with h | h | h
    · exact ((hmono i hi j hj h).ne heq).elim
    · exact h
    · exact ((hmono j hj i hi h).ne heq.symm).elim
  · intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def] at hz
    obtain ⟨h0, hn⟩ := he z hz
    obtain ⟨i, hi, hiz⟩ := dsWi_segment n x z h0 hn
      (fun j hj heq => hnz j hj ((congrArg (fun y => P.eval y) heq).trans hz))
    have hinj := dsWi_inj P (hd i hi)
    have hiS : i ∈ S := mem_filter.mpr ⟨mem_range.mpr hi, dsWi_flip P hinj hiz hz⟩
    exact ⟨i, hiS, hinj (Set.Ioo_subset_Icc_self (hf i hiS).1)
      (Set.Ioo_subset_Icc_self hiz) ((hf i hiS).2.trans hz.symm)⟩

open Polynomial Finset

theorem dsW_sign {m : ℕ} {u : ℝ} (hu : 0 < (-1 : ℝ)^m * u) :
    u ≠ 0 ∧ (u < 0 ↔ m % 2 = 1) := by
  rw [neg_one_pow_eq_ite] at hu
  by_cases he : Even m
  · rw [ite_eq_left he, one_mul] at hu
    rw [Nat.even_iff] at he
    exact ⟨hu.ne', iff_of_false (not_lt.mpr hu.le) (by omega)⟩
  · rw [ite_eq_right he, neg_one_mul, neg_pos] at hu
    rw [Nat.even_iff] at he
    exact ⟨hu.ne, iff_of_true hu (by omega)⟩

theorem dsW_split {m : ℕ} (hm : 0 < m) (A : Fin m → ℝ)
    (hA : ∀ i, 0 < A i) (hmono : StrictMono A) (k : ℕ) :
    ∃ L U : ℝ, 0 < L ∧ L < U ∧
      (∀ i : Fin m, i.val < k → A i ≤ L) ∧ (∀ i : Fin m, k ≤ i.val → U ≤ A i) := by
  by_cases hk : k < m
  · let b : Fin m := ⟨k, hk⟩
    have hU : ∀ i : Fin m, k ≤ i.val → A b ≤ A i :=
      fun _ hi => hmono.monotone hi
    by_cases h0 : k = 0
    · exact ⟨A b / 2, A b, half_pos (hA b), half_lt_self (hA b), by
        intro i hi
        omega, hU⟩
    · let a : Fin m := ⟨k-1, by omega⟩
      have hab : a < b := by
        change k - 1 < k
        omega
      refine ⟨A a, A b, hA a, hmono hab, ?_, hU⟩
      intro i hi
      apply hmono.monotone
      change i.val ≤ k - 1
      omega
  · let a : Fin m := ⟨m-1, by omega⟩
    refine ⟨A a, A a + 1, hA a, by linarith, ?_, ?_⟩
    · intro i _
      apply hmono.monotone
      change i.val ≤ m - 1
      omega
    · intro i hi
      omega

theorem dsW_shift {n k j : ℕ} {u B : ℝ} (hB : 0 < B)
    (hu : 0 < (-1 : ℝ)^(n-(j+1)) * u)
    (hl : j < k → |u| < B) (hr : k ≤ j → B < |u|) :
    u + B ≠ 0 ∧
    (u + B < 0 ↔ (j + 1 = 0 ∨ k < j + 1) ∧ (n - (j+1)) % 2 = 1) := by
  by_cases hj : j < k
  · have hpos : 0 < u + B := by linarith [(abs_lt.mp (hl hj)).1]
    exact ⟨hpos.ne', iff_of_false (not_lt.mpr hpos.le) (by omega)⟩
  · obtain ⟨hne, hneg⟩ := dsW_sign hu
    have hb := hr (by omega)
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_of_neg h] at hb
      have hu' : u + B < 0 := by linarith
      exact ⟨hu'.ne, iff_of_true hu' ⟨Or.inr (by omega), hneg.mp h⟩⟩
    · have hp := add_pos h hB
      exact ⟨hp.ne', iff_of_false (not_lt.mpr hp.le)
        (fun hc => (not_lt.mpr h.le) (hneg.mpr hc.2))⟩

theorem dsW_cross {n k : ℕ} (hk : k % 2 = n % 2) (v : ℕ → ℝ)
    (h : ∀ i : ℕ, i ≤ n → v i ≠ 0 ∧ (v i < 0 ↔ (i = 0 ∨ k < i) ∧ (n-i) % 2 = 1))
    (i : ℕ) (hi : i < n) :
    v i * v (i+1) < 0 ↔ k ≤ i ∨ (i = 0 ∧ n % 2 = 1) := by
  have hp (j : ℕ) (hj : j ≤ n) : 0 < v j ↔ ¬ ((j = 0 ∨ k < j) ∧ (n-j) % 2 = 1) := by
    rw [← (h j hj).2, not_lt]
    exact ⟨fun hh => hh.le, fun hh => lt_of_le_of_ne hh (h j hj).1.symm⟩
  rw [mul_neg_iff, hp i hi.le, hp (i+1) hi, (h i hi.le).2, (h (i+1) hi).2]
  omega

theorem dsW_changes {n r s : ℕ} (hrs : r + 2*s = n)
    (k : ℕ) (hk : k = 2*s + n % 2) (v : ℕ → ℝ)
    (h : ∀ i : ℕ, i ≤ n → v i ≠ 0 ∧ (v i < 0 ↔ (i = 0 ∨ k < i) ∧ (n-i) % 2 = 1)) :
    ((range n).filter fun i => v i * v (i+1) < 0).card = r := by
  have hc := dsW_cross (n := n) (k := k) (by omega) v h
  by_cases hn : n % 2 = 1
  · have heq : ((range n).filter fun i => v i * v (i+1) < 0) = insert 0 (Ico k n) := by
      ext i
      rw [mem_filter, mem_range, mem_insert, mem_Ico]
      by_cases hi : i < n
      · rw [hc i hi]
        omega
      · omega
    have h0 : 0 ∉ Ico k n := by
      rw [mem_Ico]
      omega
    rw [heq, card_insert_of_notMem h0, Nat.card_Ico]
    omega
  · have heq : ((range n).filter fun i => v i * v (i+1) < 0) = Ico k n := by
      ext i
      rw [mem_filter, mem_range, mem_Ico]
      by_cases hi : i < n
      · rw [hc i hi]
        omega
      · omega
    rw [heq, Nat.card_Ico]
    omega

theorem ds_window : dsRootWindow := by
  intro n F t hn h hsg r s hrs
  let k := 2*s + n % 2
  let A : Fin (n-1) → ℝ := fun i => |(dsReal F).eval (t i)|
  have hA (i : Fin (n-1)) : 0 < A i := abs_pos.mpr (dsW_sign (hsg.2.2 i)).1
  obtain ⟨L, U, hl, hlu, hleft, hright⟩ :=
    dsW_split (m := n-1) (by omega) A hA hsg.2.1 k
  refine ⟨L, U, hl, hlu, ?_⟩
  intro B hL hU
  let P := dsReal F + C B
  obtain ⟨hP, x, hx, he, hd, ht, h0, hn'⟩ := dsWe_endpoints n F t hn h hsg.1 B
  let v := fun i : ℕ => P.eval (x i)
  have hv (i : ℕ) (hi : i ≤ n) :
      v i ≠ 0 ∧ (v i < 0 ↔ (i = 0 ∨ k < i) ∧ (n-i) % 2 = 1) := by
    by_cases hin : i = n
    · subst i
      exact ⟨hn'.ne', iff_of_false (not_lt.mpr hn'.le) (by omega)⟩
    cases i with
    | zero => simpa [v, P] using dsW_sign h0
    | succ j =>
      let a : Fin (n-1) := ⟨j, by omega⟩
      have ha : x (j+1) = t a := ht a
      change P.eval (x (j+1)) ≠ 0 ∧
        (P.eval (x (j+1)) < 0 ↔ (j+1 = 0 ∨ k < j+1) ∧ (n-(j+1)) % 2 = 1)
      rw [ha, show P = dsReal F + C B from rfl, eval_add, eval_C]
      apply dsW_shift (hl.trans hL)
      · rw [show n - (j+1) = n-1-a.val by change n - (j+1) = n-1-j; omega]
        exact hsg.2.2 a
      · exact fun hj => lt_of_le_of_lt (hleft a hj) hL
      · exact fun hj => lt_of_lt_of_le hU (hright a hj)
  rw [dsWi_count P hP n x hx he (fun i hi => (hv i hi).1) hd]
  exact dsW_changes hrs k rfl v hv

open Polynomial Finset

theorem dsSc_poly (F : ℤ[X]) (q b : ℕ) (hF : F.Monic) :
    dsReal (dsPoly F q b) = (dsReal F).scaleRoots (q : ℝ) + C (b : ℝ) := by
  have hl : Int.castRingHom ℝ F.leadingCoeff ≠ 0 := by simp [hF.leadingCoeff]
  simp [dsReal, dsPoly, Polynomial.map_add, Polynomial.map_scaleRoots _ _ _ hl]

theorem dsSc_eval (n : ℕ) (F : ℤ[X]) (q b : ℕ) (hF : F.Monic)
    (hd : F.natDegree = n) (x : ℝ) :
    (dsReal (dsPoly F q b)).eval ((q : ℝ) * x) =
      (q : ℝ)^n * (dsReal F).eval x + (b : ℝ) := by
  rw [dsSc_poly _ _ _ hF, eval_add, eval_C, scaleRoots_eval_mul]
  rw [show (dsReal F).natDegree = n from (hF.natDegree_map _).trans hd]

theorem ds_scale : dsRealScale := by
  classical
  intro n F q b hn hF hd hq
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hqn : (q : ℝ)^n ≠ 0 := pow_ne_zero _ hq0
  have hdeg : (dsReal F).natDegree = n := (hF.natDegree_map _).trans hd
  have hbase : dsReal F + C ((b : ℝ) / (q : ℝ)^n) ≠ 0 := by
    intro he
    have hh := congrArg Polynomial.natDegree he
    rw [natDegree_add_C, hdeg, natDegree_zero] at hh
    omega
  have hscaled : dsReal (dsPoly F q b) ≠ 0 := by
    intro he
    have hh := congrArg Polynomial.natDegree he
    rw [dsSc_poly _ _ _ hF, natDegree_add_C, natDegree_scaleRoots, hdeg, natDegree_zero] at hh
    omega
  symm
  apply Finset.card_bijective (fun x : ℝ => (q : ℝ) * x)
    (IsUnit.isUnit_iff_mulLeft_bijective.mp (isUnit_iff_ne_zero.mpr hq0))
  intro x
  simp only [Multiset.mem_toFinset, mem_roots hbase, mem_roots hscaled, IsRoot.def,
    eval_add, eval_C, dsSc_eval n F q b hF hd]
  have he :
      (q : ℝ)^n * (dsReal F).eval x + (b : ℝ) =
      (q : ℝ)^n * ((dsReal F).eval x + (b : ℝ) / (q : ℝ)^n) := by
    field_simp [hqn]
  rw [he, mul_eq_zero]
  simp [hqn]

open Polynomial Finset

lemma dsDisc_derivative_scale (P : ℝ[X]) (a : ℝ) :
    (P.scaleRoots a).derivative = P.derivative.scaleRoots a := by
  ext i
  rw [coeff_derivative, coeff_scaleRoots, coeff_scaleRoots, coeff_derivative,
    natDegree_derivative, Nat.sub_sub, Nat.add_comm 1 i]
  exact mul_right_comm _ _ _

lemma dsDisc_scale_factors {m : ℕ} (t : Fin m → ℝ) (a : ℝ) (s : Finset (Fin m)) :
    (∏ i ∈ s, (X - C (t i))).scaleRoots a = ∏ i ∈ s, (X - C (a * t i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, mul_scaleRoots_of_noZeroDivisors,
      X_sub_C_scaleRoots, ih, mul_comm (t i) a]

theorem dsDisc_critical {n : ℕ} {F : ℤ[X]} {t : Fin (n - 1) → ℝ}
    (h : dsShape n F t) (q b : ℕ) :
    (dsReal (dsPoly F q b)).derivative = C (n : ℝ) * ∏ i, (X - C ((q : ℝ) * t i)) := by
  obtain ⟨hF, _, _, _, _, hd⟩ := h
  have hne : Int.castRingHom ℝ F.leadingCoeff ≠ 0 := by
    rw [hF.leadingCoeff, map_one]
    exact one_ne_zero
  rw [dsReal, dsPoly, Polynomial.map_add, map_C, derivative_add, derivative_C,
    add_zero, map_scaleRoots F _ _ hne, map_natCast, dsDisc_derivative_scale]
  change (dsReal F).derivative.scaleRoots (q : ℝ) = _
  rw [hd, mul_scaleRoots_of_noZeroDivisors, scaleRoots_C, dsDisc_scale_factors]

open Polynomial Finset

lemma dsDisc_bridge {n : ℕ} {P : ℤ[X]} (hP : P.Monic) (hdeg : P.natDegree = n)
    (hn : 0 < n) :
    |(P.discr : ℝ)| = |resultant (dsReal P).derivative (dsReal P) (n - 1) n| := by
  have hpos : 0 < P.degree := natDegree_pos_iff_degree_pos.mp (hdeg.symm ▸ hn)
  have e := resultant_deriv hpos
  rw [hdeg, hP.leadingCoeff, mul_one] at e
  unfold dsReal
  rw [resultant_comm, abs_mul, abs_neg_one_pow, one_mul,
    derivative_map, resultant_map_map, e]
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    abs_mul, abs_neg_one_pow, one_mul]

lemma dsDisc_resultant {m n : ℕ} (Q : ℝ[X]) (z : Fin m → ℝ) (hdeg : Q.natDegree ≤ n) :
    resultant (C (n : ℝ) * ∏ i, (X - C (z i))) Q m n =
      (n : ℝ)^n * ∏ i, Q.eval (z i) := by
  have e := resultant_prod_left univ (fun i => X - C (z i)) Q n (by simp) hdeg
  simp only [natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin,
    natDegree_X_sub_C] at e
  rw [resultant_C_mul_left, e]
  refine congrArg ((n : ℝ)^n * ·) (Finset.prod_congr rfl ?_)
  intro i _
  exact resultant_X_sub_C_left Q n (z i) hdeg

lemma dsDisc_eval {n : ℕ} {F : ℤ[X]} (hF : F.Monic) (hdeg : F.natDegree = n)
    (q b : ℕ) (x : ℝ) :
    (dsReal (dsPoly F q b)).eval ((q : ℝ) * x) =
      (q : ℝ)^n * (dsReal F).eval x + (b : ℝ) := by
  have hne : Int.castRingHom ℝ F.leadingCoeff ≠ 0 := by
    rw [hF.leadingCoeff, map_one]
    exact one_ne_zero
  unfold dsReal dsPoly
  rw [Polynomial.map_add, map_C, map_scaleRoots F _ _ hne,
    map_natCast, map_natCast, eval_add, eval_C, scaleRoots_eval_mul, hF.natDegree_map, hdeg]

lemma dsDisc_values {n : ℕ} {F : ℤ[X]} {t : Fin (n - 1) → ℝ}
    {c d : Fin (n - 1) → ℤ} (h : dsShape n F t) (hv : dsValues n F t c d) (q b : ℕ) :
    (n : ℝ)^n * (∏ i, (dsReal (dsPoly F q b)).eval ((q : ℝ) * t i)) =
      (dsValue c d (q^n) b : ℝ) := by
  have hc : (∏ i, (c i : ℝ)) = (n : ℝ)^n := by
    rw [← Int.cast_prod, hv.2.1, Int.cast_pow, Int.cast_natCast]
  rw [← hc, ← Finset.prod_mul_distrib, dsValue, Int.cast_prod]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [dsDisc_eval h.1 h.2.1, Int.cast_add, Int.cast_mul, Int.cast_mul,
    Int.cast_natCast, Int.cast_natCast, Nat.cast_pow, hv.2.2 i]
  ring

theorem ds_disc : dsDisc := by
  intro n F t c d hn h hv q b _
  have hn' : 0 < n := lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hn
  have hdeg : (dsPoly F q b).natDegree = n := by
    rw [dsPoly, natDegree_add_C, natDegree_scaleRoots, h.2.1]
  have hP : (dsPoly F q b).Monic := by
    unfold dsPoly
    apply ((monic_scaleRoots_iff (q : ℤ)).mpr h.1).add_of_left
    refine degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp ?_)
    rwa [natDegree_scaleRoots, h.2.1]
  have hR : (dsReal (dsPoly F q b)).natDegree ≤ n := by
    unfold dsReal
    rw [hP.natDegree_map]
    exact hdeg.le
  apply abs_eq_abs.mp
  apply (Int.cast_injective (α := ℝ))
  rw [Int.cast_abs, Int.cast_abs, dsDisc_bridge hP hdeg hn', dsDisc_critical h q b,
    dsDisc_resultant _ (fun i => (q : ℝ) * t i) hR, dsDisc_values h hv q b]

open Polynomial

-- Raising the norm identity to the power (ℓ - 1) / n determines the factor degree.
lemma dsIrr_degree {n ℓ d : ℕ} [Fact ℓ.Prime] (hn : 0 < n) (hd : n ∣ ℓ - 1)
    {a x : ZMod ℓ} (ha : a ≠ 0) (hord : orderOf a = ℓ - 1)
    (hx : x ^ n = a ^ d) : n ∣ d := by
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by
    have hp : 0 < ℓ - 1 := Nat.sub_pos_of_lt (Fact.out : ℓ.Prime).one_lt
    rw [hk] at hp
    exact right_ne_zero_of_mul hp.ne'
  have hx0 : x ≠ 0 := by
    intro hz
    rw [hz, zero_pow hn.ne'] at hx
    exact pow_ne_zero d ha hx.symm
  have hpow : a ^ (d * k) = 1 := by
    rw [pow_mul, ← hx, ← pow_mul, ← hk]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have hdvd := orderOf_dvd_of_pow_eq_one hpow
  rw [hord, hk] at hdvd
  exact (mul_dvd_mul_iff_right hk0).mp hdvd

lemma dsIrr_binomial {n ℓ : ℕ} [Fact ℓ.Prime] (hn : 0 < n) (hd : n ∣ ℓ - 1)
    {a : ZMod ℓ} (ha : a ≠ 0) (hord : orderOf a = ℓ - 1) :
    Irreducible (X ^ n - C a) := by
  have h0 := X_pow_sub_C_ne_zero hn a
  have hu : ¬ IsUnit (X ^ n - C a) := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_X_pow_sub_C hn, Nat.cast_eq_zero]
    exact hn.ne'
  obtain ⟨f, hf, hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hu h0
  have hroot := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hdiv (AdjoinRoot.eval₂_root f)
  rw [eval₂_sub, eval₂_pow, eval₂_C, eval₂_X, sub_eq_zero] at hroot
  have hnorm : Algebra.norm (ZMod ℓ) (AdjoinRoot.root f) ^ n = a ^ f.natDegree := by
    rw [← map_pow, hroot, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
      (AdjoinRoot.powerBasis hf.ne_zero).finrank, AdjoinRoot.powerBasis_dim hf.ne_zero]
  have hlow := Nat.le_of_dvd (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hf))
    (dsIrr_degree hn hd ha hord hnorm)
  apply (associated_of_dvd_of_natDegree_le hdiv h0 ?_).irreducible hf
  rwa [natDegree_X_pow_sub_C]

lemma dsIrr_lift {n ℓ q b : ℕ} [Fact ℓ.Prime] {F : ℤ[X]}
    (hn : 0 < n) (hm : F.Monic) (hf : F.natDegree = n) (hq : ℓ ∣ q)
    {a : ZMod ℓ} (hb : (b : ZMod ℓ) = -a) (hirr : Irreducible (X ^ n - C a)) :
    Irreducible (dsPoly F q b) := by
  let φ := Int.castRingHom (ZMod ℓ)
  have hmon : (dsPoly F q b).Monic := by
    refine ((monic_scaleRoots_iff (q : ℤ)).mpr hm).add_of_left (degree_C_le.trans_lt ?_)
    rw [degree_scaleRoots, ← natDegree_pos_iff_degree_pos, hf]
    exact hn
  have hφ : φ F.leadingCoeff ≠ 0 := by rw [hm.leadingCoeff, map_one]; exact one_ne_zero
  have hq0 : φ (q : ℤ) = 0 := by
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff q ℓ).mpr hq
  apply hmon.irreducible_of_irreducible_map φ
  rw [dsPoly, Polynomial.map_add, map_scaleRoots F _ φ hφ, hq0, scaleRoots_zero,
    (hm.map φ).leadingCoeff, one_smul, hm.natDegree_map, hf, map_C, map_natCast, hb,
    map_neg, ← sub_eq_add_neg]
  exact hirr

theorem ds_irr : dsIrr := by
  intro n hn
  have hn0 : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) hn
  obtain ⟨ℓ, hp, hlt, hmod⟩ := Nat.exists_prime_gt_modEq_one n hn0.ne'
  let : Fact ℓ.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
  have hord : orderOf (g : ZMod ℓ) = ℓ - 1 := by
    calc
      _ = orderOf g := orderOf_injective (Units.coeHom _) Units.val_injective g
      _ = ℓ - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hd : n ∣ ℓ - 1 := (Nat.modEq_iff_dvd' hp.pos).mp hmod.symm
  have hirr := dsIrr_binomial hn0 hd g.ne_zero hord
  refine ⟨ℓ, (-(g : ZMod ℓ)).val, hlt, hp, ?_, ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
    exact neg_ne_zero.mpr g.ne_zero
  · intro F q b hm hf hq hb
    refine dsIrr_lift hn0 hm hf hq ?_ hirr
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hb).trans (ZMod.natCast_zmod_val _)

open Finset

theorem dsSvBound (J M A p : ℕ) (c d : ℤ) (hp : p.Prime) (hpM : ¬ p ∣ M)
    (hpc : ¬ (p : ℤ) ∣ c) :
    (((Finset.range J).filter (fun j => (p : ℤ)^2 ∣ c * ((A + M*j : ℕ) : ℤ) + d)).card : ℝ)
      ≤ (J : ℝ) / (p : ℝ)^2 + 1 := by
  let B := (Finset.range J).filter (fun j => (p : ℤ)^2 ∣ c * ((A + M*j : ℕ) : ℤ) + d)
  -- Each block of p² consecutive indices contains at most one bad index.
  have hcard : B.card ≤ (Finset.range (J / p^2 + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun j : ℕ => j / p^2) ?_ ?_
    · intro j hj
      have hjJ : j < J := mem_range.mp (mem_filter.mp (show j ∈ B from hj)).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hjJ.le))
    · intro x hx y hy hxy
      have hx' := (mem_filter.mp (show x ∈ B from hx)).2
      have hy' := (mem_filter.mp (show y ∈ B from hy)).2
      have hsub := dvd_sub hy' hx'
      simp only [Int.natCast_add, Int.natCast_mul, add_sub_add_right_eq_sub,
        ← mul_sub, add_sub_add_left_eq_sub] at hsub
      have hp' := Nat.prime_iff_prime_int.mp hp
      have hM : ¬ (p : ℤ) ∣ (M : ℤ) := mt Int.natCast_dvd_natCast.mp hpM
      apply Nat.ext_div_modEq (n := p^2) hxy
      rw [Nat.modEq_iff_dvd, Nat.cast_pow]
      exact hp'.pow_dvd_of_dvd_mul_left 2 hM (hp'.pow_dvd_of_dvd_mul_left 2 hpc hsub)
  rw [Finset.card_range] at hcard
  calc
    (B.card : ℝ) ≤ ((J / p^2 + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ ≤ (J : ℝ) / (p : ℝ)^2 + 1 := by
      rw [Nat.cast_add, Nat.cast_one, ← Nat.cast_pow]
      exact add_le_add Nat.cast_div_le le_rfl

open Finset

theorem dsSvCRT {m : ℕ} (c d : Fin m → ℤ) (hlocal : dsLocal c d)
    (ℓ b₀ K : ℕ) (hl : ℓ.Prime) (hlK : ℓ ≤ K)
    (hlc : ∀ i, ¬ (ℓ : ℤ) ∣ c i) (hlb : ¬ ℓ ∣ b₀) :
    ∃ M : ℕ, 0 < M ∧ (∀ p : ℕ, p.Prime → K < p → ¬ p ∣ M) ∧
      ∀ T : ℕ, ℓ ∣ T → (∀ p : ℕ, p.Prime → p ∣ T → p = ℓ) →
      ∃ a : ℕ, a < M ∧ ∀ j : ℕ, a + M*j ≡ b₀ [MOD ℓ] ∧
        ∀ p : ℕ, p.Prime → p ≤ K → ∀ i,
          ¬ (p : ℤ) ∣ c i * ((a + M*j : ℕ) : ℤ) + d i * (T : ℤ) := by
  let P := (range K.succ).filter Nat.Prime
  have hmem (p : ℕ) : p ∈ P ↔ p ≤ K ∧ p.Prime := by
    simp only [P, mem_filter, mem_range, Nat.lt_succ_iff]
  have hne : ∀ p ∈ P, p ≠ 0 := fun p hp => ((hmem p).mp hp).2.ne_zero
  have hpair : Set.Pairwise (↑P : Set ℕ) Nat.Coprime := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes ((hmem p).mp hp).2 ((hmem q).mp hq).2).mpr hpq
  let M := ∏ p ∈ P, p
  refine ⟨M, Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr hne), ?_, ?_⟩
  · intro p hp hpK
    apply hp.coprime_iff_not_dvd.mp
    apply (Nat.coprime_prod_right_iff (t := P) (s := fun p => p)).mpr
    intro q hq
    obtain ⟨hqK, hqp⟩ := (hmem q).mp hq
    exact (Nat.coprime_primes hp hqp).mpr (ne_of_gt (lt_of_le_of_lt hqK hpK))
  intro T hT huniq
  let v (p : ℕ) := if hp : p.Prime then Classical.choose (hlocal p hp) else 0
  let r (p : ℕ) := if p = ℓ then b₀ else v p * T
  let a := Nat.chineseRemainderOfFinset r (fun p => p) P hne hpair
  refine ⟨a.val, Nat.chineseRemainderOfFinset_lt_prod r (fun p => p) hne hpair, ?_⟩
  intro j
  have ha (p : ℕ) (hp : p ∈ P) : a.val + M * j ≡ r p [MOD p] := by
    have hpM : p ∣ M := Finset.dvd_prod_of_mem (fun q => q) hp
    have hs : a.val + M * j ≡ a.val [MOD p] :=
      Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left hpM j)
    exact hs.trans (a.property p hp)
  have haℓ : a.val + M * j ≡ b₀ [MOD ℓ] := by
    simpa only [r, ite_eq_left rfl] using ha ℓ ((hmem ℓ).mpr ⟨hlK, hl⟩)
  refine ⟨haℓ, ?_⟩
  intro p hp hpK i hd
  by_cases heq : p = ℓ
  · subst p
    have hTz : (ℓ : ℤ) ∣ (T : ℤ) := Int.natCast_dvd_natCast.mpr hT
    have hs := ((Int.natCast_modEq_iff.mpr haℓ).mul_left (c i)).add
      (hTz.modEq_zero_int.mul_left (d i))
    rw [mul_zero, add_zero] at hs
    have hb : ¬ (ℓ : ℤ) ∣ (b₀ : ℤ) := fun h => hlb (Int.natCast_dvd_natCast.mp h)
    exact (Nat.prime_iff_prime_int.mp hl).not_dvd_mul (hlc i) hb (hs.dvd_iff.mp hd)
  · have hv : ¬ (p : ℤ) ∣ c i * (v p : ℤ) + d i := by
      simp only [v, dite_eq_left hp]
      exact Classical.choose_spec (hlocal p hp) i
    have hpT : ¬ (p : ℤ) ∣ (T : ℤ) :=
      fun h => heq (huniq p hp (Int.natCast_dvd_natCast.mp h))
    have hr := ha p ((hmem p).mpr ⟨hpK, hp⟩)
    simp only [r, ite_eq_right heq] at hr
    have hs := ((Int.natCast_modEq_iff.mpr hr).mul_left (c i)).add_right (d i * (T : ℤ))
    rw [Int.natCast_mul, ← mul_assoc, ← add_mul] at hs
    exact (Nat.prime_iff_prime_int.mp hp).not_dvd_mul hv hpT (hs.dvd_iff.mp hd)

open Finset

theorem dsSvSqProd {m : ℕ} (f : Fin m → ℤ) {p : ℤ} (hp : Prime p)
    (hs : ∀ i, ¬ p ^ 2 ∣ f i)
    (hu : ∀ i j, i ≠ j → p ∣ f i → p ∣ f j → False) :
    ¬ p ^ 2 ∣ ∏ i, f i := by
  intro hsq
  have hpD : p ∣ ∏ i, f i := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hsq
  obtain ⟨i, hi, hiD⟩ := (hp.dvd_finsetProd_iff (S := univ) f).mp hpD
  have hrest : ¬ p ∣ ∏ j ∈ univ.erase i, f j := by
    apply hp.not_dvd_finsetProd (S := univ.erase i) (g := f)
    intro j hj hjD
    exact hu j i (mem_erase.mp hj).1 hjD hiD
  rw [← Finset.mul_prod_erase univ f hi] at hsq
  exact hs i (hp.pow_dvd_of_dvd_mul_right 2 hrest hsq)

theorem dsSvSqBound {p K : ℕ} {z : ℤ} (hz : z ≠ 0) (hzK : z.natAbs ≤ K)
    (hK : K < p) : ¬ (p : ℤ) ∣ z := by
  intro hd
  exact (not_le_of_gt (hzK.trans_lt hK))
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natCast_dvd.mp hd))

theorem dsSvSq {m : ℕ} (c d : Fin m → ℤ) (hc : ∀ i, 0 < c i) (hd : dsDistinct c d)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (ℓ : ℕ) :
    ∃ K : ℕ, 8*m ≤ K ∧ ℓ ≤ K ∧ (∀ p : ℕ, p.Prime → K < p → ∀ i, ¬ (p : ℤ) ∣ c i) ∧
      ∀ T b : ℕ, (∀ p : ℕ, p.Prime → p ∣ T → p = ℓ) →
      (∀ p : ℕ, p.Prime → p ≤ K → ∀ i, ¬ (p : ℤ) ∣ c i * (b : ℤ) + d i * (T : ℤ)) →
      (∀ p : ℕ, p.Prime → K < p → ∀ i, ¬ (p : ℤ)^2 ∣ c i * (b : ℤ) + d i * (T : ℤ)) →
      dsOK S (dsValue c d T b) := by
  let D : Fin m × Fin m → ℤ := fun k => c k.1 * d k.2 - c k.2 * d k.1
  let Cmax := univ.sup (fun i => (c i).natAbs)
  let Dmax := univ.sup (fun k => (D k).natAbs)
  let K := 8*m + ℓ + S.sup id + Cmax + Dmax
  have hℓ : ℓ ≤ K := by unfold K; omega
  have hSK : S.sup id ≤ K := by unfold K; omega
  have hCK : Cmax ≤ K := by unfold K; omega
  have hDK : Dmax ≤ K := by unfold K; omega
  refine ⟨K, by unfold K; omega, hℓ, ?_, ?_⟩
  · intro p _ hpK i
    have hi : (c i).natAbs ≤ Cmax :=
      Finset.le_sup (f := fun j => (c j).natAbs) (mem_univ i)
    exact dsSvSqBound (hc i).ne' (hi.trans hCK) hpK
  intro T b hT hsmall hlarge
  let f : Fin m → ℤ := fun i => c i * (b : ℤ) + d i * (T : ℤ)
  have havoids (p : ℕ) (hp : p.Prime) (hpK : p ≤ K) : ¬ (p : ℤ) ∣ ∏ i, f i :=
    (Nat.prime_iff_prime_int.mp hp).not_dvd_finsetProd (S := univ) (g := f)
      (fun i _ => hsmall p hp hpK i)
  change Squarefree (∏ i, f i) ∧ ∀ p ∈ S, ¬ (p : ℤ) ∣ ∏ i, f i
  constructor
  · apply Int.squarefree_iff_prime_sq_not_dvd.mpr
    intro p hp
    rcases le_or_gt p K with hpK | hpK
    · exact fun h => havoids p hp hpK ((dvd_pow_self (p : ℤ) (by decide : (2 : ℕ) ≠ 0)).trans h)
    have hp' := Nat.prime_iff_prime_int.mp hp
    have hpt : ¬ (p : ℤ) ∣ (T : ℤ) := by
      intro h
      exact (ne_of_gt (hℓ.trans_lt hpK)) (hT p hp (Int.natCast_dvd_natCast.mp h))
    apply dsSvSqProd f hp' (hlarge p hp hpK)
    intro i j hij hi hj
    have hdet : (p : ℤ) ∣ D (i,j) * (T : ℤ) := by
      have he : D (i,j) * (T : ℤ) = c i * f j - c j * f i := by
        dsimp [D, f]
        ring
      rw [he]
      exact dvd_sub (dvd_mul_of_dvd_right hj _) (dvd_mul_of_dvd_right hi _)
    have hne : D (i,j) ≠ 0 := sub_ne_zero.mpr (hd i j hij)
    have hle : (D (i,j)).natAbs ≤ Dmax :=
      Finset.le_sup (f := fun k => (D k).natAbs) (mem_univ (i,j))
    exact dsSvSqBound hne (hle.trans hDK) hpK ((hp'.dvd_or_dvd hdet).resolve_right hpt)
  · intro p hp
    have hle : p ≤ S.sup id := Finset.le_sup (f := id) hp
    exact havoids p (hS p hp) (hle.trans hSK)

open Filter

-- Leave room at both ends for the whole residue class, including its offset.
theorem dsSvWinInterval (M T J : ℕ) (L U : ℝ) (hM : 0 < (M : ℝ)) (hL : 0 < L)
    (hJ : 1 ≤ (J : ℝ)) (hspan : 2 * (M : ℝ) * J ≤ (U - L) * T) :
    ∃ u : ℕ, ∀ a : ℕ, a < M → ∀ j : ℕ, j < J →
      L * (T : ℝ) < ((a + M * (u+j) : ℕ) : ℝ) ∧
      ((a + M * (u+j) : ℕ) : ℝ) < U * (T : ℝ) := by
  let v : ℕ := ⌊L * (T : ℝ) / M⌋₊
  have hv₁ : (v : ℝ) * M ≤ L * T :=
    (le_div_iff₀ hM).mp (Nat.floor_le (by positivity : 0 ≤ L * (T : ℝ) / M))
  have hv₂ : L * (T : ℝ) < ((v : ℝ) + 1) * M :=
    (div_lt_iff₀ hM).mp (Nat.lt_floor_add_one _)
  refine ⟨v + 1, ?_⟩
  intro a ha j hj
  have ha' : (a : ℝ) < M := Nat.cast_lt.mpr ha
  have hj' : (j : ℝ) + 1 ≤ J := by
    exact_mod_cast (show j + 1 ≤ J from hj)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  constructor
  · have hmj : 0 ≤ (M : ℝ) * j := by positivity
    linarith only [hv₂, hmj, (Nat.cast_nonneg a : 0 ≤ (a : ℝ))]
  · linarith only [ha', hv₁, hspan, mul_le_mul_of_nonneg_left hj' hM.le,
      mul_le_mul_of_nonneg_left hJ hM.le]

-- Choose the cutoff first, then take exactly 4(m+1) times as many indices.
theorem dsSvWin (m M : ℕ) (hM : 0 < M) (L U C : ℝ) (hL : 0 < L) (hU : L < U)
    (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℕ in Filter.atTop, ∃ J R u : ℕ,
      δ * (T : ℝ) ≤ (J : ℝ) / 2 ∧
      (m : ℝ) * (R : ℝ) ≤ (J : ℝ) / 4 ∧ C * (T : ℝ) ≤ (R : ℝ)^2 ∧
      ∀ a : ℕ, a < M → ∀ j : ℕ, j < J →
        L * (T : ℝ) < ((a + M * (u+j) : ℕ) : ℝ) ∧
        ((a + M * (u+j) : ℕ) : ℝ) < U * (T : ℝ) := by
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  let D : ℝ := 8 * (M : ℝ) * ((m : ℝ) + 1)
  have hD : 0 < D := by unfold D; positivity
  let δ : ℝ := (U - L) / D
  have hδ : 0 < δ := div_pos (sub_pos.mpr hU) hD
  have hδD : δ * D = U - L := div_mul_cancel₀ _ hD.ne'
  refine ⟨δ, hδ, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ + 4 * C / δ^2)
  refine (eventually_ge_atTop N).mono ?_
  intro T hT
  have hsum : 2 / δ + 4 * C / δ^2 ≤ (T : ℝ) := hN.le.trans (Nat.cast_le.mpr hT)
  have ht₁ : 2 ≤ (T : ℝ) * δ :=
    (div_le_iff₀ hδ).mp ((le_add_of_nonneg_right (by positivity : 0 ≤ 4 * C / δ^2)).trans hsum)
  have ht₂ : 4 * C ≤ (T : ℝ) * δ^2 :=
    (div_le_iff₀ (pow_pos hδ 2)).mp ((le_add_of_nonneg_left (by positivity : 0 ≤ 2 / δ)).trans hsum)
  let R : ℕ := ⌊δ * (T : ℝ)⌋₊
  have hR₁ : (R : ℝ) ≤ δ * T := Nat.floor_le (by positivity)
  have hR₂ : δ * (T : ℝ) < (R : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhalf : δ * (T : ℝ) ≤ 2 * (R : ℝ) := by linarith only [ht₁, hR₂]
  have hsq : C * (T : ℝ) ≤ (R : ℝ)^2 := by
    have hs : (δ * (T : ℝ))^2 ≤ (2 * (R : ℝ))^2 :=
      (sq_le_sq₀ (by positivity) (by positivity)).mpr hhalf
    linarith only [hs, mul_le_mul_of_nonneg_right ht₂ (Nat.cast_nonneg T)]
  let J := 4 * (m + 1) * R
  have hJ : (J : ℝ) = 4 * ((m : ℝ) + 1) * R := by
    simp only [J, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  have hsize : δ * (T : ℝ) ≤ (J : ℝ) / 2 := by
    have hmR : 0 ≤ (m : ℝ) * R := by positivity
    linarith only [hmR, hJ, hhalf]
  have hJ₁ : 1 ≤ (J : ℝ) := by linarith only [hsize, ht₁]
  have hspan : 2 * (M : ℝ) * J ≤ (U - L) * T := by
    rw [hJ, ← hδD]
    have hdR := mul_le_mul_of_nonneg_left hR₁ hD.le
    unfold D at hdR ⊢
    linarith only [hdR]
  obtain ⟨u, hu⟩ := dsSvWinInterval M T J L U hM' hL hJ₁ hspan
  refine ⟨J, R, u, hsize, ?_, hsq, hu⟩
  linarith only [hJ, (Nat.cast_nonneg R : 0 ≤ (R : ℝ))]

open Finset Filter

theorem dsSvSum (J K R : ℕ) (hK : 0 < K) :
    (∑ p ∈ Ioc K R, ((J : ℝ) / (p : ℝ)^2 + 1)) ≤ (J : ℝ) / K + R := by
  have hi : (∑ p ∈ Ioc K R, ((p : ℝ)^2)⁻¹) ≤ (K : ℝ)⁻¹ := by
    rcases le_or_gt K R with h | h
    · exact (sum_Ioc_inv_sq_le_sub (α := ℝ) hK.ne' h).trans (sub_le_self _ (by positivity))
    · rw [Ioc_eq_empty_of_le h.le, sum_empty]
      positivity
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
  refine add_le_add ?_ (Nat.cast_le.mpr (Nat.sub_le R K))
  simp only [div_eq_mul_inv, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg J)

theorem dsSvSet {m : ℕ} (c d : Fin m → ℤ) (J K R M A : ℕ) (hm : 0 < m)
    (hK : 8*m ≤ K) (hR : (m : ℝ) * (R : ℝ) ≤ (J : ℝ) / 4)
    (hM : ∀ p : ℕ, p.Prime → K < p → ¬ p ∣ M)
    (hc : ∀ p : ℕ, p.Prime → K < p → ∀ i, ¬ (p : ℤ) ∣ c i) :
    ∃ G : Finset ℕ, (J : ℝ) / 2 ≤ G.card ∧ ∀ j ∈ G, j < J ∧
      ∀ p : ℕ, p.Prime → K < p → p ≤ R → ∀ i,
      ¬ (p : ℤ)^2 ∣ c i * ((A + M*j : ℕ) : ℤ) + d i := by
  let P := (Ioc K R).filter Nat.Prime
  let B (i : Fin m) (p : ℕ) :=
    (range J).filter (fun j => (p : ℤ)^2 ∣ c i * ((A + M*j : ℕ) : ℤ) + d i)
  let W (i : Fin m) := P.biUnion (B i)
  let D := univ.biUnion W
  have hK0 : 0 < K := by omega
  have hw (i : Fin m) : ((W i).card : ℝ) ≤ (J : ℝ) / K + R := by
    calc
      ((W i).card : ℝ) ≤ ∑ p ∈ P, ((B i p).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := P) (t := B i))
      _ ≤ ∑ p ∈ P, ((J : ℝ) / (p : ℝ)^2 + 1) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpr, hpp⟩ := mem_filter.mp hp
        have hkp := (mem_Ioc.mp hpr).1
        exact dsSvBound J M A p (c i) (d i) hpp (hM p hpp hkp) (hc p hpp hkp i)
      _ ≤ ∑ p ∈ Ioc K R, ((J : ℝ) / (p : ℝ)^2 + 1) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
      _ ≤ _ := dsSvSum J K R hK0
  have hd : (D.card : ℝ) ≤ (J : ℝ) / 2 := by
    calc
      (D.card : ℝ) ≤ ∑ i, ((W i).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := univ) (t := W))
      _ ≤ ∑ _i : Fin m, ((J : ℝ) / K + R) := sum_le_sum fun i _ => hw i
      _ = (m : ℝ) * ((J : ℝ) / K + R) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := by
        have hk : 4 * (m : ℝ) ≤ K := by
          exact_mod_cast (show 4 * m ≤ K by omega)
        have h1 : (m : ℝ) * ((J : ℝ) / K) ≤ (J : ℝ) / 4 := by
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) J)]
        rw [mul_add]
        linarith only [h1, hR]
  refine ⟨range J \ D, ?_, ?_⟩
  · have hnum : J ≤ (range J \ D).card + D.card := by
      simpa only [card_range] using
        (card_le_card_sdiff_add_card (s := range J) (t := D))
    have hnum' : (J : ℝ) ≤ ((range J \ D).card : ℝ) + D.card := by exact_mod_cast hnum
    linarith only [hnum', hd]
  · intro j hj
    obtain ⟨hjJ, hjD⟩ := mem_sdiff.mp hj
    refine ⟨mem_range.mp hjJ, ?_⟩
    intro p hp hk hr i hdiv
    have hP : p ∈ P := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hk, hr⟩, hp⟩
    exact hjD (mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr
      ⟨p, hP, mem_filter.mpr ⟨hjJ, hdiv⟩⟩⟩)

theorem dsSvSize {m : ℕ} (c d : Fin m → ℤ) (U : ℝ) (hU : 0 < U) :
    ∃ C : ℝ, 0 < C ∧ ∀ T b : ℕ, (b : ℝ) < U * (T : ℝ) → ∀ i,
      |((c i * (b : ℤ) + d i * (T : ℤ) : ℤ) : ℝ)| ≤ C * (T : ℝ) := by
  let f (i : Fin m) := |(c i : ℝ)| * U + |(d i : ℝ)|
  have hf (i : Fin m) : 0 ≤ f i := by unfold f; positivity
  have hs : 0 ≤ ∑ i, f i := sum_nonneg fun i _ => hf i
  refine ⟨(∑ i, f i) + 1, by positivity, ?_⟩
  intro T b hb i
  have hfi : f i ≤ ∑ k, f k := single_le_sum (fun k _ => hf k) (mem_univ i)
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  calc
    _ ≤ |(c i : ℝ) * b| + |(d i : ℝ) * T| := abs_add_le _ _
    _ = |(c i : ℝ)| * b + |(d i : ℝ)| * T := by
      have hb0 : |(b : ℝ)| = b := abs_of_nonneg (Nat.cast_nonneg b)
      have ht0 : |(T : ℝ)| = T := abs_of_nonneg (Nat.cast_nonneg T)
      rw [abs_mul, abs_mul, hb0, ht0]
    _ ≤ |(c i : ℝ)| * (U * T) + |(d i : ℝ)| * T :=
      add_le_add (mul_le_mul_of_nonneg_left hb.le (abs_nonneg _)) le_rfl
    _ = f i * T := by unfold f; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hfi.trans (le_add_of_nonneg_right zero_le_one))
      (Nat.cast_nonneg _)

theorem dsSvLim (p R : ℕ) (z : ℤ) (hz : z ≠ 0)
    (hb : |(z : ℝ)| ≤ (R : ℝ)^2) (hd : (p : ℤ)^2 ∣ z) : p ≤ R := by
  by_contra! h
  apply hz
  refine Int.eq_zero_of_abs_lt_dvd hd ?_
  apply (Int.cast_lt (R := ℝ)).mp
  rw [Int.cast_abs, Int.cast_pow, Int.cast_natCast]
  exact hb.trans_lt ((sq_lt_sq₀ (Nat.cast_nonneg R) (Nat.cast_nonneg p)).mpr (by exact_mod_cast h))

theorem ds_sieve : dsSieve := by
  intro m c d hm hc hd hloc S hS ℓ b₀ hl hlc hlb L U hL hU
  obtain ⟨K, hK, hlK, hkC, hsq⟩ := dsSvSq c d hc hd S hS ℓ
  obtain ⟨M, hM, hkM, hcrt⟩ := dsSvCRT c d hloc ℓ b₀ K hl hlK hlc hlb
  obtain ⟨C, hC, hsz⟩ := dsSvSize c d U (hL.trans hU)
  obtain ⟨δ, hδ, hwin⟩ := dsSvWin m M hM L U C hL hU hC
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hwin] with T ht
  intro hlt htpr
  obtain ⟨J, R, u, hJ, hR, hCT, hu⟩ := ht
  obtain ⟨a, ha, hap⟩ := hcrt T hlt htpr
  obtain ⟨G, hG, hg⟩ :=
    dsSvSet c (fun i => d i * (T : ℤ)) J K R M (a + M*u) hm hK hR hkM hkC
  let f (j : ℕ) := a + M * (u+j)
  have hinj : Function.Injective f := by
    intro x y he
    dsimp only [f] at he
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel he))
  refine ⟨G.image f, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj]
    exact hJ.trans hG
  · intro b hb
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    obtain ⟨hjJ, hgood⟩ := hg j hj
    obtain ⟨hlo, hhi⟩ := hu a ha j hjJ
    obtain ⟨hcong, hsmall⟩ := hap (u+j)
    refine ⟨hlo, hhi, hcong, hsq T (f j) htpr hsmall ?_⟩
    intro p hp hk i hdiv
    have hnz : c i * (f j : ℤ) + d i * (T : ℤ) ≠ 0 := by
      intro he
      apply hsmall ℓ hl hlK i
      change (ℓ : ℤ) ∣ c i * (f j : ℤ) + d i * (T : ℤ)
      rw [he]
      exact dvd_zero _
    have hpr := dsSvLim p R _ hnz ((hsz T (f j) hhi i).trans hCT) hdiv
    apply hgood p hp hk hpr i
    simpa only [f, Nat.mul_add, Nat.add_assoc] using hdiv

open Polynomial Finset

theorem dsCount_image (P : ℤ[X]) (hP : 0 < P.degree)
    (H : Finset ℕ) (v : ℕ → ℤ)
    (hv : ∀ b ∈ H, v b = P.eval (b : ℤ) ∨ v b = -P.eval (b : ℤ)) :
    H.card ≤ 2 * P.natDegree * (H.image v).card := by
  let R (a : ℤ) := (P - C a).roots.toFinset
  have hR (a : ℤ) : (R a).card ≤ P.natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots_sub_C' hP)
  refine Finset.card_le_mul_card_image H _ (f := v) ?_
  intro a _
  calc
    _ ≤ (R a ∪ R (-a)).card := by
      refine Finset.card_le_card_of_injOn (fun b : ℕ => (b : ℤ)) ?_ Nat.cast_injective.injOn
      intro b hb
      obtain ⟨hbH, hba⟩ := Finset.mem_filter.mp hb
      change (b : ℤ) ∈ R a ∪ R (-a)
      simp only [R, Finset.mem_union, Multiset.mem_toFinset, mem_roots_sub_C hP]
      rcases hv b hbH with h | h
      · exact Or.inl (h.symm.trans hba)
      · exact Or.inr (by rw [← hba, h, neg_neg])
    _ ≤ (R a).card + (R (-a)).card := Finset.card_union_le _ _
    _ ≤ P.natDegree + P.natDegree := Nat.add_le_add (hR a) (hR (-a))
    _ = 2 * P.natDegree := (two_mul _).symm

theorem dsCount_card {m : ℕ} (c d : Fin m → ℤ) (hm : 0 < m) (hc : ∀ i, 0 < c i)
    (T : ℕ) (H : Finset ℕ) (v : ℕ → ℤ)
    (hv : ∀ b ∈ H, v b = dsValue c d T b ∨ v b = -dsValue c d T b) :
    H.card ≤ 2 * m * (H.image v).card := by
  let f (i : Fin m) : ℤ[X] := C (c i) * X + C (d i * (T : ℤ))
  let P : ℤ[X] := ∏ i, f i
  have hf (i : Fin m) : (f i).natDegree = 1 := by
    dsimp only [f]
    rw [natDegree_add_C, natDegree_C_mul_X _ (hc i).ne']
  have hdeg : P.natDegree = m := by
    have hn (i : Fin m) : f i ≠ 0 :=
      ne_zero_of_natDegree_gt (show 0 < (f i).natDegree by rw [hf]; exact Nat.zero_lt_one)
    dsimp only [P]
    rw [natDegree_prod _ _ (fun i _ => hn i)]
    simp [hf]
  have hpos : 0 < P.degree := natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; exact hm)
  have heval (b : ℕ) : P.eval (b : ℤ) = dsValue c d T b := by
    simp only [P, f, eval_prod, eval_add, eval_mul, eval_C, eval_X, dsValue]
  have h := dsCount_image P hpos H v (by simpa only [heval] using hv)
  rwa [hdeg] at h

theorem dsCount_bound {m : ℕ} (c d : Fin m → ℤ) (hc : ∀ i, 0 < c i)
    (U : ℝ) (T b : ℕ) (hb : (b : ℝ) < U * T) :
    |(dsValue c d T b : ℝ)| ≤ (∏ i, ((c i : ℝ) * U + |(d i : ℝ)|)) * (T : ℝ)^m := by
  simp only [dsValue, Int.cast_prod, Int.cast_add, Int.cast_mul, Int.cast_natCast, Finset.abs_prod]
  calc
    _ ≤ ∏ i, (((c i : ℝ) * U + |(d i : ℝ)|) * (T : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) ?_
      intro i _
      have hci : 0 < (c i : ℝ) := Int.cast_pos.mpr (hc i)
      have ab : |(b : ℝ)| = (b : ℝ) := abs_of_nonneg (Nat.cast_nonneg b)
      have aT : |(T : ℝ)| = (T : ℝ) := abs_of_nonneg (Nat.cast_nonneg T)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hci, ab, aT, add_mul, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hb.le hci.le) le_rfl
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem ds_count : dsProductCount := by
  intro m c d hm hc U hU
  refine ⟨∏ i, ((c i : ℝ) * U + |(d i : ℝ)|), ?_, ?_⟩
  · exact Finset.prod_pos fun i _ =>
      add_pos_of_pos_of_nonneg (mul_pos (Int.cast_pos.mpr (hc i)) hU) (abs_nonneg _)
  intro T H v hH hv
  refine ⟨?_, dsCount_card c d hm hc T H v hv⟩
  intro b hb
  have h := dsCount_bound c d hc U T b (hH b hb)
  rcases hv b hb with he | he
  · rwa [he]
  · rwa [he, Int.cast_neg, abs_neg]

open Filter

theorem ds_power : dsPowerSelect := by
  intro ℓ n m hℓ hn hm C₀ hC
  have hℓR : (1 : ℝ) < ℓ := by exact_mod_cast hℓ
  let A := ((ℓ : ℝ) ^ n) ^ m
  have hA : 1 < A := one_lt_pow₀ (one_lt_pow₀ hℓR hn.ne') hm.ne'
  have hA_pow (i : ℕ) : A ^ i = (((ℓ : ℝ) ^ i) ^ n) ^ m := by
    dsimp [A]
    rw [pow_right_comm ((ℓ : ℝ) ^ n) m i, pow_right_comm (ℓ : ℝ) n i]
  let D := C₀ ^ (m : ℝ)⁻¹ * (ℓ : ℝ) ^ n
  have hD : 0 < D := mul_pos (Real.rpow_pos_of_pos hC _) (pow_pos (by positivity) _)
  refine ⟨D⁻¹, inv_pos.mpr hD, ?_⟩
  intro K
  obtain ⟨M, hM⟩ := exists_nat_ge (C₀ * A ^ (K + 1))
  refine (eventually_ge_atTop M).mono fun N hN => ?_
  have hlarge : A ^ (K + 1) ≤ (N : ℝ) / C₀ := by
    apply (le_div_iff₀ hC).mpr
    rw [mul_comm]
    exact hM.trans (Nat.cast_le.mpr hN)
  have hone : 1 ≤ (N : ℝ) / C₀ := (one_le_pow₀ hA.le).trans hlarge
  obtain ⟨k, hlow, hhigh⟩ := exists_nat_pow_near hone hA
  have hk : K + 1 ≤ k := by
    by_contra! h
    exact (not_lt_of_ge (pow_le_pow_right₀ hA.le (Nat.succ_le_of_lt h)))
      (hlarge.trans_lt hhigh)
  refine ⟨k, (Nat.zero_lt_succ K).trans_le hk, ?_, ?_, ?_⟩
  · calc
      K ≤ k := (Nat.le_succ K).trans hk
      _ ≤ ℓ ^ k := (Nat.lt_pow_self hℓ).le
      _ ≤ (ℓ ^ k) ^ n := le_self_pow₀ (one_le_pow₀ hℓ.le) hn.ne'
  · have h := (le_div_iff₀ hC).mp hlow
    simpa only [hA_pow, mul_comm C₀] using h
  · have hupper : (N : ℝ) ≤ C₀ * (((ℓ : ℝ) ^ (k + 1)) ^ n) ^ m := by
      have hu := (div_lt_iff₀ hC).mp hhigh
      simpa only [hA_pow, mul_comm C₀] using hu.le
    rw [one_div, inv_mul_le_iff₀ hD]
    calc
      (N : ℝ) ^ (m : ℝ)⁻¹ ≤ (C₀ * (((ℓ : ℝ) ^ (k + 1)) ^ n) ^ m) ^ (m : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hupper (by positivity)
      _ = C₀ ^ (m : ℝ)⁻¹ * ((ℓ : ℝ) ^ (k + 1)) ^ n := by
        rw [Real.mul_rpow hC.le (by positivity), Real.pow_rpow_inv_natCast (by positivity) hm.ne']
      _ = D * ((ℓ : ℝ) ^ k) ^ n := by
        dsimp [D]
        rw [pow_succ, mul_pow]
        ac_rfl

open Polynomial Finset Filter Audit.A8981

lemma dsF_distinct {n : ℕ} {F : ℤ[X]} {t : Fin (n-1) → ℝ} {c d : Fin (n-1) → ℤ}
    (hs : dsSigns n F t) (hv : dsValues n F t c d) : dsDistinct c d := by
  intro i j hij h
  have e : (c i : ℝ) * d j = (c j : ℝ) * d i := by exact_mod_cast h
  rw [hv.2.2 i, hv.2.2 j, ← mul_assoc, ← mul_assoc, mul_comm (c j : ℝ) (c i : ℝ)] at e
  have hp : 0 < (c i : ℝ) * c j := by exact_mod_cast mul_pos (hv.1 i) (hv.1 j)
  exact hij (hs.2.1.injective (congrArg abs (mul_left_cancel₀ hp.ne' e).symm))

lemma dsF_ndvd {n ℓ : ℕ} {F : ℤ[X]} {t : Fin (n-1) → ℝ} {c d : Fin (n-1) → ℤ}
    (hn : 2 ≤ n) (hp : ℓ.Prime) (hlt : n < ℓ) (hv : dsValues n F t c d) :
    ∀ i, ¬ (ℓ : ℤ) ∣ c i := by
  intro i hi
  have ha := hi.trans (Finset.dvd_prod_of_mem c (mem_univ i))
  rw [hv.2.1] at ha
  have hb : ℓ ∣ n ^ n := by exact_mod_cast ha
  exact hlt.not_ge (Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow hb))

lemma dsF_ok {S : Finset ℕ} {a b : ℤ} (h : a = b ∨ a = -b) (hb : dsOK S b) :
    dsOK S a := by
  rcases h with rfl|rfl
  · exact hb
  · exact ⟨fun x h => hb.1 x (dvd_neg.mp h), fun p hp h => hb.2 p hp (dvd_neg.mp h)⟩

lemma dsF_monic (n q b : ℕ) (F : ℤ[X]) (hn : 2 ≤ n) (hm : F.Monic)
    (hd : F.natDegree = n) : (dsPoly F q b).Monic ∧ (dsPoly F q b).natDegree = n := by
  constructor
  · unfold dsPoly
    apply ((monic_scaleRoots_iff (q : ℤ)).mpr hm).add_of_left
    refine degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp ?_)
    rw [natDegree_scaleRoots, hd]
    omega
  · rw [dsPoly, natDegree_add_C, natDegree_scaleRoots, hd]

def dsFLower (n r : ℕ) (S : Finset ℕ) (δ : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, δ * (N : ℝ)^((1:ℝ)/((n:ℝ)-1)) ≤ (discSetA7280 n r S N).card

lemma dsF_infinite {n r : ℕ} {S : Finset ℕ} {δ : ℝ} (hn : 2 ≤ n) (hd : 0 < δ)
    (hl : dsFLower n r S δ) : Set.Infinite {P | goodPolyA7280 n r S P} := by
  classical
  intro fin
  let J := fin.toFinset.image (fun P => P.discr)
  have hpow : 0 < (1:ℝ)/((n:ℝ)-1) := by
    have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact div_pos one_pos (sub_pos.mpr hn1)
  have ht : Tendsto (fun N : ℕ => δ * (N : ℝ)^((1:ℝ)/((n:ℝ)-1))) atTop atTop :=
    Tendsto.const_mul_atTop hd ((tendsto_rpow_atTop hpow).comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN, hh⟩ := ((ht.eventually (eventually_gt_atTop (J.card : ℝ))).and hl).exists
  have hsub : discSetA7280 n r S N ⊆ J := by
    intro a ha
    obtain ⟨P,hP,he⟩ := (mem_filter.mp ha).2
    exact mem_image.mpr ⟨P,fin.mem_toFinset.mpr hP,he⟩
  exact hN.not_ge (hh.trans (by exact_mod_cast card_le_card hsub))

theorem dsF_by_signature (hc : dsConstruct) (hs : dsSignsBound) (hw : dsRootWindow)
    (hm : dsRealScale) (hd : dsDisc) (hi : dsIrr) (hv : dsSieve)
    (hcnt : dsProductCount) (hsel : dsPowerSelect)
    (n : ℕ) (S : Finset ℕ) (hn : 2 ≤ n) (hS : ∀ p ∈ S, Nat.Prime p)
    (r s : ℕ) (hrs : r + 2*s = n) : ∃ δ : ℝ, 0 < δ ∧ dsFLower n r S δ := by
  classical
  obtain ⟨F,t,c,d,hshape,hvals,hloc⟩ := hc n hn
  have hsig := hs n F t hn hshape
  obtain ⟨L,U,hL,hLU,hwin⟩ := hw n F t hn hshape hsig r s hrs
  obtain ⟨ℓ,b₀,hℓ,hprime,hb₀,hirr⟩ := hi n hn
  have hn0 : 0 < n := by omega
  have hn1 : 0 < n-1 := by omega
  obtain ⟨η,hη,hsieve⟩ := hv (n-1) c d hn1 hvals.1 (dsF_distinct hsig hvals) hloc
    S hS ℓ b₀ hprime (dsF_ndvd hn hprime hℓ hvals) hb₀ L U hL hLU
  obtain ⟨C₀,hC,hcount⟩ := hcnt (n-1) c d hn1 hvals.1 U (hL.trans hLU)
  obtain ⟨D,hD,hpower⟩ := hsel ℓ n (n-1) hprime.one_lt hn0 hn1 C₀ hC
  obtain ⟨K,hK⟩ := eventually_atTop.1 hsieve
  refine ⟨η * D / (2 * ((n-1:ℕ):ℝ)), by positivity, ?_⟩
  refine (hpower K).mono ?_
  intro N hN
  obtain ⟨k,hk,hKk,hbig,hsmall⟩ := hN
  let q := ℓ ^ k
  let T := q ^ n
  have hq : 0 < q := pow_pos hprime.pos k
  have hqt : ℓ ∣ q := dvd_pow_self ℓ hk.ne'
  have hT : 0 < T := pow_pos hq n
  have hT' : ℓ ∣ T := hqt.trans (dvd_pow_self q hn0.ne')
  have hone : ∀ p : ℕ, p.Prime → p ∣ T → p = ℓ :=
    fun p hp hpT => Nat.prime_eq_prime_of_dvd_pow hp hprime (hp.dvd_of_dvd_pow hpT)
  obtain ⟨H,hcard,hH⟩ := hK T hKk hT' hone
  let v : ℕ → ℤ := fun b => (dsPoly F q b).discr
  have hdv : ∀ b ∈ H, v b = dsValue c d T b ∨ v b = -dsValue c d T b :=
    fun b _ => hd n F t c d hn hshape hvals q b hq
  obtain ⟨hmag,hmult⟩ := hcount T H v (fun b hb => (hH b hb).2.1) hdv
  have ht : (T : ℝ) = ((ℓ : ℝ)^k)^n := by simp [T,q]
  have sub : H.image v ⊆ discSetA7280 n r S N := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨hbl,hbu,hmod,hok⟩ := hH b hb
    have hbound : |(v b : ℝ)| ≤ N := (hmag b hb).trans (by rw [ht]; exact hbig)
    have hbound' : |v b| ≤ (N : ℤ) := by exact_mod_cast hbound
    obtain ⟨hmn,hnd⟩ := dsF_monic n q b F hn hshape.1 hshape.2.1
    have hroots : realRootCountA7280 (dsPoly F q b) = r := by
      have ht' : (T : ℝ) = (q : ℝ)^n := by simp [T]
      rw [ht'] at hbl hbu
      change (dsReal (dsPoly F q b)).roots.toFinset.card = r
      rw [hm n F q b hn hshape.1 hshape.2.1 hq]
      exact hwin _ ((lt_div_iff₀ (by positivity)).mpr hbl) ((div_lt_iff₀ (by positivity)).mpr hbu)
    have hi' := hirr F q b hshape.1 hshape.2.1 hqt hmod
    obtain ⟨hsq,hcop⟩ := dsF_ok (hdv b hb) hok
    exact mem_filter.mpr ⟨mem_Icc.mpr (abs_le.mp hbound'),dsPoly F q b,
      ⟨hmn,hnd,hi',hroots,hsq,hcop⟩,rfl⟩
  have hlen := hmult.trans (Nat.mul_le_mul_left _ (card_le_card sub))
  have hlen' : (H.card : ℝ) ≤ 2 * ((n-1:ℕ):ℝ) * ((discSetA7280 n r S N).card : ℝ) := by
    exact_mod_cast hlen
  rw [← ht, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at hsmall
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (2 * ((n-1:ℕ):ℝ))]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsmall hη.le).trans (hcard.trans hlen')

theorem dsF_main (hc : dsConstruct) (hs : dsSignsBound) (hw : dsRootWindow)
    (hm : dsRealScale) (hd : dsDisc) (hi : dsIrr) (hv : dsSieve)
    (hcnt : dsProductCount) (hsel : dsPowerSelect) : Audit.A8981.claim_1 := by
  classical
  intro n S hn hS
  have aux : ∀ r : ℕ, ∃ D : ℝ, 0 < D ∧ (∀ s : ℕ, r+2*s=n → dsFLower n r S D) := by
    intro r
    by_cases h : ∃ s, r+2*s=n
    · obtain ⟨s,hs'⟩ := h
      obtain ⟨D,hpos,hd'⟩ := dsF_by_signature hc hs hw hm hd hi hv hcnt hsel n S hn hS r s hs'
      exact ⟨D,hpos,fun _ _ => hd'⟩
    · exact ⟨1,one_pos,fun s hs' => (h ⟨s,hs'⟩).elim⟩
  choose D hpos hproof using aux
  obtain ⟨u,hu,hmin⟩ := exists_min_image (range (n+1)) D (nonempty_range_iff.mpr (by omega))
  refine ⟨D u,hpos u,?_⟩
  intro r s hrs
  have he := hproof r s hrs
  have hr := hmin r (mem_range.mpr (by omega))
  obtain ⟨N₀,hN⟩ := eventually_atTop.1 he
  refine ⟨dsF_infinite hn (hpos r) he, N₀, ?_⟩
  intro N hNN
  exact (mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans (hN N hNN)

-- [REPAIR] IMPLICIT_GUARD: The bound holds for all sufficiently large natural N (L337-341, L370, L420-425), with c uniform in r,s. A bound for every positive N fails already at n=2, N=1.
theorem prove_claim_1 : Audit.A8981.claim_1 :=
  dsF_main ds_construct ds_signs ds_window ds_scale ds_disc ds_irr ds_sieve ds_count ds_power

end Sub.S11409
