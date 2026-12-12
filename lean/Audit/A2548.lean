import Mathlib

set_option autoImplicit false

namespace Audit.A2548

def eulerQ (m u : ℕ) : ℕ :=
  if Nat.Coprime m u then ((u ^ Nat.totient m - 1) / m) % m else 0

def ebit (p u : ℕ) : ℕ := if p ≤ eulerQ (2 * p) u then 1 else 0

noncomputable def seqPoly (T : ℕ) (s : ℕ → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ n ∈ Finset.range T, Polynomial.monomial n (s n)

noncomputable def phi1 : Polynomial (ZMod 2) := Polynomial.X - 1

noncomputable def phi2 (p : ℕ) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range p, Polynomial.monomial i 1

noncomputable def phi3 (p : ℕ) : Polynomial (ZMod 2) :=
  ∑ l ∈ Finset.range p, Polynomial.monomial (l * p) 1

noncomputable def genPoly (p : ℕ) : Polynomial (ZMod 2) :=
  seqPoly (2 * p ^ 2) (fun u => (ebit p u : ZMod 2))

noncomputable def linComp (p : ℕ) (S : Polynomial (ZMod 2)) : ℕ :=
  2 * p ^ 2 - (EuclideanDomain.gcd (Polynomial.X ^ (2 * p ^ 2) - 1) S).natDegree

noncomputable def kErrLC (p k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ E : Polynomial (ZMod 2),
    E.natDegree < 2 * p ^ 2 ∧
    E.support.card ≤ k ∧ n = linComp p (genPoly p + E)}

def wtU (p : ℕ) (s : ℕ → ZMod 2) (i : ℕ) : ℕ :=
  ((Finset.range p).filter (fun t => s (i + 2 * t * p) ≠ 0)).card

def wtV (p : ℕ) (s : ℕ → ZMod 2) (j : ℕ) : ℕ :=
  ((Finset.range p).filter (fun l => s (j + l * p) + s (j + p ^ 2 + l * p) ≠ 0)).card

def wtA (p i : ℕ) : ℕ :=
  ((Finset.range p).filter (fun t => ebit p (i + 2 * t * p) ≠ 0)).card

def wtC (p j : ℕ) : ℕ :=
  ((Finset.range p).filter (fun t => ebit p (j + t * p) ≠ 0)).card

def wtD (p j : ℕ) : ℕ :=
  ((Finset.range p).filter (fun t => ebit p (j + p ^ 2 + t * p) ≠ 0)).card

def wtB (p j : ℕ) : ℕ :=
  ((Finset.range (2 * p)).filter (fun t => ebit p (j + t * p) ≠ 0)).card

def wtE (p j : ℕ) : ℕ :=
  ((Finset.range p).filter
    (fun t => (ebit p (j + t * p) : ZMod 2) + (ebit p (j + p ^ 2 + t * p) : ZMod 2) ≠ 0)).card

def claim_1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 < p → ∀ u : ℕ, ebit p (u + 2 * p ^ 2) = ebit p u

def claim_2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 < p → ¬ (2 ^ (p - 1) ≡ 1 [MOD p ^ 2]) →
    (p ≡ 1 [MOD 4] → linComp p (genPoly p) = 2 * (p ^ 2 - p)) ∧
    (p ≡ 3 [MOD 4] → linComp p (genPoly p) = 2 * (p ^ 2 - 1))

def claim_3 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 < p → ∀ s : ℕ → ZMod 2,
    ((phi3 p) ^ 2 ∣ seqPoly (2 * p ^ 2) s) ↔
    ∀ i : ℕ, i < 2 * p → wtU p s i = 0 ∨ wtU p s i = p

def claim_4 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 < p → ∀ s : ℕ → ZMod 2,
    (phi3 p ∣ seqPoly (2 * p ^ 2) s) ↔
    ∀ j : ℕ, j < p → wtV p s j = 0 ∨ wtV p s j = p

def claim_5 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 < p → ∀ u v : ℕ, Nat.Coprime (u * v) (2 * p) →
    Even (eulerQ (2 * p) u) ∧
    (∀ t : ℕ, ∃ w : ℕ, u * w ≡ 1 [MOD 2 * p] ∧
      eulerQ (2 * p) (u + 2 * t * p) ≡ eulerQ (2 * p) u + t * (p - 1) * w [MOD 2 * p]) ∧
    eulerQ (2 * p) (u * v) ≡ eulerQ (2 * p) u + eulerQ (2 * p) v [MOD 2 * p]

def claim_6 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 < p → ∀ u : ℕ, Nat.Coprime u (2 * p) →
    (Finset.range p).image (fun t => eulerQ (2 * p) (u + 2 * t * p)) =
    (Finset.range p).image (fun l => 2 * l)

def claim_7 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 < p → ∀ i : ℕ, i < 2 * p →
    wtA p i = (if Nat.Coprime i (2 * p) then (p - 1) / 2 else 0)

def claim_8 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 < p → ∀ j : ℕ, j < p →
    (wtB p j = wtC p j + wtD p j ∧ wtB p j = wtE p j) ∧
    (j = 0 → wtB p j = 0) ∧ (1 ≤ j → wtB p j = (p - 1) / 2)

def claim_9 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 < p → p ≡ 1 [MOD 4] →
    (∀ d : ℕ, 2 ^ d ≡ 1 [MOD p ^ 2] → p * (p - 1) ∣ d) →
    ∀ k : ℕ, (k < (p - 1) ^ 2 / 2 → kErrLC p k = 2 * (p ^ 2 - p)) ∧
      ((p - 1) ^ 2 / 2 ≤ k → kErrLC p k = 0)

def claim_10 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 < p → p ≡ 3 [MOD 4] →
    (∀ d : ℕ, 2 ^ d ≡ 1 [MOD p ^ 2] → p * (p - 1) ∣ d) →
    ∀ k : ℕ, (k = 0 → kErrLC p k = 2 * (p ^ 2 - 1)) ∧
      (1 ≤ k → k < p - 1 → kErrLC p k = 2 * (p ^ 2 - p + 1)) ∧
      (p - 1 ≤ k → k < (p - 1) ^ 2 / 2 → kErrLC p k = 2 * (p ^ 2 - p)) ∧
      ((p - 1) ^ 2 / 2 ≤ k → kErrLC p k = 0)


theorem aux_odd_prime {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) : Odd p :=
  hp.odd_of_ne_two (by omega)

theorem aux_totient {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) :
    Nat.totient (2 * p) = p - 1 := by
  rw [Nat.totient_two_mul_of_odd (aux_odd_prime hp h3), Nat.totient_prime hp]

theorem aux_q_lt {m : ℕ} (hm : 0 < m) (u : ℕ) : eulerQ m u < m := by
  unfold eulerQ
  split
  · exact Nat.mod_lt _ hm
  · exact hm

theorem aux_q_repr {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) {u : ℕ}
    (hu : Nat.Coprime (2 * p) u) :
    u ^ (p - 1) = 1 + (2 * p) * ((u ^ (p - 1) - 1) / (2 * p)) := by
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · subst h
      have hg : Nat.gcd (2 * p) 0 = 1 := hu
      rw [Nat.gcd_zero_right] at hg
      have := hp.two_le
      omega
    · exact h
  have h1le : 1 ≤ u ^ (p - 1) := Nat.one_le_pow _ _ hu0
  have hmodeq : u ^ (p - 1) ≡ 1 [MOD 2 * p] := by
    have h := Nat.ModEq.pow_totient hu.symm
    rw [aux_totient hp h3] at h
    exact h
  have hdvd : (2 * p) ∣ u ^ (p - 1) - 1 :=
    (Nat.modEq_iff_dvd' h1le).mp hmodeq.symm
  have hmul : (2 * p) * ((u ^ (p - 1) - 1) / (2 * p)) = u ^ (p - 1) - 1 :=
    Nat.mul_div_cancel' hdvd
  rw [hmul]
  omega

theorem aux_modEq_div_cancel {m A B X Y : ℕ} (hm : 2 ≤ m)
    (hX : X = 1 + m * A) (hY : Y = 1 + m * B) (h : X ≡ Y [MOD m * m]) :
    A ≡ B [MOD m] := by
  rw [hX, hY] at h
  have key : ∀ z : ℕ, (1 + m * z) % (m * m) = 1 + m * (z % m) := by
    intro z
    have e : 1 + m * z = (1 + m * (z % m)) + (m * m) * (z / m) := by
      conv_lhs => rw [← Nat.div_add_mod z m]
      ring
    have hlt : 1 + m * (z % m) < m * m := by
      have hlt1 : z % m < m := Nat.mod_lt _ (by omega)
      have hlt2 : m * (z % m) < m * m := mul_lt_mul_of_pos_left hlt1 (by omega)
      have hle : 1 + m * (z % m) ≤ m * m := by omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        have hd1 : m ∣ 1 + m * (z % m) := by
          rw [heq]
          exact dvd_mul_left m m
        have e1 : 1 + m * (z % m) ≡ 1 [MOD m] := by
          have h0 : m * (z % m) ≡ 0 [MOD m] :=
            Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m _)
          have := Nat.ModEq.add (Nat.ModEq.refl 1) h0
          simpa using this
        have e2 : 1 + m * (z % m) ≡ 0 [MOD m] := by
          rw [heq]
          exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left m m)
        have hd3 : m ∣ 1 := Nat.modEq_zero_iff_dvd.mp (e1.symm.trans e2)
        have := Nat.le_of_dvd (by norm_num) hd3
        omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have h' : (1 + m * A) % (m * m) = (1 + m * B) % (m * m) := h
  rw [key A, key B] at h'
  have h2 : m * (A % m) = m * (B % m) := Nat.add_left_cancel h'
  have h3 : A % m = B % m := Nat.mul_left_cancel (by omega) h2
  exact h3

theorem aux_q_modEq_of_pow {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) {u v : ℕ}
    (hu : Nat.Coprime (2 * p) u) (hv : Nat.Coprime (2 * p) v)
    (hpow : u ^ (p - 1) ≡ v ^ (p - 1) [MOD (2 * p) * (2 * p)]) :
    eulerQ (2 * p) u ≡ eulerQ (2 * p) v [MOD 2 * p] := by
  have hres := aux_modEq_div_cancel (m := 2 * p)
    (A := (u ^ (p - 1) - 1) / (2 * p)) (B := (v ^ (p - 1) - 1) / (2 * p))
    (by have := hp.two_le; omega)
    (aux_q_repr hp h3 hu) (aux_q_repr hp h3 hv) hpow
  unfold eulerQ
  rw [if_pos hu, if_pos hv, aux_totient hp h3]
  exact (Nat.mod_modEq _ _).trans (hres.trans (Nat.mod_modEq _ _).symm)

theorem aux_binom_sq_zero {R : Type*} [CommRing R] (a b : R) (n : ℕ) (hb : b * b = 0) :
    (a + b) ^ (n + 1) = a ^ (n + 1) + ((n + 1 : ℕ) : R) * a ^ n * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hexp : (a ^ (n + 1) + (((n + 1 : ℕ)) : R) * a ^ n * b) * (a + b) =
        a ^ ((n + 1) + 1) + ((((n + 1) + 1 : ℕ)) : R) * a ^ (n + 1) * b +
        (((n + 1 : ℕ)) : R) * a ^ n * (b * b) := by
      push_cast
      ring
    rw [pow_succ, ih, hexp, hb]
    simp

theorem aux_cast_sq_zero {N a : ℕ} (h : N ∣ a ^ 2) :
    ((a : ZMod N) * (a : ZMod N)) = 0 := by
  have hcast : ((a ^ 2 : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  have he : ((a : ZMod N) * (a : ZMod N)) = ((a ^ 2 : ℕ) : ZMod N) := by
    push_cast
    ring
  rw [he, hcast]

-- stage1 aux + claim1 + claim5
theorem aux_coprime_pos {m u : ℕ} (hm : 1 < m) (h : Nat.Coprime m u) : 0 < u := by
  rcases Nat.eq_zero_or_pos u with h0 | h0
  · subst h0
    rw [Nat.Coprime, Nat.gcd_zero_right] at h
    omega
  · exact h0

theorem aux_coprime_shift {p u : ℕ} (c : ℕ) :
    Nat.Coprime (2 * p) (u + 2 * c * p) ↔ Nat.Coprime (2 * p) u := by
  have e : u + 2 * c * p = u + (2 * p) * c := by ring
  rw [e]
  exact Nat.coprime_add_mul_left_right (2 * p) u c

theorem aux_eulerQ_of_not_coprime {m u : ℕ} (h : ¬ Nat.Coprime m u) :
    eulerQ m u = 0 := by
  unfold eulerQ
  rw [if_neg h]

theorem aux_ebit_of_not_coprime {p u : ℕ} (hp0 : 0 < p)
    (h : ¬ Nat.Coprime (2 * p) u) : ebit p u = 0 := by
  unfold ebit
  rw [aux_eulerQ_of_not_coprime h]
  exact if_neg (by omega)

theorem aux_pow_modEq_period {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) {u : ℕ} :
    (u + 2 * p ^ 2) ^ (p - 1) ≡ u ^ (p - 1) [MOD (2 * p) * (2 * p)] := by
  haveI : NeZero ((2 * p) * (2 * p)) := ⟨by have h2 := hp.two_le; positivity⟩
  have hb2 : ((2 * p ^ 2 : ℕ) : ZMod ((2 * p) * (2 * p))) *
      ((2 * p ^ 2 : ℕ) : ZMod ((2 * p) * (2 * p))) = 0 :=
    aux_cast_sq_zero ⟨p ^ 2, by ring⟩
  have hexp := aux_binom_sq_zero (R := ZMod ((2 * p) * (2 * p)))
    (a := (u : ZMod ((2 * p) * (2 * p))))
    (b := ((2 * p ^ 2 : ℕ) : ZMod ((2 * p) * (2 * p)))) (n := p - 2) hb2
  have hpm1 : p - 2 + 1 = p - 1 := by have h2 := hp.two_le; omega
  rw [hpm1] at hexp
  have hterm : ((p - 1 : ℕ) : ZMod ((2 * p) * (2 * p))) *
      (u : ZMod ((2 * p) * (2 * p))) ^ (p - 2) *
      ((2 * p ^ 2 : ℕ) : ZMod ((2 * p) * (2 * p))) = 0 := by
    obtain ⟨k, hk⟩ := aux_odd_prime hp h3
    have h1 : p - 1 = 2 * k := by omega
    have hdvd : (2 * p) * (2 * p) ∣ (p - 1) * u ^ (p - 2) * (2 * p ^ 2) := by
      refine ⟨k * u ^ (p - 2), ?_⟩
      rw [h1]
      ring
    have hcast : (((p - 1) * u ^ (p - 2) * (2 * p ^ 2) : ℕ) :
        ZMod ((2 * p) * (2 * p))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hcast
    push_cast
    exact hcast
  rw [hterm, add_zero] at hexp
  have hcast2 : (((u + 2 * p ^ 2) ^ (p - 1) : ℕ) : ZMod ((2 * p) * (2 * p))) =
      ((u ^ (p - 1) : ℕ) : ZMod ((2 * p) * (2 * p))) := by
    push_cast
    push_cast at hexp
    exact hexp
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast2

theorem aux_q_periodic {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) (u : ℕ) :
    eulerQ (2 * p) (u + 2 * p ^ 2) = eulerQ (2 * p) u := by
  have e : u + 2 * p ^ 2 = u + 2 * p * p := by ring
  by_cases hu : Nat.Coprime (2 * p) u
  · have hshift : Nat.Coprime (2 * p) (u + 2 * p ^ 2) := by
      rw [e]
      exact (aux_coprime_shift p).mpr hu
    have hmodeq := aux_q_modEq_of_pow hp h3 hshift hu
      (aux_pow_modEq_period hp h3)
    have hlt1 := aux_q_lt (m := 2 * p) (by have h2 := hp.two_le; omega) (u + 2 * p ^ 2)
    have hlt2 := aux_q_lt (m := 2 * p) (by have h2 := hp.two_le; omega) u
    have hmodeq' : eulerQ (2 * p) (u + 2 * p ^ 2) % (2 * p) =
        eulerQ (2 * p) u % (2 * p) := hmodeq
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmodeq'
    exact hmodeq'
  · have hshift : ¬ Nat.Coprime (2 * p) (u + 2 * p ^ 2) := by
      rw [e]
      exact mt (aux_coprime_shift p).mp hu
    rw [aux_eulerQ_of_not_coprime hshift, aux_eulerQ_of_not_coprime hu]

theorem prove_claim_1 : claim_1 := by
  intro p hp h3 u
  unfold ebit
  rw [aux_q_periodic hp h3 u]

theorem aux_q_even {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) {u : ℕ}
    (hu : Nat.Coprime (2 * p) u) : Even (eulerQ (2 * p) u) := by
  have h2le := hp.two_le
  have hu0 : 0 < u := aux_coprime_pos (by omega) hu
  have hcopu2 : Nat.Coprime u 2 :=
    (hu.symm).coprime_dvd_right (dvd_mul_right 2 p)
  have huodd : Odd u := by
    rcases Nat.mod_two_eq_zero_or_one u with hmod | hmod
    · exfalso
      have hdvd : 2 ∣ 1 := by
        have hg : Nat.gcd u 2 = 1 := hcopu2
        rw [← hg]
        exact Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hmod) dvd_rfl
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    · exact Nat.odd_iff.mpr hmod
  have hmod4 : u ^ (p - 1) ≡ 1 [MOD 4] := by
    obtain ⟨k, hk⟩ := aux_odd_prime hp h3
    have hpe : p - 1 = 2 * k := by omega
    have hsq : u ^ 2 ≡ 1 [MOD 4] := by
      obtain ⟨m, hm⟩ := huodd
      rw [hm]
      apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' (Nat.one_le_pow 2 (2 * m + 1) (by omega))).mpr
      refine ⟨m * m + m, ?_⟩
      have e : (2 * m + 1) ^ 2 = 4 * (m * m + m) + 1 := by ring
      omega
    rw [hpe, pow_mul]
    simpa using hsq.pow k
  have hcoppu : Nat.Coprime p u :=
    (hu.symm.coprime_dvd_right (dvd_mul_left p 2)).symm
  have hmodp : u ^ (p - 1) ≡ 1 [MOD p] := by
    have h := Nat.ModEq.pow_totient hcoppu.symm
    rw [Nat.totient_prime hp] at h
    exact h
  have hcop4p : Nat.Coprime 4 p := by
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    have hp4 : p = 4 := by omega
    subst hp4
    norm_num at hp
  have hCRT : u ^ (p - 1) ≡ 1 [MOD 4 * p] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop4p).mp ⟨hmod4, hmodp⟩
  have hrepr := aux_q_repr hp h3 hu
  rw [hrepr] at hCRT
  have hdvd : 4 * p ∣ (2 * p) * ((u ^ (p - 1) - 1) / (2 * p)) := by
    have h := (Nat.modEq_iff_dvd' (show (1 : ℕ) ≤ 1 + (2 * p) * ((u ^ (p - 1) - 1) / (2 * p)) by omega)).mp hCRT.symm
    simpa using h
  have hAeven : Even ((u ^ (p - 1) - 1) / (2 * p)) := by
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c, ?_⟩
    have heq : (2 * p) * ((u ^ (p - 1) - 1) / (2 * p)) = (2 * p) * (2 * c) := by
      rw [hc]
      ring
    have hA : (u ^ (p - 1) - 1) / (2 * p) = 2 * c :=
      Nat.mul_left_cancel (by omega) heq
    omega
  unfold eulerQ
  rw [if_pos hu, aux_totient hp h3]
  rw [Nat.even_iff]
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 p)]
  exact Nat.even_iff.mp hAeven

theorem aux_q_shift_modeq {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) {u : ℕ}
    (hu : Nat.Coprime (2 * p) u) (t : ℕ) :
    eulerQ (2 * p) (u + 2 * t * p) ≡
      eulerQ (2 * p) u + t * (p - 1) * u ^ (p - 2) [MOD 2 * p] := by
  have h2le := hp.two_le
  haveI : NeZero ((2 * p) * (2 * p)) := ⟨by positivity⟩
  have hshift : Nat.Coprime (2 * p) (u + 2 * t * p) :=
    (aux_coprime_shift t).mpr hu
  have hb2 : ((2 * t * p : ℕ) : ZMod ((2 * p) * (2 * p))) *
      ((2 * t * p : ℕ) : ZMod ((2 * p) * (2 * p))) = 0 :=
    aux_cast_sq_zero ⟨t ^ 2, by ring⟩
  have hexp := aux_binom_sq_zero (R := ZMod ((2 * p) * (2 * p)))
    (a := (u : ZMod ((2 * p) * (2 * p))))
    (b := ((2 * t * p : ℕ) : ZMod ((2 * p) * (2 * p)))) (n := p - 2) hb2
  have hpm1 : p - 2 + 1 = p - 1 := by omega
  rw [hpm1] at hexp
  have hcast2 : (((u + 2 * t * p) ^ (p - 1) : ℕ) : ZMod ((2 * p) * (2 * p))) =
      ((u ^ (p - 1) + (p - 1) * u ^ (p - 2) * (2 * t * p) : ℕ) :
        ZMod ((2 * p) * (2 * p))) := by
    push_cast
    push_cast at hexp
    rw [hexp]
  have hpow : (u + 2 * t * p) ^ (p - 1) ≡
      u ^ (p - 1) + (p - 1) * u ^ (p - 2) * (2 * t * p) [MOD (2 * p) * (2 * p)] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast2
  have hreprY : u ^ (p - 1) + (p - 1) * u ^ (p - 2) * (2 * t * p) =
      1 + (2 * p) * (((u ^ (p - 1) - 1) / (2 * p)) + t * (p - 1) * u ^ (p - 2)) := by
    conv_lhs => rw [aux_q_repr hp h3 hu]
    ring
  have hres := aux_modEq_div_cancel (m := 2 * p)
    (A := ((u + 2 * t * p) ^ (p - 1) - 1) / (2 * p))
    (B := ((u ^ (p - 1) - 1) / (2 * p)) + t * (p - 1) * u ^ (p - 2))
    (by omega) (aux_q_repr hp h3 hshift) hreprY hpow
  unfold eulerQ
  rw [if_pos hshift, if_pos hu, aux_totient hp h3]
  exact (Nat.mod_modEq _ _).trans
    (hres.trans ((Nat.mod_modEq _ _).add_right _).symm)

theorem aux_q_mul_modeq {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) {u v : ℕ}
    (hu : Nat.Coprime (2 * p) u) (hv : Nat.Coprime (2 * p) v) :
    eulerQ (2 * p) (u * v) ≡ eulerQ (2 * p) u + eulerQ (2 * p) v [MOD 2 * p] := by
  have h2le := hp.two_le
  haveI : NeZero ((2 * p) * (2 * p)) := ⟨by positivity⟩
  have huv : Nat.Coprime (2 * p) (u * v) := hu.mul_right hv
  have hx2 : ((2 * p : ℕ) : ZMod ((2 * p) * (2 * p))) *
      ((2 * p : ℕ) : ZMod ((2 * p) * (2 * p))) = 0 :=
    aux_cast_sq_zero ⟨1, by ring⟩
  have huZ : ((u ^ (p - 1) : ℕ) : ZMod ((2 * p) * (2 * p))) =
      1 + ((2 * p : ℕ) : ZMod ((2 * p) * (2 * p))) *
        (((u ^ (p - 1) - 1) / (2 * p) : ℕ) : ZMod ((2 * p) * (2 * p))) := by
    conv_lhs => rw [aux_q_repr hp h3 hu]
    push_cast
    ring
  have hvZ : ((v ^ (p - 1) : ℕ) : ZMod ((2 * p) * (2 * p))) =
      1 + ((2 * p : ℕ) : ZMod ((2 * p) * (2 * p))) *
        (((v ^ (p - 1) - 1) / (2 * p) : ℕ) : ZMod ((2 * p) * (2 * p))) := by
    conv_lhs => rw [aux_q_repr hp h3 hv]
    push_cast
    ring
  have hprodZ : (((u * v) ^ (p - 1) : ℕ) : ZMod ((2 * p) * (2 * p))) =
      ((1 + (2 * p) * (((u ^ (p - 1) - 1) / (2 * p)) + ((v ^ (p - 1) - 1) / (2 * p))) : ℕ) :
        ZMod ((2 * p) * (2 * p))) := by
    have step1 : (((u * v) ^ (p - 1) : ℕ) : ZMod ((2 * p) * (2 * p))) =
        ((u ^ (p - 1) : ℕ) : ZMod ((2 * p) * (2 * p))) *
        ((v ^ (p - 1) : ℕ) : ZMod ((2 * p) * (2 * p))) := by
      push_cast
      rw [mul_pow]
    rw [step1, huZ, hvZ]
    have e : (1 + ((2 * p : ℕ) : ZMod ((2 * p) * (2 * p))) *
          (((u ^ (p - 1) - 1) / (2 * p) : ℕ) : ZMod ((2 * p) * (2 * p)))) *
        (1 + ((2 * p : ℕ) : ZMod ((2 * p) * (2 * p))) *
          (((v ^ (p - 1) - 1) / (2 * p) : ℕ) : ZMod ((2 * p) * (2 * p)))) =
        1 + ((2 * p : ℕ) : ZMod ((2 * p) * (2 * p))) *
          ((((u ^ (p - 1) - 1) / (2 * p) : ℕ) : ZMod ((2 * p) * (2 * p))) +
           (((v ^ (p - 1) - 1) / (2 * p) : ℕ) : ZMod ((2 * p) * (2 * p)))) +
        (((2 * p : ℕ) : ZMod ((2 * p) * (2 * p))) *
          ((2 * p : ℕ) : ZMod ((2 * p) * (2 * p)))) *
          ((((u ^ (p - 1) - 1) / (2 * p) : ℕ) : ZMod ((2 * p) * (2 * p))) *
           (((v ^ (p - 1) - 1) / (2 * p) : ℕ) : ZMod ((2 * p) * (2 * p)))) := by
      ring
    rw [e, hx2]
    simp
  have hpow : (u * v) ^ (p - 1) ≡
      1 + (2 * p) * (((u ^ (p - 1) - 1) / (2 * p)) + ((v ^ (p - 1) - 1) / (2 * p)))
      [MOD (2 * p) * (2 * p)] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hprodZ
  have hres := aux_modEq_div_cancel (m := 2 * p)
    (A := ((u * v) ^ (p - 1) - 1) / (2 * p))
    (B := ((u ^ (p - 1) - 1) / (2 * p)) + ((v ^ (p - 1) - 1) / (2 * p)))
    (by omega) (aux_q_repr hp h3 huv) rfl hpow
  unfold eulerQ
  rw [if_pos huv, if_pos hu, if_pos hv, aux_totient hp h3]
  exact (Nat.mod_modEq _ _).trans
    (hres.trans ((Nat.mod_modEq _ _).add (Nat.mod_modEq _ _)).symm)

theorem prove_claim_5 : claim_5 := by
  intro p hp h3 u v huv
  have h2le := hp.two_le
  have hu : Nat.Coprime (2 * p) u :=
    (huv.coprime_dvd_left (dvd_mul_right u v)).symm
  have hv : Nat.Coprime (2 * p) v :=
    (huv.coprime_dvd_left (dvd_mul_left v u)).symm
  refine ⟨aux_q_even hp h3 hu, ?_, aux_q_mul_modeq hp h3 hu hv⟩
  intro t
  refine ⟨u ^ (p - 2), ?_, aux_q_shift_modeq hp h3 hu t⟩
  have e : u * u ^ (p - 2) = u ^ (p - 1) := by
    have hpm1 : p - 2 + 1 = p - 1 := by omega
    rw [mul_comm, ← pow_succ, hpm1]
  rw [e]
  have h := Nat.ModEq.pow_totient hu.symm
  rw [aux_totient hp h3] at h
  exact h

-- stage2: claim_6 / claim_7

theorem aux_not_even_and_odd {x : ℕ} (he : Even x) (ho : Odd x) : False := by
  obtain ⟨r, hr⟩ := he
  obtain ⟨k, hk⟩ := ho
  omega

theorem aux_ebit_eq_zero_or_one (p u : ℕ) : ebit p u = 0 ∨ ebit p u = 1 := by
  unfold ebit
  split_ifs <;> simp

theorem aux_ebit_ne_zero_iff {p u : ℕ} : ebit p u ≠ 0 ↔ p ≤ eulerQ (2 * p) u := by
  unfold ebit
  split_ifs with h <;> simp [h]

theorem aux_modEq_add_left_cancel {n a b c : ℕ} (h : a + b ≡ a + c [MOD n]) :
    b ≡ c [MOD n] := by
  have hZ : ((a + b : ℕ) : ZMod n) = ((a + c : ℕ) : ZMod n) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  push_cast at hZ
  have h2 : (b : ZMod n) = (c : ZMod n) := add_left_cancel hZ
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h2

theorem aux_zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

theorem aux_q_injOn {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) {u : ℕ}
    (hu : Nat.Coprime (2 * p) u) :
    Set.InjOn (fun t => eulerQ (2 * p) (u + 2 * t * p)) (Finset.range p) := by
  intro t1 ht1 t2 ht2 heq
  rw [Finset.mem_coe, Finset.mem_range] at ht1 ht2
  have heq' : eulerQ (2 * p) (u + 2 * t1 * p) = eulerQ (2 * p) (u + 2 * t2 * p) := heq
  have h2le := hp.two_le
  haveI : Fact p.Prime := ⟨hp⟩
  have hsh1 := aux_q_shift_modeq hp h3 hu t1
  have hsh2 := aux_q_shift_modeq hp h3 hu t2
  have hmodeq : eulerQ (2 * p) (u + 2 * t1 * p) ≡ eulerQ (2 * p) (u + 2 * t2 * p)
      [MOD 2 * p] := by
    unfold Nat.ModEq
    rw [heq']
  have hsum : eulerQ (2 * p) u + t1 * (p - 1) * u ^ (p - 2)
      ≡ eulerQ (2 * p) u + t2 * (p - 1) * u ^ (p - 2) [MOD 2 * p] :=
    hsh1.symm.trans (hmodeq.trans hsh2)
  have hprod : t1 * (p - 1) * u ^ (p - 2) ≡ t2 * (p - 1) * u ^ (p - 2) [MOD 2 * p] :=
    aux_modEq_add_left_cancel hsum
  have hprodp : t1 * (p - 1) * u ^ (p - 2) ≡ t2 * (p - 1) * u ^ (p - 2) [MOD p] := by
    have hdvd : p ∣ 2 * p := dvd_mul_left p 2
    have hprod_eq : (t1 * (p - 1) * u ^ (p - 2)) % (2 * p)
        = (t2 * (p - 1) * u ^ (p - 2)) % (2 * p) := hprod
    have h1 : (t1 * (p - 1) * u ^ (p - 2)) % p = (t2 * (p - 1) * u ^ (p - 2)) % p := by
      have e1 : (t1 * (p - 1) * u ^ (p - 2)) % p
          = ((t1 * (p - 1) * u ^ (p - 2)) % (2 * p)) % p :=
        (Nat.mod_mod_of_dvd _ hdvd).symm
      have e2 : (t2 * (p - 1) * u ^ (p - 2)) % p
          = ((t2 * (p - 1) * u ^ (p - 2)) % (2 * p)) % p :=
        (Nat.mod_mod_of_dvd _ hdvd).symm
      rw [e1, e2, hprod_eq]
    exact h1
  have hcoppu : Nat.Coprime p u := (hu.symm.coprime_dvd_right (dvd_mul_left p 2)).symm
  have hpdvd : ¬ p ∣ u := (hp.coprime_iff_not_dvd).mp hcoppu
  have hpw : ¬ p ∣ u ^ (p - 2) := by
    intro hd
    exact hpdvd (hp.prime.dvd_of_dvd_pow hd)
  have hwne : ((u ^ (p - 2) : ℕ) : ZMod p) ≠ 0 := by
    intro hz
    exact hpw ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have hpm1ne : (((p - 1 : ℕ)) : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hle := Nat.le_of_dvd (show 0 < p - 1 by omega) hd
    omega
  have hZ : (t1 : ZMod p) * (((p - 1 : ℕ) : ZMod p) * ((u ^ (p - 2) : ℕ) : ZMod p))
      = (t2 : ZMod p) * (((p - 1 : ℕ) : ZMod p) * ((u ^ (p - 2) : ℕ) : ZMod p)) := by
    have hcast : ((t1 * (p - 1) * u ^ (p - 2) : ℕ) : ZMod p)
        = ((t2 * (p - 1) * u ^ (p - 2) : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hprodp
    simp only [Nat.cast_mul, mul_assoc] at hcast
    exact hcast
  have hCne : (((p - 1 : ℕ) : ZMod p) * ((u ^ (p - 2) : ℕ) : ZMod p)) ≠ 0 :=
    mul_ne_zero hpm1ne hwne
  have htZ : (t1 : ZMod p) = (t2 : ZMod p) := mul_right_cancel₀ hCne hZ
  have htmod : t1 % p = t2 % p := (ZMod.natCast_eq_natCast_iff _ _ _).mp htZ
  rwa [Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt ht2] at htmod

theorem prove_claim_6 : claim_6 := by
  intro p hp h3 u hu
  have h2le := hp.two_le
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [Finset.mem_range] at ht
    have hcop : Nat.Coprime (2 * p) (u + 2 * t * p) := (aux_coprime_shift t).mpr hu.symm
    have heven := aux_q_even hp h3 hcop
    have hlt := aux_q_lt (m := 2 * p) (by omega) (u + 2 * t * p)
    obtain ⟨r, hr⟩ := heven
    refine Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
    show 2 * r = eulerQ (2 * p) (u + 2 * t * p)
    omega
  · have hcardR : ((Finset.range p).image (fun l => 2 * l)).card = p := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      have hab' : 2 * a = 2 * b := hab
      omega
    have hcardL : ((Finset.range p).image (fun t => eulerQ (2 * p) (u + 2 * t * p))).card
        = p := by
      rw [Finset.card_image_of_injOn (aux_q_injOn hp h3 hu.symm), Finset.card_range]
    rw [hcardR, hcardL]

theorem prove_claim_7 : claim_7 := by
  intro p hp h3 i hi
  have h2le := hp.two_le
  obtain ⟨k, hk⟩ := aux_odd_prime hp h3
  have hk_eq : (p - 1) / 2 = k := by omega
  by_cases hcop : Nat.Coprime (2 * p) i
  · rw [if_pos hcop.symm, hk_eq]
    have hinj : Set.InjOn (fun t => eulerQ (2 * p) (i + 2 * t * p)) (Finset.range p) :=
      aux_q_injOn hp h3 hcop
    have hsurj : ∀ l ∈ Finset.range p, ∃ t ∈ Finset.range p,
        eulerQ (2 * p) (i + 2 * t * p) / 2 = l := by
      intro l hl
      rw [Finset.mem_range] at hl
      have h6 := prove_claim_6 p hp h3 i hcop.symm
      have hmem : 2 * l ∈ (Finset.range p).image (fun t => eulerQ (2 * p) (i + 2 * t * p)) := by
        rw [h6]
        exact Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr hl, rfl⟩
      obtain ⟨t, ht, htq⟩ := Finset.mem_image.mp hmem
      refine ⟨t, ht, ?_⟩
      have htq' : eulerQ (2 * p) (i + 2 * t * p) = 2 * l := htq
      omega
    have hterm : ∀ t ∈ Finset.range p, (ebit p (i + 2 * t * p) ≠ 0
        ↔ k + 1 ≤ eulerQ (2 * p) (i + 2 * t * p) / 2)
        ∧ eulerQ (2 * p) (i + 2 * t * p) / 2 < p
        ∧ eulerQ (2 * p) (i + 2 * t * p) = 2 * (eulerQ (2 * p) (i + 2 * t * p) / 2) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have hcop' : Nat.Coprime (2 * p) (i + 2 * t * p) := (aux_coprime_shift t).mpr hcop
      have heven := aux_q_even hp h3 hcop'
      obtain ⟨r, hr⟩ := heven
      have hlt := aux_q_lt (m := 2 * p) (by omega) (i + 2 * t * p)
      refine ⟨?_, by omega, by omega⟩
      rw [aux_ebit_ne_zero_iff]
      omega
    have hcard : wtA p i = ((Finset.range p).filter (fun l => k + 1 ≤ l)).card := by
      unfold wtA
      refine Finset.card_bij (fun t _ => eulerQ (2 * p) (i + 2 * t * p) / 2) ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter] at ht ⊢
        obtain ⟨htr, hte⟩ := ht
        have hf := hterm t htr
        exact ⟨Finset.mem_range.mpr hf.2.1, hf.1.mp hte⟩
      · intro t1 ht1 t2 ht2 heq
        rw [Finset.mem_filter] at ht1 ht2
        have hf1 := hterm t1 ht1.1
        have hf2 := hterm t2 ht2.1
        have heq' : eulerQ (2 * p) (i + 2 * t1 * p) / 2
            = eulerQ (2 * p) (i + 2 * t2 * p) / 2 := heq
        have hqeq : eulerQ (2 * p) (i + 2 * t1 * p)
            = eulerQ (2 * p) (i + 2 * t2 * p) := by omega
        exact hinj (Finset.mem_coe.mpr ht1.1) (Finset.mem_coe.mpr ht2.1) hqeq
      · intro l hl
        rw [Finset.mem_filter] at hl
        obtain ⟨hlr, hlk⟩ := hl
        obtain ⟨t, htr, hfl⟩ := hsurj l hlr
        refine ⟨t, ?_, hfl⟩
        rw [Finset.mem_filter]
        have hf := hterm t htr
        exact ⟨htr, hf.1.mpr (by omega)⟩
    rw [hcard]
    have hset : (Finset.range p).filter (fun l => k + 1 ≤ l) = Finset.Ico (k + 1) p := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hset, Nat.card_Ico]
    omega
  · rw [if_neg (fun h => hcop h.symm)]
    unfold wtA
    rw [Finset.filter_false_of_mem]
    · exact Finset.card_empty
    · intro t ht
      have hnc : ¬ Nat.Coprime (2 * p) (i + 2 * t * p) :=
        mt (aux_coprime_shift t).mp hcop
      have hz := aux_ebit_of_not_coprime (p := p) (by omega) hnc
      simp [hz]

-- stage3: claim_8

theorem aux_ebit_ne_zero_coprime {p u : ℕ} (hp : Nat.Prime p)
    (h : ebit p u ≠ 0) : Nat.Coprime (2 * p) u := by
  by_contra hc
  have hle : p ≤ eulerQ (2 * p) u := aux_ebit_ne_zero_iff.mp h
  rw [aux_eulerQ_of_not_coprime hc] at hle
  have hpos := hp.pos
  omega

theorem aux_odd_of_coprime_two {u : ℕ} (h : Nat.Coprime u 2) : Odd u := by
  have hndvd : ¬ 2 ∣ u := (Nat.prime_two.coprime_iff_not_dvd).mp h.symm
  exact ⟨u / 2, by omega⟩

theorem aux_ebit_ne_zero_odd {p u : ℕ} (hp : Nat.Prime p)
    (h : ebit p u ≠ 0) : Odd u := by
  have hcop := aux_ebit_ne_zero_coprime hp h
  have hcop2 : Nat.Coprime u 2 := hcop.symm.coprime_dvd_right (dvd_mul_right 2 p)
  exact aux_odd_of_coprime_two hcop2

theorem aux_pair_not_both {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) (j t : ℕ) :
    ¬ (ebit p (j + t * p) ≠ 0 ∧ ebit p (j + p ^ 2 + t * p) ≠ 0) := by
  intro hboth
  have hodd1 : Odd (j + t * p) := aux_ebit_ne_zero_odd hp hboth.1
  have hodd2 : Odd (j + p ^ 2 + t * p) := aux_ebit_ne_zero_odd hp hboth.2
  have hodd_sq : Odd (p ^ 2) := by
    rw [pow_two]
    exact (aux_odd_prime hp h3).mul (aux_odd_prime hp h3)
  have hshift : Odd (j + p ^ 2 + t * p) ↔ ¬ Odd (j + t * p) := by
    have e : j + p ^ 2 + t * p = (j + t * p) + p ^ 2 := by ring
    rw [e]
    constructor
    · intro ho hodd
      exact aux_not_even_and_odd (hodd.add_odd hodd_sq) ho
    · intro hno
      rcases Nat.even_or_odd (j + t * p) with hev | hod
      · exact hev.add_odd hodd_sq
      · exact absurd hod hno
  exact hshift.mp hodd2 hodd1

theorem aux_pair_sum_ne_zero_iff {p a b : ℕ}
    (hnot : ¬ (ebit p a ≠ 0 ∧ ebit p b ≠ 0)) :
    ((ebit p a : ZMod 2) + (ebit p b : ZMod 2) ≠ 0) ↔
      (ebit p a ≠ 0 ∨ ebit p b ≠ 0) := by
  rcases aux_ebit_eq_zero_or_one p a with ha | ha <;>
    rcases aux_ebit_eq_zero_or_one p b with hb | hb <;> simp_all

theorem aux_wtB_eq_wtC_add_wtD (p j : ℕ) :
    wtB p j = wtC p j + wtD p j := by
  have hext : (Finset.range (2 * p)).filter (fun t => ebit p (j + t * p) ≠ 0) =
      ((Finset.range p).filter (fun t => ebit p (j + t * p) ≠ 0)) ∪
        (((Finset.range p).filter (fun t => ebit p (j + p ^ 2 + t * p) ≠ 0)).image
          (· + p)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro h
      by_cases ht : t < p
      · exact Or.inl ⟨ht, h.2⟩
      · obtain ⟨s, rfl⟩ : ∃ s, t = p + s := ⟨t - p, by omega⟩
        have hs : s < p := by omega
        refine Or.inr ⟨s, ⟨hs, ?_⟩, by omega⟩
        have e : j + p ^ 2 + s * p = j + (p + s) * p := by ring
        rw [e]
        exact h.2
    · intro h
      rcases h with ⟨ht, hP⟩ | ⟨s, ⟨hs, hPs⟩, rfl⟩
      · exact ⟨by omega, hP⟩
      · refine ⟨by omega, ?_⟩
        have e : j + (s + p) * p = j + p ^ 2 + s * p := by ring
        rw [e]
        exact hPs
  have hdisj : Disjoint ((Finset.range p).filter (fun t => ebit p (j + t * p) ≠ 0))
      (((Finset.range p).filter (fun t => ebit p (j + p ^ 2 + t * p) ≠ 0)).image
        (· + p)) := by
    rw [Finset.disjoint_left]
    intro t ht ht2
    rw [Finset.mem_filter, Finset.mem_range] at ht
    rw [Finset.mem_image] at ht2
    obtain ⟨s, hs, hseq⟩ := ht2
    rw [Finset.mem_filter, Finset.mem_range] at hs
    omega
  have hinj : Set.InjOn (· + p) ((Finset.range p).filter
      (fun t => ebit p (j + p ^ 2 + t * p) ≠ 0) : Set ℕ) := by
    intro a _ b _ h
    have h' : a + p = b + p := h
    omega
  unfold wtB wtC wtD
  rw [hext, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]

theorem aux_wtE_eq {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) (j : ℕ) :
    wtE p j = wtC p j + wtD p j := by
  have hext : (Finset.range p).filter
        (fun t => (ebit p (j + t * p) : ZMod 2) +
          (ebit p (j + p ^ 2 + t * p) : ZMod 2) ≠ 0) =
      ((Finset.range p).filter (fun t => ebit p (j + t * p) ≠ 0)) ∪
        ((Finset.range p).filter (fun t => ebit p (j + p ^ 2 + t * p) ≠ 0)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · intro h
      have hiff := aux_pair_sum_ne_zero_iff (p := p) (a := j + t * p)
        (b := j + p ^ 2 + t * p) (aux_pair_not_both hp h3 j t)
      have hdisj := hiff.mp h.2
      rcases hdisj with hP | hQ
      · exact Or.inl ⟨h.1, hP⟩
      · exact Or.inr ⟨h.1, hQ⟩
    · intro h
      have hiff := aux_pair_sum_ne_zero_iff (p := p) (a := j + t * p)
        (b := j + p ^ 2 + t * p) (aux_pair_not_both hp h3 j t)
      rcases h with ⟨ht, hP⟩ | ⟨ht, hQ⟩
      · exact ⟨ht, hiff.mpr (Or.inl hP)⟩
      · exact ⟨ht, hiff.mpr (Or.inr hQ)⟩
  have hdisj : Disjoint ((Finset.range p).filter (fun t => ebit p (j + t * p) ≠ 0))
      ((Finset.range p).filter (fun t => ebit p (j + p ^ 2 + t * p) ≠ 0)) := by
    rw [Finset.disjoint_left]
    intro t ht ht2
    rw [Finset.mem_filter] at ht ht2
    exact aux_pair_not_both hp h3 j t ⟨ht.2, ht2.2⟩
  unfold wtE wtC wtD
  rw [hext, Finset.card_union_of_disjoint hdisj]

theorem aux_wtB_eq_wtA_add (p j : ℕ) :
    wtB p j = wtA p j + wtA p (j + p) := by
  have hext : (Finset.range (2 * p)).filter (fun t => ebit p (j + t * p) ≠ 0) =
      (((Finset.range p).filter (fun s => ebit p (j + 2 * s * p) ≠ 0)).image
        (fun s => 2 * s)) ∪
        (((Finset.range p).filter (fun s => ebit p (j + p + 2 * s * p) ≠ 0)).image
          (fun s => 2 * s + 1)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro h
      rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · refine Or.inl ⟨s, ⟨by omega, ?_⟩, by ring⟩
        have e : j + 2 * s * p = j + (s + s) * p := by ring
        rw [e]
        exact h.2
      · refine Or.inr ⟨s, ⟨by omega, ?_⟩, rfl⟩
        have e : j + p + 2 * s * p = j + (2 * s + 1) * p := by ring
        rw [e]
        exact h.2
    · intro h
      rcases h with ⟨s, ⟨hs, hPs⟩, rfl⟩ | ⟨s, ⟨hs, hPs⟩, rfl⟩
      · exact ⟨by omega, hPs⟩
      · refine ⟨by omega, ?_⟩
        have e : j + (2 * s + 1) * p = j + p + 2 * s * p := by ring
        rw [e]
        exact hPs
  have hdisj : Disjoint
      (((Finset.range p).filter (fun s => ebit p (j + 2 * s * p) ≠ 0)).image
        (fun s => 2 * s))
      (((Finset.range p).filter (fun s => ebit p (j + p + 2 * s * p) ≠ 0)).image
        (fun s => 2 * s + 1)) := by
    rw [Finset.disjoint_left]
    intro t ht ht2
    rw [Finset.mem_image] at ht ht2
    obtain ⟨a, _, ha⟩ := ht
    obtain ⟨b, _, hb⟩ := ht2
    have ha' : 2 * a = t := ha
    have hb' : 2 * b + 1 = t := hb
    omega
  have hinj1 : Set.InjOn (fun s : ℕ => 2 * s)
      (((Finset.range p).filter (fun s => ebit p (j + 2 * s * p) ≠ 0)) : Set ℕ) := by
    intro a _ b _ h
    have h' : 2 * a = 2 * b := h
    omega
  have hinj2 : Set.InjOn (fun s : ℕ => 2 * s + 1)
      (((Finset.range p).filter (fun s => ebit p (j + p + 2 * s * p) ≠ 0)) : Set ℕ) := by
    intro a _ b _ h
    have h' : 2 * a + 1 = 2 * b + 1 := h
    omega
  unfold wtB wtA
  rw [hext, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]

theorem aux_wtB_zero {p : ℕ} (hp : Nat.Prime p) : wtB p 0 = 0 := by
  unfold wtB
  rw [Finset.filter_false_of_mem]
  · exact Finset.card_empty
  · intro t _ ht
    simp only [zero_add] at ht
    have hcop := aux_ebit_ne_zero_coprime hp ht
    have hdvd : p ∣ Nat.gcd (2 * p) (t * p) :=
      Nat.dvd_gcd (dvd_mul_left p 2) (dvd_mul_left p t)
    have h1 : Nat.gcd (2 * p) (t * p) = 1 := hcop
    rw [h1] at hdvd
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have h2le := hp.two_le
    omega

theorem aux_coprime_two_mul_iff_odd {p x : ℕ} (hp : Nat.Prime p) (hx : ¬ p ∣ x) :
    Nat.Coprime x (2 * p) ↔ Odd x := by
  have hxp : Nat.Coprime x p ↔ ¬ p ∣ x := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd
  have hx2 : Nat.Coprime x 2 ↔ Odd x := by
    constructor
    · exact aux_odd_of_coprime_two
    · intro ho
      have hndvd : ¬ 2 ∣ x := by
        obtain ⟨k, hk⟩ := ho
        intro hd
        omega
      exact ((Nat.prime_two.coprime_iff_not_dvd).mpr hndvd).symm
  rw [Nat.coprime_mul_iff_right, hx2, hxp]
  exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩

theorem prove_claim_8 : claim_8 := by
  intro p hp h3 j hj
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact aux_wtB_eq_wtC_add_wtD p j
  · rw [aux_wtB_eq_wtC_add_wtD p j, aux_wtE_eq hp h3 j]
  · intro hj0
    rw [hj0]
    exact aux_wtB_zero hp
  · intro hj1
    rw [aux_wtB_eq_wtA_add p j]
    have hj_ndvd : ¬ p ∣ j := by
      intro hd
      have hle := Nat.le_of_dvd (by omega) hd
      omega
    have hjp_ndvd : ¬ p ∣ (j + p) := by
      intro hd
      obtain ⟨c, hc⟩ := hd
      have hc0 : c ≠ 0 := by
        rintro rfl
        simp only [mul_zero] at hc
        omega
      obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
      apply hj_ndvd
      refine ⟨d, ?_⟩
      have e : p * (d + 1) = p * d + p := by ring
      omega
    have h1 := prove_claim_7 p hp h3 j (by omega)
    have h2 := prove_claim_7 p hp h3 (j + p) (by omega)
    rcases Nat.even_or_odd j with hev | hodd
    · have hodd2 : Odd (j + p) := hev.add_odd (aux_odd_prime hp h3)
      have hnc1 : ¬ Nat.Coprime j (2 * p) := fun hc =>
        (fun ho => aux_not_even_and_odd hev ho)
          ((aux_coprime_two_mul_iff_odd hp hj_ndvd).mp hc)
      have hcp2 : Nat.Coprime (j + p) (2 * p) :=
        (aux_coprime_two_mul_iff_odd hp hjp_ndvd).mpr hodd2
      rw [h1, h2, if_neg hnc1, if_pos hcp2, zero_add]
    · have heven2 : Even (j + p) := hodd.add_odd (aux_odd_prime hp h3)
      have hcp1 : Nat.Coprime j (2 * p) :=
        (aux_coprime_two_mul_iff_odd hp hj_ndvd).mpr hodd
      have hnc2 : ¬ Nat.Coprime (j + p) (2 * p) := fun hc =>
        (fun ho => aux_not_even_and_odd heven2 ho)
          ((aux_coprime_two_mul_iff_odd hp hjp_ndvd).mp hc)
      rw [h1, h2, if_pos hcp1, if_neg hnc2, add_zero]

--TAIL--


theorem aux_exp_eq {p j l j' l' : ℕ} (hj : j < p) (hj' : j' < p)
    (h : j + l * p = j' + l' * p) : j = j' ∧ l = l' := by
  have hmod : j = j' := by
    have hh := congrArg (fun x : ℕ => x % p) h
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at hh
    exact hh
  refine ⟨hmod, ?_⟩
  subst hmod
  have h2 : l * p = l' * p := Nat.add_left_cancel h
  exact Nat.mul_right_cancel (by omega : 0 < p) h2

theorem aux_coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (ZMod 2)) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simp only [← Polynomial.lcoeff_apply]
  exact map_sum (Polynomial.lcoeff (ZMod 2) n) f s

theorem aux_monomial_add (n : ℕ) (a b : ZMod 2) :
    Polynomial.monomial n (a + b) = Polynomial.monomial n a + Polynomial.monomial n b := by
  ext k
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Polynomial.coeff_add]
  split_ifs <;> simp_all

theorem aux_coeff_double {p : ℕ} (c : ℕ → ℕ → ZMod 2) {j l : ℕ} (hj : j < p) (hl : l < p) :
    (∑ j' ∈ Finset.range p, ∑ l' ∈ Finset.range p,
      Polynomial.monomial (j' + l' * p) (c j' l')).coeff (j + l * p) = c j l := by
  rw [aux_coeff_finset_sum]
  refine (Finset.sum_eq_single j ?_ ?_).trans ?_
  · intro j' hj' hne
    rw [aux_coeff_finset_sum]
    apply Finset.sum_eq_zero
    intro l' hl'
    rw [Finset.mem_range] at hj' hl'
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [if_neg]
    intro hexp
    exact hne (aux_exp_eq hj' hj hexp).1
  · intro hnot
    rw [Finset.mem_range] at hnot
    exact absurd hj hnot
  · -- remaining: inner sum at j
    rw [aux_coeff_finset_sum]
    refine (Finset.sum_eq_single l ?_ ?_).trans ?_
    · intro l' hl' hne
      rw [Finset.mem_range] at hl'
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
      rw [if_neg]
      intro hexp
      exact hne (aux_exp_eq hj hj hexp).2
    · intro hnot
      rw [Finset.mem_range] at hnot
      exact absurd hl hnot
    · simp only [Polynomial.coeff_monomial, Finsupp.single_apply, if_true]

theorem aux_coeff_phi3_of_mem {p l : ℕ} (hl : l < p) :
    (phi3 p).coeff (l * p) = 1 := by
  unfold phi3
  rw [aux_coeff_finset_sum]
  refine (Finset.sum_eq_single l ?_ ?_).trans ?_
  · intro l' hl' hne
    rw [Finset.mem_range] at hl'
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [if_neg]
    intro hexp
    apply hne
    by_cases hp0 : p = 0
    · subst hp0; omega
    · exact Nat.mul_right_cancel (Nat.pos_of_ne_zero hp0) hexp
  · intro hnot
    rw [Finset.mem_range] at hnot
    exact absurd hl hnot
  · simp

theorem aux_coeff_phi3_of_not {p m : ℕ} (hm : ∀ l ∈ Finset.range p, m ≠ l * p) :
    (phi3 p).coeff m = 0 := by
  unfold phi3
  rw [aux_coeff_finset_sum]
  apply Finset.sum_eq_zero
  intro l hl
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [if_neg]
  exact fun hexp => hm l hl hexp.symm
noncomputable def auxFoldPoly (p : ℕ) (s : ℕ → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ j ∈ Finset.range p, ∑ l ∈ Finset.range p,
    Polynomial.monomial (j + l * p) (s (j + l * p) + s (j + p ^ 2 + l * p))

noncomputable def auxHighPoly (p : ℕ) (s : ℕ → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ j ∈ Finset.range p, ∑ l ∈ Finset.range p,
    Polynomial.monomial (j + l * p) (s (j + p ^ 2 + l * p))

theorem aux_sum_range_mul {M : Type*} [AddCommMonoid M] (p : ℕ) (f : ℕ → M) :
    ∑ n ∈ Finset.range (p * p), f n = ∑ l ∈ Finset.range p, ∑ j ∈ Finset.range p, f (j + l * p) := by
  have hp0_or : p = 0 ∨ 0 < p := by omega
  rcases hp0_or with rfl | hp0
  · simp
  · rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun a _ => a.2 + a.1 * p) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at ha
      rw [Finset.mem_range]
      calc a.2 + a.1 * p < p + a.1 * p := Nat.add_lt_add_right ha.2 _
        _ = (a.1 + 1) * p := by ring
        _ ≤ p * p := Nat.mul_le_mul (by omega) (le_refl p)
    · intro a₁ ha₁ a₂ ha₂ hab
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at ha₁ ha₂
      have h := aux_exp_eq ha₁.2 ha₂.2 hab
      exact Prod.ext h.2 h.1
    · intro n hn
      rw [Finset.mem_range] at hn
      refine ⟨(n / p, n % p), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        constructor
        · rw [Nat.div_lt_iff_lt_mul hp0]
          calc n < p * p := hn
            _ = p * p := rfl
        · exact Nat.mod_lt n hp0
      · show n % p + n / p * p = n
        rw [mul_comm (n / p) p]
        exact Nat.mod_add_div n p
    · intro a ha
      rfl

theorem aux_phi3_dvd (p : ℕ) : phi3 p ∣ Polynomial.X ^ (p ^ 2) - 1 := by
  refine ⟨Polynomial.X ^ p - 1, ?_⟩
  have hphi : phi3 p = ∑ l ∈ Finset.range p, (Polynomial.X ^ p) ^ l := by
    unfold phi3
    apply Finset.sum_congr rfl
    intro l _
    rw [← Polynomial.X_pow_eq_monomial, ← pow_mul, mul_comm l p]
  rw [hphi, geom_sum_mul, ← pow_mul, pow_two p]

theorem aux_phi3_natDegree {p : ℕ} (hp : 0 < p) : (phi3 p).natDegree = (p - 1) * p := by
  apply le_antisymm
  · unfold phi3
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
    intro l hl
    rw [Finset.mem_range] at hl
    calc (Polynomial.monomial (l * p) (1 : ZMod 2)).natDegree ≤ l * p :=
          Polynomial.natDegree_monomial_le _
      _ ≤ (p - 1) * p := Nat.mul_le_mul (by omega) (le_refl p)
  · have hcoeff : (phi3 p).coeff ((p - 1) * p) = 1 :=
      aux_coeff_phi3_of_mem (p := p) (l := p - 1) (by omega)
    exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)

theorem aux_phi3_ne_zero {p : ℕ} (hp : 0 < p) : phi3 p ≠ 0 := by
  intro h
  have hcoeff : (phi3 p).coeff ((p - 1) * p) = 1 :=
    aux_coeff_phi3_of_mem (p := p) (l := p - 1) (by omega)
  rw [h] at hcoeff
  simp at hcoeff

theorem aux_seqPoly_eq {p : ℕ} (hp : 0 < p) (s : ℕ → ZMod 2) :
    seqPoly (2 * p ^ 2) s =
      auxFoldPoly p s + (Polynomial.X ^ (p ^ 2) - 1) * auxHighPoly p s := by
  have hsplit : seqPoly (2 * p ^ 2) s =
      (∑ n ∈ Finset.range (p ^ 2), Polynomial.monomial n (s n)) +
      (∑ n ∈ Finset.range (p ^ 2), Polynomial.monomial (p ^ 2 + n) (s (p ^ 2 + n))) := by
    unfold seqPoly
    have h2 : 2 * p ^ 2 = p ^ 2 + p ^ 2 := by ring
    rw [h2, Finset.sum_range_add]
  have hpp : p ^ 2 = p * p := pow_two p
  have hLow : (∑ n ∈ Finset.range (p ^ 2), Polynomial.monomial n (s n)) =
      ∑ j ∈ Finset.range p, ∑ l ∈ Finset.range p,
        Polynomial.monomial (j + l * p) (s (j + l * p)) := by
    rw [hpp, aux_sum_range_mul, Finset.sum_comm]
  have hHighSum : (∑ n ∈ Finset.range (p ^ 2), Polynomial.monomial (p ^ 2 + n) (s (p ^ 2 + n))) =
      ∑ j ∈ Finset.range p, ∑ l ∈ Finset.range p,
        Polynomial.monomial (p ^ 2 + (j + l * p)) (s (j + p ^ 2 + l * p)) := by
    rw [hpp, aux_sum_range_mul, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    exact congrArg _ (congrArg s (by ring))
  have hFold : auxFoldPoly p s =
      (∑ j ∈ Finset.range p, ∑ l ∈ Finset.range p,
        Polynomial.monomial (j + l * p) (s (j + l * p))) +
      (∑ j ∈ Finset.range p, ∑ l ∈ Finset.range p,
        Polynomial.monomial (j + l * p) (s (j + p ^ 2 + l * p))) := by
    unfold auxFoldPoly
    simp only [aux_monomial_add, Finset.sum_add_distrib]
  have hXHigh : Polynomial.X ^ (p ^ 2) * auxHighPoly p s =
      ∑ j ∈ Finset.range p, ∑ l ∈ Finset.range p,
        Polynomial.monomial (p ^ 2 + (j + l * p)) (s (j + p ^ 2 + l * p)) := by
    unfold auxHighPoly
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Polynomial.X_pow_mul_monomial]
    have hexp : j + l * p + p ^ 2 = p ^ 2 + (j + l * p) := by ring
    rw [hexp]
  rw [hsplit, hLow, hHighSum, hFold, sub_mul, one_mul, hXHigh]
  unfold auxHighPoly
  abel

theorem aux_phi_mul_sum {p : ℕ} (d : ℕ → ZMod 2) :
    phi3 p * (∑ j ∈ Finset.range p, Polynomial.monomial j (d j)) =
      ∑ j ∈ Finset.range p, ∑ l ∈ Finset.range p,
        Polynomial.monomial (j + l * p) (d j) := by
  have step1 : phi3 p * (∑ j ∈ Finset.range p, Polynomial.monomial j (d j)) =
      ∑ l ∈ Finset.range p, ∑ j ∈ Finset.range p,
        Polynomial.monomial (l * p) (1 : ZMod 2) * Polynomial.monomial j (d j) := by
    unfold phi3
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.mul_sum]
  rw [step1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [Polynomial.monomial_mul_monomial]
  simp only [one_mul]
  have hexp : l * p + j = j + l * p := by ring
  rw [hexp]

theorem aux_poly_eq_sum_monomial {p : ℕ} {Q : Polynomial (ZMod 2)}
    (hQ : Q.natDegree < p) :
    Q = ∑ j ∈ Finset.range p, Polynomial.monomial j (Q.coeff j) := by
  calc Q = ∑ j ∈ Finset.range p, Polynomial.C (Q.coeff j) * Polynomial.X ^ j :=
        Polynomial.as_sum_range_C_mul_X_pow' Q hQ
    _ = ∑ j ∈ Finset.range p, Polynomial.monomial j (Q.coeff j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Polynomial.C_mul_X_pow_eq_monomial]

theorem aux_coeff_fold {p : ℕ} (s : ℕ → ZMod 2) {j l : ℕ} (hj : j < p) (hl : l < p) :
    (auxFoldPoly p s).coeff (j + l * p) =
      s (j + l * p) + s (j + p ^ 2 + l * p) := by
  unfold auxFoldPoly
  exact aux_coeff_double (fun j l => s (j + l * p) + s (j + p ^ 2 + l * p)) hj hl

theorem aux_fold_natDegree_lt {p : ℕ} (hp : 0 < p) (s : ℕ → ZMod 2) :
    (auxFoldPoly p s).natDegree < p ^ 2 := by
  have hle : (auxFoldPoly p s).natDegree ≤ p ^ 2 - 1 := by
    unfold auxFoldPoly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
    intro j hj
    rw [Finset.mem_range] at hj
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
    intro l hl
    rw [Finset.mem_range] at hl
    refine le_trans (Polynomial.natDegree_monomial_le _) ?_
    have hmul : l * p ≤ (p - 1) * p := Nat.mul_le_mul (by omega) (le_refl p)
    have hde : (p - 1) * p + p = p ^ 2 := by
      have h1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp
      calc (p - 1) * p + p = ((p - 1) + 1) * p := by ring
        _ = p * p := by rw [h1]
        _ = p ^ 2 := by rw [pow_two]
    omega
  have hp2 : 0 < p ^ 2 := by positivity
  omega

theorem aux_wtV_eq_zero_of_forall {p : ℕ} (s : ℕ → ZMod 2) (j : ℕ)
    (h : ∀ l : ℕ, l < p → s (j + l * p) + s (j + p ^ 2 + l * p) = 0) :
    wtV p s j = 0 := by
  unfold wtV
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro l hl
  simp only [Finset.mem_range] at hl
  rw [h l hl]
  exact not_not_intro rfl

theorem aux_forall_of_wtV_eq_zero {p : ℕ} (s : ℕ → ZMod 2) (j : ℕ)
    (h : wtV p s j = 0) : ∀ l : ℕ, l < p → s (j + l * p) + s (j + p ^ 2 + l * p) = 0 := by
  intro l hl
  by_contra hne
  have hmem : l ∈ (Finset.range p).filter
      (fun l => s (j + l * p) + s (j + p ^ 2 + l * p) ≠ 0) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hl, hne⟩
  have hcardpos : 0 < wtV p s j := by
    unfold wtV
    exact Finset.card_pos.mpr ⟨l, hmem⟩
  omega

theorem aux_wtV_eq_p_of_forall {p : ℕ} (s : ℕ → ZMod 2) (j : ℕ)
    (h : ∀ l : ℕ, l < p → s (j + l * p) + s (j + p ^ 2 + l * p) ≠ 0) :
    wtV p s j = p := by
  unfold wtV
  have hfilter : (Finset.range p).filter
      (fun l => s (j + l * p) + s (j + p ^ 2 + l * p) ≠ 0) = Finset.range p := by
    apply Finset.filter_true_of_mem
    intro l hl
    simp only [Finset.mem_range] at hl
    exact h l hl
  rw [hfilter, Finset.card_range]

theorem aux_forall_of_wtV_eq_p {p : ℕ} (s : ℕ → ZMod 2) (j : ℕ)
    (h : wtV p s j = p) : ∀ l : ℕ, l < p → s (j + l * p) + s (j + p ^ 2 + l * p) ≠ 0 := by
  intro l hl hzero
  have hfilter : (Finset.range p).filter
      (fun l => s (j + l * p) + s (j + p ^ 2 + l * p) ≠ 0) = Finset.range p := by
    have hsub : (Finset.range p).filter
        (fun l => s (j + l * p) + s (j + p ^ 2 + l * p) ≠ 0) ⊆ Finset.range p :=
      Finset.filter_subset _ _
    have hcardle : (Finset.range p).card ≤
        ((Finset.range p).filter
          (fun l => s (j + l * p) + s (j + p ^ 2 + l * p) ≠ 0)).card := by
      rw [Finset.card_range]
      unfold wtV at h
      rw [h]
    exact Finset.eq_of_subset_of_card_le hsub hcardle
  have hmem : l ∈ (Finset.range p).filter
      (fun l => s (j + l * p) + s (j + p ^ 2 + l * p) ≠ 0) := by
    rw [hfilter, Finset.mem_range]
    exact hl
  rw [Finset.mem_filter] at hmem
  exact hmem.2 hzero

theorem prove_claim_4 : claim_4 := by
  intro p hp h3 s
  have hp0 : 0 < p := by omega
  constructor
  · intro hdivS
    have hterm : phi3 p ∣ (Polynomial.X ^ (p ^ 2) - 1) * auxHighPoly p s :=
      dvd_mul_of_dvd_left (aux_phi3_dvd p) _
    have hfold_dvd : phi3 p ∣ auxFoldPoly p s := by
      obtain ⟨Q, hQ⟩ := hdivS
      obtain ⟨Q2, hQ2⟩ := hterm
      refine ⟨Q - Q2, ?_⟩
      calc auxFoldPoly p s =
            seqPoly (2 * p ^ 2) s -
              (Polynomial.X ^ (p ^ 2) - 1) * auxHighPoly p s := by
            rw [aux_seqPoly_eq hp0 s]
            abel
        _ = phi3 p * Q - phi3 p * Q2 := by rw [hQ, hQ2]
        _ = phi3 p * (Q - Q2) := by rw [mul_sub]
    obtain ⟨Q, hQ⟩ := hfold_dvd
    intro j hj
    by_cases hQ0 : Q = 0
    · left
      apply aux_wtV_eq_zero_of_forall
      intro l hl
      have hc := aux_coeff_fold s hj hl
      have hcoeff0 : (auxFoldPoly p s).coeff (j + l * p) = 0 := by
        rw [hQ, hQ0]
        simp
      rw [hcoeff0] at hc
      exact hc.symm
    · have hQdeg : Q.natDegree < p := by
        have hdeg : (auxFoldPoly p s).natDegree = (p - 1) * p + Q.natDegree := by
          rw [hQ, Polynomial.natDegree_mul (aux_phi3_ne_zero hp0) hQ0,
            aux_phi3_natDegree hp0]
        have hlt := aux_fold_natDegree_lt hp0 s
        have hde : (p - 1) * p + p = p ^ 2 := by
          have h1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp0
          calc (p - 1) * p + p = ((p - 1) + 1) * p := by ring
            _ = p * p := by rw [h1]
            _ = p ^ 2 := by rw [pow_two]
        omega
      have hFoldEq : auxFoldPoly p s =
          ∑ j' ∈ Finset.range p, ∑ l' ∈ Finset.range p,
            Polynomial.monomial (j' + l' * p) (Q.coeff j') := by
        calc auxFoldPoly p s = phi3 p * Q := hQ
          _ = phi3 p * (∑ j ∈ Finset.range p,
                Polynomial.monomial j (Q.coeff j)) :=
              congrArg (fun T => phi3 p * T) (aux_poly_eq_sum_monomial hQdeg)
          _ = ∑ j' ∈ Finset.range p, ∑ l' ∈ Finset.range p,
                Polynomial.monomial (j' + l' * p) (Q.coeff j') :=
              aux_phi_mul_sum _
      have hcc : ∀ l : ℕ, l < p →
          s (j + l * p) + s (j + p ^ 2 + l * p) = Q.coeff j := by
        intro l hl
        have hc1 := aux_coeff_fold s hj hl
        have hc2 : (∑ j' ∈ Finset.range p, ∑ l' ∈ Finset.range p,
            Polynomial.monomial (j' + l' * p) (Q.coeff j')).coeff (j + l * p) =
            Q.coeff j :=
          aux_coeff_double (fun j l => Q.coeff j) hj hl
        rw [hFoldEq] at hc1
        rw [← hc1]
        exact hc2
      rcases aux_zmod2_eq_zero_or_one (Q.coeff j) with h0 | h1
      · left
        apply aux_wtV_eq_zero_of_forall
        intro l hl
        rw [hcc l hl, h0]
      · right
        apply aux_wtV_eq_p_of_forall
        intro l hl
        rw [hcc l hl, h1]
        exact one_ne_zero
  · intro hwt
    have hterm : phi3 p ∣ (Polynomial.X ^ (p ^ 2) - 1) * auxHighPoly p s :=
      dvd_mul_of_dvd_left (aux_phi3_dvd p) _
    have hcd : ∀ j : ℕ, j < p → ∀ l : ℕ, l < p →
        s (j + l * p) + s (j + p ^ 2 + l * p) =
          (if wtV p s j = p then (1 : ZMod 2) else 0) := by
      intro j hj l hl
      rcases hwt j hj with h0 | hp_eq
      · have hne : wtV p s j ≠ p := by
          rw [h0]
          omega
        rw [if_neg hne]
        exact aux_forall_of_wtV_eq_zero s j h0 l hl
      · rw [if_pos hp_eq]
        have hne := aux_forall_of_wtV_eq_p s j hp_eq l hl
        rcases aux_zmod2_eq_zero_or_one
            (s (j + l * p) + s (j + p ^ 2 + l * p)) with hz | ho
        · exact absurd hz hne
        · exact ho
    have hfold_dvd : phi3 p ∣ auxFoldPoly p s := by
      refine ⟨∑ j ∈ Finset.range p, Polynomial.monomial j
        (if wtV p s j = p then (1 : ZMod 2) else 0), ?_⟩
      rw [aux_phi_mul_sum]
      unfold auxFoldPoly
      apply Finset.sum_congr rfl
      intro j hjmem
      apply Finset.sum_congr rfl
      intro l hlmem
      rw [Finset.mem_range] at hjmem hlmem
      rw [hcd j hjmem l hlmem]
    rw [aux_seqPoly_eq hp0 s]
    exact dvd_add hfold_dvd hterm

theorem aux_exp_eq_U {p i t i' t' : ℕ} (hi : i < 2 * p) (hi' : i' < 2 * p)
    (h : i + 2 * t * p = i' + 2 * t' * p) : i = i' ∧ t = t' := by
  have e1 : (i + 2 * t * p) % (2 * p) = i := by
    have he : 2 * t * p = t * (2 * p) := by ring
    rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have e2 : (i' + 2 * t' * p) % (2 * p) = i' := by
    have he : 2 * t' * p = t' * (2 * p) := by ring
    rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi']
  have hmod : i = i' := by
    have hh := congrArg (fun x : ℕ => x % (2 * p)) h
    rw [e1, e2] at hh
    exact hh
  refine ⟨hmod, ?_⟩
  subst hmod
  have h2 : 2 * t * p = 2 * t' * p := Nat.add_left_cancel h
  have hpos : 0 < 2 * p := by omega
  apply Nat.mul_right_cancel hpos
  calc t * (2 * p) = 2 * t * p := by ring
    _ = 2 * t' * p := h2
    _ = t' * (2 * p) := by ring

theorem aux_coeff_double_U {p : ℕ} (c : ℕ → ℕ → ZMod 2) {i t : ℕ}
    (hi : i < 2 * p) (ht : t < p) :
    (∑ i' ∈ Finset.range (2 * p), ∑ t' ∈ Finset.range p,
      Polynomial.monomial (i' + 2 * t' * p) (c i' t')).coeff (i + 2 * t * p) = c i t := by
  rw [aux_coeff_finset_sum]
  refine (Finset.sum_eq_single i ?_ ?_).trans ?_
  · intro i' hi' hne
    rw [aux_coeff_finset_sum]
    apply Finset.sum_eq_zero
    intro t' ht'
    rw [Finset.mem_range] at hi' ht'
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [if_neg]
    intro hexp
    exact hne (aux_exp_eq_U hi' hi hexp).1
  · intro hnot
    rw [Finset.mem_range] at hnot
    exact absurd hi hnot
  · rw [aux_coeff_finset_sum]
    refine (Finset.sum_eq_single t ?_ ?_).trans ?_
    · intro t' ht' hne
      rw [Finset.mem_range] at ht'
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
      rw [if_neg]
      intro hexp
      exact hne (aux_exp_eq_U hi hi hexp).2
    · intro hnot
      rw [Finset.mem_range] at hnot
      exact absurd ht hnot
    · simp only [Polynomial.coeff_monomial, Finsupp.single_apply, if_true]

theorem aux_phi3_sq (p : ℕ) :
    (phi3 p) ^ 2 = ∑ t ∈ Finset.range p, Polynomial.monomial (2 * t * p) (1 : ZMod 2) := by
  unfold phi3
  rw [sum_pow_char]
  apply Finset.sum_congr rfl
  intro t _
  rw [Polynomial.monomial_pow]
  simp only [one_pow]
  congr 1
  ring

theorem aux_phi3_sq_mul_sum {p : ℕ} (d : ℕ → ZMod 2) :
    (phi3 p) ^ 2 * (∑ i ∈ Finset.range (2 * p), Polynomial.monomial i (d i)) =
      ∑ i ∈ Finset.range (2 * p), ∑ t ∈ Finset.range p,
        Polynomial.monomial (i + 2 * t * p) (d i) := by
  have step1 : (phi3 p) ^ 2 * (∑ i ∈ Finset.range (2 * p), Polynomial.monomial i (d i)) =
      ∑ t ∈ Finset.range p, ∑ i ∈ Finset.range (2 * p),
        Polynomial.monomial (2 * t * p) (1 : ZMod 2) * Polynomial.monomial i (d i) := by
    rw [aux_phi3_sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.mul_sum]
  rw [step1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro t _
  rw [Polynomial.monomial_mul_monomial]
  simp only [one_mul]
  have hexp : 2 * t * p + i = i + 2 * t * p := by ring
  rw [hexp]

theorem aux_exp_eq_gen {b j l j' l' : ℕ} (hj : j < b) (hj' : j' < b) (hb : 0 < b)
    (h : j + l * b = j' + l' * b) : j = j' ∧ l = l' := by
  have hmod : j = j' := by
    have hh := congrArg (fun x : ℕ => x % b) h
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at hh
    exact hh
  refine ⟨hmod, ?_⟩
  subst hmod
  have h2 : l * b = l' * b := Nat.add_left_cancel h
  exact Nat.mul_right_cancel hb h2

theorem aux_sum_range_mul_gen {M : Type*} [AddCommMonoid M] {a b : ℕ} (hb : 0 < b)
    (f : ℕ → M) :
    ∑ n ∈ Finset.range (a * b), f n = ∑ l ∈ Finset.range a, ∑ j ∈ Finset.range b, f (j + l * b) := by
  have ha0_or : a = 0 ∨ 0 < a := by omega
  rcases ha0_or with rfl | ha0
  · simp
  · rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun x _ => x.2 + x.1 * b) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
      rw [Finset.mem_range]
      calc x.2 + x.1 * b < b + x.1 * b := Nat.add_lt_add_right hx.2 _
        _ = (x.1 + 1) * b := by ring
        _ ≤ a * b := Nat.mul_le_mul (by omega) (le_refl b)
    · intro x₁ hx₁ x₂ hx₂ hxx
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx₁ hx₂
      have h := aux_exp_eq_gen hx₁.2 hx₂.2 hb hxx
      exact Prod.ext h.2 h.1
    · intro n hn
      rw [Finset.mem_range] at hn
      refine ⟨(n / b, n % b), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        constructor
        · rw [Nat.div_lt_iff_lt_mul hb]
          exact hn
        · exact Nat.mod_lt n hb
      · show n % b + n / b * b = n
        rw [mul_comm (n / b) b]
        exact Nat.mod_add_div n b
    · intro x _
      rfl

theorem aux_seqPoly_eq_U {p : ℕ} (hp : 0 < p) (s : ℕ → ZMod 2) :
    seqPoly (2 * p ^ 2) s =
      ∑ i ∈ Finset.range (2 * p), ∑ t ∈ Finset.range p,
        Polynomial.monomial (i + 2 * t * p) (s (i + 2 * t * p)) := by
  have hrange : 2 * p ^ 2 = p * (2 * p) := by ring
  unfold seqPoly
  rw [hrange, aux_sum_range_mul_gen (show 0 < 2 * p by omega), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro t _
  have hexp : i + t * (2 * p) = i + 2 * t * p := by ring
  rw [hexp]

theorem aux_coeff_seqPoly_U {p : ℕ} (hp : 0 < p) (s : ℕ → ZMod 2) {i t : ℕ}
    (hi : i < 2 * p) (ht : t < p) :
    (seqPoly (2 * p ^ 2) s).coeff (i + 2 * t * p) = s (i + 2 * t * p) := by
  rw [aux_seqPoly_eq_U hp s]
  exact aux_coeff_double_U (fun i t => s (i + 2 * t * p)) hi ht

theorem aux_seqPoly_natDegree_lt {p : ℕ} (hp : 0 < p) (s : ℕ → ZMod 2) :
    (seqPoly (2 * p ^ 2) s).natDegree < 2 * p ^ 2 := by
  have hle : (seqPoly (2 * p ^ 2) s).natDegree ≤ 2 * p ^ 2 - 1 := by
    unfold seqPoly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
    intro n hn
    rw [Finset.mem_range] at hn
    refine le_trans (Polynomial.natDegree_monomial_le _) ?_
    omega
  have hp2 : 0 < p ^ 2 := by positivity
  omega

theorem aux_wtU_eq_zero_of_forall {p : ℕ} (s : ℕ → ZMod 2) (i : ℕ)
    (h : ∀ t : ℕ, t < p → s (i + 2 * t * p) = 0) :
    wtU p s i = 0 := by
  unfold wtU
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht
  simp only [Finset.mem_range] at ht
  rw [h t ht]
  exact not_not_intro rfl

theorem aux_forall_of_wtU_eq_zero {p : ℕ} (s : ℕ → ZMod 2) (i : ℕ)
    (h : wtU p s i = 0) : ∀ t : ℕ, t < p → s (i + 2 * t * p) = 0 := by
  intro t ht
  by_contra hne
  have hmem : t ∈ (Finset.range p).filter
      (fun t => s (i + 2 * t * p) ≠ 0) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨ht, hne⟩
  have hcardpos : 0 < wtU p s i := by
    unfold wtU
    exact Finset.card_pos.mpr ⟨t, hmem⟩
  omega

theorem aux_wtU_eq_p_of_forall {p : ℕ} (s : ℕ → ZMod 2) (i : ℕ)
    (h : ∀ t : ℕ, t < p → s (i + 2 * t * p) ≠ 0) :
    wtU p s i = p := by
  unfold wtU
  have hfilter : (Finset.range p).filter
      (fun t => s (i + 2 * t * p) ≠ 0) = Finset.range p := by
    apply Finset.filter_true_of_mem
    intro t ht
    simp only [Finset.mem_range] at ht
    exact h t ht
  rw [hfilter, Finset.card_range]

theorem aux_forall_of_wtU_eq_p {p : ℕ} (s : ℕ → ZMod 2) (i : ℕ)
    (h : wtU p s i = p) : ∀ t : ℕ, t < p → s (i + 2 * t * p) ≠ 0 := by
  intro t ht hzero
  have hfilter : (Finset.range p).filter
      (fun t => s (i + 2 * t * p) ≠ 0) = Finset.range p := by
    have hsub : (Finset.range p).filter
        (fun t => s (i + 2 * t * p) ≠ 0) ⊆ Finset.range p :=
      Finset.filter_subset _ _
    have hcardle : (Finset.range p).card ≤
        ((Finset.range p).filter
          (fun t => s (i + 2 * t * p) ≠ 0)).card := by
      rw [Finset.card_range]
      unfold wtU at h
      rw [h]
    exact Finset.eq_of_subset_of_card_le hsub hcardle
  have hmem : t ∈ (Finset.range p).filter
      (fun t => s (i + 2 * t * p) ≠ 0) := by
    rw [hfilter, Finset.mem_range]
    exact ht
  rw [Finset.mem_filter] at hmem
  exact hmem.2 hzero

theorem prove_claim_3 : claim_3 := by
  intro p hp h3 s
  have hp0 : 0 < p := by omega
  constructor
  · intro hdivS
    obtain ⟨Q, hQ⟩ := hdivS
    intro i hi
    by_cases hQ0 : Q = 0
    · left
      apply aux_wtU_eq_zero_of_forall
      intro t ht
      have hc := aux_coeff_seqPoly_U hp0 s hi ht
      have hcoeff0 : (seqPoly (2 * p ^ 2) s).coeff (i + 2 * t * p) = 0 := by
        rw [hQ, hQ0]
        simp
      rw [hcoeff0] at hc
      exact hc.symm
    · have hQdeg : Q.natDegree < 2 * p := by
        have hdeg : (seqPoly (2 * p ^ 2) s).natDegree =
            2 * ((p - 1) * p) + Q.natDegree := by
          rw [hQ, Polynomial.natDegree_mul (pow_ne_zero 2 (aux_phi3_ne_zero hp0)) hQ0,
            Polynomial.natDegree_pow, aux_phi3_natDegree hp0]
        have hlt := aux_seqPoly_natDegree_lt hp0 s
        have hde : 2 * ((p - 1) * p) + 2 * p = 2 * p ^ 2 := by
          have h1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp0
          calc 2 * ((p - 1) * p) + 2 * p = 2 * (((p - 1) + 1) * p) := by ring
            _ = 2 * (p * p) := by rw [h1]
            _ = 2 * p ^ 2 := by ring
        omega
      have hSeqEq : seqPoly (2 * p ^ 2) s =
          ∑ i' ∈ Finset.range (2 * p), ∑ t' ∈ Finset.range p,
            Polynomial.monomial (i' + 2 * t' * p) (Q.coeff i') := by
        calc seqPoly (2 * p ^ 2) s = (phi3 p) ^ 2 * Q := hQ
          _ = (phi3 p) ^ 2 * (∑ i ∈ Finset.range (2 * p),
                Polynomial.monomial i (Q.coeff i)) :=
              congrArg (fun T => (phi3 p) ^ 2 * T) (aux_poly_eq_sum_monomial hQdeg)
          _ = ∑ i' ∈ Finset.range (2 * p), ∑ t' ∈ Finset.range p,
                Polynomial.monomial (i' + 2 * t' * p) (Q.coeff i') :=
              aux_phi3_sq_mul_sum _
      have hcc : ∀ t : ℕ, t < p → s (i + 2 * t * p) = Q.coeff i := by
        intro t ht
        have hc1 := aux_coeff_seqPoly_U hp0 s hi ht
        have hc2 : (∑ i' ∈ Finset.range (2 * p), ∑ t' ∈ Finset.range p,
            Polynomial.monomial (i' + 2 * t' * p) (Q.coeff i')).coeff (i + 2 * t * p) =
            Q.coeff i :=
          aux_coeff_double_U (fun i t => Q.coeff i) hi ht
        rw [hSeqEq] at hc1
        rw [← hc1]
        exact hc2
      rcases aux_zmod2_eq_zero_or_one (Q.coeff i) with h0 | h1
      · left
        apply aux_wtU_eq_zero_of_forall
        intro t ht
        rw [hcc t ht, h0]
      · right
        apply aux_wtU_eq_p_of_forall
        intro t ht
        rw [hcc t ht, h1]
        exact one_ne_zero
  · intro hwt
    have hcd : ∀ i : ℕ, i < 2 * p → ∀ t : ℕ, t < p →
        s (i + 2 * t * p) =
          (if wtU p s i = p then (1 : ZMod 2) else 0) := by
      intro i hi t ht
      rcases hwt i hi with h0 | hp_eq
      · have hne : wtU p s i ≠ p := by
          rw [h0]
          omega
        rw [if_neg hne]
        exact aux_forall_of_wtU_eq_zero s i h0 t ht
      · rw [if_pos hp_eq]
        have hne := aux_forall_of_wtU_eq_p s i hp_eq t ht
        rcases aux_zmod2_eq_zero_or_one (s (i + 2 * t * p)) with hz | ho
        · exact absurd hz hne
        · exact ho
    refine ⟨∑ i ∈ Finset.range (2 * p), Polynomial.monomial i
      (if wtU p s i = p then (1 : ZMod 2) else 0), ?_⟩
    rw [aux_seqPoly_eq_U hp0 s, aux_phi3_sq_mul_sum]
    apply Finset.sum_congr rfl
    intro i himem
    apply Finset.sum_congr rfl
    intro t htmem
    rw [Finset.mem_range] at himem htmem
    rw [hcd i himem t htmem]

end Audit.A2548
