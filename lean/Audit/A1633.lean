import Mathlib

set_option autoImplicit false

namespace Audit.A1633

open Classical

/-- Quadratic character chi of a finite field K: 1 on nonzero squares, -1 on nonsquares, 0 at 0. -/
noncomputable def quadChar {K : Type} [Field K] (x : K) : ℤ :=
  if x = 0 then 0 else if IsSquare x then 1 else -1

/-- Number of solutions x in K of the derivative equation F(x + a) - F(x) = b. -/
noncomputable def diffCount {K : Type} [Field K] [Fintype K] (F : K → K) (a b : K) : ℕ :=
  (Finset.univ.filter (fun x : K => F (x + a) - F x = b)).card

/-- Differential uniformity delta(F) = max { delta_F(a, b) | a in K*, b in K }. -/
noncomputable def diffUniformity {K : Type} [Field K] [Fintype K] (F : K → K) : ℕ :=
  ((Finset.univ.filter (fun a : K => a ≠ 0)) ×ˢ (Finset.univ : Finset K)).sup
    (fun p : K × K => diffCount F p.1 p.2)

/-- A function F over K is almost perfect nonlinear (APN) iff delta(F) = 2. -/
def IsAPN {K : Type} [Field K] [Fintype K] (F : K → K) : Prop :=
  diffUniformity F = 2

/-- Multiplicity omega_i in the differential spectrum of F. -/
noncomputable def diffSpecCount {K : Type} [Field K] [Fintype K] (F : K → K) (i : ℕ) : ℕ :=
  (((Finset.univ.filter (fun a : K => a ≠ 0)) ×ˢ (Finset.univ : Finset K)).filter
    (fun p : K × K => diffCount F p.1 p.2 = i)).card

/-- Simplified multiplicity overline(omega)_i for a power function F. -/
noncomputable def diffSpecPowerCount {K : Type} [Field K] [Fintype K] (F : K → K) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : K => diffCount F 1 b = i)).card

/-- Differential spectrum [omega_0, omega_1, ..., omega_{delta(F)}] of F (Definition 1). -/
noncomputable def diffSpectrum {K : Type} [Field K] [Fintype K] (F : K → K) : List ℕ :=
  List.ofFn (fun i : Fin (diffUniformity F + 1) => diffSpecCount F i.val)

/-- Generalized Ness-Helleseth function f_u(x) = u * x^{d_1} + x^{d_2} with d_1 = (q - 1)/2 - 1, d_2 = q - 2. -/
def genNessHelleseth {K : Type} [Field K] [Fintype K] (u : K) (x : K) : K :=
  u * x ^ ((Fintype.card K - 1) / 2 - 1) + x ^ (Fintype.card K - 2)

/-- Parameter set U_0 = { u in K | chi(u + 1) != chi(u - 1) }. -/
noncomputable def setU0 (K : Type) [Field K] [Fintype K] : Finset K :=
  Finset.univ.filter (fun u : K => quadChar (u + 1) ≠ quadChar (u - 1))

/-- Parameter set U_1 = { u in K | chi(u + 1) = chi(u - 1) }. -/
noncomputable def setU1 (K : Type) [Field K] [Fintype K] : Finset K :=
  Finset.univ.filter (fun u : K => quadChar (u + 1) = quadChar (u - 1))

/-- Parameter set U_{10} = { u in K | chi(u + 1) = chi(u - 1) = -chi(5u + 3) }. -/
noncomputable def setU10 (K : Type) [Field K] [Fintype K] : Finset K :=
  Finset.univ.filter (fun u : K =>
    quadChar (u + 1) = quadChar (u - 1) ∧ quadChar (u + 1) = -quadChar (5 * u + 3))

/-- Parameter set U_{11} = { u in K | chi(u + 1) = chi(u - 1) = -chi(5u - 3) }. -/
noncomputable def setU11 (K : Type) [Field K] [Fintype K] : Finset K :=
  Finset.univ.filter (fun u : K =>
    quadChar (u + 1) = quadChar (u - 1) ∧ quadChar (u + 1) = -quadChar (5 * u - 3))

/-- Parameter set U_{12} = { u in K | chi(u + 1) = chi(u - 1) = chi(5u + 3) = chi(5u - 3) }. -/
noncomputable def setU12 (K : Type) [Field K] [Fintype K] : Finset K :=
  Finset.univ.filter (fun u : K =>
    quadChar (u + 1) = quadChar (u - 1) ∧
    quadChar (u + 1) = quadChar (5 * u + 3) ∧
    quadChar (u + 1) = quadChar (5 * u - 3))

/-- Cyclotomic class C_0 (nonzero squares) and C_1 (nonsquares) in K*. -/
noncomputable def cyclotomicClass (K : Type) [Field K] [Fintype K] (i : Fin 2) : Finset K :=
  if i = 0 then Finset.univ.filter (fun x : K => quadChar x = 1)
  else Finset.univ.filter (fun x : K => quadChar x = -1)

/-- Cyclotomic number (i, j) = |{ (x_i, x_j) in C_i x C_j | x_i + 1 = x_j }|. -/
noncomputable def cyclotomicNumber (K : Type) [Field K] [Fintype K] (i j : Fin 2) : ℕ :=
  ((cyclotomicClass K i ×ˢ cyclotomicClass K j).filter (fun p : K × K => p.1 + 1 = p.2)).card

/-- N_{u,2}(a, b): number of solutions of D_a f_u(x) = b in K \ {0, -a}. -/
noncomputable def diffCountInner {K : Type} [Field K] [Fintype K] (u a b : K) : ℕ :=
  (Finset.univ.filter (fun x : K =>
    x ≠ 0 ∧ x ≠ -a ∧ genNessHelleseth u (x + a) - genNessHelleseth u x = b)).card

/-- Reduced quadratic equations in Table 2 (Cases I, II, III, IV) for b != 0. -/
def redEqCase1 {K : Type} [Field K] (u a b x : K) : Prop :=
  b * x ^ 2 + b * a * x + a * (u + 1) = 0

def redEqCase2 {K : Type} [Field K] (u a b x : K) : Prop :=
  b * x ^ 2 + (a * b - 2 * u) * x - a * (u - 1) = 0

def redEqCase3 {K : Type} [Field K] (u a b x : K) : Prop :=
  b * x ^ 2 + (a * b + 2 * u) * x + a * (u + 1) = 0

def redEqCase4 {K : Type} [Field K] (u a b x : K) : Prop :=
  b * x ^ 2 + b * a * x - a * (u - 1) = 0

/-- Desired solutions for Cases I, II, III, IV in Table 2. -/
def isDesiredCase1 {K : Type} [Field K] (u a b x : K) : Prop :=
  redEqCase1 u a b x ∧ quadChar (x + a) = 1 ∧ quadChar x = 1

def isDesiredCase2 {K : Type} [Field K] (u a b x : K) : Prop :=
  redEqCase2 u a b x ∧ quadChar (x + a) = 1 ∧ quadChar x = -1

def isDesiredCase3 {K : Type} [Field K] (u a b x : K) : Prop :=
  redEqCase3 u a b x ∧ quadChar (x + a) = -1 ∧ quadChar x = 1

def isDesiredCase4 {K : Type} [Field K] (u a b x : K) : Prop :=
  redEqCase4 u a b x ∧ quadChar (x + a) = -1 ∧ quadChar x = -1

/-- Number of desired solutions contributed by Cases I, II, III, IV in Table 2. -/
noncomputable def desiredCountCase1 {K : Type} [Field K] [Fintype K] (u a b : K) : ℕ :=
  (Finset.univ.filter (fun x : K => isDesiredCase1 u a b x)).card

noncomputable def desiredCountCase2 {K : Type} [Field K] [Fintype K] (u a b : K) : ℕ :=
  (Finset.univ.filter (fun x : K => isDesiredCase2 u a b x)).card

noncomputable def desiredCountCase3 {K : Type} [Field K] [Fintype K] (u a b : K) : ℕ :=
  (Finset.univ.filter (fun x : K => isDesiredCase3 u a b x)).card

noncomputable def desiredCountCase4 {K : Type} [Field K] [Fintype K] (u a b : K) : ℕ :=
  (Finset.univ.filter (fun x : K => isDesiredCase4 u a b x)).card

/-- Character sum Gamma_{p,n} = sum_{x in K} chi(x (x + 1) (x + 4)) in Proposition 1. -/
noncomputable def gammaProp1 (K : Type) [Field K] [Fintype K] : ℤ :=
  ∑ x : K, quadChar (x * (x + 1) * (x + 4))

/-- Membership of (p, n, u) in the exceptional set A listed in Table 3. -/
def inTable3 {K : Type} [Field K] (p n : ℕ) (u : K) : Prop :=
  n = 1 ∧ (
    (p = 11 ∧ (u = 5 ∨ u = -5)) ∨
    (p = 19 ∧ (u = 2 ∨ u = -2)) ∨
    (p = 23 ∧ (u = 4 ∨ u = -4)) ∨
    (p = 31 ∧ (u = 10 ∨ u = -10 ∨ u = 13 ∨ u = -13)) ∨
    (p = 47 ∧ (u = 11 ∨ u = -11)) ∨
    (p = 59 ∧ (u = 15 ∨ u = -15)) ∨
    (p = 71 ∧ (u = 13 ∨ u = -13)) ∨
    (p = 83 ∧ (u = 4 ∨ u = -4 ∨ u = 38 ∨ u = -38)) ∨
    (p = 151 ∧ (u = 22 ∨ u = -22)))

/-- T_1(u), T_2(u), and T(u) = T_1(u) + T_2(u) defined in Eqs. (41)-(42) and Corollary 2. -/
noncomputable def countT1 {K : Type} [Field K] [Fintype K] (u : K) : ℕ :=
  (Finset.univ.filter (fun z : K =>
    z ≠ 0 ∧
    quadChar ((u + 1) * z) = -1 ∧
    quadChar (z ^ 2 - 4 * (u + 1) * z) = 1 ∧
    quadChar (z ^ 2 - 4 * z + 4 * u ^ 2) = 1)).card

noncomputable def countT2 {K : Type} [Field K] [Fintype K] (u : K) : ℕ :=
  (Finset.univ.filter (fun z : K =>
    z ≠ 0 ∧
    quadChar ((u + 1) * z) = 1 ∧
    quadChar (z ^ 2 + 4 * (u - 1) * z) = 1 ∧
    quadChar (z ^ 2 - 4 * z + 4 * u ^ 2) = 1)).card

noncomputable def countT {K : Type} [Field K] [Fintype K] (u : K) : ℕ :=
  countT1 u + countT2 u

/-- Quadratic character sums Gamma_0(u), Gamma_1(u), Gamma_2(u) literally as written in Eq. (43). -/
noncomputable def gamma0 {K : Type} [Field K] [Fintype K] (u : K) : ℤ :=
  ∑ x : K, quadChar ((u + 1) * x ^ 3 - 4 * (u + 1) * x ^ 2 + 4 * u ^ 2 * (u + 1))

noncomputable def gamma1 {K : Type} [Field K] [Fintype K] (u : K) : ℤ :=
  ∑ x : K, quadChar ((u + 1) ^ 2 * x ^ 3 + (u ^ 2 - 2 * u - 2) * x ^ 2 + (1 - u ^ 2) * x)

noncomputable def gamma2 {K : Type} [Field K] [Fintype K] (u : K) : ℤ :=
  ∑ x : K, quadChar ((u + 1) * x ^ 3 - 4 * (u + 2) * (u + 1) * x ^ 2 +
    4 * (u + 2) ^ 2 * (u + 1) * x - 16 * u ^ 2 * (u + 1) ^ 2)

/-- Theorem 1 (Zeng et al. 2007): f_u is APN for p^n = 3 (mod 4), p^n >= 7, u in U_{10} cup U_{11}. -/
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → 0 < n → Fintype.card K = p ^ n → p ^ n % 4 = 3 → 7 ≤ p ^ n →
    ∀ u : K, u ∈ setU10 K ∪ setU11 K →
      IsAPN (genNessHelleseth u)

/-- Theorem 2 (Zha 2008): delta(f_u) = 3 for u in U_{12} when p^n = 3 (mod 4), and U_{12} is nonempty for p^n > 19. -/
def claim_2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → 0 < n → Fintype.card K = p ^ n → p ^ n % 4 = 3 →
    (∀ u : K, u ∈ setU12 K → diffUniformity (genNessHelleseth u) = 3) ∧
    (19 < p ^ n → ∃ u : K, u ∈ setU12 K)

/-- Theorem 3: Differential uniformity and simplified differential spectrum of x^{p^n - 2} over F_{p^n} for odd prime p. -/
def claim_3 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → Odd p → 0 < n → Fintype.card K = p ^ n →
    let f : K → K := fun x => x ^ (p ^ n - 2)
    (p = 3 →
      diffUniformity f = 3 ∧
      (diffSpecPowerCount f 0 : ℚ) = ((3 ^ n : ℚ) - 1) / 2 ∧
      diffSpecPowerCount f 1 = 0 ∧
      (diffSpecPowerCount f 2 : ℚ) = ((3 ^ n : ℚ) - 3) / 2 ∧
      diffSpecPowerCount f 3 = 1) ∧
    (p ^ n % 3 = 2 →
      diffUniformity f = 2 ∧
      (diffSpecPowerCount f 0 : ℚ) = ((p ^ n : ℚ) - 1) / 2 ∧
      diffSpecPowerCount f 1 = 1 ∧
      (diffSpecPowerCount f 2 : ℚ) = ((p ^ n : ℚ) - 1) / 2) ∧
    (p ^ n % 3 = 1 →
      diffUniformity f = 4 ∧
      (diffSpecPowerCount f 0 : ℚ) = ((p ^ n : ℚ) + 1) / 2 ∧
      diffSpecPowerCount f 1 = 1 ∧
      (diffSpecPowerCount f 2 : ℚ) = ((p ^ n : ℚ) - 5) / 2 ∧
      diffSpecPowerCount f 3 = 0 ∧
      diffSpecPowerCount f 4 = 1)

/-- Lemma 1: Quadratic character sum of a_2 x^2 + a_1 x + a_0 over F_{p^n} with p odd and a_2 != 0. -/
def claim_4 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → Odd p → 0 < n → Fintype.card K = p ^ n →
    ∀ a2 a1 a0 : K, a2 ≠ 0 →
      let d : K := a1 ^ 2 - 4 * a0 * a2
      ∑ x : K, quadChar (a2 * x ^ 2 + a1 * x + a0) =
        if d ≠ 0 then -quadChar a2 else ((p ^ n : ℤ) - 1) * quadChar a2

/-- Theorem 4 (Weil bound): Character sum bound for a multiplicative character of order m > 1. -/
def claim_5 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n m : ℕ),
    Nat.Prime p → Odd p → 0 < n → Fintype.card K = p ^ n →
    1 < m →
    ∀ (ψ : MulChar K ℂ), orderOf ψ = m →
    ∀ (f : Polynomial K), f.Monic → 0 < f.natDegree →
      (¬ ∃ g : Polynomial K, f = g ^ m) →
    ∀ a : K,
      let d : ℕ := (f.map (algebraMap K f.SplittingField)).roots.toFinset.card
      ‖∑ x : K, ψ (a * f.eval x)‖ ≤ ((d : ℝ) - 1) * Real.sqrt (p ^ n)

/-- Lemma 2: Cyclotomic numbers (i, j) of order 2 over F_{p^n} for odd prime p. -/
def claim_6 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → Odd p → 0 < n → Fintype.card K = p ^ n →
    (p ^ n % 4 = 1 →
      (cyclotomicNumber K 0 0 : ℚ) = ((p ^ n : ℚ) - 5) / 4 ∧
      (cyclotomicNumber K 0 1 : ℚ) = ((p ^ n : ℚ) - 1) / 4 ∧
      (cyclotomicNumber K 1 0 : ℚ) = ((p ^ n : ℚ) - 1) / 4 ∧
      (cyclotomicNumber K 1 1 : ℚ) = ((p ^ n : ℚ) - 1) / 4) ∧
    (p ^ n % 4 = 3 →
      (cyclotomicNumber K 0 0 : ℚ) = ((p ^ n : ℚ) - 3) / 4 ∧
      (cyclotomicNumber K 1 0 : ℚ) = ((p ^ n : ℚ) - 3) / 4 ∧
      (cyclotomicNumber K 1 1 : ℚ) = ((p ^ n : ℚ) - 3) / 4 ∧
      (cyclotomicNumber K 0 1 : ℚ) = ((p ^ n : ℚ) + 1) / 4)

/-- Remark 1: Cardinalities of U_1, U_{10} cup U_{11}, and nonemptiness of U_{12} for p^n > 19. -/
def claim_7 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → 0 < n → Fintype.card K = p ^ n → p ^ n % 4 = 3 → 7 ≤ p ^ n →
    ((setU1 K).card : ℚ) = ((p ^ n : ℚ) - 3) / 2 ∧
    ((setU10 K ∪ setU11 K).card : ℚ) = ((p ^ n : ℚ) - 1 + 2 * (quadChar (5 : K) : ℚ)) / 4 ∧
    (19 < p ^ n → 0 < (setU12 K).card)

/-- Lemma 3: Value of N_{u,2}(a, 0) for any a in K* according to u. -/
def claim_8 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → 0 < n → Fintype.card K = p ^ n → p ^ n % 4 = 3 → 7 ≤ p ^ n →
    ∀ u a : K, a ≠ 0 →
      ((u = 1 ∨ u = -1) → (diffCountInner u a 0 : ℚ) = ((p ^ n : ℚ) - 3) / 4) ∧
      (u ∈ setU0 K ∧ u ≠ 1 ∧ u ≠ -1 → diffCountInner u a 0 = 0) ∧
      (u ∈ setU1 K → diffCountInner u a 0 = 1)

/-- Lemma 4: Exact number of desired solutions contributed by Cases I and IV in Table 2 (b != 0). -/
def claim_9 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → 0 < n → Fintype.card K = p ^ n → p ^ n % 4 = 3 → 7 ≤ p ^ n →
    ∀ u a b : K, a ≠ 0 → b ≠ 0 →
      (desiredCountCase1 u a b =
        if quadChar (a ^ 2 * b ^ 2 - 4 * (u + 1) * a * b) = 1 ∧
           quadChar (a * (u + 1) / b) = -1 then 1 else 0) ∧
      (desiredCountCase4 u a b =
        if quadChar (a ^ 2 * b ^ 2 + 4 * (u - 1) * a * b) = 1 ∧
           quadChar (a * (u - 1) / b) = 1 then 1 else 0)

/-- Lemma 5: Correspondence between Cases II and III in Table 2 and total count for u in U_1. -/
def claim_10 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → 0 < n → Fintype.card K = p ^ n → p ^ n % 4 = 3 → 7 ≤ p ^ n →
    ∀ u a b : K, a ≠ 0 → b ≠ 0 →
      ((∀ x : K, redEqCase2 u a b x ↔ redEqCase3 u a b (-(x + a))) ∧
       (∀ x : K, ¬ (isDesiredCase2 u a b x ∧ isDesiredCase3 u a b (-(x + a)))) ∧
       desiredCountCase2 u a b + desiredCountCase3 u a b ≤ 2) ∧
      (u ∈ setU1 K →
        desiredCountCase2 u a b + desiredCountCase3 u a b =
          if quadChar (a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2) = 1 then 1 else 0)

/-- Lemma 6: Number of desired solutions from Cases II and III for u in U_0 \ {+-1} and u = +-1. -/
def claim_11 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → 0 < n → Fintype.card K = p ^ n → p ^ n % 4 = 3 → 7 ≤ p ^ n →
    ∀ u a b : K, a ≠ 0 → b ≠ 0 →
      (u ∈ setU0 K → u ≠ 1 → u ≠ -1 →
        let disc : K := a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2
        let cond2 : Prop :=
          quadChar disc = 1 ∧
          ∀ r : K, r ^ 2 = disc → quadChar (2 * u ^ 2 - a * b + u * r) = -1
        let cond1 : Prop :=
          quadChar (a * (u + 1) / b) = 1 ∧
          disc = 0 ∧
          ∀ r : K, r ^ 2 = disc → quadChar (2 * u ^ 2 - a * b + u * r) = -1
        desiredCountCase2 u a b + desiredCountCase3 u a b =
          if cond2 then 2 else if cond1 then 1 else 0) ∧
      ((u = 1 ∨ u = -1) →
        desiredCountCase2 u a b =
          (if quadChar (4 - 2 * a * b) = -1 ∧ quadChar (2 * b) = 1 then 1 else 0) ∧
        desiredCountCase3 u a b =
          (if quadChar (4 - 2 * a * b) = -1 ∧ quadChar (2 * b) = -1 then 1 else 0))

/-- Proposition 1: Differential uniformity and differential spectrum of f_1 and f_{-1}. -/
def claim_12 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → 0 < n → Fintype.card K = p ^ n → p ^ n % 4 = 3 → 7 ≤ p ^ n →
    diffUniformity (genNessHelleseth (1 : K)) = diffUniformity (genNessHelleseth (-1 : K)) ∧
    diffSpectrum (genNessHelleseth (1 : K)) = diffSpectrum (genNessHelleseth (-1 : K)) ∧
    (diffUniformity (genNessHelleseth (1 : K)) : ℚ) = ((p ^ n : ℚ) + 1) / 4 ∧
    (diffSpecCount (genNessHelleseth (1 : K)) 0 : ℚ) =
      ((p ^ n : ℚ) - 1) * ((p ^ n : ℚ) + 1 - (gammaProp1 K : ℚ)) / 8 ∧
    (diffSpecCount (genNessHelleseth (1 : K)) 1 : ℚ) =
      ((p ^ n : ℚ) - 1) * (2 * (p ^ n : ℚ) - 2 + (gammaProp1 K : ℚ)) / 4 ∧
    (diffSpecCount (genNessHelleseth (1 : K)) 2 : ℚ) =
      ((p ^ n : ℚ) - 1) * ((p ^ n : ℚ) + 1 - (gammaProp1 K : ℚ)) / 8 ∧
    (∀ i : ℕ, 3 ≤ i → i ≤ (p ^ n - 3) / 4 →
      diffSpecCount (genNessHelleseth (1 : K)) i = 0) ∧
    diffSpecCount (genNessHelleseth (1 : K)) ((p ^ n + 1) / 4) = p ^ n - 1

/-- Lemma 7: Equivalent quadratic character condition for u in U_0 \ {0, +-1}. -/
def claim_13 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → 0 < n → Fintype.card K = p ^ n → p ^ n % 4 = 3 → 7 ≤ p ^ n →
    ∀ u a b : K, u ∈ setU0 K → u ≠ 0 → u ≠ 1 → u ≠ -1 → a ≠ 0 →
      quadChar (a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2) = 1 →
      ∀ s : K, s ^ 2 = 1 - u ^ 2 →
        ((∀ r : K, r ^ 2 = a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 →
            quadChar (2 * u ^ 2 - a * b + u * r) = -1) ↔
          quadChar (2 * a * b * (1 + s) - 4 * u ^ 2) = 1)

/-- Proposition 2: Upper bound delta(f_u) <= 4 and exact conditions for 4 and 3 solutions when u in U_0 \ {0, +-1}. -/
def claim_14 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → 0 < n → Fintype.card K = p ^ n → p ^ n % 4 = 3 → 7 ≤ p ^ n →
    ∀ u : K, u ∈ setU0 K → u ≠ 0 → u ≠ 1 → u ≠ -1 →
      diffUniformity (genNessHelleseth u) ≤ 4 ∧
      ∀ a b : K, a ≠ 0 → ∀ s : K, s ^ 2 = 1 - u ^ 2 →
        (diffCount (genNessHelleseth u) a b = 4 ↔
          b ≠ 0 ∧
          quadChar (a * (u + 1) / b) = -1 ∧
          quadChar (a ^ 2 * b ^ 2 - 4 * (u + 1) * a * b) = 1 ∧
          quadChar (a ^ 2 * b ^ 2 + 4 * (u - 1) * a * b) = 1 ∧
          quadChar (4 * u ^ 2 + a ^ 2 * b ^ 2 - 4 * a * b) = 1 ∧
          quadChar (-4 * u ^ 2 + 2 * a * b + 2 * a * b * s) = 1) ∧
        (diffCount (genNessHelleseth u) a b = 3 ↔
          ((b = a⁻¹ * (1 + u) ∨ b = a⁻¹ * (1 - u)) ∧
            quadChar (4 * u ^ 2 + a ^ 2 * b ^ 2 - 4 * a * b) = 1 ∧
            quadChar (-4 * u ^ 2 + 2 * a * b + 2 * a * b * s) = 1) ∨
          (b ≠ 0 ∧
            quadChar (a * (u + 1) / b) = -1 ∧
            quadChar (a ^ 2 * b ^ 2 - 4 * (u + 1) * a * b) = 1 ∧
            quadChar (a ^ 2 * b ^ 2 + 4 * (u - 1) * a * b) ≠ 1 ∧
            quadChar (4 * u ^ 2 + a ^ 2 * b ^ 2 - 4 * a * b) = 1 ∧
            quadChar (-4 * u ^ 2 + 2 * a * b + 2 * a * b * s) = 1) ∨
          (b ≠ 0 ∧
            quadChar (a * (u + 1) / b) = -1 ∧
            quadChar (a ^ 2 * b ^ 2 - 4 * (u + 1) * a * b) ≠ 1 ∧
            quadChar (a ^ 2 * b ^ 2 + 4 * (u - 1) * a * b) = 1 ∧
            quadChar (4 * u ^ 2 + a ^ 2 * b ^ 2 - 4 * a * b) = 1 ∧
            quadChar (-4 * u ^ 2 + 2 * a * b + 2 * a * b * s) = 1))

/-- Proposition 3: Differential uniformity of f_u for u in U_0 \ {0, +-1, +-4/5}. -/
def claim_15 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → 0 < n → Fintype.card K = p ^ n → p ^ n % 4 = 3 → 7 ≤ p ^ n →
    ∀ u : K, u ∈ setU0 K → u ≠ 0 → u ≠ 1 → u ≠ -1 →
      u ≠ (4 : K) / 5 → u ≠ -(4 : K) / 5 →
      diffUniformity (genNessHelleseth u) = if inTable3 p n u then 3 else 4

/-- Proposition 4: f_u is differentially 3-uniform when p > 3 and u = +-4/5. -/
def claim_16 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → 0 < n → Fintype.card K = p ^ n → p ^ n % 4 = 3 → 7 ≤ p ^ n → 3 < p →
    ∀ u : K, (u = (4 : K) / 5 ∨ u = -(4 : K) / 5) →
      diffUniformity (genNessHelleseth u) = 3

/-- Theorem 5: Complete differential uniformity of f_u for u in U_0 \ {0}. -/
def claim_17 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → 0 < n → Fintype.card K = p ^ n → p ^ n % 4 = 3 → 7 ≤ p ^ n →
    ∀ u : K, u ∈ setU0 K → u ≠ 0 →
      ((u = 1 ∨ u = -1) →
        (diffUniformity (genNessHelleseth u) : ℚ) = ((p ^ n : ℚ) + 1) / 4) ∧
      ((3 < p ∧ (u = (4 : K) / 5 ∨ u = -(4 : K) / 5)) →
        diffUniformity (genNessHelleseth u) = 3) ∧
      (inTable3 p n u →
        diffUniformity (genNessHelleseth u) = 3) ∧
      (u ≠ 1 → u ≠ -1 → ¬ (3 < p ∧ (u = (4 : K) / 5 ∨ u = -(4 : K) / 5)) → ¬ inTable3 p n u →
        diffUniformity (genNessHelleseth u) = 4)

/-- Corollary 1: Necessary and sufficient condition for f_u to be an APN function. -/
def claim_18 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → Odd n → 0 < n → Fintype.card K = p ^ n → p ^ n % 4 = 3 → 7 ≤ p ^ n →
    ∀ u : K,
      IsAPN (genNessHelleseth u) ↔
        (p ^ n % 3 = 2 ∧ u = 0) ∨
        u ∈ setU10 K ∪ setU11 K ∨
        (p = 7 ∧ n = 1 ∧ (u = 1 ∨ u = -1))

/-- Proposition 5: T_1(-u) = T_2(u) and 8 T_1(u) = p^n - 7 - Gamma_0(u) + Gamma_1(u) - Gamma_2(u) for u in U_1. -/
def claim_19 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → 0 < n → Fintype.card K = p ^ n → p ^ n % 4 = 3 → 7 ≤ p ^ n →
    ∀ u : K, u ∈ setU1 K →
      countT1 (-u) = countT2 u ∧
      8 * (countT1 u : ℤ) = (p ^ n : ℤ) - 7 - gamma0 u + gamma1 u - gamma2 u

/-- Corollary 2: Formula for 8 T(u) = 8 (T_1(u) + T_2(u)) for u in U_1. -/
def claim_20 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → 0 < n → Fintype.card K = p ^ n → p ^ n % 4 = 3 → 7 ≤ p ^ n →
    ∀ u : K, u ∈ setU1 K →
      8 * (countT u : ℤ) =
        2 * (p ^ n : ℤ) - 14 + gamma1 u - gamma2 u + gamma1 (-u) - gamma2 (-u)

/-- Proposition 6: Differential spectrum of f_u for u in U_{10} cup U_{11}. -/
def claim_21 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → 0 < n → Fintype.card K = p ^ n → p ^ n % 4 = 3 → 7 ≤ p ^ n →
    ∀ u : K, u ∈ setU10 K ∪ setU11 K →
      diffUniformity (genNessHelleseth u) = 2 ∧
      (diffSpecCount (genNessHelleseth u) 0 : ℤ) = ((p ^ n : ℤ) - 1) * (countT u : ℤ) ∧
      (diffSpecCount (genNessHelleseth u) 1 : ℤ) =
        ((p ^ n : ℤ) - 1) * ((p ^ n : ℤ) - 2 * (countT u : ℤ)) ∧
      (diffSpecCount (genNessHelleseth u) 2 : ℤ) = ((p ^ n : ℤ) - 1) * (countT u : ℤ)

/-- Proposition 7: Differential spectrum of f_u for u in U_{12}. -/
def claim_22 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p n : ℕ),
    Nat.Prime p → 0 < n → Fintype.card K = p ^ n → p ^ n % 4 = 3 → 7 ≤ p ^ n →
    ∀ u : K, u ∈ setU12 K →
      diffUniformity (genNessHelleseth u) = 3 ∧
      (diffSpecCount (genNessHelleseth u) 0 : ℤ) = ((p ^ n : ℤ) - 1) * ((countT u : ℤ) + 2) ∧
      (diffSpecCount (genNessHelleseth u) 1 : ℤ) =
        ((p ^ n : ℤ) - 1) * ((p ^ n : ℤ) - 2 - 2 * (countT u : ℤ)) ∧
      (diffSpecCount (genNessHelleseth u) 2 : ℤ) = ((p ^ n : ℤ) - 1) * ((countT u : ℤ) - 2) ∧
      diffSpecCount (genNessHelleseth u) 3 = 2 * (p ^ n - 1)

end Audit.A1633
