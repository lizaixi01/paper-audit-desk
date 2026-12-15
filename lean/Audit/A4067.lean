import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4067

/-- ξ = e^{2π√-1/q}, a primitive q-th root of unity; a sequence over ℤ_q is turned into the
complex sequence ξ^a (written `xi q ^ (a i).val`). -/
noncomputable def xi (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

/-- Definition 1: aperiodic correlation ρ(A,B;u) of two length-L sequences (indexed by ℕ, only the
entries 0,…,L-1 are used). -/
noncomputable def rho1 (L : ℕ) (A B : ℕ → ℂ) (u : ℤ) : ℂ :=
  if 0 ≤ u ∧ u < (L : ℤ) then
    ∑ i ∈ Finset.range (L - u.toNat), A (i + u.toNat) * star (B i)
  else if -(L : ℤ) < u ∧ u < 0 then
    ∑ i ∈ Finset.range (L - (-u).toNat), A i * star (B (i + (-u).toNat))
  else 0

/-- Definition 2: (A,B) is an (L,Z)-ZCP (Z ≤ L); Z = L is a GCP. -/
def IsZCP (L Z : ℕ) (A B : ℕ → ℂ) : Prop :=
  Z ≤ L ∧ rho1 L A A 0 + rho1 L B B 0 = 2 * (L : ℂ) ∧
    ∀ u : ℤ, -(Z : ℤ) < u → u < (Z : ℤ) → u ≠ 0 → rho1 L A A u + rho1 L B B u = 0

/-- Definition 4, autocorrelation ρ(C;u₁,u₂) of an L₁ × L₂ array (only autocorrelations are used). -/
noncomputable def rho2 (L₁ L₂ : ℕ) (C : ℕ → ℕ → ℂ) (u₁ u₂ : ℤ) : ℂ :=
  if 0 ≤ u₁ ∧ u₁ < (L₁ : ℤ) ∧ 0 ≤ u₂ ∧ u₂ < (L₂ : ℤ) then
    ∑ i ∈ Finset.range (L₁ - u₁.toNat), ∑ g ∈ Finset.range (L₂ - u₂.toNat),
      C (i + u₁.toNat) (g + u₂.toNat) * star (C i g)
  else if 0 ≤ u₁ ∧ u₁ < (L₁ : ℤ) ∧ -(L₂ : ℤ) < u₂ ∧ u₂ < 0 then
    ∑ i ∈ Finset.range (L₁ - u₁.toNat), ∑ g ∈ Finset.range (L₂ - (-u₂).toNat),
      C (i + u₁.toNat) g * star (C i (g + (-u₂).toNat))
  else if -(L₁ : ℤ) < u₁ ∧ u₁ < 0 ∧ 0 ≤ u₂ ∧ u₂ < (L₂ : ℤ) then
    ∑ i ∈ Finset.range (L₁ - (-u₁).toNat), ∑ g ∈ Finset.range (L₂ - u₂.toNat),
      C i (g + u₂.toNat) * star (C (i + (-u₁).toNat) g)
  else if -(L₁ : ℤ) < u₁ ∧ u₁ < 0 ∧ -(L₂ : ℤ) < u₂ ∧ u₂ < 0 then
    ∑ i ∈ Finset.range (L₁ - (-u₁).toNat), ∑ g ∈ Finset.range (L₂ - (-u₂).toNat),
      C i g * star (C (i + (-u₁).toNat) (g + (-u₂).toNat))
  else 0

/-- Definition 5: (C,D) is an ((L₁,L₂),(Z₁,Z₂))-ZCAP; Z₁ = L₁, Z₂ = L₂ is a GCAP. -/
def IsZCAP (L₁ L₂ Z₁ Z₂ : ℕ) (C D : ℕ → ℕ → ℂ) : Prop :=
  rho2 L₁ L₂ C 0 0 + rho2 L₁ L₂ D 0 0 = 2 * (L₁ : ℂ) * (L₂ : ℂ) ∧
    ∀ u₁ u₂ : ℤ, |u₁| < (Z₁ : ℤ) → |u₂| < (Z₂ : ℤ) → ¬ (u₁ = 0 ∧ u₂ = 0) →
      rho2 L₁ L₂ C u₁ u₂ + rho2 L₁ L₂ D u₁ u₂ = 0

/-- The binary digit i_l (1 ≤ l ≤ m) of i = ∑_{l=1}^{m} i_l 2^{m-l} (i_1 is the top digit). -/
def bit (m i l : ℕ) : ℕ := i / 2 ^ (m - l) % 2

/-- π is a permutation of {1,…,m}. -/
def IsPermOn (m : ℕ) (π : ℕ → ℕ) : Prop :=
  (∀ k : ℕ, 1 ≤ k → k ≤ m → 1 ≤ π k ∧ π k ≤ m) ∧
    ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → k₁ ≤ m → 1 ≤ k₂ → k₂ ≤ m → π k₁ = π k₂ → k₁ = k₂

/-- Corollary 1, formula (2): s_{i,g} = c_g − (←d_g + c_g)(a_i ⊕ b_i) + (q/2) a_i. -/
def sCor1 (q L₂ : ℕ) (a b : ℕ → ZMod 2) (c d : ℕ → ZMod q) (i g : ℕ) : ZMod q :=
  c g - (d (L₂ - 1 - g) + c g) * ((a i + b i).val : ZMod q) + ((q / 2 : ℕ) : ZMod q) * ((a i).val : ZMod q)

/-- Corollary 1, formula (2): t_{i,g} = d_g − (←d_g + c_g)(a_i ⊕ b_i) + (q/2) a_i. -/
def tCor1 (q L₂ : ℕ) (a b : ℕ → ZMod 2) (c d : ℕ → ZMod q) (i g : ℕ) : ZMod q :=
  d g - (d (L₂ - 1 - g) + c g) * ((a i + b i).val : ZMod q) + ((q / 2 : ℕ) : ZMod q) * ((a i).val : ZMod q)

/-- Corollary 1. -/
def claim_6 : Prop :=
  ∀ (q L₁ Z₁ L₂ Z₂ : ℕ), 0 < q → Even q →
  ∀ (a b : ℕ → ZMod 2) (c d : ℕ → ZMod q),
    IsZCP L₁ Z₁ (fun i => xi 2 ^ (a i).val) (fun i => xi 2 ^ (b i).val) →
    IsZCP L₂ Z₂ (fun g => xi q ^ (c g).val) (fun g => xi q ^ (d g).val) →
    IsZCAP L₁ L₂ Z₁ Z₂ (fun i g => xi q ^ (sCor1 q L₂ a b c d i g).val)
        (fun i g => xi q ^ (tCor1 q L₂ a b c d i g).val) ∧
      (L₁ = Z₁ → L₂ = Z₂ →
        IsZCAP L₁ L₂ L₁ L₂ (fun i g => xi q ^ (sCor1 q L₂ a b c d i g).val)
          (fun i g => xi q ^ (tCor1 q L₂ a b c d i g).val))

/-- Lemma 5, the printed s_{g,i} (g read with n binary digits, i with m binary digits). -/
def sL5 (q n m t' : ℕ) (π₁ π₂ : ℕ → ℕ) (p : ℕ → ZMod 2) (v : ℕ → ZMod q) (g i : ℕ) : ZMod q :=
  ((q / 2 : ℕ) : ZMod q) * ∑ l ∈ Finset.Icc 1 (n - 1),
      (bit n g (π₂ l) : ZMod q) * (bit n g (π₂ (l + 1)) : ZMod q)
    + ∑ l ∈ Finset.Icc 1 n, (1 - 2 * (bit m i (π₁ 1) : ZMod q)) * v l * (bit n g l : ZMod q)
    + ((q / 2 : ℕ) : ZMod q) * (bit n g (π₂ n) : ZMod q) * (bit m i (π₁ 1) : ZMod q)
    + ((q / 2 : ℕ) : ZMod q) * ∑ k ∈ Finset.Icc 1 (t' - 1),
        (bit m i (π₁ k) : ZMod q) * (bit m i (π₁ (k + 1)) : ZMod q)
    + (((q / 2 : ℕ) : ZMod q) * (n : ZMod q) - 2 * v 0 - ∑ l ∈ Finset.Icc 1 n, v l)
        * (bit m i (π₁ 1) : ZMod q)
    + ∑ k ∈ Finset.Icc 1 m, ((q / 2 : ℕ) : ZMod q) * ((p k).val : ZMod q) * (bit m i k : ZMod q)
    + ((q / 2 : ℕ) : ZMod q) * ((p 0).val : ZMod q)

/-- Lemma 5 (as printed, including t_{g,i} = s_{i,g} + (q/2) g_{π₂(1)}). -/
def claim_7 : Prop :=
  ∀ (q n m t' v : ℕ), 0 < q → Even q → 1 ≤ n → v < t' → t' < m →
  ∀ (dα : ℕ → ZMod 2) (π₁ π₂ : ℕ → ℕ), IsPermOn m π₁ → IsPermOn n π₂ →
  ∀ (p : ℕ → ZMod 2) (vv : ℕ → ZMod q) (a b : ℕ → ZMod 2) (c d : ℕ → ZMod q),
    IsZCP (2 ^ n) (2 ^ n) (fun g => xi q ^ (c g).val) (fun g => xi q ^ (d g).val) →
    IsZCP (2 ^ (m - 1) + ∑ α ∈ Finset.Icc (t' + 1) (m - 1), (dα α).val * 2 ^ (α - 1) + 2 ^ v)
        (2 ^ (t' - 1) + 2 ^ v) (fun i => xi 2 ^ (a i).val) (fun i => xi 2 ^ (b i).val) →
    (∀ i : ℕ, a i = ∑ k ∈ Finset.Icc 1 (t' - 1),
          (bit m i (π₁ k) : ZMod 2) * (bit m i (π₁ (k + 1)) : ZMod 2)
        + ∑ k ∈ Finset.Icc 1 m, p k * (bit m i k : ZMod 2) + p 0) →
    (∀ i : ℕ, b i = a i + (bit m i (π₁ 1) : ZMod 2)) →
    (∀ g : ℕ, c g = ((q / 2 : ℕ) : ZMod q) * ∑ l ∈ Finset.Icc 1 (n - 1),
          (bit n g (π₂ l) : ZMod q) * (bit n g (π₂ (l + 1)) : ZMod q)
        + ∑ l ∈ Finset.Icc 1 n, vv l * (bit n g l : ZMod q) + vv 0) →
    (∀ g : ℕ, d g = c g + ((q / 2 : ℕ) : ZMod q) * (bit n g (π₂ 1) : ZMod q)) →
    IsZCAP (2 ^ n) (2 ^ (m - 1) + ∑ α ∈ Finset.Icc (t' + 1) (m - 1), (dα α).val * 2 ^ (α - 1) + 2 ^ v)
      (2 ^ n) (2 ^ (t' - 1) + 2 ^ v)
      (fun g i => xi q ^ (sL5 q n m t' π₁ π₂ p vv g i).val)
      (fun g i => xi q ^ (sL5 q n m t' π₁ π₂ p vv i g
        + ((q / 2 : ℕ) : ZMod q) * (bit n g (π₂ 1) : ZMod q)).val)

/-- The 2-D generalized Boolean function f of Theorem 2 (= s_{i,g} of Lemma 6) at
x = 4-digit binary of i, y = m-digit binary of g, computed in ℤ_q. -/
def fT2 (q m : ℕ) (π : ℕ → ℕ) (v : ℕ → ZMod q) (i g : ℕ) : ZMod q :=
  ((q / 2 : ℕ) : ZMod q) * ∑ l ∈ Finset.Icc 1 (m - 1),
      (bit m g (π l) : ZMod q) * (bit m g (π (l + 1)) : ZMod q)
    + ∑ l ∈ Finset.Icc 1 m, v l * (bit m g l : ZMod q) + v 0
    + ((q / 2 : ℕ) : ZMod q) * ((bit 4 i 1 : ZMod q) + (bit 4 i 2 : ZMod q)
        + (bit 4 i 1 : ZMod q) * (bit 4 i 2 : ZMod q) + (bit 4 i 1 : ZMod q) * (bit 4 i 3 : ZMod q)
        + (bit 4 i 2 : ZMod q) * (bit 4 i 4 : ZMod q)
        + (bit 4 i 1 : ZMod q) * (bit 4 i 2 : ZMod q) * (bit 4 i 4 : ZMod q))
    + (((q / 2 : ℕ) : ZMod q) * (m : ZMod q) + ((q / 2 : ℕ) : ZMod q) * (bit m g (π m) : ZMod q)
        - 2 * ∑ l ∈ Finset.Icc 1 m, v l * (bit m g l : ZMod q)
        - ∑ l ∈ Finset.Icc 1 m, v l - 2 * v 0)
      * ((bit 4 i 1 : ZMod q) + (bit 4 i 4 : ZMod q) + (bit 4 i 1 : ZMod q) * (bit 4 i 2 : ZMod q)
        + (bit 4 i 2 : ZMod q) * (bit 4 i 3 : ZMod q) + (bit 4 i 2 : ZMod q) * (bit 4 i 4 : ZMod q)
        + (bit 4 i 3 : ZMod q) * (bit 4 i 4 : ZMod q) + (bit 4 i 1 : ZMod q) * (bit 4 i 4 : ZMod q)
        + (bit 4 i 1 : ZMod q) * (bit 4 i 2 : ZMod q) * (bit 4 i 3 : ZMod q)
        + (bit 4 i 1 : ZMod q) * (bit 4 i 3 : ZMod q) * (bit 4 i 4 : ZMod q))

/-- Lemma 6. -/
def claim_8 : Prop :=
  ∀ (q m : ℕ), 0 < q → Even q → 1 ≤ m →
  ∀ (π : ℕ → ℕ), IsPermOn m π →
  ∀ (v : ℕ → ZMod q) (a b : ℕ → ZMod 2) (c d : ℕ → ZMod q),
    IsZCP (2 ^ m) (2 ^ m) (fun g => xi q ^ (c g).val) (fun g => xi q ^ (d g).val) →
    IsZCP 14 12 (fun i => xi 2 ^ (a i).val) (fun i => xi 2 ^ (b i).val) →
    (∀ i : ℕ, a i = (bit 4 i 1 : ZMod 2) + (bit 4 i 2 : ZMod 2)
        + (bit 4 i 1 : ZMod 2) * (bit 4 i 2 : ZMod 2) + (bit 4 i 1 : ZMod 2) * (bit 4 i 3 : ZMod 2)
        + (bit 4 i 2 : ZMod 2) * (bit 4 i 4 : ZMod 2)
        + (bit 4 i 1 : ZMod 2) * (bit 4 i 2 : ZMod 2) * (bit 4 i 4 : ZMod 2)) →
    (∀ i : ℕ, b i = (bit 4 i 2 : ZMod 2) + (bit 4 i 4 : ZMod 2)
        + (bit 4 i 1 : ZMod 2) * (bit 4 i 3 : ZMod 2) + (bit 4 i 2 : ZMod 2) * (bit 4 i 3 : ZMod 2)
        + (bit 4 i 3 : ZMod 2) * (bit 4 i 4 : ZMod 2) + (bit 4 i 1 : ZMod 2) * (bit 4 i 4 : ZMod 2)
        + (bit 4 i 1 : ZMod 2) * (bit 4 i 2 : ZMod 2) * (bit 4 i 3 : ZMod 2)
        + (bit 4 i 1 : ZMod 2) * (bit 4 i 2 : ZMod 2) * (bit 4 i 4 : ZMod 2)
        + (bit 4 i 1 : ZMod 2) * (bit 4 i 3 : ZMod 2) * (bit 4 i 4 : ZMod 2)) →
    (∀ g : ℕ, c g = ((q / 2 : ℕ) : ZMod q) * ∑ l ∈ Finset.Icc 1 (m - 1),
          (bit m g (π l) : ZMod q) * (bit m g (π (l + 1)) : ZMod q)
        + ∑ l ∈ Finset.Icc 1 m, v l * (bit m g l : ZMod q) + v 0) →
    (∀ g : ℕ, d g = c g + ((q / 2 : ℕ) : ZMod q) * (bit m g (π 1) : ZMod q)) →
    IsZCAP 14 (2 ^ m) 12 (2 ^ m)
      (fun i g => xi q ^ (fT2 q m π v i g).val)
      (fun i g => xi q ^ (fT2 q m π v i g + ((q / 2 : ℕ) : ZMod q) * (bit m g (π 1) : ZMod q)).val)

/-- Theorem 2: for 0 ≤ n ≤ m the (14·2^n) × 2^(m-n) array whose entry (r, c) is entry
j = r·2^(m-n) + c of S₀‖S₁‖⋯‖S₁₃ (x = 4-digit binary of j / 2^m, y = m-digit binary of j mod 2^m);
for n = m this is the length-14·2^m sequence pair. -/
def claim_9 : Prop :=
  ∀ (q m n : ℕ), 0 < q → Even q → 1 ≤ m → 0 ≤ n → n ≤ m →
  ∀ (π : ℕ → ℕ), IsPermOn m π →
  ∀ (v : ℕ → ZMod q),
    IsZCAP (14 * 2 ^ n) (2 ^ (m - n)) (12 * 2 ^ n) (2 ^ (m - n))
      (fun r c => xi q ^ (fT2 q m π v ((r * 2 ^ (m - n) + c) / 2 ^ m)
        ((r * 2 ^ (m - n) + c) % 2 ^ m)).val)
      (fun r c => xi q ^ (fT2 q m π v ((r * 2 ^ (m - n) + c) / 2 ^ m)
        ((r * 2 ^ (m - n) + c) % 2 ^ m)
        + ((q / 2 : ℕ) : ZMod q) * (bit m ((r * 2 ^ (m - n) + c) % 2 ^ m) (π 1) : ZMod q)).val) ∧
    (n = m → IsZCP (14 * 2 ^ m) (12 * 2 ^ m)
      (fun j => xi q ^ (fT2 q m π v (j / 2 ^ m) (j % 2 ^ m)).val)
      (fun j => xi q ^ (fT2 q m π v (j / 2 ^ m) (j % 2 ^ m)
        + ((q / 2 : ℕ) : ZMod q) * (bit m (j % 2 ^ m) (π 1) : ZMod q)).val))

/-! Refutations. -/

theorem xi_two : xi 2 = -1 := by
  unfold xi
  have h : 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
    push_cast; field_simp
  rw [h, Complex.exp_pi_mul_I]

theorem xi_four : xi 4 = Complex.I := by
  unfold xi
  have h : 2 * (Real.pi : ℂ) * Complex.I / ((4 : ℕ) : ℂ) = Real.pi / 2 * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_div_two_mul_I]

theorem refute_claim_6 : ¬ claim_6 := by
  intro H
  have hab : IsZCP 2 2 (fun i => xi 2 ^ ((fun _ => 0 : ℕ → ZMod 2) i).val)
      (fun i => xi 2 ^ ((fun i => if i = 1 then 1 else 0 : ℕ → ZMod 2) i).val) := by
    refine ⟨le_rfl, ?_, ?_⟩
    · simp [rho1, Finset.sum_range_succ, xi_two, ZMod.val_one]
      norm_num
    · intro u h1 h2 h3
      have hu : u = 1 ∨ u = -1 := by omega
      rcases hu with rfl | rfl
      · simp [rho1, xi_two, ZMod.val_one]
      · simp [rho1, xi_two, ZMod.val_one]
  have hcd : IsZCP 1 1 (fun g => xi 2 ^ ((fun _ => 0 : ℕ → ZMod 2) g).val)
      (fun g => xi 2 ^ ((fun _ => 0 : ℕ → ZMod 2) g).val) := by
    refine ⟨le_rfl, ?_, ?_⟩
    · simp [rho1]
      norm_num
    · intro u h1 h2 h3
      omega
  obtain ⟨⟨_, h⟩, _⟩ := H 2 2 2 1 1 (by norm_num) (by decide) _ _ _ _ hab hcd
  have h10 := h 1 0 (by norm_num) (by norm_num) (by simp)
  simp [rho2, sCor1, tCor1] at h10

/-- The transposition (1 2) of {1,2}. -/
def swap12 : ℕ → ℕ := fun k => if k = 1 then 2 else if k = 2 then 1 else k

theorem swap12_perm : IsPermOn 2 swap12 := by
  refine ⟨fun k h1 h2 => ?_, fun k₁ k₂ a b c d e => ?_⟩
  · interval_cases k <;> simp [swap12]
  · interval_cases k₁ <;> interval_cases k₂ <;> simp_all [swap12]

theorem id_perm (n : ℕ) : IsPermOn n (fun k => k) :=
  ⟨fun _ h1 h2 => ⟨h1, h2⟩, fun _ _ _ _ _ _ e => e⟩

theorem sL5_ce : ∀ g, g < 3 → ∀ i, i < 3 →
    sL5 2 1 2 1 swap12 (fun k => k) (fun _ => 0) (fun _ => 0) g i
      = if g ≠ 1 ∧ i = 1 then 1 else 0 := by
  decide

theorem zmod2_one_add_one : (1 + 1 : ZMod 2) = 0 := by decide

theorem zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

theorem refute_claim_7 : ¬ claim_7 := by
  intro H
  have hcd : IsZCP (2 ^ 1) (2 ^ 1) (fun g => xi 2 ^ ((fun _ => 0 : ℕ → ZMod 2) g).val)
      (fun g => xi 2 ^ ((fun g => (bit 1 g 1 : ZMod 2)) g).val) := by
    refine ⟨le_rfl, ?_, ?_⟩
    · simp [rho1, Finset.sum_range_succ, xi_two, bit]
      norm_num
    · intro u h1 h2 h3
      have hu : u = 1 ∨ u = -1 := by omega
      rcases hu with rfl | rfl
      · simp [rho1, xi_two, bit, zmod2_val_one]
      · simp [rho1, xi_two, bit, zmod2_val_one]
  have hab : IsZCP 3 2 (fun i => xi 2 ^ ((fun _ => 0 : ℕ → ZMod 2) i).val)
      (fun i => xi 2 ^ ((fun i => (bit 2 i 2 : ZMod 2)) i).val) := by
    refine ⟨by norm_num, ?_, ?_⟩
    · simp [rho1, Finset.sum_range_succ, xi_two, bit]
      norm_num
    · intro u h1 h2 h3
      have hu : u = 1 ∨ u = -1 := by omega
      rcases hu with rfl | rfl
      · simp [rho1, Finset.sum_range_succ, xi_two, bit, zmod2_one_add_one, zmod2_val_one]; norm_num
      · simp [rho1, Finset.sum_range_succ, xi_two, bit, zmod2_one_add_one, zmod2_val_one]; norm_num
  have h0 := H 2 1 2 1 0 (by norm_num) (by decide) le_rfl (by norm_num) (by norm_num)
    (fun _ => 0) swap12 (fun k => k) swap12_perm (id_perm 1) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun i => (bit 2 i 2 : ZMod 2)) (fun _ => 0) (fun g => (bit 1 g 1 : ZMod 2))
    hcd hab (fun i => by simp) (fun i => by simp [swap12]) (fun g => by simp) (fun g => by simp)
  obtain ⟨_, h⟩ := h0
  have h1 := h 1 0 (by norm_num) (by norm_num) (by simp)
  simp [rho2, Finset.sum_range_succ] at h1
  simp (disch := decide) only [sL5_ce] at h1
  simp [bit, xi_two, zmod2_one_add_one, zmod2_val_one] at h1

theorem rho1_congr {L : ℕ} {A A' B B' : ℕ → ℂ} (hA : ∀ i, i < L → A i = A' i)
    (hB : ∀ i, i < L → B i = B' i) (u : ℤ) : rho1 L A B u = rho1 L A' B' u := by
  unfold rho1
  split_ifs with h1 h2
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hA _ (by omega), hB _ (by omega)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hA _ (by omega), hB _ (by omega)]
  · rfl

theorem IsZCP_congr {L Z : ℕ} {A A' B B' : ℕ → ℂ} (hA : ∀ i, i < L → A i = A' i)
    (hB : ∀ i, i < L → B i = B' i) (h : IsZCP L Z A' B') : IsZCP L Z A B := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, ?_, fun u a b c => ?_⟩
  · rw [rho1_congr hA hA, rho1_congr hB hB]; exact h1
  · rw [rho1_congr hA hA, rho1_congr hB hB]; exact h2 u a b c

theorem rho2_congr {L₁ L₂ : ℕ} {C C' : ℕ → ℕ → ℂ}
    (hC : ∀ i, i < L₁ → ∀ g, g < L₂ → C i g = C' i g) (u₁ u₂ : ℤ) :
    rho2 L₁ L₂ C u₁ u₂ = rho2 L₁ L₂ C' u₁ u₂ := by
  unfold rho2
  split_ifs <;> first
    | rfl
    | (refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun g hg => ?_
       rw [Finset.mem_range] at hi hg
       rw [hC _ (by omega) _ (by omega), hC _ (by omega) _ (by omega)])

def vCE : ℕ → ZMod 4 := fun l => if l = 1 then 1 else 0

/-- The 14 × 2 tables (exponents of ξ = i) of s = f and t = f + 2·y₁ for q = 4, m = 1, π = id, v₁ = 1. -/
def tabS : List (List ℕ) :=
  [[0, 1], [1, 2], [0, 1], [2, 3], [2, 3], [2, 3], [3, 0], [0, 1], [3, 0], [1, 2],
    [1, 2], [1, 2], [0, 1], [3, 0]]

def tabT : List (List ℕ) :=
  [[0, 3], [1, 0], [0, 3], [2, 1], [2, 1], [2, 1], [3, 2], [0, 3], [3, 2], [1, 0],
    [1, 0], [1, 0], [0, 3], [3, 2]]

theorem tabS_eq : ∀ i, i < 14 → ∀ g, g < 2 →
    (fT2 4 1 (fun k => k) vCE i g).val = (tabS.getD i []).getD g 0 := by
  decide

theorem tabT_eq : ∀ i, i < 14 → ∀ g, g < 2 →
    (fT2 4 1 (fun k => k) vCE i g + ((4 / 2 : ℕ) : ZMod 4) * (bit 1 g 1 : ZMod 4)).val
      = (tabT.getD i []).getD g 0 := by
  decide

set_option maxHeartbeats 1000000 in
/-- ρ(S;11,0) + ρ(T;11,0) ≠ 0 for the tables above. -/
theorem tab_shift :
    rho2 14 2 (fun i g => Complex.I ^ ((tabS.getD i []).getD g 0)) 11 0
      + rho2 14 2 (fun i g => Complex.I ^ ((tabT.getD i []).getD g 0)) 11 0 ≠ 0 := by
  simp [rho2, Finset.sum_range_succ, tabS, tabT]
  norm_num [pow_succ, Complex.ext_iff]

def aCE : List ℕ := [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1]

def bCE : List ℕ := [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0]

set_option maxHeartbeats 1000000 in
theorem abCE_zcp : IsZCP 14 12 (fun i => (-1 : ℂ) ^ (aCE.getD i 0)) (fun i => (-1 : ℂ) ^ (bCE.getD i 0)) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · simp [rho1, Finset.sum_range_succ, aCE, bCE]
    norm_num
  · intro u h1 h2 h3
    interval_cases u <;> first | exact absurd rfl h3 |
      simp [rho1, Finset.sum_range_succ, aCE, bCE]

theorem refute_claim_8 : ¬ claim_8 := by
  intro H
  have hcd : IsZCP (2 ^ 1) (2 ^ 1)
      (fun g => xi 4 ^ ((((4 / 2 : ℕ) : ZMod 4) * ∑ l ∈ Finset.Icc 1 (1 - 1),
          (bit 1 g l : ZMod 4) * (bit 1 g (l + 1) : ZMod 4)
        + ∑ l ∈ Finset.Icc 1 1, vCE l * (bit 1 g l : ZMod 4) + vCE 0)).val)
      (fun g => xi 4 ^ ((((4 / 2 : ℕ) : ZMod 4) * ∑ l ∈ Finset.Icc 1 (1 - 1),
          (bit 1 g l : ZMod 4) * (bit 1 g (l + 1) : ZMod 4)
        + ∑ l ∈ Finset.Icc 1 1, vCE l * (bit 1 g l : ZMod 4) + vCE 0)
        + ((4 / 2 : ℕ) : ZMod 4) * (bit 1 g 1 : ZMod 4)).val) := by
    have hc : ∀ g, g < 2 → (((4 / 2 : ℕ) : ZMod 4) * ∑ l ∈ Finset.Icc 1 (1 - 1),
          (bit 1 g l : ZMod 4) * (bit 1 g (l + 1) : ZMod 4)
        + ∑ l ∈ Finset.Icc 1 1, vCE l * (bit 1 g l : ZMod 4) + vCE 0).val = [0, 1].getD g 0 := by
      decide
    have hd : ∀ g, g < 2 → ((((4 / 2 : ℕ) : ZMod 4) * ∑ l ∈ Finset.Icc 1 (1 - 1),
          (bit 1 g l : ZMod 4) * (bit 1 g (l + 1) : ZMod 4)
        + ∑ l ∈ Finset.Icc 1 1, vCE l * (bit 1 g l : ZMod 4) + vCE 0)
        + ((4 / 2 : ℕ) : ZMod 4) * (bit 1 g 1 : ZMod 4)).val = [0, 3].getD g 0 := by
      decide
    refine IsZCP_congr (A' := fun g => Complex.I ^ ([0, 1].getD g 0))
      (B' := fun g => Complex.I ^ ([0, 3].getD g 0))
      (fun g hg => by rw [xi_four, hc g hg]) (fun g hg => by rw [xi_four, hd g hg]) ?_
    refine ⟨le_rfl, ?_, ?_⟩
    · simp [rho1, Finset.sum_range_succ]
      norm_num [pow_succ, Complex.ext_iff]
    · intro u h1 h2 h3
      have hu : u = 1 ∨ u = -1 := by omega
      rcases hu with rfl | rfl
      · simp [rho1]
      · simp [rho1]
        norm_num [pow_succ]
  have hab : IsZCP 14 12
      (fun i => xi 2 ^ ((bit 4 i 1 : ZMod 2) + (bit 4 i 2 : ZMod 2)
        + (bit 4 i 1 : ZMod 2) * (bit 4 i 2 : ZMod 2) + (bit 4 i 1 : ZMod 2) * (bit 4 i 3 : ZMod 2)
        + (bit 4 i 2 : ZMod 2) * (bit 4 i 4 : ZMod 2)
        + (bit 4 i 1 : ZMod 2) * (bit 4 i 2 : ZMod 2) * (bit 4 i 4 : ZMod 2)).val)
      (fun i => xi 2 ^ ((bit 4 i 2 : ZMod 2) + (bit 4 i 4 : ZMod 2)
        + (bit 4 i 1 : ZMod 2) * (bit 4 i 3 : ZMod 2) + (bit 4 i 2 : ZMod 2) * (bit 4 i 3 : ZMod 2)
        + (bit 4 i 3 : ZMod 2) * (bit 4 i 4 : ZMod 2) + (bit 4 i 1 : ZMod 2) * (bit 4 i 4 : ZMod 2)
        + (bit 4 i 1 : ZMod 2) * (bit 4 i 2 : ZMod 2) * (bit 4 i 3 : ZMod 2)
        + (bit 4 i 1 : ZMod 2) * (bit 4 i 2 : ZMod 2) * (bit 4 i 4 : ZMod 2)
        + (bit 4 i 1 : ZMod 2) * (bit 4 i 3 : ZMod 2) * (bit 4 i 4 : ZMod 2)).val) := by
    have ha : ∀ i, i < 14 → ((bit 4 i 1 : ZMod 2) + (bit 4 i 2 : ZMod 2)
        + (bit 4 i 1 : ZMod 2) * (bit 4 i 2 : ZMod 2) + (bit 4 i 1 : ZMod 2) * (bit 4 i 3 : ZMod 2)
        + (bit 4 i 2 : ZMod 2) * (bit 4 i 4 : ZMod 2)
        + (bit 4 i 1 : ZMod 2) * (bit 4 i 2 : ZMod 2) * (bit 4 i 4 : ZMod 2)).val = aCE.getD i 0 := by
      decide
    have hb : ∀ i, i < 14 → ((bit 4 i 2 : ZMod 2) + (bit 4 i 4 : ZMod 2)
        + (bit 4 i 1 : ZMod 2) * (bit 4 i 3 : ZMod 2) + (bit 4 i 2 : ZMod 2) * (bit 4 i 3 : ZMod 2)
        + (bit 4 i 3 : ZMod 2) * (bit 4 i 4 : ZMod 2) + (bit 4 i 1 : ZMod 2) * (bit 4 i 4 : ZMod 2)
        + (bit 4 i 1 : ZMod 2) * (bit 4 i 2 : ZMod 2) * (bit 4 i 3 : ZMod 2)
        + (bit 4 i 1 : ZMod 2) * (bit 4 i 2 : ZMod 2) * (bit 4 i 4 : ZMod 2)
        + (bit 4 i 1 : ZMod 2) * (bit 4 i 3 : ZMod 2) * (bit 4 i 4 : ZMod 2)).val = bCE.getD i 0 := by
      decide
    exact IsZCP_congr (fun i hi => by rw [xi_two, ha i hi])
      (fun i hi => by rw [xi_two, hb i hi]) abCE_zcp
  obtain ⟨_, h⟩ := H 4 1 (by norm_num) (by decide) le_rfl (fun k => k) (id_perm 1) vCE _ _ _ _
    hcd hab (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have h1 := h 11 0 (by norm_num) (by norm_num) (by simp)
  have eS := rho2_congr (L₁ := 14) (L₂ := 2 ^ 1)
    (C := fun i g => xi 4 ^ (fT2 4 1 (fun k => k) vCE i g).val)
    (C' := fun i g => Complex.I ^ ((tabS.getD i []).getD g 0))
    (fun i hi g hg => by
      rw [xi_four, tabS_eq i hi g (by norm_num at hg; omega)]) 11 0
  have eT := rho2_congr (L₁ := 14) (L₂ := 2 ^ 1)
    (C := fun i g => xi 4 ^ (fT2 4 1 (fun k => k) vCE i g
      + ((4 / 2 : ℕ) : ZMod 4) * (bit 1 g 1 : ZMod 4)).val)
    (C' := fun i g => Complex.I ^ ((tabT.getD i []).getD g 0))
    (fun i hi g hg => by
      rw [xi_four, tabT_eq i hi g (by norm_num at hg; omega)]) 11 0
  rw [eS, eT] at h1
  exact tab_shift h1

theorem refute_claim_9 : ¬ claim_9 := by
  intro H
  obtain ⟨⟨_, h⟩, _⟩ := H 4 1 0 (by norm_num) (by decide) le_rfl le_rfl (by norm_num)
    (fun k => k) (id_perm 1) vCE
  have h1 := h 11 0 (by norm_num) (by norm_num) (by simp)
  have eS := rho2_congr (L₁ := 14 * 2 ^ 0) (L₂ := 2 ^ (1 - 0))
    (C := fun r c => xi 4 ^ (fT2 4 1 (fun k => k) vCE ((r * 2 ^ (1 - 0) + c) / 2 ^ 1)
        ((r * 2 ^ (1 - 0) + c) % 2 ^ 1)).val)
    (C' := fun i g => Complex.I ^ ((tabS.getD i []).getD g 0))
    (fun i hi g hg => by
      have hi' : i < 14 := by norm_num at hi; omega
      have hg' : g < 2 := by norm_num at hg; omega
      have e : (i * 2 ^ (1 - 0) + g) / 2 ^ 1 = i := by norm_num; omega
      have e' : (i * 2 ^ (1 - 0) + g) % 2 ^ 1 = g := by norm_num; omega
      rw [e, e', xi_four, tabS_eq i hi' g hg']) 11 0
  have eT := rho2_congr (L₁ := 14 * 2 ^ 0) (L₂ := 2 ^ (1 - 0))
    (C := fun r c => xi 4 ^ (fT2 4 1 (fun k => k) vCE ((r * 2 ^ (1 - 0) + c) / 2 ^ 1)
        ((r * 2 ^ (1 - 0) + c) % 2 ^ 1)
        + ((4 / 2 : ℕ) : ZMod 4) * (bit 1 ((r * 2 ^ (1 - 0) + c) % 2 ^ 1) 1 : ZMod 4)).val)
    (C' := fun i g => Complex.I ^ ((tabT.getD i []).getD g 0))
    (fun i hi g hg => by
      have hi' : i < 14 := by norm_num at hi; omega
      have hg' : g < 2 := by norm_num at hg; omega
      have e : (i * 2 ^ (1 - 0) + g) / 2 ^ 1 = i := by norm_num; omega
      have e' : (i * 2 ^ (1 - 0) + g) % 2 ^ 1 = g := by norm_num; omega
      rw [e, e', xi_four, tabT_eq i hi' g hg']) 11 0
  rw [eS, eT] at h1
  exact tab_shift h1

end Audit.A4067
