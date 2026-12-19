import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7893

open Filter Finset ArithmeticFunction

noncomputable def factors (k n : ℕ) : ℝ := ((ArithmeticFunction.zeta ^ k) n : ℕ)
noncomputable def primeCount (n : ℕ) : ℝ := (n.primeFactors.card : ℝ)
noncomputable def primePowerCount (n : ℕ) : ℝ := (2:ℝ)^n.primeFactors.card
noncomputable def squareIndicator (n : ℕ) : ℝ := by
  classical exact if Squarefree n then 1 else 0

noncomputable def mainTerm (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  f (m+1) / (((m:ℝ)+1)*((m:ℝ)+2))

noncomputable def floorSum (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, f ⌊x/(n:ℝ)⌋₊

def errorBound (f : ℕ → ℝ) (θ : ℝ) : Prop :=
  Summable (mainTerm f) ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ x : ℝ in atTop, |floorSum f x - x * ∑' m, mainTerm f m| ≤ C * x^(θ+ε)

def claim_1 : Prop :=
  errorBound primeCount (53/110) ∧ errorBound primePowerCount (9/19) ∧
  errorBound squareIndicator (2/5) ∧
  ∀ k : ℕ, 2 ≤ k → errorBound (factors k) ((5*(k:ℝ)-1)/(10*(k:ℝ)-1))

noncomputable def wave (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)
noncomputable def band (a b : ℝ) := Finset.Ioc ⌊a⌋₊ ⌊b⌋₊
noncomputable def shell (M : ℝ) := band M (2*M)
noncomputable def phaseSum (a b : ℝ) (f : ℝ → ℝ) :=
  ∑ n ∈ band a b, wave (f (n:ℝ))

-- One-dimensional exponent pairs, with derivatives of y*x^(-σ) as reference.
def exponentPair (κ l : ℝ) : Prop :=
  0 ≤ κ ∧ κ ≤ 1/2 ∧ 1/2 ≤ l ∧ l ≤ 1 ∧
  ∀ σ : ℝ, 0 < σ → ∃ (P : ℕ) (c C : ℝ), 1 ≤ P ∧ 0 < c ∧ c < 1/2 ∧ 0 < C ∧
    ∀ (N y a b : ℝ) (f : ℝ → ℝ), 1 ≤ N → N^σ ≤ y → N ≤ a → a < b → b ≤ 2*N →
      ContDiffOn ℝ P f (Set.Ioc a b) →
      (∀ x ∈ Set.Ioc a b, ∀ p : ℕ, p < P →
        let q := iteratedDeriv p (fun t : ℝ => y * t^(-σ)) x
        |iteratedDerivWithin (p+1) f (Set.Ioc a b) x - q| ≤ c * |q|) →
      ‖phaseSum a b f‖ ≤ C * (y / N^σ)^κ * N^l

noncomputable def triple (α β γ δ X H M N : ℝ) (a : ℕ → ℕ → ℂ) (b : ℕ → ℂ) :=
  ∑ h ∈ shell H, ∑ m ∈ shell M, ∑ n ∈ shell N,
    a h m * b n * wave (X * (M^β * N^γ / H^α) * ((h:ℝ)^α / ((m:ℝ)^β*(n:ℝ)^γ+δ)))

def claim_2 : Prop :=
  ∀ α β γ ε : ℝ, 0 < α → 0 < β → 0 < γ → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (κ l X H M N δ : ℝ) (a : ℕ → ℕ → ℂ) (b : ℕ → ℂ),
      exponentPair κ l → 0 < X → 1 ≤ H → 1 ≤ M → 1 ≤ N → H ≤ M^(β-1)*N^γ →
      0 ≤ δ → δ ≤ 1/ε → (∀ h m, ‖a h m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      ‖triple α β γ δ X H M N a b‖ ≤
        C * ((X^κ * H^(2+κ) * M^(2+κ) * N^(1+κ+l))^(1/(2+2*κ)) +
           H*M*N^(1/2:ℝ) + (H*M)^(1/2:ℝ)*N + X^(-(1/2:ℝ))*H*M*N) * X^ε

noncomputable def psi (t : ℝ) := Int.fract t - 1/2
noncomputable def phi (t : ℝ) := Real.pi * t * (1-|t|) * Real.cot (Real.pi*t) + |t|
noncomputable def modes (H : ℝ) := Finset.Icc (-⌊H⌋) ⌊H⌋

noncomputable def fourierPart (x H : ℝ) : ℂ :=
  -(∑ h ∈ (modes H).erase 0,
    (phi ((h:ℝ)/(H+1)):ℂ) * wave ((h:ℝ)*x) / (2*Real.pi*Complex.I*h))

noncomputable def remainderLimit (x H : ℝ) : ℂ :=
  (1/(2*H+2) : ℝ) * ∑ h ∈ modes H,
    ((1 - |(h:ℝ)|/(H+1):ℝ):ℂ) * wave ((h:ℝ)*x)

def claim_3 : Prop :=
  ∀ x H : ℝ, 1 ≤ x → 1 ≤ H → ∃ R : ℂ, (psi x:ℂ) = fourierPart x H + R ∧
    (remainderLimit x H).im = 0 ∧ ‖R‖ ≤ (remainderLimit x H).re

noncomputable def oscillation (f : ℕ → ℝ) (x D δ : ℝ) :=
  ∑ d ∈ shell D, f d * psi (x / ((d:ℝ)+δ))

noncomputable def weights (n : ℕ) := ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d

def claim_4 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x D δ : ℝ,
    3 ≤ x → 0 < D → D ≤ x^(57/103:ℝ) → 0 ≤ δ → δ ≤ 1/ε →
    |oscillation weights x D δ| ≤ C * ((x^19*D^87)^(1/133:ℝ) +
      (x^171*D^624)^(1/1026:ℝ)) * x^ε

def claim_5 : Prop :=
  ∀ (k : ℕ) (ε : ℝ), 2 ≤ k → 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x D δ : ℝ,
    3 ≤ x → 1 ≤ D → D ≤ x^(min (4*(k:ℝ)/(5*(k:ℝ)+1)) ((k:ℝ)/(2*(k:ℝ)-2))) →
    0 ≤ δ → δ ≤ 1/ε →
    |oscillation (factors k) x D δ| ≤ C * (x^k * D^(4*k-1))^(1/(6*(k:ℝ))) * x^ε

def claim_6 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x D δ : ℝ,
    3 ≤ x → 1 ≤ D → D ≤ x^(8/11:ℝ) → 0 ≤ δ → δ ≤ 1/ε →
    |oscillation primePowerCount x D δ| ≤ C * (x^2 * D^7)^(1/12:ℝ) * x^ε

def claim_7 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x D δ : ℝ,
    3 ≤ x → 1 ≤ D → D ≤ x^(8/11:ℝ) → 0 ≤ δ → δ ≤ 1/ε →
    |oscillation squareIndicator x D δ| ≤ C * ((x*D^3)^(1/7:ℝ) + (x*D^2)^(1/6:ℝ)) * x^ε

theorem phi_even (t : ℝ) : phi (-t) = phi t := by
  simp only [phi,abs_neg,mul_neg,Real.cot_eq_cos_div_sin,Real.cos_neg,Real.sin_neg,div_neg]
  ring

-- At integral x only the zero-frequency correction and the total triangle weight matter.
theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  obtain ⟨R,eq,_,lim⟩ := h 1 (3/2) le_rfl (by norm_num)
  have m : modes (3/2) = {(-1:ℤ),0,1} := by
    norm_num [modes]
    ext x
    simp
    omega
  have s : (modes (3/2)).erase 0 = {(-1:ℤ),1} := by rw [m];decide
  have w : wave 1 = 1 := by simp [wave,Complex.exp_two_pi_mul_I]
  have v : wave (-1) = 1 := by simp [wave, Complex.exp_neg, Complex.exp_two_pi_mul_I]
  have main : fourierPart 1 (3/2) = 0 := by
    rw [fourierPart,s]
    norm_num [v,w,neg_div,phi_even]
    ring
  have remainder : (remainderLimit 1 (3/2)).re = 11/25 := by
    have z : wave 0 = 1 := by simp [wave]
    rw [remainderLimit,m]
    norm_num [v,w,z]
  have u : psi 1 = -1/2 := by norm_num [psi]
  rw [u,main,zero_add] at eq
  rw [← eq,Complex.norm_real,Real.norm_eq_abs,remainder] at lim
  norm_num at lim

end Audit.A7893
