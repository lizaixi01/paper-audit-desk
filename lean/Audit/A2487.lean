import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Audit.A2487

open Real

noncomputable def firstSum (m : ℕ) : ℝ :=
  (∑ k ∈ Finset.range m, (-1:ℝ)^k * (Nat.choose (2*m) k : ℝ) * ((m:ℝ)-k)^(2*m-1)) +
  2 * ∑ k ∈ Finset.Ico 1 m, (-1:ℝ)^k *
    ∑ j ∈ Finset.range (m-k), (-1:ℝ)^j * (Nat.choose (2*m) j : ℝ) * ((m:ℝ)-k-j)^(2*m-1)

noncomputable def weightedSum (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2*m),
    let l := i + 1
    (-1:ℝ)^l / 2^l * (1/(l:ℝ) - 1/((m:ℝ)+1)) * (Nat.choose (2*m+1) l : ℝ) *
      ∑ q ∈ Finset.range (l+1), (Nat.choose l q : ℝ) * (2*(q:ℝ)-l)^(2*m)

noncomputable def tangentNumber (m : ℕ) : ℝ := iteratedDeriv (2*m-1) Real.tan 0

noncomputable def convolution (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, (Nat.choose (2*m) (2*k-1) : ℝ) * a k * a (m-k+1)

def claim_1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    tangentNumber m = firstSum m ∧
    tangentNumber m = (-1:ℝ)^m * weightedSum m ∧
    tangentNumber (m+1) = convolution tangentNumber m

theorem atOne : firstSum 1 = 1 ∧ weightedSum 1 = -(3/2) := by
  norm_num [firstSum, weightedSum, Finset.sum_range_succ, Nat.choose]

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have h' := (h 1 le_rfl).1.symm.trans (h 1 le_rfl).2.1
  norm_num [atOne.1, atOne.2] at h'

def offset (n : ℕ) := if n % 2 = 0 then 1 else 0

noncomputable def coeffA (p q : ℕ) : ℝ :=
  (-1:ℝ)^((q-offset p)/2) * (1-(-1:ℝ)^(p-q)) *
    ∑ l ∈ Finset.range ((p-q-1)/2+1), (-1:ℝ)^l * (Nat.choose (p+1) l : ℝ) *
      (((p:ℝ)-q-1)/2-l+1)^p

noncomputable def harmonicTerm (n : ℕ) (x : ℝ) (g : ℝ → ℝ) (j : ℕ) : ℝ :=
  coeffA n (2*j+offset n) * g (((2*j+offset n : ℕ):ℝ)*x)

noncomputable def trigSum (n : ℕ) (x : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 + (offset n:ℝ))/2 * harmonicTerm n x g 0 +
    ∑ j ∈ Finset.Icc 1 ((n-1-offset n)/2), s^j * harmonicTerm n x g j

def claim_3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
    (Real.cos x ≠ 0 → iteratedDeriv n Real.tan x =
      1 / Real.cos x^(n+1) *
       trigSum n x (fun y => Real.sin (y + (1-(offset n:ℝ))*(π/2))) 1) ∧
    (Real.sin x ≠ 0 → iteratedDeriv n Real.cot x =
      (-1:ℝ)^n / Real.sin x^(n+1) * trigSum n x Real.cos (-1))

noncomputable def bell (x : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | _+1, 0 => 0
  | 0, _+1 => 0
  | m+1, k+1 => ∑ i ∈ Finset.range (m+1),
      (Nat.choose m i : ℝ) * x (i+1) * bell x (m-i) k
termination_by _ k => k

noncomputable def printedArgs (m k : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  if 4 < j ∧ j = m-k+1 then -Real.cos (x + ((m:ℝ)-k)*π/2)
  else Real.cos (x + ((j:ℝ)-1)*π/2)

noncomputable def wave (l m : ℕ) (x phase sign : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ q ∈ Finset.range (l+1), sign^q * (Nat.choose l q : ℝ) *
    (2*(q:ℝ)-l)^m * g (phase + (2*(q:ℝ)-l)*x)

noncomputable def cosPart (m n k : ℕ) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ l ∈ Finset.range (k+1), (-1:ℝ)^l/2^l * (Nat.choose k l : ℝ) *
    (1 / Real.cos x^l) * wave l m x (π*n/2) 1 g

noncomputable def sinPart (m n k : ℕ) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ l ∈ Finset.range (k+1), (1:ℝ)/2^l * (Nat.choose k l : ℝ) *
    (1 / Real.sin x^l) * wave l m x (((n:ℝ)-l)*π/2) (-1) g

def powers : Prop :=
  ∀ k m : ℕ, (k,m) ≠ (0,0) → ∀ x : ℝ,
    iteratedDeriv m (fun y => Real.sin y ^ k) x =
      (-1:ℝ)^k / 2^k * wave k m x (((m:ℝ)-k)*π/2) (-1) Real.cos ∧
    iteratedDeriv m (fun y => Real.cos y ^ k) x =
      1 / 2^k * wave k m x (π*m/2) 1 Real.cos ∧
    wave k m x (((m:ℝ)-k)*π/2) (-1) Real.sin = 0 ∧
    wave k m x (π*m/2) 1 Real.sin = 0

def bells : Prop :=
  ∀ m k : ℕ, 1 ≤ k → k ≤ m → ∀ x : ℝ,
    (Real.cos x ≠ 0 →
      bell (fun j => -Real.sin (x + ((j:ℝ)-1)*π/2)) m k =
        (-1:ℝ)^k / (k.factorial:ℝ) * Real.cos x^k * cosPart m m k x Real.cos) ∧
    (Real.sin x ≠ 0 → bell (printedArgs m k x) m k =
        (-1:ℝ)^k / (k.factorial:ℝ) * Real.sin x^k * sinPart m m k x Real.cos)

def ratios : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
    (Real.cos x ≠ 0 → iteratedDeriv n Real.tan x =
      -(∑ k ∈ Finset.Icc 1 (n+1), (1/(k:ℝ)) * cosPart (n+1) n k x Real.sin)) ∧
    (Real.sin x ≠ 0 → iteratedDeriv n Real.cot x =
      ∑ k ∈ Finset.Icc 1 (n+1), (1/(k:ℝ)) * sinPart (n+1) n k x Real.sin)

def claim_4 : Prop := powers ∧ bells ∧ ratios

theorem cosThreePi : Real.cos (3*π) = -1 := by
  rw [show 3*π = 2*π+π by ring, Real.cos_add_pi, Real.cos_two_pi]

set_option maxHeartbeats 900000 in
theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  have e := (h.2.1 6 1 le_rfl (by decide) (π/2)).2 (by simp)
  have u : π/2 + 5*π/2 = 3*π := by ring
  have v : 5*π/2 + -(π/2) = 2*π := by ring
  have w : 5*π/2 + π/2 = 3*π := by ring
  norm_num [bell, printedArgs, sinPart, wave, Finset.sum_range_succ, Nat.choose,
    u, v, w, cosThreePi, Real.cos_two_pi] at e

noncomputable def bern (m : ℕ) : ℝ := iteratedDeriv (2*m) (fun z : ℝ => if z = 0 then 1 else z/(Real.exp z-1)) 0
noncomputable def zetaEven (m : ℕ) : ℝ := ∑' k : ℕ, (1:ℝ)/((k:ℝ)+1)^(2*m)
noncomputable def genocchi (m : ℕ) : ℝ := iteratedDeriv (2*m) (fun z : ℝ => 2*z/(Real.exp z+1)) 0
noncomputable def eulerAtZero (m : ℕ) : ℝ := iteratedDeriv (2*m-1) (fun z : ℝ => 2/(Real.exp z+1)) 0
noncomputable def bSeq (m : ℕ) : ℝ := ((2:ℝ)^(2*m)-1)/(2*m)*bern m
noncomputable def zSeq (m : ℕ) : ℝ :=
  (-1:ℝ)^m * ((2*m).factorial:ℝ) * (2^(2*m)-1) / ((2*π)^(2*m)*m) * zetaEven m
noncomputable def gSeq (m : ℕ) : ℝ := genocchi m / m

def claim_5 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    bern m = (-1:ℝ)^(m-1) * m / (2^(2*m-1)*(2^(2*m)-1)) * firstSum m ∧
    bern m = -(m:ℝ) / (2^(2*m-1)*(2^(2*m)-1)) * weightedSum m ∧
    bSeq (m+1) = -convolution bSeq m ∧
    zetaEven m = π^(2*m)*m / (((2*m).factorial:ℝ)*(2^(2*m)-1)) * firstSum m ∧
    zetaEven m = (-1:ℝ)^m * π^(2*m)*m / (((2*m).factorial:ℝ)*(2^(2*m)-1)) * weightedSum m ∧
    zSeq (m+1) = convolution zSeq m ∧
    genocchi m = (-1:ℝ)^m * m / 2^(2*(m-1)) * firstSum m ∧
    genocchi m = 2*(m:ℝ) / 2^(2*m-1) * weightedSum m ∧
    gSeq (m+1) = 1/4 * convolution gSeq m ∧
    eulerAtZero m = (-1:ℝ)^m / 2^(2*m-1) * firstSum m ∧
    eulerAtZero m = 1 / 2^(2*m-1) * weightedSum m ∧
    eulerAtZero (m+1) = 1/2 * convolution eulerAtZero m

theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  have e := (h 1 le_rfl).1.symm.trans (h 1 le_rfl).2.1
  norm_num [atOne.1, atOne.2] at e

end Audit.A2487
