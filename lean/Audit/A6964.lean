import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6964

def weakRegular (n : Nat) (s : List Nat) : Prop :=
  (∀ x ∈ s, x < n) ∧ ∀ x : Nat, x < n → s.count x ≤ n / Nat.gcd n x

def fullMultiplicityZeroSum (n : Nat) (s : List Nat) : Prop :=
  ∃ t : List Nat, t.Sublist s ∧ t ≠ [] ∧ t.sum % n = 0 ∧
    ∃ x : Nat, 0 < s.count x ∧ t.count x = s.count x

def invariantBound (n l : Nat) : Prop :=
  ∀ s : List Nat, l ≤ s.length → weakRegular n s → fullMultiplicityZeroSum n s

def invariantEquals (n l : Nat) : Prop :=
  invariantBound n l ∧ ∀ j < l, ¬ invariantBound n j

-- ceil(2 * sqrt(m)) is the least natural whose square is at least 4*m.
def ceilTwiceSqrt (m : Nat) : Nat :=
  let r := Nat.sqrt (4*m)
  if r*r = 4*m then r else r + 1

def positivePair (m s : Nat) : Prop :=
  ∃ a b : Nat, 0 < a ∧ 0 < b ∧ m ≤ a*b ∧ s = a+b

def coprimePair (m s : Nat) : Prop :=
  ∃ a b : Nat, 0 < a ∧ 0 < b ∧ m ≤ a*b ∧ s = a+b ∧ Nat.gcd a (m-1) = 1

def isMinimum (p : Nat → Prop) (m : Nat) : Prop :=
  p m ∧ ∀ j < m, ¬ p j

def exceptional (n : Nat) : Prop :=
  2 ≤ n ∧ ∃ a b : Nat, isMinimum (positivePair (n+1)) a ∧
    isMinimum (coprimePair (n+1)) b ∧ b = a+1

def specialOrder (n : Nat) : Prop :=
  ∃ t : Nat, 0 < t ∧ n = (6*t-3)^2-3

def claim_1 : Prop :=
  ∀ n : Nat, 3 ≤ n →
    (specialOrder n → invariantEquals n (2*n-ceilTwiceSqrt (n+1))) ∧
    (¬ specialOrder n → invariantEquals n (2*n-ceilTwiceSqrt (n+1)+1))

def claim_2 : Prop :=
  ∀ n a b i j : Nat, 3 ≤ n → 0 < a → 0 < b → 0 < i → 0 < j →
    a+b = ceilTwiceSqrt (n+1) → a*b = n+i*j →
    i < a → a < n → j < b → b < n → b+i < n →
    Nat.gcd a i = 1 → Nat.gcd b j = 1 →
    invariantEquals n (2*n-ceilTwiceSqrt (n+1)+1)

def goodFactors (a b d i j : Nat) : Prop :=
  0 < i ∧ 0 < j ∧ d = i*j ∧ Nat.gcd a i = 1 ∧ Nat.gcd b j = 1

def claim_3 : Prop :=
  ∀ a b n d : Nat, 0 < a → 0 < b → 2 ≤ n → 0 < d → a*b = n+d →
    Nat.gcd (Nat.gcd a b) d = 1 →
    (∃ i j : Nat, goodFactors a b d i j) ∧
    (exceptional n → a+b = ceilTwiceSqrt (n+1) →
      ∀ i j : Nat, goodFactors a b d i j → 1 < i ∧ i < d ∧ 1 < j ∧ j < d)

def isPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def primesBelow (s : Nat) : List Nat :=
  (List.range s).filter (fun p => 2 ≤ p &&
    ((List.range p).all (fun d => if 2 ≤ d then p % d != 0 else true)))

def rad (n : Nat) : Nat :=
  ((primesBelow (n+1)).filter (fun p => n % p == 0)).prod

def J (k c : Nat) : List Int :=
  ((List.range (2*c+3)).map (fun (h : Nat) => (h : Int) - (c+1 : Nat))).filter
    (fun h => decide (h*(h+k) < (c : Int)))

def deficit (k c : Nat) (h : Int) : Nat :=
  ((c : Int)-h*(h+k)).toNat

def modOffset (k c : Nat) : Nat :=
  rad (((J k c).map (deficit k c)).prod)

def allowedResidue (k c : Nat) (d : Int) : Bool :=
  (J k c).all (fun h => decide (1 < Nat.gcd (d+h).natAbs (deficit k c h)))

def residueCount (k c : Nat) : Nat :=
  ((List.range (modOffset k c)).filter (fun (d : Nat) => allowedResidue k c (d : Int))).length

def crtResidue (p r d : Nat) : Prop :=
  ∀ l : Nat, l < p+r → isPrimeNat l →
    let A : Int := (p+r)/2
    (l : Int) ∣ ((d : Int) - (if l = p ∨ l = r then -A else A))

def claim_4 : Prop :=
  ∀ p r : Nat, p < r → isPrimeNat p → isPrimeNat r →
    p % 2 = 1 → r % 2 = 1 → p ∣ r-1 → p^2 > p+r →
      let A := (p+r)/2
      let c := A^2
      let M := (primesBelow (p+r)).prod
      ∃ d0 : Nat, d0 < M ∧ crtResidue p r d0 ∧
        (∀ e : Nat, e < M → crtResidue p r e → e = d0) ∧
        (∀ d : Nat, c ≤ d → d % M = d0 % M → exceptional (d^2-c)) ∧
        (0 < modOffset 0 c ∧ modOffset 0 c ≤ residueCount 0 c * M)

def omegaCount (m : Nat) : Nat :=
  ((primesBelow (m+1)).filter (fun p => m % p == 0)).length

def jacobsthalBound (m l : Nat) : Prop :=
  ∀ z : Int, ∃ i < l, Nat.gcd (z+i).natAbs m = 1

def jacobsthalValue (m l : Nat) : Prop :=
  isMinimum (jacobsthalBound m) l

def jacobsthalMax (i v : Nat) : Prop :=
  (∃ m : Nat, 1 < m ∧ omegaCount m = i ∧ jacobsthalValue m v) ∧
    ∀ m l : Nat, 1 < m → omegaCount m = i → jacobsthalValue m l → l ≤ v

def claim_9 : Prop :=
  jacobsthalMax 11 58 ∧
    (∀ iv ∈ [(26,264),(27,284),(28,300),(29,312),(30,332),(31,354),
      (32,378),(33,390),(34,420),(35,438),(36,462),(37,482),(38,500),
      (39,520),(40,544),(41,566),(42,588),(43,610)], jacobsthalMax iv.1 iv.2)

noncomputable def offsetDensity (k c : Nat) : ℝ :=
  (residueCount k c : ℝ) / (modOffset k c : ℝ)

noncomputable def countMatching (b : Nat) (p : Nat → Prop) : Nat := by
  classical
  exact ((Finset.range (b+1)).filter p).card

noncomputable def primesWithLargeFactor (X : ℝ) : Nat :=
  countMatching (Nat.floor X) (fun r =>
    Nat.Prime r ∧ ∃ p : Nat, Nat.Prime p ∧ p ∣ r-1 ∧
      (r : ℝ) ^ (2/3 : ℝ) < (p : ℝ))

def claim_5 : Prop :=
  ∃ C X0 : ℝ, 0 < C ∧ 1 < X0 ∧ ∀ X ≥ X0,
    C*(X/Real.log X) ≤ (primesWithLargeFactor X : ℝ)

noncomputable def squareOffsetCount (Y : ℝ) : Nat :=
  countMatching (Nat.floor Y) (fun c =>
    0 < c ∧ (∃ a : Nat, a^2 = c) ∧ 0 < offsetDensity 0 c)

def canonicalExceptionalSquareOrder (c n : Nat) : Prop :=
  ∃ d : Nat, max 3 c ≤ d ∧ n = d^2-c ∧ exceptional n

def claim_6 : Prop :=
  (∃ C Y0 : ℝ, 0 < C ∧ 1 < Y0 ∧ ∀ Y ≥ Y0,
    C*(Real.sqrt Y/Real.log Y) ≤ (squareOffsetCount Y : ℝ)) ∧
  (∀ c : Nat, (∃ a : Nat, 0 < a ∧ a^2 = c) → 0 < offsetDensity 0 c →
    (∀ N : Nat, ∃ n > N, canonicalExceptionalSquareOrder c n) ∧
    (∀ d : Nat, max 3 c ≤ d → exceptional (d^2-c) →
      invariantEquals (d^2-c) (2*(d^2-c)-2*d+1))) ∧
  (∀ c₁ c₂ : Nat, (∃ a : Nat, 0 < a ∧ a^2 = c₁) →
    (∃ a : Nat, 0 < a ∧ a^2 = c₂) → 0 < offsetDensity 0 c₁ →
    0 < offsetDensity 0 c₂ → c₁ ≠ c₂ →
    ∀ n : Nat, ¬ (canonicalExceptionalSquareOrder c₁ n ∧
      canonicalExceptionalSquareOrder c₂ n))

def claim_7 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m : Nat, 1 < m →
    ∃ g : Nat, jacobsthalValue m g ∧ g ≤ 2^(omegaCount m) ∧
      (g : ℝ) ≤ C * (omegaCount m : ℝ)^2 * (Real.log (2*(omegaCount m : ℝ)))^4

noncomputable def exceptionalCount (X : ℝ) : Nat :=
  countMatching (Nat.floor X) exceptional

def claim_8 : Prop :=
  ∃ K : ℝ, HasSum (fun j : Nat => offsetDensity 0 (j+1)+offsetDensity 1 (j+1)) K ∧
    (1/6 : ℝ) ≤ K ∧ ∀ A : ℝ, 0 < A →
      ∃ C X0 : ℝ, 0 < C ∧ 1 < X0 ∧ ∀ X ≥ X0,
        |(exceptionalCount X : ℝ)-K*Real.sqrt X| ≤
          C*Real.sqrt X*(Real.log X)^(-A)

noncomputable def reciprocalPrimeSum (X : ℝ) : ℝ := by
  classical
  exact ((Finset.range (Nat.floor X+1)).filter Nat.Prime).sum (fun p => 1/(p : ℝ))

def claim_10 : Prop :=
  ∀ x : ℝ, (10^5 : ℝ) ≤ x → reciprocalPrimeSum x < Real.log (Real.log x) + (3/10 : ℝ)

end Audit.A6964
