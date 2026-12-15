import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s14

def sl2 (a b c d : ℤ) : Prop := a * d - b * c = 1

def gam0 (n : ℤ) (a b c d : ℤ) : Prop := sl2 a b c d ∧ n ∣ c

def gam0nh (n h : ℤ) (a b c d : ℤ) : Prop :=
  (a : ℚ) * d - (n : ℚ) * c * ((b : ℚ) / h) = 1

def gam0nhsemi (n h : ℤ) (a b c d : ℤ) : Prop :=
  gam0nh n h a b c d ∧ a * c ≡ b * d [ZMOD h]

def qnMem (n C D : ℤ) (t : ℤ × ℤ × ℤ × ℤ × ℤ) : Prop :=
  let (α, β, γ, r, s) := t
  0 < α ∧ 0 < γ ∧ β ^ 2 - 4 * n * α * γ = D ∧
    Int.gcd r (n * s) = 1 ∧
    n * α * r ^ 2 + β * r * (n * s) + γ * (n * s) ^ 2 = n * C

def qnhMem (n h C D : ℤ) (t : ℤ × ℤ × ℤ × ℤ × ℤ) : Prop :=
  let (α, β, γ, r, s) := t
  0 < α ∧ 0 < γ ∧ h * β ^ 2 - 4 * n * α * γ = h * D ∧
    γ ≡ α [ZMOD h] ∧
    Int.gcd r ((n / h) * s) = 1 ∧
    h * (n * α * r ^ 2 + β * n * r * s) + γ * n ^ 2 * s ^ 2 = h * C

def actn (n : ℤ) (a b c d : ℤ) (t : ℤ × ℤ × ℤ × ℤ × ℤ) :
    ℤ × ℤ × ℤ × ℤ × ℤ :=
  let (α, β, γ, r, s) := t
  (α * a ^ 2 + (c / n) * (β * a + γ * c),
   2 * n * α * a * b + β * (a * d + b * c) + 2 * γ * c * d,
   n * α * b ^ 2 + β * b * d + γ * d ^ 2,
   d * r - b * (n * s),
   a * s - (c / n) * r)

def orbA (n C D : ℤ) (x y : {t : ℤ × ℤ × ℤ × ℤ × ℤ // qnMem n C D t}) : Prop :=
  ∃ a b c d : ℤ, gam0 n a b c d ∧ actn n a b c d x.val = y.val

def acth (n h : ℤ) (a b c d : ℤ) (t : ℤ × ℤ × ℤ × ℤ × ℤ) :
    ℤ × ℤ × ℤ × ℤ × ℤ :=
  let (α, β, γ, r, s) := t
  (α * a ^ 2 + β * a * c + (n / h) * γ * c ^ 2,
   2 * (n / h) * α * a * b + β * (a * d + (n / h) * b * c) +
     2 * γ * (n / h) * c * d,
   (n / h) * α * b ^ 2 + β * b * d + γ * d ^ 2,
   r * a + (n / h) * s * b,
   r * c + s * d)

def orbB (n h C D : ℤ)
    (x y : {t : ℤ × ℤ × ℤ × ℤ × ℤ // qnhMem n h C D t}) : Prop :=
  ∃ a b c d : ℤ, gam0nhsemi n h a b c d ∧ acth n h a b c d x.val = y.val

def msA (n C D : ℤ) : Type :=
  {m : ℤ // 0 ≤ m ∧ m < 2 * n * C ∧ m ^ 2 ≡ D [ZMOD 4 * n * C]}

def msB (n h C D : ℤ) : Type :=
  {m : ℤ // 0 ≤ m ∧ m < 2 * n * C ∧
    m ^ 2 ≡ D + 4 * C ^ 2 * (n / h) [ZMOD 4 * n * C]}

def claim_1 : Prop :=
  ∀ n : ℤ, 1 ≤ n →
    ∀ C D : ℤ, 0 < C → D < 0 →
      (∃ f : msA n C D → Quot (orbA n C D), Function.Bijective f) ∧
      ∀ h : ℤ, h ∣ n → h ∣ 24 → Int.gcd (n / h - 1) h = 1 →
        ∃ f : msB n h C D → Quot (orbB n h C D), Function.Bijective f

end Audit.A2892s14
