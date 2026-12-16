import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3263s4

def IsLeftBraceOps {B : Type*} (add : B → B → B) (zero : B) (neg : B → B)
    (mul : B → B → B) (one : B) (inv : B → B) : Prop :=
  (∀ a b c, add (add a b) c = add a (add b c)) ∧
  (∀ a, add zero a = a) ∧ (∀ a, add (neg a) a = zero) ∧
  (∀ a b, add a b = add b a) ∧
  (∀ a b c, mul (mul a b) c = mul a (mul b c)) ∧
  (∀ a, mul one a = a) ∧ (∀ a, mul (inv a) a = one) ∧
  (∀ a b c, add (mul a (add b c)) a = add (mul a b) (mul a c))

def MulIsomorph {A B : Type*} (mulA : A → A → A) (mulB : B → B → B) : Prop :=
  ∃ f : A ≃ B, ∀ a b, f (mulA a b) = mulB (f a) (f b)

def socleSet {B : Type*} (add : B → B → B) (mul : B → B → B) : Set B :=
  {a | ∀ b, mul a b = add a b}

def binomC (n m : ℕ) : ℕ := Nat.choose n m

def liftP2 (p : ℕ) (x : ZMod p) : ZMod (p ^ 2) := (x.val : ZMod (p ^ 2))

def redP (p : ℕ) (y : ZMod (p ^ 2)) : ZMod p := (y.val : ZMod p)

def mulM (p : ℕ) (a b : ZMod p × ZMod p × ZMod p) :
    ZMod p × ZMod p × ZMod p :=
  (a.1 + b.1 + a.2.2 * b.2.1 - a.2.1 * b.2.2, a.2.1 + b.2.1, a.2.2 + b.2.2)

def mulM3 (p : ℕ) (a b : ZMod (p ^ 2) × ZMod p) : ZMod (p ^ 2) × ZMod p :=
  (a.1 + ((1 + (p : ZMod (p ^ 2))) ^ (a.2.val)) * b.1, a.2 + b.2)

def mulZ3Z9 (a b : ZMod 3 × ZMod 9) : ZMod 3 × ZMod 9 := (a.1 + b.1, a.2 + b.2)

def mulZp3 (p : ℕ) (a b : ZMod (p ^ 3)) : ZMod (p ^ 3) := a + b

def mulZpZp2 (p : ℕ) (a b : ZMod p × ZMod (p ^ 2)) : ZMod p × ZMod (p ^ 2) :=
  (a.1 + b.1, a.2 + b.2)

def mulZpCube (p : ℕ) (a b : ZMod p × ZMod p × ZMod p) :
    ZMod p × ZMod p × ZMod p :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def braceEntry {B : Type*} [Fintype B] (add : B → B → B) (zero : B) (neg : B → B)
    (mul : B → B → B) (one : B) (inv : B → B) (socOrder : ℕ) : Prop :=
  IsLeftBraceOps add zero neg mul one inv ∧
  Nat.card ↥(socleSet add mul) = socOrder

def listedBrace {G : Type*} [Fintype G] (p : ℕ) (ε : ZMod p)
    (add : G → G → G) (zero : G) (neg : G → G)
    (mul : G → G → G) (one : G) (inv : G → G) : Prop :=
  (∃ e : ZMod (p ^ 3) ≃ G,
    (∀ a b, e (a + b) = add (e a) (e b)) ∧
    ((braceEntry add zero neg mul one inv p ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) = e (x₁ + x₂ + (p : ZMod (p ^ 3)) * x₁ * x₂)) ∧
        MulIsomorph mul (mulZp3 p)) ∨
     (braceEntry add zero neg mul one inv (p ^ 2) ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁ + x₂ + ((p : ZMod (p ^ 3)) ^ 2) * x₁ * x₂)) ∧
        MulIsomorph mul (mulZp3 p)) ∨
     (braceEntry add zero neg mul one inv (p ^ 3) ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) = e (x₁ + x₂)) ∧
        MulIsomorph mul (mulZp3 p)))) ∨
  (∃ e : (ZMod p × ZMod (p ^ 2)) ≃ G,
    (∀ a b, e (a + b) = add (e a) (e b)) ∧
    ((∃ lam : ℕ, lam ≤ (p - 1) / 2 ∧
        braceEntry add zero neg mul one inv p ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1,
            x₁.2 + x₂.2 +
              (p : ZMod (p ^ 2)) *
                (liftP2 p ε * liftP2 p x₁.1 + (lam : ZMod (p ^ 2)) * x₁.2) *
                liftP2 p x₂.1 +
              (p : ZMod (p ^ 2)) * x₁.2 * x₂.2)) ∧
        (lam = 0 → MulIsomorph mul (mulZpZp2 p)) ∧
        (lam ≠ 0 → MulIsomorph mul (mulM3 p))) ∨
     (∃ lam : ℕ, lam ≤ (p - 1) / 2 ∧
        braceEntry add zero neg mul one inv p ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1,
            x₁.2 + x₂.2 +
              (p : ZMod (p ^ 2)) *
                (liftP2 p x₁.1 + (lam : ZMod (p ^ 2)) * x₁.2) * liftP2 p x₂.1 +
              (p : ZMod (p ^ 2)) * x₁.2 * x₂.2)) ∧
        (lam = 0 → MulIsomorph mul (mulZpZp2 p)) ∧
        (lam ≠ 0 → MulIsomorph mul (mulM3 p))) ∨
     (∃ lam : ℕ, 1 ≤ lam ∧ lam ≤ p - 1 ∧
        braceEntry add zero neg mul one inv p ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1,
            x₁.2 + x₂.2 +
              (p : ZMod (p ^ 2)) * (lam : ZMod (p ^ 2)) * x₁.2 * liftP2 p x₂.1 +
              (p : ZMod (p ^ 2)) * liftP2 p x₁.1 * x₂.2)) ∧
        (lam = 1 → MulIsomorph mul (mulZpZp2 p)) ∧
        (lam ≠ 1 → MulIsomorph mul (mulM3 p))) ∨
     (braceEntry add zero neg mul one inv p ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1,
            x₁.2 + x₂.2 - (p : ZMod (p ^ 2)) * x₁.2 * liftP2 p x₂.1 +
              (p : ZMod (p ^ 2)) * (liftP2 p x₁.1 + x₁.2) * x₂.2)) ∧
        MulIsomorph mul (mulM3 p)) ∨
     (∃ a : ℕ, a ≤ p - 1 ∧
        braceEntry add zero neg mul one inv p ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1 + redP p (x₁.2 * x₂.2),
            x₁.2 + x₂.2 +
              (p : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) * x₁.2 * liftP2 p x₂.1 +
              (p : ZMod (p ^ 2)) * liftP2 p x₁.1 * x₂.2 +
              (p : ZMod (p ^ 2)) * ((a : ZMod (p ^ 2)) - 1) *
                (binomC x₁.2.val 2 : ZMod (p ^ 2)) * x₂.2)) ∧
        (p ≠ 3 → (a = 1 → MulIsomorph mul (mulZpZp2 p))) ∧
        (p ≠ 3 → (a ≠ 1 → MulIsomorph mul (mulM3 p))) ∧
        (p = 3 → (a = 1 → MulIsomorph mul mulZ3Z9)) ∧
        (p = 3 → ((a : ZMod 3) = -1 → MulIsomorph mul (mulM 3))) ∧
        (p = 3 → (a = 0 → MulIsomorph mul (mulM3 3)))) ∨
     (∃ a : ℕ, a ≤ p - 1 ∧
        braceEntry add zero neg mul one inv p ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1 + redP p (x₁.2 * x₂.2),
            x₁.2 + x₂.2 +
              (p : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) * x₁.2 * liftP2 p x₂.1 +
              (p : ZMod (p ^ 2)) * liftP2 p ε * liftP2 p x₁.1 * x₂.2 +
              (p : ZMod (p ^ 2)) * ((a : ZMod (p ^ 2)) - liftP2 p ε) *
                (binomC x₁.2.val 2 : ZMod (p ^ 2)) * x₂.2)) ∧
        (p ≠ 3 → ((a : ZMod p) = ε → MulIsomorph mul (mulZpZp2 p))) ∧
        (p ≠ 3 → ((a : ZMod p) ≠ ε → MulIsomorph mul (mulM3 p))) ∧
        (p = 3 → (a = 1 → MulIsomorph mul (mulM3 3))) ∧
        (p = 3 → ((a : ZMod 3) = -1 → MulIsomorph mul (mulZpCube 3))) ∧
        (p = 3 → (a = 0 → MulIsomorph mul (mulM3 3)))) ∨
     (braceEntry add zero neg mul one inv (p ^ 2) ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1,
            x₁.2 + x₂.2 + (p : ZMod (p ^ 2)) * liftP2 p x₁.1 * x₂.2)) ∧
        MulIsomorph mul (mulM3 p)) ∨
     (braceEntry add zero neg mul one inv (p ^ 2) ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1,
            x₁.2 + x₂.2 + (p : ZMod (p ^ 2)) * x₁.2 * x₂.2)) ∧
        MulIsomorph mul (mulZpZp2 p)) ∨
     (braceEntry add zero neg mul one inv (p ^ 2) ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1,
            x₁.2 + x₂.2 + (p : ZMod (p ^ 2)) * x₁.2 * liftP2 p x₂.1)) ∧
        MulIsomorph mul (mulM3 p)) ∨
     (braceEntry add zero neg mul one inv (p ^ 2) ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1,
            x₁.2 + x₂.2 + (p : ZMod (p ^ 2)) * liftP2 p x₁.1 * liftP2 p x₂.1)) ∧
        MulIsomorph mul (mulZpZp2 p)) ∨
     (braceEntry add zero neg mul one inv (p ^ 2) ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1,
            x₁.2 + x₂.2 +
              (p : ZMod (p ^ 2)) * (liftP2 p x₁.1 + x₁.2) * liftP2 p x₂.1)) ∧
        MulIsomorph mul (mulM3 p)) ∨
     (braceEntry add zero neg mul one inv (p ^ 2) ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1 + redP p (x₁.2 * x₂.2), x₁.2 + x₂.2)) ∧
        MulIsomorph mul (mulZpZp2 p)) ∨
     (braceEntry add zero neg mul one inv (p ^ 2) ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1 + redP p (x₁.2 * x₂.2),
            x₁.2 + x₂.2 + (p : ZMod (p ^ 2)) * x₁.2 * liftP2 p x₂.1 +
              (p : ZMod (p ^ 2)) * (binomC x₁.2.val 2 : ZMod (p ^ 2)) * x₂.2)) ∧
        MulIsomorph mul (mulM3 p)) ∨
     (braceEntry add zero neg mul one inv (p ^ 2) ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1 + redP p (x₁.2 * x₂.2),
            x₁.2 + x₂.2 +
              (p : ZMod (p ^ 2)) * liftP2 p ε * x₁.2 * liftP2 p x₂.1 +
              (p : ZMod (p ^ 2)) * liftP2 p ε *
                (binomC x₁.2.val 2 : ZMod (p ^ 2)) * x₂.2)) ∧
        MulIsomorph mul (mulM3 p)) ∨
     (braceEntry add zero neg mul one inv (p ^ 3) ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) = e (x₁.1 + x₂.1, x₁.2 + x₂.2)) ∧
        MulIsomorph mul (mulM3 p)))) ∨
  (∃ e : (ZMod p × ZMod p × ZMod p) ≃ G,
    (∀ a b, e (a + b) = add (e a) (e b)) ∧
    ((braceEntry add zero neg mul one inv p ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1 - x₁.2.2 * x₂.2.1 + x₁.2.1 * x₂.2.2,
            x₁.2.1 + x₂.2.1, x₁.2.2 + x₂.2.2)) ∧
        MulIsomorph mul (mulM p)) ∨
     (∃ lam : ℕ, lam ≤ (p - 1) / 2 ∧
        braceEntry add zero neg mul one inv p ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1 + (x₁.2.1 + (lam : ZMod p) * x₁.2.2) * x₂.2.1 +
              x₁.2.2 * x₂.2.2,
            x₁.2.1 + x₂.2.1, x₁.2.2 + x₂.2.2)) ∧
        (lam = 0 → MulIsomorph mul (mulZpCube p)) ∧
        (lam ≠ 0 → MulIsomorph mul (mulM p))) ∨
     (∃ lam : ℕ, lam ≤ (p - 1) / 2 ∧
        braceEntry add zero neg mul one inv p ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1 + (ε * x₁.2.1 + (lam : ZMod p) * x₁.2.2) * x₂.2.1 +
              x₁.2.2 * x₂.2.2,
            x₁.2.1 + x₂.2.1, x₁.2.2 + x₂.2.2)) ∧
        (lam = 0 → MulIsomorph mul (mulZpCube p)) ∧
        (lam ≠ 0 → MulIsomorph mul (mulM p))) ∨
     (∃ c : ZMod p,
        braceEntry add zero neg mul one inv p ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1 + c * x₁.2.2 * x₂.2.1 + x₁.2.1 * x₂.2.2 +
              (c - 1) * (binomC x₁.2.2.val 2 : ZMod p) * x₂.2.2,
            x₁.2.1 + x₂.2.1 + x₁.2.2 * x₂.2.2, x₁.2.2 + x₂.2.2)) ∧
        (p = 3 → (c = 0 → MulIsomorph mul (mulM 3))) ∧
        (p = 3 → (c = 1 → MulIsomorph mul mulZ3Z9)) ∧
        (p = 3 → (c ≠ 0 → c ≠ 1 → MulIsomorph mul (mulM3 3))) ∧
        (p ≠ 3 → (c = 1 → MulIsomorph mul (mulZpCube p))) ∧
        (p ≠ 3 → (c ≠ 1 → MulIsomorph mul (mulM p)))) ∨
     (braceEntry add zero neg mul one inv (p ^ 2) ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1 + x₁.2.1 * x₂.2.1, x₁.2.1 + x₂.2.1, x₁.2.2 + x₂.2.2)) ∧
        MulIsomorph mul (mulZpCube p)) ∨
     (braceEntry add zero neg mul one inv (p ^ 2) ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1 + x₁.2.2 * x₂.2.1, x₁.2.1 + x₂.2.1, x₁.2.2 + x₂.2.2)) ∧
        MulIsomorph mul (mulM p)) ∨
     (braceEntry add zero neg mul one inv (p ^ 2) ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1 + x₁.2.2 * x₂.2.1 +
              (binomC x₁.2.2.val 2 : ZMod p) * x₂.2.2,
            x₁.2.1 + x₂.2.1 + x₁.2.2 * x₂.2.2, x₁.2.2 + x₂.2.2)) ∧
        (p = 3 → MulIsomorph mul (mulM3 3)) ∧
        (p ≠ 3 → MulIsomorph mul (mulM p))) ∨
     (braceEntry add zero neg mul one inv (p ^ 3) ∧
        (∀ x₁ x₂, mul (e x₁) (e x₂) =
          e (x₁.1 + x₂.1, x₁.2.1 + x₂.2.1, x₁.2.2 + x₂.2.2)) ∧
        MulIsomorph mul (mulZpCube p))))

def claim_1 : Prop :=
  ∀ (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ε : ZMod p) (hε : ¬ IsSquare ε),
    ∀ (G : Type*) [Fintype G] [AddCommGroup G] [Group G],
      Fintype.card G = p ^ 3 →
      (∀ a b c : G, a * (b + c) + a = a * b + a * c) →
      listedBrace p ε (· + ·) (0 : G) Neg.neg (· * ·) (1 : G) Inv.inv

end Audit.A3263s4
