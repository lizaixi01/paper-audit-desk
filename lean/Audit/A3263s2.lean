import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3263s2

def IsLeftBrace (G : Type) (add mul : G → G → G) (z : G) : Prop :=
  (∀ a b c : G, add a (add b c) = add (add a b) c) ∧
  (∀ a b : G, add a b = add b a) ∧
  (∀ a : G, add z a = a) ∧
  (∀ a : G, add a z = a) ∧
  (∀ a : G, ∃ b : G, add a b = z ∧ add b a = z) ∧
  (∀ a b c : G, mul a (mul b c) = mul (mul a b) c) ∧
  (∀ a : G, mul z a = a) ∧
  (∀ a : G, mul a z = a) ∧
  (∀ a : G, ∃ b : G, mul a b = z ∧ mul b a = z) ∧
  (∀ a b c : G, add (mul a (add b c)) a = add (mul a b) (mul a c))

def IsoOp {G H : Type} (opG : G → G → G) (opH : H → H → H) : Prop :=
  ∃ e : G ≃ H, ∀ x y : G, e (opG x y) = opH (e x) (e y)

def BraceIso {G H : Type} (addG mulG : G → G → G) (addH mulH : H → H → H) : Prop :=
  ∃ e : G ≃ H,
    (∀ x y : G, e (addG x y) = addH (e x) (e y)) ∧
    (∀ x y : G, e (mulG x y) = mulH (e x) (e y))

def claim_1 : Prop :=
  ∀ p : ℕ, Nat.Prime p →
    (∀ (G : Type) (add mul : G → G → G) (z : G),
      IsLeftBrace G add mul z → Nat.card G = p →
      IsoOp add (fun x y : ZMod p => x + y) ∧
      BraceIso add mul (fun x y : ZMod p => x + y) (fun x y : ZMod p => x + y) ∧
      IsoOp mul (fun x y : ZMod p => x + y)) ∧
    (∀ (G : Type) (add mul : G → G → G) (z : G),
      IsLeftBrace G add mul z → Nat.card G = p * p →
      IsoOp add (fun x y : ZMod (p * p) => x + y) ∨
      IsoOp add (fun u v : ZMod p × ZMod p => (u.1 + v.1, u.2 + v.2))) ∧
    (∀ (G : Type) (add mul : G → G → G) (z : G),
      IsLeftBrace G add mul z → Nat.card G = p * p →
      IsoOp add (fun x y : ZMod (p * p) => x + y) →
      (BraceIso add mul (fun x y : ZMod (p * p) => x + y)
          (fun x y : ZMod (p * p) => x + y) ∧
        IsoOp mul (fun x y : ZMod (p * p) => x + y)) ∨
       (BraceIso add mul (fun x y : ZMod (p * p) => x + y)
          (fun x y : ZMod (p * p) => x + y + (p : ZMod (p * p)) * x * y) ∧
        (p = 2 →
          IsoOp mul (fun u v : ZMod 2 × ZMod 2 => (u.1 + v.1, u.2 + v.2))) ∧
        (p ≠ 2 →
          IsoOp mul (fun x y : ZMod (p * p) => x + y)))) ∧
    (∀ (G : Type) (add mul : G → G → G) (z : G),
      IsLeftBrace G add mul z → Nat.card G = p * p →
      IsoOp add (fun u v : ZMod p × ZMod p => (u.1 + v.1, u.2 + v.2)) →
      (BraceIso add mul (fun u v : ZMod p × ZMod p => (u.1 + v.1, u.2 + v.2))
          (fun u v : ZMod p × ZMod p => (u.1 + v.1, u.2 + v.2)) ∧
        IsoOp mul (fun u v : ZMod p × ZMod p => (u.1 + v.1, u.2 + v.2))) ∨
       (BraceIso add mul (fun u v : ZMod p × ZMod p => (u.1 + v.1, u.2 + v.2))
          (fun u v : ZMod p × ZMod p => (u.1 + v.1 + u.2 * v.2, u.2 + v.2)) ∧
        (p = 2 →
          IsoOp mul (fun x y : ZMod 4 => x + y)) ∧
        (p ≠ 2 →
          IsoOp mul (fun u v : ZMod p × ZMod p => (u.1 + v.1, u.2 + v.2)))))

end Audit.A3263s2
