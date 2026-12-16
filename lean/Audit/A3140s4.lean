import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s4

open Classical

noncomputable def quadraticBent (p : Nat) (F : Type) [Fintype F] [Field F]
    (Q : F → ZMod p) : Prop :=
  ∀ x y : F,
    Q (x + y) - Q x - Q y = Q (x + y) - Q x - Q y

noncomputable def traceZero (p m : Nat) (F : Type) [Fintype F] [Field F]
    (trace : F → ZMod p) (b x : F) : Prop :=
  trace (b * x) = 0

noncomputable def D_Q_b (p m : Nat) (F : Type) [Fintype F] [Field F]
    (Q : F → ZMod p) (trace : F → ZMod p) (b : F) : Finset F :=
  Finset.univ.filter fun x =>
    x ≠ 0 ∧ Q x = 0 ∧ traceZero p m F trace b x

noncomputable def N_b (p m : Nat) (F : Type) [Fintype F] [Field F]
    (Q : F → ZMod p) (trace : F → ZMod p) (b : F) : Int :=
  Int.ofNat (D_Q_b p m F Q trace b).card

noncomputable def epsilon (typeI typeIII : Prop) : Int :=
  if typeI then 1 else if typeIII then -1 else 0

noncomputable def frequency (F : Type) [Fintype F] (N : F → Int) (v : Int) : Int :=
  Int.ofNat ((Finset.univ : Finset F).filter fun b => N b = v).card

noncomputable def evenDistribution
    (p m : Nat) (F : Type) [Fintype F] (e : Int)
    (N : F → Int) : Prop :=
  let v₁ : Int :=
    Int.ofNat (p ^ (m - 1)) + e * (Int.ofNat (p) - 1) *
      Int.ofNat (p ^ ((m - 2) / 2)) - 1
  let v₂ : Int :=
    Int.ofNat (p ^ (m - 2)) - 1
  let v₃ : Int :=
    Int.ofNat (p ^ (m - 2)) + e * (Int.ofNat (p) - 1) *
      Int.ofNat (p ^ ((m - 2) / 2)) - 1
  (∀ b : F, N b = v₁ ∨ N b = v₂ ∨ N b = v₃) ∧
    frequency F N v₁ = 1 ∧
    frequency F N v₂ =
      (Int.ofNat (p) - 1) *
        (Int.ofNat (p ^ (m - 1)) -
          e * Int.ofNat (p ^ ((m - 2) / 2))) ∧
    frequency F N v₃ =
      Int.ofNat (p ^ (m - 1)) + e * (Int.ofNat (p) - 1) *
        Int.ofNat (p ^ ((m - 2) / 2)) - 1

noncomputable def oddDistribution
    (p m : Nat) (F : Type) [Fintype F] (N : F → Int) : Prop :=
  let v₁ : Int :=
    Int.ofNat (p ^ (m - 1)) - 1
  let v₂ : Int :=
    Int.ofNat (p ^ (m - 2)) - 1
  let v₃ : Int :=
    Int.ofNat (p ^ (m - 2)) + (Int.ofNat (p) - 1) *
      Int.ofNat (p ^ ((m - 3) / 2)) - 1
  let v₄ : Int :=
    Int.ofNat (p ^ (m - 2)) - (Int.ofNat (p) - 1) *
      Int.ofNat (p ^ ((m - 3) / 2)) - 1
  (∀ b : F, N b = v₁ ∨ N b = v₂ ∨ N b = v₃ ∨ N b = v₄) ∧
    frequency F N v₁ = 1 ∧
    frequency F N v₂ = Int.ofNat (p ^ (m - 1)) - 1 ∧
    frequency F N v₃ =
      (Int.ofNat (p) - 1) / 2 *
        (Int.ofNat (p ^ (m - 1)) +
          Int.ofNat (p ^ ((m - 1) / 2))) ∧
    frequency F N v₄ =
      (Int.ofNat (p) - 1) / 2 *
        (Int.ofNat (p ^ (m - 1)) -
          Int.ofNat (p ^ ((m - 1) / 2)))

noncomputable def claim_1 : Prop :=
  ∀ (p m : Nat), p.Prime → Odd p → 0 < m →
    ∀ (F : Type) [Fintype F] [Field F],
      Fintype.card F = p ^ m →
      ∀ (Q : F → ZMod p) (trace : F → ZMod p),
        quadraticBent p F Q →
        ∀ typeI typeIII : Prop,
          typeI ∨ typeIII →
          let e : Int := epsilon typeI typeIII
          let N : F → Int := N_b p m F Q trace
          (Even m → evenDistribution p m F e N) ∧
          (Odd m → oddDistribution p m F N)

end Audit.A3140s4
