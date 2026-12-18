import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s9

open scoped BigOperators
open Classical

noncomputable def coordinates {p : ℕ} {F : Type} [Field F] [Fintype F]
    (Q : F → ZMod p) : Finset F :=
  Finset.univ.filter (fun x => x ≠ 0 ∧ Q x = 0)

noncomputable def evaluation {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Fintype F] [Algebra (ZMod p) F] (D : Finset F) :
    F →ₗ[ZMod p] (D → ZMod p) where
  toFun b := fun x => Algebra.trace (ZMod p) F (b*x.val)
  map_add' a b := by
    funext x
    change Algebra.trace (ZMod p) F ((a+b)*x.val) =
      Algebra.trace (ZMod p) F (a*x.val) + Algebra.trace (ZMod p) F (b*x.val)
    rw [add_mul,map_add]
  map_smul' c b := by
    funext x
    change Algebra.trace (ZMod p) F ((c • b)*x.val) =
      c • Algebra.trace (ZMod p) F (b*x.val)
    rw [Algebra.smul_mul_assoc,map_smul]

noncomputable def code {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Fintype F] [Algebra (ZMod p) F] (Q : F → ZMod p) :
    Submodule (ZMod p) (coordinates Q → ZMod p) :=
  (evaluation (p:=p) (coordinates Q)).range

noncomputable def frequency {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]
    (C : Submodule (ZMod p) (ι → ZMod p)) (w : ℕ) : ℕ :=
  (Finset.univ.filter (fun v : C => hammingNorm v.val = w)).card

def distinctWeights {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]
    (C : Submodule (ZMod p) (ι → ZMod p)) (n : ℕ) : Prop :=
  ((Finset.Icc 1 (Fintype.card ι)).filter (fun w => frequency C w ≠ 0)).card = n

noncomputable def distribution {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]
    (C : Submodule (ZMod p) (ι → ZMod p)) : Multiset ℚ :=
  (Finset.univ : Finset C).val.map (fun w => (hammingNorm w.val : ℚ))


noncomputable def enumerator {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]
    (C : Submodule (ZMod p) (ι → ZMod p)) : Polynomial ℕ :=
  1 + ∑ w ∈ Finset.Icc 1 (Fintype.card ι),
    Polynomial.C (frequency C w) * Polynomial.X^w

def distance {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]
    (C : Submodule (ZMod p) (ι → ZMod p)) (d : ℕ) : Prop :=
  (∀ w : C, w.val ≠ 0 → d ≤ hammingNorm w.val) ∧
  ∃ w : C, w.val ≠ 0 ∧ hammingNorm w.val = d

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
    Fintype.card F = 3^6 → ∀ β : F, orderOf β = 3^6-1 →
      let Q := fun x : F => Algebra.trace (ZMod 3) F (x^(3^2+1))
      let Qβ := fun x : F => Algebra.trace (ZMod 3) F (β*x^(3^2+1))
      ((coordinates Q).card = 224 ∧
      Module.finrank (ZMod 3) (code Q) = 6 ∧ distance (code Q) 144 ∧
      enumerator (code Q) = 1 + Polynomial.C 504*Polynomial.X^144 + Polynomial.C 224*Polynomial.X^162) ∧
      ((coordinates Qβ).card = 260 ∧
      Module.finrank (ZMod 3) (code Qβ) = 6 ∧ distance (code Qβ) 162 ∧
      enumerator (code Qβ) = 1 + Polynomial.C (260^162) + Polynomial.C 468*Polynomial.X^180)

end Audit.A3140s9
