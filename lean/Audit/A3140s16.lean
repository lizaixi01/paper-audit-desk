import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s16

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


noncomputable def tableOdd (p m : ℕ) : Multiset ℚ :=
  let low := ((p:ℚ)-1)*((p:ℚ)^((m:ℤ)-2) - (p:ℚ)^(((m:ℤ)-3)/2))
  let middle := ((p:ℚ)-1)*(p:ℚ)^((m:ℤ)-2)
  let high := ((p:ℚ)-1)*((p:ℚ)^((m:ℤ)-2) + (p:ℚ)^(((m:ℤ)-3)/2))
  Multiset.replicate 1 0 +
  Multiset.replicate ((p-1)*(p^(m-1)+p^((m-1)/2))/2) low +
  Multiset.replicate (p^(m-1)-1) middle +
  Multiset.replicate ((p-1)*(p^(m-1)-p^((m-1)/2))/2) high

noncomputable def tableEven (p m : ℕ) (ε : ℤ) : Multiset ℚ :=
  let middle := ((p:ℚ)-1)*(p:ℚ)^(m-2)
  let other := ((p:ℚ)-1)*((p:ℚ)^(m-2)+(ε:ℚ)*(p:ℚ)^((m-2)/2))
  Multiset.replicate 1 0 +
  Multiset.replicate (((p:ℤ)^(m-1)+ε*((p:ℤ)-1)*(p:ℤ)^((m-2)/2)-1).toNat) middle +
  Multiset.replicate ((p-1)*((p:ℤ)^(m-1)-ε*(p:ℤ)^((m-2)/2)).toNat) other

def oddConclusion {p m : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Fintype F] [Algebra (ZMod p) F] (Q : F → ZMod p) : Prop :=
  (coordinates Q).card = p^(m-1)-1 ∧ Module.finrank (ZMod p) (code Q) = m ∧
  distinctWeights (code Q) 3 ∧ distribution (code Q) = tableOdd p m

def evenConclusion {p m : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Fintype F] [Algebra (ZMod p) F] (Q : F → ZMod p) (ε : ℤ) : Prop :=
  ((coordinates Q).card : ℤ) = (p:ℤ)^(m-1)+ε*((p:ℤ)-1)*(p:ℤ)^((m-2)/2)-1 ∧
  Module.finrank (ZMod p) (code Q) = m ∧
  distinctWeights (code Q) 2 ∧ distribution (code Q) = tableEven p m ε



private theorem pair_bound_left {r m : ℕ} (h : 2*r ≤ m) (i : Fin r) : 2*i.val < m :=
  lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left i.isLt Nat.zero_lt_two) h

private theorem pair_bound_right {r m : ℕ} (h : 2*r ≤ m) (i : Fin r) : 2*i.val+1 < m := by
  have hstep : 2*(i.val+1) ≤ 2*r := Nat.mul_le_mul_left 2 (Nat.succ_le_iff.mpr i.isLt)
  rw [Nat.mul_succ] at hstep
  exact lt_of_lt_of_le (Nat.lt_of_succ_le hstep) h

def hyperbolicPart {p m : ℕ} (r : ℕ) (h : 2*r ≤ m) (x : Fin m → ZMod p) : ZMod p :=
  ∑ i : Fin r, x ⟨2*i.val,pair_bound_left h i⟩ * x ⟨2*i.val+1,pair_bound_right h i⟩

def splitType {p m : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (ZMod p) F]
    (Q : F → ZMod p) : Prop :=
  ∃ (_ : Even m), ∃ e : F ≃ₗ[ZMod p] (Fin m → ZMod p),
    ∀ x, hyperbolicPart (m/2) (Nat.mul_div_le m 2) (e x) = Q x

private theorem last_pair_left {m : ℕ} (hm : 2 ≤ m) : m-2 < m :=
  Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hm) Nat.zero_lt_two

private theorem last_pair_right {m : ℕ} (hm : 2 ≤ m) : m-1 < m :=
  Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hm) Nat.zero_lt_one

def nonsplitType {p m : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (ZMod p) F]
    (Q : F → ZMod p) : Prop :=
  ∃ (_ : Even m) (hm : 2 ≤ m) (ζ : ZMod p), ¬ IsSquare ζ ∧
    ∃ e : F ≃ₗ[ZMod p] (Fin m → ZMod p),
      ∀ x, hyperbolicPart ((m-2)/2) (le_trans (Nat.mul_div_le (m-2) 2) (Nat.sub_le _ _)) (e x) +
        1 * (e x ⟨m-2,last_pair_left hm⟩)^2 + (-ζ)*(e x ⟨m-1,last_pair_right hm⟩)^2 = Q x

def correctSign {p m : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (ZMod p) F]
    (Q : F → ZMod p) (ε : ℤ) : Prop :=
  (ε=1 ∧ splitType (m:=m) Q) ∨ (ε = -1 ∧ nonsplitType (m:=m) Q)

noncomputable def primitiveRoot (p : ℕ) : ℂ :=
  Complex.exp (2*Real.pi*Complex.I/(p:ℂ))

def bent {p m : ℕ} [Fact p.Prime] {F : Type} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (Q : F → ZMod p) : Prop :=
  ∀ lam : F, ‖∑ x : F, primitiveRoot p ^ (Q x - Algebra.trace (ZMod p) F (lam*x)).val‖ =
    (p:ℝ)^((m:ℝ)/2)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], Odd p → 0 < m →
    ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
      Fintype.card F = p^m → ∀ c : Fin (m/2+1) → F,
      let Q := fun x : F => ∑ i : Fin (m/2+1),
        Algebra.trace (ZMod p) F (c i * x^(p^i.val+1))
      bent (m:=m) Q →
      (Odd m → oddConclusion (m:=m) Q) ∧
      (Even m → ∀ ε, correctSign (m:=m) Q ε → evenConclusion (m:=m) Q ε)

end Audit.A3140s16
