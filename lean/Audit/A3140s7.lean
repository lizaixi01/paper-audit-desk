import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s7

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

def specialFamily (p m : ℕ) {F : Type} [Field F] (π : F → F) : Prop :=
  (∀ x, π x = x^2) ∨
  (∃ k : ℕ, Odd (m / Nat.gcd m k) ∧ ∀ x, π x = x^(p^k+1))

def planarFamily (p m : ℕ) {F : Type} [Field F] (π : F → F) : Prop :=
  specialFamily p m π ∨
  (p = 3 ∧ Odd m ∧ ∀ x, π x = x^10-x^6-x^2) ∨
  (p=3 ∧ Odd m ∧ ∃ u : F, u ≠ 0 ∧ ∀ x, π x = x^10-u*x^6-u^2*x^2) ∨
  (∃ k s : ℕ, ∃ u : F, m=3*k ∧ Nat.gcd k 3=1 ∧ (k:ℤ) ≡ (s:ℤ) [ZMOD 3] ∧
    s≠k ∧ Odd (k/Nat.gcd k s) ∧ orderOf u = p^m-1 ∧
    ∀ x, π x = x^(p^s+1)-u^(p^k-1)*x^(p^k+p^(2*k+s)))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], Odd p → 0 < m →
    ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
      Fintype.card F = p^m → ∀ (π : F → F) (c : F),
      planarFamily p m π → c ≠ 0 →
      let Q := fun x => Algebra.trace (ZMod p) F (c*π x)
      (Odd m → oddConclusion (m:=m) Q) ∧
      (Even m → ∃ ε : ℤ, (ε=1 ∨ ε = -1) ∧ evenConclusion (m:=m) Q ε ∧
        (specialFamily p m π →
          ε = quadraticChar F c * (-1 : ℤ)^(((p-1)/2)^2*(m/2)+1)))

end Audit.A3140s7
