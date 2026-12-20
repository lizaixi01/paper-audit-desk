import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8656

-- Auxiliary definitions for arXiv:1906.07368 (Chen, Wang, Xia).
-- All groups in the paper are finite (p. 1: all groups considered are finite).

-- The double coset H x H as a set.
def dcSet {G : Type*} [Group G] (H : Subgroup G) (x : G) : Set G :=
  {w | ∃ a ∈ H, ∃ b ∈ H, w = a * x * b}

-- The conjugate subgroup g H g⁻¹. With g = x⁻¹ this is x⁻¹ H x, written H^x
-- in the paper, so (conjSub H x⁻¹).relIndex H is the index |H : H ∩ H^x|.
def conjSub {G : Type*} [Group G] (H : Subgroup G) (g : G) : Subgroup G :=
  Subgroup.map (MulAut.conj g : G ≃* G) H

-- H is a perfect code of G: H is a perfect code in some Cayley graph of G.
-- The Cayley graph with inverse-closed connection set S not containing 1 has
-- x adjacent to y when x * y⁻¹ ∈ S; a perfect code meets every vertex at
-- distance at most 1 from exactly one code vertex (p. 1).
def perfectCode {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∃ S : Set G, (1 : G) ∉ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧
    ∀ g : G, ∃! h : G, h ∈ H ∧ (g = h ∨ g * h⁻¹ ∈ S)

-- There is an inverse-closed right transversal of H in G: a set T meeting
-- each right coset H g in exactly one element, closed under inversion and
-- containing the identity (the representative of the coset H itself, as in
-- the construction on p. 4 of the paper).
-- The element of T in H g is the unique t ∈ T with t * g⁻¹ ∈ H.
def invTransversal {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∃ T : Set G, (1 : G) ∈ T ∧ (∀ t ∈ T, t⁻¹ ∈ T) ∧
    ∀ g : G, ∃! t : G, t ∈ T ∧ t * g⁻¹ ∈ H

-- Theorem 1.2 (p. 2): the four conditions (a), (b), (c), (d) are equivalent.
-- In (c) and (d), y ∈ H x is written as y = h * x for some h ∈ H, and
-- |H : H ∩ H^x| is (conjSub H x⁻¹).relIndex H.
def claim_1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    (perfectCode H ↔ invTransversal H) ∧
    (invTransversal H ↔
      ∀ x : G, x ^ 2 ∈ H → Odd ((conjSub H x⁻¹).relIndex H) →
        ∃ y : G, (∃ h ∈ H, y = h * x) ∧ y ^ 2 = 1) ∧
    ((∀ x : G, x ^ 2 ∈ H → Odd ((conjSub H x⁻¹).relIndex H) →
        ∃ y : G, (∃ h ∈ H, y = h * x) ∧ y ^ 2 = 1) ↔
      ∀ x : G, dcSet H x = dcSet H x⁻¹ → Odd ((conjSub H x⁻¹).relIndex H) →
        ∃ y : G, (∃ h ∈ H, y = h * x) ∧ y ^ 2 = 1)

-- Corollary 2.2 (p. 4): every subgroup of a group of odd order is a
-- perfect code.
def claim_2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) →
    ∀ H : Subgroup G, perfectCode H

-- Corollary 2.3 (p. 4): for a 2-subgroup H, conditions (a), (b), (c) are
-- equivalent. A 2-subgroup has order a power of 2. In (c), an involution
-- is an element y ≠ 1 with y ^ 2 = 1.
def claim_3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) (n : ℕ),
    Nat.card H = 2 ^ n →
    (perfectCode H ↔
      ∀ x : G, x ∈ Subgroup.normalizer (H : Set G) → x ^ 2 ∈ H →
        ∃ y : G, (∃ h ∈ H, y = h * x) ∧ y ^ 2 = 1) ∧
    ((∀ x : G, x ∈ Subgroup.normalizer (H : Set G) → x ^ 2 ∈ H →
        ∃ y : G, (∃ h ∈ H, y = h * x) ∧ y ^ 2 = 1) ↔
      ∀ x : G, x ∈ Subgroup.normalizer (H : Set G) → x ∉ H → x ^ 2 ∈ H →
        ∃ y : G, (∃ h ∈ H, y = h * x) ∧ y ≠ 1 ∧ y ^ 2 = 1)

-- Corollary 2.4 (p. 4): every Sylow 2-subgroup is a perfect code.
def claim_4 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (P : Sylow 2 G), perfectCode (P : Subgroup G)

-- Theorem 1.3 (p. 2), equivalence of (a) and (b): a group of composite
-- order has no nontrivial proper subgroup as a perfect code if and only
-- if it is a 2-group with a unique involution. The further equivalence
-- with (c) (cyclic or generalized quaternion) is Lemma 3.1, quoted from
-- Burnside in the paper, and is recorded as skipped.
def claim_5 : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    (∃ a b : ℕ, Nat.card G = a * b ∧ 1 < a ∧ 1 < b) →
    ((∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → ¬ perfectCode H) ↔
      IsPGroup 2 G ∧ ∃! u : G, u ≠ 1 ∧ u ^ 2 = 1)

end Audit.A8656
