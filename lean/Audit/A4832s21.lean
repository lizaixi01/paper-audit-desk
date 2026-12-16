import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4832s21

-- Blind second formalisation of 2404.07500v3:
-- Attainment assertion in the abstract, p. 1:
-- For n = 2^t * l, t >= 0, l odd, there exists a non-cyclic abelian group G of order n
-- satisfying m(G) = ((3 + t) / (2 + t)) * m(Z_n).
noncomputable def invOrderSum (G : Type) [Group G] [Fintype G] : ℝ :=
  ∑ a : G, (1 : ℝ) / (orderOf a : ℝ)

def claim_1 : Prop :=
  ∀ (t l : ℕ) (hl : Odd l),
    let n := 2 ^ t * l
    haveI : NeZero n := ⟨by
      rcases hl with ⟨k, rfl⟩
      positivity⟩
    ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G),
      ¬ IsCyclic G ∧
      Fintype.card G = n ∧
      invOrderSum G = ((3 + (t : ℝ)) / (2 + (t : ℝ))) * invOrderSum (Multiplicative (ZMod n))

end Audit.A4832s21
