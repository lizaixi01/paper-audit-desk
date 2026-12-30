import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s2

def sumset (B C : Set PNat) : Set PNat :=
  { x : PNat | ∃ b ∈ B, ∃ c ∈ C, b + c = x }

def shiftSet (S : Set PNat) (m : PNat) : Set PNat :=
  { x : PNat | ∃ n ∈ S, n + m = x }

def IsFolnerSeq (Φ : PNat → Set PNat) : Prop :=
  (∀ N : PNat, (Φ N).Finite ∧ (Φ N).Nonempty) ∧
    ∀ m : PNat,
      Filter.Tendsto
        (fun N : PNat =>
          (((shiftSet (Φ N) m \ Φ N) ∪ (Φ N \ shiftSet (Φ N) m)).ncard : ℝ) /
            ((Φ N).ncard : ℝ))
        Filter.atTop (nhds (0 : ℝ))

noncomputable def limsupSeq (u : PNat → ℝ) : ℝ :=
  sInf { a : ℝ | ∃ N₀ : PNat, ∀ N : PNat, N₀ ≤ N → u N ≤ a }

noncomputable def upperDensity (Φ : { Ψ : PNat → Set PNat // IsFolnerSeq Ψ })
    (A : Set PNat) : ℝ :=
  limsupSeq (fun N : PNat => ((A ∩ Φ.val N).ncard : ℝ) / ((Φ.val N).ncard : ℝ))

def claim_1 : Prop :=
  ∀ A : Set PNat,
    (∃ Φ : { Ψ : PNat → Set PNat // IsFolnerSeq Ψ }, upperDensity Φ A > (0 : ℝ)) →
      ∃ B C : Set PNat, B.Infinite ∧ C.Infinite ∧ sumset B C ⊆ A

end Audit.A3307s2
