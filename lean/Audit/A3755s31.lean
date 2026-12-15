import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3755s31

def suppVec {k : ℕ} {𝕜 : Type} [Zero 𝕜] [DecidableEq 𝕜] (v : Fin k → 𝕜) : Finset (Fin k) :=
  Finset.univ.filter (fun i => v i ≠ 0)

def neighSet {k h : ℕ} (G : Fin k → Fin h → Prop) [DecidableRel G] (j : Fin h) : Finset (Fin k) :=
  Finset.univ.filter (fun i => G i j)

def gammaJ {k h : ℕ} (G : Fin k → Fin h → Prop) [DecidableRel G] (J : Finset (Fin h)) (I : Finset (Fin k)) : Finset (Fin h) :=
  Finset.univ.filter (fun j => j ∈ J ∧ ∃ i ∈ I, G i j)

def PerfectMatching {k h : ℕ} (G : Fin k → Fin h → Prop) (I : Finset (Fin h)) (J : Finset (Fin k)) : Prop :=
  ∃ e : ↥I ≃ ↥J, ∀ j : ↥I, G (e j : Fin k) (j : Fin h)

def SupportsMatching {k h : ℕ} {𝕜 : Type} [Zero 𝕜] [DecidableEq 𝕜] (G : Fin k → Fin h → Prop) [DecidableRel G] (c : Fin h → Fin k → 𝕜) : Prop :=
  ∀ j : Fin h, suppVec (c j) = neighSet G j

def GeneralPosition {k h : ℕ} {𝕜 : Type} [Field 𝕜] (G : Fin k → Fin h → Prop) (c : Fin h → Fin k → 𝕜) : Prop :=
  ∀ (I : Finset (Fin h)) (J : Finset (Fin k)), PerfectMatching G I J →
    ∃ B : Matrix ↥I ↥J 𝕜,
      (Matrix.of (fun (i : ↥J) (j : ↥I) => c (j : Fin h) (i : Fin k))) * B = 1 ∧
      B * (Matrix.of (fun (i : ↥J) (j : ↥I) => c (j : Fin h) (i : Fin k))) = 1

def claim_1 : Prop :=
  ∀ (n k h q : ℕ) (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] [DecidableEq 𝕜],
    Fintype.card 𝕜 = q → n ≤ q →
    ∀ (G : Fin k → Fin h → Prop) [DecidableRel G] (c : Fin h → Fin k → 𝕜),
      SupportsMatching G c → GeneralPosition G c →
      {S : Finset (Fin k) | ∃ v : Fin k → 𝕜, v ∈ Submodule.span 𝕜 (Set.range c) ∧ suppVec v = S} =
      {S : Finset (Fin k) | ∃ (J : Finset (Fin h)) (I : Finset (Fin k)),
        (∀ I' : Finset (Fin k), I' ⊆ I → I'.card < (gammaJ G J I').card) ∧
        S = (J.biUnion (neighSet G)) \ I}

end Audit.A3755s31
