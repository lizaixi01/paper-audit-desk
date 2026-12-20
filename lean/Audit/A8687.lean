import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8687

open scoped BigOperators Matrix

noncomputable def relu (x : ℝ) : ℝ := max x 0

noncomputable def boxMin {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (l u : Fin d → ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin d, (max (W i j) 0 * l j + min (W i j) 0 * u j)

noncomputable def boxMax {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (l u : Fin d → ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin d, (max (W i j) 0 * u j + min (W i j) 0 * l j)

noncomputable def lpUpperBound (s t wx : ℝ) : ℝ :=
  if t = s then relu s else ((relu t - relu s) / (t - s)) * (wx - s) + relu s

def LPFeasible {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (l u : Fin d → ℝ)
    (x : Fin d → ℝ) (z : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, 0 ≤ z i) ∧
  (∀ i : Fin m, (W.mulVec x) i ≤ z i) ∧
  (∀ i : Fin m, z i ≤ lpUpperBound (boxMin W l u i) (boxMax W l u i) ((W.mulVec x) i)) ∧
  (∀ j : Fin d, l j ≤ x j ∧ x j ≤ u j)

noncomputable def fLP {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (c : Fin m → ℝ)
    (l u : Fin d → ℝ) : ℝ :=
  sSup { v : ℝ | ∃ x z, LPFeasible W l u x z ∧ v = ∑ i : Fin m, c i * z i }

abbrev SDPIdx (d m : ℕ) := Unit ⊕ Fin d ⊕ Fin m

def P1 {d m : ℕ} (P : Matrix (SDPIdx d m) (SDPIdx d m) ℝ) : ℝ :=
  P (Sum.inl ()) (Sum.inl ())

def Px {d m : ℕ} (P : Matrix (SDPIdx d m) (SDPIdx d m) ℝ) (j : Fin d) : ℝ :=
  P (Sum.inr (Sum.inl j)) (Sum.inl ())

def Pz {d m : ℕ} (P : Matrix (SDPIdx d m) (SDPIdx d m) ℝ) (i : Fin m) : ℝ :=
  P (Sum.inr (Sum.inr i)) (Sum.inl ())

def Pxx {d m : ℕ} (P : Matrix (SDPIdx d m) (SDPIdx d m) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j₁ j₂ => P (Sum.inr (Sum.inl j₁)) (Sum.inr (Sum.inl j₂))

def Pxz {d m : ℕ} (P : Matrix (SDPIdx d m) (SDPIdx d m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun j i => P (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i))

def Pzz {d m : ℕ} (P : Matrix (SDPIdx d m) (SDPIdx d m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i₁ i₂ => P (Sum.inr (Sum.inr i₁)) (Sum.inr (Sum.inr i₂))

def SDPFeasible {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (l u : Fin d → ℝ)
    (P : Matrix (SDPIdx d m) (SDPIdx d m) ℝ) : Prop :=
  P.PosSemidef ∧
  P1 P = 1 ∧
  (∀ i : Fin m, 0 ≤ Pz P i) ∧
  (∀ i : Fin m, (W.mulVec (Px P)) i ≤ Pz P i) ∧
  (∀ i : Fin m, Pzz P i i = (W * Pxz P) i i) ∧
  (∀ j : Fin d, Pxx P j j ≤ (l j + u j) * Px P j - l j * u j)

noncomputable def fSDP {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (c : Fin m → ℝ)
    (l u : Fin d → ℝ) : ℝ :=
  sSup { v : ℝ | ∃ P, SDPFeasible W l u P ∧ v = ∑ i : Fin m, c i * Pz P i }

noncomputable def l2Norm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (v i) ^ 2)

noncomputable def opNorm {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin W)‖

def signMatrix {m d : ℕ} (B : Fin m → Fin d → Bool) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i j => if B i j then (1 : ℝ) else -1

noncomputable def rademacherProb {m d : ℕ} (E : (Fin m → Fin d → Bool) → Prop) : ℝ :=
  letI := Classical.decPred E
  ((Finset.univ.filter E).card : ℝ) / (2 : ℝ) ^ (m * d)

def claim_1 : Prop :=
  ∃ γ : ℝ, ∀ (m d : ℕ),
    rademacherProb (fun B : Fin m → Fin d → Bool =>
      (1 / 2 : ℝ) * (m : ℝ) * (d : ℝ) ≤
        fLP (signMatrix B) (fun _ => 1) (fun _ => -1) (fun _ => 1)) = 1 ∧
    rademacherProb (fun B : Fin m → Fin d → Bool =>
      fSDP (signMatrix B) (fun _ => 1) (fun _ => -1) (fun _ => 1) ≤
        γ * ((m : ℝ) * Real.sqrt (d : ℝ) + (d : ℝ) * Real.sqrt (m : ℝ))) ≥
      1 - Real.exp (-((d : ℝ) + (m : ℝ)))

def claim_2 : Prop :=
  ∀ (m d : ℕ) (W : Matrix (Fin m) (Fin d) ℝ) (c : Fin m → ℝ),
    fSDP W c (fun _ => -1) (fun _ => 1) ≤ Real.sqrt (d : ℝ) * opNorm W * l2Norm c

end Audit.A8687
