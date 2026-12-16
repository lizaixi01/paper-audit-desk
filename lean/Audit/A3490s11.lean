import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s11

open scoped Classical

def dotFn (N : ℕ) (x y : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i : Fin N, x i * y i

noncomputable def eChar (x : ZMod 3) : ℂ :=
  if x = 0 then 1
  else if x = 1 then -(1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  else -(1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

noncomputable def fourierA (N : ℕ) (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3) : ℂ :=
  (3 ^ N : ℂ)⁻¹ * ∑ a ∈ A, eChar (dotFn N a x)

def perpSet (N : ℕ) (H : Submodule (ZMod 3) (Fin N → ZMod 3)) : Set (Fin N → ZMod 3) :=
  {x | ∀ h ∈ H, dotFn N h x = 0}

def transverse (N : ℕ) (V H : Submodule (ZMod 3) (Fin N → ZMod 3)) : Prop :=
  ∀ x : Fin N → ZMod 3, ∃ v ∈ V, ∃ p ∈ perpSet N H, v + p = x

noncomputable def fiberFinset (N : ℕ) (A : Finset (Fin N → ZMod 3)) (H : Submodule (ZMod 3) (Fin N → ZMod 3)) (v : Fin N → ZMod 3) : Finset (Fin N → ZMod 3) :=
  A.filter (fun a => a - v ∈ perpSet N H)

noncomputable def cardSub (N : ℕ) (H : Submodule (ZMod 3) (Fin N → ZMod 3)) : ℕ :=
  (Finset.univ.filter (fun x => x ∈ H)).card

noncomputable def fiberFourier (N : ℕ) (A : Finset (Fin N → ZMod 3)) (H : Submodule (ZMod 3) (Fin N → ZMod 3)) (v w : Fin N → ZMod 3) : ℂ :=
  ((cardSub N H : ℂ) / (3 ^ N : ℂ)) * ∑ a ∈ fiberFinset N A H v, eChar (dotFn N (a - v) w)

noncomputable def repFn (N : ℕ) (H : Submodule (ZMod 3) (Fin N → ZMod 3)) (q : (Fin N → ZMod 3) ⧸ H) : Fin N → ZMod 3 :=
  Classical.choose (Submodule.mkQ_surjective H q)

noncomputable def fiberFourierQ (N : ℕ) (A : Finset (Fin N → ZMod 3)) (H : Submodule (ZMod 3) (Fin N → ZMod 3)) (v : Fin N → ZMod 3) (q : (Fin N → ZMod 3) ⧸ H) : ℂ :=
  fiberFourier N A H v (repFn N H q)

noncomputable def cosetsFinset (N : ℕ) (K H : Submodule (ZMod 3) (Fin N → ZMod 3)) : Finset ((Fin N → ZMod 3) ⧸ H) :=
  (Finset.univ.filter (fun k => k ∈ K)).image (fun k => Submodule.mkQ H k)

def claim_1 : Prop :=
  ∀ (N : ℕ) (A : Finset (Fin N → ZMod 3))
    (H K V W : Submodule (ZMod 3) (Fin N → ZMod 3)),
    H ≤ K →
    Module.finrank (ZMod 3) V = Module.finrank (ZMod 3) H →
    transverse N V H →
    transverse N W K →
    V ≤ W →
    (∑ k ∈ Finset.univ.filter (fun k => k ∈ K ∧ k ≠ 0), ‖fourierA N A k‖ ^ 2) =
      (∑ h ∈ Finset.univ.filter (fun h => h ∈ H ∧ h ≠ 0), ‖fourierA N A h‖ ^ 2) +
      ((cardSub N H : ℝ)⁻¹ *
        ∑ v ∈ Finset.univ.filter (fun v => v ∈ V),
          ∑ q ∈ (cosetsFinset N K H).filter (fun q => q ≠ 0),
            ‖fiberFourierQ N A H v q‖ ^ 2)

end Audit.A3490s11
