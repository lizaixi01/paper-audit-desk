import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s26

noncomputable def setCard (s : Set ℕ) : ℕ :=
  letI := Classical.propDecidable
  if h : s.Finite then h.toFinset.card else 0

noncomputable def setSum (s : Set ℕ) {α : Type} [AddCommMonoid α] (g : ℕ → α) : α :=
  letI := Classical.propDecidable
  if h : s.Finite then h.toFinset.sum (fun x : ℕ => g x) else 0

def translateSet (s : Set ℕ) (m : ℕ) : Set ℕ :=
  {x : ℕ | ∃ y : ℕ, y ∈ s ∧ x = y + m}

def symmDiffSet (s t : Set ℕ) : Set ℕ :=
  {x : ℕ | (x ∈ s ∧ x ∉ t) ∨ (x ∈ t ∧ x ∉ s)}

noncomputable def folnerRatio (Φ : ℕ → Set ℕ) (m N : ℕ) : ℝ :=
  (setCard (symmDiffSet (translateSet (Φ N) m) (Φ N)) : ℝ) /
    (setCard (Φ N) : ℝ)

noncomputable def IsFolner (Φ : ℕ → Set ℕ) : Prop :=
  (∀ N : ℕ, 0 < N →
    (Φ N).Finite ∧ (Φ N).Nonempty ∧
      ∀ x : ℕ, x ∈ Φ N → 0 < x) ∧
  ∀ m : ℕ, 0 < m →
    Filter.Tendsto (fun N : ℕ => folnerRatio Φ m N)
      Filter.atTop (nhds (0 : ℝ))

noncomputable def avgSq (Φ : ℕ → Set ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (setSum (Φ N) (fun n : ℕ => ‖f n‖ ^ 2)) / (setCard (Φ N) : ℝ)

noncomputable def limsupReal (u : ℕ → ℝ) : ℝ :=
  sInf {a : ℝ | Filter.Eventually (fun N : ℕ => u N ≤ a) Filter.atTop}

noncomputable def InL2 (Φ : ℕ → Set ℕ) (f : ℕ → ℂ) : Prop :=
  BddAbove (Set.range (fun N : ℕ => avgSq Φ f N))

noncomputable def besNorm (Φ : ℕ → Set ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (limsupReal (fun N : ℕ => avgSq Φ f N))

noncomputable def upperDens (Φ : ℕ → Set ℕ) (E : Set ℕ) : ℝ :=
  limsupReal (fun N : ℕ =>
    (setCard (E ∩ Φ N) : ℝ) / (setCard (Φ N) : ℝ))

noncomputable def avgInner (Φ : ℕ → Set ℕ) (f g : ℕ → ℂ) (N : ℕ) : ℂ :=
  (setSum (Φ N) (fun n : ℕ => f n * star (g n))) / (setCard (Φ N) : ℂ)

noncomputable def HasInner (Φ : ℕ → Set ℕ) (f g : ℕ → ℂ) : Prop :=
  ∃ L : ℂ, Filter.Tendsto (fun N : ℕ => avgInner Φ f g N)
    Filter.atTop (nhds L)

noncomputable def innerVal (Φ : ℕ → Set ℕ) (f g : ℕ → ℂ) : ℂ :=
  letI := Classical.propDecidable
  if hp : HasInner Φ f g then Classical.choose hp else 0

def shiftNat (f : ℕ → ℂ) (m : ℕ) : ℕ → ℂ :=
  fun n : ℕ => f (n + m)

def shiftDiff (f : ℕ → ℂ) (m k : ℕ) : ℕ → ℂ :=
  fun n : ℕ => f (n + m) - f (n + k)

def IsSubsequence (Ψ Φ : ℕ → Set ℕ) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ N : ℕ, 0 < N → Ψ N = Φ (σ N)

noncomputable def IsBoundedFunction (h : ℕ → ℂ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 0 < n → ‖h n‖ ≤ M

noncomputable def CompactAlong (Φ : ℕ → Set ℕ) (f : ℕ → ℂ) : Prop :=
  InL2 Φ f ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ K : ℕ, 0 < K ∧
      ∀ m : ℕ, 0 < m →
        ∃ k : ℕ, 0 < k ∧ k ≤ K ∧
          InL2 Φ (shiftDiff f m k) ∧
          besNorm Φ (shiftDiff f m k) < ε

noncomputable def WeakMixingAlong (Φ : ℕ → Set ℕ) (f : ℕ → ℂ) : Prop :=
  InL2 Φ f ∧
  ∀ h : ℕ → ℂ, IsBoundedFunction h →
    ∀ Ψ : ℕ → Set ℕ, IsSubsequence Ψ Φ →
      (∀ n : ℕ, 0 < n → HasInner Ψ (shiftNat f n) h) →
        ∀ ε : ℝ, 0 < ε →
          upperDens Ψ {n : ℕ | 0 < n ∧ ε < ‖innerVal Ψ (shiftNat f n) h‖} = 0

def RealValued (f : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 0 < n → (f n).im = 0

noncomputable def claim_1 : Prop :=
  ∀ (Φ : ℕ → Set ℕ), IsFolner Φ →
  ∀ (f : ℕ → ℂ), InL2 Φ f →
    ∃ (Ψ : ℕ → Set ℕ), IsSubsequence Ψ Φ ∧
      ∃ (fcomp fwm : ℕ → ℂ),
        InL2 Ψ fcomp ∧ InL2 Ψ fwm ∧
        CompactAlong Ψ fcomp ∧
        WeakMixingAlong Ψ fwm ∧
        (∀ n : ℕ, 0 < n → f n = fcomp n + fwm n) ∧
        (∀ (a b : ℝ), a ≤ b → RealValued f →
          (∀ n : ℕ, 0 < n → a ≤ (f n).re ∧ (f n).re ≤ b) →
            RealValued fcomp ∧
            (∀ n : ℕ, 0 < n → a ≤ (fcomp n).re ∧ (fcomp n).re ≤ b))

end Audit.A3307s26
