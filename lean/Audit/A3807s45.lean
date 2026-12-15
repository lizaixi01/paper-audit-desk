import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s45

noncomputable def qEta : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)

noncomputable def qEtaRing : Subring ℂ :=
  Subring.closure (Set.range (algebraMap ℚ ℂ) ∪ {qEta})

abbrev qV (n : ℕ) : Type := Fin n → ZMod 2

def qId2 : Matrix (ZMod 2) (ZMod 2) ℂ := fun a b => if a = b then 1 else 0

def qSigX : Matrix (ZMod 2) (ZMod 2) ℂ := fun a b => if a = b then 0 else 1

def qSigY : Matrix (ZMod 2) (ZMod 2) ℂ :=
  fun a b => if a = b then 0 else if a = 0 then Complex.I else -Complex.I

def qSigZ : Matrix (ZMod 2) (ZMod 2) ℂ :=
  fun a b => if a = b then (if a = 0 then 1 else -1) else 0

def qPaulis : Set (Matrix (ZMod 2) (ZMod 2) ℂ) := {qId2, qSigX, qSigY, qSigZ}

def qPaulisR : Set (Matrix (ZMod 2) (ZMod 2) ℂ) := {qId2, qSigX, qSigZ, qSigX * qSigZ}

noncomputable def qH2 : Matrix (ZMod 2) (ZMod 2) ℂ :=
  fun a b => (1 / (Real.sqrt 2 : ℂ)) * (if b = 0 then 1 else if a = 0 then 1 else -1)

def qKron (n : ℕ) (ws : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix (qV n) (qV n) ℂ :=
  fun v w => ∏ i : Fin n, ws i (v i) (w i)

def qPhases : Set ℂ := {c | c ^ 4 = 1}

def qPhasesR : Set ℂ := {c | c ^ 2 = 1}

def qE (n : ℕ) : Set (Matrix (qV n) (qV n) ℂ) :=
  {M | ∃ c ∈ qPhases, ∃ ws : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ,
    (∀ i, ws i ∈ qPaulis) ∧ M = c • qKron n ws}

def qER (n : ℕ) : Set (Matrix (qV n) (qV n) ℂ) :=
  {M | ∃ c ∈ qPhasesR, ∃ ws : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ,
    (∀ i, ws i ∈ qPaulisR) ∧ M = c • qKron n ws}

def qHset (n : ℕ) : Set (Matrix (qV n) (qV n) ℂ) :=
  {M | ∃ k : Fin n, M = qKron n (fun i => if i = k then qH2 else qId2)}

def qIsBilin2 (n : ℕ) (B : qV n → qV n → ZMod 2) : Prop :=
  (∀ v₁ v₂ w, B (v₁ + v₂) w = B v₁ w + B v₂ w) ∧
    (∀ v w₁ w₂, B v (w₁ + w₂) = B v w₁ + B v w₂)

def qQuad4 (n : ℕ) (φ : qV n → ZMod 4) : Prop :=
  ∃ B : qV n → qV n → ZMod 2, qIsBilin2 n B ∧
    ∀ v w, φ (v + w) = φ v + φ w + 2 * ((B v w).val : ZMod 4)

def qQuad2 (n : ℕ) (φ : qV n → ZMod 2) : Prop :=
  ∃ B : qV n → qV n → ZMod 2, qIsBilin2 n B ∧
    ∀ v w, φ (v + w) = φ v + φ w + B v w

def qDiag4 (n : ℕ) : Set (Matrix (qV n) (qV n) ℂ) :=
  {M | ∃ φ : qV n → ZMod 4, qQuad4 n φ ∧
    M = Matrix.diagonal (fun v => Complex.I ^ (φ v).val)}

def qDiag2 (n : ℕ) : Set (Matrix (qV n) (qV n) ℂ) :=
  {M | ∃ φ : qV n → ZMod 2, qQuad2 n φ ∧
    M = Matrix.diagonal (fun v => (-1 : ℂ) ^ (φ v).val)}

def qNormalizes (n : ℕ) (S : Set (Matrix (qV n) (qV n) ℂ))
    (M : Matrix (qV n) (qV n) ℂ) : Prop :=
  (∀ e ∈ S, M * e * M⁻¹ ∈ S) ∧ (∀ e ∈ S, ∃ f ∈ S, M * f * M⁻¹ = e)

def qIsUnitary (n : ℕ) (M : Matrix (qV n) (qV n) ℂ) : Prop :=
  M * M.conjTranspose = 1

def qCliffordL (n : ℕ) : Set (Matrix (qV n) (qV n) ℂ) :=
  {M | qIsUnitary n M ∧ (∀ v w, M v w ∈ qEtaRing) ∧ qNormalizes n (qE n) M}

def qCliffordLR (n : ℕ) : Set (Matrix (qV n) (qV n) ℂ) :=
  {M | M ∈ qCliffordL n ∧ ∀ v w, (M v w).im = 0}

def qGenerated (n : ℕ) (G : Set (Matrix (qV n) (qV n) ℂ)) :
    Set (Matrix (qV n) (qV n) ℂ) :=
  {M | ∃ l : List (Matrix (qV n) (qV n) ℂ),
    (∀ g ∈ l, g ∈ G ∨ g⁻¹ ∈ G) ∧ M = l.prod}

def claim_1 : Prop :=
  ∀ n : ℕ,
    qCliffordL n = qGenerated n (qE n ∪ qHset n ∪ qDiag4 n) ∧
    qCliffordLR n = qGenerated n (qER n ∪ qHset n ∪ qDiag2 n)

end Audit.A3807s45
