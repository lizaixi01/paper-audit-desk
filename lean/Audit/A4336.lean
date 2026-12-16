import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4336

noncomputable def hermAdj {V : Type} [Fintype V] [DecidableEq V] (E : V → V → Prop) : Matrix V V ℂ := by
  classical
  exact Matrix.of fun u v => if u = v then 0
    else if E u v ∧ E v u then 1
    else if E u v then Complex.I
    else if E v u then -Complex.I
    else 0

def underAdj {V : Type} (E : V → V → Prop) : V → V → Prop :=
  fun u v => u ≠ v ∧ (E u v ∨ E v u)

theorem hermAdj_hermitian {V : Type} [Fintype V] [DecidableEq V] (E : V → V → Prop) :
    (hermAdj E).IsHermitian := by
  classical
  unfold Matrix.IsHermitian hermAdj
  funext u v
  by_cases huv : u = v
  · subst v; simp
  · have hvu : v ≠ u := Ne.symm huv
    by_cases huv' : E u v <;> by_cases hvu' : E v u <;>
      simp [huv, hvu, huv', hvu', Complex.conj_I]

def Walk {V : Type} (G : V → V → Prop) (k : ℕ) (u v : V) (w : Fin (k + 1) → V) : Prop :=
  w 0 = u ∧ w (Fin.last k) = v ∧ ∀ i : Fin k, G (w i.castSucc) (w i.succ)

noncomputable def walkWeight {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) {k : ℕ} (w : Fin (k + 1) → V) : ℂ :=
  ∏ i : Fin k, hermAdj E (w i.castSucc) (w i.succ)

def isDigon {V : Type} (E : V → V → Prop) (u v : V) : Prop :=
  u ≠ v ∧ E u v ∧ E v u

noncomputable def underlyingGraph {V : Type} (E : V → V → Prop) : SimpleGraph V where
  Adj := underAdj E
  symm := ⟨by
    intro u v h
    exact ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨by
    intro u h
    exact h.1 rfl⟩

noncomputable def underDegree {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) (u : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v => underAdj E u v)).card

noncomputable def underMatrix {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) : Matrix V V ℂ := by
  classical
  exact Matrix.of fun u v => if underAdj E u v then 1 else 0

noncomputable def spectralRadius {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℂ) : ℝ :=
  sSup {r : ℝ | ∃ z : ℂ, z ∈ M.charpoly.roots ∧ r = ‖z‖}

noncomputable def largestEigenvalue {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℂ) : ℝ :=
  sSup {r : ℝ | ∃ z : ℂ, z ∈ M.charpoly.roots ∧ r = z.re}

def symmetricSpectrum {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) : Prop :=
  (hermAdj E).charpoly.roots = Multiset.map (fun z : ℂ => -z) (hermAdj E).charpoly.roots

noncomputable def nonnegCount {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) : ℕ := by
  classical
  exact ((hermAdj E).charpoly.roots.filter (fun z : ℂ => 0 ≤ z.re)).card

noncomputable def nonposCount {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) : ℕ := by
  classical
  exact ((hermAdj E).charpoly.roots.filter (fun z : ℂ => z.re ≤ 0)).card

noncomputable def symmDegree {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) (u : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v => isDigon E u v)).card

noncomputable def asymmInDegree {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) (u : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v => E v u ∧ ¬ E u v)).card

noncomputable def asymmOutDegree {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) (u : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v => E u v ∧ ¬ E v u)).card

def allOnesEigen {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) (γ : ℝ) : Prop :=
  (hermAdj E).mulVec (fun _ => (1 : ℂ)) = (fun _ => (γ : ℂ))

def localRev {V : Type} [DecidableEq V] (E : V → V → Prop) (S : Finset V) :
    V → V → Prop :=
  fun u v => if (u ∈ S) ≠ (v ∈ S) then E v u else E u v

def cutToArc {V : Type} [DecidableEq V] (E : V → V → Prop) (S : Finset V) :
    V → V → Prop :=
  fun u v => if u ∈ S ∧ v ∉ S then False else E u v

def cartProd {V W : Type} (E : V → V → Prop) (F : W → W → Prop) :
    V × W → V × W → Prop :=
  fun p q => (E p.1 q.1 ∧ p.2 = q.2) ∨ (F p.2 q.2 ∧ p.1 = q.1)

def xab (a b : ℕ) : (Fin a ⊕ Fin a ⊕ Fin b) → (Fin a ⊕ Fin a ⊕ Fin b) → Prop
  | .inl x, .inr (.inl y) => x = y
  | .inl x, .inr (.inr z) => True
  | .inr (.inr z), .inr (.inl y) => True
  | _, _ => False

def necklaceE (n : ℕ) : (Fin (2 * n) ⊕ Fin n) → (Fin (2 * n) ⊕ Fin n) → Prop :=
  if h : 0 < n then
    letI : NeZero (2 * n) := ⟨by omega⟩
    fun p q => match p, q with
      | .inl i, .inl j => j = i + 1
      | .inl i, .inr k => i.val = 2 * k.val ∨ i.val = (2 * k.val + 2) % (2 * n)
      | _, _ => False
  else fun _ _ => False

def cycleAdj (n : ℕ) (i j : Fin n) : Prop :=
  if h : 0 < n then
    letI : NeZero n := ⟨by omega⟩
    i ≠ j ∧ (j = i + 1 ∨ i = j + 1)
  else False

def cycleUnderlying {V : Type} (E : V → V → Prop) (n : ℕ) : Prop :=
  ∃ e : V ≃ Fin n, ∀ u v, underAdj E u v ↔ cycleAdj n (e u) (e v)

def directedCycle (n : ℕ) : Fin n → Fin n → Prop :=
  if h : 0 < n then
    letI : NeZero n := ⟨by omega⟩
    fun i j => j = i + 1
  else fun _ _ => False

def reversedCycle (n : ℕ) : Fin n → Fin n → Prop :=
  if h : 0 < n then
    letI : NeZero n := ⟨by omega⟩
    fun i j => if i = 0 then j = ⟨n - 1, by omega⟩
      else if i = ⟨n - 1, by omega⟩ then False else j = i + 1
  else fun _ _ => False

def transitiveTournament (n : ℕ) : Fin n → Fin n → Prop :=
  fun i j => i < j

def skewCirculant {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => by
    by_cases h : i.val ≤ j.val
    · exact (a ⟨j.val - i.val, by have hi := i.isLt; have hj := j.isLt; omega⟩ : ℂ)
    · have hi := i.isLt
      have hj := j.isLt
      exact -(a ⟨n - (i.val - j.val), by omega⟩ : ℂ)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop),
    (hermAdj E).IsHermitian ∧
      (∃ U : Matrix.unitaryGroup V ℂ,
        hermAdj E = (U : Matrix V V ℂ) *
          Matrix.diagonal (fun i : V =>
            ((hermAdj_hermitian E).eigenvalues₀
              (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)).symm i) : ℂ)) *
          star (U : Matrix V V ℂ)) ∧
      (∀ z : ℂ, z ∈ (hermAdj E).charpoly.roots → z.im = 0) ∧
      (hermAdj E).charpoly.Splits

noncomputable def claim_2 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop) (u : V),
    ((hermAdj E) ^ 2) u u =
      ((Finset.univ.filter (fun v => underAdj E u v)).card : ℂ)

noncomputable def claim_3 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop),
    2 ≤ Fintype.card V →
    ((hermAdj E).charpoly.coeff (Fintype.card V - 2) : ℂ) =
      -((Finset.univ.filter (fun p : Sym2 V =>
        p.out.1 ≠ p.out.2 ∧ (E p.out.1 p.out.2 ∨ E p.out.2 p.out.1))).card : ℂ)

noncomputable def claim_4 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop)
    (u v : V) (k : ℕ), 1 ≤ k →
    ((hermAdj E) ^ k) u v =
      ∑ w : Fin (k + 1) → V, if Walk (underAdj E) k u v w then walkWeight E w else 0

noncomputable def claim_5 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop)
    (S : Finset V), 0 < S.card →
    let hH := hermAdj_hermitian E
    let hB := hH.submatrix (fun i : S => i.val)
    let eV : Fin (Fintype.card V) ≃ Fin (Fintype.card V) :=
      Fintype.equivOfCardEq rfl
    let eS : Fin (Fintype.card S) ≃ Fin S.card :=
      Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using Fintype.card_coe S)
    ∀ s : Fin S.card,
      hH.eigenvalues₀
          (eV (Fin.castLE (show S.card ≤ Fintype.card V from by
            simpa only [Fintype.card_coe] using Finset.card_le_univ S) s)) ≥
        hB.eigenvalues₀ (eS.symm s) ∧
      hB.eigenvalues₀ (eS.symm s) ≥
        hH.eigenvalues₀
          (eV ⟨s.val + (Fintype.card V - S.card), by
            have hSc : S.card ≤ Fintype.card V := by
              simpa only [Fintype.card_coe] using Finset.card_le_univ S
            have hsS : s.val < S.card := s.isLt
            omega⟩)

def claim_6 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop),
    (∀ z : ℂ, z ∈ (hermAdj E).charpoly.roots → z.im = 0) →
    (∃ p : V → Bool, ∀ u v, underAdj E u v → p u ≠ p v) →
    (hermAdj E).charpoly.roots =
      Multiset.map (fun z : ℂ => -z) (hermAdj E).charpoly.roots

def claim_7 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop),
    (hermAdj (fun u v => E v u)).charpoly = (hermAdj E).charpoly

def claim_8 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop),
    ((∀ z : ℂ, z ∈ (hermAdj E).charpoly.roots → z.re < Real.sqrt 2 ∧ -Real.sqrt 2 < z.re) ↔
      (∀ z : ℂ, z ∈ (hermAdj E).charpoly.roots → -1 ≤ z.re ∧ z.re ≤ 1)) ∧
    ((∀ z : ℂ, z ∈ (hermAdj E).charpoly.roots → -1 ≤ z.re ∧ z.re ≤ 1) ↔
      ∀ u, ∀ v w, ¬ (underAdj E u v ∧ underAdj E u w ∧ v ≠ w))

noncomputable def claim_9 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop),
    (∃ γ : ℝ, allOnesEigen E γ) ↔
      (∃ k : ℕ, (∀ u, symmDegree E u = k) ∧
        (∀ u, asymmInDegree E u = asymmOutDegree E u))

noncomputable def claim_10 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop)
    (S : Finset V), 0 < S.card →
    let hH := hermAdj_hermitian E
    let hB := hH.submatrix (fun i : S => i.val)
    let eV : Fin (Fintype.card V) ≃ Fin (Fintype.card V) :=
      Fintype.equivOfCardEq rfl
    let eS : Fin (Fintype.card S) ≃ Fin S.card :=
      Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using Fintype.card_coe S)
    ∀ s : Fin S.card,
      hH.eigenvalues₀
          (eV (Fin.castLE (show S.card ≤ Fintype.card V from by
            simpa only [Fintype.card_coe] using Finset.card_le_univ S) s)) ≥
        hB.eigenvalues₀ (eS.symm s) ∧
      hB.eigenvalues₀ (eS.symm s) ≥
        hH.eigenvalues₀
          (eV ⟨s.val + (Fintype.card V - S.card), by
            have hSc : S.card ≤ Fintype.card V := by
              simpa only [Fintype.card_coe] using Finset.card_le_univ S
            have hsS : s.val < S.card := s.isLt
            omega⟩)

noncomputable def claim_11 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop)
    (m : ℕ), (∃ S : Finset V, S.card = m ∧
      ∀ u ∈ S, ∀ v ∈ S, ¬ isDigon E u v) →
    (m + 1) / 2 ≤ nonnegCount E ∧ (m + 1) / 2 ≤ nonposCount E

noncomputable def claim_12 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop)
    (α : ℕ), (∃ S : Finset V, S.card = α ∧
      ∀ u ∈ S, ∀ v ∈ S, ¬ underAdj E u v) →
    α ≤ nonnegCount E ∧ α ≤ nonposCount E

noncomputable def claim_13 : Prop := by
  classical
  exact ∀ (n : ℕ), 0 < n → ∀ E : Fin n → Fin n → Prop,
    (∀ u v, ¬ isDigon E u v) →
    largestEigenvalue (hermAdj E) ≤ (Real.cot (Real.pi / (2 * (n : ℝ))) : ℂ).re ∧
    (largestEigenvalue (hermAdj E) = (Real.cot (Real.pi / (2 * (n : ℝ))) : ℂ).re ↔
      ∃ S : Finset (Fin n), localRev E S = transitiveTournament n)

noncomputable def claim_14 : Prop := by
  classical
  exact ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    let τ : ℂ := (((-1 + Real.sqrt (1 + 8 * (a : ℝ) * (b : ℝ))) / 2 : ℝ) : ℂ)
    let σ : ℂ := (((-1 - Real.sqrt (1 + 8 * (a : ℝ) * (b : ℝ))) / 2 : ℝ) : ℂ)
    (hermAdj (xab a b)).charpoly.roots =
      ({τ, σ} : Multiset ℂ) + Multiset.replicate a 1 +
        Multiset.replicate (b - 1) 0 + Multiset.replicate (a - 1) (-1)

noncomputable def claim_15 : Prop := by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (E : V → V → Prop) (F : W → W → Prop),
    (hermAdj (cartProd E F)).charpoly.roots =
      (hermAdj E).charpoly.roots.bind
        (fun x => (hermAdj F).charpoly.roots.map (fun y => x + y))

noncomputable def claim_16 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop),
    largestEigenvalue (hermAdj E) ≤ spectralRadius (hermAdj E) ∧
      spectralRadius (hermAdj E) ≤ 3 * largestEigenvalue (hermAdj E)

noncomputable def claim_17 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop),
    spectralRadius (hermAdj E) ≤ spectralRadius (underMatrix E)

noncomputable def claim_18 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop),
    (∀ u v, ¬ isDigon E u v) → symmetricSpectrum E

noncomputable def claim_19 : Prop := by
  classical
  exact ∀ n : ℕ, 3 ≤ n → (hermAdj (necklaceE n)) ^ 3 = 4 • hermAdj (necklaceE n)

noncomputable def claim_20 : Prop := by
  classical
  exact ∀ n : ℕ, 3 ≤ n →
    (hermAdj (necklaceE n)).charpoly.roots =
      Multiset.replicate n 0 + Multiset.replicate n 2 + Multiset.replicate n (-2)

noncomputable def claim_21 : Prop := by
  classical
  exact ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 3 ≤ n →
    ((hermAdj (necklaceE n)).charpoly.roots.toFinset.card = 3) ∧
      ∃ u v : Fin (2 * n) ⊕ Fin n,
        k ≤ (underlyingGraph (necklaceE n)).dist u v

noncomputable def claim_22 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop)
    (S : Finset V),
    (∀ u ∈ S, ∀ v, v ∉ S → ¬ isDigon E u v) →
    (hermAdj E).charpoly = (hermAdj (localRev E S)).charpoly

noncomputable def claim_23 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop)
    (S : Finset V),
    (∀ u v, underAdj E u v → (u ∈ S) ≠ (v ∈ S) → isDigon E u v) →
    (hermAdj E).charpoly = (hermAdj (cutToArc E S)).charpoly

noncomputable def claim_24 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop),
    (underlyingGraph E).IsAcyclic →
    (hermAdj E).charpoly = (underMatrix E).charpoly

noncomputable def claim_25 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop),
    ((∀ z : ℂ, z ∈ (hermAdj E).charpoly.roots → z = 1 ∨ z = -1) ↔
      ∀ u : V, ∃! v : V, underAdj E u v)

noncomputable def claim_26 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop),
    cycleUnderlying E 4 →
    let r2 : ℂ := (Real.sqrt 2 : ℂ)
    let rp : ℂ := (Real.sqrt (2 + Real.sqrt 2) : ℂ)
    let rm : ℂ := (Real.sqrt (2 - Real.sqrt 2) : ℂ)
    (hermAdj E).charpoly.roots = ([(2 : ℂ), -2, 0, 0] : Multiset ℂ) ∨
    (hermAdj E).charpoly.roots = ([r2, r2, -r2, -r2] : Multiset ℂ) ∨
    (hermAdj E).charpoly.roots = ([rp, -rp, rm, -rm] : Multiset ℂ)

noncomputable def claim_27 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop),
    cycleUnderlying E 5 →
    let s5 : ℂ := (Real.sqrt 5 : ℂ)
    (hermAdj E).charpoly.roots =
        ([2, -1 + 2 * s5, -1 + 2 * s5, -1 - 2 * s5, -1 - 2 * s5] : Multiset ℂ) ∨
      (hermAdj E).charpoly.roots =
        ([0, ((Real.sqrt (5 + 2 * Real.sqrt 5) : ℝ) : ℂ),
          ((Real.sqrt (5 + 2 * Real.sqrt 5) : ℝ) : ℂ),
          -((Real.sqrt (5 + 2 * Real.sqrt 5) : ℝ) : ℂ),
          -((Real.sqrt (5 + 2 * Real.sqrt 5) : ℝ) : ℂ)] : Multiset ℂ) ∨
      (hermAdj E).charpoly.roots =
        ([2, 1 + 2 * s5, 1 + 2 * s5, 1 - 2 * s5, 1 - 2 * s5] : Multiset ℂ)

noncomputable def claim_28 : Prop := by
  classical
  exact ∀ n : ℕ, 3 ≤ n →
    (hermAdj (directedCycle n)).charpoly.roots =
      (Finset.univ : Finset (Fin n)).val.map
        (fun k : Fin n => 2 * (Real.sin (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) : ℂ))

noncomputable def claim_29 : Prop := by
  classical
  exact ∀ n : ℕ, 0 < n → ∀ a : Fin n → ℝ,
    (skewCirculant a).charpoly.roots =
      (Finset.univ : Finset (Fin n)).val.map
        (fun j : Fin n => ∑ k : Fin n, (a k : ℂ) *
          Complex.exp (Complex.I * (Real.pi / (n : ℝ)) *
            (((2 * j.val + 1) * k.val : ℕ) : ℂ)))

noncomputable def claim_30 : Prop := by
  classical
  exact ∀ n : ℕ, ∀ hn : 0 < n, ∀ a : Fin n → ℝ,
    (∀ k : Fin n, 1 ≤ k.val →
      a k = a ⟨(n - k.val) % n, Nat.mod_lt _ (by omega)⟩) →
    let oddFormula : Fin n → ℂ := fun j =>
      (a ⟨0, hn⟩ : ℂ) + 2 * Complex.I * (∑ k : Fin (n - 1),
        (a ⟨k.val + 1, by have hk := k.isLt; omega⟩ : ℂ) *
          (Real.sin (((k.val + 1) * (2 * j.val + 1) : ℕ) * Real.pi / (n : ℝ)) : ℂ))
    let evenFormula : Fin n → ℂ := fun j =>
      (a ⟨0, hn⟩ : ℂ) + ((-1 : ℂ) ^ j.val) *
        (a ⟨n / 2, by omega⟩ : ℂ) * Complex.I +
        2 * Complex.I * (∑ k : Fin (n / 2 - 1),
          (a ⟨k.val + 1, by have hk := k.isLt; omega⟩ : ℂ) *
            (Real.sin (((k.val + 1) * (2 * j.val + 1) : ℕ) * Real.pi / (n : ℝ)) : ℂ))
    (Odd n → (skewCirculant a).charpoly.roots =
      (Finset.univ : Finset (Fin n)).val.map oddFormula) ∧
    (Even n → (skewCirculant a).charpoly.roots =
      (Finset.univ : Finset (Fin n)).val.map evenFormula)

noncomputable def claim_31 : Prop := by
  classical
  exact ∀ n : ℕ, 3 ≤ n →
    (hermAdj (reversedCycle n)).charpoly.roots =
      (Finset.univ : Finset (Fin n)).val.map
        (fun j : Fin n => 2 * (Real.sin (((2 * j.val + 1) * Real.pi / (n : ℝ))) : ℂ))

noncomputable def claim_32 : Prop := by
  classical
  exact ∀ n : ℕ, 0 < n →
    (hermAdj (transitiveTournament n)).charpoly =
      ((Polynomial.X + Polynomial.C Complex.I) ^ n +
        (Polynomial.X - Polynomial.C Complex.I) ^ n) / Polynomial.C 2 ∧
    (Odd n → (hermAdj (transitiveTournament n)).charpoly.roots =
      (Finset.univ : Finset (Fin n)).val.map (fun j : Fin n =>
        2 * (∑ k : Fin (n - 1),
          Real.sin (((k.val + 1) * (2 * j.val + 1) : ℕ) * Real.pi / (n : ℝ)) : ℂ))) ∧
    (Even n → (hermAdj (transitiveTournament n)).charpoly.roots =
      (Finset.univ : Finset (Fin n)).val.map (fun j : Fin n =>
        ((-1 : ℂ) ^ j.val) + 2 * (∑ k : Fin (n / 2 - 1),
          Real.sin (((k.val + 1) * (2 * j.val + 1) : ℕ) * Real.pi / (n : ℝ)) : ℂ)))

end Audit.A4336
