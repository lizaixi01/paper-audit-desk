import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1640s8

noncomputable def indQ {m : ℕ} (s : Set (Fin m → ℝ)) : (Fin m → ℝ) → ℚ :=
  fun x => s.indicator (fun _ => (1 : ℚ)) x

noncomputable def indR {m : ℕ} (s : Set (Fin m → ℝ)) : (Fin m → ℝ) → ℝ :=
  fun x => s.indicator (fun _ => (1 : ℝ)) x

def zNat {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ∏ i ∈ Finset.Icc 1 n, i ^ (p.parts.count i) * Nat.factorial (p.parts.count i)

def catalanPolytope (n : ℕ) : Set (Fin (2 * n) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = (n : ℝ) ∧
    ∀ j : ℕ, 0 < j → j < n →
      (j : ℝ) ≤ ∑ i : Fin (2 * n), if i.val < 2 * j then x i else 0}

def partsDesc {n : ℕ} (p : Nat.Partition n) : List ℕ :=
  p.parts.sort (fun a b => a ≥ b)

def uniformLambdaPolytope {n : ℕ} (p : Nat.Partition n) : Set (Fin (2 * n) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧
    ∀ t : ℕ, ∀ ht : t < (partsDesc p).length,
      (∑ i : Fin (2 * n),
        if 2 * ((partsDesc p).take t).sum ≤ i.val ∧
            i.val < 2 * (((partsDesc p).take t).sum + (partsDesc p).get ⟨t, ht⟩) then x i else 0)
        = ((partsDesc p).get ⟨t, ht⟩ : ℝ)}

def schubertPolytope {N : ℕ} (S : Finset (Fin N)) : Set (Fin N → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = (S.card : ℝ) ∧
    ∀ j : Fin S.card,
      ((j.val + 1 : ℕ) : ℝ) ≤
        ∑ i : Fin N, if i.val ≤ (S.orderEmbOfFin rfl j).val then x i else 0}

def matroidPolytope {N : ℕ} (Bases : Set (Finset (Fin N))) : Set (Fin N → ℝ) :=
  convexHull ℝ
    {x | ∃ b ∈ Bases, x = fun i => if i ∈ b then (1 : ℝ) else 0}

abbrev Coord (r N : ℕ) : Type :=
  {S : Finset (Fin N) // S.card = r} → ℚ

noncomputable def pOf {N r : ℕ} (Bases : Set (Finset (Fin N))) : Coord r N :=
  Classical.epsilon
    (fun c => ∀ x : Fin N → ℝ,
      indR (matroidPolytope Bases) x =
        ∑ s : {S : Finset (Fin N) // S.card = r},
          c s * indR (schubertPolytope s.val) x)

def IsMatroidBases (N r : ℕ) (Bases : Set (Finset (Fin N))) : Prop :=
  Bases.Nonempty ∧ (∀ b ∈ Bases, b.card = r) ∧
    ∀ B₁ ∈ Bases, ∀ B₂ ∈ Bases, ∀ x : Fin N, x ∈ B₁ → x ∉ B₂ →
      ∃ y : Fin N, y ∈ B₂ ∧ y ∉ B₁ ∧ insert x (B₁.erase y) ∈ Bases

def omegaBar (r N : ℕ) : Set (Coord r N) :=
  convexHull ℚ
    {y | ∃ Bases : Set (Finset (Fin N)),
      IsMatroidBases N r Bases ∧ y = pOf Bases}

def catalanBases (n : ℕ) : Set (Finset (Fin (2 * n))) :=
  {T | T.card = n ∧ ∀ j : ℕ, 0 < j → j < n →
      j ≤ (T.filter (fun i => i.val < 2 * j)).card}

noncomputable def catalanPoint (n : ℕ) : Coord n (2 * n) :=
  pOf (catalanBases n)

noncomputable def claim_1 : Prop :=
  ∀ n : ℕ,
    (∀ x : Fin (2 * n) → ℝ,
      indQ (catalanPolytope n) x =
        ∑ p : Nat.Partition n,
          ((zNat p : ℚ)⁻¹) * indQ (uniformLambdaPolytope p) x) ∧
    catalanPoint n ∈ interior (omegaBar n (2 * n))

end Audit.A1640s8
