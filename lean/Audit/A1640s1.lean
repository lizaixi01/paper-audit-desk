import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1640s1

open scoped Classical

noncomputable def paperMatroidPolytope (n : ℕ) (bases : Finset (Finset (Fin n))) :
    Set (Fin n → ℝ) :=
  convexHull ℝ ((fun B : Finset (Fin n) => fun i : Fin n => if i ∈ B then (1 : ℝ) else 0) ''
    (bases : Set (Finset (Fin n))))

noncomputable def paperIndicator (n : ℕ) (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) : ℤ :=
  if x ∈ X then 1 else 0

noncomputable def paperSchubertBases (n : ℕ) (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  Finset.univ.powerset.filter (fun T =>
    ∃ h : T.card = S.card,
      ∀ i : Fin S.card, T.orderEmbOfFin h i ≤ S.orderEmbOfFin rfl i)

noncomputable def paperSchubertPolytope (n : ℕ) (S : Finset (Fin n)) : Set (Fin n → ℝ) :=
  paperMatroidPolytope n (paperSchubertBases n S)

def paperSchubertExpansion (n k : ℕ) (bases : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → ℤ) : Prop :=
  ∀ x : Fin n → ℝ,
    paperIndicator n (paperMatroidPolytope n bases) x =
      ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) => S.card = k),
        c S * paperIndicator n (paperSchubertPolytope n S) x

def paperHasUniqueSchubertExpansion (n k : ℕ) (bases : Finset (Finset (Fin n))) : Prop :=
  ∃ c : Finset (Fin n) → ℤ,
    paperSchubertExpansion n k bases c ∧
      ∀ d : Finset (Fin n) → ℤ, paperSchubertExpansion n k bases d → d = c

noncomputable def paperCoordinate (n k : ℕ) (bases : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) : ℤ :=
  if h : paperHasUniqueSchubertExpansion n k bases then
    Classical.choose h S
  else
    0

def paperIsMatroid (n : ℕ) (bases : Finset (Finset (Fin n))) : Prop :=
  bases.Nonempty ∧
    ∀ B₁ ∈ bases, ∀ B₂ ∈ bases,
      ∀ x ∈ B₁ \ B₂, ∃ y ∈ B₂ \ B₁, (B₁.erase x) ∪ {y} ∈ bases

noncomputable def paperRank (n : ℕ) (bases : Finset (Finset (Fin n))) : ℕ :=
  if h : ∃ B, B ∈ bases then (Classical.choose h).card else 0

def paperMatroids (n k : ℕ) : Set (Finset (Finset (Fin n))) :=
  {bases | paperIsMatroid n bases ∧ paperRank n bases = k}

noncomputable def paperLabeledPolytope (k n : ℕ) : Set (Finset (Fin n) → ℝ) :=
  convexHull ℝ {p | ∃ bases ∈ paperMatroids n k,
    p = fun S : Finset (Fin n) => (paperCoordinate n k bases S : ℝ)}

def paperIsomorphism (n : ℕ) (bases₁ bases₂ : Finset (Finset (Fin n))) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),
    bases₂ = bases₁.image (fun B => B.image σ)

noncomputable def paperSchubertTypes (n k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.powerset.filter (fun S : Finset (Fin n) => S.card = k)

noncomputable def paperCanonicalRep (n k : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  if h : ∃ T ∈ paperSchubertTypes n k,
      paperIsomorphism n (paperSchubertBases n T) (paperSchubertBases n S) then
    Classical.choose h
  else
    S

noncomputable def paperUnlabeledTypes (n k : ℕ) : Finset (Finset (Fin n)) :=
  (paperSchubertTypes n k).image (paperCanonicalRep n k)

noncomputable def paperUnlabeledCoordinate (n k : ℕ) (bases : Finset (Finset (Fin n)))
    (T : Finset (Fin n)) : ℝ :=
  ∑ S ∈ (paperSchubertTypes n k).filter (fun S : Finset (Fin n) =>
    paperCanonicalRep n k S = T),
    (paperCoordinate n k bases S : ℝ)

noncomputable def paperUnlabeledPolytope (k n : ℕ) :
    Set ({T : Finset (Fin n) // T ∈ paperUnlabeledTypes n k} → ℝ) :=
  convexHull ℝ {p | ∃ bases ∈ paperMatroids n k,
    p = fun T => paperUnlabeledCoordinate n k bases T.val}

def paperIsVertex {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Set E) (x : E) : Prop :=
  x ∈ s ∧ ∀ y ∈ s, ∀ z ∈ s, x ∈ openSegment ℝ y z → y = z

noncomputable def paperCatalanBases (n : ℕ) : Finset (Finset (Fin (n * (1 + 1)))) :=
  paperSchubertBases (n * (1 + 1))
    (Finset.univ.filter (fun i : Fin (n * (1 + 1)) => i.val % 2 = 1))

noncomputable def paperUniformBases (a b m : ℕ) : Finset (Finset (Fin (m * (a + b)))) :=
  Finset.univ.powerset.filter (fun B => B.card = m * b)

noncomputable def paperDirectSumUniformBases (a b : ℕ) (γ : List ℕ) :
    Finset (Finset (Fin (γ.sum * (a + b)))) :=
  Finset.univ.powerset.filter (fun B =>
    ∀ i : Fin γ.length,
      (B.filter (fun j : Fin (γ.sum * (a + b)) =>
        ((γ.take i.val).sum * (a + b) ≤ j.val ∧
          j.val < (γ.take (i.val + 1)).sum * (a + b)))).card = γ[i.val] * b)

def paperIsDirectSumUniform (a b N : ℕ) (bases : Finset (Finset (Fin N))) : Prop :=
  ∃ γ : List ℕ, (∀ g ∈ γ, 1 ≤ g) ∧ ∃ h : N = γ.sum * (a + b),
    bases = h ▸ paperDirectSumUniformBases a b γ

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ h2 : n * (1 + 1) = 2 * n,
      let bases : Finset (Finset (Fin (2 * n))) := h2 ▸ paperCatalanBases n
      let p : {T : Finset (Fin (2 * n)) // T ∈ paperUnlabeledTypes (2 * n) n} → ℝ :=
        fun T => paperUnlabeledCoordinate (2 * n) n bases T.val
      p ∈ paperUnlabeledPolytope n (2 * n) ∧
      ¬ paperIsVertex (paperUnlabeledPolytope n (2 * n)) p ∧
      p ∈ interior (convexHull ℝ {q : {T : Finset (Fin (2 * n)) // T ∈ paperUnlabeledTypes (2 * n) n} → ℝ |
        ∃ U ∈ paperMatroids (2 * n) n, paperIsDirectSumUniform 1 1 (2 * n) U ∧
          q = fun T => paperUnlabeledCoordinate (2 * n) n U T.val})

end Audit.A1640s1
