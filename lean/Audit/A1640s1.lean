import Mathlib

set_option autoImplicit false

namespace Audit.A1640s1

structure MatroidData (N : ℕ) where
  bases : Finset (Finset (Fin N))

abbrev RankMatroid (k N : ℕ) :=
  { M : MatroidData N // ∀ B ∈ M.bases, B.card = k }

abbrev SchubertIndex (k N : ℕ) :=
  { S : Finset (Fin N) // S.card = k }

def IsIsomorphicMatroidData {N : ℕ} (M M' : MatroidData N) : Prop :=
  ∃ σ : Equiv.Perm (Fin N), M'.bases = M.bases.image (fun B => B.image (fun x => σ x))

def catalanBases (n : ℕ) : Finset (Finset (Fin (2 * n))) :=
  Finset.univ.filter fun T =>
    T.card = n ∧ ∀ i : Fin n, i.val + 1 ≤ (T.filter fun x => x.val ≤ 2 * i.val + 1).card

def catalanData (n : ℕ) : MatroidData (2 * n) :=
  ⟨catalanBases n⟩

def catalanClass (n : ℕ) : RankMatroid n (2 * n) :=
  ⟨catalanData n, fun B hB => (Finset.mem_filter.mp hB).2.1⟩

def IsDirectSumOfUniformMatroids {N : ℕ} (M : MatroidData N) : Prop :=
  ∃ (P : Finset (Finset (Fin N))) (r : Finset (Fin N) → ℕ),
    (∀ block ∈ P, ∀ block' ∈ P, block ≠ block' → Disjoint block block') ∧
    (∀ x : Fin N, ∃ block ∈ P, x ∈ block) ∧
    (∀ block ∈ P, r block ≤ block.card) ∧
    (∀ X : Finset (Fin N), X ∈ M.bases ↔ ∀ block ∈ P, (X ∩ block).card = r block)

def IsVertexPoint {k N : ℕ} (Ω : Set (SchubertIndex k N → ℝ))
    (x : SchubertIndex k N → ℝ) : Prop :=
  x ∈ Ω ∧ ∀ y ∈ Ω, ∀ z ∈ Ω, x ∈ openSegment ℝ y z → y = x

def IsExtremalMatroid {k N : ℕ}
    (p : RankMatroid k N → (SchubertIndex k N → ℝ))
    (Ω : Set (SchubertIndex k N → ℝ)) (M : RankMatroid k N) : Prop :=
  IsVertexPoint Ω (p M)

def InRelativeInterior {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Set E) (x : E) : Prop :=
  x ∈ s ∧ ∀ y ∈ s, ∃ z ∈ s, x ∈ openSegment ℝ y z

def DirectSumUniformVectors {k N : ℕ}
    (p : RankMatroid k N → (SchubertIndex k N → ℝ)) :
    Set (SchubertIndex k N → ℝ) :=
  {x | ∃ M : RankMatroid k N, IsDirectSumOfUniformMatroids M.1 ∧ p M = x}

def claim_1 : Prop :=
  ∀ n : ℕ,
    ∀ (p : RankMatroid n (2 * n) → (SchubertIndex n (2 * n) → ℝ)),
      ∀ (Ω : Set (SchubertIndex n (2 * n) → ℝ)),
        Ω = convexHull ℝ (Set.range p) →
        (∀ (M M' : RankMatroid n (2 * n)), IsIsomorphicMatroidData M.1 M'.1 → p M = p M') →
        (¬ IsExtremalMatroid p Ω (catalanClass n)) ∧
        (p (catalanClass n) ∈ Ω ∧
          InRelativeInterior (convexHull ℝ (DirectSumUniformVectors p)) (p (catalanClass n)))

end Audit.A1640s1
