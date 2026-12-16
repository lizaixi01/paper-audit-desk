import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1640s2

open Classical in
noncomputable def IsMatroid {N : ℕ} (B : Finset (Finset (Fin N))) : Prop :=
  B.Nonempty ∧
  (∀ B1 ∈ B, ∀ B2 ∈ B, B1.card = B2.card) ∧
  (∀ B1 ∈ B, ∀ B2 ∈ B, ∀ x ∈ B1 \ B2,
    ∃ y ∈ B2 \ B1, (B1.erase x) ∪ {y} ∈ B)

def rankOf {N : ℕ} (B : Finset (Finset (Fin N))) : ℕ :=
  B.sup Finset.card

def basisVector {N : ℕ} (T : Finset (Fin N)) : Fin N → ℝ :=
  fun i => if i ∈ T then 1 else 0

def matroidPolytope {N : ℕ} (B : Finset (Finset (Fin N))) : Set (Fin N → ℝ) :=
  convexHull ℝ {x | ∃ T ∈ B, x = basisVector T}

noncomputable def indicatorFn {N : ℕ} (X : Set (Fin N → ℝ)) : (Fin N → ℝ) → ℤ :=
  Set.indicator X (fun _ => 1)

def isoRel (N : ℕ) (B B' : Finset (Finset (Fin N))) : Prop :=
  ∃ e : Equiv.Perm (Fin N), B'.image (fun s => s.image e) = B

def IsValuation {N k : ℕ} {A : Type} [AddCommGroup A]
    (f : Finset (Finset (Fin N)) → A) : Prop :=
  ∀ (s : Finset (Finset (Finset (Fin N)))) (c : Finset (Finset (Fin N)) → ℤ),
    (∀ B ∈ s, IsMatroid B ∧ rankOf B = k) →
    (∀ x : Fin N → ℝ,
      ∑ B ∈ s, c B * indicatorFn (matroidPolytope B) x = 0) →
    ∑ B ∈ s, c B • f B = 0

def IsValuativeInvariant (N k : ℕ) {A : Type} [AddCommGroup A]
    (f : Finset (Finset (Fin N)) → A) : Prop :=
  IsValuation (N := N) (k := k) f ∧
  ∀ B B' : Finset (Finset (Fin N)), IsMatroid B → IsMatroid B' →
    rankOf B = k → rankOf B' = k → isoRel N B B' → f B = f B'

open Classical in
noncomputable def uniformBases (k N : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Finset (Fin N))).filter (fun T => T.card = k)

open Classical in
noncomputable def catalanBases (a b n : ℕ) : Finset (Finset (Fin (n * (a + b)))) :=
  (Finset.univ : Finset (Finset (Fin (n * (a + b))))).filter
    (fun T => T.card = n * b ∧
      ∀ j ∈ Finset.Icc 1 (n * b),
        j ≤ (T.filter (fun i =>
          i.val < ((j - 1) / b) * (a + b) + a + (j - 1) % b + 1)).card)

def zVal (n : ℕ) (lam : Nat.Partition n) : ℕ :=
  ∏ i ∈ Finset.Icc 1 n, i ^ (lam.parts.count i) * (lam.parts.count i).factorial

def claim_1 : Prop :=
  ∀ (a b n : ℕ), 1 ≤ a → 1 ≤ b → 1 ≤ n →
  ∀ (A : Type) [AddCommGroup A] [Module ℚ A],
  ∀ f : ∀ (N : ℕ), Finset (Finset (Fin N)) → A,
    (∀ N k : ℕ, IsValuativeInvariant N k (f N)) →
    f (n * (a + b)) (catalanBases a b n) =
      ∑ lam : Nat.Partition n,
        (1 / (zVal n lam : ℚ)) •
          (lam.parts.map (fun m => f (m * (a + b)) (uniformBases (m * b) (m * (a + b))))).sum

end Audit.A1640s2
