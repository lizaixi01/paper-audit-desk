import Mathlib

set_option autoImplicit false

namespace Audit.A1640s8

open scoped Classical

noncomputable def indFun {m : ℕ} (S : Set (Fin m → ℝ)) : (Fin m → ℝ) → ℝ :=
  fun x => if x ∈ S then 1 else 0

noncomputable def catalanPolytope (n : ℕ) : Set (Fin (2 * n) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i = (n : ℝ)) ∧
    ∀ j : ℕ, j ∈ Finset.Icc 1 (n - 1) →
      (j : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n) => i.val < 2 * j), x i}

def IsPartitionSeq (n : ℕ) (a : Fin n → Fin (n + 1)) : Prop :=
  (∑ i, (a i : ℕ) = n) ∧ ∀ i j : Fin n, i ≤ j → (a j : ℕ) ≤ (a i : ℕ)

noncomputable def prefixSum {n : ℕ} (a : Fin n → Fin (n + 1)) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), (a j : ℕ)

noncomputable def uniformPolytope {n : ℕ} (a : Fin n → Fin (n + 1)) : Set (Fin (2 * n) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ k : ℕ, k ≤ n →
    (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n) => i.val < 2 * prefixSum a k), x i)
      = (prefixSum a k : ℝ)}

noncomputable def multSeq {n : ℕ} (a : Fin n → Fin (n + 1)) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => (a j : ℕ) = i)).card

noncomputable def zSeq (n : ℕ) (a : Fin n → Fin (n + 1)) : ℝ :=
  ∏ i ∈ Finset.Icc 1 n, ((i : ℝ) ^ (multSeq a i) * ((multSeq a i).factorial : ℝ))

noncomputable def codeFinset {N : ℕ} (S : Finset (Fin N)) : ℕ :=
  ∑ i ∈ S, 2 ^ (i.val + 1)

noncomputable def schubertPolytope {N : ℕ} (S : Finset (Fin N)) : Set (Fin N → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i = (S.card : ℝ)) ∧ ∀ t : Fin N,
    ((S.filter (fun s : Fin N => s.val ≤ t.val)).card : ℝ) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val ≤ t.val), x i}

noncomputable def coeffSeqsFor (N r : ℕ) (P : Set (Fin N → ℝ)) : Set (ℕ → ℝ) :=
  {c | (∀ k : ℕ, (∀ S : Finset (Fin N), S.card = r → codeFinset S ≠ k) → c k = 0) ∧
    indFun P = ∑ S : {S : Finset (Fin N) // S.card = r},
      (c (codeFinset S.1)) • indFun (schubertPolytope S.1)}

def IsMatroidBases {N r : ℕ} (B : Finset (Finset (Fin N))) : Prop :=
  (∀ T ∈ B, T.card = r) ∧ B.Nonempty ∧
    ∀ B1 ∈ B, ∀ B2 ∈ B, ∀ x ∈ B1, x ∉ B2 →
      ∃ y ∈ B2, y ∉ B1 ∧ insert y (B1.erase x) ∈ B

noncomputable def basisPolytope {N : ℕ} (B : Finset (Finset (Fin N))) : Set (Fin N → ℝ) :=
  convexHull ℝ ((fun T : Finset (Fin N) => fun i : Fin N => if i ∈ T then (1 : ℝ) else 0)
    '' (B : Set (Finset (Fin N))))

noncomputable def OmegaBar (r N : ℕ) : Set (ℕ → ℝ) :=
  convexHull ℝ {c | ∃ B : Finset (Finset (Fin N)), IsMatroidBases (N := N) (r := r) B ∧
    c ∈ coeffSeqsFor N r (basisPolytope B)}

noncomputable def catalanBases (m : ℕ) : Finset (Finset (Fin (2 * m))) :=
  (Finset.univ.powersetCard m).filter
    (fun T => ∀ j ∈ Finset.Icc 1 m, j ≤ (T.filter (fun t : Fin (2 * m) => t.val < 2 * j)).card)

noncomputable def catalanSeq (m : ℕ) : ℕ → ℝ :=
  if h : (coeffSeqsFor (2 * m) m (basisPolytope (catalanBases m))).Nonempty then
    Classical.choose h
  else 0

def IsInteriorPointIn {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (x : E) (s : Set E) : Prop :=
  x ∈ s ∧ ∀ y ∈ affineSpan ℝ s, ∀ᶠ z in nhdsWithin x (affineSpan ℝ s : Set E), z ∈ s

def claim_1 : Prop :=
  ∀ n r : ℕ, 0 < n →
    (indFun (catalanPolytope n) =
      ∑ a : {a : Fin n → Fin (n + 1) // IsPartitionSeq n a},
        (zSeq n a.1)⁻¹ • indFun (uniformPolytope a.1)) ∧
    IsInteriorPointIn (catalanSeq n) (OmegaBar r n)

end Audit.A1640s8
