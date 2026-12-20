import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8662

-- Auxiliary definitions for arXiv:1610.07907, Two remarks on even and
-- oddtown problems, by Benny Sudakov and Pedro Vieira.
-- The universe [n] is Fin n. A family is a Finset of subsets of Fin n.
-- interSet S is the intersection of the members of S, computed as the
-- set of points lying in every member of S.
-- kwiseEven n k A says every k distinct members of A meet in an even
-- sized set. strongKwiseEven n k A says this holds for every positive
-- j up to k. The Mod versions replace even by divisible by ell.
-- defectOdd ell n d A says every member has size not divisible by ell
-- and each member has at most d other members meeting it in a set
-- whose size is not divisible by ell.
-- charVec B is the characteristic vector of B over ZMod 2, and
-- linClosure A is the linear closure of A from page 7 of the paper:
-- all subsets whose characteristic vector lies in the span of the
-- characteristic vectors of members of A.
-- constr1Family n k F says F has the form in Construction 1: either
-- all unions of floor(n/2) pairwise disjoint 2-element blocks, or,
-- for odd n, such a union family together with k-1 further sets
-- obtained by adjoining one fixed uncovered point to k-1 distinct
-- members of the union family.
-- dupSet Y is the set B_i built from A_i in Lemma 16: Y on the first
-- copy of the universe and the complement of Y on the second copy.
-- dotMod is the standard dot product over ZMod ell.

def interSet {n : ℕ} (S : Finset (Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter (fun x => ∀ B ∈ S, x ∈ B)

def kwiseEven (n k : ℕ) (A : Finset (Finset (Fin n))) : Prop :=
  ∀ S ⊆ A, S.card = k -> Even (interSet S).card

def strongKwiseEven (n k : ℕ) (A : Finset (Finset (Fin n))) : Prop :=
  ∀ j : ℕ, 1 ≤ j -> j ≤ k -> kwiseEven n j A

def kwiseMod (ell n k : ℕ) (A : Finset (Finset (Fin n))) : Prop :=
  ∀ S ⊆ A, S.card = k -> (interSet S).card % ell = 0

def strongKwiseMod (ell n k : ℕ) (A : Finset (Finset (Fin n))) : Prop :=
  ∀ j : ℕ, 1 ≤ j -> j ≤ k -> kwiseMod ell n j A

def defectOdd (ell n d : ℕ) (A : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ A, B.card % ell ≠ 0) ∧
    ∀ B ∈ A, (A.filter (fun C => C ≠ B ∧ (B ∩ C).card % ell ≠ 0)).card ≤ d

def charVec {n : ℕ} (B : Finset (Fin n)) : Fin n -> ZMod 2 :=
  fun x => if x ∈ B then 1 else 0

noncomputable def linClosure {n : ℕ} (A : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  @Finset.filter (Finset (Fin n))
    (fun B => charVec B ∈ Submodule.span (ZMod 2) (charVec '' (A : Set (Finset (Fin n)))))
    (fun B => Classical.propDecidable _) Finset.univ

def constr1Family (n k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  (∃ B : Fin (n / 2) -> Finset (Fin n),
    (∀ i, (B i).card = 2) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      F = Finset.univ.image (fun S : Finset (Fin (n / 2)) => S.biUnion B)) ∨
  (Odd n ∧ ∃ (B : Fin (n / 2) -> Finset (Fin n)) (i0 : Fin n)
      (C : Finset (Finset (Fin n))),
    (∀ i, (B i).card = 2) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, i0 ∉ B i) ∧
      C ⊆ Finset.univ.image (fun S : Finset (Fin (n / 2)) => S.biUnion B) ∧
      C.card = k - 1 ∧
      F = (Finset.univ.image (fun S : Finset (Fin (n / 2)) => S.biUnion B)) ∪
        C.image (fun D => insert i0 D))

def dupSet {n : ℕ} (Y : Finset (Fin n)) : Finset (Fin (n + n)) :=
  Y.image (Fin.castAdd n) ∪ (Finset.univ \ Y).image (fun x => Fin.addNat x n)

def dotMod {ell n : ℕ} (u v : Fin n -> ZMod ell) : ZMod ell :=
  ∑ x, u x * v x

-- Construction 1, pages 2-3: for k at least 2 and
-- n at least 2 * ceil(log2 (k-1)) there is a family of the form in
-- Construction 1 which is a k-wise eventown, of size 2^(n/2) when n
-- is even and 2^(n/2) + k - 1 when n is odd. Nat.clog 2 is the
-- ceiling of log base 2 and n / 2 is the floor of n / 2.
def claim_1 : Prop :=
  ∀ n k : ℕ, 2 ≤ k -> 2 * Nat.clog 2 (k - 1) ≤ n ->
    ∃ F : Finset (Finset (Fin n)), constr1Family n k F ∧
      kwiseEven n k F ∧
      F.card = if Even n then 2 ^ (n / 2) else 2 ^ (n / 2) + k - 1

-- Theorem 2, page 3: a k-wise eventown with k at least 3, with more
-- than (3/4) * 2^(n/2) + (k-1) * n members and
-- n at least 2 * ceil(log2 (k-1)) + 4, is a subfamily of a family
-- from Construction 1. The size hypothesis is multiplied by 4.
def claim_2 : Prop :=
  ∀ n k : ℕ, 3 ≤ k -> 2 * Nat.clog 2 (k - 1) + 4 ≤ n ->
    ∀ A : Finset (Finset (Fin n)), kwiseEven n k A ->
      3 * 2 ^ (n / 2) + 4 * (k - 1) * n < 4 * A.card ->
      ∃ F : Finset (Finset (Fin n)), constr1Family n k F ∧ A ⊆ F

-- Theorem 3 first part, page 3, also Lemma 12 on page 6: a family
-- which is a k-wise eventown for every positive k is contained in
-- the family of all unions of some pairwise disjoint even sized
-- blocks. The paper writes k in N with N positive here, since the
-- defining condition (2) on page 2 quantifies over nonempty index
-- sets; the hypothesis is therefore stated for positive k.
def claim_3 : Prop :=
  ∀ n : ℕ, ∀ A : Finset (Finset (Fin n)),
    (∀ k : ℕ, 1 ≤ k -> kwiseEven n k A) ->
    ∃ (s : ℕ) (B : Fin s -> Finset (Fin n)),
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧ (∀ i, Even (B i).card) ∧
        A ⊆ Finset.univ.image (fun S : Finset (Fin s) => S.biUnion B)

-- Theorem 3 second part, page 3, also Lemma 14 on page 8: for k at
-- least 2, a strong k-wise eventown which is not a (k+1)-wise
-- eventown has at most 2^(n/2) - (2^k - k - 2) members. The bound
-- is stated over the integers exactly as printed, with the
-- subtraction outside the exponent.
def claim_4 : Prop :=
  ∀ n k : ℕ, 2 ≤ k -> ∀ A : Finset (Finset (Fin n)),
    strongKwiseEven n k A -> ¬ kwiseEven n (k + 1) A ->
    (A.card : ℤ) ≤ 2 ^ (n / 2) - (2 ^ k - k - 2 : ℤ)

-- Sharpness discussion for Theorem 3, page 3 and pages 9-10: for
-- k at least 2 and n at least 2^(k+1) - 1 there are strong k-wise
-- eventowns of size 2^(n/2 - (2^k - k - 2)) which are not
-- (k+1)-wise eventowns. Note the subtraction inside the exponent
-- in this size formula, as printed on pages 9-10.
def claim_5 : Prop :=
  ∀ n k : ℕ, 2 ≤ k -> 2 ^ (k + 1) - 1 ≤ n ->
    ∃ A : Finset (Finset (Fin n)), strongKwiseEven n k A ∧
      ¬ kwiseEven n (k + 1) A ∧ A.card = 2 ^ (n / 2 - (2 ^ k - k - 2))

-- Remark after Theorem 3, page 3, justified on page 9: strong
-- k-wise eventowns which are not (k+1)-wise eventowns only exist
-- for n at least 2^(k+1) - 1.
def claim_6 : Prop :=
  ∀ n k : ℕ, 2 ≤ k -> ∀ A : Finset (Finset (Fin n)),
    strongKwiseEven n k A -> ¬ kwiseEven n (k + 1) A ->
    2 ^ (k + 1) - 1 ≤ n

-- Lemma 11, page 5: distinct 0-1 vectors b_1, ..., b_t in a
-- non-degenerate subspace W of (ZMod ell)^n, ell prime, satisfying
-- (b_1 . b_1) (b_i . b_j) = (b_1 . b_i) (b_1 . b_j) and this is
-- nonzero for all i, j, force dim W at least
-- 2 * ceil(log2 (t+1)) - 1. Non-degenerate is spelled out as in
-- the paper: every nonzero u in W has some v in W with u . v
-- nonzero. The index b_1 presupposes t positive.
def claim_7 : Prop :=
  ∀ (ell n t : ℕ), Nat.Prime ell -> ∀ ht : 0 < t,
    ∀ (b : Fin t -> (Fin n -> ZMod ell))
      (W : Submodule (ZMod ell) (Fin n -> ZMod ell)),
      Function.Injective b ->
      (∀ i x, b i x = 0 ∨ b i x = 1) ->
      (∀ i, b i ∈ W) ->
      (∀ u ∈ W, u ≠ 0 -> ∃ v ∈ W, dotMod u v ≠ 0) ->
      (∀ i j, (dotMod (b ⟨0, ht⟩) (b ⟨0, ht⟩)) *
            dotMod (b i) (b j) =
          dotMod (b ⟨0, ht⟩) (b i) * dotMod (b ⟨0, ht⟩) (b j) ∧
        dotMod (b ⟨0, ht⟩) (b i) * dotMod (b ⟨0, ht⟩) (b j) ≠ 0) ->
      2 * Nat.clog 2 (t + 1) - 1 ≤ Module.finrank (ZMod ell) W

-- Lemma 13, page 7: the linear closure of a strong k-wise
-- eventown is again a strong k-wise eventown.
def claim_8 : Prop :=
  ∀ n k : ℕ, ∀ A : Finset (Finset (Fin n)),
    strongKwiseEven n k A -> strongKwiseEven n k (linClosure A)

-- Lemma 15, page 10: every k-wise eventown contains a strong
-- k-wise eventown subfamily obtained by deleting at most
-- (k-1) * n members. The size conclusion is written in the
-- equivalent form card A at most card A' plus (k-1) * n.
def claim_9 : Prop :=
  ∀ n k : ℕ, ∀ A : Finset (Finset (Fin n)), kwiseEven n k A ->
    ∃ A' ⊆ A, strongKwiseEven n k A' ∧ A.card ≤ A'.card + (k - 1) * n

-- Theorem 5, page 4: for prime ell there is a constant C > 0 such
-- that every d-defect ell-oddtown in [n] with n at least
-- C * d * log d has at most (d+1) * (n - 2 * (ceil(log2 (d+2)) - 1))
-- members. The constant is taken uniform in ell, d, n, as the
-- proof on pages 11-13 produces an absolute constant. The bound
-- is stated over the integers.
def claim_10 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (ell d n : ℕ), Nat.Prime ell ->
    ∀ A : Finset (Finset (Fin n)), defectOdd ell n d A ->
      C * (d : ℝ) * Real.log (d : ℝ) ≤ (n : ℝ) ->
      (A.card : ℤ) ≤ (d + 1 : ℤ) * (n - 2 * (Nat.clog 2 (d + 2) - 1 : ℤ))

-- Theorem 6 bound, page 4: for prime ell, a 1-defect ell-oddtown
-- in [n] has at most max(n, 2n - 4) members.
def claim_11 : Prop :=
  ∀ (ell n : ℕ), Nat.Prime ell -> ∀ A : Finset (Finset (Fin n)),
    defectOdd ell n 1 A -> A.card ≤ max n (2 * n - 4)

-- Theorem 6 existence part, page 4: for prime ell there are
-- 1-defect ell-oddtowns of size 2n - 4 for infinitely many n,
-- stated as: arbitrarily large such n exist.
def claim_12 : Prop :=
  ∀ (ell N : ℕ), Nat.Prime ell ->
    ∃ n : ℕ, N ≤ n ∧ ∃ A : Finset (Finset (Fin n)),
      defectOdd ell n 1 A ∧ A.card = 2 * n - 4

-- Construction 2, page 15: for ell at least 2, the unions of
-- floor(n/ell) pairwise disjoint ell-element blocks form a strong
-- k-wise ell-eventown of size 2^(n/ell) for every k.
def claim_13 : Prop :=
  ∀ ell n k : ℕ, 2 ≤ ell ->
    ∃ A : Finset (Finset (Fin n)), strongKwiseMod ell n k A ∧
      A.card = 2 ^ (n / ell)

-- Lemma 16, page 16: if ell divides n and k is odd, duplicating
-- each member of a strong (k-1)-wise ell-eventown together with
-- its complement on a second copy of the universe gives a strong
-- k-wise ell-eventown of the same size. The universe [2n] is
-- written Fin (n + n).
def claim_14 : Prop :=
  ∀ ell n k : ℕ, 2 ≤ ell -> ell ∣ n -> Odd k ->
    ∀ A : Finset (Finset (Fin n)), strongKwiseMod ell n (k - 1) A ->
      strongKwiseMod ell (n + n) k (A.image dupSet) ∧
        (A.image dupSet).card = A.card

-- Lemma 17, page 16: for every k and every power of two
-- ell = 2^a there are strong k-wise ell-eventowns in [n] of size
-- (2^(k+1) * ell)^(n / (2^k * ell)), with floor division.
def claim_15 : Prop :=
  ∀ k a n : ℕ,
    ∃ A : Finset (Finset (Fin n)), strongKwiseMod (2 ^ a) n k A ∧
      A.card = (2 ^ (k + 1) * 2 ^ a) ^ (n / (2 ^ k * 2 ^ a))

-- Construction 3, page 17: with t = ceil(log2 (d+1)) and
-- s = ell * t at most n, there is a d-defect ell-oddtown in [n]
-- of size (d+1) * (n - s), for prime ell.
def claim_16 : Prop :=
  ∀ ell d n : ℕ, Nat.Prime ell -> ell * Nat.clog 2 (d + 1) ≤ n ->
    ∃ A : Finset (Finset (Fin n)), defectOdd ell n d A ∧
      A.card = (d + 1) * (n - ell * Nat.clog 2 (d + 1))

end Audit.A8662
