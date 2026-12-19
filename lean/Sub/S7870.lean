import Mathlib
import Audit.A2355

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7870

open Audit.A2355

open Finset

def gapSign (i j : ℕ) : ℤ := if i < j then -1 else if j < i then 1 else 0

def binWeight (n i : ℕ) : ℤ := (2*n).choose i

def centered (n i : ℕ) : ℤ := (i:ℤ)-n

theorem listIntSum (f : ℕ → ℤ) (N : ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ range N, f i := by
  induction N with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem absOdd (n i j r : ℕ) (hr : Odd r) :
    |centered n i ^ r - centered n j ^ r| =
      centered n i ^ r * gapSign i j + centered n j ^ r * gapSign j i := by
  rcases lt_trichotomy i j with h|h|h
  · have ht := hr.strictMono_pow (show centered n i < centered n j by unfold centered; omega)
    rw [abs_of_neg (sub_neg.mpr ht)]
    simp [gapSign,h,h.not_gt]
    ring
  · subst j
    simp [gapSign]
  · have ht := hr.strictMono_pow (show centered n j < centered n i by unfold centered; omega)
    rw [abs_of_pos (sub_pos.mpr ht)]
    simp [gapSign,h,h.not_gt,sub_eq_add_neg]

theorem splitAbsolute (n r : ℕ) (hr : Odd r) :
    absoluteBinomialSum n r =
      ∑ j ∈ range (2*n+1), binWeight n j *
        ∑ i ∈ range (2*n+1), 2*centered n i^r * binWeight n i * gapSign i j := by
  let S := range (2*n+1)
  let F (i j : ℕ) := binWeight n j * (centered n i^r * binWeight n i * gapSign i j)
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, (F i j + F j i) := by
      simp only [absoluteBinomialSum, listIntSum, Int.ofNat_eq_natCast, Int.natCast_natAbs,
        Nat.cast_mul]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      change binWeight n i * binWeight n j * |centered n i ^ r - centered n j ^ r| = _
      rw [absOdd n i j r hr]
      unfold F
      ring
    _ = (∑ j ∈ S, ∑ i ∈ S, F i j) + ∑ j ∈ S, ∑ i ∈ S, F i j := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := F)]
    _ = _ := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro i _
      unfold F
      ring

-- Discrete summation by parts across the sign change at j.
theorem sumSignDiff (f : ℕ → ℤ) (N j : ℕ) (hj : j ≤ N) (h0 : f 0 = 0) (hn : f (N+1) = 0) :
    (∑ i ∈ range (N+1), (f i - f (i+1)) * gapSign i j) = f j + f (j+1) := by
  let g (i : ℕ) := if i ≤ j then -f i else f i
  have h (i : ℕ) : (f i - f (i+1))*gapSign i j =
      (g i - g (i+1)) + if i = j then f j + f (j+1) else 0 := by
    unfold g gapSign
    rcases lt_trichotomy i j with lt|eq|gt
    · simp [lt,lt.ne,lt.le,show i+1 ≤ j by omega]; ring
    · subst i
      simp
    · simp [gt,gt.not_gt,gt.ne',gt.not_ge,show ¬i+1 ≤ j by omega]
  simp_rw [h]
  rw [sum_add_distrib, sum_range_sub', sum_ite_eq', ite_eq_left (mem_range.mpr (by omega))]
  simp [g,h0,hn]

def boundary (n p : ℕ) (A : ℤ → ℤ) (i : ℕ) : ℤ :=
  (binWeight n i * i)^p * A (centered n i)

theorem boundaryEnds (n p : ℕ) (hp : p ≠ 0) (A : ℤ → ℤ) :
    boundary n p A 0 = 0 ∧ boundary n p A (2*n+1) = 0 := by
  simp [boundary,binWeight,hp]

theorem boundaryPair (n p i : ℕ) (hi : i ≤ 2*n) (A : ℤ → ℤ) :
    boundary n p A i = binWeight n i ^ p *
      (((n:ℤ)+centered n i)^p * A (centered n i)) ∧
    boundary n p A (i+1) = binWeight n i ^ p *
      (((n:ℤ)-centered n i)^p * A (centered n i + 1)) := by
  have he : binWeight n (i+1) * ((i+1:ℕ):ℤ) = binWeight n i * ((2*n-i:ℕ):ℤ) := by
    unfold binWeight
    exact_mod_cast Nat.choose_succ_right_eq (2*n) i
  constructor
  · rw [boundary, mul_pow, mul_assoc, show (n:ℤ)+centered n i = i by unfold centered; ring]
  · rw [boundary, he, mul_pow, mul_assoc, Nat.cast_sub hi,
      show ((2*n:ℕ):ℤ)-(i:ℤ) = (n:ℤ)-centered n i by unfold centered; push_cast; ring,
      show centered n (i+1) = centered n i + 1 by unfold centered; push_cast; ring]

theorem oddReduction (n r : ℕ) (hr : Odd r) (A B : ℤ → ℤ)
    (hminus : ∀ x : ℤ, (n+x)*A x - (n-x)*A (x+1) = 2*x^r)
    (hplus : ∀ x : ℤ, (n+x)*A x + (n-x)*A (x+1) = B x) :
    absoluteBinomialSum n r = ∑ j ∈ range (2*n+1), binWeight n j ^ 2 * B (centered n j) := by
  have hend := boundaryEnds n 1 one_ne_zero A
  have hdiff (i : ℕ) (hi : i ≤ 2*n) :
      2 * centered n i^r * binWeight n i = boundary n 1 A i - boundary n 1 A (i+1) := by
    obtain ⟨h1,h2⟩ := boundaryPair n 1 i hi A
    rw [← hminus, h1, h2]
    simp only [pow_one]
    ring
  rw [splitAbsolute n r hr]
  refine sum_congr rfl ?_
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [sum_congr rfl (fun i hi => congrArg (· * gapSign i j)
    (hdiff i (Nat.le_of_lt_succ (mem_range.mp hi)))),
    sumSignDiff _ _ _ hj' hend.1 hend.2]
  obtain ⟨h1,h2⟩ := boundaryPair n 1 j hj' A
  rw [h1,h2,← hplus]
  simp only [pow_one]
  ring

theorem binDifference (n : ℕ) (A B : ℤ → ℤ)
    (he : ∀ x : ℤ, (n+x)^2*A x - (n-x)^2*A (x+1) = B x) :
    ∑ i ∈ range (2*n+1), binWeight n i ^ 2 * B (centered n i) = 0 := by
  have hend := boundaryEnds n 2 (by decide) A
  calc
    _ = ∑ i ∈ range (2*n+1), (boundary n 2 A i - boundary n 2 A (i+1)) := by
      refine sum_congr rfl ?_
      intro i hi
      obtain ⟨h1,h2⟩ := boundaryPair n 2 i (Nat.le_of_lt_succ (mem_range.mp hi)) A
      rw [h1,h2,← he,mul_sub]
    _ = 0 := by rw [sum_range_sub',hend.1,hend.2,sub_zero]

def evenMoment (n k : ℕ) : ℤ :=
  ∑ i ∈ range (2*n+1), binWeight n i ^ 2 * centered n i ^ k

theorem momentZero (n : ℕ) : evenMoment n 0 = ((4*n).choose (2*n):ℤ) := by
  simp only [evenMoment, pow_zero, mul_one, binWeight]
  rw [show 4*n = 2*(2*n) by ring]
  exact_mod_cast Nat.sum_range_choose_sq (2*n)

theorem shiftedMoments (n r s : ℕ) (c d : ℤ) (A : ℤ → ℤ)
    (he : ∀ x : ℤ, (n+x)^2*A x - (n-x)^2*A (x+1) = 2*(c*x^r - d*x^s)) :
    c*evenMoment n r = d*evenMoment n s := by
  have h := binDifference n A (fun x => 2*(c*x^r - d*x^s)) he
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  apply sub_eq_zero.mp
  apply Eq.trans _ h
  simp only [evenMoment, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem momentTwo (n : ℕ) : (4*(n:ℤ)-1)*evenMoment n 2 = (n:ℤ)^2*evenMoment n 0 := by
  apply shiftedMoments _ _ _ _ _ (fun x => 2*x-1)
  intro x
  ring

theorem momentFour (n : ℕ) :
    (4*(n:ℤ)-3)*evenMoment n 4 = (3*(n:ℤ)^2-2*n)*evenMoment n 2 := by
  apply shiftedMoments _ _ _ _ _ (fun x => x*(x-1)*(2*x-1))
  intro x
  ring

def cubicFactor (n : ℕ) (x : ℤ) := x*(x-1) + n

def cubicWeight (n : ℕ) (x : ℤ) := 2*(n:ℤ)^2 + 2*(n-1:ℤ)*x^2

theorem thirdPower (n : ℕ) :
    absoluteBinomialSum n 3 = 2*(n:ℤ)^2*evenMoment n 0 + 2*(n-1:ℤ)*evenMoment n 2 := by
  rw [oddReduction n 3 (by decide) (cubicFactor n) (cubicWeight n)
    (by intro x; unfold cubicFactor; ring) (by intro x; unfold cubicWeight cubicFactor; ring)]
  simp only [evenMoment, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold cubicWeight; ring

theorem fifthPower (n : ℕ) :
    absoluteBinomialSum n 5 = 2*(n-2:ℤ)*evenMoment n 4 + 2*(n:ℤ)*evenMoment n 2 +
      (2*(n:ℤ)-1)*absoluteBinomialSum n 3 := by
  let A (x : ℤ) := x^2*(x-1)^2 + (2*n-1:ℤ)*cubicFactor n x
  let B (x : ℤ) := 2*(n-2:ℤ)*x^4 + 2*(n:ℤ)*x^2 + (2*n-1:ℤ)*cubicWeight n x
  rw [oddReduction n 5 (by decide) A B (by intro x; unfold A cubicFactor; ring)
    (by intro x; unfold B A cubicWeight cubicFactor; ring),
    oddReduction n 3 (by decide) (cubicFactor n) (cubicWeight n)
    (by intro x; unfold cubicFactor; ring) (by intro x; unfold cubicWeight cubicFactor; ring)]
  simp only [evenMoment, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold B; ring

theorem prove_claim_1 : Audit.A2355.claim_1 := by
  intro n _
  change absoluteBinomialSum n 3 * (4*(n:ℤ)-1) =
    2*(n:ℤ)^2*(5*n-2)*((4*n).choose (2*n):ℤ) ∧
    absoluteBinomialSum n 5 * (4*(n:ℤ)-1)*(4*n-3) =
      2*(n:ℤ)^2*(43*(n:ℤ)^3-70*(n:ℤ)^2+36*n-6)*((4*n).choose (2*n):ℤ)
  rw [← momentZero]
  constructor
  · linear_combination (4*(n:ℤ)-1)*thirdPower n + 2*(n-1:ℤ)*momentTwo n
  · let x : ℤ := n
    linear_combination (4*x-1)*(4*x-3)*fifthPower n +
      2*(x-2)*(4*x-1)*momentFour n +
      (2*(x-2)*(3*x^2-2*x)+2*x*(4*x-3))*momentTwo n +
      (2*x-1)*(4*x-3)*((4*x-1)*thirdPower n + 2*(x-1)*momentTwo n)

end Sub.S7870
