import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10731

open Finset

-- A beam is indexed by its user and its column in the user's filter.
abbrev IABeam {K : ℕ} (d : Fin K → ℕ) := Σ k : Fin K, Fin (d k)

-- The pair ((k,m),(j,n)) indexes the scalar equation u[k,m]^* H[k,j] v[j,n] = 0.
def iaEquations {K : ℕ} (d : Fin K → ℕ) : Finset (IABeam d × IABeam d) :=
  univ.filter fun e => e.1.1 ≠ e.2.1

-- A coordinate is tagged by its beam and row below the fixed identity block.
abbrev IACoord {K : ℕ} (A d : Fin K → ℕ) :=
  Σ b : IABeam d, Fin (A b.1 - d b.1)

def iaCoords {K : ℕ} (A d : Fin K → ℕ) (B : Finset (IABeam d)) :
    Finset (IACoord A d) :=
  B.sigma fun b => (univ : Finset (Fin (A b.1 - d b.1)))

-- The two summands distinguish receive and transmit coordinates. Reusing a beam
-- reuses its coordinates, even when the other endpoint of the equation changes.
def iaVars {K : ℕ} (M N d : Fin K → ℕ) (e : IABeam d × IABeam d) :
    Finset (IACoord N d ⊕ IACoord M d) :=
  (iaCoords N d {e.1}).disjSum (iaCoords M d {e.2})

def iaProper {K : ℕ} (M N d : Fin K → ℕ) : Prop :=
  ∀ S ⊆ iaEquations d, S.card ≤ (S.biUnion (iaVars M N d)).card

def iaNe {K : ℕ} (d : Fin K → ℕ) : ℕ :=
  ∑ k, ∑ j ∈ univ.erase k, d k * d j

def iaNv {K : ℕ} (M N d : Fin K → ℕ) : ℕ :=
  ∑ k, d k * (M k + N k - 2 * d k)

def iaConst (K a : ℕ) (_ : Fin K) := a

def iaSymProper (K M N d : ℕ) : Prop :=
  iaProper (iaConst K M) (iaConst K N) (iaConst K d)


theorem iaSupport {K : ℕ} (M N d : Fin K → ℕ) (S : Finset (IABeam d × IABeam d)) :
    S.biUnion (iaVars M N d) =
      (iaCoords N d (S.image Prod.fst)).disjSum (iaCoords M d (S.image Prod.snd)) := by
  ext x
  cases x <;> simp [iaVars, iaCoords, eq_comm]

def iaOtherBeams {K : ℕ} (d : Fin K → ℕ) (k : Fin K) : Finset (IABeam d) :=
  (univ.erase k).sigma fun j => (univ : Finset (Fin (d j)))

theorem iaRxFiber {K : ℕ} (d : Fin K → ℕ) (b : IABeam d) :
    ((iaEquations d).filter fun e => e.1 = b) = ({b} : Finset _) ×ˢ iaOtherBeams d b.1 := by
  ext ⟨r,t⟩
  simp only [iaEquations, mem_filter, mem_univ, true_and, mem_product, mem_singleton,
    iaOtherBeams, mem_sigma, mem_erase, and_true]
  constructor
  · rintro ⟨hne, rfl⟩
    exact ⟨rfl, hne.symm⟩
  · rintro ⟨rfl, hne⟩
    exact ⟨hne.symm, rfl⟩

theorem iaTxFiber {K : ℕ} (d : Fin K → ℕ) (b : IABeam d) :
    ((iaEquations d).filter fun e => e.2 = b) = iaOtherBeams d b.1 ×ˢ ({b} : Finset _) := by
  ext ⟨r,t⟩
  simp only [iaEquations, mem_filter, mem_univ, true_and, mem_product, mem_singleton,
    iaOtherBeams, mem_sigma, mem_erase, and_true]
  constructor <;> rintro ⟨hne, rfl⟩ <;> exact ⟨hne, rfl⟩

theorem iaEquationCount {K : ℕ} (d : Fin K → ℕ) :
    (iaEquations d).card = iaNe d := by
  rw [card_eq_sum_card_fiberwise (s := iaEquations d) (t := univ) (f := Prod.fst)
    (fun _ _ => mem_univ _)]
  simp_rw [iaRxFiber, card_product, card_singleton, one_mul]
  rw [Fintype.sum_sigma]
  simp [iaOtherBeams, card_sigma, iaNe, mul_sum]

theorem iaCoordinateCount {K : ℕ} (M N d : Fin K → ℕ)
    (h : ∀ k, d k ≤ min (M k) (N k)) :
    Fintype.card (IACoord N d ⊕ IACoord M d) = iaNv M N d := by
  simp [IACoord, IABeam, Fintype.sum_sigma, iaNv, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [← Nat.mul_add]
  have hk := h k
  congr 1
  omega

theorem iaNecessary {K : ℕ} {M N d : Fin K → ℕ}
    (h : ∀ k, d k ≤ min (M k) (N k)) (hp : iaProper M N d) :
    iaNe d ≤ iaNv M N d := by
  rw [← iaEquationCount, ← iaCoordinateCount M N d h]
  exact (hp (iaEquations d) (Subset.refl _)).trans (card_le_univ _)

theorem iaSymDegree {K d : ℕ} (k : Fin K) :
    (iaOtherBeams (iaConst K d) k).card = (K - 1) * d := by
  rw [iaOtherBeams, Finset.card_sigma]
  have h : (univ.erase k).card = K - 1 := by
    rw [card_erase_of_mem (mem_univ k), Finset.card_fin]
  rw [← h]
  exact sum_const_nat (fun _ _ => Finset.card_fin d)

theorem iaSymCoords {K d A : ℕ} (B : Finset (IABeam (iaConst K d))) :
    (iaCoords (iaConst K A) (iaConst K d) B).card = B.card * (A - d) := by
  rw [iaCoords, Finset.card_sigma]
  exact sum_const_nat (fun _ _ => Finset.card_fin (A - d))

-- Count the selected equations from each endpoint, weighting each projection
-- by its number of free coordinates. The zero-degree case includes K = 1.
theorem iaWeightedBound {s q r t a b : ℕ} (hr : s ≤ q * r) (ht : s ≤ q * t)
    (h : q ≤ a + b) : s ≤ r * a + t * b := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · rw [hq, zero_mul] at hr
    exact hr.trans (Nat.zero_le _)
  apply Nat.le_of_mul_le_mul_left _ hq
  calc
    q * s = s * q := Nat.mul_comm _ _
    _ ≤ s * (a + b) := Nat.mul_le_mul_left s h
    _ = s * a + s * b := Nat.mul_add _ _ _
    _ ≤ q * r * a + q * t * b :=
        Nat.add_le_add (Nat.mul_le_mul_right a hr) (Nat.mul_le_mul_right b ht)
    _ = q * (r * a + t * b) := by rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]

theorem iaSufficient {K M N d : ℕ} (hK : 0 < K) (hMN : d ≤ min M N)
    (h : (K + 1) * d ≤ M + N) : iaSymProper K M N d := by
  intro S hS
  rw [iaSupport, card_disjSum, iaSymCoords, iaSymCoords]
  apply iaWeightedBound (q := (K - 1) * d)
  · apply card_le_mul_card_image
    intro b _
    have hf := card_le_card (filter_subset_filter (fun e => e.1 = b) hS)
    rwa [iaRxFiber, card_product, card_singleton, one_mul, iaSymDegree] at hf
  · apply card_le_mul_card_image
    intro b _
    have hf := card_le_card (filter_subset_filter (fun e => e.2 = b) hS)
    rwa [iaTxFiber, card_product, card_singleton, mul_one, iaSymDegree] at hf
  · have hsum : N - d + (M - d) = M + N - 2 * d := by
      obtain ⟨hM, hN⟩ := le_min_iff.mp hMN
      omega
    rw [Nat.add_mul, Nat.one_mul] at h
    rw [hsum, Nat.sub_mul, Nat.one_mul]
    have hkd : d ≤ K * d := by simpa using Nat.mul_le_mul_right d hK
    omega

theorem iaSymCountIff {K M N d : ℕ} (hK : 0 < K)
    (hMN : d ≤ min M N) :
    (iaNe (iaConst K d) ≤ iaNv (iaConst K M) (iaConst K N) (iaConst K d) ↔
      (K + 1) * d ≤ M + N) := by
  have he : iaNe (iaConst K d) = K * d * ((K - 1) * d) := by
    simp [iaNe, iaConst, card_erase_of_mem, mul_assoc, mul_left_comm, mul_comm]
  have hv : iaNv (iaConst K M) (iaConst K N) (iaConst K d) =
      K * d * (M + N - 2 * d) := by
    simp [iaNv, iaConst, mul_assoc]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [he, hv]
    simp
  rw [he, hv, Nat.mul_le_mul_left_iff (Nat.mul_pos hK hd), Nat.sub_mul, Nat.one_mul,
    Nat.add_mul, Nat.one_mul]
  have hkd : d ≤ K * d := by simpa using Nat.mul_le_mul_right d hK
  omega


-- [REPAIR] K is positive for a K-user network. We also cover zero-dimensional stream spaces, including d=0, since their equation and coordinate index sets are empty.
def claim_1 : Prop :=
  ∀ K M N d : ℕ, 0 < K → d ≤ min M N →
    ((iaSymProper K M N d ↔
        iaNe (iaConst K d) ≤ iaNv (iaConst K M) (iaConst K N) (iaConst K d)) ∧
     (iaSymProper K M N d ↔ (K + 1) * d ≤ M + N))

theorem prove_claim_1 : claim_1 := by
  intro K M N d hK hMN
  have hcount := iaSymCountIff (d := d) (M := M) (N := N) hK hMN
  have hproper : iaSymProper K M N d ↔ (K + 1) * d ≤ M + N :=
    ⟨fun hp => hcount.mp (iaNecessary (fun _ => hMN) hp), iaSufficient hK hMN⟩
  exact ⟨hproper.trans hcount.symm, hproper⟩

-- [REPAIR] The ratio in Corollary 1 has denominator min(M,N), so this number of single-user degrees of freedom must be positive.
def claim_2 : Prop :=
  ∀ K M N d : ℕ, 0 < K → d ≤ min M N → 0 < min M N → iaSymProper K M N d →
    (d : ℚ) * K / (min M N : ℕ) ≤
      1 + ((max M N : ℕ) : ℚ) / (min M N : ℕ) - (d : ℚ) / (min M N : ℕ)

theorem prove_claim_2 : claim_2 := by
  intro K M N d hK hMN hmin hp
  have hpos : (0 : ℚ) < (min M N : ℕ) := Nat.cast_pos.mpr hmin
  have h := (prove_claim_1 K M N d hK hMN).2.mp hp
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm K d] at h
  have hnum : d * K + d ≤ min M N + max M N := by omega
  have hone : (1 : ℚ) = ((min M N : ℕ) : ℚ) / (min M N : ℕ) :=
    (div_self hpos.ne').symm
  rw [le_sub_iff_add_le, ← add_div, hone, ← add_div, div_le_div_iff_of_pos_right hpos]
  exact_mod_cast hnum

-- Corollary 2. Each equivalence preserves both proper and improper status.
-- [REPAIR] d + 1 ≤ N and d + 1 ≤ M in the respective branches express the printed integer inequalities before natural subtraction, avoiding truncation at zero.
def claim_3 : Prop :=
  ∀ K M N d : ℕ, 0 < K →
    (((d ≤ M ∧ d + 1 ≤ N) →
        (iaSymProper K M N d ↔ iaSymProper K (M + 1) (N - 1) d)) ∧
     ((d + 1 ≤ M ∧ d ≤ N) →
        (iaSymProper K M N d ↔ iaSymProper K (M - 1) (N + 1) d)))

theorem prove_claim_3 : claim_3 := by
  intro K M N d hK
  constructor
  · intro h
    rw [(prove_claim_1 K M N d hK (by omega)).2,
      (prove_claim_1 K (M + 1) (N - 1) d hK (by omega)).2]
    omega
  · intro h
    rw [(prove_claim_1 K M N d hK (by omega)).2,
      (prove_claim_1 K (M - 1) (N + 1) d hK (by omega)).2]
    omega

-- Theorem 1. The endpoint counts and stream demands may vary between users.
def claim_4 : Prop :=
  ∀ K : ℕ, 0 < K → ∀ M N d : Fin K → ℕ, (∀ k, d k ≤ min (M k) (N k)) →
    iaNv M N d < iaNe d → ¬ iaProper M N d

theorem prove_claim_4 : claim_4 := by
  intro K _ M N d h hlt hp
  exact (Nat.not_lt_of_ge (iaNecessary h hp)) hlt

end Audit.A10731
