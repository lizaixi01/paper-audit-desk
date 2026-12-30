import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11133

open Finset

abbrev meVec := Fin 3 → ℝ

noncomputable def meN (u : meVec) : ℝ := Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)

noncomputable def meSum (u : meVec) : ℝ := u 0 + u 1 + u 2

noncomputable def meDot (u v : meVec) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

noncomputable def meStep (u v w : meVec) : meVec := fun i => 2 * (u i + v i) - w i

-- The paper writes N ∪ {0} when zero is included.
def meSquare (u : meVec) : Prop :=
  meN u = meSum u ∧ ∃ k : ℕ, 0 < k ∧ meN u = (k : ℝ) ^ 2

-- [REPAIR] The definition on L677 starts with integer vectors. Use all its equations and the positive-square condition over the real domain stated in Lemma A on L704. The witness is integral and works on both domains.
def meTriple (u v w : meVec) : Prop :=
  meSquare u ∧ meSquare v ∧ meSquare w ∧
  2 * meDot u v - meDot v w - meDot w u =
    2 * meN u * meN v - meN v * meN w - meN w * meN u ∧
  2 * meDot u w - meDot v w - meDot v u =
    2 * meN u * meN w - meN v * meN w - meN v * meN u ∧
  2 * meDot v w - meDot v u - meDot w u =
    2 * meN v * meN w - meN v * meN u - meN w * meN u

def claim_1 : Prop :=
  ∀ u v w : meVec, meTriple u v w →
    let x := meStep u v w
    let y := meStep w v u
    let z := meStep w u v
    (meTriple u v x ∧ meTriple u w z ∧ meTriple v w y) ∧
    (meN x ^ 2 = (2 * meN u + 2 * meN v - meN w) ^ 2 ∧
     meN y ^ 2 = (2 * meN w + 2 * meN v - meN u) ^ 2 ∧
     meN z ^ 2 = (2 * meN w + 2 * meN u - meN v) ^ 2)

noncomputable def meE1 : meVec := ![1, 0, 0]
noncomputable def meE2 : meVec := ![0, 1, 0]
noncomputable def meE3 : meVec := ![0, 0, 1]

theorem meBasis : meTriple meE1 meE2 meE3 := by
  have h : ∃ k : ℕ, 0 < k ∧ (1 : ℝ) = (k : ℝ) ^ 2 := ⟨1, by decide, by norm_num⟩
  norm_num [meTriple, meSquare, meE1, meE2, meE3, meDot, meN, meSum, h]

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have hx : meSquare (meStep meE1 meE2 meE3) :=
    (h meE1 meE2 meE3 meBasis).1.1.2.2.1
  obtain ⟨hs, k, _, hk⟩ := hx
  rw [hs] at hk
  norm_num [meSum, meStep, meE1, meE2, meE3] at hk
  have he : 3 = k ^ 2 := by exact_mod_cast hk
  by_cases ht : k ≤ 1
  · have h1 : k = 1 := by omega
    norm_num [h1] at he
  · have hb := Nat.pow_le_pow_left (show 2 ≤ k by omega) 2
    omega

theorem meNSq (u : meVec) : meN u ^ 2 = meDot u u := by
  unfold meN meDot
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem meDotComm (u v : meVec) : meDot u v = meDot v u := by
  unfold meDot
  ring

theorem meStepSq (u v w : meVec)
    (h : 2 * meDot u v - meDot v w - meDot w u =
      2 * meN u * meN v - meN v * meN w - meN w * meN u) :
    meN (meStep u v w) ^ 2 = (2 * meN u + 2 * meN v - meN w) ^ 2 := by
  have e : meDot (meStep u v w) (meStep u v w) =
      4 * meDot u u + 4 * meDot v v + meDot w w +
      4 * (2 * meDot u v - meDot v w - meDot w u) := by
    unfold meStep meDot
    ring
  rw [meNSq, e, h, ← meNSq, ← meNSq, ← meNSq]
  ring

-- The three identities of part (ii) hold for every F-triple.
theorem mePartII (u v w : meVec) (h : meTriple u v w) :
    meN (meStep u v w) ^ 2 = (2 * meN u + 2 * meN v - meN w) ^ 2 ∧
    meN (meStep w v u) ^ 2 = (2 * meN w + 2 * meN v - meN u) ^ 2 ∧
    meN (meStep w u v) ^ 2 = (2 * meN w + 2 * meN u - meN v) ^ 2 := by
  obtain ⟨_, _, _, h₁, h₂, h₃⟩ := h
  refine ⟨meStepSq _ _ _ h₁, meStepSq _ _ _ ?_, meStepSq _ _ _ ?_⟩
  · rw [meDotComm w v, meDotComm u w]
    linear_combination h₃
  · rw [meDotComm w u, meDotComm u v]
    linear_combination h₂

-- A separate invariant for the trivalent graph in Appendix A.
-- It does not require the norms to be perfect squares.
noncomputable def meD (u v : meVec) : ℝ := meSum u * meSum v - meDot u v

def meGood (u v w : meVec) : Prop :=
  meN u = meSum u ∧ meN v = meSum v ∧ meN w = meSum w ∧
  meD u v = 1 ∧ meD v w = 1 ∧ meD w u = 1

theorem meDComm (u v : meVec) : meD u v = meD v u := by
  unfold meD
  rw [meDotComm, mul_comm]

theorem meNull (u : meVec) (hu : meN u = meSum u) : meD u u = 0 := by
  rw [meD, ← meNSq, hu, sq, sub_self]

theorem meDStep (u v w a : meVec) :
    meD (meStep u v w) a = 2 * (meD u a + meD v a) - meD w a := by
  unfold meD meSum meDot meStep
  ring

-- Cauchy-Schwarz implies (s(u)s(x)-1)^2 ≤ (s(u)s(x))^2.
-- Thus the sums have the same sign.
theorem meSign (u x : meVec) (hu : meN u = meSum u)
    (hx : meD x x = 0) (hux : meD u x = 1) : meN x = meSum x := by
  have hcs : meDot u x ^ 2 ≤ meDot u u * meDot x x := by
    simpa [Fin.sum_univ_succ, meDot, sq, add_assoc] using
      Finset.sum_mul_sq_le_sq_mul_sq univ u x
  have huu : meDot u u = meSum u ^ 2 := by rw [← meNSq, hu]
  have hxx : meDot x x = meSum x ^ 2 := by
    unfold meD at hx
    linarith
  have hxs : meDot u x = meSum u * meSum x - 1 := by
    unfold meD at hux
    linarith
  rw [huu, hxx, hxs, ← mul_pow] at hcs
  have hp : 0 < meSum u * meSum x := by nlinarith
  have hs : 0 ≤ meSum u := hu ▸ Real.sqrt_nonneg _
  have ht : 0 < meSum x := pos_of_mul_pos_right hp hs
  have he := (meNSq x).trans hxx
  have hn : 0 ≤ meN x := Real.sqrt_nonneg _
  exact (sq_eq_sq₀ hn ht.le).mp he

theorem mePreserve (u v w : meVec) (h : meGood u v w) :
    meGood u v (meStep u v w) := by
  obtain ⟨hu, hv, hw, huv, hvw, hwu⟩ := h
  let x := meStep u v w
  have hxu : meD x u = 1 := by
    rw [meDStep, meNull u hu, meDComm v u, huv, hwu]
    norm_num
  have hxv : meD x v = 1 := by
    rw [meDStep, meNull v hv, meDComm w v, hvw, huv]
    norm_num
  have hxw : meD x w = 4 := by
    rw [meDStep, meNull w hw, meDComm u w, hvw, hwu]
    norm_num
  have hxx : meD x x = 0 := by
    rw [meDStep, meDComm u x, meDComm v x, meDComm w x, hxu, hxv, hxw]
    norm_num
  exact ⟨hu, hv, meSign u x hu hxx ((meDComm u x).trans hxu), huv,
    (meDComm v x).trans hxv, hxu⟩

-- Generate all triples reached by successive replacements and
-- reordering, starting at the canonical basis.
inductive meReached : meVec → meVec → meVec → Prop
  | basis : meReached meE1 meE2 meE3
  | turn {u v w} : meReached u v w → meReached w u v
  | swap {u v w} : meReached u v w → meReached v u w
  | step {u v w} : meReached u v w → meReached u v (meStep u v w)

theorem meInvariant {u v w : meVec} (h : meReached u v w) : meGood u v w := by
  induction h with
  | basis => norm_num [meGood, meD, meE1, meE2, meE3, meN, meSum, meDot]
  | turn _ ih =>
    obtain ⟨hu, hv, hw, huv, hvw, hwu⟩ := ih
    exact ⟨hw, hu, hv, hwu, huv, hvw⟩
  | swap _ ih =>
    obtain ⟨hu, hv, hw, huv, hvw, hwu⟩ := ih
    exact ⟨hv, hu, hw, (meDComm _ _).trans huv,
      (meDComm _ _).trans hwu, (meDComm _ _).trans hvw⟩
  | step _ ih => exact mePreserve _ _ _ ih

theorem meGraphNorm {u v w : meVec} (h : meReached u v w) :
    meN u = meSum u ∧ meN v = meSum v ∧ meN w = meSum w := by
  obtain ⟨hu, hv, hw, _⟩ := meInvariant h
  exact ⟨hu, hv, hw⟩

end Audit.A11133
