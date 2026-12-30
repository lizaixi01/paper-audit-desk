import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11132

open Finset Filter Topology

-- Appendix A. The index i in p i is the actual purchase day (starting at 1).
-- [REPAIR] L61–63, L322–346, L355–358: the day indices and B are positive integers as in C(B) and C(B−1). Index 0 has no mass in the LP and is never inspected.
def mdDist (p : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ p (i+1)) ∧ HasSum (fun i : ℕ => p (i+1)) 1

noncomputable def mdF (p : ℕ → ℝ) (x : ℕ) : ℝ := ∑ i ∈ range x, p (i+1)

-- Under mdDist the probability of not buying by day x is exactly 1 minus the cumulative mass.
noncomputable def mdCost (B x : ℕ) (p : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range x, ((B : ℝ) + i) * p (i+1)) + x * (1 - mdF p x)

def mdLP (B y : ℕ) (β γ : ℝ) (p : ℕ → ℝ) : Prop :=
  mdDist p ∧ mdCost B y p ≤ β * (min B y : ℕ) ∧
    ∀ x : ℕ, 1 ≤ x → mdCost B x p ≤ γ * (min B x : ℕ)

-- [REPAIR] L348 and L358: Lemma A.1 explicitly says y ≥ B. We prove it over that whole range, a safe generalization of the standing y ≥ 2B−1, by monotonicity of costs. Claims 2–4 retain y ≥ 2B−1.
def claim_1 : Prop :=
  ∀ (B y : ℕ) (β γ : ℝ), 1 ≤ B → B ≤ y → β < γ →
    ∀ p : ℕ → ℝ, mdDist p → mdCost B y p ≤ β * (min B y : ℕ) →
      ∀ x : ℕ, B ≤ x → x ≤ y → mdCost B x p ≤ γ * (min B x : ℕ)

-- Lemma A.2
def claim_2 : Prop :=
  ∀ (B y : ℕ) (β γ : ℝ), 1 ≤ B → 2*B-1 ≤ y → β < γ →
    (∃ p : ℕ → ℝ, mdLP B y β γ p) →
      ∃ p : ℕ → ℝ, mdLP B y β γ p ∧ ∀ i : ℕ, y+1 ≤ i → p i = 0

-- [REPAIR] L354–355, L391–396: redundancy means that dropping these constraints preserves feasibility of the LP. The distribution may change, as in the preceding reduction to bounded support.
def claim_3 : Prop :=
  ∀ (B y : ℕ) (β γ : ℝ), 1 ≤ B → 2*B-1 ≤ y → β < γ →
    ((∃ p : ℕ → ℝ, mdLP B y β γ p) ↔
      ∃ p : ℕ → ℝ, mdDist p ∧ mdCost B y p ≤ β * (min B y : ℕ) ∧
        ∀ x : ℕ, 1 ≤ x → x ≤ B-1 → mdCost B x p ≤ γ * (min B x : ℕ))

-- Lemma A.4, under the standing assumptions in L322 and L348.
def claim_4 : Prop :=
  ∀ (B y : ℕ) (β γ : ℝ), 1 ≤ B → 2*B-1 ≤ y → β < γ →
    (∃ p : ℕ → ℝ, mdLP B y β γ p) →
      ∃ p : ℕ → ℝ, mdLP B y β γ p ∧
        ∀ k : ℕ, 1 < k → k < y → 0 < p k →
          ∀ x : ℕ, 1 ≤ x → x < k → mdCost B x p = γ * (min B x : ℕ)

-- W(x) is the sum of survival probabilities up to (but not including) day x.
noncomputable def mdW (p : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ t ∈ range x, (1 - mdF p t)

theorem mdId (M x : ℕ) (p : ℕ → ℝ) :
    mdCost (M+1) x p = mdW p x + (M : ℝ) * mdF p x := by
  induction x with
  | zero => simp [mdCost, mdW, mdF]
  | succ x ih =>
    unfold mdCost mdW mdF at ih ⊢
    simp only [sum_range_succ, Nat.cast_succ] at ih ⊢
    linarith only [ih]

theorem mdFMono {p : ℕ → ℝ} (hp : mdDist p) : Monotone (mdF p) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [mdF, sum_range_succ]
  exact le_add_of_nonneg_right (hp.1 n)

theorem mdFLe {p : ℕ → ℝ} (hp : mdDist p) (x : ℕ) : mdF p x ≤ 1 := by
  apply ge_of_tendsto hp.2.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop x] with n hn
  exact mdFMono hp hn

theorem mdWMono {p : ℕ → ℝ} (hp : mdDist p) : Monotone (mdW p) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [mdW, mdW, sum_range_succ]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (mdFLe hp n))

theorem mdCostMono {p : ℕ → ℝ} (hp : mdDist p) (M : ℕ) {x y : ℕ} (h : x ≤ y) :
    mdCost (M+1) x p ≤ mdCost (M+1) y p := by
  rw [mdId, mdId]
  exact add_le_add (mdWMono hp h) (mul_le_mul_of_nonneg_left (mdFMono hp h) (by positivity))

theorem prove_claim_1 : claim_1 := by
  rintro (_ | M) y β γ hB hy hβ p hp hc x hBx hxy
  · omega
  rw [min_eq_left hy] at hc
  rw [min_eq_left hBx]
  exact ((mdCostMono hp M hxy).trans hc).trans (by gcongr)

-- A long enough season pays at least the waiting cost of the first k days plus M=B−1.
theorem mdLong {p : ℕ → ℝ} (hp : mdDist p) (M k : ℕ) :
    mdW p k + (M : ℝ) ≤ mdCost (M+1) (k+M) p := by
  have htail : (M : ℝ) * (1 - mdF p (k+M)) ≤
      ∑ i ∈ range M, (1 - mdF p (k+i)) := by
    calc
      _ = ∑ _ ∈ range M, (1 - mdF p (k+M)) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        exact sub_le_sub_left (mdFMono hp (Nat.add_le_add_left (mem_range.mp hi).le k)) 1
  rw [mdId, mdW, mdW, sum_range_add]
  linarith only [htail]

-- Greedy purchase distribution. Buy as early as each cumulative bound permits,
-- and put all remaining mass on day B. The branch with division requires M ≥ 1.
noncomputable def mdG (M : ℕ) (γ : ℝ) : ℕ → ℝ
  | 0 => 0
  | x+1 => if x+1 ≤ M then
      min 1 (((M : ℝ) * mdG M γ x + mdG M γ x + γ - 1) / M)
    else 1

noncomputable def mdBuy (M : ℕ) (γ : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => mdG M γ (i+1) - mdG M γ i

theorem mdGFull {M x : ℕ} (γ : ℝ) (hx : M+1 ≤ x) : mdG M γ x = 1 := by
  cases x with
  | zero => omega
  | succ i =>
    rw [mdG, ite_eq_right (by omega : ¬i+1 ≤ M)]

theorem mdGBounds {γ : ℝ} (hγ : 1 ≤ γ) (M x : ℕ) :
    0 ≤ mdG M γ x ∧ mdG M γ x ≤ 1 := by
  induction x with
  | zero => simp [mdG]
  | succ i ih =>
    rw [mdG]
    split
    · have h := ih.1
      have h' : 0 ≤ (M : ℝ) * mdG M γ i := by positivity
      exact ⟨le_min zero_le_one (div_nonneg (by linarith) (by positivity)), min_le_left _ _⟩
    · exact ⟨zero_le_one, le_rfl⟩

theorem mdGMono {γ : ℝ} (hγ : 1 ≤ γ) (M : ℕ) : Monotone (mdG M γ) := by
  apply monotone_nat_of_le_succ
  intro i
  obtain ⟨h0, h1⟩ := mdGBounds hγ M i
  rw [mdG]
  split
  · have hM : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    exact le_min h1 ((le_div_iff₀ hM).mpr (by linarith))
  · exact h1

theorem mdBuyF (M : ℕ) (γ : ℝ) (x : ℕ) : mdF (mdBuy M γ) x = mdG M γ x := by
  simp only [mdF, mdBuy, sum_range_sub]
  rw [mdG, sub_zero]

theorem mdBuyDist {γ : ℝ} (hγ : 1 ≤ γ) (M : ℕ) : mdDist (mdBuy M γ) := by
  have hn : ∀ i, 0 ≤ mdBuy M γ (i+1) :=
    fun i => sub_nonneg.mpr (mdGMono hγ M (Nat.le_succ i))
  refine ⟨hn, (hasSum_iff_tendsto_nat_of_nonneg hn 1).mpr ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (M+1)] with x hx
  change 1 = mdF (mdBuy M γ) x
  rw [mdBuyF, mdGFull γ hx]

theorem mdNoLate {M i : ℕ} (γ : ℝ) (hi : M+1 < i) : mdBuy M γ i = 0 := by
  cases i with
  | zero => omega
  | succ i =>
    rw [mdBuy, mdGFull γ (by omega : M+1 ≤ i+1), mdGFull γ (by omega : M+1 ≤ i), sub_self]

theorem mdGreedyCost {M x : ℕ} {γ : ℝ} (hγ : 1 ≤ γ) (hx : x ≤ M) :
    mdCost (M+1) x (mdBuy M γ) ≤ γ * x ∧
    (mdG M γ x < 1 → mdCost (M+1) x (mdBuy M γ) = γ * x) := by
  induction x with
  | zero => simp [mdCost, mdF]
  | succ i ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (by omega)
    have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    let u := ((M : ℝ) * mdG M γ i + mdG M γ i + γ - 1) / M
    have he : mdG M γ (i+1) = min 1 u := by rw [mdG, ite_eq_left hx]
    have step : mdCost (M+1) (i+1) (mdBuy M γ) =
        mdCost (M+1) i (mdBuy M γ) + 1 - mdG M γ i +
        (M : ℝ) * mdG M γ (i+1) - M * mdG M γ i := by
      rw [mdId, mdId, mdW, mdW, sum_range_succ, mdBuyF, mdBuyF]
      ring
    constructor
    · have h := (le_div_iff₀ hM).mp (show mdG M γ (i+1) ≤ u by rw [he]; exact min_le_right _ _)
      rw [step, Nat.cast_succ]
      linarith
    · intro h
      have hlt := lt_of_le_of_lt (mdGMono hγ M (Nat.le_succ i)) h
      have hu := (min_lt_iff.mp (he ▸ h : min 1 u < 1)).resolve_left (lt_irrefl _)
      have eq := (eq_div_iff hM.ne').mp (he.trans (min_eq_right hu.le))
      rw [step, ih₂ hlt, Nat.cast_succ]
      linarith

-- Compared with any distribution satisfying the retained inequalities, the greedy
-- distribution has weakly larger cumulative mass and weakly smaller waiting cost.
theorem mdDominates {p : ℕ → ℝ} {M : ℕ} {γ : ℝ} (hγ : 1 ≤ γ) (hp : mdDist p)
    (hr : ∀ x : ℕ, 1 ≤ x → x ≤ M → mdCost (M+1) x p ≤ γ * (min (M+1) x : ℕ)) :
    mdW (mdBuy M γ) (M+1) ≤ mdW p (M+1) := by
  have main (x : ℕ) (hx : x ≤ M) : mdF p x ≤ mdF (mdBuy M γ) x := by
    induction x using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i = 0
      · simp [hi, mdF]
      have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      rw [mdBuyF]
      by_cases hfull : 1 ≤ mdG M γ i
      · exact (mdFLe hp i).trans hfull
      have hw : mdW (mdBuy M γ) i ≤ mdW p i := by
        refine sum_le_sum fun j hj => sub_le_sub_left (ih j (mem_range.mp hj) ?_) 1
        exact (mem_range.mp hj).le.trans hx
      have he := (mdGreedyCost hγ hx).2 (lt_of_not_ge hfull)
      have h := hr i (by omega) hx
      rw [mdId, min_eq_right (by omega : i ≤ M+1)] at h
      rw [mdId, mdBuyF] at he
      exact (mul_le_mul_iff_right₀ hM).mp (by linarith)
  refine sum_le_sum fun i hi => sub_le_sub_left (main i ?_) 1
  exact Nat.le_of_lt_succ (mem_range.mp hi)

theorem mdCostAfter {M x : ℕ} (γ : ℝ) (hx : M+1 ≤ x) :
    mdCost (M+1) x (mdBuy M γ) = mdW (mdBuy M γ) (M+1) + M := by
  have hw : mdW (mdBuy M γ) x = mdW (mdBuy M γ) (M+1) := by
    induction x, hx using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      rw [mdW, sum_range_succ, mdBuyF, mdGFull γ hi, sub_self, add_zero]
      exact ih
  rw [mdId, hw, mdBuyF, mdGFull γ hx, mul_one]

theorem mdReduction {p : ℕ → ℝ} {M y : ℕ} {β γ : ℝ}
    (hy : 2*(M+1)-1 ≤ y) (hβ : β < γ)
    (hp : mdDist p) (hc : mdCost (M+1) y p ≤ β * (min (M+1) y : ℕ))
    (hr : ∀ x : ℕ, 1 ≤ x → x ≤ M → mdCost (M+1) x p ≤ γ * (min (M+1) x : ℕ)) :
    1 ≤ γ ∧ mdLP (M+1) y β γ (mdBuy M γ) := by
  have hy' : M+1 ≤ y := by omega
  rw [min_eq_left hy'] at hc
  have hlong : mdW p (M+1) + (M : ℝ) ≤ β * ((M+1 : ℕ) : ℝ) :=
    ((mdLong hp M (M+1)).trans (mdCostMono hp M (by omega : M+1+M ≤ y))).trans hc
  have hγ : 1 ≤ γ := by
    have h0 := mdWMono hp (by omega : 1 ≤ M+1)
    rw [show mdW p 1 = 1 by simp [mdW, mdF]] at h0
    have hB : 0 < ((M+1 : ℕ) : ℝ) := by positivity
    refine le_trans ((mul_le_mul_iff_left₀ hB).mp ?_) hβ.le
    rw [one_mul]
    push_cast at hlong ⊢
    linarith
  have hcons := (add_le_add_left (mdDominates hγ hp hr) (M:ℝ)).trans hlong
  refine ⟨hγ, mdBuyDist hγ M, ?_, ?_⟩
  · rw [mdCostAfter γ hy', min_eq_left hy']
    exact hcons
  · intro x _
    by_cases hx : x ≤ M
    · rw [min_eq_right (by omega : x ≤ M+1)]
      exact (mdGreedyCost hγ hx).1
    · have hx' : M+1 ≤ x := by omega
      rw [mdCostAfter γ hx', min_eq_left hx']
      exact hcons.trans (by gcongr)

theorem prove_claim_2 : claim_2 := by
  rintro (_ | M) y β γ hB hy hβ ⟨p, hp, hc, hr⟩
  · omega
  have h := mdReduction hy hβ hp hc (fun x hx _ => hr x hx)
  exact ⟨_, h.2, fun i hi => mdNoLate γ (by omega)⟩

theorem prove_claim_3 : claim_3 := by
  rintro (_ | M) y β γ hB hy hβ
  · omega
  constructor
  · rintro ⟨p, hp, hc, hr⟩
    exact ⟨p, hp, hc, fun x hx _ => hr x hx⟩
  · rintro ⟨p, hp, hc, hr⟩
    exact ⟨_, (mdReduction hy hβ hp hc hr).2⟩

theorem prove_claim_4 : claim_4 := by
  rintro (_ | M) y β γ hB hy hβ ⟨p, hp, hc, hr⟩
  · omega
  obtain ⟨hγ, hLP⟩ := mdReduction hy hβ hp hc (fun x hx _ => hr x hx)
  refine ⟨_, hLP, ?_⟩
  intro k hk _ hbuy x _ hx
  cases k with
  | zero => omega
  | succ i =>
    have hi : i ≤ M := by
      by_contra hh
      rw [mdNoLate γ (by omega : M+1 < i+1)] at hbuy
      exact lt_irrefl _ hbuy
    rw [mdBuy] at hbuy
    have hlt : mdG M γ x < 1 :=
      lt_of_le_of_lt (mdGMono hγ M (by omega : x ≤ i))
        ((sub_pos.mp hbuy).trans_le (mdGBounds hγ M (i+1)).2)
    rw [min_eq_right (by omega : x ≤ M+1)]
    exact (mdGreedyCost hγ (by omega : x ≤ M)).2 hlt

end Audit.A11132
