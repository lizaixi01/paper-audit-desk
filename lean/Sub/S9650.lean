import Mathlib
import Audit.A7500

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9650

lemma aux634_chain_antichain (P : Finset (ℝ × ℝ)) (r : (ℝ × ℝ) → (ℝ × ℝ) → Prop)
    (hirr : ∀ p ∈ P, ¬ r p p)
    (htrans : ∀ p ∈ P, ∀ q ∈ P, ∀ s ∈ P, r p q → r q s → r p s)
    (hP : P.Nonempty) :
    ∃ C ⊆ P, Audit.A7500.ChainFor r C ∧
      ∃ A ⊆ P, Audit.A7500.AntichainFor r A ∧ P.card ≤ C.card * A.card := by
  classical
  set pred : ℕ → (ℝ × ℝ) → Prop := fun k p =>
    ∃ C ⊆ P, Audit.A7500.ChainFor r C ∧ p ∈ C ∧
      (∀ q ∈ C, q = p ∨ r q p) ∧ C.card = k with hpred
  set ell : (ℝ × ℝ) → ℕ := fun p => Nat.findGreatest (fun k => pred k p) P.card with hell
  have hpred1 : ∀ p ∈ P, pred 1 p := by
    intro p hp
    refine ⟨{p}, Finset.singleton_subset_iff.mpr hp, ?_, Finset.mem_singleton_self p,
      ?_, Finset.card_singleton p⟩
    · intro x hx y hy hxy
      rw [Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    · intro q hq
      rw [Finset.mem_singleton] at hq
      exact Or.inl hq
  have hcard1 : ∀ p ∈ P, 1 ≤ P.card := fun p hp =>
    Finset.card_pos.mpr ⟨p, hp⟩
  have hell_pos : ∀ p ∈ P, 1 ≤ ell p := by
    intro p hp
    exact Nat.le_findGreatest (P := fun k => pred k p) (hcard1 p hp) (hpred1 p hp)
  have hell_spec : ∀ p ∈ P, pred (ell p) p := by
    intro p hp
    exact Nat.findGreatest_spec (P := fun k => pred k p) (hcard1 p hp) (hpred1 p hp)
  have hell_lt : ∀ q ∈ P, ∀ p ∈ P, r q p → ell q < ell p := by
    intro q hq p hp hrqp
    obtain ⟨C, hCP, hCchain, hqC, hCend, hCcard⟩ := hell_spec q hq
    have hpC : p ∉ C := by
      intro hpC
      rcases hCend p hpC with h | h
      · rw [h] at hrqp
        exact hirr q hq hrqp
      · exact hirr p hp (htrans p hp q hq p hp h hrqp)
    have hC'card : (insert p C).card = ell q + 1 := by
      rw [Finset.card_insert_of_notMem hpC, hCcard]
    have hC'sub : insert p C ⊆ P :=
      Finset.insert_subset hp hCP
    have hC'chain : Audit.A7500.ChainFor r (insert p C) := by
      intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with hxeq | hxC
      · rcases hy with hyeq | hyC
        · exact absurd (hxeq.trans hyeq.symm) hxy
        · right
          rw [hxeq]
          rcases hCend y hyC with h | h
          · rw [h]; exact hrqp
          · exact htrans y (hCP hyC) q hq p hp h hrqp
      · rcases hy with hyeq | hyC
        · left
          rw [hyeq]
          rcases hCend x hxC with h | h
          · rw [h]; exact hrqp
          · exact htrans x (hCP hxC) q hq p hp h hrqp
        · exact hCchain x hxC y hyC hxy
    have hCend2 : ∀ x ∈ insert p C, x = p ∨ r x p := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with hxeq | hxC
      · exact Or.inl hxeq
      · right
        rcases hCend x hxC with h | h
        · rw [h]; exact hrqp
        · exact htrans x (hCP hxC) q hq p hp h hrqp
    have hpred' : pred (ell q + 1) p :=
      ⟨insert p C, hC'sub, hC'chain, Finset.mem_insert_self p C, hCend2,
        hC'card⟩
    have hle : ell q + 1 ≤ P.card := by
      rw [← hC'card]
      exact Finset.card_le_card hC'sub
    have hle2 : ell q + 1 ≤ ell p :=
      Nat.le_findGreatest (P := fun k => pred k p) hle hpred'
    omega
  -- choose p0 maximizing ell, and its chain
  obtain ⟨p0, hp0, hp0max⟩ := Finset.exists_max_image P ell hP
  obtain ⟨C, hCP, hCchain, -, -, hCcard⟩ := hell_spec p0 hp0
  set L := ell p0 with hL
  have hLpos : 1 ≤ L := hell_pos p0 hp0
  -- choose a largest level set
  obtain ⟨k0, hk0, hk0max⟩ := Finset.exists_max_image (Finset.Icc 1 L)
    (fun k => (P.filter (fun p => ell p = k)).card)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hLpos⟩⟩
  refine ⟨C, hCP, hCchain, P.filter (fun p => ell p = k0),
    Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx y hy hxy
    have hxP : x ∈ P := (Finset.mem_filter.mp hx).1
    have hyP : y ∈ P := (Finset.mem_filter.mp hy).1
    have hxe : ell x = k0 := (Finset.mem_filter.mp hx).2
    have hye : ell y = k0 := (Finset.mem_filter.mp hy).2
    constructor
    · intro h
      have := hell_lt x hxP y hyP h
      omega
    · intro h
      have := hell_lt y hyP x hxP h
      omega
  · have hsum : P.card =
        ∑ k ∈ Finset.Icc 1 L, (P.filter (fun p => ell p = k)).card := by
      exact Finset.card_eq_sum_card_fiberwise (f := ell)
        (t := Finset.Icc 1 L)
        (fun p hp => Finset.mem_Icc.mpr ⟨hell_pos p hp, hp0max p hp⟩)
    have h1 : (∑ k ∈ Finset.Icc 1 L, (P.filter (fun p => ell p = k)).card) ≤
        ∑ _k ∈ Finset.Icc 1 L, (P.filter (fun p => ell p = k0)).card := by
      apply Finset.sum_le_sum
      intro k hk
      exact hk0max k hk
    have h2 : (∑ _k ∈ Finset.Icc 1 L,
        (P.filter (fun p => ell p = k0)).card) =
        L * (P.filter (fun p => ell p = k0)).card := by
      rw [Finset.sum_const, Nat.card_Icc]
      simp [nsmul_eq_mul]
    rw [h2] at h1
    rw [hsum, hCcard]
    exact h1

theorem prove_claim_5 : Audit.A7500.claim_5 := by
  refine Filter.eventually_atTop.mpr ⟨2, ?_⟩
  intro n hn k i α P a b r hk hi hik hPcard hα hgen hr hirr htrans
  -- P is nonempty: the lower bound is positive for n ≥ 2
  have hPpos : 0 < P.card := by
    have hexp : (0:ℝ) < (n:ℝ) + 6 * (n:ℝ) ^ ((2:ℝ)/3) * Real.logb 2 (n:ℝ) := by
      have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
      have hlog : 0 < Real.logb 2 (n:ℝ) :=
        Real.logb_pos (by norm_num) (by linarith)
      have hpow : 0 < (n:ℝ) ^ ((2:ℝ)/3) :=
        Real.rpow_pos_of_pos (by linarith) _
      positivity
    have hfloor : 1 ≤ ⌊(2:ℝ) ^ ((n:ℝ) + 6 * (n:ℝ) ^ ((2:ℝ)/3) *
        Real.logb 2 (n:ℝ))⌋₊ := by
      rw [Nat.one_le_floor_iff]
      have h1 : (1:ℝ) ≤ (2:ℝ) ^ ((n:ℝ) + 6 * (n:ℝ) ^ ((2:ℝ)/3) *
          Real.logb 2 (n:ℝ)) := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (le_of_lt hexp)
        simpa using this
      linarith
    have hrhs : (0:ℝ) < (⌊(2:ℝ) ^ ((n:ℝ) + 6 * (n:ℝ) ^ ((2:ℝ)/3) *
        Real.logb 2 (n:ℝ))⌋₊ : ℝ) / (2:ℝ) ^ (40 * k) := by
      apply div_pos
      · exact_mod_cast hfloor
      · positivity
    have : (0:ℝ) < P.card := lt_of_lt_of_le hrhs hPcard
    exact_mod_cast this
  obtain ⟨p, hpP⟩ := Finset.card_pos.mp hPpos
  by_cases hα1 : 1 ≤ α
  · left
    refine ⟨{p}, Finset.singleton_subset_iff.mpr hpP, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    · rw [Finset.card_singleton]
      have hN : (1:ℝ) ≤ P.card := by exact_mod_cast hPpos
      have := Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith : 1 - α ≤ 0)
      simpa using this
  · obtain ⟨C, hCP, hCchain, A, hAP, hAanti, hprod⟩ :=
      aux634_chain_antichain P r hirr htrans ⟨p, hpP⟩
    by_cases hC : (P.card:ℝ) ^ (1 - α) ≤ C.card
    · exact Or.inl ⟨C, hCP, hCchain, hC⟩
    · right
      refine ⟨A, hAP, hAanti, ?_⟩
      by_contra hA
      push_neg at hC hA
      have hNpos : (0:ℝ) < P.card := by exact_mod_cast hPpos
      have hApos : (0:ℝ) < A.card := by
        by_contra h
        push_neg at h
        have hA0 : A.card = 0 := by
          have : A.card ≤ 0 := by exact_mod_cast h
          omega
        rw [hA0, mul_zero] at hprod
        omega
      have hmul : (C.card:ℝ) * A.card <
          (P.card:ℝ) ^ (1 - α) * (P.card:ℝ) ^ α := by
        exact mul_lt_mul hC (le_of_lt hA) hApos
          (le_of_lt (Real.rpow_pos_of_pos hNpos _))
      have hrpow : (P.card:ℝ) ^ (1 - α) * (P.card:ℝ) ^ α = P.card := by
        rw [← Real.rpow_add hNpos]
        simp
      rw [hrpow] at hmul
      have hprod' : (P.card:ℝ) ≤ C.card * A.card := by exact_mod_cast hprod
      linarith

end Sub.S9650
