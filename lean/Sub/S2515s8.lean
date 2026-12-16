import Mathlib
import Audit.A2515
import Audit.A2515s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2515s8

private lemma iteratedDeriv_exp_mul_zero (x : ℂ) :
    ∀ k : ℕ, iteratedDeriv k (fun t : ℂ => Complex.exp (x * t)) 0 = x ^ k
  | 0 => by simp
  | k + 1 => by
    rw [iteratedDeriv_succ']
    have hd : deriv (fun t : ℂ => Complex.exp (x * t)) =
        fun t : ℂ => x * Complex.exp (x * t) := by
      ext t
      have h1 : HasDerivAt (fun s : ℂ => x * s) (x * 1) t := (hasDerivAt_id t).const_mul x
      have h2 := ((Complex.hasDerivAt_exp (x * t)).comp t h1).deriv
      change deriv (fun s : ℂ => Complex.exp (x * s)) t = _ at h2
      simpa [mul_comm] using h2
    rw [hd, iteratedDeriv_const_mul_field, iteratedDeriv_exp_mul_zero x k]
    ring

private lemma iteratedDeriv_pow_H_zero (u : ℂ) (hu : u ≠ 1) :
    ∀ N k : ℕ,
      iteratedDeriv k (fun t : ℂ => ((1 - u) / (Complex.exp t - u)) ^ N) 0 =
        (Nat.factorial k : ℂ) * Audit.A2515.rawProduct u N k
  | 0, k => by
    simp only [pow_zero, Audit.A2515.rawProduct]
    cases k with
    | zero => simp
    | succ k => simp [iteratedDeriv_const]
  | N + 1, k => by
    let g : ℂ → ℂ := fun t => (1 - u) / (Complex.exp t - u)
    have hg : ContDiffAt ℂ ⊤ g 0 := by
      refine contDiffAt_const.div (Complex.contDiff_exp.contDiffAt.sub contDiffAt_const) ?_
      simp [sub_eq_zero, Ne.symm hu]
    have hpow_eq : (fun t : ℂ => g t ^ (N + 1)) = fun t => g t * g t ^ N := by
      ext t; rw [pow_succ']
    rw [show (fun t : ℂ => ((1 - u) / (Complex.exp t - u)) ^ (N + 1)) =
        fun t => g t * g t ^ N from hpow_eq]
    rw [iteratedDeriv_fun_mul (hg.of_le le_top) ((hg.pow N).of_le le_top)]
    simp only [Audit.A2515.rawProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : iteratedDeriv i g 0 = Audit.A2515.H u i := rfl
    have h2 := iteratedDeriv_pow_H_zero u hu N (k - i)
    rw [h1, h2]
    have hchoose := congrArg (Nat.cast (R := ℂ)) (Nat.choose_mul_factorial_mul_factorial hi_le)
    push_cast at hchoose
    have hfac : (Nat.factorial i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    field_simp
    linear_combination (Audit.A2515.H u i * Audit.A2515.rawProduct u N (k - i)) * hchoose

private lemma lhs_eq (N n : ℕ) (u x : ℂ) (hu : u ≠ 1) :
    Audit.A2515s8.frobeniusEulerPolyOrder N u x n = Audit.A2515.polyH u x N n := by
  let g : ℂ → ℂ := fun t => (1 - u) / (Complex.exp t - u)
  have hg : ContDiffAt ℂ ⊤ g 0 := by
    refine contDiffAt_const.div (Complex.contDiff_exp.contDiffAt.sub contDiffAt_const) ?_
    simp [sub_eq_zero, Ne.symm hu]
  have hexp : ContDiffAt ℂ ⊤ (fun t : ℂ => Complex.exp (x * t)) 0 :=
    (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  unfold Audit.A2515s8.frobeniusEulerPolyOrder Audit.A2515.polyH
  rw [iteratedDeriv_fun_mul ((hg.pow N).of_le le_top) (hexp.of_le le_top)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [iteratedDeriv_pow_H_zero u hu N i, iteratedDeriv_exp_mul_zero x (n - i)]
  have hchoose := congrArg (Nat.cast (R := ℂ)) (Nat.choose_mul_factorial_mul_factorial hi_le)
  push_cast at hchoose
  have hfac : (Nat.factorial (n - i) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  field_simp
  linear_combination (Audit.A2515.rawProduct u N i * x ^ (n - i)) * hchoose

private lemma multinomial_succ_eq {N l : ℕ} (f : Fin (N + 1) → ℕ)
    (hf : (∑ j : Fin (N + 1), f j) = l) :
    Nat.multinomial Finset.univ f =
      l.choose (f 0) * Nat.multinomial Finset.univ (fun j : Fin N => f j.succ) := by
  have hpos : 0 < (∏ j : Fin N, Nat.factorial (f j.succ)) * Nat.factorial (f 0) := by positivity
  refine Nat.mul_left_cancel hpos ?_
  have hprod : (∏ j : Fin (N + 1), Nat.factorial (f j)) =
      Nat.factorial (f 0) * ∏ j : Fin N, Nat.factorial (f j.succ) :=
    Fin.prod_univ_succ (fun j => Nat.factorial (f j))
  have hsum : f 0 + ∑ j : Fin N, f j.succ = l := by
    rw [← Fin.sum_univ_succ f, hf]
  have hle : f 0 ≤ l := by omega
  have hspec1 := Nat.multinomial_spec Finset.univ f
  have hspec2 := Nat.multinomial_spec Finset.univ (fun j : Fin N => f j.succ)
  rw [hf] at hspec1
  calc
    ((∏ j : Fin N, Nat.factorial (f j.succ)) * Nat.factorial (f 0)) *
        Nat.multinomial Finset.univ f
        = (∏ j : Fin (N + 1), Nat.factorial (f j)) * Nat.multinomial Finset.univ f := by
          rw [hprod]; ring
    _ = Nat.factorial l := hspec1
    _ = l.choose (f 0) * Nat.factorial (f 0) * Nat.factorial (l - f 0) :=
          (Nat.choose_mul_factorial_mul_factorial hle).symm
    _ = l.choose (f 0) * Nat.factorial (f 0) * Nat.factorial (∑ j : Fin N, f j.succ) := by
          congr 2; omega
    _ = l.choose (f 0) * Nat.factorial (f 0) *
          ((∏ j : Fin N, Nat.factorial (f j.succ)) *
            Nat.multinomial Finset.univ (fun j : Fin N => f j.succ)) := by
          rw [hspec2]
    _ = ((∏ j : Fin N, Nat.factorial (f j.succ)) * Nat.factorial (f 0)) *
          (l.choose (f 0) * Nat.multinomial Finset.univ (fun j : Fin N => f j.succ)) := by ring

private lemma multinomial_castSucc_eq {N n : ℕ} (f : Fin (N + 1) → ℕ)
    (hf : (∑ j : Fin (N + 1), f j) = n) :
    Nat.multinomial Finset.univ f =
      n.choose (∑ j : Fin N, f j.castSucc) *
        Nat.multinomial Finset.univ (fun j : Fin N => f j.castSucc) := by
  let l := ∑ j : Fin N, f j.castSucc
  have hpos : 0 < (∏ j : Fin N, Nat.factorial (f j.castSucc)) *
      Nat.factorial (f (Fin.last N)) := by positivity
  refine Nat.mul_left_cancel hpos ?_
  have hprod : (∏ j : Fin (N + 1), Nat.factorial (f j)) =
      (∏ j : Fin N, Nat.factorial (f j.castSucc)) * Nat.factorial (f (Fin.last N)) :=
    Fin.prod_univ_castSucc (fun j => Nat.factorial (f j))
  have hsum : l + f (Fin.last N) = n := by
    rw [← Fin.sum_univ_castSucc f, hf]
  have hle : l ≤ n := by omega
  have hsub : n - l = f (Fin.last N) := by omega
  have hspec1 := Nat.multinomial_spec Finset.univ f
  have hspec2 := Nat.multinomial_spec Finset.univ (fun j : Fin N => f j.castSucc)
  rw [hf] at hspec1
  calc
    ((∏ j : Fin N, Nat.factorial (f j.castSucc)) * Nat.factorial (f (Fin.last N))) *
        Nat.multinomial Finset.univ f
        = (∏ j : Fin (N + 1), Nat.factorial (f j)) * Nat.multinomial Finset.univ f := by
          rw [hprod]
    _ = Nat.factorial n := hspec1
    _ = n.choose l * Nat.factorial l * Nat.factorial (n - l) :=
          (Nat.choose_mul_factorial_mul_factorial hle).symm
    _ = n.choose l * ((∏ j : Fin N, Nat.factorial (f j.castSucc)) *
          Nat.multinomial Finset.univ (fun j : Fin N => f j.castSucc)) *
          Nat.factorial (f (Fin.last N)) := by
          rw [hspec2, hsub]
    _ = ((∏ j : Fin N, Nat.factorial (f j.castSucc)) * Nat.factorial (f (Fin.last N))) *
          (n.choose l * Nat.multinomial Finset.univ (fun j : Fin N => f j.castSucc)) := by ring

private lemma expanded_eq_multinomial (u : ℂ) :
    ∀ N l : ℕ,
      Audit.A2515.expanded u N l =
        ∑ g ∈ (Fintype.piFinset (fun _ : Fin N => Finset.range (l + 1))).filter
          (fun g => (∑ i : Fin N, g i) = l),
          (Nat.multinomial Finset.univ g : ℂ) * ∏ i : Fin N, Audit.A2515.H u (g i)
  | 0, l => by
    simp only [Audit.A2515.expanded]
    have huniv : (Fintype.piFinset (fun _ : Fin 0 => Finset.range (l + 1))) =
        {Fin.elim0} := by
      ext g
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun h i => i.elim0⟩
    rw [huniv]
    by_cases hl : l = 0
    · subst hl
      simp
    · have hempty : Finset.filter (fun g : Fin 0 → ℕ => (∑ i : Fin 0, g i) = l) {Fin.elim0} = ∅ := by
        ext g
        simp [Ne.symm hl]
      rw [hempty, Finset.sum_empty]
      simp [hl]
  | N + 1, l => by
    rw [Audit.A2515.expanded]
    have hih : ∀ i ∈ Finset.range (l + 1),
        (l.choose i : ℂ) * Audit.A2515.H u i * Audit.A2515.expanded u N (l - i) =
        ∑ g ∈ (Fintype.piFinset (fun _ : Fin N => Finset.range (l - i + 1))).filter
          (fun g => (∑ j : Fin N, g j) = l - i),
          (l.choose i : ℂ) * Audit.A2515.H u i *
            ((Nat.multinomial Finset.univ g : ℂ) * ∏ j : Fin N, Audit.A2515.H u (g j)) := by
      intro i _
      rw [expanded_eq_multinomial u N (l - i), Finset.mul_sum]
    rw [Finset.sum_congr rfl hih]
    have hsig :
        (∑ x ∈ (Finset.range (l + 1)).sigma (fun i =>
            (Fintype.piFinset (fun _ : Fin N => Finset.range (l - i + 1))).filter
              (fun g => (∑ j : Fin N, g j) = l - i)),
          (l.choose x.1 : ℂ) * Audit.A2515.H u x.1 *
            ((Nat.multinomial Finset.univ x.2 : ℂ) * ∏ j : Fin N, Audit.A2515.H u (x.2 j))) =
        ∑ i ∈ Finset.range (l + 1),
          ∑ g ∈ (Fintype.piFinset (fun _ : Fin N => Finset.range (l - i + 1))).filter
            (fun g => (∑ j : Fin N, g j) = l - i),
            (l.choose i : ℂ) * Audit.A2515.H u i *
              ((Nat.multinomial Finset.univ g : ℂ) * ∏ j : Fin N, Audit.A2515.H u (g j)) :=
      Finset.sum_sigma _ _ _
    rw [← hsig]
    symm
    refine Finset.sum_nbij'
      (fun f : Fin (N + 1) → ℕ => (⟨f 0, fun j => f j.succ⟩ : Σ _ : ℕ, Fin N → ℕ))
      (fun x : Σ _ : ℕ, Fin N → ℕ => Fin.cons x.1 x.2)
      ?_ ?_ ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_sigma,
        Finset.mem_range] at hf ⊢
      rcases hf with ⟨hf_range, hf_sum⟩
      have h0 : f 0 ≤ l := by
        have := Fin.sum_univ_succ f
        omega
      refine ⟨Nat.lt_succ_of_le h0, fun j => Nat.lt_succ_of_le ?_, ?_⟩
      · have hsum_succ : f 0 + ∑ k : Fin N, f k.succ = l := by
          rw [← Fin.sum_univ_succ f, hf_sum]
        have hle : f j.succ ≤ ∑ k : Fin N, f k.succ :=
          Finset.single_le_sum (f := fun k : Fin N => f k.succ)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      · have := Fin.sum_univ_succ f
        omega
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range] at hx ⊢
      rcases hx with ⟨hx1, hx2, hx_sum⟩
      refine ⟨fun j => Fin.cases (by simp only [Fin.cons_zero]; omega)
        (fun k => Nat.lt_succ_of_le (by
          simp only [Fin.cons_succ]
          have := hx2 k; omega)) j, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    · intro f _
      ext j
      refine Fin.cases rfl (fun _ => rfl) j
    · intro x _
      ext
      · rfl
      · simp
    · intro f hf
      simp only [Finset.mem_filter] at hf
      rw [multinomial_succ_eq f hf.2, Fin.prod_univ_succ]
      push_cast
      ring

private lemma rhs_eq (N n : ℕ) (u x : ℂ) :
    ∑ f ∈ (Fintype.piFinset (fun _ : Fin (N + 1) => Finset.range (n + 1))).filter
      (fun f => (∑ i : Fin (N + 1), f i) = n),
      (Nat.multinomial Finset.univ f : ℂ) *
        (∏ i : Fin N, Audit.A2515s8.frobeniusEulerNum u (f i.castSucc)) *
        x ^ (f (Fin.last N)) =
    ∑ l ∈ Finset.range (n + 1),
      (n.choose l : ℂ) * Audit.A2515.expanded u N l * x ^ (n - l) := by
  have hrhs : ∀ l ∈ Finset.range (n + 1),
      (n.choose l : ℂ) * Audit.A2515.expanded u N l * x ^ (n - l) =
      ∑ g ∈ (Fintype.piFinset (fun _ : Fin N => Finset.range (l + 1))).filter
        (fun g => (∑ i : Fin N, g i) = l),
        (n.choose l : ℂ) * ((Nat.multinomial Finset.univ g : ℂ) *
          ∏ i : Fin N, Audit.A2515.H u (g i)) * x ^ (n - l) := by
    intro l _
    rw [expanded_eq_multinomial u N l, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl hrhs]
  have hsig :
      (∑ y ∈ (Finset.range (n + 1)).sigma (fun l =>
          (Fintype.piFinset (fun _ : Fin N => Finset.range (l + 1))).filter
            (fun g => (∑ i : Fin N, g i) = l)),
        (n.choose y.1 : ℂ) * ((Nat.multinomial Finset.univ y.2 : ℂ) *
          ∏ i : Fin N, Audit.A2515.H u (y.2 i)) * x ^ (n - y.1)) =
      ∑ l ∈ Finset.range (n + 1),
        ∑ g ∈ (Fintype.piFinset (fun _ : Fin N => Finset.range (l + 1))).filter
          (fun g => (∑ i : Fin N, g i) = l),
          (n.choose l : ℂ) * ((Nat.multinomial Finset.univ g : ℂ) *
            ∏ i : Fin N, Audit.A2515.H u (g i)) * x ^ (n - l) :=
    Finset.sum_sigma _ _ _
  rw [← hsig]
  refine Finset.sum_nbij'
    (fun f => ⟨∑ i : Fin N, f i.castSucc, fun i => f i.castSucc⟩)
    (fun y => Fin.snoc y.2 (n - y.1))
    ?_ ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_sigma,
      Finset.mem_range] at hf ⊢
    rcases hf with ⟨_, hf_sum⟩
    have hsum_cast : (∑ i : Fin N, f i.castSucc) + f (Fin.last N) = n := by
      rw [← Fin.sum_univ_castSucc f, hf_sum]
    refine ⟨Nat.lt_succ_of_le (by omega), fun i => Nat.lt_succ_of_le
      (Finset.single_le_sum (f := fun k : Fin N => f k.castSucc)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)), trivial⟩
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range] at hy ⊢
    rcases hy with ⟨hy1, hy2, hy_sum⟩
    refine ⟨fun j => Fin.lastCases (by simp only [Fin.snoc_last]; omega)
      (fun i => Nat.lt_succ_of_le (by
        simp only [Fin.snoc_castSucc]
        have := hy2 i; omega)) j, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    omega
  · intro f hf
    simp only [Finset.mem_filter] at hf
    ext j
    refine Fin.lastCases ?_ (fun i => by simp) j
    have hsum_cast : (∑ i : Fin N, f i.castSucc) + f (Fin.last N) = n := by
      rw [← Fin.sum_univ_castSucc f, hf.2]
    simp only [Fin.snoc_last]
    omega
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_filter] at hy
    ext
    · simp only [Fin.snoc_castSucc]
      exact hy.2.2
    · simp [Fin.snoc_castSucc]
  · intro f hf
    simp only [Finset.mem_filter] at hf
    have hsum_cast : (∑ i : Fin N, f i.castSucc) + f (Fin.last N) = n := by
      rw [← Fin.sum_univ_castSucc f, hf.2]
    have hlast : f (Fin.last N) = n - ∑ i : Fin N, f i.castSucc := by omega
    rw [multinomial_castSucc_eq f hf.2, hlast]
    have hH : ∀ i : Fin N,
        Audit.A2515s8.frobeniusEulerNum u (f i.castSucc) = Audit.A2515.H u (f i.castSucc) :=
      fun _ => rfl
    simp only [hH]
    push_cast
    ring

theorem solution : Audit.A2515.claim_8 ↔ Audit.A2515s8.claim_1 := by
  unfold Audit.A2515.claim_8 Audit.A2515s8.claim_1
  constructor
  · intro h8 N n u x hN hu
    rw [lhs_eq N n u x hu, rhs_eq N n u x]
    exact h8 u hu N hN n x
  · intro h1 u hu N hN n x
    rw [← lhs_eq N n u x hu, ← rhs_eq N n u x]
    exact h1 N n u x hN hu

end Sub.S2515s8
