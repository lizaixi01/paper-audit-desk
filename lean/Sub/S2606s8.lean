import Mathlib
import Audit.A2606
import Audit.A2606s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2606s8

theorem solution : Audit.A2606.claim_8 ↔ Audit.A2606s8.claim_1 := by
  classical
  let uncast : ℝ → ℤ := fun x => if x = 1 then 1 else if x = -1 then -1 else 0
  have huncast_def : ∀ x : ℝ, uncast x = if x = 1 then 1 else if x = -1 then -1 else 0 :=
    fun _ => rfl
  have huncast_mem : ∀ x : ℝ, uncast x = -1 ∨ uncast x = 0 ∨ uncast x = 1 := by
    intro x
    rw [huncast_def]
    by_cases h1 : x = 1
    · rw [if_pos h1]; exact Or.inr (Or.inr rfl)
    · rw [if_neg h1]
      by_cases h2 : x = -1
      · rw [if_pos h2]; exact Or.inl rfl
      · rw [if_neg h2]; exact Or.inr (Or.inl rfl)
  have huncast_cast : ∀ x : ℝ, (x = 1 ∨ x = -1 ∨ x = 0) → ((uncast x : ℤ) : ℝ) = x := by
    intro x hx
    rw [huncast_def]
    rcases hx with rfl | rfl | rfl
    · rw [if_pos rfl, Int.cast_one]
    · rw [if_neg (by linarith : (-1 : ℝ) ≠ 1), if_pos rfl, Int.cast_neg, Int.cast_one]
    · rw [if_neg (zero_ne_one : (0 : ℝ) ≠ 1), if_neg (by linarith : (0 : ℝ) ≠ -1), Int.cast_zero]
  have hcast_mem : ∀ z : ℤ, (z = -1 ∨ z = 0 ∨ z = 1) →
      ((z : ℝ) = 1 ∨ (z : ℝ) = -1 ∨ (z : ℝ) = 0) := by
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact Or.inr (Or.inl (by rw [Int.cast_neg, Int.cast_one]))
    · exact Or.inr (Or.inr Int.cast_zero)
    · exact Or.inl Int.cast_one
  have hcast_inj : ∀ a b : ℤ, (a : ℝ) = (b : ℝ) → a = b := fun _ _ h => Int.cast_injective h
  let toR : {α : Type} → {m : ℕ} → (α ≃ Fin m) → Matrix α α ℤ → Matrix (Fin m) (Fin m) ℝ :=
    fun e M i j => (M (e.symm i) (e.symm j) : ℝ)
  let toZ : {α : Type} → {m : ℕ} → (α ≃ Fin m) → Matrix (Fin m) (Fin m) ℝ → Matrix α α ℤ :=
    fun e A i j => uncast (A (e i) (e j))
  have htoR : ∀ {α : Type} {m : ℕ} (e : α ≃ Fin m) (M : Matrix α α ℤ) (i j : Fin m),
      toR e M i j = (M (e.symm i) (e.symm j) : ℝ) := fun _ _ _ _ => rfl
  have htoZ : ∀ {α : Type} {m : ℕ} (e : α ≃ Fin m) (A : Matrix (Fin m) (Fin m) ℝ) (i j : α),
      toZ e A i j = uncast (A (e i) (e j)) := fun _ _ _ _ => rfl
  have hfwd_mul : ∀ {α : Type} [Fintype α] {m : ℕ} (e : α ≃ Fin m)
      (M₁ M₂ : Matrix α α ℤ) (i j : Fin m),
      (toR e M₁ * (toR e M₂).transpose) i j =
      (((M₁ * M₂.transpose) (e.symm i) (e.symm j) : ℤ) : ℝ) := by
    intro α _ m e M₁ M₂ i j
    calc (toR e M₁ * (toR e M₂).transpose) i j
        = ∑ l : Fin m, (M₁ (e.symm i) (e.symm l) : ℝ) * (M₂ (e.symm j) (e.symm l) : ℝ) := by
            rw [Matrix.mul_apply]
            exact Finset.sum_congr rfl fun l _ => by rw [Matrix.transpose_apply, htoR, htoR]
      _ = ∑ r : α, (M₁ (e.symm i) r : ℝ) * (M₂ (e.symm j) r : ℝ) :=
            Equiv.sum_comp e.symm (fun r => (M₁ (e.symm i) r : ℝ) * (M₂ (e.symm j) r : ℝ))
      _ = (((M₁ * M₂.transpose) (e.symm i) (e.symm j) : ℤ) : ℝ) := by
            rw [Matrix.mul_apply, Int.cast_sum]
            exact Finset.sum_congr rfl fun r _ => by rw [Matrix.transpose_apply, Int.cast_mul]
  have hbwd_mul : ∀ {α : Type} [Fintype α] {m : ℕ} (e : α ≃ Fin m)
      (A₁ A₂ : Matrix (Fin m) (Fin m) ℝ)
      (_ : ∀ x y, A₁ x y = 1 ∨ A₁ x y = -1 ∨ A₁ x y = 0)
      (_ : ∀ x y, A₂ x y = 1 ∨ A₂ x y = -1 ∨ A₂ x y = 0)
      (i j : α),
      (((toZ e A₁ * (toZ e A₂).transpose) i j : ℤ) : ℝ) =
      (A₁ * A₂.transpose) (e i) (e j) := by
    intro α _ m e A₁ A₂ h1 h2 i j
    calc (((toZ e A₁ * (toZ e A₂).transpose) i j : ℤ) : ℝ)
        = ∑ r : α, ((uncast (A₁ (e i) (e r)) : ℤ) : ℝ) * ((uncast (A₂ (e j) (e r)) : ℤ) : ℝ) := by
            rw [Matrix.mul_apply, Int.cast_sum]
            exact Finset.sum_congr rfl fun r _ => by
              rw [Matrix.transpose_apply, htoZ, htoZ, Int.cast_mul]
      _ = ∑ r : α, A₁ (e i) (e r) * A₂ (e j) (e r) :=
            Finset.sum_congr rfl fun r _ => by
              rw [huncast_cast _ (h1 _ _), huncast_cast _ (h2 _ _)]
      _ = ∑ l : Fin m, A₁ (e i) l * A₂ (e j) l :=
            Equiv.sum_comp e (fun l => A₁ (e i) l * A₂ (e j) l)
      _ = (A₁ * A₂.transpose) (e i) (e j) := by
            rw [Matrix.mul_apply]
            exact Finset.sum_congr rfl fun l _ => by rw [Matrix.transpose_apply]
  have hweigh_fwd : ∀ {α : Type} [Fintype α] [DecidableEq α] {m : ℕ} (e : α ≃ Fin m)
      (k : ℕ) (M : Matrix α α ℤ),
      Audit.A2606.weighIs α k M → Audit.A2606s8.IsWeighingMatrix m k (toR e M) := by
    intro α _ _ m e k M hM
    refine ⟨fun i j => hcast_mem _ (hM.1 (e.symm i) (e.symm j)), Matrix.ext fun i j => ?_⟩
    rw [hfwd_mul e M M i j, hM.2, Matrix.smul_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul,
        Int.cast_mul, Int.cast_natCast]
    by_cases hij : i = j
    · rw [if_pos (by rw [hij]), if_pos hij, Int.cast_one]
    · rw [if_neg (fun h => hij (e.symm.injective h)), if_neg hij, Int.cast_zero]
  have hweigh_bwd : ∀ {α : Type} [Fintype α] [DecidableEq α] {m : ℕ} (e : α ≃ Fin m)
      (k : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
      Audit.A2606s8.IsWeighingMatrix m k A → Audit.A2606.weighIs α k (toZ e A) := by
    intro α _ _ m e k A hA
    refine ⟨fun i j => huncast_mem (A (e i) (e j)), Matrix.ext fun i j => hcast_inj _ _ ?_⟩
    rw [hbwd_mul e A A hA.1 hA.1 i j, hA.2, Matrix.smul_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul,
        Int.cast_mul, Int.cast_natCast]
    by_cases hij : i = j
    · rw [if_pos (by rw [hij]), if_pos hij, Int.cast_one]
    · rw [if_neg (fun h => hij (e.injective h)), if_neg hij, Int.cast_zero]
  have hsqrt_sq : ∀ k : ℕ, Real.sqrt ((k * k : ℕ) : ℝ) = (k : ℝ) := fun k => by
    rw [Nat.cast_mul, ← sq, Real.sqrt_sq (Nat.cast_nonneg k)]
  have hsq_eq : ∀ {r k : ℕ}, 0 < k → k * k = r * r → r = k := by
    intro r k hk hr
    by_cases h1 : r < k
    · have hle : r * r ≤ r * k := Nat.mul_le_mul_left r (Nat.le_of_lt h1)
      have hlt : r * k < k * k := Nat.mul_lt_mul_of_pos_right h1 hk
      omega
    · by_cases h2 : k < r
      · have hle : k * k ≤ k * r := Nat.mul_le_mul_left k (Nat.le_of_lt h2)
        have hlt : k * r < r * r := Nat.mul_lt_mul_of_pos_right h2 (by omega)
        omega
      · omega
  constructor
  · intro h n q hn ⟨W, hW⟩ hq hnq
    have hn2 : 2 ≤ n := by omega
    have hk : 0 < n - 1 := by omega
    have hWZ := hweigh_bwd (Equiv.refl (Fin n)) (n - 1) W hW
    obtain ⟨S', hS'card, hS'mut⟩ := h n q (toZ (Equiv.refl (Fin n)) W) hn2 hWZ hq hnq
    let e : Fin q × Fin n ≃ Fin (n * q) := (Equiv.prodComm (Fin q) (Fin n)).trans finProdFinEquiv
    rw [pow_two (n - 1)]
    have hk_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    have hinv : (1 / ((n - 1 : ℕ) : ℝ)) * ((n - 1 : ℕ) : ℝ) = 1 := by
      rw [mul_comm, mul_one_div, div_self hk_ne]
    refine ⟨S'.image (toR e), ?_, ?_, ?_⟩
    · refine (Finset.card_image_of_injOn ?_).trans hS'card
      intro M₁ _ M₂ _ heq
      refine Matrix.ext fun i j => hcast_inj _ _ ?_
      have hij : toR e M₁ (e i) (e j) = toR e M₂ (e i) (e j) := by rw [heq]
      rw [htoR, htoR, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hij
      exact hij
    · intro A hA
      obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hA
      exact hweigh_fwd e ((n - 1) * (n - 1)) M (hS'mut.1 M hM)
    · intro A₁ hA₁ A₂ hA₂ hAne
      obtain ⟨M₁, hM₁, rfl⟩ := Finset.mem_image.mp hA₁
      obtain ⟨M₂, hM₂, rfl⟩ := Finset.mem_image.mp hA₂
      have hMne : M₁ ≠ M₂ := fun heq => hAne (by rw [heq])
      refine ⟨hweigh_fwd e ((n - 1) * (n - 1)) M₁ (hS'mut.1 M₁ hM₁),
              hweigh_fwd e ((n - 1) * (n - 1)) M₂ (hS'mut.1 M₂ hM₂), ?_⟩
      obtain ⟨r, U, hr, hU, hmul⟩ := hS'mut.2 M₁ hM₁ M₂ hM₂ hMne
      rw [hsq_eq hk hr] at hmul
      have hEq : (1 / Real.sqrt (((n - 1) * (n - 1) : ℕ) : ℝ)) •
          (toR e M₁ * (toR e M₂).transpose) = toR e U := by
        refine Matrix.ext fun i j => ?_
        rw [Matrix.smul_apply, smul_eq_mul, hsqrt_sq (n - 1), hfwd_mul e M₁ M₂ i j, hmul,
            Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, htoR,
            ← mul_assoc, hinv, one_mul]
      rw [hEq]
      exact hweigh_fwd e ((n - 1) * (n - 1)) U hU
  · intro h n q W hn hW hq hnq
    have hn1 : 1 < n := by omega
    have hk : 0 < n - 1 := by omega
    have hWR := hweigh_fwd (Equiv.refl (Fin n)) (n - 1) W hW
    obtain ⟨S', hS'card, hS'mem, hS'unb⟩ :=
      h n q hn1 ⟨toR (Equiv.refl (Fin n)) W, hWR⟩ hq hnq
    let e : Fin q × Fin n ≃ Fin (n * q) := (Equiv.prodComm (Fin q) (Fin n)).trans finProdFinEquiv
    rw [pow_two (n - 1)] at hS'mem hS'unb
    have hk_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    have hinv : ((n - 1 : ℕ) : ℝ) * (1 / ((n - 1 : ℕ) : ℝ)) = 1 := by
      rw [mul_one_div, div_self hk_ne]
    refine ⟨S'.image (toZ e), ?_, ?_, ?_⟩
    · refine (Finset.card_image_of_injOn ?_).trans hS'card
      intro A₁ hA₁ A₂ hA₂ heq
      refine Matrix.ext fun i j => ?_
      have hij : toZ e A₁ (e.symm i) (e.symm j) = toZ e A₂ (e.symm i) (e.symm j) := by rw [heq]
      rw [htoZ, htoZ, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hij
      rw [← huncast_cast (A₁ i j) ((hS'mem A₁ hA₁).1 i j), hij,
          huncast_cast (A₂ i j) ((hS'mem A₂ hA₂).1 i j)]
    · intro M hM
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hM
      exact hweigh_bwd e ((n - 1) * (n - 1)) A (hS'mem A hA)
    · intro M₁ hM₁ M₂ hM₂ hMne
      obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hM₁
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hM₂
      have hAne : A₁ ≠ A₂ := fun heq => hMne (by rw [heq])
      have hUR := (hS'unb A₁ hA₁ A₂ hA₂ hAne).2.2
      refine ⟨n - 1,
              toZ e ((1 / Real.sqrt (((n - 1) * (n - 1) : ℕ) : ℝ)) • (A₁ * A₂.transpose)),
              rfl, hweigh_bwd e ((n - 1) * (n - 1)) _ hUR,
              Matrix.ext fun i j => hcast_inj _ _ ?_⟩
      rw [hbwd_mul e A₁ A₂ (hS'mem A₁ hA₁).1 (hS'mem A₂ hA₂).1 i j,
          Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, htoZ,
          huncast_cast _ (hUR.1 (e i) (e j)),
          Matrix.smul_apply, smul_eq_mul, hsqrt_sq (n - 1), ← mul_assoc, hinv, one_mul]

end Sub.S2606s8
