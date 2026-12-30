import Mathlib
import Audit.A3138
import Audit.A3138s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3138s4

open Audit.A3138 Audit.A3138s4 Finset Filter

private theorem transferAvg (K : ℕ) (f : ℤ → ℝ) :
    finAvg (Finset.Icc 1 K) (fun m => f (m : ℤ)) = avgNat K f := by
  unfold finAvg avgNat
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  congr 1
  refine sum_bij (fun m _ => (m : ℤ)) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_Icc] at hm ⊢
    omega
  · intro a _ b _ h
    exact_mod_cast h
  · intro z hz
    simp only [mem_Icc] at hz
    exact ⟨z.toNat, mem_Icc.mpr (by omega), by omega⟩
  · intros
    rfl

private noncomputable def corr (M H : ℕ) (x : ℤ → ℝ) : ℝ :=
  avgNat H (fun h => avgNat H (fun j => avgNat M (fun m => x (m+h) * x (m+j))))

private theorem corrPos (M H : ℕ) (x : ℤ → ℝ) : 0 ≤ corr M H x := by
  unfold corr avgNat
  simp only [← Finset.sum_div]
  refine div_nonneg (div_nonneg (div_nonneg ?_ (by positivity)) (by positivity)) (by positivity)
  have h (i : ℤ) :
      ∑ j ∈ Icc (1:ℤ) H, ∑ m ∈ Icc (1:ℤ) M, x (m+i) * x (m+j) =
      ∑ m ∈ Icc (1:ℤ) M, ∑ j ∈ Icc (1:ℤ) H, x (m+i) * x (m+j) := sum_comm
  simp_rw [h]
  rw [sum_comm]
  refine sum_nonneg fun m _ => ?_
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_self_nonneg _

private theorem spread (a b : ℝ) (h : b < a) :
    ∃ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ,
      b < a₆ ∧ a₆ < a₅ ∧ a₅ < a₄ ∧ a₄ < a₃ ∧ a₃ < a₂ ∧ a₂ < a₁ ∧ a₁ < a := by
  obtain ⟨a₁,h₁,t₁⟩ := exists_between h
  obtain ⟨a₂,h₂,t₂⟩ := exists_between h₁
  obtain ⟨a₃,h₃,t₃⟩ := exists_between h₂
  obtain ⟨a₄,h₄,t₄⟩ := exists_between h₃
  obtain ⟨a₅,h₅,t₅⟩ := exists_between h₄
  obtain ⟨a₆,h₆,t₆⟩ := exists_between h₅
  exact ⟨a₁,a₂,a₃,a₄,a₅,a₆,h₆,t₆,t₅,t₄,t₃,t₂,t₁⟩

private theorem cutoff (x : ℕ → ℤ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ m : ℤ, |x N m| ≤ C * (N:ℝ)^ε) :
    ∃ y : ℕ → ℤ → ℝ, y =ᶠ[atTop] x ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
        ∀ m : ℤ, |y N m| ≤ C * (N:ℝ)^ε := by
  obtain ⟨A,hA,ht⟩ := h 1 one_pos
  obtain ⟨k,hk⟩ := eventually_atTop.1 ht
  refine ⟨fun N => if k ≤ N then x N else 0, ?_, ?_⟩
  · exact (eventually_ge_atTop k).mono fun N hn => if_pos hn
  · intro ε he
    obtain ⟨C,hC,hu⟩ := h ε he
    obtain ⟨l,hl⟩ := eventually_atTop.1 hu
    refine ⟨C + A * (l : ℝ), by positivity, ?_⟩
    intro N hn m
    have hp : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hn) he.le
    by_cases hkN : k ≤ N
    · simp only [if_pos hkN]
      by_cases hlN : l ≤ N
      · exact le_trans (hl N hlN m) (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity)) (by positivity))
      · have t := hk N hkN m
        rw [Real.rpow_one] at t
        exact t.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast le_of_lt (not_le.mp hlN) :
          (N:ℝ) ≤ l) hA.le).trans ((le_add_of_nonneg_left hC.le).trans
          (le_mul_of_one_le_right (by positivity) hp)))
    · simp only [if_neg hkN, Pi.zero_apply, abs_zero]
      positivity

private theorem allErrors (u v z : ℕ → ℝ)
    (hd : Tendsto (fun N => u N - v N) atTop (nhds 0))
    (hb : ∃ C : ℝ, 0 < C ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (nhds 0) ∧
      ∀ᶠ N in atTop, |u N|^2 ≤ C * z N + e N) :
    (∃ e : ℕ → ℝ, Tendsto e atTop (nhds 0) ∧
      ∀ N, 1 ≤ N → u N = v N + e N) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (nhds 0) ∧
      ∀ N, 1 ≤ N → |u N|^2 ≤ C * z N + |e N|) := by
  refine ⟨⟨_,hd,fun N _ => by ring⟩,?_⟩
  obtain ⟨C,hC,e,he,h⟩ := hb
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  let r := fun N => if k ≤ N then e N else |u N|^2 - C * z N
  have hr : e =ᶠ[atTop] r := (eventually_ge_atTop k).mono fun _ hN => (if_pos hN).symm
  refine ⟨C,hC.le,r,he.congr' hr,?_⟩
  intro N _
  refine le_trans ?_ (add_le_add_right (le_abs_self (r N)) _)
  by_cases hn : k ≤ N
  · simpa only [r, if_pos hn] using hk N hn
  · simp only [r, if_neg hn]
    exact le_of_eq (by ring)

private theorem forward (h : Audit.A3138.claim_4) : Audit.A3138s4.claim_1 := by
  intro a i j k l p q b hs M H hM hH x hx
  obtain ⟨hb,hq,hp,hl,hk,hj,hi,ha,hu⟩ := hs
  have hba : b < a := by linarith
  have hh := h a b hb hba hu x (by
    intro ε he
    obtain ⟨C,hC,ht⟩ := hx ε he
    exact ⟨C,hC,(eventually_ge_atTop 1).mono ht⟩)
  rw [show M = (fun N : ℕ => Nat.floor ((N:ℝ)^a)) from funext hM,
      show H = (fun N : ℕ => Nat.floor ((N:ℝ)^b)) from funext hH]
  simp only [← transferAvg]
  exact allErrors _ _ _ hh.1 hh.2

private theorem backward (h : Audit.A3138s4.claim_1) : Audit.A3138.claim_4 := by
  intro a b hb hba hu x hx
  obtain ⟨i,j,k,l,p,q,ht⟩ := spread a b hba
  obtain ⟨y,hxy,hy⟩ := cutoff x hx
  let M := fun N : ℕ => Nat.floor ((N:ℝ)^a)
  let H := fun N : ℕ => Nat.floor ((N:ℝ)^b)
  obtain ⟨⟨e,he,havg⟩,C,hC,r,hr,hcorr⟩ :=
    h a i j k l p q b ⟨hb,ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1,ht.2.2.2.2.1,
      ht.2.2.2.2.2.1,ht.2.2.2.2.2.2,hu⟩ M H (fun _ => rfl) (fun _ => rfl) y hy
  constructor
  · refine he.congr' ?_
    filter_upwards [eventually_ge_atTop 1,hxy] with N hn hyx
    have t := havg N hn
    rw [hyx] at t
    simp only [← transferAvg] at t
    exact (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact t.symm))
  · refine ⟨C+1, by positivity, (fun N => |r N|), by simpa using hr.abs, ?_⟩
    filter_upwards [eventually_ge_atTop 1,hxy] with N hn hyx
    have t := hcorr N hn
    rw [hyx] at t
    have hp := corrPos (M N) (H N) (x N)
    unfold corr at hp
    simp only [← transferAvg] at hp t
    exact le_trans t (add_le_add_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) hp) _)

theorem solution : Audit.A3138.claim_4 ↔ Audit.A3138s4.claim_1 := ⟨forward,backward⟩

end Sub.S3138s4
