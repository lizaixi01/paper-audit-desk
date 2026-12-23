import Mathlib
import Audit.A2694

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9479

open Audit.A2694

theorem auxAssign (s m : ℕ) : ∀ (xs : List ℕ), (∀ x ∈ xs, x < s) →
    ∀ (i : ℕ) (σ : ℕ → ℕ), Set.InjOn σ (Set.Iio s) →
    (∀ x < s, σ x < s) → (∀ x < m, σ x = x) →
    ∃ τ, Set.InjOn τ (Set.Iio s) ∧ (∀ x < s, τ x < s) ∧
      (∀ x < m, τ x = x) ∧ (∀ y < s, σ y < m + i → τ y = σ y) ∧
      ∀ j (hj : j < xs.length), τ (xs[j]) ≤ m + i + j := by
  intro xs
  induction xs with
  | nil =>
    intro _ i σ hinj hrange hfix
    exact ⟨σ, hinj, hrange, hfix, fun y _ _ => rfl, fun j hj => by simp only [List.length_nil] at hj; omega⟩
  | cons x rest ih =>
    intro hxs i σ hinj hrange hfix
    have hx : x < s := hxs x List.mem_cons_self
    have hrest : ∀ y ∈ rest, y < s := fun y hy => hxs y (List.mem_cons_of_mem x hy)
    by_cases hle : σ x ≤ m + i
    · obtain ⟨τ, hinjτ, hrangeτ, hfixτ, hpres, hb⟩ := ih hrest (i + 1) σ hinj hrange hfix
      refine ⟨τ, hinjτ, hrangeτ, hfixτ, ?_, ?_⟩
      · intro y hy hσy
        exact hpres y hy (by omega)
      · intro j hj
        cases j with
        | zero =>
          simp only [List.length_cons, List.getElem_cons_zero] at hj ⊢
          rw [hpres x hx (by omega)]
          omega
        | succ j =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
          have h := hb j hj
          simp only [List.getElem_cons_succ]
          omega
    · have hσx : σ x < s := hrange x hx
      have hb_lt : m + i < s := by omega
      have hinj1 : Set.InjOn (Equiv.swap (σ x) (m + i) ∘ σ) (Set.Iio s) := by
        intro y hy z hz h
        apply hinj hy hz
        exact (Equiv.swap (σ x) (m + i)).injective h
      have hrange1 : ∀ y < s, (Equiv.swap (σ x) (m + i) ∘ σ) y < s := by
        intro y hy
        have h1 := hrange y hy
        simp only [Function.comp_apply, Equiv.swap_apply_def]
        split_ifs <;> omega
      have hfix1 : ∀ y < m, (Equiv.swap (σ x) (m + i) ∘ σ) y = y := by
        intro y hy
        have h1 : σ y = y := hfix y hy
        have h2 : y ≠ σ x := by omega
        have h3 : y ≠ m + i := by omega
        simp only [Function.comp_apply, Equiv.swap_apply_def, h1, h2, h3, if_false]
      obtain ⟨τ, hinjτ, hrangeτ, hfixτ, hpres, hb⟩ :=
        ih hrest (i + 1) (Equiv.swap (σ x) (m + i) ∘ σ) hinj1 hrange1 hfix1
      have hswap_head : (Equiv.swap (σ x) (m + i) ∘ σ) x = m + i := by
        simp only [Function.comp_apply, Equiv.swap_apply_left]
      have hswap_pres : ∀ y < s, σ y < m + i →
          (Equiv.swap (σ x) (m + i) ∘ σ) y = σ y := by
        intro y hy hσy
        have h2 : σ y ≠ σ x := by omega
        have h3 : σ y ≠ m + i := by omega
        simp only [Function.comp_apply, Equiv.swap_apply_def, h2, h3, if_false]
      refine ⟨τ, hinjτ, hrangeτ, hfixτ, ?_, ?_⟩
      · intro y hy hσy
        have h1 : τ y = (Equiv.swap (σ x) (m + i) ∘ σ) y := by
          apply hpres y hy
          rw [hswap_pres y hy hσy]
          omega
        rw [h1, hswap_pres y hy hσy]
      · intro j hj
        cases j with
        | zero =>
          simp only [List.length_cons, List.getElem_cons_zero] at hj ⊢
          have h1 : τ x = (Equiv.swap (σ x) (m + i) ∘ σ) x :=
            hpres x hx (by rw [hswap_head]; omega)
          rw [h1, hswap_head]
          omega
        | succ j =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
          have h := hb j hj
          simp only [List.getElem_cons_succ]
          omega

theorem auxColIndexed {s : ℕ} (hs : 0 < s) {v : Candidate} (hv : indexed s v)
    (σ : Fin 7 → ℕ → ℕ) (hinj : ∀ j, Set.InjOn (σ j) (Set.Iio s))
    (hrange : ∀ j x, x < s → σ j x < s) :
    indexed s (fun i j => s * ((i.val / 2 ^ j.val) % 2) + σ j (v i j % s)) := by
  have hrep : ∀ i j, v i j = s * ((i.val / 2 ^ j.val) % 2) + v i j % s ∧
      v i j % s < s ∧ (i.val / 2 ^ j.val) % 2 < 2 := by
    intro i j
    obtain ⟨k, hk, e⟩ := hv.1 i j
    have hmod : v i j % s = k := by
      rw [e, show s * ((i.val / 2 ^ j.val) % 2) + k =
        k + ((i.val / 2 ^ j.val) % 2) * s by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    refine ⟨by rw [hmod]; exact e, by rw [hmod]; exact hk, Nat.mod_lt _ (by decide)⟩
  constructor
  · intro i j
    exact ⟨σ j (v i j % s), hrange j _ (hrep i j).2.1, rfl⟩
  · intro i l hil
    obtain ⟨⟨j, hj⟩, p, q, hpq, hp, hq⟩ := hv.2 i l hil
    have hopp : ∀ a b : Fin 128, ∀ c : Fin 7, opposed s (v a c) (v b c) →
        opposed s (s * ((a.val / 2 ^ c.val) % 2) + σ c (v a c % s))
          (s * ((b.val / 2 ^ c.val) % 2) + σ c (v b c % s)) := by
      intro a b c h
      obtain ⟨hra, hka, hba⟩ := hrep a c
      obtain ⟨hrb, hkb, hbb⟩ := hrep b c
      have hσa := hrange c _ hka
      have hσb := hrange c _ hkb
      have hba2 : (a.val / 2 ^ c.val) % 2 = 0 ∨ (a.val / 2 ^ c.val) % 2 = 1 := by omega
      have hbb2 : (b.val / 2 ^ c.val) % 2 = 0 ∨ (b.val / 2 ^ c.val) % 2 = 1 := by omega
      rcases h with h | h <;> rw [hra, hrb] at h <;>
        rcases hba2 with ha | ha <;> rcases hbb2 with hb | hb <;>
        rw [ha, hb] at h ⊢ <;>
        simp only [mul_zero, mul_one, zero_add] at h ⊢
      · omega
      · left
        have hkk : v a c % s = v b c % s := by omega
        rw [hkk]
        omega
      · omega
      · omega
      · omega
      · omega
      · right
        have hkk : v a c % s = v b c % s := by omega
        rw [hkk]
        omega
      · omega
    have hne : ∀ a b : Fin 128, ∀ c : Fin 7, v a c ≠ v b c →
        s * ((a.val / 2 ^ c.val) % 2) + σ c (v a c % s) ≠
          s * ((b.val / 2 ^ c.val) % 2) + σ c (v b c % s) := by
      intro a b c hne hEq
      obtain ⟨hra, hka, hba⟩ := hrep a c
      obtain ⟨hrb, hkb, hbb⟩ := hrep b c
      have hσa := hrange c _ hka
      have hσb := hrange c _ hkb
      have hba2 : (a.val / 2 ^ c.val) % 2 = 0 ∨ (a.val / 2 ^ c.val) % 2 = 1 := by omega
      have hbb2 : (b.val / 2 ^ c.val) % 2 = 0 ∨ (b.val / 2 ^ c.val) % 2 = 1 := by omega
      rcases hba2 with ha | ha <;> rcases hbb2 with hb | hb <;>
        rw [ha] at hEq hra <;> rw [hb] at hEq hrb <;>
        simp only [mul_zero, mul_one, zero_add] at hEq hra hrb
      · exact hne (by rw [hra, hrb, hinj c hka hkb hEq])
      · omega
      · omega
      · have hkk : σ c (v a c % s) = σ c (v b c % s) := by omega
        exact hne (by rw [hra, hrb, hinj c hka hkb hkk])
    exact ⟨⟨j, hopp i l j hj⟩, p, q, hpq, hne i l p hp, hne i l q hq⟩

theorem auxPermIndexed {s : ℕ} {v : Candidate} (hv : indexed s v)
    (π : Equiv.Perm (Fin 7)) (idx : Fin 128 → Fin 128)
    (hinj : Function.Injective idx)
    (hbit : ∀ i j, ((idx i).val / 2 ^ (π j).val) % 2 = (i.val / 2 ^ j.val) % 2) :
    indexed s (fun i j => v (idx i) (π j)) := by
  constructor
  · intro i j
    obtain ⟨k, hk, e⟩ := hv.1 (idx i) (π j)
    refine ⟨k, hk, ?_⟩
    show v (idx i) (π j) = s * ((i.val / 2 ^ j.val) % 2) + k
    rw [e, hbit i j]
  · intro i l hil
    obtain ⟨⟨j, hj⟩, p, q, hpq, hp, hq⟩ :=
      hv.2 (idx i) (idx l) (fun h => hil (hinj h))
    refine ⟨⟨π.symm j, ?_⟩, π.symm p, π.symm q, ?_, ?_, ?_⟩
    · simpa using hj
    · intro h
      apply hpq
      have := congrArg π h
      simpa using this
    · simpa using hp
    · simpa using hq

def auxSwap46 (n : ℕ) : ℕ :=
  n % 16 + ((n / 64) % 2) * 16 + ((n / 32) % 2) * 32 + ((n / 16) % 2) * 64

def auxSwapIdx (i : Fin 128) : Fin 128 :=
  ⟨auxSwap46 i.val, by
    have hi := i.isLt
    unfold auxSwap46
    omega⟩

theorem auxSwapIdx_inj : Function.Injective auxSwapIdx := by
  have h2 : ∀ n : Fin 128, auxSwap46 (auxSwap46 n.val) = n.val := by decide
  intro a b h
  apply Fin.ext
  have h3 : auxSwap46 a.val = auxSwap46 b.val := congrArg Fin.val h
  have h4 := congrArg auxSwap46 h3
  rw [h2 a, h2 b] at h4
  exact h4

theorem auxSwapIdx_bit : ∀ i j,
    ((auxSwapIdx i).val / 2 ^ (Equiv.swap (4 : Fin 7) 6 j).val) % 2 =
      (i.val / 2 ^ j.val) % 2 := by
  decide

theorem auxValLt {s : ℕ} {v : Candidate} (hv : indexed s v) (i : Fin 128) (j : Fin 7)
    (hbit : (i.val / 2 ^ j.val) % 2 = 0) : v i j < s := by
  obtain ⟨k, hk, e⟩ := hv.1 i j
  rw [e, hbit]
  simp only [mul_zero, zero_add]
  exact hk

def auxSigma (τ2 τ3 τ4 τ5 τ6 : ℕ → ℕ) : Fin 7 → ℕ → ℕ :=
  ![id, id, τ2, τ3, τ4, τ5, τ6]

set_option maxHeartbeats 10000000 in
theorem auxMainTail {s : ℕ} (hs : 3 ≤ s) {v w : Candidate} {σ : Fin 7 → ℕ → ℕ}
    {τ2 τ3 τ4 τ5 τ6 : ℕ → ℕ}
    (hi : initial s v) (hf : forced s v) (h196 : v 19 6 = 1)
    (hw0 : ∀ {i : Fin 128} {j : Fin 7} {c : ℕ},
      (i.val / 2 ^ j.val) % 2 = 0 → v i j = c → c < s → w i j = σ j c)
    (hw1 : ∀ {i : Fin 128} {j : Fin 7} {c : ℕ},
      (i.val / 2 ^ j.val) % 2 = 1 → v i j = s + c → c < s → w i j = s + σ j c)
    (hσ2 : σ 2 = τ2) (hσ3 : σ 3 = τ3) (hσ5 : σ 5 = τ5) (hσ6 : σ 6 = τ6)
    (hσfix0 : ∀ j, σ j 0 = 0) (hσ11 : σ 1 1 = 1)
    (hσ41 : σ 4 1 = 1) (hσ51 : σ 5 1 = 1) (hσ61 : σ 6 1 = 1)
    (hrange2 : ∀ x < s, τ2 x < s) (hrange3 : ∀ x < s, τ3 x < s)
    (hlt32 : v 3 2 < s) (hlt33 : v 3 3 < s)
    (hlt192 : v 19 2 < s) (hlt352 : v 35 2 < s) (hlt672 : v 67 2 < s)
    (hlt193 : v 19 3 < s) (hlt353 : v 35 3 < s) (hlt673 : v 67 3 < s)
    (hlt354 : v 35 4 < s) (hlt674 : v 67 4 < s)
    (hlt195 : v 19 5 < s) (hlt675 : v 67 5 < s) (hlt356 : v 35 6 < s)
    (hb32 : τ2 (v 3 2) ≤ 1) (hb192 : τ2 (v 19 2) ≤ 2)
    (hb352 : τ2 (v 35 2) ≤ 3) (hb672 : τ2 (v 67 2) ≤ 4)
    (hb33 : τ3 (v 3 3) ≤ 1) (hb193 : τ3 (v 19 3) ≤ 2)
    (hb353 : τ3 (v 35 3) ≤ 3) (hb673 : τ3 (v 67 3) ≤ 4)
    (hb354 : τ4 (v 35 4) ≤ 2) (hb674 : τ4 (v 67 4) ≤ 3)
    (hb195 : τ5 (v 19 5) ≤ 2) (hb675 : τ5 (v 67 5) ≤ 3)
    (hb356 : τ6 (v 35 6) ≤ 2)
    (hσ4 : σ 4 = τ4) :
    initial s w ∧ forced s w ∧ bound4 w := by
  obtain ⟨h0, h1, a, b, ha, hb, h3⟩ := hi
  obtain ⟨hf190, hf191, hf194, hf350, hf351, hf355, hf670, hf671, hf676⟩ := hf
  have e0 : ∀ j, v 0 j = 0 := by
    intro j
    have h := congrFun h0 j
    fin_cases j <;> exact congrFun h0 _
  have e10 : v 1 0 = s := congrFun h1 0
  have e11 : v 1 1 = 1 := congrFun h1 1
  have e12 : v 1 2 = 0 := congrFun h1 2
  have e13 : v 1 3 = 0 := congrFun h1 3
  have e14 : v 1 4 = 0 := congrFun h1 4
  have e15 : v 1 5 = 0 := congrFun h1 5
  have e16 : v 1 6 = 0 := congrFun h1 6
  have e30 : v 3 0 = s := congrFun h3 0
  have e31 : v 3 1 = s + 1 := congrFun h3 1
  have e34 : v 3 4 = 1 := congrFun h3 4
  have e35 : v 3 5 = 1 := congrFun h3 5
  have e36 : v 3 6 = 1 := congrFun h3 6
  have h0s : 0 < s := by omega
  have h1s : 1 < s := by omega
  have hw32 : w 3 2 = τ2 (v 3 2) :=
    (hw0 (i := 3) (j := 2) (c := v 3 2) rfl rfl hlt32).trans (by rw [hσ2])
  have hw33 : w 3 3 = τ3 (v 3 3) :=
    (hw0 (i := 3) (j := 3) (c := v 3 3) rfl rfl hlt33).trans (by rw [hσ3])
  have hw0j : ∀ j, w 0 j = 0 := fun j =>
    (hw0 (i := 0) (j := j) (c := 0) (by change (0 : ℕ) / 2 ^ j.val % 2 = 0; rw [Nat.zero_div]) (e0 j) h0s).trans (hσfix0 j)
  have hw10 : w 1 0 = s :=
    ((hw1 (i := 1) (j := 0) (c := 0) rfl (by rw [e10, add_zero]) h0s).trans
      (congrArg (s + ·) (hσfix0 0))).trans (add_zero s)
  have hw11 : w 1 1 = 1 := (hw0 (i := 1) (j := 1) (c := 1) rfl e11 h1s).trans hσ11
  have hw12 : w 1 2 = 0 := (hw0 (i := 1) (j := 2) (c := 0) rfl e12 h0s).trans (hσfix0 2)
  have hw13 : w 1 3 = 0 := (hw0 (i := 1) (j := 3) (c := 0) rfl e13 h0s).trans (hσfix0 3)
  have hw14 : w 1 4 = 0 := (hw0 (i := 1) (j := 4) (c := 0) rfl e14 h0s).trans (hσfix0 4)
  have hw15 : w 1 5 = 0 := (hw0 (i := 1) (j := 5) (c := 0) rfl e15 h0s).trans (hσfix0 5)
  have hw16 : w 1 6 = 0 := (hw0 (i := 1) (j := 6) (c := 0) rfl e16 h0s).trans (hσfix0 6)
  have hw30 : w 3 0 = s :=
    ((hw1 (i := 3) (j := 0) (c := 0) rfl (by rw [e30, add_zero]) h0s).trans
      (congrArg (s + ·) (hσfix0 0))).trans (add_zero s)
  have hw31 : w 3 1 = s + 1 := (hw1 (i := 3) (j := 1) (c := 1) rfl e31 h1s).trans
    (congrArg (s + ·) hσ11)
  have hw34 : w 3 4 = 1 := (hw0 (i := 3) (j := 4) (c := 1) rfl e34 h1s).trans hσ41
  have hw35 : w 3 5 = 1 := (hw0 (i := 3) (j := 5) (c := 1) rfl e35 h1s).trans hσ51
  have hw36 : w 3 6 = 1 := (hw0 (i := 3) (j := 6) (c := 1) rfl e36 h1s).trans hσ61
  refine ⟨⟨?_, ?_, w 3 2, w 3 3,
    hw32.symm ▸ hrange2 _ hlt32,
    hw33.symm ▸ hrange3 _ hlt33, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · funext j
    rw [hw0j j]
    fin_cases j <;> rfl
  · funext j
    fin_cases j
    · exact hw10
    · exact hw11
    · exact hw12
    · exact hw13
    · exact hw14
    · exact hw15
    · exact hw16
  · funext j
    fin_cases j
    · exact hw30
    · exact hw31
    · rfl
    · rfl
    · exact hw34
    · exact hw35
    · exact hw36
  · exact ((hw1 (i := 19) (j := 0) (c := 0) rfl (by rw [hf190, add_zero]) h0s).trans
      (congrArg (s + ·) (hσfix0 0))).trans (add_zero s)
  · exact (hw1 (i := 19) (j := 1) (c := 1) rfl hf191 h1s).trans (congrArg (s + ·) hσ11)
  · exact (hw1 (i := 19) (j := 4) (c := 1) rfl hf194 h1s).trans (congrArg (s + ·) hσ41)
  · exact ((hw1 (i := 35) (j := 0) (c := 0) rfl (by rw [hf350, add_zero]) h0s).trans
      (congrArg (s + ·) (hσfix0 0))).trans (add_zero s)
  · exact (hw1 (i := 35) (j := 1) (c := 1) rfl hf351 h1s).trans (congrArg (s + ·) hσ11)
  · exact (hw1 (i := 35) (j := 5) (c := 1) rfl hf355 h1s).trans (congrArg (s + ·) hσ51)
  · exact ((hw1 (i := 67) (j := 0) (c := 0) rfl (by rw [hf670, add_zero]) h0s).trans
      (congrArg (s + ·) (hσfix0 0))).trans (add_zero s)
  · exact (hw1 (i := 67) (j := 1) (c := 1) rfl hf671 h1s).trans (congrArg (s + ·) hσ11)
  · exact (hw1 (i := 67) (j := 6) (c := 1) rfl hf676 h1s).trans (congrArg (s + ·) hσ61)
  · exact hw32.symm ▸ Nat.lt_of_le_of_lt hb32 (by decide)
  · exact hw33.symm ▸ Nat.lt_of_le_of_lt hb33 (by decide)
  · exact ((hw0 (i := 19) (j := 2) (c := v 19 2) rfl rfl hlt192).trans (by rw [hσ2])).symm ▸
      Nat.lt_of_le_of_lt hb192 (by decide)
  · exact ((hw0 (i := 19) (j := 3) (c := v 19 3) rfl rfl hlt193).trans (by rw [hσ3])).symm ▸
      Nat.lt_of_le_of_lt hb193 (by decide)
  · exact ((hw0 (i := 19) (j := 5) (c := v 19 5) rfl rfl hlt195).trans (by rw [hσ5])).symm ▸
      Nat.lt_of_le_of_lt hb195 (by decide)
  · exact (hw0 (i := 19) (j := 6) (c := 1) rfl h196 h1s).trans hσ61
  · exact ((hw0 (i := 35) (j := 2) (c := v 35 2) rfl rfl hlt352).trans (by rw [hσ2])).symm ▸
      Nat.lt_of_le_of_lt hb352 (by decide)
  · exact ((hw0 (i := 35) (j := 3) (c := v 35 3) rfl rfl hlt353).trans (by rw [hσ3])).symm ▸
      Nat.lt_of_le_of_lt hb353 (by decide)
  · exact ((hw0 (i := 35) (j := 4) (c := v 35 4) rfl rfl hlt354).trans (by rw [hσ4])).symm ▸
      Nat.lt_of_le_of_lt hb354 (by decide)
  · exact ((hw0 (i := 35) (j := 6) (c := v 35 6) rfl rfl hlt356).trans (by rw [hσ6])).symm ▸
      Nat.lt_of_le_of_lt hb356 (by decide)
  · exact ((hw0 (i := 67) (j := 2) (c := v 67 2) rfl rfl hlt672).trans (by rw [hσ2])).symm ▸
      Nat.lt_of_le_of_lt hb672 (by decide)
  · exact ((hw0 (i := 67) (j := 3) (c := v 67 3) rfl rfl hlt673).trans (by rw [hσ3])).symm ▸
      Nat.lt_of_le_of_lt hb673 (by decide)
  · exact ((hw0 (i := 67) (j := 4) (c := v 67 4) rfl rfl hlt674).trans (by rw [hσ4])).symm ▸
      Nat.lt_of_le_of_lt hb674 (by decide)
  · exact ((hw0 (i := 67) (j := 5) (c := v 67 5) rfl rfl hlt675).trans (by rw [hσ5])).symm ▸
      Nat.lt_of_le_of_lt hb675 (by decide)

set_option maxHeartbeats 10000000 in
theorem auxMain48 {s : ℕ} (hs : 3 ≤ s) {v : Candidate} (hv : indexed s v)
    (hi : initial s v) (hf : forced s v) (h196 : v 19 6 = 1) :
    ∃ w, indexed s w ∧ initial s w ∧ forced s w ∧ bound4 w := by
  have hlt32 : v 3 2 < s := auxValLt hv 3 2 rfl
  have hlt33 : v 3 3 < s := auxValLt hv 3 3 rfl
  have hlt192 : v 19 2 < s := auxValLt hv 19 2 rfl
  have hlt352 : v 35 2 < s := auxValLt hv 35 2 rfl
  have hlt672 : v 67 2 < s := auxValLt hv 67 2 rfl
  have hlt193 : v 19 3 < s := auxValLt hv 19 3 rfl
  have hlt353 : v 35 3 < s := auxValLt hv 35 3 rfl
  have hlt673 : v 67 3 < s := auxValLt hv 67 3 rfl
  have hlt354 : v 35 4 < s := auxValLt hv 35 4 rfl
  have hlt674 : v 67 4 < s := auxValLt hv 67 4 rfl
  have hlt195 : v 19 5 < s := auxValLt hv 19 5 rfl
  have hlt675 : v 67 5 < s := auxValLt hv 67 5 rfl
  have hlt356 : v 35 6 < s := auxValLt hv 35 6 rfl
  obtain ⟨τ2, hinj2, hrange2, hfix2, -, hb2⟩ :=
    auxAssign s 1 [v 3 2, v 19 2, v 35 2, v 67 2]
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with h | h | h | h <;> omega)
    0 id Function.injective_id.injOn (fun x hx => hx) (fun x _ => rfl)
  obtain ⟨τ3, hinj3, hrange3, hfix3, -, hb3⟩ :=
    auxAssign s 1 [v 3 3, v 19 3, v 35 3, v 67 3]
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with h | h | h | h <;> omega)
    0 id Function.injective_id.injOn (fun x hx => hx) (fun x _ => rfl)
  obtain ⟨τ4, hinj4, hrange4, hfix4, -, hb4⟩ := auxAssign s 2 [v 35 4, v 67 4]
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with h | h <;> omega)
    0 id Function.injective_id.injOn (fun x hx => hx) (fun x _ => rfl)
  obtain ⟨τ5, hinj5, hrange5, hfix5, -, hb5⟩ := auxAssign s 2 [v 19 5, v 67 5]
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with h | h <;> omega)
    0 id Function.injective_id.injOn (fun x hx => hx) (fun x _ => rfl)
  obtain ⟨τ6, hinj6, hrange6, hfix6, -, hb6⟩ := auxAssign s 2 [v 35 6]
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega)
    0 id Function.injective_id.injOn (fun x hx => hx) (fun x _ => rfl)
  have hb32 : τ2 (v 3 2) ≤ 1 := by
    have h := hb2 0 (by norm_num); exact h
  have hb192 : τ2 (v 19 2) ≤ 2 := by
    have h := hb2 1 (by norm_num); exact h
  have hb352 : τ2 (v 35 2) ≤ 3 := by
    have h := hb2 2 (by norm_num); exact h
  have hb672 : τ2 (v 67 2) ≤ 4 := by
    have h := hb2 3 (by norm_num); exact h
  have hb33 : τ3 (v 3 3) ≤ 1 := by
    have h := hb3 0 (by norm_num); exact h
  have hb193 : τ3 (v 19 3) ≤ 2 := by
    have h := hb3 1 (by norm_num); exact h
  have hb353 : τ3 (v 35 3) ≤ 3 := by
    have h := hb3 2 (by norm_num); exact h
  have hb673 : τ3 (v 67 3) ≤ 4 := by
    have h := hb3 3 (by norm_num); exact h
  have hb354 : τ4 (v 35 4) ≤ 2 := by
    have h := hb4 0 (by norm_num); exact h
  have hb674 : τ4 (v 67 4) ≤ 3 := by
    have h := hb4 1 (by norm_num); exact h
  have hb195 : τ5 (v 19 5) ≤ 2 := by
    have h := hb5 0 (by norm_num); exact h
  have hb675 : τ5 (v 67 5) ≤ 3 := by
    have h := hb5 1 (by norm_num); exact h
  have hb356 : τ6 (v 35 6) ≤ 2 := by
    have h := hb6 0 (by norm_num); exact h
  let σ : Fin 7 → ℕ → ℕ := auxSigma τ2 τ3 τ4 τ5 τ6
  have hσ0 : σ 0 = id := rfl
  have hσ1 : σ 1 = id := rfl
  have hσ2 : σ 2 = τ2 := rfl
  have hσ3 : σ 3 = τ3 := rfl
  have hσ4 : σ 4 = τ4 := rfl
  have hσ5 : σ 5 = τ5 := rfl
  have hσ6 : σ 6 = τ6 := rfl
  have hσfix0 : ∀ j, σ j 0 = 0 := by
    intro j
    fin_cases j
    · rfl
    · rfl
    · exact hfix2 0 (by decide)
    · exact hfix3 0 (by decide)
    · exact hfix4 0 (by decide)
    · exact hfix5 0 (by decide)
    · exact hfix6 0 (by decide)
  have hσ11 : σ 1 1 = 1 := rfl
  have hσ41 : σ 4 1 = 1 := by rw [hσ4]; exact hfix4 1 (by decide)
  have hσ51 : σ 5 1 = 1 := by rw [hσ5]; exact hfix5 1 (by decide)
  have hσ61 : σ 6 1 = 1 := by rw [hσ6]; exact hfix6 1 (by decide)
  have hinjσ : ∀ j, Set.InjOn (σ j) (Set.Iio s) := by
    intro j
    fin_cases j
    · exact Function.injective_id.injOn
    · exact Function.injective_id.injOn
    · exact hinj2
    · exact hinj3
    · exact hinj4
    · exact hinj5
    · exact hinj6
  have hrangeσ : ∀ j x, x < s → σ j x < s := by
    intro j x hx
    fin_cases j
    · exact hx
    · exact hx
    · exact hrange2 x hx
    · exact hrange3 x hx
    · exact hrange4 x hx
    · exact hrange5 x hx
    · exact hrange6 x hx
  let w : Candidate := fun i j => s * ((i.val / 2 ^ j.val) % 2) + σ j (v i j % s)
  have hwIndexed : indexed s w := auxColIndexed (by omega) hv σ hinjσ hrangeσ
  have hw0 : ∀ {i : Fin 128} {j : Fin 7} {c : ℕ},
      (i.val / 2 ^ j.val) % 2 = 0 → v i j = c → c < s → w i j = σ j c := by
    intro i j c hbit hc hcs
    show s * ((i.val / 2 ^ j.val) % 2) + σ j (v i j % s) = σ j c
    rw [hbit, hc, Nat.mod_eq_of_lt hcs]
    simp only [mul_zero, zero_add]
  have hw1 : ∀ {i : Fin 128} {j : Fin 7} {c : ℕ},
      (i.val / 2 ^ j.val) % 2 = 1 → v i j = s + c → c < s → w i j = s + σ j c := by
    intro i j c hbit hc hcs
    show s * ((i.val / 2 ^ j.val) % 2) + σ j (v i j % s) = s + σ j c
    have hmod : (s + c) % s = c := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hcs]
    rw [hbit, hc, hmod]
    simp only [mul_one]
  obtain ⟨hinit, hforced, hbound⟩ := auxMainTail hs hi hf h196 hw0 hw1 hσ2 hσ3 hσ5 hσ6
    hσfix0 hσ11 hσ41 hσ51 hσ61 hrange2 hrange3 hlt32 hlt33 hlt192 hlt352 hlt672
    hlt193 hlt353 hlt673 hlt354 hlt674 hlt195 hlt675 hlt356
    hb32 hb192 hb352 hb672 hb33 hb193 hb353 hb673 hb354 hb674 hb195 hb675 hb356 hσ4
  exact ⟨w, hwIndexed, hinit, hforced, hbound⟩

theorem auxBounds {s : ℕ} {v : Candidate} (hv : indexed s v) (i : Fin 128) (j : Fin 7) :
    ((i.val / 2 ^ j.val) % 2 = 0 → v i j < s) ∧
    ((i.val / 2 ^ j.val) % 2 = 1 → s ≤ v i j ∧ v i j < 2 * s) := by
  obtain ⟨k, hk, e⟩ := hv.1 i j
  constructor
  · intro h; rw [e, h]; simp; exact hk
  · intro h; rw [e, h]; constructor <;> omega


theorem auxOpposedCases {s : ℕ} {v w : Node 7}
    (h : ∃ i, opposed s (v i) (w i)) :
    opposed s (v 0) (w 0) ∨ opposed s (v 1) (w 1) ∨ opposed s (v 2) (w 2) ∨
    opposed s (v 3) (w 3) ∨ opposed s (v 4) (w 4) ∨ opposed s (v 5) (w 5) ∨
    opposed s (v 6) (w 6) := by
  obtain ⟨i, hi⟩ := h
  fin_cases i <;> tauto

set_option maxHeartbeats 10000000 in
theorem auxForced {s : ℕ} (hs : 3 ≤ s) {v : Candidate} (hv : indexed s v)
    (hi : initial s v) : forced s v := by
  obtain ⟨h0, h1, a, b, ha, hb, h3⟩ := hi
  have e0 : ∀ j, v 0 j = 0 := by
    intro j
    fin_cases j <;> exact congrFun h0 _
  have e10 : v 1 0 = s := congrFun h1 0
  have e11 : v 1 1 = 1 := congrFun h1 1
  have e12 : v 1 2 = 0 := congrFun h1 2
  have e13 : v 1 3 = 0 := congrFun h1 3
  have e14 : v 1 4 = 0 := congrFun h1 4
  have e15 : v 1 5 = 0 := congrFun h1 5
  have e16 : v 1 6 = 0 := congrFun h1 6
  have e30 : v 3 0 = s := congrFun h3 0
  have e31 : v 3 1 = s + 1 := congrFun h3 1
  have e32 : v 3 2 = a := congrFun h3 2
  have e33 : v 3 3 = b := congrFun h3 3
  have e34 : v 3 4 = 1 := congrFun h3 4
  have e35 : v 3 5 = 1 := congrFun h3 5
  have e36 : v 3 6 = 1 := congrFun h3 6
  have hb190 := (auxBounds hv 19 0).2 (by decide)
  have hb191 := (auxBounds hv 19 1).2 (by decide)
  have hb192 := (auxBounds hv 19 2).1 (by decide)
  have hb193 := (auxBounds hv 19 3).1 (by decide)
  have hb194 := (auxBounds hv 19 4).2 (by decide)
  have hb195 := (auxBounds hv 19 5).1 (by decide)
  have hb196 := (auxBounds hv 19 6).1 (by decide)
  have hb350 := (auxBounds hv 35 0).2 (by decide)
  have hb351 := (auxBounds hv 35 1).2 (by decide)
  have hb352 := (auxBounds hv 35 2).1 (by decide)
  have hb353 := (auxBounds hv 35 3).1 (by decide)
  have hb354 := (auxBounds hv 35 4).1 (by decide)
  have hb355 := (auxBounds hv 35 5).2 (by decide)
  have hb356 := (auxBounds hv 35 6).1 (by decide)
  have hb670 := (auxBounds hv 67 0).2 (by decide)
  have hb671 := (auxBounds hv 67 1).2 (by decide)
  have hb672 := (auxBounds hv 67 2).1 (by decide)
  have hb673 := (auxBounds hv 67 3).1 (by decide)
  have hb674 := (auxBounds hv 67 4).1 (by decide)
  have hb675 := (auxBounds hv 67 5).1 (by decide)
  have hb676 := (auxBounds hv 67 6).2 (by decide)
  have hp190 : v 19 0 = s ∨ v 19 1 = s ∨ v 19 4 = s := by
    have hi := auxOpposedCases (hv.2 19 0 (by decide)).1
    simp only [opposed, e0] at hi
    omega
  have hp191 : v 19 1 = s + 1 ∨ v 19 4 = s := by
    have hi := auxOpposedCases (hv.2 19 1 (by decide)).1
    simp only [opposed, e10, e11, e12, e13, e14, e15, e16] at hi
    omega
  have hp193 : v 19 4 = s + 1 := by
    have hi := auxOpposedCases (hv.2 19 3 (by decide)).1
    simp only [opposed, e30, e31, e32, e33, e34, e35, e36] at hi
    omega
  have hp350 : v 35 0 = s ∨ v 35 1 = s ∨ v 35 5 = s := by
    have hi := auxOpposedCases (hv.2 35 0 (by decide)).1
    simp only [opposed, e0] at hi
    omega
  have hp351 : v 35 1 = s + 1 ∨ v 35 5 = s := by
    have hi := auxOpposedCases (hv.2 35 1 (by decide)).1
    simp only [opposed, e10, e11, e12, e13, e14, e15, e16] at hi
    omega
  have hp353 : v 35 5 = s + 1 := by
    have hi := auxOpposedCases (hv.2 35 3 (by decide)).1
    simp only [opposed, e30, e31, e32, e33, e34, e35, e36] at hi
    omega
  have hp670 : v 67 0 = s ∨ v 67 1 = s ∨ v 67 6 = s := by
    have hi := auxOpposedCases (hv.2 67 0 (by decide)).1
    simp only [opposed, e0] at hi
    omega
  have hp671 : v 67 1 = s + 1 ∨ v 67 6 = s := by
    have hi := auxOpposedCases (hv.2 67 1 (by decide)).1
    simp only [opposed, e10, e11, e12, e13, e14, e15, e16] at hi
    omega
  have hp673 : v 67 6 = s + 1 := by
    have hi := auxOpposedCases (hv.2 67 3 (by decide)).1
    simp only [opposed, e30, e31, e32, e33, e34, e35, e36] at hi
    omega
  exact ⟨by omega, by omega, hp193, by omega, by omega, hp353, by omega, by omega, hp673⟩

set_option maxHeartbeats 10000000 in
theorem auxGood {s : ℕ} (hs : 3 ≤ s) {v : Candidate} (hv : indexed s v)
    (hf : forced s v) : v 67 4 = 1 ∨ v 19 6 = 1 := by
  obtain ⟨hf190, hf191, hf194, hf350, hf351, hf355, hf670, hf671, hf676⟩ := hf
  have hb190 := (auxBounds hv 19 0).2 (by decide)
  have hb191 := (auxBounds hv 19 1).2 (by decide)
  have hb192 := (auxBounds hv 19 2).1 (by decide)
  have hb193 := (auxBounds hv 19 3).1 (by decide)
  have hb194 := (auxBounds hv 19 4).2 (by decide)
  have hb195 := (auxBounds hv 19 5).1 (by decide)
  have hb196 := (auxBounds hv 19 6).1 (by decide)
  have hb670 := (auxBounds hv 67 0).2 (by decide)
  have hb671 := (auxBounds hv 67 1).2 (by decide)
  have hb672 := (auxBounds hv 67 2).1 (by decide)
  have hb673 := (auxBounds hv 67 3).1 (by decide)
  have hb674 := (auxBounds hv 67 4).1 (by decide)
  have hb675 := (auxBounds hv 67 5).1 (by decide)
  have hb676 := (auxBounds hv 67 6).2 (by decide)
  have hi := auxOpposedCases (hv.2 67 19 (by decide)).1
  simp only [opposed, hf190, hf191, hf194, hf670, hf671, hf676] at hi
  omega

set_option maxHeartbeats 10000000 in
theorem prove_claim_48 : claim_48 := by
  intro s hs hExist
  obtain ⟨v, hv, hi⟩ := hExist
  have hu : 3 ≤ s := by
    unfold tested at hs
    omega
  obtain ⟨w0, hw0i, hw0init⟩ : ∃ w0, indexed s w0 ∧ initial s w0 := ⟨v, hv, hi⟩
  have hf0 : forced s w0 := auxForced hu hw0i hw0init
  have hgood : w0 67 4 = 1 ∨ w0 19 6 = 1 := auxGood hu hw0i hf0
  by_cases hcase : w0 19 6 = 1
  · exact auxMain48 hu hw0i hw0init hf0 hcase
  · have h674 : w0 67 4 = 1 := by
      rcases hgood with h | h
      · exact h
      · exact absurd h hcase
    let u : Candidate := fun i j => w0 (auxSwapIdx i) (Equiv.swap (4 : Fin 7) 6 j)
    have hui : indexed s u :=
      auxPermIndexed hw0i (Equiv.swap (4 : Fin 7) 6) auxSwapIdx auxSwapIdx_inj
        auxSwapIdx_bit
    have hidx0 : auxSwapIdx 0 = 0 := by decide
    have hidx1 : auxSwapIdx 1 = 1 := by decide
    have hidx3 : auxSwapIdx 3 = 3 := by decide
    have hidx19 : auxSwapIdx 19 = 67 := by decide
    have hidx35 : auxSwapIdx 35 = 35 := by decide
    have hidx67 : auxSwapIdx 67 = 19 := by decide
    have hswap0 : Equiv.swap (4 : Fin 7) 6 0 = 0 := by decide
    have hswap1 : Equiv.swap (4 : Fin 7) 6 1 = 1 := by decide
    have hswap2 : Equiv.swap (4 : Fin 7) 6 2 = 2 := by decide
    have hswap3 : Equiv.swap (4 : Fin 7) 6 3 = 3 := by decide
    have hswap4 : Equiv.swap (4 : Fin 7) 6 4 = 6 := by decide
    have hswap5 : Equiv.swap (4 : Fin 7) 6 5 = 5 := by decide
    have hswap6 : Equiv.swap (4 : Fin 7) 6 6 = 4 := by decide
    have huEntry : ∀ i j, u i j = w0 (auxSwapIdx i) (Equiv.swap (4 : Fin 7) 6 j) :=
      fun i j => rfl
    obtain ⟨h0, h1, a, b, ha, hb, h3⟩ := hw0init
    obtain ⟨hf190, hf191, hf194, hf350, hf351, hf355, hf670, hf671, hf676⟩ := hf0
    have e0 : ∀ j, w0 0 j = 0 := by
      intro j
      fin_cases j <;> exact congrFun h0 _
    have huinit : initial s u := by
      refine ⟨?_, ?_, a, b, ha, hb, ?_⟩
      · funext j
        show w0 (auxSwapIdx 0) (Equiv.swap (4 : Fin 7) 6 j) = ![0, 0, 0, 0, 0, 0, 0] j
        rw [hidx0, h0]
        fin_cases j <;> rfl
      · funext j
        show w0 (auxSwapIdx 1) (Equiv.swap (4 : Fin 7) 6 j) = ![s, 1, 0, 0, 0, 0, 0] j
        rw [hidx1, h1]
        fin_cases j <;> rfl
      · funext j
        show w0 (auxSwapIdx 3) (Equiv.swap (4 : Fin 7) 6 j) = ![s, s + 1, a, b, 1, 1, 1] j
        rw [hidx3, h3]
        fin_cases j <;> rfl
    have huforced : forced s u := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [huEntry, hidx19, hswap0]; exact hf670
      · rw [huEntry, hidx19, hswap1]; exact hf671
      · rw [huEntry, hidx19, hswap4]; exact hf676
      · rw [huEntry, hidx35, hswap0]; exact hf350
      · rw [huEntry, hidx35, hswap1]; exact hf351
      · rw [huEntry, hidx35, hswap5]; exact hf355
      · rw [huEntry, hidx67, hswap0]; exact hf190
      · rw [huEntry, hidx67, hswap1]; exact hf191
      · rw [huEntry, hidx67, hswap6]; exact hf194
    have hu196 : u 19 6 = 1 := by
      rw [huEntry, hidx19, hswap6]; exact h674
    exact auxMain48 hu hui huinit huforced hu196

end Sub.S9479
