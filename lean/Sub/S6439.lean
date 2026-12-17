import Audit.A3004

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6439

-- ============================================================================
-- Section 1: Cyclotomic field K = Q(t) with t^2 + t + 1 = 0
-- ============================================================================
private abbrev K := QuadraticAlgebra ℚ (-1) (-1)

private instance : Fact (∀ r : ℚ, r ^ 2 ≠ (-1 : ℚ) + (-1 : ℚ) * r) := by
  refine ⟨fun r hr => ?_⟩
  nlinarith [sq_nonneg (r + 1 / 2)]

private def tK : K := QuadraticAlgebra.omega

private lemma tK_sq : tK ^ 2 = -1 - tK := by
  have h := QuadraticAlgebra.omega_pow_two_eq_add (R := ℚ) (a := -1) (b := -1)
  change tK ^ 2 = (-1 : ℚ) • (1 : K) + (-1 : ℚ) • tK at h
  rw [h]
  simp [sub_eq_add_neg]

private lemma tK_cube : tK ^ 3 = 1 := by
  calc tK ^ 3 = tK ^ 2 * tK := by ring
    _ = (-1 - tK) * tK := by rw [tK_sq]
    _ = -tK - tK ^ 2 := by ring
    _ = -tK - (-1 - tK) := by rw [tK_sq]
    _ = 1 := by ring

private lemma tK_pow4 : tK ^ 4 = tK := by
  calc tK ^ 4 = tK ^ 3 * tK := by ring
    _ = tK := by rw [tK_cube, one_mul]

private lemma tK_sub_one_sq : (tK - 1) ^ 2 = -3 * tK := by
  calc (tK - 1) ^ 2 = tK ^ 2 - 2 * tK + 1 := by ring
    _ = (-1 - tK) - 2 * tK + 1 := by rw [tK_sq]
    _ = -3 * tK := by ring

private lemma tK_sub_one_ne_zero : tK - 1 ≠ 0 := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  change (1 : ℚ) - 0 = 0 at him
  norm_num at him

private lemma tK_ne_zero : tK ≠ 0 := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  change (1 : ℚ) = 0 at him
  norm_num at him

private lemma tK_cube_factor (w v : K) :
    (w - tK * v) * (w - tK ^ 2 * v) * (w - v) = w ^ 3 - v ^ 3 := by
  have h1 : tK + tK ^ 2 = -1 := by rw [tK_sq]; ring
  calc (w - tK * v) * (w - tK ^ 2 * v) * (w - v)
      = (w ^ 2 - (tK + tK ^ 2) * w * v + tK ^ 3 * v ^ 2) * (w - v) := by ring
    _ = (w ^ 2 - (-1) * w * v + 1 * v ^ 2) * (w - v) := by rw [h1, tK_cube]
    _ = w ^ 3 - v ^ 3 := by ring

private def ofQ (q : ℚ) : K := ⟨q, 0⟩

private lemma ofQ_eq_algebraMap (q : ℚ) : ofQ q = algebraMap ℚ K q := rfl

private lemma ofQ_im (q : ℚ) : (ofQ q).im = 0 := rfl

private lemma tK_mul_ofQ_sub_ofQ_ne_zero {a b : ℚ} (ha : a ≠ 0) :
    tK * ofQ a - ofQ b ≠ 0 := by
  intro h
  have hmk : tK * ofQ a = ⟨0, a⟩ := by
    change QuadraticAlgebra.omega * ⟨a, 0⟩ = ⟨0, a⟩
    rw [QuadraticAlgebra.omega_mul_mk]
    simp
  rw [hmk] at h
  have him := congrArg QuadraticAlgebra.im h
  have h1 : (⟨0, a⟩ - ofQ b : K).im = a := by
    simp [ofQ]
  rw [h1] at him
  exact ha (by simpa using him)

private lemma tK2_mul_ofQ_ne_ofQ {a b : ℚ} (ha : a ≠ 0) :
    tK ^ 2 * ofQ a ≠ ofQ b := by
  intro h
  have h' : -(ofQ a) - tK * ofQ a = ofQ b := by
    rw [tK_sq] at h
    linear_combination h
  have hmk : tK * ofQ a = ⟨0, a⟩ := by
    change QuadraticAlgebra.omega * ⟨a, 0⟩ = ⟨0, a⟩
    rw [QuadraticAlgebra.omega_mul_mk]
    simp
  rw [hmk] at h'
  have him := congrArg QuadraticAlgebra.im h'
  have h1 : (-(ofQ a) - ⟨0, a⟩ : K).im = -a := by
    simp [ofQ]
  rw [h1, ofQ_im] at him
  exact ha (by linarith)

-- ============================================================================
-- Section 2: 1D Alternating Sequences & Six-Vertex Bijection
-- ============================================================================
private def boolToInt (b : Bool) : ℤ := if b then 1 else 0

private lemma boolToInt_inj : Function.Injective boolToInt := by
  intro a b h
  cases a <;> cases b <;> simp [boolToInt] at h ⊢

private def IsAltSeq (n : ℕ) (f : Fin n → ℤ) : Prop :=
  (∀ j : Fin n, f j = -1 ∨ f j = 0 ∨ f j = 1) ∧
  (∑ j : Fin n, f j = 1) ∧
  (∀ j₁ j₂ : Fin n, j₁ < j₂ → f j₁ ≠ 0 → f j₂ ≠ 0 →
    (∀ j : Fin n, j₁ < j → j < j₂ → f j = 0) → f j₁ = -f j₂)

private def partSum {n : ℕ} (f : Fin n → ℤ) (k : Fin (n + 1)) : ℤ :=
  ∑ j : Fin n with j.val < k.val, f j

private lemma partSum_zero {n : ℕ} (f : Fin n → ℤ) : partSum f 0 = 0 := by
  unfold partSum
  have hemp : (Finset.univ.filter (fun j : Fin n => j.val < (0 : Fin (n + 1)).val)) = ∅ := by
    ext j; simp
  rw [hemp, Finset.sum_empty]

private lemma partSum_last {n : ℕ} (f : Fin n → ℤ) :
    partSum f (Fin.last n) = ∑ j : Fin n, f j := by
  unfold partSum
  have hall : (Finset.univ.filter (fun j : Fin n => j.val < (Fin.last n).val)) = Finset.univ := by
    ext j; simp [Fin.is_lt]
  rw [hall]

private lemma partSum_succ {n : ℕ} (f : Fin n → ℤ) (j : Fin n) :
    partSum f j.succ = partSum f j.castSucc + f j := by
  unfold partSum
  have hins :
      Finset.univ.filter (fun i : Fin n => i.val < j.succ.val) =
        insert j (Finset.univ.filter (fun i : Fin n => i.val < j.castSucc.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnot : j ∉ Finset.univ.filter (fun i : Fin n => i.val < j.castSucc.val) := by simp
  rw [hins, Finset.sum_insert hnot, add_comm]

private lemma altSeq_partSum_zero_or_one {n : ℕ} {f : Fin n → ℤ} (hf : IsAltSeq n f) :
    ∀ k : Fin (n + 1), partSum f k = 0 ∨ partSum f k = 1 := by
  obtain ⟨hvals, hsum, halt⟩ := hf
  have hstep :
      ∀ (k : ℕ) (hk : k ≤ n),
        (∀ j : Fin n, j.val < k → f j = 0) ∧ partSum f ⟨k, by omega⟩ = 0 ∨
        ∃ j₀ : Fin n, j₀.val < k ∧ f j₀ ≠ 0 ∧
          (∀ j : Fin n, j₀ < j → j.val < k → f j = 0) ∧
          ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
            (∀ m : ℕ, (hm : m ≤ k) →
              partSum f ⟨m, by omega⟩ = 0 ∨ partSum f ⟨m, by omega⟩ = s) ∧
            (f j₀ = s → partSum f ⟨k, by omega⟩ = s) ∧
            (f j₀ = -s → partSum f ⟨k, by omega⟩ = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      left
      refine ⟨fun j hj => by omega, partSum_zero f⟩
    | succ k ih =>
      intro hk
      let jk : Fin n := ⟨k, by omega⟩
      have hsucc : partSum f ⟨k + 1, by omega⟩ = partSum f ⟨k, by omega⟩ + f jk := by
        simpa [jk, Fin.succ, Fin.castSucc] using partSum_succ f jk
      rcases ih (by omega) with ⟨hall0, hps0⟩ | ⟨j₀, hj₀k, hfj₀, hmid, s, hs, hrange, hpos, hneg⟩
      · by_cases hfk : f jk = 0
        · left
          refine ⟨fun j hj => ?_, ?_⟩
          · by_cases hjk : j.val = k
            · have heq : j = jk := Fin.ext hjk
              rw [heq, hfk]
            · exact hall0 j (by omega)
          · rw [hsucc, hps0, hfk, add_zero]
        · right
          have hfks : f jk = 1 ∨ f jk = -1 := by
            rcases hvals jk with h | h | h
            · right; exact h
            · exact (hfk h).elim
            · left; exact h
          refine ⟨jk, by dsimp [jk]; omega, hfk, fun j h1 h2 => by
            have : k < j.val := h1; omega, f jk, hfks, ?_, ?_, ?_⟩
          · intro m hm
            by_cases hmk : m = k + 1
            · subst hmk; right; rw [hsucc, hps0, zero_add]
            · left
              unfold partSum
              apply Finset.sum_eq_zero
              intro j hj
              have hjm : j.val < m := (Finset.mem_filter.mp hj).2
              exact hall0 j (by omega)
          · intro _; rw [hsucc, hps0, zero_add]
          · intro hcontra; rcases hfks with h | h <;> omega
      · by_cases hfk : f jk = 0
        · right
          refine ⟨j₀, by omega, hfj₀, ?_, s, hs, ?_, ?_, ?_⟩
          · intro j h1 h2
            by_cases hjk : j.val = k
            · have heq : j = jk := Fin.ext hjk
              rw [heq, hfk]
            · exact hmid j h1 (by omega)
          · intro m hm
            by_cases hmk : m = k + 1
            · subst hmk; rw [hsucc, hfk, add_zero]; exact hrange k le_rfl
            · exact hrange m (by omega)
          · intro h1; rw [hsucc, hfk, add_zero]; exact hpos h1
          · intro h1; rw [hsucc, hfk, add_zero]; exact hneg h1
        · right
          have hrel : f j₀ = -f jk := halt j₀ jk hj₀k hfj₀ hfk (fun j h1 h2 => hmid j h1 h2)
          have hcur :
              (f jk = s → partSum f ⟨k + 1, by omega⟩ = s) ∧
              (f jk = -s → partSum f ⟨k + 1, by omega⟩ = 0) := by
            constructor
            · intro h1
              have h2 : f j₀ = -s := by omega
              rw [hsucc, hneg h2, zero_add, h1]
            · intro h1
              have h2 : f j₀ = s := by omega
              rw [hsucc, hpos h2, h1, add_neg_cancel]
          have hfks : f jk = s ∨ f jk = -s := by
            rcases hvals jk with h | h | h
            · rcases hs with hs1 | hs1 <;> omega
            · exact (hfk h).elim
            · rcases hs with hs1 | hs1 <;> omega
          refine ⟨jk, by dsimp [jk]; omega, hfk, fun j h1 h2 => by
            have : k < j.val := h1; omega, s, hs, ?_, hcur.1, hcur.2⟩
          intro m hm
          by_cases hmk : m = k + 1
          · subst hmk
            rcases hfks with h1 | h1
            · right; exact hcur.1 h1
            · left; exact hcur.2 h1
          · exact hrange m (by omega)
  have hfinal := hstep n le_rfl
  have hlast : partSum f ⟨n, Nat.lt_succ_self n⟩ = 1 := by
    simpa [Fin.last] using (partSum_last f).trans hsum
  rcases hfinal with ⟨_, h0⟩ | ⟨_, _, _, _, s, hs, hrange, _, _⟩
  · omega
  · have hs1 : s = 1 := by
      rcases hrange n le_rfl with h0 | h1 <;> omega
    intro k
    simpa [hs1] using hrange k.val (Nat.le_of_lt_succ k.isLt)

private lemma altSeq_iff_boolPartSum {n : ℕ} (f : Fin n → ℤ) :
    IsAltSeq n f ↔
      ∃ p : Fin (n + 1) → Bool,
        p 0 = false ∧ p (Fin.last n) = true ∧
        ∀ j : Fin n, f j = boolToInt (p j.succ) - boolToInt (p j.castSucc) := by
  constructor
  · intro hf
    have h01 := altSeq_partSum_zero_or_one hf
    let p : Fin (n + 1) → Bool := fun k => decide (partSum f k = 1)
    have hp_val : ∀ k : Fin (n + 1), boolToInt (p k) = partSum f k := by
      intro k
      rcases h01 k with h0 | h1
      · simp only [p, h0]; rfl
      · simp only [p, h1]; rfl
    refine ⟨p, ?_, ?_, ?_⟩
    · simp [p, partSum_zero]
    · simp [p, partSum_last, hf.2.1]
    · intro j
      rw [hp_val j.succ, hp_val j.castSucc, partSum_succ]
      ring
  · rintro ⟨p, hp0, hpn, hdiff⟩
    have hps : ∀ k : Fin (n + 1), partSum f k = boolToInt (p k) := by
      intro k
      rcases k with ⟨m, hm⟩
      induction m with
      | zero =>
        change partSum f 0 = boolToInt (p 0)
        rw [partSum_zero, hp0]; rfl
      | succ m ih =>
        let jm : Fin n := ⟨m, by omega⟩
        have h1 : partSum f ⟨m + 1, hm⟩ = partSum f ⟨m, by omega⟩ + f jm := by
          simpa [jm, Fin.succ, Fin.castSucc] using partSum_succ f jm
        rw [h1, ih (by omega), hdiff jm]
        simp [jm, Fin.succ, Fin.castSucc]
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [hdiff j]
      cases p j.succ <;> cases p j.castSucc <;> simp [boolToInt]
    · rw [← partSum_last, hps (Fin.last n), hpn]; rfl
    · intro j₁ j₂ hlt h1 h2 hmid
      have hsame : partSum f j₂.castSucc = partSum f j₁.succ := by
        unfold partSum
        have hsub :
            Finset.univ.filter (fun j : Fin n => j.val < j₁.succ.val) ⊆
              Finset.univ.filter (fun j : Fin n => j.val < j₂.castSucc.val) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
            Fin.val_castSucc] at hj ⊢
          have : j₁.val < j₂.val := hlt; omega
        symm
        apply Finset.sum_subset hsub
        intro j hj hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
          Fin.val_castSucc] at hj hnot
        exact hmid j (by show j₁.val < j.val; omega) (by show j.val < j₂.val; omega)
      rw [hps j₂.castSucc, hps j₁.succ] at hsame
      have hpeq : p j₂.castSucc = p j₁.succ := boolToInt_inj hsame
      rw [hdiff j₁] at h1 ⊢
      rw [hdiff j₂, hpeq] at h2 ⊢
      cases hp1 : p j₁.castSucc <;> cases hp2 : p j₁.succ <;> cases hp3 : p j₂.succ <;>
        simp [boolToInt, hp1, hp2, hp3] at h1 h2 ⊢

private lemma boolPartSum_unique {n : ℕ} {p₁ p₂ : Fin (n + 1) → Bool}
    (h0 : p₁ 0 = false) (h0' : p₂ 0 = false)
    (hdiff : ∀ j : Fin n,
      boolToInt (p₁ j.succ) - boolToInt (p₁ j.castSucc) =
      boolToInt (p₂ j.succ) - boolToInt (p₂ j.castSucc)) : p₁ = p₂ := by
  ext ⟨m, hm⟩
  induction m with
  | zero =>
    change p₁ 0 = p₂ 0
    rw [h0, h0']
  | succ m ih =>
    let jm : Fin n := ⟨m, by omega⟩
    have hprev : p₁ jm.castSucc = p₂ jm.castSucc := ih (by omega)
    have hd := hdiff jm
    rw [hprev] at hd
    have heq : boolToInt (p₁ jm.succ) = boolToInt (p₂ jm.succ) := by omega
    exact boolToInt_inj heq

-- ============================================================================
-- Section 3: Six-Vertex Partition Function, Yang-Baxter Symmetry & Recursion
-- ============================================================================
private def vtxWt (u v : K) (N S W E : Bool) : K :=
  match N, S, W, E with
  | false, true, false, true => tK - 1
  | true, false, true, false => (tK - 1) * u * v
  | false, false, false, false => tK * u - v
  | true, true, true, true => tK * u - v
  | false, false, true, true => tK * v - u
  | true, true, false, false => tK * v - u
  | _, _, _, _ => 0

private def validVtx (N S W E : Bool) : Bool :=
  decide (boolToInt S - boolToInt N = boolToInt E - boolToInt W)

private lemma vtxWt_ones (N S W E : Bool) :
    vtxWt 1 1 N S W E = if validVtx N S W E then tK - 1 else 0 := by
  cases N <;> cases S <;> cases W <;> cases E <;>
    simp [vtxWt, validVtx, boolToInt]

private lemma vtxWt_antiTranspose (u v : K) (N S W E : Bool) :
    vtxWt v u (!E) (!W) N S = vtxWt u v N S W E := by
  cases N <;> cases S <;> cases W <;> cases E <;> simp [vtxWt] <;> ring

private def rMat (u₁ u₂ : K) : Matrix (Bool × Bool) (Bool × Bool) K :=
  Matrix.of fun a b =>
    match a.1, a.2, b.1, b.2 with
    | false, false, false, false => tK * u₁ - u₂
    | true, true, true, true => tK * u₁ - u₂
    | false, true, false, true => (tK - 1) * u₁
    | true, false, true, false => (tK - 1) * u₂
    | false, true, true, false => (tK + 1) * (u₁ - u₂)
    | true, false, false, true => (tK + 1) * (u₁ - u₂)
    | _, _, _, _ => 0

private def colMat (u₁ u₂ v : K) (N S : Bool) : Matrix (Bool × Bool) (Bool × Bool) K :=
  Matrix.of fun a b =>
    ∑ c : Bool, vtxWt u₁ v N c a.1 b.1 * vtxWt u₂ v c S a.2 b.2

private lemma ybe_matrix (u₁ u₂ v : K) (N S : Bool) :
    rMat u₁ u₂ * colMat u₁ u₂ v N S = colMat u₂ u₁ v N S * rMat u₁ u₂ := by
  funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    rMat, colMat, Matrix.of_apply]
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases N <;> cases S <;>
    simp only [vtxWt, zero_mul, mul_zero, add_zero, zero_add]
  all_goals
    try ring
  all_goals
    try ring_nf
    try simp only [tK_pow4, tK_cube, tK_sq]
    try ring_nf
    try simp only [tK_sq]
    try ring

private def sixVtxRowWt {n : ℕ} (u : K) (v : Fin n → K) (N S : Fin n → Bool) : K :=
  ∑ h : Fin (n + 1) → Bool,
    if h 0 = false ∧ h (Fin.last n) = true then
      ∏ j : Fin n, vtxWt u (v j) (N j) (S j) (h j.castSucc) (h j.succ)
    else 0

private def Z6 (n : ℕ) (u v : Fin n → K) : K :=
  ∑ V : Fin (n + 1) → Fin n → Bool,
    if V 0 = (fun _ => false) ∧ V (Fin.last n) = (fun _ => true) then
      ∏ i : Fin n, sixVtxRowWt (u i) v (V i.castSucc) (V i.succ)
    else 0

private lemma Z6_eq_double_sum (n : ℕ) (u v : Fin n → K) :
    Z6 n u v =
      ∑ V : Fin (n + 1) → Fin n → Bool, ∑ H : Fin n → Fin (n + 1) → Bool,
        if V 0 = (fun _ => false) ∧ V (Fin.last n) = (fun _ => true) ∧
           (∀ i : Fin n, H i 0 = false ∧ H i (Fin.last n) = true) then
          ∏ i : Fin n, ∏ j : Fin n,
            vtxWt (u i) (v j) (V i.castSucc j) (V i.succ j) (H i j.castSucc) (H i j.succ)
        else 0 := by
  unfold Z6 sixVtxRowWt
  refine Finset.sum_congr rfl (fun V _ => ?_)
  by_cases hV : V 0 = (fun _ => false) ∧ V (Fin.last n) = (fun _ => true)
  · rw [if_pos hV]
    have hps := Fintype.prod_sum (fun (i : Fin n) (h : Fin (n + 1) → Bool) =>
      if h 0 = false ∧ h (Fin.last n) = true then
        ∏ j : Fin n, vtxWt (u i) (v j) (V i.castSucc j) (V i.succ j) (h j.castSucc) (h j.succ)
      else 0)
    rw [hps]
    refine Finset.sum_congr rfl (fun H _ => ?_)
    by_cases hH : ∀ i : Fin n, H i 0 = false ∧ H i (Fin.last n) = true
    · rw [if_pos ⟨hV.1, hV.2, hH⟩]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [if_pos (hH i)]
    · rw [if_neg (fun h => hH h.2.2)]
      push Not at hH
      obtain ⟨i₀, hi₀⟩ := hH
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [if_neg (fun h => hi₀ h.1 h.2)]
  · rw [if_neg hV]
    symm
    apply Finset.sum_eq_zero
    intro H _
    rw [if_neg (fun h => hV ⟨h.1, h.2.1⟩)]

private lemma Z6_ones_eq_ncard (n : ℕ) :
    Z6 n (fun _ => 1) (fun _ => 1) =
      (tK - 1) ^ (n * n) * (Set.ncard {M : Matrix (Fin n) (Fin n) ℤ | Audit.A3004.IsASM n M} : K) := by
  classical
  let ValidGrid := {p : (Fin (n + 1) → Fin n → Bool) × (Fin n → Fin (n + 1) → Bool) //
    p.1 0 = (fun _ => false) ∧ p.1 (Fin.last n) = (fun _ => true) ∧
    (∀ i : Fin n, p.2 i 0 = false ∧ p.2 i (Fin.last n) = true) ∧
    (∀ i j : Fin n, validVtx (p.1 i.castSucc j) (p.1 i.succ j) (p.2 i j.castSucc) (p.2 i j.succ) = true)}
  have hZ : Z6 n (fun _ => 1) (fun _ => 1) = (tK - 1) ^ (n * n) * (Fintype.card ValidGrid : K) := by
    rw [Z6_eq_double_sum]
    rw [← Fintype.sum_prod_type']
    have hterm :
        ∀ p : (Fin (n + 1) → Fin n → Bool) × (Fin n → Fin (n + 1) → Bool),
          (if p.1 0 = (fun _ => false) ∧ p.1 (Fin.last n) = (fun _ => true) ∧
              (∀ i : Fin n, p.2 i 0 = false ∧ p.2 i (Fin.last n) = true) then
            ∏ i : Fin n, ∏ j : Fin n,
              vtxWt 1 1 (p.1 i.castSucc j) (p.1 i.succ j) (p.2 i j.castSucc) (p.2 i j.succ)
          else 0) =
          if p.1 0 = (fun _ => false) ∧ p.1 (Fin.last n) = (fun _ => true) ∧
             (∀ i : Fin n, p.2 i 0 = false ∧ p.2 i (Fin.last n) = true) ∧
             (∀ i j : Fin n, validVtx (p.1 i.castSucc j) (p.1 i.succ j) (p.2 i j.castSucc) (p.2 i j.succ) = true) then
            (tK - 1) ^ (n * n)
          else 0 := by
      intro p
      by_cases hbc : p.1 0 = (fun _ => false) ∧ p.1 (Fin.last n) = (fun _ => true) ∧
          (∀ i : Fin n, p.2 i 0 = false ∧ p.2 i (Fin.last n) = true)
      · by_cases hval : ∀ i j : Fin n,
            validVtx (p.1 i.castSucc j) (p.1 i.succ j) (p.2 i j.castSucc) (p.2 i j.succ) = true
        · simp only [hbc, hval, and_self, ite_true]
          have hp : ∏ i : Fin n, ∏ j : Fin n,
              vtxWt 1 1 (p.1 i.castSucc j) (p.1 i.succ j) (p.2 i j.castSucc) (p.2 i j.succ) =
              ∏ _i : Fin n, ∏ _j : Fin n, (tK - 1) := by
            refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ?_))
            rw [vtxWt_ones, hval i j]; simp
          rw [hp]
          simp [Finset.prod_const, pow_mul]
        · rw [if_pos hbc, if_neg (fun h => hval h.2.2.2)]
          push Not at hval
          obtain ⟨i₀, j₀, hij⟩ := hval
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          rw [vtxWt_ones]
          simp [hij]
      · have hnot : ¬ (p.1 0 = (fun _ => false) ∧ p.1 (Fin.last n) = (fun _ => true) ∧
            (∀ i : Fin n, p.2 i 0 = false ∧ p.2 i (Fin.last n) = true) ∧
            (∀ i j : Fin n, validVtx (p.1 i.castSucc j) (p.1 i.succ j) (p.2 i j.castSucc) (p.2 i j.succ) = true)) := by
          tauto
        simp [hbc, hnot]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    exact_mod_cast (Fintype.card_subtype _).symm
  rw [hZ]
  congr 1
  -- Bijection ValidGrid ≃ {M | IsASM n M}
  have hfin : {M : Matrix (Fin n) (Fin n) ℤ | Audit.A3004.IsASM n M}.Finite := by
    have hsub : {M : Matrix (Fin n) (Fin n) ℤ | Audit.A3004.IsASM n M} ⊆
        {M | ∀ i j, M i j ∈ ({-1, 0, 1} : Set ℤ)} := by
      intro M hM i j
      rcases hM.1 i j with h | h | h <;> simp [h]
    have hfinAll : ({M : Matrix (Fin n) (Fin n) ℤ | ∀ i j, M i j ∈ ({-1, 0, 1} : Set ℤ)}).Finite := by
      let S : Set ℤ := {-1, 0, 1}
      have hS : S.Finite := by simp [S]
      have hpi : (Set.univ.pi (fun _ : Fin n => Set.univ.pi (fun _ : Fin n => S))).Finite :=
        Set.Finite.pi (fun _ => Set.Finite.pi (fun _ => hS))
      exact hpi.subset (fun M hM i _ j _ => hM i j)
    exact hfinAll.subset hsub
  letI : Fintype {M : Matrix (Fin n) (Fin n) ℤ | Audit.A3004.IsASM n M} := hfin.fintype
  have hncard : Set.ncard {M : Matrix (Fin n) (Fin n) ℤ | Audit.A3004.IsASM n M} =
      Fintype.card {M : Matrix (Fin n) (Fin n) ℤ | Audit.A3004.IsASM n M} := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    simpa [Set.Finite.toFinset] using (Fintype.card_coe (hfin.toFinset)).symm
  rw [hncard]
  congr 1
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨⟨V, H⟩, hV0, hVn, hH, hval⟩ =>
        ⟨Matrix.of fun i j => boolToInt (V i.succ j) - boolToInt (V i.castSucc j), ?_⟩
      invFun := fun ⟨M, hM⟩ =>
        ⟨(fun k j => decide (partSum (fun i => M i j) k = 1),
          fun i k => decide (partSum (fun j => M i j) k = 1)), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hcol : ∀ j : Fin n, IsAltSeq n (fun i => boolToInt (V i.succ j) - boolToInt (V i.castSucc j)) := by
      intro j
      exact (altSeq_iff_boolPartSum _).mpr ⟨fun k => V k j, congrFun hV0 j, congrFun hVn j, fun _ => rfl⟩
    have hrow : ∀ i : Fin n, IsAltSeq n (fun j => boolToInt (V i.succ j) - boolToInt (V i.castSucc j)) := by
      intro i
      refine (altSeq_iff_boolPartSum _).mpr ⟨H i, (hH i).1, (hH i).2, fun j => ?_⟩
      have hv := hval i j
      simp only [validVtx, decide_eq_true_eq] at hv
      exact hv
    exact ⟨fun i j => (hrow i).1 j, fun i => (hrow i).2.1, fun j => (hcol j).2.1,
      fun i j₁ j₂ => (hrow i).2.2 j₁ j₂, fun j i₁ i₂ => (hcol j).2.2 i₁ i₂⟩
  · have hcol : ∀ j : Fin n, IsAltSeq n (fun i => M i j) :=
      fun j => ⟨fun i => hM.1 i j, hM.2.2.1 j, fun i₁ i₂ => hM.2.2.2.2 j i₁ i₂⟩
    have hrow : ∀ i : Fin n, IsAltSeq n (fun j => M i j) :=
      fun i => ⟨fun j => hM.1 i j, hM.2.1 i, fun j₁ j₂ => hM.2.2.2.1 i j₁ j₂⟩
    have hcolB : ∀ j k, boolToInt (decide (partSum (fun i => M i j) k = 1)) =
        partSum (fun i => M i j) k := by
      intro j k
      rcases altSeq_partSum_zero_or_one (hcol j) k with h0 | h1
      · rw [h0]; rfl
      · rw [h1]; rfl
    have hrowB : ∀ i k, boolToInt (decide (partSum (fun j => M i j) k = 1)) =
        partSum (fun j => M i j) k := by
      intro i k
      rcases altSeq_partSum_zero_or_one (hrow i) k with h0 | h1
      · rw [h0]; rfl
      · rw [h1]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext j; simp [partSum_zero]
    · ext j; simp [partSum_last, hM.2.2.1 j]
    · intro i; exact ⟨by simp [partSum_zero], by simp [partSum_last, hM.2.1 i]⟩
    · intro i j
      unfold validVtx
      rw [decide_eq_true_eq, hcolB j i.succ, hcolB j i.castSucc,
        hrowB i j.succ, hrowB i j.castSucc, partSum_succ, partSum_succ]
      ring
  · rintro ⟨⟨V, H⟩, hV0, hVn, hH, hval⟩
    apply Subtype.ext
    apply Prod.ext
    · ext k j
      have hcol : IsAltSeq n (fun i => boolToInt (V i.succ j) - boolToInt (V i.castSucc j)) :=
        (altSeq_iff_boolPartSum _).mpr ⟨fun k => V k j, congrFun hV0 j, congrFun hVn j, fun _ => rfl⟩
      have hcolB : ∀ k', boolToInt (decide (partSum (fun i => boolToInt (V i.succ j) - boolToInt (V i.castSucc j)) k' = 1)) =
          partSum (fun i => boolToInt (V i.succ j) - boolToInt (V i.castSucc j)) k' := by
        intro k'
        rcases altSeq_partSum_zero_or_one hcol k' with h0 | h1
        · rw [h0]; rfl
        · rw [h1]; rfl
      have heq := boolPartSum_unique
        (p₁ := fun k' => decide (partSum (fun i => boolToInt (V i.succ j) - boolToInt (V i.castSucc j)) k' = 1))
        (p₂ := fun k' => V k' j)
        (by simp [partSum_zero]) (congrFun hV0 j) (fun i => by rw [hcolB, hcolB, partSum_succ]; ring)
      exact congrFun heq k
    · ext i k
      have hrow : IsAltSeq n (fun j => boolToInt (V i.succ j) - boolToInt (V i.castSucc j)) := by
        refine (altSeq_iff_boolPartSum _).mpr ⟨H i, (hH i).1, (hH i).2, fun j => ?_⟩
        have hv := hval i j
        simp only [validVtx, decide_eq_true_eq] at hv
        exact hv
      have hrowB : ∀ k', boolToInt (decide (partSum (fun j => boolToInt (V i.succ j) - boolToInt (V i.castSucc j)) k' = 1)) =
          partSum (fun j => boolToInt (V i.succ j) - boolToInt (V i.castSucc j)) k' := by
        intro k'
        rcases altSeq_partSum_zero_or_one hrow k' with h0 | h1
        · rw [h0]; rfl
        · rw [h1]; rfl
      have heq := boolPartSum_unique
        (p₁ := fun k' => decide (partSum (fun j => boolToInt (V i.succ j) - boolToInt (V i.castSucc j)) k' = 1))
        (p₂ := H i)
        (by simp [partSum_zero]) (hH i).1 (fun j => by
          rw [hrowB, hrowB, partSum_succ]
          have hv := hval i j
          simp only [validVtx, decide_eq_true_eq] at hv
          linarith)
      exact congrFun heq k
  · rintro ⟨M, hM⟩
    apply Subtype.ext
    ext i j
    have hcol : IsAltSeq n (fun r => M r j) :=
      ⟨fun r => hM.1 r j, hM.2.2.1 j, fun i₁ i₂ => hM.2.2.2.2 j i₁ i₂⟩
    have hcolB : ∀ k, boolToInt (decide (partSum (fun r => M r j) k = 1)) =
        partSum (fun r => M r j) k := by
      intro k
      rcases altSeq_partSum_zero_or_one hcol k with h0 | h1
      · rw [h0]; rfl
      · rw [h1]; rfl
    change boolToInt (decide (partSum (fun r => M r j) i.succ = 1)) -
      boolToInt (decide (partSum (fun r => M r j) i.castSucc = 1)) = M i j
    rw [hcolB, hcolB, partSum_succ]
    ring

private lemma Z6_antiTranspose (n : ℕ) (u v : Fin n → K) :
    Z6 n u v = Z6 n (v ∘ Fin.rev) u := by
  rw [Z6_eq_double_sum, Z6_eq_double_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : ((Fin (n + 1) → Fin n → Bool) × (Fin n → Fin (n + 1) → Bool)) ≃
      ((Fin (n + 1) → Fin n → Bool) × (Fin n → Fin (n + 1) → Bool)) :=
    { toFun := fun ⟨V, H⟩ => (fun a b => !(H b (Fin.rev a)), fun a b => V b (Fin.rev a))
      invFun := fun ⟨V', H'⟩ => (fun a b => H' (Fin.rev b) a, fun a b => !(V' (Fin.rev b) a))
      left_inv := fun ⟨V, H⟩ => by
        apply Prod.ext
        · ext a b; simp
        · ext a b; simp
      right_inv := fun ⟨V', H'⟩ => by
        apply Prod.ext
        · ext a b; simp
        · ext a b; simp }
  symm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl (fun ⟨V, H⟩ _ => ?_)
  have hbc :
      ((e (V, H)).1 0 = (fun _ => false) ∧ (e (V, H)).1 (Fin.last n) = (fun _ => true) ∧
        (∀ i : Fin n, (e (V, H)).2 i 0 = false ∧ (e (V, H)).2 i (Fin.last n) = true)) ↔
      (V 0 = (fun _ => false) ∧ V (Fin.last n) = (fun _ => true) ∧
        (∀ i : Fin n, H i 0 = false ∧ H i (Fin.last n) = true)) := by
    simp only [e, Equiv.coe_fn_mk, Fin.rev_zero, Fin.rev_last, funext_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun j => by simpa using (h3 (Fin.rev j)).1,
        fun j => by simpa using (h3 (Fin.rev j)).2,
        fun i => ⟨by simpa using h2 i, by simpa using h1 i⟩⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i => by simp [(h3 i).2], fun i => by simp [(h3 i).1],
        fun j => ⟨h1 (Fin.rev j), h2 (Fin.rev j)⟩⟩
  by_cases hcond : V 0 = (fun _ => false) ∧ V (Fin.last n) = (fun _ => true) ∧
      (∀ i : Fin n, H i 0 = false ∧ H i (Fin.last n) = true)
  · rw [if_pos hcond, if_pos (hbc.mpr hcond)]
    calc (∏ i : Fin n, ∏ j : Fin n,
            vtxWt ((v ∘ Fin.rev) i) (u j) ((e (V, H)).1 i.castSucc j) ((e (V, H)).1 i.succ j)
              ((e (V, H)).2 i j.castSucc) ((e (V, H)).2 i j.succ))
        = ∏ i : Fin n, ∏ j : Fin n,
            vtxWt (u j) (v (Fin.rev i)) (V j.castSucc (Fin.rev i)) (V j.succ (Fin.rev i))
              (H j (Fin.rev i).castSucc) (H j (Fin.rev i).succ) := by
          refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ?_))
          have hrev_cs : Fin.rev i.castSucc = (Fin.rev i).succ := by
            ext; simp [Fin.val_rev]; omega
          have hrev_s : Fin.rev i.succ = (Fin.rev i).castSucc := by
            ext; simp [Fin.val_rev]
          simp only [e, Equiv.coe_fn_mk, Function.comp_apply, hrev_cs, hrev_s]
          exact vtxWt_antiTranspose (u j) (v (Fin.rev i)) (V j.castSucc (Fin.rev i))
            (V j.succ (Fin.rev i)) (H j (Fin.rev i).castSucc) (H j (Fin.rev i).succ)
      _ = ∏ i : Fin n, ∏ j : Fin n,
            vtxWt (u j) (v i) (V j.castSucc i) (V j.succ i) (H j i.castSucc) (H j i.succ) := by
          exact Equiv.prod_comp Fin.revPerm (fun i => ∏ j : Fin n,
            vtxWt (u j) (v i) (V j.castSucc i) (V j.succ i) (H j i.castSucc) (H j i.succ))
      _ = ∏ j : Fin n, ∏ i : Fin n,
            vtxWt (u j) (v i) (V j.castSucc i) (V j.succ i) (H j i.castSucc) (H j i.succ) :=
          Finset.prod_comm
  · have hcond' : ¬ ((e (V, H)).1 0 = (fun _ => false) ∧ (e (V, H)).1 (Fin.last n) = (fun _ => true) ∧
        (∀ i : Fin n, (e (V, H)).2 i 0 = false ∧ (e (V, H)).2 i (Fin.last n) = true)) :=
      fun h => hcond (hbc.mp h)
    simp [hcond, hcond']

private def twoRowMat {n : ℕ} (u₁ u₂ : K) (v : Fin n → K) (N S : Fin n → Bool) :
    Matrix (Bool × Bool) (Bool × Bool) K :=
  ((List.finRange n).map (fun j => colMat u₁ u₂ (v j) (N j) (S j))).prod

private lemma rMat_mul_list_prod (u₁ u₂ : K) (L : List (K × Bool × Bool)) :
    rMat u₁ u₂ * (L.map (fun x => colMat u₁ u₂ x.1 x.2.1 x.2.2)).prod =
      (L.map (fun x => colMat u₂ u₁ x.1 x.2.1 x.2.2)).prod * rMat u₁ u₂ := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
    rw [ybe_matrix u₁ u₂ hd.1 hd.2.1 hd.2.2, Matrix.mul_assoc, ih, ← Matrix.mul_assoc]

private lemma twoRowMat_comm_rMat {n : ℕ} (u₁ u₂ : K) (v : Fin n → K) (N S : Fin n → Bool) :
    rMat u₁ u₂ * twoRowMat u₁ u₂ v N S = twoRowMat u₂ u₁ v N S * rMat u₁ u₂ := by
  unfold twoRowMat
  have h1 :
      (List.finRange n).map (fun j => colMat u₁ u₂ (v j) (N j) (S j)) =
        ((List.finRange n).map (fun j => (v j, N j, S j))).map
          (fun x => colMat u₁ u₂ x.1 x.2.1 x.2.2) := by
    rw [List.map_map]; rfl
  have h2 :
      (List.finRange n).map (fun j => colMat u₂ u₁ (v j) (N j) (S j)) =
        ((List.finRange n).map (fun j => (v j, N j, S j))).map
          (fun x => colMat u₂ u₁ x.1 x.2.1 x.2.2) := by
    rw [List.map_map]; rfl
  rw [h1, h2]
  exact rMat_mul_list_prod u₁ u₂ _

private lemma twoRowMat_entry_symm {n : ℕ} (u₁ u₂ : K) (hneq : tK * u₁ - u₂ ≠ 0)
    (v : Fin n → K) (N S : Fin n → Bool) :
    twoRowMat u₁ u₂ v N S (false, false) (true, true) =
      twoRowMat u₂ u₁ v N S (false, false) (true, true) := by
  have h := congrFun (congrFun (twoRowMat_comm_rMat u₁ u₂ v N S) (false, false)) (true, true)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    rMat, Matrix.of_apply, zero_mul, mul_zero, add_zero, zero_add] at h
  exact mul_left_cancel₀ hneq (by linear_combination h)

private lemma twoRowMat_entry_eq_sum {n : ℕ} (u₁ u₂ : K) (v : Fin n → K)
    (N S : Fin n → Bool) (a b : Bool × Bool) :
    twoRowMat u₁ u₂ v N S a b =
      ∑ M : Fin n → Bool,
        (∑ h₁ : Fin (n + 1) → Bool,
          if h₁ 0 = a.1 ∧ h₁ (Fin.last n) = b.1 then
            ∏ j : Fin n, vtxWt u₁ (v j) (N j) (M j) (h₁ j.castSucc) (h₁ j.succ)
          else 0) *
        (∑ h₂ : Fin (n + 1) → Bool,
          if h₂ 0 = a.2 ∧ h₂ (Fin.last n) = b.2 then
            ∏ j : Fin n, vtxWt u₂ (v j) (M j) (S j) (h₂ j.castSucc) (h₂ j.succ)
          else 0) := by
  induction n generalizing a b with
  | zero =>
    simp only [twoRowMat, List.finRange_zero, List.map_nil, List.prod_nil,
      Matrix.one_apply, Finset.univ_unique, Finset.sum_singleton, Finset.prod_empty,
      Fin.last_zero, Fin.isEmpty', Finset.univ_eq_empty]
    have hsum1 : ∀ x y : Bool,
        (∑ h : Fin 1 → Bool, if h 0 = x ∧ h 0 = y then (1 : K) else 0) =
          if x = y then 1 else 0 := by
      intro x y
      let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
      rw [← Equiv.sum_comp e.symm]
      simp only [e, Equiv.funUnique_symm_apply, Fintype.sum_bool]
      cases x <;> cases y <;> simp
    rw [hsum1 a.1 b.1, hsum1 a.2 b.2]
    rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
    by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2]
  | succ m ih =>
    have hfr : List.finRange (m + 1) = (0 : Fin (m + 1)) :: (List.finRange m).map Fin.succ :=
      List.finRange_succ
    unfold twoRowMat
    rw [hfr, List.map_cons, List.prod_cons, List.map_map]
    change (colMat u₁ u₂ (v 0) (N 0) (S 0) *
        twoRowMat u₁ u₂ (v ∘ Fin.succ) (N ∘ Fin.succ) (S ∘ Fin.succ)) a b = _
    rw [Matrix.mul_apply]
    simp_rw [ih (v ∘ Fin.succ) (N ∘ Fin.succ) (S ∘ Fin.succ)]
    simp only [colMat, Matrix.of_apply]
    let splitM : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun M => (M 0, M ∘ Fin.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun M => by ext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨c, M'⟩ => by ext <;> rfl }
    let splitH : (Fin (m + 2) → Bool) ≃ Bool × (Fin (m + 1) → Bool) :=
      { toFun := fun h => (h 0, h ∘ Fin.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun h => by ext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨c, h'⟩ => by ext <;> rfl }
    rw [← Equiv.sum_comp splitM.symm, Fintype.sum_prod_type]
    have hsplitRow : ∀ (u : K) (a₀ b₀ : Bool) (A B : Fin (m + 1) → Bool),
        (∑ h : Fin (m + 2) → Bool,
          if h 0 = a₀ ∧ h (Fin.last (m + 1)) = b₀ then
            ∏ j : Fin (m + 1), vtxWt u (v j) (A j) (B j) (h j.castSucc) (h j.succ)
          else 0) =
        ∑ x : Bool,
          vtxWt u (v 0) (A 0) (B 0) a₀ x *
            ∑ h' : Fin (m + 1) → Bool,
              if h' 0 = x ∧ h' (Fin.last m) = b₀ then
                ∏ j : Fin m, vtxWt u (v j.succ) (A j.succ) (B j.succ) (h' j.castSucc) (h' j.succ)
              else 0 := by
      intro u a₀ b₀ A B
      rw [← Equiv.sum_comp splitH.symm, Fintype.sum_prod_type]
      have hrewrite :
          (∑ h : Bool, ∑ h' : Fin (m + 1) → Bool,
            if splitH.symm (h, h') 0 = a₀ ∧ splitH.symm (h, h') (Fin.last (m + 1)) = b₀ then
              ∏ j : Fin (m + 1),
                vtxWt u (v j) (A j) (B j) (splitH.symm (h, h') j.castSucc) (splitH.symm (h, h') j.succ)
            else 0) =
          ∑ h₀ : Bool, ∑ h' : Fin (m + 1) → Bool,
            if h₀ = a₀ ∧ h' (Fin.last m) = b₀ then
              vtxWt u (v 0) (A 0) (B 0) h₀ (h' 0) *
                ∏ j : Fin m, vtxWt u (v j.succ) (A j.succ) (B j.succ) (h' j.castSucc) (h' j.succ)
            else 0 := by
        refine Finset.sum_congr rfl (fun h₀ _ => Finset.sum_congr rfl (fun h' _ => ?_))
        have h0 : splitH.symm (h₀, h') 0 = h₀ := rfl
        have hlast : splitH.symm (h₀, h') (Fin.last (m + 1)) = h' (Fin.last m) := by
          rw [← Fin.succ_last m]
          rfl
        rw [h0, hlast, Fin.prod_univ_succ]
        rfl
      rw [hrewrite, Finset.sum_comm]
      have hpick :
          ∀ h' : Fin (m + 1) → Bool,
            (∑ h₀ : Bool,
              if h₀ = a₀ ∧ h' (Fin.last m) = b₀ then
                vtxWt u (v 0) (A 0) (B 0) h₀ (h' 0) *
                  ∏ j : Fin m, vtxWt u (v j.succ) (A j.succ) (B j.succ) (h' j.castSucc) (h' j.succ)
              else 0) =
            ∑ x : Bool,
              vtxWt u (v 0) (A 0) (B 0) a₀ x *
                (if h' 0 = x ∧ h' (Fin.last m) = b₀ then
                  ∏ j : Fin m, vtxWt u (v j.succ) (A j.succ) (B j.succ) (h' j.castSucc) (h' j.succ)
                else 0) := by
        intro h'
        simp only [Fintype.sum_bool]
        cases a₀ <;> cases h' 0 <;> by_cases hlast : h' (Fin.last m) = b₀ <;> simp [hlast]
      simp_rw [hpick]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
    simp_rw [hsplitRow]
    simp only [Fintype.sum_prod_type, splitM, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_succ]
    have hrearr :
        ∀ (F₁ F₂ : Bool → Bool → K) (G₁ G₂ : Bool → (Fin m → Bool) → K),
          (∑ x₁ : Bool, ∑ x₂ : Bool,
            (∑ c : Bool, F₁ c x₁ * F₂ c x₂) * ∑ M' : Fin m → Bool, G₁ x₁ M' * G₂ x₂ M') =
          ∑ c : Bool, ∑ M' : Fin m → Bool,
            (∑ x₁ : Bool, F₁ c x₁ * G₁ x₁ M') * (∑ x₂ : Bool, F₂ c x₂ * G₂ x₂ M') := by
      intro F₁ F₂ G₁ G₂
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc ∑ x₁ : Bool, ∑ x₂ : Bool, ∑ c : Bool, ∑ M' : Fin m → Bool,
            F₁ c x₁ * F₂ c x₂ * (G₁ x₁ M' * G₂ x₂ M')
          = ∑ x₁ : Bool, ∑ c : Bool, ∑ x₂ : Bool, ∑ M' : Fin m → Bool,
              F₁ c x₁ * F₂ c x₂ * (G₁ x₁ M' * G₂ x₂ M') := by
            refine Finset.sum_congr rfl (fun x₁ _ => Finset.sum_comm)
        _ = ∑ c : Bool, ∑ x₁ : Bool, ∑ x₂ : Bool, ∑ M' : Fin m → Bool,
              F₁ c x₁ * F₂ c x₂ * (G₁ x₁ M' * G₂ x₂ M') := Finset.sum_comm
        _ = ∑ c : Bool, ∑ x₁ : Bool, ∑ M' : Fin m → Bool, ∑ x₂ : Bool,
              F₁ c x₁ * F₂ c x₂ * (G₁ x₁ M' * G₂ x₂ M') := by
            refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun x₁ _ => Finset.sum_comm))
        _ = ∑ c : Bool, ∑ M' : Fin m → Bool, ∑ x₁ : Bool, ∑ x₂ : Bool,
              F₁ c x₁ * G₁ x₁ M' * (F₂ c x₂ * G₂ x₂ M') := by
            refine Finset.sum_congr rfl (fun c _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun M' _ =>
              Finset.sum_congr rfl (fun x₁ _ => Finset.sum_congr rfl (fun x₂ _ => by ring)))
    exact hrearr
      (fun c x₁ => vtxWt u₁ (v 0) (N 0) c a.1 x₁)
      (fun c x₂ => vtxWt u₂ (v 0) c (S 0) a.2 x₂)
      (fun x₁ M' => ∑ h₁ : Fin (m + 1) → Bool,
        if h₁ 0 = x₁ ∧ h₁ (Fin.last m) = b.1 then
          ∏ j : Fin m, vtxWt u₁ (v j.succ) (N j.succ) (M' j) (h₁ j.castSucc) (h₁ j.succ)
        else 0)
      (fun x₂ M' => ∑ h₂ : Fin (m + 1) → Bool,
        if h₂ 0 = x₂ ∧ h₂ (Fin.last m) = b.2 then
          ∏ j : Fin m, vtxWt u₂ (v j.succ) (M' j) (S j.succ) (h₂ j.castSucc) (h₂ j.succ)
        else 0)

private lemma twoRow_sum_symm {n : ℕ} (u₁ u₂ : K) (hneq : tK * u₁ - u₂ ≠ 0)
    (v : Fin n → K) (N S : Fin n → Bool) :
    (∑ M : Fin n → Bool, sixVtxRowWt u₁ v N M * sixVtxRowWt u₂ v M S) =
      (∑ M : Fin n → Bool, sixVtxRowWt u₂ v N M * sixVtxRowWt u₁ v M S) := by
  have h1 := twoRowMat_entry_eq_sum u₁ u₂ v N S (false, false) (true, true)
  have h2 := twoRowMat_entry_eq_sum u₂ u₁ v N S (false, false) (true, true)
  have h3 := twoRowMat_entry_symm u₁ u₂ hneq v N S
  unfold sixVtxRowWt
  exact h1.symm.trans (h3.trans h2)

private lemma Z6_swap_adj_rows {n : ℕ} (u v : Fin n → K) (r : Fin n) (hr : r.val + 1 < n)
    (hneq : tK * u r - u ⟨r.val + 1, hr⟩ ≠ 0) :
    Z6 n (u ∘ Equiv.swap r ⟨r.val + 1, hr⟩) v = Z6 n u v := by
  classical
  let r' : Fin n := ⟨r.val + 1, hr⟩
  let midIdx : Fin (n + 1) := r.succ
  have hrr' : r ≠ r' := by intro h; have := congrArg Fin.val h; simp [r'] at this
  have hmid0 : midIdx ≠ 0 := Fin.succ_ne_zero r
  have hmidlast : midIdx ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp [midIdx] at this; omega
  let dropMid : (Fin (n + 1) → Fin n → Bool) ≃
      (Fin n → Bool) × ({k : Fin (n + 1) // k ≠ midIdx} → Fin n → Bool) :=
    { toFun := fun V => (V midIdx, fun k => V k.1)
      invFun := fun p k => if h : k = midIdx then p.1 else p.2 ⟨k, h⟩
      left_inv := fun V => by ext k j; by_cases h : k = midIdx <;> simp [h]
      right_inv := fun ⟨m, g⟩ => by
        ext
        · simp
        · rename_i k j; simp [k.2] }
  have hZ_split : ∀ w : Fin n → K,
      Z6 n w v =
        ∑ g : {k : Fin (n + 1) // k ≠ midIdx} → Fin n → Bool,
          if g ⟨0, hmid0.symm⟩ = (fun _ => false) ∧ g ⟨Fin.last n, hmidlast.symm⟩ = (fun _ => true) then
            let base := dropMid.symm (fun _ => false, g)
            (∏ i ∈ (Finset.univ.erase r).erase r',
              sixVtxRowWt (w i) v (base i.castSucc) (base i.succ)) *
            (∑ M : Fin n → Bool,
              sixVtxRowWt (w r) v (base r.castSucc) M *
              sixVtxRowWt (w r') v M (base r'.succ))
          else 0 := by
    intro w
    unfold Z6
    rw [← Equiv.sum_comp dropMid.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    have hcond : ∀ M : Fin n → Bool,
        (dropMid.symm (M, g) 0 = (fun _ => false) ∧
          dropMid.symm (M, g) (Fin.last n) = (fun _ => true)) ↔
        (g ⟨0, hmid0.symm⟩ = (fun _ => false) ∧
          g ⟨Fin.last n, hmidlast.symm⟩ = (fun _ => true)) := by
      intro M; simp [dropMid, hmid0.symm, hmidlast.symm]
    by_cases hbc : g ⟨0, hmid0.symm⟩ = (fun _ => false) ∧ g ⟨Fin.last n, hmidlast.symm⟩ = (fun _ => true)
    · simp only [hbc, and_self, ite_true]
      let base := dropMid.symm (fun _ => false, g)
      have hterm : ∀ M : Fin n → Bool,
          (if dropMid.symm (M, g) 0 = (fun _ => false) ∧
              dropMid.symm (M, g) (Fin.last n) = (fun _ => true) then
            ∏ i : Fin n, sixVtxRowWt (w i) v
              (dropMid.symm (M, g) i.castSucc) (dropMid.symm (M, g) i.succ)
          else 0) =
          (∏ i ∈ (Finset.univ.erase r).erase r',
            sixVtxRowWt (w i) v (base i.castSucc) (base i.succ)) *
          (sixVtxRowWt (w r) v (base r.castSucc) M *
           sixVtxRowWt (w r') v M (base r'.succ)) := by
        intro M
        rw [if_pos ((hcond M).mpr hbc)]
        have hr'mem : r' ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hrr'.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
          ← Finset.mul_prod_erase (Finset.univ.erase r) _ hr'mem]
        have h1 : dropMid.symm (M, g) r.castSucc = base r.castSucc := by
          have : r.castSucc ≠ midIdx := by intro h; have := congrArg Fin.val h; simp [midIdx] at this
          simp [base, dropMid, this]
        have h2 : dropMid.symm (M, g) r.succ = M := by simp [dropMid, midIdx]
        have h3 : dropMid.symm (M, g) r'.castSucc = M := by
          have : r'.castSucc = midIdx := Fin.ext (by simp [r', midIdx])
          simp [dropMid, this]
        have h4 : dropMid.symm (M, g) r'.succ = base r'.succ := by
          have : r'.succ ≠ midIdx := by intro h; have := congrArg Fin.val h; simp [midIdx, r'] at this
          simp [base, dropMid, this]
        have hprod :
            ∏ i ∈ (Finset.univ.erase r).erase r',
              sixVtxRowWt (w i) v (dropMid.symm (M, g) i.castSucc) (dropMid.symm (M, g) i.succ) =
            ∏ i ∈ (Finset.univ.erase r).erase r',
              sixVtxRowWt (w i) v (base i.castSucc) (base i.succ) := by
          refine Finset.prod_congr rfl (fun i hi => ?_)
          have hir' : i ≠ r' := (Finset.mem_erase.mp hi).1
          have hir : i ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          have hc1 : i.castSucc ≠ midIdx := by
            intro h; apply hir'; exact Fin.ext (by
              have := congrArg Fin.val h; simp [midIdx, r'] at this ⊢; omega)
          have hc2 : i.succ ≠ midIdx := by
            intro h; apply hir; exact Fin.ext (by
              have := congrArg Fin.val h; simp [midIdx] at this ⊢; omega)
          simp [base, dropMid, hc1, hc2]
        rw [h1, h2, h3, h4, hprod]
        ring
      simp_rw [hterm]
      rw [← Finset.mul_sum]
    · simp only [hbc, ite_false]
      apply Finset.sum_eq_zero
      intro M _
      rw [if_neg (fun h => hbc ((hcond M).mp h))]
  rw [hZ_split (u ∘ Equiv.swap r r'), hZ_split u]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  by_cases hbc : g ⟨0, hmid0.symm⟩ = (fun _ => false) ∧ g ⟨Fin.last n, hmidlast.symm⟩ = (fun _ => true)
  · simp only [hbc, and_self, ite_true]
    congr 1
    · refine Finset.prod_congr rfl (fun i hi => ?_)
      have hir' : i ≠ r' := (Finset.mem_erase.mp hi).1
      have hir : i ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hir hir']
    · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact (twoRow_sum_symm (u r) (u r') hneq v _ _).symm
  · simp [hbc]

private lemma Z6_swap_adj_cols {n : ℕ} (u v : Fin n → K) (c : Fin n) (hc : c.val + 1 < n)
    (hneq : tK * v ⟨c.val + 1, hc⟩ - v c ≠ 0) :
    Z6 n u (v ∘ Equiv.swap c ⟨c.val + 1, hc⟩) = Z6 n u v := by
  let c' : Fin n := ⟨c.val + 1, hc⟩
  let r : Fin n := Fin.rev c'
  have hr : r.val + 1 < n := by simp [r, c', Fin.val_rev]; omega
  have hr' : (⟨r.val + 1, hr⟩ : Fin n) = Fin.rev c := by
    ext; simp [r, c', Fin.val_rev]; omega
  have hcomp : (v ∘ Equiv.swap c c') ∘ Fin.rev = (v ∘ Fin.rev) ∘ Equiv.swap r ⟨r.val + 1, hr⟩ := by
    funext i
    simp only [Function.comp_apply, hr']
    by_cases h1 : i = Fin.rev c'
    · subst h1; simp [r]
    · by_cases h2 : i = Fin.rev c
      · subst h2; simp [r]
      · have h1' : Fin.rev i ≠ c' := fun h => h1 (by rw [← h, Fin.rev_rev])
        have h2' : Fin.rev i ≠ c := fun h => h2 (by rw [← h, Fin.rev_rev])
        simp [r, Equiv.swap_apply_of_ne_of_ne h2' h1', Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [Z6_antiTranspose n u (v ∘ Equiv.swap c c'), Z6_antiTranspose n u v, hcomp]
  apply Z6_swap_adj_rows (v ∘ Fin.rev) u r hr
  simp only [Function.comp_apply, hr', r, Fin.rev_rev]
  exact hneq

private lemma sixVtxRowWt_top (n : ℕ) (u₀ : K) (v : Fin (n + 1) → K) (M : Fin (n + 1) → Bool) :
    sixVtxRowWt u₀ v (fun _ => false) M =
      ∑ j₀ : Fin (n + 1),
        if M = (fun j => decide (j = j₀)) then
          (tK - 1) *
            (∏ j : Fin (n + 1) with j < j₀, (tK * u₀ - v j)) *
            (∏ j : Fin (n + 1) with j₀ < j, (tK * v j - u₀))
        else 0 := by
  unfold sixVtxRowWt
  -- For any h with h 0 = false and h (last) = true, the product is 0 unless
  -- h is monotone (step function at some j₀) and M j = decide (j = j₀).
  let stepH (j₀ : Fin (n + 1)) : Fin (n + 2) → Bool := fun k => decide (j₀.val < k.val)
  have hstep_inj : Function.Injective stepH := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := congrFun hab a.succ
      simp [stepH] at this
      have : a.val < b.val := hlt
      omega
    · have := congrFun hab b.succ
      simp [stepH] at this
      have : b.val < a.val := hgt
      omega
  have hstep_bc : ∀ j₀ : Fin (n + 1), stepH j₀ 0 = false ∧ stepH j₀ (Fin.last (n + 1)) = true := by
    intro j₀
    have hlt := j₀.isLt
    exact ⟨by simp [stepH], by simp [stepH]; omega⟩
  have hstep_prod : ∀ j₀ : Fin (n + 1),
      (∏ j : Fin (n + 1), vtxWt u₀ (v j) false (M j) (stepH j₀ j.castSucc) (stepH j₀ j.succ)) =
        if M = (fun j => decide (j = j₀)) then
          (tK - 1) *
            (∏ j : Fin (n + 1) with j < j₀, (tK * u₀ - v j)) *
            (∏ j : Fin (n + 1) with j₀ < j, (tK * v j - u₀))
        else 0 := by
    intro j₀
    by_cases hM : M = (fun j => decide (j = j₀))
    · rw [if_pos hM]
      subst hM
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hat : vtxWt u₀ (v j₀) false (decide (j₀ = j₀)) (stepH j₀ j₀.castSucc) (stepH j₀ j₀.succ) = tK - 1 := by
        simp [stepH, vtxWt]
      rw [hat]
      have hsplit : Finset.univ.erase j₀ =
          (Finset.univ.filter (fun j : Fin (n + 1) => j < j₀)) ∪
          (Finset.univ.filter (fun j : Fin (n + 1) => j₀ < j)) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union,
          Finset.mem_filter]
        exact ne_iff_lt_or_gt (a := j) (b := j₀)
      have hdisj : Disjoint
          (Finset.univ.filter (fun j : Fin (n + 1) => j < j₀))
          (Finset.univ.filter (fun j : Fin (n + 1) => j₀ < j)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_filter, Fin.lt_def] at h1 h2
        omega
      rw [hsplit, Finset.prod_union hdisj, ← mul_assoc]
      congr 1
      · congr 1
        refine Finset.prod_congr rfl (fun j hj => ?_)
        have hlt : j.val < j₀.val := (Finset.mem_filter.mp hj).2
        have hne : j ≠ j₀ := by intro h; subst h; omega
        have h1 : stepH j₀ j.castSucc = false := by simp [stepH, Fin.val_castSucc]; omega
        have h2 : stepH j₀ j.succ = false := by simp [stepH, Fin.val_succ]; omega
        simp [hne, h1, h2, vtxWt]
      · refine Finset.prod_congr rfl (fun j hj => ?_)
        have hgt : j₀.val < j.val := (Finset.mem_filter.mp hj).2
        have hne : j ≠ j₀ := by intro h; subst h; omega
        have h1 : stepH j₀ j.castSucc = true := by simp [stepH, Fin.val_castSucc]; omega
        have h2 : stepH j₀ j.succ = true := by simp [stepH, Fin.val_succ]; omega
        simp [hne, h1, h2, vtxWt]
    · rw [if_neg hM]
      have hex : ∃ j : Fin (n + 1), M j ≠ decide (j = j₀) := by
        by_contra hall
        push Not at hall
        exact hM (funext hall)
      obtain ⟨j, hj⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rcases lt_trichotomy j.val j₀.val with hlt | heq | hgt
      · have hne : j ≠ j₀ := by intro h; subst h; omega
        have h1 : stepH j₀ j.castSucc = false := by simp [stepH]; omega
        have h2 : stepH j₀ j.succ = false := by simp [stepH]; omega
        have hMj : M j = true := by cases hm : M j <;> simp [hm, hne] at hj ⊢
        simp [h1, h2, hMj, vtxWt]
      · have hjeq : j = j₀ := Fin.ext heq
        subst hjeq
        have h1 : stepH j j.castSucc = false := by simp [stepH]
        have h2 : stepH j j.succ = true := by simp [stepH]
        have hMj : M j = false := by cases hm : M j <;> simp [hm] at hj ⊢
        simp [h1, h2, hMj, vtxWt]
      · have hne : j ≠ j₀ := by intro h; subst h; omega
        have h1 : stepH j₀ j.castSucc = true := by simp [stepH]; omega
        have h2 : stepH j₀ j.succ = true := by simp [stepH]; omega
        have hMj : M j = true := by cases hm : M j <;> simp [hm, hne] at hj ⊢
        simp [h1, h2, hMj, vtxWt]
  -- Any h outside the image of stepH contributes 0
  have hout : ∀ h : Fin (n + 2) → Bool, h ∉ Finset.univ.image stepH →
      (if h 0 = false ∧ h (Fin.last (n + 1)) = true then
        ∏ j : Fin (n + 1), vtxWt u₀ (v j) false (M j) (h j.castSucc) (h j.succ)
      else 0) = 0 := by
    intro h hnot
    by_cases hbc : h 0 = false ∧ h (Fin.last (n + 1)) = true
    · rw [if_pos hbc]
      -- If every vertex is nonzero, h must be monotone (never true -> false), hence a stepH!
      by_contra hprod_ne
      have hmono : ∀ j : Fin (n + 1), h j.castSucc = true → h j.succ = true := by
        intro j hcs
        by_contra hs
        have hsf : h j.succ = false := by cases h1 : h j.succ <;> simp [h1] at hs ⊢
        apply hprod_ne
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        cases M j <;> simp [hcs, hsf, vtxWt]
      have hmono_le : ∀ (bv : ℕ) (hbv : bv < n + 2) (a : Fin (n + 2)),
          a.val ≤ bv → h a = true → h ⟨bv, hbv⟩ = true := by
        intro bv
        induction bv with
        | zero =>
          intro hbv a hab ha
          have : a = ⟨0, hbv⟩ := Fin.ext (by dsimp only; omega)
          rw [this] at ha; exact ha
        | succ m ih =>
          intro hbv a hab ha
          by_cases heq : a.val = m + 1
          · have haeq : a = ⟨m + 1, hbv⟩ := Fin.ext heq
            exact haeq ▸ ha
          · have hprev : h ⟨m, by omega⟩ = true := ih (by omega) a (by omega) ha
            exact hmono ⟨m, by omega⟩ hprev
      -- Find minimal k with h k = true
      have hex : ∃ k : ℕ, ∃ hk : k < n + 2, h ⟨k, hk⟩ = true :=
        ⟨n + 1, Nat.lt_succ_self _, hbc.2⟩
      classical
      let k₀ := Nat.find hex
      have hk₀_spec : ∃ hk : k₀ < n + 2, h ⟨k₀, hk⟩ = true := Nat.find_spec hex
      obtain ⟨hk₀_lt, hk₀_true⟩ := hk₀_spec
      have hk₀_pos : 0 < k₀ := by
        by_contra hz
        have h0 : k₀ = 0 := by omega
        have : (⟨k₀, hk₀_lt⟩ : Fin (n + 2)) = 0 := Fin.ext h0
        rw [this, hbc.1] at hk₀_true
        exact Bool.false_ne_true hk₀_true
      let j₀ : Fin (n + 1) := ⟨k₀ - 1, by omega⟩
      apply hnot
      refine Finset.mem_image.mpr ⟨j₀, Finset.mem_univ _, ?_⟩
      ext k
      by_cases hlt : j₀.val < k.val
      · simp only [stepH, hlt, decide_true]
        symm
        exact hmono_le k.val k.isLt ⟨k₀, hk₀_lt⟩ (by dsimp only; simp [j₀] at hlt; omega) hk₀_true
      · simp only [stepH, hlt, decide_false]
        symm
        by_contra ht
        have hkt : h k = true := by cases h1 : h k <;> simp [h1] at ht ⊢
        have hmin : k₀ ≤ k.val := Nat.find_min' hex ⟨k.isLt, hkt⟩
        simp [j₀] at hlt
        omega
    · rw [if_neg hbc]
  have hsub : (Finset.univ.image stepH : Finset (Fin (n + 2) → Bool)) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun h _ hnot => hout h hnot),
    Finset.sum_image (fun a _ b _ hab => hstep_inj hab)]
  refine Finset.sum_congr rfl (fun j₀ _ => ?_)
  rw [if_pos (hstep_bc j₀), hstep_prod j₀]

-- ============================================================================
-- Section 3b: Row-0 Polynomial Degree, Left-True Column Reduction & Z6 Recursion
-- ============================================================================
private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial K) (x : K) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma Z6_poly_u0 (n : ℕ) (u v : Fin (n + 1) → K) :
    ∃ P : Polynomial K, P.natDegree ≤ n ∧
      ∀ x : K, P.eval x = Z6 (n + 1) (Function.update u 0 x) v := by
  let rowPoly (j₀ : Fin (n + 1)) : Polynomial K :=
    Polynomial.C (tK - 1) *
      (∏ j : Fin (n + 1) with j < j₀, (Polynomial.C tK * Polynomial.X - Polynomial.C (v j))) *
      (∏ j : Fin (n + 1) with j₀ < j, (Polynomial.C (tK * v j) - Polynomial.X))
  have hrowDeg : ∀ j₀ : Fin (n + 1), (rowPoly j₀).natDegree ≤ n := by
    intro j₀
    have hdegL :
        (∏ j : Fin (n + 1) with j < j₀,
          (Polynomial.C tK * Polynomial.X - Polynomial.C (v j))).natDegree ≤
          (Finset.univ.filter (fun j : Fin (n + 1) => j < j₀)).card := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have h1 : ∀ j : Fin (n + 1),
          (Polynomial.C tK * Polynomial.X - Polynomial.C (v j)).natDegree ≤ 1 := by
        intro j
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        rw [Polynomial.natDegree_C]
        refine max_le ?_ (Nat.zero_le 1)
        exact (Polynomial.natDegree_mul_le).trans (by simp [Polynomial.natDegree_C, Polynomial.natDegree_X])
      exact (Finset.sum_le_sum (fun j _ => h1 j)).trans (by simp)
    have hdegR :
        (∏ j : Fin (n + 1) with j₀ < j,
          (Polynomial.C (tK * v j) - Polynomial.X)).natDegree ≤
          (Finset.univ.filter (fun j : Fin (n + 1) => j₀ < j)).card := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have h1 : ∀ j : Fin (n + 1), (Polynomial.C (tK * v j) - Polynomial.X).natDegree ≤ 1 := by
        intro j
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
        decide
      exact (Finset.sum_le_sum (fun j _ => h1 j)).trans (by simp)
    have hcardSum :
        (Finset.univ.filter (fun j : Fin (n + 1) => j < j₀)).card +
        (Finset.univ.filter (fun j : Fin (n + 1) => j₀ < j)).card = n := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun j : Fin (n + 1) => j < j₀))
          (Finset.univ.filter (fun j : Fin (n + 1) => j₀ < j)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_filter, Fin.lt_def] at h1 h2
        omega
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion :
          (Finset.univ.filter (fun j : Fin (n + 1) => j < j₀)) ∪
          (Finset.univ.filter (fun j : Fin (n + 1) => j₀ < j)) = Finset.univ.erase j₀ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true]
        exact (ne_iff_lt_or_gt (a := j) (b := j₀)).symm
      rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
      omega
    unfold rowPoly
    refine (Polynomial.natDegree_mul_le).trans ?_
    refine le_trans (Nat.add_le_add Polynomial.natDegree_mul_le hdegR) ?_
    rw [Polynomial.natDegree_C, zero_add]
    omega
  let tailWt (V : Fin (n + 2) → Fin (n + 1) → Bool) : K :=
    ∏ i : Fin n, sixVtxRowWt (u i.succ) v (V i.succ.castSucc) (V i.succ.succ)
  let P : Polynomial K :=
    ∑ V : Fin (n + 2) → Fin (n + 1) → Bool,
      if V 0 = (fun _ => false) ∧ V (Fin.last (n + 1)) = (fun _ => true) then
        ∑ j₀ : Fin (n + 1),
          if V (0 : Fin (n + 1)).succ = (fun j => decide (j = j₀)) then
            rowPoly j₀ * Polynomial.C (tailWt V)
          else 0
      else 0
  refine ⟨P, ?_, ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun V _ => ?_⟩
    dsimp only [Function.comp_apply]
    by_cases hV : V 0 = (fun _ => false) ∧ V (Fin.last (n + 1)) = (fun _ => true)
    · rw [if_pos hV]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le n, fun j₀ _ => ?_⟩
      dsimp only [Function.comp_apply]
      by_cases hM : V (0 : Fin (n + 1)).succ = (fun j => decide (j = j₀))
      · rw [if_pos hM]
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, add_zero]
        exact hrowDeg j₀
      · rw [if_neg hM]; simp
    · rw [if_neg hV]; simp
  · intro x
    unfold P Z6
    rw [poly_eval_sum]
    refine Finset.sum_congr rfl (fun V _ => ?_)
    by_cases hV : V 0 = (fun _ => false) ∧ V (Fin.last (n + 1)) = (fun _ => true)
    · rw [if_pos hV, if_pos hV, Fin.prod_univ_succ]
      simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
      have h0 : V (0 : Fin (n + 1)).castSucc = (fun _ => false) := hV.1
      rw [h0, sixVtxRowWt_top]
      rw [poly_eval_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j₀ _ => ?_)
      by_cases hM : V (0 : Fin (n + 1)).succ = (fun j => decide (j = j₀))
      · rw [if_pos hM, if_pos hM]
        simp [rowPoly, tailWt, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
          Polynomial.eval_C, Polynomial.eval_X]
      · rw [if_neg hM, if_neg hM, Polynomial.eval_zero, zero_mul]
    · rw [if_neg hV, if_neg hV, Polynomial.eval_zero]

private lemma sixVtxRowWt_left_true {n : ℕ} (u : K) (v : Fin (n + 1) → K)
    (N S : Fin (n + 1) → Bool) (hN0 : N 0 = true) :
    sixVtxRowWt u v N S =
      if S 0 = true then
        (tK * v 0 - u) * sixVtxRowWt u (v ∘ Fin.succ) (N ∘ Fin.succ) (S ∘ Fin.succ)
      else 0 := by
  unfold sixVtxRowWt
  let splitH : (Fin (n + 2) → Bool) ≃ Bool × (Fin (n + 1) → Bool) :=
    { toFun := fun h => (h 0, h ∘ Fin.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun h => by ext i; refine Fin.cases rfl (fun _ => rfl) i
      right_inv := fun ⟨c, h'⟩ => by ext <;> rfl }
  rw [← Equiv.sum_comp splitH.symm, Fintype.sum_prod_type]
  have hrewrite :
      (∑ h₀ : Bool, ∑ h' : Fin (n + 1) → Bool,
        if splitH.symm (h₀, h') 0 = false ∧ splitH.symm (h₀, h') (Fin.last (n + 1)) = true then
          ∏ j : Fin (n + 1),
            vtxWt u (v j) (N j) (S j) (splitH.symm (h₀, h') j.castSucc) (splitH.symm (h₀, h') j.succ)
        else 0) =
      ∑ h' : Fin (n + 1) → Bool,
        if h' (Fin.last n) = true then
          vtxWt u (v 0) (N 0) (S 0) false (h' 0) *
            ∏ j : Fin n, vtxWt u (v j.succ) (N j.succ) (S j.succ) (h' j.castSucc) (h' j.succ)
        else 0 := by
    rw [Fintype.sum_bool]
    have htrue :
        (∑ h' : Fin (n + 1) → Bool,
          if splitH.symm (true, h') 0 = false ∧ splitH.symm (true, h') (Fin.last (n + 1)) = true then
            ∏ j : Fin (n + 1),
              vtxWt u (v j) (N j) (S j) (splitH.symm (true, h') j.castSucc) (splitH.symm (true, h') j.succ)
          else 0) = 0 := by
      apply Finset.sum_eq_zero; intro h' _; simp [splitH]
    rw [htrue, zero_add]
    refine Finset.sum_congr rfl (fun h' _ => ?_)
    have h0 : splitH.symm (false, h') 0 = false := rfl
    have hlast : splitH.symm (false, h') (Fin.last (n + 1)) = h' (Fin.last n) := by
      rw [← Fin.succ_last n]; rfl
    rw [h0, hlast, Fin.prod_univ_succ]
    simp only [true_and]
    rfl
  rw [hrewrite]
  by_cases hS0 : S 0 = true
  · rw [if_pos hS0, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun h' _ => ?_)
    cases hh0 : h' 0
    · by_cases hlast : h' (Fin.last n) = true
      · simp [hN0, hS0, hh0, hlast, vtxWt, Function.comp_apply]
      · simp [hlast]
    · by_cases hlast : h' (Fin.last n) = true
      · simp [hN0, hS0, hh0, hlast, vtxWt]
      · simp [hlast]
  · rw [if_neg hS0]
    have hS0f : S 0 = false := by cases h : S 0 <;> simp [h] at hS0 ⊢
    apply Finset.sum_eq_zero
    intro h' _
    by_cases hlast : h' (Fin.last n) = true
    · rw [if_pos hlast]
      cases hh0 : h' 0 <;> simp [hN0, hS0f, hh0, vtxWt]
    · rw [if_neg hlast]

private lemma Z6_rec_at_tK2 (n : ℕ) (u v : Fin (n + 1) → K) :
    Z6 (n + 1) (Function.update u 0 (tK ^ 2 * v 0)) v =
      (tK - 1) * (-tK) ^ n *
        (∏ i : Fin n, (u i.succ - tK * v 0)) *
        (∏ j : Fin n, (v j.succ - tK * v 0)) *
        Z6 n (u ∘ Fin.succ) (v ∘ Fin.succ) := by
  -- Split V : Fin (n + 2) → Fin (n + 1) → Bool into (V 0, col0_rest, V_sub)
  let splitV : (Fin (n + 2) → Fin (n + 1) → Bool) ≃
      (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) × (Fin (n + 1) → Fin n → Bool) :=
    { toFun := fun V => (V 0, fun k => V k.succ 0, fun k j => V k.succ j.succ)
      invFun := fun ⟨v0, c0, V'⟩ k =>
        Fin.cases v0 (fun k' => Fin.cons (c0 k') (V' k')) k
      left_inv := fun V => by
        ext k j
        refine Fin.cases rfl (fun k' => ?_) k
        refine Fin.cases rfl (fun j' => rfl) j
      right_inv := fun ⟨v0, c0, V'⟩ => by
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · ext k'; rfl
        · ext k' j'; rfl }
  unfold Z6
  rw [← Equiv.sum_comp splitV.symm]
  simp_rw [Fintype.sum_prod_type]
  -- Only v0 = fun _ => false survives
  have hv0 :
      (∑ v0 : Fin (n + 1) → Bool, ∑ c0 : Fin (n + 1) → Bool, ∑ V' : Fin (n + 1) → Fin n → Bool,
        if splitV.symm (v0, c0, V') 0 = (fun _ => false) ∧
           splitV.symm (v0, c0, V') (Fin.last (n + 1)) = (fun _ => true) then
          ∏ i : Fin (n + 1),
            sixVtxRowWt (Function.update u 0 (tK ^ 2 * v 0) i) v
              (splitV.symm (v0, c0, V') i.castSucc) (splitV.symm (v0, c0, V') i.succ)
        else 0) =
      ∑ c0 : Fin (n + 1) → Bool, ∑ V' : Fin (n + 1) → Fin n → Bool,
        if c0 (Fin.last n) = true ∧ V' (Fin.last n) = (fun _ => true) then
          sixVtxRowWt (tK ^ 2 * v 0) v (fun _ => false) (Fin.cons (c0 0) (V' 0)) *
            ∏ i : Fin n, sixVtxRowWt (u i.succ) v
              (Fin.cons (c0 i.castSucc) (V' i.castSucc))
              (Fin.cons (c0 i.succ) (V' i.succ))
        else 0 := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · refine Finset.sum_congr rfl (fun c0 _ => Finset.sum_congr rfl (fun V' _ => ?_))
      have h0 : splitV.symm (fun _ => false, c0, V') 0 = (fun _ => false) := rfl
      have hlast_iff :
          splitV.symm (fun _ => false, c0, V') (Fin.last (n + 1)) = (fun _ => true) ↔
          (c0 (Fin.last n) = true ∧ V' (Fin.last n) = (fun _ => true)) := by
        rw [← Fin.succ_last n]
        change Fin.cons (c0 (Fin.last n)) (V' (Fin.last n)) = (fun _ => true) ↔ _
        constructor
        · intro h
          exact ⟨congrFun h 0, funext (fun j => congrFun h j.succ)⟩
        · rintro ⟨h1, h2⟩
          ext j
          refine Fin.cases h1 (fun j' => congrFun h2 j') j
      by_cases hbc : c0 (Fin.last n) = true ∧ V' (Fin.last n) = (fun _ => true)
      · rw [if_pos ⟨h0, hlast_iff.mpr hbc⟩, if_pos hbc, Fin.prod_univ_succ]
        simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
        rfl
      · rw [if_neg (fun h => hbc (hlast_iff.mp h.2)), if_neg hbc]
    · intro v0 _ hv0ne
      apply Finset.sum_eq_zero; intro c0 _
      apply Finset.sum_eq_zero; intro V' _
      have : splitV.symm (v0, c0, V') 0 = v0 := rfl
      rw [if_neg (fun h => hv0ne (this.symm.trans h.1))]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hv0]
  -- Evaluate row 0 at tK^2 * v 0: only j₀ = 0 survives, forcing c0 0 = true and V' 0 = false!
  have hrow0 : ∀ (c0 : Fin (n + 1) → Bool) (V' : Fin (n + 1) → Fin n → Bool),
      sixVtxRowWt (tK ^ 2 * v 0) v (fun _ => false) (Fin.cons (c0 0) (V' 0)) =
        if c0 0 = true ∧ V' 0 = (fun _ => false) then
          (tK - 1) * tK ^ n * ∏ j : Fin n, (v j.succ - tK * v 0)
        else 0 := by
    intro c0 V'
    rw [sixVtxRowWt_top]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · have hiff : Fin.cons (c0 0) (V' 0) = (fun j : Fin (n + 1) => decide (j = 0)) ↔
          (c0 0 = true ∧ V' 0 = (fun _ => false)) := by
        constructor
        · intro h
          refine ⟨by simpa using congrFun h 0, funext (fun j => ?_)⟩
          have hj := congrFun h j.succ
          simpa [Fin.succ_ne_zero] using hj
        · rintro ⟨h1, h2⟩
          ext j
          refine Fin.cases (by simpa using h1) (fun j' => ?_) j
          simpa [Fin.succ_ne_zero] using congrFun h2 j'
      by_cases hc : c0 0 = true ∧ V' 0 = (fun _ => false)
      · rw [if_pos (hiff.mpr hc), if_pos hc]
        have hemp : Finset.univ.filter (fun j : Fin (n + 1) => j < 0) = ∅ := by
          ext j; simp
        rw [hemp, Finset.prod_empty, mul_one]
        have hgt : Finset.univ.filter (fun j : Fin (n + 1) => (0 : Fin (n + 1)) < j) =
            Finset.univ.image Fin.succ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          refine Fin.cases (by simp) (fun j' => by simp) j
        rw [hgt, Finset.prod_image (fun a _ b _ h => Fin.succ_injective _ h)]
        have hfac :
            ∏ j : Fin n, (tK * v j.succ - tK ^ 2 * v 0) =
              tK ^ n * ∏ j : Fin n, (v j.succ - tK * v 0) := by
          have : ∀ j : Fin n, tK * v j.succ - tK ^ 2 * v 0 = tK * (v j.succ - tK * v 0) := by
            intro j; ring
          simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hfac]
        ring
      · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
    · intro j₀ _ hj₀
      by_cases hM : Fin.cons (c0 0) (V' 0) = (fun j => decide (j = j₀))
      · rw [if_pos hM]
        have h0lt : (0 : Fin (n + 1)) < j₀ := Fin.pos_of_ne_zero hj₀
        have hzero : ∏ j : Fin (n + 1) with j < j₀, (tK * (tK ^ 2 * v 0) - v j) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0lt⟩) ?_
          calc tK * (tK ^ 2 * v 0) - v 0 = (tK ^ 3 - 1) * v 0 := by ring
            _ = 0 := by rw [tK_cube, sub_self, zero_mul]
        rw [hzero, mul_zero, zero_mul]
      · rw [if_neg hM]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hrow0]
  -- Now only c0 = (fun _ => true) survives by sixVtxRowWt_left_true!
  have hc0_only :
      ∀ (c0 : Fin (n + 1) → Bool) (V' : Fin (n + 1) → Fin n → Bool),
        c0 ≠ (fun _ => true) →
        (if c0 (Fin.last n) = true ∧ V' (Fin.last n) = (fun _ => true) then
          (if c0 0 = true ∧ V' 0 = (fun _ => false) then
            (tK - 1) * tK ^ n * ∏ j : Fin n, (v j.succ - tK * v 0)
          else 0) *
            ∏ i : Fin n, sixVtxRowWt (u i.succ) v
              (Fin.cons (c0 i.castSucc) (V' i.castSucc))
              (Fin.cons (c0 i.succ) (V' i.succ))
        else 0) = 0 := by
    intro c0 V' hne
    by_cases h1 : c0 (Fin.last n) = true ∧ V' (Fin.last n) = (fun _ => true)
    · rw [if_pos h1]
      by_cases h2 : c0 0 = true ∧ V' 0 = (fun _ => false)
      · rw [if_pos h2]
        -- Since c0 0 = true and c0 ≠ all-true, there is a minimal k with c0 k = false;
        -- its predecessor i has c0 i.castSucc = true and c0 i.succ = false!
        have hex : ∃ k : ℕ, ∃ hk : k < n + 1, c0 ⟨k, hk⟩ = false := by
          by_contra hall
          push Not at hall
          apply hne
          ext k
          cases hc : c0 k
          · exact (hall k.val k.isLt hc).elim
          · rfl
        classical
        let k₀ := Nat.find hex
        obtain ⟨hk₀_lt, hk₀_f⟩ := Nat.find_spec hex
        have hk₀_pos : 0 < k₀ := by
          by_contra hz
          have : (⟨k₀, hk₀_lt⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp; omega)
          rw [this, h2.1] at hk₀_f
          cases hk₀_f
        let i₀ : Fin n := ⟨k₀ - 1, by omega⟩
        have hi₀_cs : c0 i₀.castSucc = true := by
          have hlt : i₀.castSucc.val < k₀ := by simp [i₀]; omega
          have hnot := Nat.find_min hex hlt
          push Not at hnot
          cases hc : c0 i₀.castSucc
          · exact (hnot i₀.castSucc.isLt hc).elim
          · rfl
        have hi₀_s : c0 i₀.succ = false := by
          have : i₀.succ = ⟨k₀, hk₀_lt⟩ := Fin.ext (by simp [i₀]; omega)
          rw [this]; exact hk₀_f
        have hprod0 :
            ∏ i : Fin n, sixVtxRowWt (u i.succ) v
              (Fin.cons (c0 i.castSucc) (V' i.castSucc))
              (Fin.cons (c0 i.succ) (V' i.succ)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          rw [sixVtxRowWt_left_true (hN0 := by simpa using hi₀_cs)]
          simp [hi₀_s]
        rw [hprod0, mul_zero]
      · rw [if_neg h2, zero_mul]
    · rw [if_neg h1]
  rw [Finset.sum_eq_single (fun _ => true)]
  · -- c0 = fun _ => true!
    have hprod_all : ∀ V' : Fin (n + 1) → Fin n → Bool,
        (∏ i : Fin n, sixVtxRowWt (u i.succ) v
          (Fin.cons true (V' i.castSucc)) (Fin.cons true (V' i.succ))) =
        ((-1 : K) ^ n * ∏ i : Fin n, (u i.succ - tK * v 0)) *
          ∏ i : Fin n, sixVtxRowWt (u i.succ) (v ∘ Fin.succ) (V' i.castSucc) (V' i.succ) := by
      intro V'
      have hstep : ∀ i : Fin n,
          sixVtxRowWt (u i.succ) v (Fin.cons true (V' i.castSucc)) (Fin.cons true (V' i.succ)) =
            ((-1 : K) * (u i.succ - tK * v 0)) *
              sixVtxRowWt (u i.succ) (v ∘ Fin.succ) (V' i.castSucc) (V' i.succ) := by
        intro i
        rw [sixVtxRowWt_left_true (hN0 := rfl)]
        simp only [Fin.cons_zero, ↓reduceIte]
        have hcomp1 : (Fin.cons true (V' i.castSucc) ∘ Fin.succ) = V' i.castSucc := by
          ext j; rfl
        have hcomp2 : (Fin.cons true (V' i.succ) ∘ Fin.succ) = V' i.succ := by
          ext j; rfl
        rw [hcomp1, hcomp2]
        ring
      simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hbody : ∀ V' : Fin (n + 1) → Fin n → Bool,
        (if (true = true) ∧ V' (Fin.last n) = (fun _ => true) then
          (if (true = true) ∧ V' 0 = (fun _ => false) then
            (tK - 1) * tK ^ n * ∏ j : Fin n, (v j.succ - tK * v 0)
          else 0) *
            ∏ i : Fin n, sixVtxRowWt (u i.succ) v
              (Fin.cons true (V' i.castSucc)) (Fin.cons true (V' i.succ))
        else 0) =
        ((tK - 1) * (-tK) ^ n *
          (∏ i : Fin n, (u i.succ - tK * v 0)) *
          (∏ j : Fin n, (v j.succ - tK * v 0))) *
        (if V' 0 = (fun _ => false) ∧ V' (Fin.last n) = (fun _ => true) then
          ∏ i : Fin n, sixVtxRowWt (u i.succ) (v ∘ Fin.succ) (V' i.castSucc) (V' i.succ)
        else 0) := by
      intro V'
      by_cases h1 : V' (Fin.last n) = (fun _ => true) <;>
        by_cases h2 : V' 0 = (fun _ => false)
      · simp only [h1, h2, and_self, ite_true, hprod_all V']
        rw [show (-tK : K) ^ n = (-1 : K) ^ n * tK ^ n by rw [← mul_pow]; ring_nf]
        ring
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    exact (Finset.sum_congr rfl (fun V' _ => hbody V')).trans (by rw [← Finset.mul_sum]; rfl)
  · intro c0 _ hc0
    apply Finset.sum_eq_zero
    intro V' _
    exact hc0_only c0 V' hc0
  · intro h; exact (h (Finset.mem_univ _)).elim

-- Move column j to index 0 via j adjacent swaps
private def moveFront {n : ℕ} : (m : ℕ) → m < n + 1 → Equiv.Perm (Fin (n + 1))
  | 0, _ => Equiv.refl _
  | m + 1, hm =>
    (moveFront m (by omega)).trans (Equiv.swap ⟨m, by omega⟩ ⟨m + 1, hm⟩)

private lemma moveFront_zero {n : ℕ} (m : ℕ) (hm : m < n + 1) :
    moveFront m hm 0 = ⟨m, hm⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [moveFront, ih]

private lemma Z6_moveFront {n : ℕ} (u : Fin (n + 1) → K) (vq : Fin (n + 1) → ℚ)
    (hvq : ∀ j, vq j ≠ 0) (m : ℕ) (hm : m < n + 1) :
    Z6 (n + 1) u ((ofQ ∘ vq) ∘ moveFront m hm) = Z6 (n + 1) u (ofQ ∘ vq) := by
  induction m generalizing vq with
  | zero => rfl
  | succ m ih =>
    have h1 : Z6 (n + 1) u ((ofQ ∘ (vq ∘ Equiv.swap ⟨m, by omega⟩ ⟨m + 1, hm⟩)) ∘
        moveFront m (by omega)) =
      Z6 (n + 1) u (ofQ ∘ (vq ∘ Equiv.swap ⟨m, by omega⟩ ⟨m + 1, hm⟩)) :=
      ih _ (fun j => hvq _) (by omega)
    have h2 : Z6 (n + 1) u ((ofQ ∘ vq) ∘ Equiv.swap ⟨m, by omega⟩ ⟨m + 1, hm⟩) =
        Z6 (n + 1) u (ofQ ∘ vq) :=
      Z6_swap_adj_cols u (ofQ ∘ vq) ⟨m, by omega⟩ hm
        (tK_mul_ofQ_sub_ofQ_ne_zero (hvq ⟨m + 1, hm⟩))
    exact h1.trans h2

-- ============================================================================
-- Section 4: Schur Alternant D_n, Vandermonde Delta_n, and Main Identity
-- ============================================================================
private def mu (c : ℕ) : ℕ := 3 * (c / 2) + c % 2

private lemma mu_add_two (c : ℕ) : mu (c + 2) = mu c + 3 := by
  unfold mu; omega

private lemma mu_strictMono : StrictMono mu := by
  intro a b hab
  unfold mu; omega

private def joinVec {n : ℕ} {α : Type*} (u v : Fin n → α) : Fin (2 * n) → α :=
  fun r => if h : r.val < n then u ⟨r.val, h⟩ else v ⟨r.val - n, by omega⟩

private lemma joinVec_ofQ {n : ℕ} (uq vq : Fin n → ℚ) (r : Fin (2 * n)) :
    joinVec (ofQ ∘ uq) (ofQ ∘ vq) r = ofQ (joinVec uq vq r) := by
  unfold joinVec; split_ifs <;> rfl

private lemma joinVec_lt {n : ℕ} {α : Type*} (u v : Fin n → α) (r : Fin (2 * n)) (h : r.val < n) :
    joinVec u v r = u ⟨r.val, h⟩ := dif_pos h

private lemma joinVec_ge {n : ℕ} {α : Type*} (u v : Fin n → α) (r : Fin (2 * n)) (h : ¬ r.val < n) :
    joinVec u v r = v ⟨r.val - n, by omega⟩ := dif_neg h

private lemma ioi_eq_filter {m : ℕ} (i : Fin m) :
    Finset.Ioi i = Finset.univ.filter (fun j : Fin m => i < j) := by
  ext j; simp

private def joinPair {n : ℕ} (a b : K) (w : Fin (2 * n) → K) : Fin (2 * (n + 1)) → K :=
  fun r =>
    if h0 : r.val = 0 then a
    else if h1 : r.val = 1 then b
    else w ⟨r.val - 2, by omega⟩

private def Delta (n : ℕ) (z : Fin (2 * n) → K) : K :=
  (Matrix.vandermonde z).det

private def Dmat (n : ℕ) (z : Fin (2 * n) → K) : Matrix (Fin (2 * n)) (Fin (2 * n)) K :=
  Matrix.of fun r c => z r ^ mu c.val

private def Ddet (n : ℕ) (z : Fin (2 * n) → K) : K :=
  (Dmat n z).det

private def constC (n : ℕ) : K :=
  (tK - 1) ^ n * (-tK) ^ (n * (n - 1) / 2)

private lemma constC_succ (n : ℕ) :
    constC (n + 1) = (tK - 1) * (-tK) ^ n * constC n := by
  unfold constC
  have hexp : (n + 1) * n / 2 = n + n * (n - 1) / 2 := by
    cases n with
    | zero => simp
    | succ m =>
      have : (m + 1 + 1) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by ring
      rw [Nat.add_sub_cancel, this, Nat.mul_add_div (by decide)]
  rw [Nat.add_sub_cancel, hexp, pow_succ, pow_add]
  ring

private lemma Delta_perm {n : ℕ} (z : Fin (2 * n) → K) (σ : Equiv.Perm (Fin (2 * n))) :
    Delta n (z ∘ σ) = (Equiv.Perm.sign σ : K) * Delta n z := by
  unfold Delta
  have h : Matrix.vandermonde (z ∘ σ) = (Matrix.vandermonde z).submatrix σ id := by
    funext r c; simp [Matrix.vandermonde]
  rw [h, Matrix.det_permute]

private lemma Ddet_perm {n : ℕ} (z : Fin (2 * n) → K) (σ : Equiv.Perm (Fin (2 * n))) :
    Ddet n (z ∘ σ) = (Equiv.Perm.sign σ : K) * Ddet n z := by
  unfold Ddet Dmat
  have h : (Matrix.of fun (r c : Fin (2 * n)) => (z ∘ σ) r ^ mu c.val) =
      (Matrix.of fun (r c : Fin (2 * n)) => z r ^ mu c.val).submatrix σ id := by
    funext r c; simp
  rw [h, Matrix.det_permute]

private lemma Delta_joinPair (n : ℕ) (a b : K) (w : Fin (2 * n) → K) :
    Delta (n + 1) (joinPair a b w) =
      (b - a) * (∏ r : Fin (2 * n), (w r - a) * (w r - b)) * Delta n w := by
  unfold Delta
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde]
  simp_rw [ioi_eq_filter]
  -- Peel i = 0 and i = 1 from Fin (2 * (n + 1))
  have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  let e1 : Fin (2 * (n + 1)) ≃ Fin ((2 * n + 1) + 1) := finCongr h2n
  -- Direct Fin.prod_univ_succ twice via finCongr!
  have hstep : ∀ (m : ℕ) (z : Fin (m + 1) → K),
      (∏ i : Fin (m + 1), ∏ j : Fin (m + 1) with i < j, (z j - z i)) =
        (∏ j : Fin m, (z j.succ - z 0)) *
        (∏ i : Fin m, ∏ j : Fin m with i < j, (z j.succ - z i.succ)) := by
    intro m z
    rw [Fin.prod_univ_succ]
    congr 1
    · have hgt : Finset.univ.filter (fun j : Fin (m + 1) => (0 : Fin (m + 1)) < j) =
          Finset.univ.image Fin.succ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine Fin.cases (by simp) (fun j' => by simp) j
      rw [hgt, Finset.prod_image (fun x _ y _ h => Fin.succ_injective _ h)]
    · refine Finset.prod_congr rfl (fun i _ => ?_)
      have hgt : Finset.univ.filter (fun j : Fin (m + 1) => i.succ < j) =
          (Finset.univ.filter (fun j : Fin m => i < j)).image Fin.succ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine Fin.cases (by simp) (fun j' => ?_) j
        simp [Fin.succ_lt_succ_iff]
      rw [hgt, Finset.prod_image (fun x _ y _ h => Fin.succ_injective _ h)]
  let z' : Fin (2 * n + 1 + 1) → K := fun r => joinPair a b w ⟨r.val, by omega⟩
  have heq : (∏ i : Fin (2 * (n + 1)), ∏ j : Fin (2 * (n + 1)) with i < j,
        (joinPair a b w j - joinPair a b w i)) =
      (∏ i : Fin (2 * n + 1 + 1), ∏ j : Fin (2 * n + 1 + 1) with i < j, (z' j - z' i)) := by
    rw [← Equiv.prod_comp e1.symm]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have hf : Finset.univ.filter (fun j : Fin (2 * (n + 1)) => e1.symm i < j) =
        (Finset.univ.filter (fun j : Fin (2 * n + 1 + 1) => i < j)).image e1.symm := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      have he1_val : ∀ x : Fin (2 * (n + 1)), (e1 x).val = x.val := fun _ => rfl
      have he1s_val : ∀ x : Fin (2 * n + 1 + 1), (e1.symm x).val = x.val := fun _ => rfl
      constructor
      · intro h
        refine ⟨e1 j, ?_, by simp⟩
        rw [Fin.lt_def] at h ⊢
        rw [he1s_val] at h
        rw [he1_val]
        exact h
      · rintro ⟨j', hj', rfl⟩
        rw [Fin.lt_def] at hj' ⊢
        rw [he1s_val, he1s_val]
        exact hj'
    rw [hf, Finset.prod_image (fun x _ y _ h => e1.symm.injective h)]
    rfl
  have hstep2 := hstep (2 * n) (z' ∘ Fin.succ)
  dsimp only [Function.comp_apply] at hstep2
  rw [heq, hstep (2 * n + 1) z', hstep2, Fin.prod_univ_succ]
  have hz0 : z' 0 = a := rfl
  have hz1 : z' (0 : Fin (2 * n + 1)).succ = b := rfl
  have hz2 : ∀ r : Fin (2 * n), z' r.succ.succ = w r := by
    intro r
    simp [z', joinPair]
  simp only [Function.comp_apply, hz0, hz1, hz2]
  rw [Finset.prod_mul_distrib]
  ring

private lemma Ddet_joinPair (n : ℕ) (v₀ : K) (w : Fin (2 * n) → K) :
    Ddet (n + 1) (joinPair (tK ^ 2 * v₀) v₀ w) =
      (1 - tK ^ 2) * v₀ * (∏ r : Fin (2 * n), (w r ^ 3 - v₀ ^ 3)) * Ddet n w := by
  let z := joinPair (tK ^ 2 * v₀) v₀ w
  let U : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) K :=
    Matrix.of fun r c =>
      if r = c then 1
      else if r.val + 2 = c.val then -v₀ ^ 3
      else 0
  have hU_tri : U.BlockTriangular id := by
    intro r c hlt
    have hne : r ≠ c := ne_of_gt hlt
    have h2 : r.val + 2 ≠ c.val := by have : c.val < r.val := hlt; omega
    simp [U, hne, h2]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_upperTriangular hU_tri]
    refine Finset.prod_eq_one (fun i _ => ?_)
    simp [U]
  have hmul : (Dmat (n + 1) z * U).det = Ddet (n + 1) z := by
    rw [Matrix.det_mul, hU_det, mul_one]; rfl
  rw [← hmul]
  let M := Dmat (n + 1) z * U
  have hM_entry : ∀ r c : Fin (2 * (n + 1)),
      M r c = if h : c.val < 2 then z r ^ c.val
              else (z r ^ 3 - v₀ ^ 3) * z r ^ mu (c.val - 2) := by
    intro r c
    change (∑ k : Fin (2 * (n + 1)), z r ^ mu k.val * U k c) = _
    by_cases hc : c.val < 2
    · rw [dif_pos hc]
      rw [Finset.sum_eq_single c]
      · have hmu : mu c.val = c.val := by unfold mu; omega
        simp [U, hmu]
      · intro k _ hkc
        have h2 : k.val + 2 ≠ c.val := by omega
        simp [U, hkc, h2]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [dif_neg hc]
      let c' : Fin (2 * (n + 1)) := ⟨c.val - 2, by omega⟩
      have hcc' : c' ≠ c := by intro h; have := congrArg Fin.val h; simp [c'] at this; omega
      have hsum :
          (∑ k : Fin (2 * (n + 1)), z r ^ mu k.val * U k c) =
            z r ^ mu c.val * U c c + z r ^ mu c'.val * U c' c := by
        have hsub : ({c, c'} : Finset (Fin (2 * (n + 1)))) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hcc'.symm]
        · intro k _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
          push Not at hnot
          have h2 : k.val + 2 ≠ c.val := by
            intro heq; apply hnot.2; exact Fin.ext (by simp [c']; omega)
          simp [U, hnot.1, h2]
      rw [hsum]
      have hUc : U c c = 1 := by simp [U]
      have hUc' : U c' c = -v₀ ^ 3 := by
        have : c'.val + 2 = c.val := by simp [c']; omega
        simp [U, hcc', this]
      have hmu : mu c.val = mu (c.val - 2) + 3 := by
        have : c.val = (c.val - 2) + 2 := by omega
        conv_lhs => rw [this]
        exact mu_add_two (c.val - 2)
      rw [hUc, hUc', hmu, pow_add]
      change z r ^ mu (c.val - 2) * z r ^ 3 * 1 + z r ^ mu (c.val - 2) * -v₀ ^ 3 = _
      ring
  -- Reindex Fin (2 * (n + 1)) ≃ Fin 2 ⊕ Fin (2 * n) to apply det_fromBlocks_zero₁₂!
  let idxEquiv : Fin 2 ⊕ Fin (2 * n) ≃ Fin (2 * (n + 1)) :=
    { toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨i.val + 2, by omega⟩)
      invFun := fun r => if h : r.val < 2 then Sum.inl ⟨r.val, h⟩ else Sum.inr ⟨r.val - 2, by omega⟩
      left_inv := fun x => by
        rcases x with i | i
        · simp [i.isLt]
        · simp
      right_inv := fun r => by
        by_cases h : r.val < 2
        · simp [h]
        · ext; simp [h]; omega }
  have hdet_eq : M.det = (M.submatrix idxEquiv idxEquiv).det :=
    (Matrix.det_reindex_self idxEquiv.symm M).symm
  rw [hdet_eq]
  -- Express M.submatrix idxEquiv idxEquiv as Matrix.fromBlocks A 0 C D
  let A : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of fun r c => M (idxEquiv (Sum.inl r)) (idxEquiv (Sum.inl c))
  let C : Matrix (Fin (2 * n)) (Fin 2) K :=
    Matrix.of fun r c => M (idxEquiv (Sum.inr r)) (idxEquiv (Sum.inl c))
  let D : Matrix (Fin (2 * n)) (Fin (2 * n)) K :=
    Matrix.of fun r c => M (idxEquiv (Sum.inr r)) (idxEquiv (Sum.inr c))
  have hblock : M.submatrix idxEquiv idxEquiv = Matrix.fromBlocks A 0 C D := by
    funext r c
    rcases r with r | r <;> rcases c with c | c
    · rfl
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [hM_entry]
      have hnotlt : ¬ (idxEquiv (Sum.inr c)).val < 2 := by simp [idxEquiv]
      rw [dif_neg hnotlt]
      have hz_cube : z (idxEquiv (Sum.inl r)) ^ 3 = v₀ ^ 3 := by
        fin_cases r
        · change (tK ^ 2 * v₀) ^ 3 = v₀ ^ 3
          calc (tK ^ 2 * v₀) ^ 3 = (tK ^ 3) ^ 2 * v₀ ^ 3 := by ring
            _ = v₀ ^ 3 := by rw [tK_cube]; ring
        · change v₀ ^ 3 = v₀ ^ 3
          rfl
      rw [hz_cube, sub_self, zero_mul]
    · rfl
    · rfl
  rw [hblock, Matrix.det_fromBlocks_zero₁₂]
  have hAdet : A.det = (1 - tK ^ 2) * v₀ := by
    rw [Matrix.det_fin_two]
    have h00 : A 0 0 = 1 := by simp [A, hM_entry, idxEquiv]
    have h01 : A 0 1 = tK ^ 2 * v₀ := by simp [A, hM_entry, idxEquiv, z, joinPair]
    have h10 : A 1 0 = 1 := by simp [A, hM_entry, idxEquiv]
    have h11 : A 1 1 = v₀ := by simp [A, hM_entry, idxEquiv, z, joinPair]
    rw [h00, h01, h10, h11]
    ring
  have hDdet : D.det = (∏ r : Fin (2 * n), (w r ^ 3 - v₀ ^ 3)) * Ddet n w := by
    have hD_eq : D = Matrix.diagonal (fun r : Fin (2 * n) => w r ^ 3 - v₀ ^ 3) * Dmat n w := by
      funext r c
      simp only [D, Matrix.of_apply, Matrix.diagonal_mul, Dmat]
      rw [hM_entry]
      have hnotlt : ¬ (idxEquiv (Sum.inr c)).val < 2 := by simp [idxEquiv]
      rw [dif_neg hnotlt]
      have hzr : z (idxEquiv (Sum.inr r)) = w r := by simp [z, joinPair, idxEquiv]
      have hcval : (idxEquiv (Sum.inr c)).val - 2 = c.val := by simp [idxEquiv]
      rw [hzr, hcval]
    rw [hD_eq, Matrix.det_mul, Matrix.det_diagonal]
    rfl
  rw [hAdet, hDdet]
  ring

private lemma Delta_poly_u0 (n : ℕ) (u v : Fin (n + 1) → K) :
    ∃ P : Polynomial K, P.natDegree ≤ 2 * n + 1 ∧
      ∀ x : K, P.eval x = Delta (n + 1) (joinVec (Function.update u 0 x) v) := by
  let z0 := joinVec u v
  let constProd : K :=
    ∏ i : Fin (2 * (n + 1)) with i ≠ 0, ∏ j : Fin (2 * (n + 1)) with i < j, (z0 j - z0 i)
  let P : Polynomial K :=
    (∏ j : Fin (2 * (n + 1)) with (0 : Fin (2 * (n + 1))) < j,
      (Polynomial.C (z0 j) - Polynomial.X)) * Polynomial.C constProd
  refine ⟨P, ?_, ?_⟩
  · refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, add_zero]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have h1 : ∀ j : Fin (2 * (n + 1)), (Polynomial.C (z0 j) - Polynomial.X).natDegree ≤ 1 := by
      intro j
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
      decide
    refine (Finset.sum_le_sum (fun j _ => h1 j)).trans ?_
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    have hgt : Finset.univ.filter (fun j : Fin (2 * (n + 1)) => (0 : Fin (2 * (n + 1))) < j) =
        Finset.univ.erase 0 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact Fin.pos_iff_ne_zero
    rw [hgt, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
    omega
  · intro x
    unfold P Delta
    rw [Matrix.det_vandermonde, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C]
    simp_rw [ioi_eq_filter]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (2 * (n + 1))))]
    have hupd0 : joinVec (Function.update u 0 x) v 0 = x := by
      simp [joinVec]
    have hupd_ne : ∀ r : Fin (2 * (n + 1)), r ≠ 0 →
        joinVec (Function.update u 0 x) v r = z0 r := by
      intro r hr
      dsimp only [z0]
      by_cases hlt : r.val < n + 1
      · rw [joinVec_lt _ _ _ hlt, joinVec_lt _ _ _ hlt]
        have hr0 : (⟨r.val, hlt⟩ : Fin (n + 1)) ≠ 0 := by
          intro h; apply hr; exact Fin.ext (by simpa using congrArg Fin.val h)
        rw [Function.update_of_ne hr0]
      · rw [joinVec_ge _ _ _ hlt, joinVec_ge _ _ _ hlt]
    congr 1
    · refine Finset.prod_congr rfl (fun j hj => ?_)
      have hj0 : j ≠ 0 := Fin.ne_of_gt (Finset.mem_filter.mp hj).2
      simp [hupd0, hupd_ne j hj0]
    · unfold constProd
      have her : Finset.univ.erase (0 : Fin (2 * (n + 1))) =
          Finset.univ.filter (fun i : Fin (2 * (n + 1)) => i ≠ 0) := by
        ext i; simp
      rw [her]
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hi0 : i ≠ 0 := (Finset.mem_filter.mp hi).2
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hj0 : j ≠ 0 := by
        intro h; subst h; exact not_lt_of_ge (Fin.zero_le i) (Finset.mem_filter.mp hj).2
      rw [hupd_ne i hi0, hupd_ne j hj0]

private lemma Ddet_poly_u0 (n : ℕ) (u v : Fin (n + 1) → K) :
    ∃ P : Polynomial K, P.natDegree ≤ 3 * n + 1 ∧
      ∀ x : K, P.eval x = Ddet (n + 1) (joinVec (Function.update u 0 x) v) := by
  -- Expand Dmat along row 0!
  let m : ℕ := 2 * n + 1
  have hm : m + 1 = 2 * (n + 1) := by omega
  let e : Fin (m + 1) ≃ Fin (2 * (n + 1)) := finCongr hm
  let z0 := joinVec u v
  let minor (c : Fin (m + 1)) : K :=
    ((Dmat (n + 1) z0).submatrix e e).submatrix Fin.succ c.succAbove |>.det
  let P : Polynomial K :=
    ∑ c : Fin (m + 1),
      Polynomial.C ((-1 : K) ^ c.val * minor c) * Polynomial.X ^ mu c.val
  refine ⟨P, ?_, ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun c _ => ?_⟩
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
    have hc : c.val ≤ 2 * n + 1 := by have := c.isLt; omega
    unfold mu; omega
  · intro x
    unfold P Ddet
    rw [poly_eval_sum]
    have hdet : (Dmat (n + 1) (joinVec (Function.update u 0 x) v)).det =
        ((Dmat (n + 1) (joinVec (Function.update u 0 x) v)).submatrix e e).det :=
      (Matrix.det_reindex_self e.symm (Dmat (n + 1) (joinVec (Function.update u 0 x) v))).symm
    rw [hdet, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have h0 : ((Dmat (n + 1) (joinVec (Function.update u 0 x) v)).submatrix e e) 0 c = x ^ mu c.val := by
      simp [Dmat, e, joinVec]
    have hsub : ((Dmat (n + 1) (joinVec (Function.update u 0 x) v)).submatrix e e).submatrix
        Fin.succ c.succAbove =
        ((Dmat (n + 1) z0).submatrix e e).submatrix Fin.succ c.succAbove := by
      funext r k
      simp only [Matrix.submatrix_apply, Dmat, Matrix.of_apply]
      have hr0 : e r.succ ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp [e] at this
      have hupd_ne : joinVec (Function.update u 0 x) v (e r.succ) = z0 (e r.succ) := by
        dsimp only [z0]
        by_cases hlt : (e r.succ).val < n + 1
        · rw [joinVec_lt _ _ _ hlt, joinVec_lt _ _ _ hlt]
          have hne : (⟨(e r.succ).val, hlt⟩ : Fin (n + 1)) ≠ 0 := by
            intro h; apply hr0; exact Fin.ext (by simpa using congrArg Fin.val h)
          rw [Function.update_of_ne hne]
        · rw [joinVec_ge _ _ _ hlt, joinVec_ge _ _ _ hlt]
      rw [hupd_ne]
    rw [h0, hsub]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, minor]
    ring

private lemma Delta_eq_zero_of_dup {n : ℕ} {z : Fin (2 * n) → K} {r₁ r₂ : Fin (2 * n)}
    (hne : r₁ ≠ r₂) (heq : z r₁ = z r₂) : Delta n z = 0 := by
  unfold Delta
  exact Matrix.det_zero_of_row_eq hne (by funext c; simp [Matrix.vandermonde, heq])

private lemma Ddet_eq_zero_of_dup {n : ℕ} {z : Fin (2 * n) → K} {r₁ r₂ : Fin (2 * n)}
    (hne : r₁ ≠ r₂) (heq : z r₁ = z r₂) : Ddet n z = 0 := by
  unfold Ddet Dmat
  exact Matrix.det_zero_of_row_eq hne (by funext c; simp [heq])

-- Main theorem by induction on n: Z6 * Delta = constC * Ddet on positive distinct rational grids!
private lemma Z6_mul_Delta_eq_Ddet :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (uq vq : Fin n → ℚ),
        (∀ i, 0 < uq i) → (∀ j, 0 < vq j) →
        Function.Injective (joinVec uq vq) →
        Z6 n (ofQ ∘ uq) (ofQ ∘ vq) * Delta n (joinVec (ofQ ∘ uq) (ofQ ∘ vq)) =
          constC n * Ddet n (joinVec (ofQ ∘ uq) (ofQ ∘ vq)) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro uq vq _ _ _
      have hZ1 : Z6 1 (ofQ ∘ uq) (ofQ ∘ vq) = tK - 1 := by
        unfold Z6
        let hV : (Fin 2 → Fin 1 → Bool) ≃ Bool × Bool :=
          { toFun := fun V => (V 0 0, V 1 0)
            invFun := fun p k _ => if k = 0 then p.1 else p.2
            left_inv := fun V => by
              ext k j; fin_cases j; fin_cases k <;> rfl
            right_inv := fun ⟨a, b⟩ => by ext <;> rfl }
        rw [← Equiv.sum_comp hV.symm, Fintype.sum_prod_type]
        simp only [Fintype.sum_bool]
        have hbc : ∀ a b : Bool,
            (hV.symm (a, b) 0 = (fun _ => false) ∧ hV.symm (a, b) (Fin.last 1) = (fun _ => true)) ↔
            (a = false ∧ b = true) := by
          intro a b
          simp only [hV, Equiv.coe_fn_symm_mk, Fin.last, funext_iff]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨by simpa using h1 0, by simpa using h2 0⟩
          · rintro ⟨rfl, rfl⟩
            exact ⟨fun j => by fin_cases j; rfl, fun j => by fin_cases j; rfl⟩
        simp only [hbc, and_self, and_false, false_and, ite_true, ite_false,
          zero_add, add_zero, Fin.prod_univ_one]
        rw [show hV.symm (false, true) (0 : Fin 1).castSucc = (fun _ => false) by ext j; fin_cases j; rfl]
        rw [sixVtxRowWt_top, Fin.sum_univ_one]
        have h1eq : hV.symm (false, true) (0 : Fin 1).succ = (fun j : Fin 1 => decide (j = 0)) := by
          funext j; fin_cases j; rfl
        rw [if_pos h1eq]
        have he1 : Finset.univ.filter (fun j : Fin 1 => j < 0) = ∅ := by ext j; fin_cases j; simp
        have he2 : Finset.univ.filter (fun j : Fin 1 => (0 : Fin 1) < j) = ∅ := by ext j; fin_cases j; simp
        rw [he1, he2]
        simp
      have hD1 : Ddet 1 (joinVec (ofQ ∘ uq) (ofQ ∘ vq)) =
          Delta 1 (joinVec (ofQ ∘ uq) (ofQ ∘ vq)) := by
        unfold Ddet Dmat Delta
        congr 1
        funext r c
        fin_cases c <;> simp [Matrix.vandermonde, mu]
      rw [hZ1, hD1]
      simp [constC]
    | succ k =>
      let n' := k + 1
      intro uq vq huq hvq hinj
      let u : Fin (n' + 1) → K := ofQ ∘ uq
      let v : Fin (n' + 1) → K := ofQ ∘ vq
      obtain ⟨PZ, hPZdeg, hPZeval⟩ := Z6_poly_u0 n' u v
      obtain ⟨PΔ, hPΔdeg, hPΔeval⟩ := Delta_poly_u0 n' u v
      obtain ⟨PD, hPDdeg, hPDeval⟩ := Ddet_poly_u0 n' u v
      let P : Polynomial K := PZ * PΔ - Polynomial.C (constC (n' + 1)) * PD
      have hPdeg : P.natDegree ≤ 3 * n' + 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_mul_le).trans (by omega)
        · refine (Polynomial.natDegree_mul_le).trans ?_
          rw [Polynomial.natDegree_C, zero_add]
          exact hPDdeg
      have hPeval : ∀ x : K, P.eval x =
          Z6 (n' + 1) (Function.update u 0 x) v *
            Delta (n' + 1) (joinVec (Function.update u 0 x) v) -
          constC (n' + 1) * Ddet (n' + 1) (joinVec (Function.update u 0 x) v) := by
        intro x
        simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          hPZeval, hPΔeval, hPDeval]
      -- Construct 3 * n' + 2 distinct roots of P:
      -- S₁ = {u i.succ | i : Fin n'} (n' elements)
      -- S₂ = {v j | j : Fin (n' + 1)} (n' + 1 elements)
      -- S₃ = {tK^2 * v j | j : Fin (n' + 1)} (n' + 1 elements)
      let S₁ : Finset K := Finset.univ.image (fun i : Fin n' => u i.succ)
      let S₂ : Finset K := Finset.univ.image v
      let S₃ : Finset K := Finset.univ.image (fun j : Fin (n' + 1) => tK ^ 2 * v j)
      have hofQ_inj : Function.Injective ofQ := by
        intro a b h; exact congrArg QuadraticAlgebra.re h
      have hjoinK_inj : Function.Injective (joinVec u v) := by
        intro r₁ r₂ h
        apply hinj
        apply hofQ_inj
        rwa [← joinVec_ofQ, ← joinVec_ofQ]
      have hS₁_card : S₁.card = n' := by
        rw [Finset.card_image_of_injective _ (fun a b h => by
          have ha : a.succ.val < n' + 1 := a.succ.isLt
          have hb : b.succ.val < n' + 1 := b.succ.isLt
          have h1 : joinVec u v ⟨a.succ.val, by omega⟩ = joinVec u v ⟨b.succ.val, by omega⟩ := by
            rw [joinVec_lt _ _ _ ha, joinVec_lt _ _ _ hb]
            exact h
          have := congrArg Fin.val (hjoinK_inj h1)
          exact Fin.succ_injective _ (Fin.ext this)), Finset.card_univ, Fintype.card_fin]
      have hS₂_card : S₂.card = n' + 1 := by
        rw [Finset.card_image_of_injective _ (fun a b h => by
          have ha : ¬ a.val + (n' + 1) < n' + 1 := by omega
          have hb : ¬ b.val + (n' + 1) < n' + 1 := by omega
          have h1 : joinVec u v ⟨a.val + (n' + 1), by omega⟩ =
              joinVec u v ⟨b.val + (n' + 1), by omega⟩ := by
            rw [joinVec_ge _ _ _ ha, joinVec_ge _ _ _ hb]
            simpa using h
          have heq := congrArg Fin.val (hjoinK_inj h1)
          dsimp only at heq
          exact Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]
      have hS₃_card : S₃.card = n' + 1 := by
        have ht2 : tK ^ 2 ≠ 0 := pow_ne_zero 2 tK_ne_zero
        rw [Finset.card_image_of_injective _ (fun a b h => by
          have hvab : v a = v b := mul_left_cancel₀ ht2 h
          have ha : ¬ a.val + (n' + 1) < n' + 1 := by omega
          have hb : ¬ b.val + (n' + 1) < n' + 1 := by omega
          have h1 : joinVec u v ⟨a.val + (n' + 1), by omega⟩ =
              joinVec u v ⟨b.val + (n' + 1), by omega⟩ := by
            rw [joinVec_ge _ _ _ ha, joinVec_ge _ _ _ hb]
            simpa using hvab
          have heq := congrArg Fin.val (hjoinK_inj h1)
          dsimp only at heq
          exact Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]
      have hdisj12 : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx2
        have hi : i.succ.val < n' + 1 := i.succ.isLt
        have hjge : ¬ j.val + (n' + 1) < n' + 1 := by omega
        have h1 : joinVec u v ⟨i.succ.val, by omega⟩ =
            joinVec u v ⟨j.val + (n' + 1), by omega⟩ := by
          rw [joinVec_lt _ _ _ hi, joinVec_ge _ _ _ hjge]
          have hfin : (⟨i.succ.val, hi⟩ : Fin (n' + 1)) = i.succ := rfl
          rw [hfin]
          simpa using hj.symm
        have heq := congrArg Fin.val (hjoinK_inj h1)
        dsimp only at heq
        omega
      have hdisj13 : Disjoint S₁ S₃ := by
        rw [Finset.disjoint_left]
        intro x hx1 hx3
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx3
        exact tK2_mul_ofQ_ne_ofQ (ne_of_gt (hvq j)) hj
      have hdisj23 : Disjoint S₂ S₃ := by
        rw [Finset.disjoint_left]
        intro x hx2 hx3
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hx2
        obtain ⟨j₂, _, hj⟩ := Finset.mem_image.mp hx3
        exact tK2_mul_ofQ_ne_ofQ (ne_of_gt (hvq j₂)) hj
      let S : Finset K := (S₁ ∪ S₂) ∪ S₃
      have hS_card : S.card = 3 * n' + 2 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
          Finset.card_union_of_disjoint hdisj12, hS₁_card, hS₂_card, hS₃_card]
        omega
      -- Every x ∈ S is a root of P!
      have hroots : ∀ x ∈ S, P.eval x = 0 := by
        intro x hx
        rw [hPeval x]
        simp only [S, Finset.mem_union] at hx
        rcases hx with (hx1 | hx2) | hx3
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
          have hdup : joinVec (Function.update u 0 (u i.succ)) v 0 =
              joinVec (Function.update u 0 (u i.succ)) v ⟨i.succ.val, by omega⟩ := by
            rw [joinVec_lt _ _ _ (by simp), joinVec_lt _ _ _ i.succ.isLt]
            have h0fin : (⟨(0 : Fin (2 * (n' + 1))).val, by simp⟩ : Fin (n' + 1)) = 0 := rfl
            have hne0 : (⟨i.succ.val, i.succ.isLt⟩ : Fin (n' + 1)) ≠ 0 := Fin.succ_ne_zero i
            rw [h0fin, Function.update_self, Function.update_of_ne hne0]
          have hne : (0 : Fin (2 * (n' + 1))) ≠ ⟨i.succ.val, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          rw [Delta_eq_zero_of_dup hne hdup, Ddet_eq_zero_of_dup hne hdup]
          ring
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx2
          have hdup : joinVec (Function.update u 0 (v j)) v 0 =
              joinVec (Function.update u 0 (v j)) v ⟨j.val + (n' + 1), by omega⟩ := by
            rw [joinVec_lt _ _ _ (by simp), joinVec_ge _ _ _ (by dsimp only; omega)]
            simp
          have hne : (0 : Fin (2 * (n' + 1))) ≠ ⟨j.val + (n' + 1), by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          rw [Delta_eq_zero_of_dup hne hdup, Ddet_eq_zero_of_dup hne hdup]
          ring
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx3
          -- Move column j to position 0 via σ := moveFront j.val j.isLt
          let σ : Equiv.Perm (Fin (n' + 1)) := moveFront j.val j.isLt
          have hσ0 : σ 0 = j := moveFront_zero j.val j.isLt
          let vq' : Fin (n' + 1) → ℚ := vq ∘ σ
          let v' : Fin (n' + 1) → K := ofQ ∘ vq'
          have hv'0 : v' 0 = v j := by simp [v', vq', v, hσ0]
          -- Lift σ to Fin (2 * (n' + 1)) fixing the first n' + 1 entries
          let σ2 : Equiv.Perm (Fin (2 * (n' + 1))) :=
            { toFun := fun r => if h : r.val < n' + 1 then r
                else ⟨(σ ⟨r.val - (n' + 1), by omega⟩).val + (n' + 1), by omega⟩
              invFun := fun r => if h : r.val < n' + 1 then r
                else ⟨(σ.symm ⟨r.val - (n' + 1), by omega⟩).val + (n' + 1), by omega⟩
              left_inv := fun r => by
                dsimp only
                by_cases h : r.val < n' + 1
                · simp only [dif_pos h]
                · have hge : ¬ ((σ ⟨r.val - (n' + 1), by omega⟩).val + (n' + 1)) < n' + 1 := by omega
                  simp only [dif_neg h, dif_neg hge]
                  ext
                  have hsub : (σ ⟨r.val - (n' + 1), by omega⟩).val + (n' + 1) - (n' + 1) =
                      (σ ⟨r.val - (n' + 1), by omega⟩).val := Nat.add_sub_cancel _ _
                  have hfin : (⟨(σ ⟨r.val - (n' + 1), by omega⟩).val + (n' + 1) - (n' + 1), by omega⟩ : Fin (n' + 1)) =
                      σ ⟨r.val - (n' + 1), by omega⟩ := Fin.ext hsub
                  dsimp only
                  rw [hfin, Equiv.symm_apply_apply]
                  dsimp only
                  omega
              right_inv := fun r => by
                dsimp only
                by_cases h : r.val < n' + 1
                · simp only [dif_pos h]
                · have hge : ¬ ((σ.symm ⟨r.val - (n' + 1), by omega⟩).val + (n' + 1)) < n' + 1 := by omega
                  simp only [dif_neg h, dif_neg hge]
                  ext
                  have hsub : (σ.symm ⟨r.val - (n' + 1), by omega⟩).val + (n' + 1) - (n' + 1) =
                      (σ.symm ⟨r.val - (n' + 1), by omega⟩).val := Nat.add_sub_cancel _ _
                  have hfin : (⟨(σ.symm ⟨r.val - (n' + 1), by omega⟩).val + (n' + 1) - (n' + 1), by omega⟩ : Fin (n' + 1)) =
                      σ.symm ⟨r.val - (n' + 1), by omega⟩ := Fin.ext hsub
                  dsimp only
                  rw [hfin, Equiv.apply_symm_apply]
                  dsimp only
                  omega }
          have hjoinσ : joinVec (Function.update u 0 (tK ^ 2 * v j)) v' =
              joinVec (Function.update u 0 (tK ^ 2 * v j)) v ∘ σ2 := by
            funext r
            dsimp only [Function.comp_apply, σ2, Equiv.coe_fn_mk]
            by_cases h : r.val < n' + 1
            · rw [dif_pos h]
              rw [joinVec_lt _ _ _ h, joinVec_lt _ _ _ h]
            · rw [dif_neg h]
              have hge : ¬ ((σ ⟨r.val - (n' + 1), by omega⟩).val + (n' + 1)) < n' + 1 := by omega
              rw [joinVec_ge _ _ _ h, joinVec_ge _ _ _ hge]
              have hsub : (⟨(σ ⟨r.val - (n' + 1), by omega⟩).val + (n' + 1) - (n' + 1), by omega⟩ : Fin (n' + 1)) =
                  σ ⟨r.val - (n' + 1), by omega⟩ := Fin.ext (Nat.add_sub_cancel _ _)
              rw [hsub]
              rfl
          -- Also move row (n' + 1) to row 1 via pairPerm
          let pairPerm : Equiv.Perm (Fin (2 * (n' + 1))) :=
            { toFun := fun r =>
                if h0 : r.val = 0 then ⟨0, by omega⟩
                else if h1 : r.val < n' + 1 then ⟨r.val + 1, by omega⟩
                else if h2 : r.val = n' + 1 then ⟨1, by omega⟩
                else r
              invFun := fun r =>
                if h0 : r.val = 0 then ⟨0, by omega⟩
                else if h1 : r.val = 1 then ⟨n' + 1, by omega⟩
                else if h2 : r.val < n' + 2 then ⟨r.val - 1, by omega⟩
                else r
              left_inv := fun r => by
                by_cases h0 : r.val = 0
                · have hr0 : r = 0 := Fin.ext h0; subst hr0; rfl
                · ext
                  dsimp only
                  by_cases h1 : r.val < n' + 1
                  · have ha : ¬ r.val + 1 = 0 := by omega
                    have hb : ¬ r.val + 1 = 1 := by omega
                    have hc : r.val + 1 < n' + 2 := by omega
                    simp only [dif_neg h0, dif_pos h1, dif_neg ha, dif_neg hb, dif_pos hc]
                    omega
                  · by_cases h2 : r.val = n' + 1
                    · have ha : ¬ (1 : ℕ) = 0 := by omega
                      have hb : (1 : ℕ) = 1 := rfl
                      simp only [dif_neg h0, dif_neg h1, dif_pos h2, dif_neg ha, dif_pos hb]
                      exact h2.symm
                    · have ha : ¬ r.val = 1 := by omega
                      have hb : ¬ r.val < n' + 2 := by omega
                      simp only [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg ha, dif_neg hb]
              right_inv := fun r => by
                by_cases h0 : r.val = 0
                · have hr0 : r = 0 := Fin.ext h0; subst hr0; rfl
                · ext
                  dsimp only
                  by_cases h1 : r.val = 1
                  · have ha : ¬ n' + 1 = 0 := by omega
                    have hb : ¬ n' + 1 < n' + 1 := by omega
                    have hc : n' + 1 = n' + 1 := rfl
                    simp only [dif_neg h0, dif_pos h1, dif_neg ha, dif_neg hb, dif_pos hc]
                    exact h1.symm
                  · by_cases h2 : r.val < n' + 2
                    · have ha : ¬ r.val - 1 = 0 := by omega
                      have hb : r.val - 1 < n' + 1 := by omega
                      simp only [dif_neg h0, dif_neg h1, dif_pos h2, dif_neg ha, dif_pos hb]
                      omega
                    · have ha : ¬ r.val < n' + 1 := by omega
                      have hb : ¬ r.val = n' + 1 := by omega
                      simp only [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg ha, dif_neg hb] }
          let u_rem : Fin n' → K := u ∘ Fin.succ
          let v_rem : Fin n' → K := v' ∘ Fin.succ
          let w : Fin (2 * n') → K := joinVec u_rem v_rem
          have hjoinPair : joinVec (Function.update u 0 (tK ^ 2 * v' 0)) v' =
              joinPair (tK ^ 2 * v' 0) (v' 0) w ∘ pairPerm := by
            funext r
            dsimp only [Function.comp_apply, pairPerm, Equiv.coe_fn_mk]
            by_cases h0 : r.val = 0
            · have hr0 : r = 0 := Fin.ext h0
              subst hr0
              rw [dif_pos (Fin.val_zero _), joinVec_lt _ _ _ (by simp)]
              simp [joinPair]
            · by_cases h1 : r.val < n' + 1
              · rw [dif_neg h0, dif_pos h1, joinVec_lt _ _ _ h1]
                have hne0 : (⟨r.val, h1⟩ : Fin (n' + 1)) ≠ 0 := by
                  intro h; exact h0 (congrArg Fin.val h)
                rw [Function.update_of_ne hne0]
                dsimp only [joinPair]
                have ha : ¬ r.val + 1 = 0 := by omega
                have hb : ¬ r.val + 1 = 1 := by omega
                rw [dif_neg ha, dif_neg hb]
                have hltw : (r.val + 1 - 2) < n' := by omega
                dsimp only [w]
                rw [joinVec_lt _ _ _ hltw]
                dsimp only [u_rem, Function.comp_apply]
                congr 1; ext; simp [Fin.val_succ]; omega
              · by_cases h2 : r.val = n' + 1
                · rw [dif_neg h0, dif_neg h1, dif_pos h2, joinVec_ge _ _ _ h1]
                  dsimp only [joinPair]
                  rw [dif_neg (by omega : ¬ (1 : ℕ) = 0), dif_pos rfl]
                  congr 1; ext; simp [Fin.val_zero]; omega
                · rw [dif_neg h0, dif_neg h1, dif_neg h2, joinVec_ge _ _ _ h1]
                  dsimp only [joinPair]
                  have ha : ¬ r.val = 1 := by omega
                  rw [dif_neg h0, dif_neg ha]
                  have hgew : ¬ (r.val - 2) < n' := by omega
                  dsimp only [w]
                  rw [joinVec_ge _ _ _ hgew]
                  dsimp only [v_rem, Function.comp_apply]
                  congr 1; ext; simp [Fin.val_succ]; omega
          -- Apply IH to (uq ∘ Fin.succ, vq' ∘ Fin.succ)
          have hIH : Z6 n' u_rem v_rem * Delta n' w = constC n' * Ddet n' w := by
            apply ih (by omega : 1 ≤ n') (uq ∘ Fin.succ) (vq' ∘ Fin.succ)
              (fun i => huq i.succ) (fun i => hvq (σ i.succ))
            intro a b hab
            have h1 : joinVec uq vq
                (if ha : a.val < n' then ⟨a.val + 1, by omega⟩
                 else ⟨(σ ⟨a.val - n' + 1, by omega⟩).val + (n' + 1), by omega⟩) =
              joinVec uq vq
                (if hb : b.val < n' then ⟨b.val + 1, by omega⟩
                 else ⟨(σ ⟨b.val - n' + 1, by omega⟩).val + (n' + 1), by omega⟩) := by
              by_cases ha : a.val < n' <;> by_cases hb : b.val < n'
              · rw [dif_pos ha, dif_pos hb, joinVec_lt _ _ _ (by dsimp only; omega),
                  joinVec_lt _ _ _ (by dsimp only; omega)]
                rw [joinVec_lt _ _ _ ha, joinVec_lt _ _ _ hb] at hab
                exact hab
              · rw [dif_pos ha, dif_neg hb, joinVec_lt _ _ _ (by dsimp only; omega),
                  joinVec_ge _ _ _ (by dsimp only; omega)]
                rw [joinVec_lt _ _ _ ha, joinVec_ge _ _ _ hb] at hab
                have hsub : (⟨(σ ⟨b.val - n' + 1, by omega⟩).val + (n' + 1) - (n' + 1), by omega⟩ : Fin (n' + 1)) =
                    σ ⟨b.val - n' + 1, by omega⟩ := Fin.ext (Nat.add_sub_cancel _ _)
                rw [hsub]
                exact hab
              · rw [dif_neg ha, dif_pos hb, joinVec_ge _ _ _ (by dsimp only; omega),
                  joinVec_lt _ _ _ (by dsimp only; omega)]
                rw [joinVec_ge _ _ _ ha, joinVec_lt _ _ _ hb] at hab
                have hsub : (⟨(σ ⟨a.val - n' + 1, by omega⟩).val + (n' + 1) - (n' + 1), by omega⟩ : Fin (n' + 1)) =
                    σ ⟨a.val - n' + 1, by omega⟩ := Fin.ext (Nat.add_sub_cancel _ _)
                rw [hsub]
                exact hab
              · rw [dif_neg ha, dif_neg hb, joinVec_ge _ _ _ (by dsimp only; omega),
                  joinVec_ge _ _ _ (by dsimp only; omega)]
                rw [joinVec_ge _ _ _ ha, joinVec_ge _ _ _ hb] at hab
                have hsub1 : (⟨(σ ⟨a.val - n' + 1, by omega⟩).val + (n' + 1) - (n' + 1), by omega⟩ : Fin (n' + 1)) =
                    σ ⟨a.val - n' + 1, by omega⟩ := Fin.ext (Nat.add_sub_cancel _ _)
                have hsub2 : (⟨(σ ⟨b.val - n' + 1, by omega⟩).val + (n' + 1) - (n' + 1), by omega⟩ : Fin (n' + 1)) =
                    σ ⟨b.val - n' + 1, by omega⟩ := Fin.ext (Nat.add_sub_cancel _ _)
                rw [hsub1, hsub2]
                exact hab
            have heq := congrArg Fin.val (hinj h1)
            by_cases ha : a.val < n' <;> by_cases hb : b.val < n'
            · simp [ha, hb] at heq; exact Fin.ext (by omega)
            · simp [ha, hb] at heq; omega
            · simp [ha, hb] at heq; omega
            · simp [ha, hb] at heq
              have hσeq : σ ⟨a.val - n' + 1, by omega⟩ = σ ⟨b.val - n' + 1, by omega⟩ :=
                Fin.ext (by omega)
              have hval := congrArg Fin.val (σ.injective hσeq)
              exact Fin.ext (by simp at hval; omega)
          -- Show Z6(v') * Delta(v') = constC * Ddet(v') via pairPerm, then pull back via σ2!
          have hmain' :
              Z6 (n' + 1) (Function.update u 0 (tK ^ 2 * v' 0)) v' *
                Delta (n' + 1) (joinVec (Function.update u 0 (tK ^ 2 * v' 0)) v') =
              constC (n' + 1) *
                Ddet (n' + 1) (joinVec (Function.update u 0 (tK ^ 2 * v' 0)) v') := by
            rw [Z6_rec_at_tK2 n' u v', hjoinPair, Delta_perm, Ddet_perm,
              Delta_joinPair, Ddet_joinPair, constC_succ]
            have hprod_split :
                (∏ r : Fin (2 * n'), (w r - tK * v' 0)) =
                  (∏ i : Fin n', (u i.succ - tK * v' 0)) *
                  (∏ i : Fin n', (v' i.succ - tK * v' 0)) := by
              let eSplit : Fin n' ⊕ Fin n' ≃ Fin (2 * n') :=
                { toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨i.val + n', by omega⟩)
                  invFun := fun r => if h : r.val < n' then Sum.inl ⟨r.val, h⟩ else Sum.inr ⟨r.val - n', by omega⟩
                  left_inv := fun x => by rcases x with i | i <;> simp [i.isLt]
                  right_inv := fun r => by by_cases h : r.val < n' <;> ext <;> simp [h]; omega }
              rw [← Equiv.prod_comp eSplit, Fintype.prod_sum_type]
              congr 1
              · refine Finset.prod_congr rfl (fun i _ => ?_); simp [eSplit, w, joinVec, u_rem]
              · refine Finset.prod_congr rfl (fun i _ => ?_); simp [eSplit, w, joinVec, v_rem]
            have hcubes :
                (∏ r : Fin (2 * n'), (w r - tK * v' 0)) *
                (∏ r : Fin (2 * n'), (w r - tK ^ 2 * v' 0) * (w r - v' 0)) =
                ∏ r : Fin (2 * n'), (w r ^ 3 - v' 0 ^ 3) := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl (fun r _ => ?_)
              rw [← mul_assoc]
              exact tK_cube_factor (w r) (v' 0)
            have h1t : v' 0 - tK ^ 2 * v' 0 = (1 - tK ^ 2) * v' 0 := by ring
            rw [h1t]
            calc ((tK - 1) * (-tK) ^ n' * (∏ i : Fin n', (u i.succ - tK * v' 0)) *
                    (∏ j : Fin n', (v' j.succ - tK * v' 0)) * Z6 n' u_rem v_rem) *
                  ((Equiv.Perm.sign pairPerm : K) *
                    ((1 - tK ^ 2) * v' 0 *
                      (∏ r : Fin (2 * n'), (w r - tK ^ 2 * v' 0) * (w r - v' 0)) * Delta n' w))
                = (Equiv.Perm.sign pairPerm : K) * ((tK - 1) * (-tK) ^ n') * ((1 - tK ^ 2) * v' 0) *
                  (((∏ i : Fin n', (u i.succ - tK * v' 0)) *
                    (∏ j : Fin n', (v' j.succ - tK * v' 0))) *
                    (∏ r : Fin (2 * n'), (w r - tK ^ 2 * v' 0) * (w r - v' 0))) *
                  (Z6 n' u_rem v_rem * Delta n' w) := by ring
              _ = (Equiv.Perm.sign pairPerm : K) * ((tK - 1) * (-tK) ^ n') * ((1 - tK ^ 2) * v' 0) *
                  (∏ r : Fin (2 * n'), (w r ^ 3 - v' 0 ^ 3)) *
                  (constC n' * Ddet n' w) := by rw [← hprod_split, hcubes, hIH]
              _ = ((tK - 1) * (-tK) ^ n' * constC n') *
                  ((Equiv.Perm.sign pairPerm : K) *
                    ((1 - tK ^ 2) * v' 0 * (∏ r : Fin (2 * n'), (w r ^ 3 - v' 0 ^ 3)) * Ddet n' w)) := by ring
          -- Now relate v' back to v using Z6_moveFront and σ2!
          have hZeq : Z6 (n' + 1) (Function.update u 0 (tK ^ 2 * v j)) v' =
              Z6 (n' + 1) (Function.update u 0 (tK ^ 2 * v j)) v :=
            Z6_moveFront _ vq (fun a => ne_of_gt (hvq a)) j.val j.isLt
          rw [hv'0, hZeq, hjoinσ, Delta_perm, Ddet_perm] at hmain'
          have hsign_ne : (Equiv.Perm.sign σ2 : K) ≠ 0 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ2) with h | h <;> simp [h]
          have heq_final :
              Z6 (n' + 1) (Function.update u 0 (tK ^ 2 * v j)) v *
                Delta (n' + 1) (joinVec (Function.update u 0 (tK ^ 2 * v j)) v) =
              constC (n' + 1) * Ddet (n' + 1) (joinVec (Function.update u 0 (tK ^ 2 * v j)) v) :=
            mul_left_cancel₀ hsign_ne (by linear_combination hmain')
          exact sub_eq_zero.mpr heq_final
      have hPzero : P = 0 := by
        apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P S hroots
        omega
      have hev := congrArg (Polynomial.eval (u 0)) hPzero
      rw [hPeval (u 0), Polynomial.eval_zero, Function.update_eq_self] at hev
      exact sub_eq_zero.mp hev

-- ============================================================================
-- Section 5: Geometric Specialization q -> 1 and Factorial Induction
-- ============================================================================
private noncomputable def vtxWtPoly (p q : Polynomial K) (N S W E : Bool) : Polynomial K :=
  match N, S, W, E with
  | false, true, false, true => Polynomial.C (tK - 1)
  | true, false, true, false => Polynomial.C (tK - 1) * p * q
  | false, false, false, false => Polynomial.C tK * p - q
  | true, true, true, true => Polynomial.C tK * p - q
  | false, false, true, true => Polynomial.C tK * q - p
  | true, true, false, false => Polynomial.C tK * q - p
  | _, _, _, _ => 0

private lemma eval_vtxWtPoly (p q : Polynomial K) (N S W E : Bool) (x : K) :
    (vtxWtPoly p q N S W E).eval x = vtxWt (p.eval x) (q.eval x) N S W E := by
  cases N <;> cases S <;> cases W <;> cases E <;>
    simp [vtxWtPoly, vtxWt]

private noncomputable def Z6Poly (n : ℕ) : Polynomial K :=
  ∑ V : Fin (n + 1) → Fin n → Bool,
    if V 0 = (fun _ => false) ∧ V (Fin.last n) = (fun _ => true) then
      ∏ i : Fin n,
        ∑ h : Fin (n + 1) → Bool,
          if h 0 = false ∧ h (Fin.last n) = true then
            ∏ j : Fin n,
              vtxWtPoly (Polynomial.X ^ i.val) (Polynomial.X ^ (n + j.val))
                (V i.castSucc j) (V i.succ j) (h j.castSucc) (h j.succ)
          else 0
    else 0

private lemma eval_Z6Poly (n : ℕ) (x : K) :
    (Z6Poly n).eval x = Z6 n (fun i : Fin n => x ^ i.val) (fun j : Fin n => x ^ (n + j.val)) := by
  unfold Z6Poly Z6 sixVtxRowWt
  rw [poly_eval_sum]
  refine Finset.sum_congr rfl (fun V _ => ?_)
  by_cases hV : V 0 = (fun _ => false) ∧ V (Fin.last n) = (fun _ => true)
  · rw [if_pos hV, if_pos hV, Polynomial.eval_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [poly_eval_sum]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    by_cases hH : h 0 = false ∧ h (Fin.last n) = true
    · rw [if_pos hH, if_pos hH, Polynomial.eval_prod]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [eval_vtxWtPoly]
      simp
    · rw [if_neg hH, if_neg hH, Polynomial.eval_zero]
  · rw [if_neg hV, if_neg hV, Polynomial.eval_zero]

private noncomputable def qNum (m : ℕ) : Polynomial K :=
  ∑ k ∈ Finset.range m, Polynomial.X ^ k

private lemma eval_qNum_one (m : ℕ) : (qNum m).eval 1 = (m : K) := by
  rw [qNum, poly_eval_sum]
  simp

private lemma pow_sub_pow_eq_qNum (x : K) {a b : ℕ} (hab : a ≤ b) :
    x ^ b - x ^ a = x ^ a * (x - 1) * (qNum (b - a)).eval x := by
  rw [qNum, poly_eval_sum]
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  have hgeom : (x - 1) * ∑ k ∈ Finset.range (b - a), x ^ k = x ^ (b - a) - 1 := by
    rw [mul_comm]
    exact geom_sum_mul x (b - a)
  calc x ^ b - x ^ a = x ^ a * (x ^ (b - a) - 1) := by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hab]
    _ = x ^ a * ((x - 1) * ∑ k ∈ Finset.range (b - a), x ^ k) := by rw [hgeom]
    _ = x ^ a * (x - 1) * ∑ k ∈ Finset.range (b - a), x ^ k := by ring

private lemma Z6_ones_ratio (n : ℕ) (hn : 1 ≤ n) :
    (Set.ncard {M : Matrix (Fin n) (Fin n) ℤ | Audit.A3004.IsASM n M} : ℚ) *
      ((3 : ℚ) ^ (n * (n - 1) / 2) *
        ∏ i : Fin (2 * n), ∏ j : Fin (2 * n) with i < j, ((j.val - i.val : ℕ) : ℚ)) =
      ∏ i : Fin (2 * n), ∏ j : Fin (2 * n) with i < j, ((mu j.val - mu i.val : ℕ) : ℚ) := by
  let LHS_P : Polynomial K :=
    Z6Poly n * ∏ i : Fin (2 * n), ∏ j : Fin (2 * n) with i < j,
      (Polynomial.X ^ i.val * qNum (j.val - i.val))
  let RHS_P : Polynomial K :=
    Polynomial.C (constC n) * ∏ i : Fin (2 * n), ∏ j : Fin (2 * n) with i < j,
      (Polynomial.X ^ mu i.val * qNum (mu j.val - mu i.val))
  -- For every q : ℕ with q ≥ 2, LHS_P.eval (ofQ q) = RHS_P.eval (ofQ q)
  have heval_q : ∀ q : ℕ, 2 ≤ q → LHS_P.eval (ofQ q) = RHS_P.eval (ofQ q) := by
    intro q hq
    let x : K := ofQ q
    have hx_sub_ne : x - 1 ≠ 0 := by
      intro h
      have hre := congrArg QuadraticAlgebra.re h
      have h1 : (x - 1 : K).re = (q : ℚ) - 1 := rfl
      have h0 : (0 : K).re = 0 := rfl
      rw [h1, h0] at hre
      have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
      linarith
    let uq : Fin n → ℚ := fun i => (q : ℚ) ^ i.val
    let vq : Fin n → ℚ := fun j => (q : ℚ) ^ (n + j.val)
    have hjoin_pow : ∀ r : Fin (2 * n), joinVec uq vq r = (q : ℚ) ^ r.val := by
      intro r
      unfold joinVec uq vq
      by_cases h : r.val < n
      · rw [dif_pos h]
      · rw [dif_neg h]; congr 1; dsimp only; omega
    have hinj : Function.Injective (joinVec uq vq) := by
      intro a b hab
      rw [hjoin_pow a, hjoin_pow b] at hab
      have hq1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (show 1 < q by omega)
      exact Fin.ext (pow_right_injective₀ (by positivity) (ne_of_gt hq1) hab)
    have hmain := Z6_mul_Delta_eq_Ddet n hn uq vq
      (fun i => pow_pos (by exact_mod_cast (show 0 < q by omega)) _)
      (fun j => pow_pos (by exact_mod_cast (show 0 < q by omega)) _) hinj
    have hofQ_pow : ∀ k : ℕ, ofQ ((q : ℚ) ^ k) = x ^ k := by
      intro k
      rw [ofQ_eq_algebraMap, map_pow, ← ofQ_eq_algebraMap]
    have hu_eq : ofQ ∘ uq = (fun i : Fin n => x ^ i.val) := by
      funext i; exact hofQ_pow i.val
    have hv_eq : ofQ ∘ vq = (fun j : Fin n => x ^ (n + j.val)) := by
      funext j; exact hofQ_pow (n + j.val)
    have hjoinK : joinVec (ofQ ∘ uq) (ofQ ∘ vq) = (fun r : Fin (2 * n) => x ^ r.val) := by
      funext r
      have : joinVec (ofQ ∘ uq) (ofQ ∘ vq) r = ofQ (joinVec uq vq r) := by
        unfold joinVec; split_ifs <;> rfl
      rw [this, hjoin_pow r, hofQ_pow r.val]
    rw [hjoinK, hu_eq, hv_eq] at hmain
    -- Rewrite Delta and Ddet using Matrix.det_vandermonde!
    have hDelta_fac :
        Delta n (fun r : Fin (2 * n) => x ^ r.val) =
          (∏ i : Fin (2 * n), ∏ _j : Fin (2 * n) with i < _j, (x - 1)) *
          (∏ i : Fin (2 * n), ∏ j : Fin (2 * n) with i < j,
            (x ^ i.val * (qNum (j.val - i.val)).eval x)) := by
      unfold Delta
      rw [Matrix.det_vandermonde]
      simp_rw [ioi_eq_filter]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hlt : i.val ≤ j.val := le_of_lt (Finset.mem_filter.mp hj).2
      rw [pow_sub_pow_eq_qNum x hlt]
      ring
    have hDdet_fac :
        Ddet n (fun r : Fin (2 * n) => x ^ r.val) =
          (∏ i : Fin (2 * n), ∏ _j : Fin (2 * n) with i < _j, (x - 1)) *
          (∏ i : Fin (2 * n), ∏ j : Fin (2 * n) with i < j,
            (x ^ mu i.val * (qNum (mu j.val - mu i.val)).eval x)) := by
      unfold Ddet Dmat
      have htr : (Matrix.of fun r c : Fin (2 * n) => (x ^ r.val) ^ mu c.val) =
          (Matrix.vandermonde (fun c : Fin (2 * n) => x ^ mu c.val)).transpose := by
        funext r c
        simp [Matrix.vandermonde, ← pow_mul, mul_comm]
      rw [htr, Matrix.det_transpose, Matrix.det_vandermonde]
      simp_rw [ioi_eq_filter]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hlt : mu i.val ≤ mu j.val := le_of_lt (mu_strictMono (Finset.mem_filter.mp hj).2)
      rw [pow_sub_pow_eq_qNum x hlt]
      ring
    rw [hDelta_fac, hDdet_fac] at hmain
    have hfac_ne : (∏ i : Fin (2 * n), ∏ _j : Fin (2 * n) with i < _j, (x - 1)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun _ _ => hx_sub_ne))
    have hcancel :
        Z6 n (fun i : Fin n => x ^ i.val) (fun j : Fin n => x ^ (n + j.val)) *
          (∏ i : Fin (2 * n), ∏ j : Fin (2 * n) with i < j,
            (x ^ i.val * (qNum (j.val - i.val)).eval x)) =
        constC n *
          (∏ i : Fin (2 * n), ∏ j : Fin (2 * n) with i < j,
            (x ^ mu i.val * (qNum (mu j.val - mu i.val)).eval x)) :=
      mul_left_cancel₀ hfac_ne (by linear_combination hmain)
    simpa only [LHS_P, RHS_P, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, eval_Z6Poly] using hcancel
  -- LHS_P = RHS_P as polynomials since they agree at infinitely many points!
  have hPeq : LHS_P = RHS_P := by
    let D := LHS_P - RHS_P
    let deg := D.natDegree + 1
    let S : Finset K := (Finset.Icc 2 (deg + 2)).image (fun q : ℕ => ofQ q)
    have hS_card : S.card = deg + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have hre : (a : ℚ) = (b : ℚ) := congrArg QuadraticAlgebra.re h
        exact_mod_cast hre), Nat.card_Icc]
      omega
    have hDzero : D = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' D S
      · intro x hx
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
        simp only [D, Polynomial.eval_sub, heval_q q (Finset.mem_Icc.mp hq).1, sub_self]
      · omega
    exact sub_eq_zero.mp hDzero
  -- Evaluate LHS_P = RHS_P at x = 1!
  have hat1 := congrArg (Polynomial.eval (1 : K)) hPeq
  simp only [LHS_P, RHS_P, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, one_pow, one_mul, eval_Z6Poly, eval_qNum_one] at hat1
  rw [Z6_ones_eq_ncard] at hat1
  -- Cancel constC n = (tK - 1)^n * (-tK)^(n*(n-1)/2) ≠ 0 using (tK - 1)^2 = -3 * tK!
  have hpow_rel : (tK - 1) ^ (n * n) = constC n * (3 : K) ^ (n * (n - 1) / 2) := by
    unfold constC
    have hnn : n * n = n + 2 * (n * (n - 1) / 2) := by
      have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
      obtain ⟨r, hr⟩ := heven
      have hdiv : n * (n - 1) / 2 = r := by omega
      rw [hdiv]
      cases n with
      | zero => simp at hr; omega
      | succ m =>
        rw [Nat.add_sub_cancel] at hr
        nlinarith
    rw [hnn, pow_add, pow_mul, tK_sub_one_sq]
    have : (-3 * tK : K) = (-tK) * 3 := by ring
    rw [this, mul_pow]
    ring
  rw [hpow_rel] at hat1
  have hC_ne : constC n ≠ 0 := by
    unfold constC
    exact mul_ne_zero (pow_ne_zero _ tK_sub_one_ne_zero)
      (pow_ne_zero _ (neg_ne_zero.mpr tK_ne_zero))
  have hKeq :
      (Set.ncard {M : Matrix (Fin n) (Fin n) ℤ | Audit.A3004.IsASM n M} : K) *
        ((3 : K) ^ (n * (n - 1) / 2) *
          ∏ i : Fin (2 * n), ∏ j : Fin (2 * n) with i < j, ((j.val - i.val : ℕ) : K)) =
      ∏ i : Fin (2 * n), ∏ j : Fin (2 * n) with i < j, ((mu j.val - mu i.val : ℕ) : K) :=
    mul_left_cancel₀ hC_ne (by linear_combination hat1)
  -- Pull back from K to ℚ via algebraMap ℚ K injectivity!
  apply (algebraMap ℚ K).injective
  simpa only [map_mul, map_pow, map_prod, map_natCast, map_ofNat] using hKeq

private lemma prod_diff_succ (n : ℕ) (f : ℕ → ℕ) (hf : StrictMono f) :
    (∏ i : Fin (n + 1), ∏ j : Fin (n + 1) with i < j, ((f j.val - f i.val : ℕ) : ℚ)) =
      (∏ i : Fin n, ∏ j : Fin n with i < j, ((f j.val - f i.val : ℕ) : ℚ)) *
      (∏ i : Fin n, ((f n - f i.val : ℕ) : ℚ)) := by
  rw [Fin.prod_univ_castSucc]
  have hlast : (∏ j : Fin (n + 1) with Fin.last n < j, ((f j.val - f (Fin.last n).val : ℕ) : ℚ)) = 1 := by
    have hemp : Finset.univ.filter (fun j : Fin (n + 1) => Fin.last n < j) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact not_lt_of_ge (Fin.le_last j)
    rw [hemp, Finset.prod_empty]
  rw [hlast, mul_one]
  have hinner : ∀ i : Fin n,
      (∏ j : Fin (n + 1) with i.castSucc < j, ((f j.val - f i.castSucc.val : ℕ) : ℚ)) =
        (∏ j : Fin n with i < j, ((f j.val - f i.val : ℕ) : ℚ)) * ((f n - f i.val : ℕ) : ℚ) := by
    intro i
    have hsplit : Finset.univ.filter (fun j : Fin (n + 1) => i.castSucc < j) =
        insert (Fin.last n) ((Finset.univ.filter (fun j : Fin n => i < j)).image Fin.castSucc) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
      refine Fin.lastCases (by simp [Fin.castSucc_lt_last]) (fun j' => ?_) j
      simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last]
    have hnot : Fin.last n ∉ (Finset.univ.filter (fun j : Fin n => i < j)).image Fin.castSucc := by
      simp [Fin.castSucc_ne_last]
    rw [hsplit, Finset.prod_insert hnot, Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective _ h)]
    simp [mul_comm]
  simp_rw [hinner, Finset.prod_mul_distrib]

private lemma prod_nat_diff_factorial (m : ℕ) :
    ∏ i : Fin m, ((m - i.val : ℕ) : ℚ) = (m.factorial : ℚ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [ih, Nat.factorial_succ, Nat.cast_mul]

private lemma asm_weyl_ratio_formula (n : ℕ) :
    (∏ i : Fin (2 * n), ∏ j : Fin (2 * n) with i < j, ((mu j.val - mu i.val : ℕ) : ℚ)) /
      ((3 : ℚ) ^ (n * (n - 1) / 2) *
        ∏ i : Fin (2 * n), ∏ j : Fin (2 * n) with i < j, ((j.val - i.val : ℕ) : ℚ)) =
      ∏ i ∈ Finset.range n, ((3 * i + 1).factorial : ℚ) / ((n + i).factorial : ℚ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hden_pos : ∀ k : ℕ,
        (0 : ℚ) < (3 : ℚ) ^ (k * (k - 1) / 2) *
          ∏ i : Fin (2 * k), ∏ j : Fin (2 * k) with i < j, ((j.val - i.val : ℕ) : ℚ) := by
      intro k
      refine mul_pos (by positivity) (Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_)
      have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2
      exact_mod_cast Nat.sub_pos_of_lt hlt
    -- Compute step of denominator product: 2*(m+1) = (2*m + 1) + 1
    have hden_step :
        (∏ i : Fin (2 * (m + 1)), ∏ j : Fin (2 * (m + 1)) with i < j, ((j.val - i.val : ℕ) : ℚ)) =
          (∏ i : Fin (2 * m), ∏ j : Fin (2 * m) with i < j, ((j.val - i.val : ℕ) : ℚ)) *
          ((2 * m).factorial : ℚ) * ((2 * m + 1).factorial : ℚ) := by
      have h1 := prod_diff_succ (2 * m + 1) id strictMono_id
      have h2 := prod_diff_succ (2 * m) id strictMono_id
      dsimp only [id] at h1 h2
      rw [prod_nat_diff_factorial (2 * m + 1)] at h1
      rw [prod_nat_diff_factorial (2 * m)] at h2
      have heq : (∏ i : Fin (2 * (m + 1)), ∏ j : Fin (2 * (m + 1)) with i < j, ((j.val - i.val : ℕ) : ℚ)) =
          (∏ i : Fin ((2 * m + 1) + 1), ∏ j : Fin ((2 * m + 1) + 1) with i < j, ((j.val - i.val : ℕ) : ℚ)) := rfl
      rw [heq, h1, h2]
    -- Compute step of numerator product
    have hnum_step :
        (∏ i : Fin (2 * (m + 1)), ∏ j : Fin (2 * (m + 1)) with i < j, ((mu j.val - mu i.val : ℕ) : ℚ)) =
          (∏ i : Fin (2 * m), ∏ j : Fin (2 * m) with i < j, ((mu j.val - mu i.val : ℕ) : ℚ)) *
          ((3 : ℚ) ^ m * (m.factorial : ℚ) * ((3 * m + 1).factorial : ℚ)) := by
      have h1 := prod_diff_succ (2 * m + 1) mu mu_strictMono
      have h2 := prod_diff_succ (2 * m) mu mu_strictMono
      have heq : (∏ i : Fin (2 * (m + 1)), ∏ j : Fin (2 * (m + 1)) with i < j, ((mu j.val - mu i.val : ℕ) : ℚ)) =
          (∏ i : Fin ((2 * m + 1) + 1), ∏ j : Fin ((2 * m + 1) + 1) with i < j, ((mu j.val - mu i.val : ℕ) : ℚ)) := rfl
      rw [heq, h1, h2, mul_assoc]
      congr 1
      -- Combine (∏_{i < 2m} (mu(2m) - mu(i))) * (∏_{i < 2m+1} (mu(2m+1) - mu(i)))
      rw [Fin.prod_univ_castSucc]
      have hlast1 : ((mu (2 * m + 1) - mu (Fin.last (2 * m)).val : ℕ) : ℚ) = 1 := by
        have : mu (2 * m + 1) - mu (2 * m) = 1 := by unfold mu; omega
        simp [this]
      rw [hlast1, mul_one, ← Finset.prod_mul_distrib]
      -- Pair indices 2*k and 2*k+1 for k : Fin m!
      let pairE : Fin m × Fin 2 ≃ Fin (2 * m) :=
        { toFun := fun ⟨k, b⟩ => ⟨2 * k.val + b.val, by omega⟩
          invFun := fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
          left_inv := fun ⟨k, b⟩ => by
            ext
            · dsimp; have := b.isLt; omega
            · dsimp; have := b.isLt; omega
          right_inv := fun i => by ext; dsimp; omega }
      rw [← Equiv.prod_comp pairE, Fintype.prod_prod_type]
      have hpair : ∀ k : Fin m,
          (∏ b : Fin 2,
            ((mu (2 * m) - mu (pairE (k, b)).val : ℕ) : ℚ) *
            ((mu (2 * m + 1) - mu (pairE (k, b)).val : ℕ) : ℚ)) =
          (3 * ((m - k.val : ℕ) : ℚ)) *
            (((3 * (m - k.val) - 1 : ℕ) : ℚ) * ((3 * (m - k.val) : ℕ) : ℚ) *
              ((3 * (m - k.val) + 1 : ℕ) : ℚ)) := by
        intro k
        rw [Fin.prod_univ_two]
        have hm0 : mu (2 * m) = 3 * m := by unfold mu; omega
        have hm1 : mu (2 * m + 1) = 3 * m + 1 := by unfold mu; omega
        have hk0 : mu (pairE (k, 0)).val = 3 * k.val := by
          simp only [pairE, Equiv.coe_fn_mk, Fin.val_zero, add_zero]; unfold mu; omega
        have hk1 : mu (pairE (k, 1)).val = 3 * k.val + 1 := by
          simp only [pairE, Equiv.coe_fn_mk, Fin.val_one]; unfold mu; omega
        rw [hm0, hm1, hk0, hk1]
        have hlt : k.val < m := k.isLt
        have h1 : 3 * m - 3 * k.val = 3 * (m - k.val) := by omega
        have h2 : 3 * m + 1 - 3 * k.val = 3 * (m - k.val) + 1 := by omega
        have h3 : 3 * m - (3 * k.val + 1) = 3 * (m - k.val) - 1 := by omega
        have h4 : 3 * m + 1 - (3 * k.val + 1) = 3 * (m - k.val) := by omega
        rw [h1, h2, h3, h4]
        push_cast
        ring
      simp only [Fin.val_castSucc]
      simp_rw [hpair]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [prod_nat_diff_factorial m]
      have htriple :
          (∏ k : Fin m,
            ((3 * (m - k.val) - 1 : ℕ) : ℚ) * ((3 * (m - k.val) : ℕ) : ℚ) *
              ((3 * (m - k.val) + 1 : ℕ) : ℚ)) = ((3 * m + 1).factorial : ℚ) := by
        clear * -
        induction m with
        | zero => simp
        | succ t iht =>
          rw [Fin.prod_univ_succ]
          simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
          rw [iht]
          have hfac : (3 * (t + 1) + 1).factorial =
              (3 * (t + 1) + 1) * (3 * (t + 1)) * (3 * (t + 1) - 1) * (3 * t + 1).factorial := by
            have : 3 * (t + 1) + 1 = (3 * t + 1) + 3 := by omega
            have h1 : 3 * (t + 1) = (3 * t + 1) + 2 := by omega
            have h2 : 3 * (t + 1) - 1 = (3 * t + 1) + 1 := by omega
            rw [h2, this, h1, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
            ring
          rw [hfac]
          push_cast
          ring
      rw [htriple]
    -- Compute step of RHS product
    have hrhs_step :
        (∏ i ∈ Finset.range (m + 1), ((3 * i + 1).factorial : ℚ) / ((m + 1 + i).factorial : ℚ)) =
          (∏ i ∈ Finset.range m, ((3 * i + 1).factorial : ℚ) / ((m + i).factorial : ℚ)) *
            ((m.factorial : ℚ) * ((3 * m + 1).factorial : ℚ) /
              (((2 * m).factorial : ℚ) * ((2 * m + 1).factorial : ℚ))) := by
      rw [Finset.prod_range_succ, Finset.prod_div_distrib, Finset.prod_div_distrib]
      have hshift :
          (∏ i ∈ Finset.range m, ((m + 1 + i).factorial : ℚ)) * (m.factorial : ℚ) =
            (∏ i ∈ Finset.range m, ((m + i).factorial : ℚ)) * ((2 * m).factorial : ℚ) := by
        clear hnum_step hden_step ih
        induction m with
        | zero => simp
        | succ t iht =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          have h1 : (∏ i ∈ Finset.range t, ((t + 1 + 1 + i).factorial : ℚ)) =
              (∏ i ∈ Finset.range t, ((t + 1 + (i + 1)).factorial : ℚ)) := by
            refine Finset.prod_congr rfl (fun i _ => by congr 2; omega)
          have h2 : (∏ i ∈ Finset.range (t + 1), ((t + 1 + i).factorial : ℚ)) =
              ((t + 1).factorial : ℚ) * (∏ i ∈ Finset.range t, ((t + 1 + (i + 1)).factorial : ℚ)) := by
            rw [Finset.prod_range_succ']
            simp only [add_zero]
            ring
          have h3 : (∏ i ∈ Finset.range (t + 1), ((t + 1 + i).factorial : ℚ)) =
              (∏ i ∈ Finset.range t, ((t + 1 + i).factorial : ℚ)) * ((2 * t + 1).factorial : ℚ) := by
            rw [Finset.prod_range_succ]
            have : t + 1 + t = 2 * t + 1 := by omega
            rw [this]
          have hfac : ((t + 1 + 1 + t).factorial : ℚ) = ((2 * (t + 1)).factorial : ℚ) := by
            have : t + 1 + 1 + t = 2 * (t + 1) := by omega
            rw [this]
          rw [h1, hfac]
          have h2' : (∏ i ∈ Finset.range t, ((t + 1 + (i + 1)).factorial : ℚ)) * ((t + 1).factorial : ℚ) =
              (∏ i ∈ Finset.range t, ((t + 1 + i).factorial : ℚ)) * ((2 * t + 1).factorial : ℚ) := by
            linarith [h2, h3]
          have ht21 : 2 * t + 1 = t + 1 + t := by omega
          calc (∏ i ∈ Finset.range t, ((t + 1 + (i + 1)).factorial : ℚ)) *
                ((2 * (t + 1)).factorial : ℚ) * ((t + 1).factorial : ℚ)
              = ((∏ i ∈ Finset.range t, ((t + 1 + (i + 1)).factorial : ℚ)) * ((t + 1).factorial : ℚ)) *
                ((2 * (t + 1)).factorial : ℚ) := by ring
            _ = (∏ i ∈ Finset.range t, ((t + 1 + i).factorial : ℚ)) * ((2 * t + 1).factorial : ℚ) *
                ((2 * (t + 1)).factorial : ℚ) := by rw [h2']
            _ = (∏ i ∈ Finset.range t, ((t + 1 + i).factorial : ℚ)) * ((t + 1 + t).factorial : ℚ) *
                ((2 * (t + 1)).factorial : ℚ) := by rw [ht21]
      have hpm : (m.factorial : ℚ) ≠ 0 := by positivity
      have hp2m : ((2 * m).factorial : ℚ) ≠ 0 := by positivity
      have hp2m1 : ((2 * m + 1).factorial : ℚ) ≠ 0 := by positivity
      have hpm1 : ((m + 1 + m).factorial : ℚ) = ((2 * m + 1).factorial : ℚ) := by
        have : m + 1 + m = 2 * m + 1 := by omega
        rw [this]
      have hpprod1 : (∏ i ∈ Finset.range m, ((m + 1 + i).factorial : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i _ => by positivity)
      have hpprod0 : (∏ i ∈ Finset.range m, ((m + i).factorial : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i _ => by positivity)
      rw [hpm1, div_mul_div_comm, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero hpprod1 hp2m1) (mul_ne_zero hpprod0 (mul_ne_zero hp2m hp2m1))]
      calc (∏ x ∈ Finset.range m, ((3 * x + 1).factorial : ℚ)) * ((3 * m + 1).factorial : ℚ) *
            ((∏ x ∈ Finset.range m, ((m + x).factorial : ℚ)) * (((2 * m).factorial : ℚ) * ((2 * m + 1).factorial : ℚ)))
          = (∏ x ∈ Finset.range m, ((3 * x + 1).factorial : ℚ)) * ((3 * m + 1).factorial : ℚ) *
            ((∏ x ∈ Finset.range m, ((m + x).factorial : ℚ)) * ((2 * m).factorial : ℚ)) * ((2 * m + 1).factorial : ℚ) := by ring
        _ = (∏ x ∈ Finset.range m, ((3 * x + 1).factorial : ℚ)) * ((3 * m + 1).factorial : ℚ) *
            ((∏ x ∈ Finset.range m, ((m + 1 + x).factorial : ℚ)) * (m.factorial : ℚ)) * ((2 * m + 1).factorial : ℚ) := by rw [← hshift]
        _ = (∏ x ∈ Finset.range m, ((3 * x + 1).factorial : ℚ)) * ((m.factorial : ℚ) * ((3 * m + 1).factorial : ℚ)) *
            ((∏ x ∈ Finset.range m, ((m + 1 + x).factorial : ℚ)) * ((2 * m + 1).factorial : ℚ)) := by ring
    have hpow3 : (3 : ℚ) ^ ((m + 1) * m / 2) = (3 : ℚ) ^ m * (3 : ℚ) ^ (m * (m - 1) / 2) := by
      have hexp : (m + 1) * m / 2 = m + m * (m - 1) / 2 := by
        cases m with
        | zero => simp
        | succ t =>
          have : (t + 1 + 1) * (t + 1) = 2 * (t + 1) + (t + 1) * t := by ring
          rw [Nat.add_sub_cancel, this, Nat.mul_add_div (by decide)]
      rw [hexp, pow_add]
    rw [hrhs_step, ← ih, Nat.add_sub_cancel, hnum_step, hden_step, hpow3]
    have hd0 := ne_of_gt (hden_pos m)
    have h3m : (3 : ℚ) ^ m ≠ 0 := by positivity
    have hp2m : ((2 * m).factorial : ℚ) ≠ 0 := by positivity
    have hp2m1 : ((2 * m + 1).factorial : ℚ) ≠ 0 := by positivity
    field_simp

theorem solution : Audit.A3004.claim_3 := by
  intro n hn
  have hrat := Z6_ones_ratio n hn
  have hweyl := asm_weyl_ratio_formula n
  have hden_pos : (0 : ℚ) < (3 : ℚ) ^ (n * (n - 1) / 2) *
      ∏ i : Fin (2 * n), ∏ j : Fin (2 * n) with i < j, ((j.val - i.val : ℕ) : ℚ) := by
    refine mul_pos (by positivity) (Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_)
    have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2
    exact_mod_cast Nat.sub_pos_of_lt hlt
  rw [← hweyl, eq_div_iff (ne_of_gt hden_pos)]
  exact hrat

end Sub.S6439
