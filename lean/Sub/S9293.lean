import Mathlib
import Audit.A8651

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9293

open Audit.A8651

-- Basic facts about weight, dot product, minimum distance and LCDval.

theorem w60_zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  exact h a

theorem w60_weight_eq_sum {α : Type} [Fintype α] (v : α -> ZMod 2) :
    codeWeight v = ∑ i, (if v i ≠ 0 then 1 else 0) := by
  unfold codeWeight
  rw [Finset.card_filter]

theorem w60_weight_le {n : ℕ} (v : Fin n -> ZMod 2) : codeWeight v ≤ n := by
  unfold codeWeight
  calc (Finset.univ.filter (fun i => v i ≠ 0)).card
      ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := by simp

theorem w60_weight_pos {α : Type} [Fintype α] {v : α -> ZMod 2} (hv : v ≠ 0) :
    0 < codeWeight v := by
  rw [w60_weight_eq_sum]
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  exact Finset.sum_pos' (fun j _ => Nat.zero_le _)
    ⟨i, Finset.mem_univ i, by simp [hi]⟩

theorem w60_dot_comm {α : Type} [Fintype α] (u v : α -> ZMod 2) :
    codeDot u v = codeDot v u := by
  unfold codeDot
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

theorem w60_dot_add_left {α : Type} [Fintype α] (u v w : α -> ZMod 2) :
    codeDot (u + v) w = codeDot u w + codeDot v w := by
  unfold codeDot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.add_apply, add_mul]

theorem w60_dot_add_right {α : Type} [Fintype α] (u v w : α -> ZMod 2) :
    codeDot u (v + w) = codeDot u v + codeDot u w := by
  rw [w60_dot_comm u (v + w), w60_dot_add_left, w60_dot_comm v u,
    w60_dot_comm w u]

theorem w60_dot_smul_left {α : Type} [Fintype α] (a : ZMod 2) (u v : α -> ZMod 2) :
    codeDot (a • u) v = a * codeDot u v := by
  unfold codeDot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem w60_dot_smul_right {α : Type} [Fintype α] (a : ZMod 2) (u v : α -> ZMod 2) :
    codeDot u (a • v) = a * codeDot u v := by
  rw [w60_dot_comm u (a • v), w60_dot_smul_left, w60_dot_comm v u]

theorem w60_dot_self {α : Type} [Fintype α] (v : α -> ZMod 2) :
    codeDot v v = (codeWeight v : ZMod 2) := by
  have h1 : codeDot v v = ∑ i, v i := by
    unfold codeDot
    apply Finset.sum_congr rfl
    intro i _
    rcases w60_zmod2_cases (v i) with h | h <;> simp [h]
  have h2 : (∑ i, v i) = (codeWeight v : ZMod 2) := by
    have h3 : ∀ i : α, v i = (if v i ≠ 0 then (1 : ZMod 2) else 0) := by
      intro i
      rcases w60_zmod2_cases (v i) with h | h <;> simp [h]
    rw [Finset.sum_congr rfl (fun i _ => h3 i), ← Finset.sum_filter]
    unfold codeWeight
    simp
  rw [h1, h2]

theorem w60_exists_minDist {α : Type} [Fintype α]
    {C : Submodule (ZMod 2) (α -> ZMod 2)} (hC : C ≠ ⊥) :
    ∃ d, HasMinDist C d := by
  obtain ⟨v, hvC, hv0⟩ : ∃ v ∈ C, v ≠ 0 := by
    by_contra h
    push Not at h
    apply hC
    ext v
    simp only [Submodule.mem_bot]
    constructor
    · intro hv
      by_contra hv0
      exact hv0 (h v hv)
    · intro hv
      rw [hv]
      exact C.zero_mem
  set S := {d | ∃ v ∈ C, v ≠ 0 ∧ codeWeight v = d} with hS
  have hne : S.Nonempty := ⟨codeWeight v, v, hvC, hv0, rfl⟩
  refine ⟨sInf S, ?_, ?_⟩
  · obtain ⟨w, hwC, hw0, hw⟩ := Nat.sInf_mem hne
    exact ⟨w, hwC, hw0, hw⟩
  · intro w hwC hw0
    exact Nat.sInf_le ⟨w, hwC, hw0, rfl⟩

theorem w60_bddAbove (n k : ℕ) :
    BddAbove {d | ∃ C : Submodule (ZMod 2) (Fin n -> ZMod 2),
      Module.finrank (ZMod 2) C = k ∧ IsLCD C ∧ HasMinDist C d} := by
  refine ⟨n, ?_⟩
  rintro d ⟨C, -, -, ⟨⟨v, -, -, hv⟩, -⟩⟩
  rw [← hv]
  exact w60_weight_le v

theorem w60_le_LCDval {n k d : ℕ}
    (C : Submodule (ZMod 2) (Fin n -> ZMod 2))
    (hk : Module.finrank (ZMod 2) C = k) (hLCD : IsLCD C)
    (hd : HasMinDist C d) : d ≤ LCDval n k :=
  le_csSup (w60_bddAbove n k) ⟨C, hk, hLCD, hd⟩

theorem w60_LCDval_le_of_forall {n k B : ℕ}
    (h : ∀ d, (∃ C : Submodule (ZMod 2) (Fin n -> ZMod 2),
      Module.finrank (ZMod 2) C = k ∧ IsLCD C ∧ HasMinDist C d) -> d ≤ B) :
    LCDval n k ≤ B := by
  by_cases hs : {d | ∃ C : Submodule (ZMod 2) (Fin n -> ZMod 2),
      Module.finrank (ZMod 2) C = k ∧ IsLCD C ∧ HasMinDist C d}.Nonempty
  · exact csSup_le hs (fun d hd => h d hd)
  · rw [Set.not_nonempty_iff_eq_empty] at hs
    unfold LCDval
    rw [hs]
    simp

theorem w60_minDist_mono {α : Type} [Fintype α]
    {C C' : Submodule (ZMod 2) (α -> ZMod 2)} {d d' : ℕ}
    (hle : C' ≤ C) (hd : HasMinDist C d) (hd' : HasMinDist C' d') :
    d ≤ d' := by
  obtain ⟨⟨v, hvC', hv0, hv⟩, -⟩ := hd'
  rw [← hv]
  exact hd.2 v (hle hvC') hv0

theorem w60_ne_bot_of_finrank_pos {α : Type} [Fintype α]
    {C : Submodule (ZMod 2) (α -> ZMod 2)}
    (h : 0 < Module.finrank (ZMod 2) C) : C ≠ ⊥ := by
  intro hC
  rw [hC] at h
  simp at h

theorem w60_exists_ne_zero_mem {α : Type} [Fintype α]
    {C : Submodule (ZMod 2) (α -> ZMod 2)}
    (h : 0 < Module.finrank (ZMod 2) C) : ∃ v ∈ C, v ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply w60_ne_bot_of_finrank_pos h
  ext v
  simp only [Submodule.mem_bot]
  constructor
  · intro hv
    by_contra hv0
    exact hv0 (hcon v hv)
  · intro hv
    rw [hv]
    exact C.zero_mem

-- Transport of a code along a bijection of coordinate sets.

theorem w60_transport {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (C : Submodule (ZMod 2) (α -> ZMod 2)) :
    ∃ C' : Submodule (ZMod 2) (β -> ZMod 2),
      Module.finrank (ZMod 2) C' = Module.finrank (ZMod 2) C ∧
      (IsLCD C -> IsLCD C') ∧
      (∀ d, HasMinDist C d -> HasMinDist C' d) := by
  let φ : (α -> ZMod 2) ≃ₗ[ZMod 2] (β -> ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm
  have hφ : ∀ v : α -> ZMod 2, φ v = v ∘ e.symm := fun v => rfl
  have hφsymm : ∀ w : β -> ZMod 2, φ.symm w = w ∘ e := fun w => rfl
  have hweight : ∀ v : α -> ZMod 2, codeWeight (φ v) = codeWeight v := by
    intro v
    rw [w60_weight_eq_sum, w60_weight_eq_sum, hφ]
    exact Equiv.sum_comp e.symm (fun i => if v i ≠ 0 then 1 else 0)
  have hdot : ∀ u v : α -> ZMod 2, codeDot (φ u) (φ v) = codeDot u v := by
    intro u v
    unfold codeDot
    rw [hφ, hφ]
    exact Equiv.sum_comp e.symm (fun i => u i * v i)
  refine ⟨C.map φ.toLinearMap,
    LinearEquiv.finrank_map_eq φ C, ?_, ?_⟩
  · intro hLCD w hw horth
    obtain ⟨v, hvC, rfl⟩ := hw
    have hv0 : v = 0 := by
      apply hLCD v hvC
      intro u huC
      have h := horth (φ u) ⟨u, huC, rfl⟩
      change codeDot (φ v) (φ u) = 0 at h
      rwa [hdot] at h
    rw [hv0]
    exact map_zero φ
  · intro d hd
    obtain ⟨⟨v, hvC, hv0, hv⟩, hmin⟩ := hd
    constructor
    · refine ⟨φ v, ⟨v, hvC, rfl⟩, ?_, ?_⟩
      · intro h
        apply hv0
        have h2 := congrArg φ.symm h
        simpa using h2
      · rw [hweight, hv]
    · intro w hw hw0
      obtain ⟨v, hvC, rfl⟩ := hw
      have hv0 : v ≠ 0 := by
        intro h
        apply hw0
        rw [h]
        exact map_zero φ
      change d ≤ codeWeight (φ v)
      rw [hweight]
      exact hmin v hvC hv0

-- Dimension two codes: basis, weight identity, and the 3d <= 2n bound.

theorem w60_dim2_basis {α : Type} [Fintype α]
    {C : Submodule (ZMod 2) (α -> ZMod 2)}
    (hk : Module.finrank (ZMod 2) C = 2) :
    ∃ x y : α -> ZMod 2, x ∈ C ∧ y ∈ C ∧ x ≠ 0 ∧ y ≠ 0 ∧ x + y ≠ 0 ∧
      ∀ v ∈ C, ∃ a b : ZMod 2, v = a • x + b • y := by
  let b := Module.finBasisOfFinrankEq (ZMod 2) C hk
  refine ⟨(b 0).1, (b 1).1, (b 0).2, (b 1).2, ?_, ?_, ?_, ?_⟩
  · intro h
    exact b.ne_zero 0 (Subtype.ext h)
  · intro h
    exact b.ne_zero 1 (Subtype.ext h)
  · intro h
    have h2 : b 0 + b 1 = 0 := Subtype.ext h
    have h3 := congrArg (fun z : C => b.repr z 0) h2
    simp at h3
  · intro v hv
    refine ⟨b.repr ⟨v, hv⟩ 0, b.repr ⟨v, hv⟩ 1, ?_⟩
    have h2 : (⟨v, hv⟩ : C) =
        b.repr ⟨v, hv⟩ 0 • b 0 + b.repr ⟨v, hv⟩ 1 • b 1 := by
      conv_lhs => rw [← b.sum_repr ⟨v, hv⟩]
      rw [Fin.sum_univ_two]
    have h3 := congrArg Subtype.val h2
    simpa using h3

theorem w60_weight_triple_le {n : ℕ} (x y : Fin n -> ZMod 2) :
    codeWeight x + codeWeight y + codeWeight (x + y) ≤ 2 * n := by
  rw [w60_weight_eq_sum, w60_weight_eq_sum, w60_weight_eq_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc (∑ i, ((if x i ≠ 0 then 1 else 0) + (if y i ≠ 0 then 1 else 0) +
        (if (x + y) i ≠ 0 then 1 else 0)))
      ≤ ∑ _i : Fin n, 2 := by
        apply Finset.sum_le_sum
        intro i _
        rcases w60_zmod2_cases (x i) with hx | hx <;>
          rcases w60_zmod2_cases (y i) with hy | hy <;>
          simp [hx, hy, Pi.add_apply, show (1 : ZMod 2) + 1 = 0 from by decide]
    _ = 2 * n := by simp [Finset.sum_const, Finset.card_univ, mul_comm]

theorem w60_weight_add_identity {α : Type} [Fintype α] (x y : α -> ZMod 2) :
    codeWeight x + codeWeight y =
      codeWeight (x + y) +
        2 * (Finset.univ.filter (fun i => x i ≠ 0 ∧ y i ≠ 0)).card := by
  rw [w60_weight_eq_sum, w60_weight_eq_sum, w60_weight_eq_sum,
    Finset.card_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases w60_zmod2_cases (x i) with hx | hx <;>
    rcases w60_zmod2_cases (y i) with hy | hy <;>
    simp [hx, hy, Pi.add_apply, show (1 : ZMod 2) + 1 = 0 from by decide]

theorem w60_dot_eq_inter_card {α : Type} [Fintype α] (x y : α -> ZMod 2) :
    codeDot x y =
      ((Finset.univ.filter (fun i => x i ≠ 0 ∧ y i ≠ 0)).card : ZMod 2) := by
  have h1 : codeDot x y =
      ∑ i, (if x i ≠ 0 ∧ y i ≠ 0 then (1 : ZMod 2) else 0) := by
    unfold codeDot
    apply Finset.sum_congr rfl
    intro i _
    rcases w60_zmod2_cases (x i) with hx | hx <;>
      rcases w60_zmod2_cases (y i) with hy | hy <;>
      simp [hx, hy]
  rw [h1, ← Finset.sum_filter]
  simp

theorem w60_dim2_three_mul_le {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n -> ZMod 2)} {d : ℕ}
    (hk : Module.finrank (ZMod 2) C = 2) (hd : HasMinDist C d) :
    3 * d ≤ 2 * n := by
  obtain ⟨x, y, hxC, hyC, hx0, hy0, hxy0, -⟩ := w60_dim2_basis hk
  have h1 := hd.2 x hxC hx0
  have h2 := hd.2 y hyC hy0
  have h3 := hd.2 (x + y) (C.add_mem hxC hyC) hxy0
  have h4 := w60_weight_triple_le x y
  omega

-- Three-block dimension two codes, as in Propositions 2.5 and 2.6.
-- The generator rows are x = (1,1,0) and y = (0,1,1) on blocks of
-- sizes a, b, c. Their weights are a+b, b+c and a+c for x, y, x+y.

def w60_blockX (a b c : ℕ) : Fin a ⊕ Fin b ⊕ Fin c -> ZMod 2 :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => 0))

def w60_blockY (a b c : ℕ) : Fin a ⊕ Fin b ⊕ Fin c -> ZMod 2 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 1))

theorem w60_block_weights (a b c : ℕ) :
    codeWeight (w60_blockX a b c) = a + b ∧
    codeWeight (w60_blockY a b c) = b + c ∧
    codeWeight (w60_blockX a b c + w60_blockY a b c) = a + c ∧
    codeDot (w60_blockX a b c) (w60_blockY a b c) = (b : ZMod 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [w60_blockX, w60_blockY, w60_weight_eq_sum, codeDot,
      Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ,
      Pi.add_apply, show (1 : ZMod 2) + 1 = 0 from by decide, add_assoc]

theorem w60_block_code {a b c D : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hD1 : D ≤ a + b) (hD2 : D ≤ b + c) (hD3 : D ≤ a + c)
    (hDwit : D = a + b ∨ D = b + c ∨ D = a + c)
    (hgram : ((a + b : ℕ) : ZMod 2) * ((b + c : ℕ) : ZMod 2) +
      (b : ZMod 2) = 1) :
    ∃ C : Submodule (ZMod 2) (Fin (a + (b + c)) -> ZMod 2),
      Module.finrank (ZMod 2) C = 2 ∧ IsLCD C ∧ HasMinDist C D := by
  obtain ⟨hwx, hwy, hwxy, hdxy⟩ := w60_block_weights a b c
  set x := w60_blockX a b c with hxdef
  set y := w60_blockY a b c with hydef
  have hx0 : x ≠ 0 := by
    intro h
    have h2 := congrFun h (Sum.inl ⟨0, ha⟩)
    simp [hxdef, w60_blockX] at h2
  have hy0 : y ≠ 0 := by
    intro h
    have h2 := congrFun h (Sum.inr (Sum.inr ⟨0, hc⟩))
    simp [hydef, w60_blockY] at h2
  have hxy0 : x + y ≠ 0 := by
    intro h
    have h2 := congrFun h (Sum.inl ⟨0, ha⟩)
    simp [hxdef, hydef, w60_blockX, w60_blockY, Pi.add_apply] at h2
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin 2 -> ZMod 2) →ₗ[ZMod 2]
      (Fin a ⊕ Fin b ⊕ Fin c -> ZMod 2),
      ∀ t : Fin 2 -> ZMod 2, ψ t = t 0 • x + t 1 • y := by
    refine ⟨{ toFun := fun t => t 0 • x + t 1 • y
              map_add' := ?_
              map_smul' := ?_ }, fun t => rfl⟩
    · intro s t
      simp [Pi.add_apply, add_smul, add_add_add_comm]
    · intro a t
      simp [Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]
  have hψx : ψ (Pi.single 0 1) = x := by simp [hψ]
  have hψy : ψ (Pi.single 1 1) = y := by simp [hψ]
  have hψxy : ψ (fun _ => 1) = x + y := by simp [hψ]
  have hinj : Function.Injective ψ := by
    intro s t hst
    have h1 := congrFun hst (Sum.inl ⟨0, ha⟩)
    have h2 := congrFun hst (Sum.inr (Sum.inr ⟨0, hc⟩))
    simp [hψ, hxdef, hydef, w60_blockX, w60_blockY, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at h1 h2
    funext i
    fin_cases i
    · exact h1
    · exact h2
  have hfinrank : Module.finrank (ZMod 2) ψ.range = 2 := by
    rw [LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fintype_fun_eq_card]
    simp
  have hLCD : IsLCD ψ.range := by
    intro v hv horth
    obtain ⟨t, rfl⟩ := hv
    have heq1 : codeDot (ψ t) x = 0 :=
      horth x ⟨Pi.single 0 1, hψx⟩
    have heq2 : codeDot (ψ t) y = 0 :=
      horth y ⟨Pi.single 1 1, hψy⟩
    rw [hψ, w60_dot_add_left, w60_dot_smul_left, w60_dot_smul_left,
      w60_dot_self, hwx, w60_dot_comm y x, hdxy] at heq1
    rw [hψ, w60_dot_add_left, w60_dot_smul_left, w60_dot_smul_left,
      hdxy, w60_dot_self, hwy] at heq2
    rcases w60_zmod2_cases (((a + b : ℕ) : ZMod 2)) with hX | hX <;>
      rcases w60_zmod2_cases (((b + c : ℕ) : ZMod 2)) with hY | hY <;>
      rcases w60_zmod2_cases ((b : ZMod 2)) with hB | hB <;>
      rcases w60_zmod2_cases (t 0) with ht0 | ht0 <;>
      rcases w60_zmod2_cases (t 1) with ht1 | ht1 <;>
      simp [hψ, hX, hY, hB, ht0, ht1] at heq1 heq2 hgram ⊢
  have hdist : HasMinDist ψ.range D := by
    constructor
    · rcases hDwit with hD | hD | hD
      · exact ⟨x, ⟨Pi.single 0 1, hψx⟩, hx0, by rw [hwx, ← hD]⟩
      · exact ⟨y, ⟨Pi.single 1 1, hψy⟩, hy0, by rw [hwy, ← hD]⟩
      · exact ⟨x + y, ⟨fun _ => 1, hψxy⟩, hxy0, by rw [hwxy, ← hD]⟩
    · intro v hv hv0
      obtain ⟨t, rfl⟩ := hv
      have ht : t 0 = 1 ∨ t 1 = 1 := by
        by_contra h
        push Not at h
        rcases w60_zmod2_cases (t 0) with ht0 | ht0
        · rcases w60_zmod2_cases (t 1) with ht1 | ht1
          · apply hv0
            simp [hψ, ht0, ht1]
          · exact h.2 ht1
        · exact h.1 ht0
      rcases w60_zmod2_cases (t 0) with ht0 | ht0 <;>
        rcases w60_zmod2_cases (t 1) with ht1 | ht1 <;>
        simp [hψ, ht0, ht1, hwx, hwy, hwxy] at ht ⊢
      · omega
      · omega
      · omega
  obtain ⟨C, hCfin, hCLCD, hCdist⟩ := w60_transport
    ((Equiv.sumCongr (Equiv.refl (Fin a)) finSumFinEquiv).trans
      finSumFinEquiv) ψ.range
  exact ⟨C, by rw [hCfin, hfinrank], hCLCD hLCD, hCdist D hdist⟩

theorem w60_block_code_fin {a b c D n : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hsum : a + (b + c) = n)
    (hD1 : D ≤ a + b) (hD2 : D ≤ b + c) (hD3 : D ≤ a + c)
    (hDwit : D = a + b ∨ D = b + c ∨ D = a + c)
    (hgram : ((a + b : ℕ) : ZMod 2) * ((b + c : ℕ) : ZMod 2) +
      (b : ZMod 2) = 1) :
    ∃ C : Submodule (ZMod 2) (Fin n -> ZMod 2),
      Module.finrank (ZMod 2) C = 2 ∧ IsLCD C ∧ HasMinDist C D := by
  obtain ⟨C, hk, hLCD, hd⟩ := w60_block_code ha hc hD1 hD2 hD3 hDwit hgram
  obtain ⟨C', hk', hLCD', hd'⟩ := w60_transport (finCongr hsum) C
  exact ⟨C', by rw [hk', hk], hLCD' hLCD, hd' D hd⟩

theorem w60_cast_two_mul_add (m r : ℕ) :
    ((2 * m + r : ℕ) : ZMod 2) = (r : ZMod 2) := by
  push_cast
  simp [show (2 : ZMod 2) = 0 from by decide]

theorem w60_lcd_of_orth_pair {α : Type} [Fintype α]
    {C : Submodule (ZMod 2) (α -> ZMod 2)} {x y v : α -> ZMod 2}
    (hLCD : IsLCD C)
    (hspan : ∀ w ∈ C, ∃ a b : ZMod 2, w = a • x + b • y)
    (hvC : v ∈ C) (hx : codeDot v x = 0) (hy : codeDot v y = 0) :
    v = 0 := by
  apply hLCD v hvC
  intro w hw
  obtain ⟨a, b, rfl⟩ := hspan w hw
  rw [w60_dot_add_right, w60_dot_smul_right, w60_dot_smul_right, hx, hy]
  simp

theorem w60_dim2_no_achieve {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n -> ZMod 2)}
    (hk : Module.finrank (ZMod 2) C = 2) (hLCD : IsLCD C)
    (hd : HasMinDist C (2 * n / 3)) (hmod : n % 6 = 0 ∨ n % 6 = 5) :
    False := by
  obtain ⟨x, y, hxC, hyC, hx0, hy0, hxy0, hspan⟩ := w60_dim2_basis hk
  have hwx := hd.2 x hxC hx0
  have hwy := hd.2 y hyC hy0
  have hwxy := hd.2 (x + y) (C.add_mem hxC hyC) hxy0
  have hsum := w60_weight_triple_le x y
  have hid := w60_weight_add_identity x y
  have hdotxy : codeDot x y =
      ((Finset.univ.filter (fun i => x i ≠ 0 ∧ y i ≠ 0)).card : ZMod 2) :=
    w60_dot_eq_inter_card x y
  rcases hmod with hmod | hmod
  · obtain ⟨m, hm⟩ : ∃ m, n = 6 * m := ⟨n / 6, by omega⟩
    have hD : 2 * n / 3 = 4 * m := by omega
    rw [hD] at hwx hwy hwxy
    have e1 : codeWeight x = 4 * m := by omega
    have e2 : codeWeight y = 4 * m := by omega
    have e3 : codeWeight (x + y) = 4 * m := by omega
    have hinter : (Finset.univ.filter (fun i => x i ≠ 0 ∧ y i ≠ 0)).card =
        2 * m := by omega
    apply hx0
    apply w60_lcd_of_orth_pair hLCD hspan hxC
    · rw [w60_dot_self, e1, show 4 * m = 2 * (2 * m) + 0 from by ring,
        w60_cast_two_mul_add]
      simp
    · rw [hdotxy, hinter, show 2 * m = 2 * m + 0 from by ring,
        w60_cast_two_mul_add]
      simp
  · obtain ⟨m, hm⟩ : ∃ m, n = 6 * m + 5 := ⟨n / 6, by omega⟩
    have hD : 2 * n / 3 = 4 * m + 3 := by omega
    rw [hD] at hwx hwy hwxy
    have hcases :
        (codeWeight x = 4 * m + 4 ∧ codeWeight y = 4 * m + 3 ∧
          codeWeight (x + y) = 4 * m + 3) ∨
        (codeWeight x = 4 * m + 3 ∧ codeWeight y = 4 * m + 4 ∧
          codeWeight (x + y) = 4 * m + 3) ∨
        (codeWeight x = 4 * m + 3 ∧ codeWeight y = 4 * m + 3 ∧
          codeWeight (x + y) = 4 * m + 4) := by omega
    rcases hcases with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · have hinter : (Finset.univ.filter
          (fun i => x i ≠ 0 ∧ y i ≠ 0)).card = 2 * m + 2 := by omega
      apply hx0
      apply w60_lcd_of_orth_pair hLCD hspan hxC
      · rw [w60_dot_self, e1, show 4 * m + 4 = 2 * (2 * m + 2) + 0 from by ring,
          w60_cast_two_mul_add]
        simp
      · rw [hdotxy, hinter, show 2 * m + 2 = 2 * (m + 1) + 0 from by ring,
          w60_cast_two_mul_add]
        simp
    · have hinter : (Finset.univ.filter
          (fun i => x i ≠ 0 ∧ y i ≠ 0)).card = 2 * m + 2 := by omega
      apply hy0
      apply w60_lcd_of_orth_pair hLCD hspan hyC
      · rw [w60_dot_comm y x, hdotxy, hinter,
          show 2 * m + 2 = 2 * (m + 1) + 0 from by ring,
          w60_cast_two_mul_add]
        simp
      · rw [w60_dot_self, e2, show 4 * m + 4 = 2 * (2 * m + 2) + 0 from by ring,
          w60_cast_two_mul_add]
        simp
    · have hinter : (Finset.univ.filter
          (fun i => x i ≠ 0 ∧ y i ≠ 0)).card = 2 * m + 1 := by omega
      have hdxx : codeDot x x = 1 := by
        rw [w60_dot_self, e1, show 4 * m + 3 = 2 * (2 * m + 1) + 1 from by ring,
          w60_cast_two_mul_add]
        simp
      have hdyy : codeDot y y = 1 := by
        rw [w60_dot_self, e2, show 4 * m + 3 = 2 * (2 * m + 1) + 1 from by ring,
          w60_cast_two_mul_add]
        simp
      have hdxy1 : codeDot x y = 1 := by
        rw [hdotxy, hinter, w60_cast_two_mul_add]
        simp
      apply hxy0
      apply w60_lcd_of_orth_pair hLCD hspan (C.add_mem hxC hyC)
      · rw [w60_dot_add_left, hdxx, w60_dot_comm y x, hdxy1]
        decide
      · rw [w60_dot_add_left, hdxy1, hdyy]
        decide

theorem prove_claim_1 : claim_1 := by
  intro n _
  apply w60_LCDval_le_of_forall
  rintro d ⟨C, hk, -, hd⟩
  have h := w60_dim2_three_mul_le hk hd
  omega

theorem prove_claim_2 : claim_2 := by
  intro n hn hmod
  apply le_antisymm (prove_claim_1 n hn)
  rcases hmod with hmod | hmod | hmod | hmod
  · obtain ⟨m, hm⟩ : ∃ m, n = 6 * m + 7 := ⟨n / 6 - 1, by omega⟩
    obtain ⟨C, hk, hLCD, hd⟩ := w60_block_code_fin (a := 2 * m + 3)
      (b := 2 * m + 1) (c := 2 * m + 3) (D := 2 * n / 3) (n := n)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (by
        obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m <;> push_cast <;>
          rcases w60_zmod2_cases ((k : ℕ) : ZMod 2) with h | h <;> rw [h] <;> decide)
    exact w60_le_LCDval C hk hLCD hd
  · obtain ⟨m, hm⟩ : ∃ m, n = 6 * m + 2 := ⟨n / 6, by omega⟩
    obtain ⟨C, hk, hLCD, hd⟩ := w60_block_code_fin (a := 2 * m + 1)
      (b := 2 * m) (c := 2 * m + 1) (D := 2 * n / 3) (n := n)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (by
        obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m <;> push_cast <;>
          rcases w60_zmod2_cases ((k : ℕ) : ZMod 2) with h | h <;> rw [h] <;> decide)
    exact w60_le_LCDval C hk hLCD hd
  · obtain ⟨m, hm⟩ : ∃ m, n = 6 * m + 3 := ⟨n / 6, by omega⟩
    obtain ⟨C, hk, hLCD, hd⟩ := w60_block_code_fin (a := 2 * m + 1)
      (b := 2 * m + 1) (c := 2 * m + 1) (D := 2 * n / 3) (n := n)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (by
        obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m <;> push_cast <;>
          rcases w60_zmod2_cases ((k : ℕ) : ZMod 2) with h | h <;> rw [h] <;> decide)
    exact w60_le_LCDval C hk hLCD hd
  · obtain ⟨m, hm⟩ : ∃ m, n = 6 * m + 4 := ⟨n / 6, by omega⟩
    obtain ⟨C, hk, hLCD, hd⟩ := w60_block_code_fin (a := 2 * m + 1)
      (b := 2 * m + 2) (c := 2 * m + 1) (D := 2 * n / 3) (n := n)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inr (Or.inr (by omega))) (by
        obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m <;> push_cast <;>
          rcases w60_zmod2_cases ((k : ℕ) : ZMod 2) with h | h <;> rw [h] <;> decide)
    exact w60_le_LCDval C hk hLCD hd

theorem prove_claim_3 : claim_3 := by
  intro n hn hmod
  apply le_antisymm
  · apply w60_LCDval_le_of_forall
    rintro d ⟨C, hk, hLCD, hd⟩
    have h3 := w60_dim2_three_mul_le hk hd
    have hne : d ≠ 2 * n / 3 := by
      intro hdeq
      rw [hdeq] at hd
      exact w60_dim2_no_achieve hk hLCD hd hmod
    omega
  · rcases hmod with hmod | hmod
    · obtain ⟨m, hm⟩ : ∃ m, n = 6 * m + 6 := ⟨n / 6 - 1, by omega⟩
      obtain ⟨C, hk, hLCD, hd⟩ := w60_block_code_fin (a := 2 * m + 3)
        (b := 2 * m + 1) (c := 2 * m + 2) (D := 2 * n / 3 - 1) (n := n)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (Or.inl (by omega))) (by
          obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m <;> push_cast <;>
            rcases w60_zmod2_cases ((k : ℕ) : ZMod 2) with h | h <;> rw [h] <;> decide)
      exact w60_le_LCDval C hk hLCD hd
    · obtain ⟨m, hm⟩ : ∃ m, n = 6 * m + 5 := ⟨n / 6, by omega⟩
      obtain ⟨C, hk, hLCD, hd⟩ := w60_block_code_fin (a := 2 * m + 1)
        (b := 2 * m + 1) (c := 2 * m + 3) (D := 2 * n / 3 - 1) (n := n)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (by
          obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m <;> push_cast <;>
            rcases w60_zmod2_cases ((k : ℕ) : ZMod 2) with h | h <;> rw [h] <;> decide)
      exact w60_le_LCDval C hk hLCD hd

-- Codimension bound by pigeonhole on parity-check columns, and the
-- construction for Proposition 3.2.

theorem w60_sum_eq_weight_cast {α : Type} [Fintype α] (v : α -> ZMod 2) :
    (∑ i, v i) = (codeWeight v : ZMod 2) := by
  have h3 : ∀ i : α, v i = (if v i ≠ 0 then (1 : ZMod 2) else 0) := by
    intro i
    rcases w60_zmod2_cases (v i) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl (fun i _ => h3 i), ← Finset.sum_filter]
  unfold codeWeight
  simp

theorem w60_weight_single {n : ℕ} (j : Fin n) :
    codeWeight (Pi.single j (1 : ZMod 2)) = 1 := by
  rw [w60_weight_eq_sum]
  simp [Pi.single_apply]

theorem w60_weight_single_add_single {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    codeWeight (Pi.single j (1 : ZMod 2) + Pi.single k (1 : ZMod 2)) = 2 := by
  unfold codeWeight
  have hset : Finset.univ.filter
      (fun i : Fin n => ((Pi.single j (1 : ZMod 2) + Pi.single k (1 : ZMod 2) : Fin n -> ZMod 2)) i ≠ 0) =
      {j, k} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hi
      by_contra hcon
      push Not at hcon
      apply hi
      simp [Pi.add_apply, Pi.single_apply, hcon.1, hcon.2,
        Ne.symm hcon.1, Ne.symm hcon.2]
    · rintro (rfl | rfl)
      · simp [Pi.add_apply, Pi.single_apply, hjk]
      · simp [Pi.add_apply, Pi.single_apply, Ne.symm hjk]
  rw [hset, Finset.card_pair hjk]

theorem w60_dot_single_right {n : ℕ} (u : Fin n -> ZMod 2) (j : Fin n) :
    codeDot u (Pi.single j (1 : ZMod 2)) = u j := by
  unfold codeDot
  simp [Pi.single_apply]

theorem w60_codim_le_two {n i d : ℕ}
    {C : Submodule (ZMod 2) (Fin n -> ZMod 2)}
    (hi : i ≤ n) (hk : Module.finrank (ZMod 2) C = n - i)
    (hd : HasMinDist C d) (hn : 2 ^ i ≤ n) : d ≤ 2 := by
  by_contra hcon
  push Not at hcon
  have hquot : Module.finrank (ZMod 2)
      ((Fin n -> ZMod 2) ⧸ C) = i := by
    have h := Submodule.finrank_quotient_add_finrank C
    rw [hk, Module.finrank_fintype_fun_eq_card] at h
    simp at h
    omega
  let e : ((Fin n -> ZMod 2) ⧸ C) ≃ₗ[ZMod 2] (Fin i -> ZMod 2) :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [hquot, Module.finrank_fintype_fun_eq_card]
      simp)
  let φ : (Fin n -> ZMod 2) →ₗ[ZMod 2] (Fin i -> ZMod 2) :=
    e.toLinearMap.comp C.mkQ
  have hmem : ∀ v : Fin n -> ZMod 2, v ∈ C ↔ φ v = 0 := by
    intro v
    have hker : LinearMap.ker φ = C := by
      unfold φ
      rw [LinearMap.ker_comp_of_ker_eq_bot C.mkQ (LinearEquiv.ker e),
        Submodule.ker_mkQ]
    rw [← hker]
    exact LinearMap.mem_ker
  have hcol_ne : ∀ j : Fin n, φ (Pi.single j (1 : ZMod 2)) ≠ 0 := by
    intro j hj
    have hjC : Pi.single j (1 : ZMod 2) ∈ C := (hmem _).2 hj
    have h := hd.2 _ hjC (by
      intro h0
      have h2 := congrFun h0 j
      simp at h2)
    rw [w60_weight_single] at h
    omega
  have hcol_inj : Function.Injective
      (fun j : Fin n => φ (Pi.single j (1 : ZMod 2))) := by
    intro j k hjk
    by_contra hne
    have hsumC : Pi.single j (1 : ZMod 2) + Pi.single k (1 : ZMod 2) ∈ C := by
      apply (hmem _).2
      change φ (Pi.single j (1 : ZMod 2)) = φ (Pi.single k (1 : ZMod 2)) at hjk
      rw [map_add, hjk]
      funext t
      simp [Pi.add_apply, CharTwo.add_self_eq_zero]
    have h := hd.2 _ hsumC (by
      intro h0
      have h2 := congrFun h0 j
      simp [Pi.add_apply, Pi.single_apply, hne] at h2)
    rw [w60_weight_single_add_single hne] at h
    omega
  have hcard : n ≤ (Finset.univ.filter
      (fun v : Fin i -> ZMod 2 => v ≠ 0)).card := by
    have h := Finset.card_le_card_of_injOn
      (fun j : Fin n => φ (Pi.single j (1 : ZMod 2)))
      (s := Finset.univ) (t := Finset.univ.filter
        (fun v : Fin i -> ZMod 2 => v ≠ 0))
      (by
        intro j _
        simp [hcol_ne j])
      (by
        intro j _ k _ hjk
        exact hcol_inj hjk)
    simpa using h
  have hfilter : (Finset.univ.filter
      (fun v : Fin i -> ZMod 2 => v ≠ 0)).card + 1 = 2 ^ i := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin i -> ZMod 2)))
      (fun v => v ≠ 0)
    have hneg : (Finset.univ.filter
        (fun v : Fin i -> ZMod 2 => ¬ v ≠ 0)).card = 1 := by
      have : Finset.univ.filter (fun v : Fin i -> ZMod 2 => ¬ v ≠ 0) =
          {0} := by
        ext v
        simp
      rw [this]
      simp
    rw [hneg] at h
    have huniv : (Finset.univ : Finset (Fin i -> ZMod 2)).card = 2 ^ i := by
      simp [Fintype.card_fun]
    omega
  omega

theorem prove_claim_4 : claim_4 := by
  intro n C d hn hk hd
  exact w60_codim_le_two (i := 3) (by omega) hk hd (by omega)

theorem w60_prop32_code {i n : ℕ} (hi : 2 ≤ i) (hn : 2 ^ i ≤ n) :
    ∃ C : Submodule (ZMod 2) (Fin n -> ZMod 2),
      Module.finrank (ZMod 2) C = n - i ∧ IsLCD C ∧ HasMinDist C 2 := by
  have hi_le_n : i ≤ n := by
    have h := Nat.lt_two_pow_self (n := i)
    omega
  have hni : 2 ≤ n - i := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    have h1 : j < 2 ^ j := Nat.lt_two_pow_self
    have h2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h3 : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
    omega
  set a : Fin i -> ZMod 2 :=
    Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1 with hadef
  have hwa : codeWeight a = 2 := by
    rw [hadef]
    exact w60_weight_single_add_single (by
      simp [Fin.ext_iff])
  have haa : codeDot a a = 0 := by
    rw [w60_dot_self, hwa]
    decide
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin (n - i) -> ZMod 2) →ₗ[ZMod 2]
      (Fin (n - i) ⊕ Fin i -> ZMod 2),
      ∀ u, ψ u = Sum.elim u ((∑ j, u j) • a) := by
    refine ⟨{ toFun := fun u => Sum.elim u ((∑ j, u j) • a)
              map_add' := ?_
              map_smul' := ?_ }, fun u => rfl⟩
    · intro u w
      funext s
      cases s with
      | inl j => simp [Sum.elim_inl, Pi.add_apply]
      | inr t =>
        simp [Sum.elim_inr, Pi.add_apply, Finset.sum_add_distrib, add_smul]
    · intro c u
      funext s
      cases s with
      | inl j => simp [Sum.elim_inl, Pi.smul_apply]
      | inr t =>
        simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
          ← Finset.mul_sum, RingHom.id_apply]
        ring
  have hinj : Function.Injective ψ := by
    intro u w huw
    funext j
    have h := congrFun huw (Sum.inl j)
    simpa [hψ] using h
  have hfinrank : Module.finrank (ZMod 2) ψ.range = n - i := by
    rw [LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fintype_fun_eq_card]
    simp
  have hdot : ∀ u w : Fin (n - i) -> ZMod 2,
      codeDot (ψ u) (ψ w) = codeDot u w := by
    intro u w
    unfold codeDot
    rw [hψ, hψ, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hright : (∑ t : Fin i, ((∑ j, u j) • a) t * ((∑ j, w j) • a) t) =
        0 := by
      have h1 : (∑ t : Fin i, ((∑ j, u j) • a) t * ((∑ j, w j) • a) t) =
          (∑ j, u j) * (∑ j, w j) * codeDot a a := by
        unfold codeDot
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        simp [Pi.smul_apply, smul_eq_mul]
        ring
      rw [h1, haa]
      simp
    rw [hright, add_zero]
  have hLCD : IsLCD ψ.range := by
    intro v hv horth
    obtain ⟨u, rfl⟩ := hv
    have hu : u = 0 := by
      funext j
      have h := horth (ψ (Pi.single j 1)) ⟨Pi.single j 1, rfl⟩
      rw [hdot, w60_dot_single_right] at h
      simpa using h
    rw [hu]
    exact map_zero ψ
  have hweight : ∀ u : Fin (n - i) -> ZMod 2,
      codeWeight (ψ u) = codeWeight u + codeWeight ((∑ j, u j) • a) := by
    intro u
    rw [w60_weight_eq_sum, w60_weight_eq_sum, w60_weight_eq_sum, hψ,
      Fintype.sum_sum_type]
    congr 1
  have hdist : HasMinDist ψ.range 2 := by
    have hni0 : 0 < n - i := by omega
    have hni1 : 1 < n - i := by omega
    constructor
    · refine ⟨ψ (Pi.single ⟨0, hni0⟩ 1 + Pi.single ⟨1, hni1⟩ 1),
        ⟨_, rfl⟩, ?_, ?_⟩
      · intro h0
        have h1 := hinj (a₁ := Pi.single ⟨0, hni0⟩ (1 : ZMod 2) +
          Pi.single ⟨1, hni1⟩ (1 : ZMod 2)) (a₂ := 0) (by
          rw [h0]
          exact (map_zero ψ).symm)
        have h2 := congrFun h1 ⟨0, hni0⟩
        simp [Pi.add_apply, Pi.single_apply] at h2
      · rw [hweight]
        have hw : codeWeight ((Pi.single ⟨0, hni0⟩ (1 : ZMod 2) +
            Pi.single ⟨1, hni1⟩ (1 : ZMod 2) : Fin (n - i) -> ZMod 2)) = 2 :=
          w60_weight_single_add_single (by simp [Fin.ext_iff])
        have hsum : (∑ j : Fin (n - i),
            ((Pi.single ⟨0, hni0⟩ (1 : ZMod 2) +
            Pi.single ⟨1, hni1⟩ (1 : ZMod 2) : Fin (n - i) -> ZMod 2)) j) = 0 := by
          rw [w60_sum_eq_weight_cast, hw]
          decide
        rw [hw, hsum]
        simp [w60_weight_eq_sum]
    · intro v hv hv0
      obtain ⟨u, rfl⟩ := hv
      have hu0 : u ≠ 0 := by
        intro h
        apply hv0
        rw [h]
        exact map_zero ψ
      rw [hweight]
      rcases w60_zmod2_cases (∑ j, u j) with hs | hs
      · rw [hs]
        simp only [zero_smul]
        have h0 : codeWeight (0 : Fin i -> ZMod 2) = 0 := by
          rw [w60_weight_eq_sum]
          simp
        rw [h0, add_zero]
        have hwu : codeWeight u ≠ 1 := by
          intro h1
          rw [w60_sum_eq_weight_cast, h1] at hs
          norm_num at hs
        have hpos := w60_weight_pos hu0
        omega
      · rw [hs, one_smul, hwa]
        have hpos := w60_weight_pos hu0
        omega
  obtain ⟨C, hCfin, hCLCD, hCdist⟩ := w60_transport
    (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hi_le_n))) ψ.range
  exact ⟨C, by rw [hCfin, hfinrank], hCLCD hLCD, hCdist 2 hdist⟩

theorem prove_claim_5 : claim_5 := by
  intro i n hi hn
  apply le_antisymm
  · apply w60_LCDval_le_of_forall
    rintro d ⟨C, hk, -, hd⟩
    have hi_le_n : i ≤ n := by
      have h := Nat.lt_two_pow_self (n := i)
      omega
    exact w60_codim_le_two hi_le_n hk hd hn
  · obtain ⟨C, hk, hLCD, hd⟩ := w60_prop32_code hi hn
    exact w60_le_LCDval C hk hLCD hd

-- Nondegenerate subcodes of codimension one and two, for Proposition 3.6.

theorem w60_codim1_subcode {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n -> ZMod 2)} {v : Fin n -> ZMod 2}
    (hLCD : IsLCD C) (hvC : v ∈ C) (hvv : codeDot v v = 1) :
    ∃ C' ≤ C, Module.finrank (ZMod 2) C' =
      Module.finrank (ZMod 2) C - 1 ∧ IsLCD C' := by
  obtain ⟨φ, hφ⟩ : ∃ φ : C →ₗ[ZMod 2] ZMod 2,
      ∀ u : C, φ u = codeDot u.1 v := by
    refine ⟨{ toFun := fun u => codeDot u.1 v
              map_add' := ?_
              map_smul' := ?_ }, fun u => rfl⟩
    · intro u w
      simp [w60_dot_add_left]
    · intro a u
      simp [w60_dot_smul_left, smul_eq_mul, RingHom.id_apply]
  have hsurj : Function.Surjective φ := by
    intro a
    refine ⟨a • ⟨v, hvC⟩, ?_⟩
    rw [hφ]
    simp [w60_dot_smul_left, hvv]
  refine ⟨Submodule.map C.subtype (LinearMap.ker φ), ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨w, -, rfl⟩ := hu
    exact w.2
  · rw [Submodule.finrank_map_subtype_eq]
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj] at h
    simp at h
    omega
  · have hmem : ∀ u : Fin n -> ZMod 2,
        u ∈ Submodule.map C.subtype (LinearMap.ker φ) ↔
          u ∈ C ∧ codeDot u v = 0 := by
      intro u
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨w.2, ?_⟩
        have : φ w = 0 := hw
        rwa [hφ] at this
      · rintro ⟨huC, hu⟩
        exact ⟨⟨u, huC⟩, by show φ ⟨u, huC⟩ = 0; rw [hφ]; exact hu, rfl⟩
    intro u hu horth
    obtain ⟨huC, huv⟩ := (hmem u).1 hu
    apply hLCD u huC
    intro w hwC
    set w' := w + (codeDot w v) • v with hw'def
    have hw'C : w' ∈ Submodule.map C.subtype (LinearMap.ker φ) := by
      rw [hmem]
      refine ⟨C.add_mem hwC (C.smul_mem _ hvC), ?_⟩
      rw [hw'def, w60_dot_add_left, w60_dot_smul_left, hvv]
      simp [CharTwo.add_self_eq_zero]
    have hweq : w = w' + (codeDot w v) • v := by
      rw [hw'def, add_assoc, ← add_smul]
      simp [CharTwo.add_self_eq_zero]
    rw [hweq, w60_dot_add_right, horth w' hw'C, w60_dot_smul_right, huv]
    simp

theorem w60_codim2_subcode {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n -> ZMod 2)}
    {v w : Fin n -> ZMod 2}
    (hLCD : IsLCD C) (hvC : v ∈ C) (hwC : w ∈ C)
    (hvv : codeDot v v = 0) (hww : codeDot w w = 0)
    (hvw : codeDot v w = 1) :
    ∃ C' ≤ C, Module.finrank (ZMod 2) C' =
      Module.finrank (ZMod 2) C - 2 ∧ IsLCD C' := by
  obtain ⟨φ, hφ⟩ : ∃ φ : C →ₗ[ZMod 2] (Fin 2 -> ZMod 2),
      ∀ u : C, φ u = fun i => if i = 0 then codeDot u.1 v
        else codeDot u.1 w := by
    refine ⟨{ toFun := fun u => fun i => if i = 0 then codeDot u.1 v
                else codeDot u.1 w
              map_add' := ?_
              map_smul' := ?_ }, fun u => rfl⟩
    · intro u z
      funext i
      by_cases hi : i = 0 <;> simp [hi, w60_dot_add_left, Pi.add_apply]
    · intro a u
      funext i
      by_cases hi : i = 0 <;>
        simp [hi, w60_dot_smul_left, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
  have hsurj : Function.Surjective φ := by
    intro t
    refine ⟨t 1 • ⟨v, hvC⟩ + t 0 • ⟨w, hwC⟩, ?_⟩
    funext i
    fin_cases i
    · simp [hφ, w60_dot_add_left, w60_dot_smul_left, hvv,
        w60_dot_comm w v, hvw]
    · simp [hφ, w60_dot_add_left, w60_dot_smul_left, hww, hvw]
  refine ⟨Submodule.map C.subtype (LinearMap.ker φ), ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨z, -, rfl⟩ := hu
    exact z.2
  · rw [Submodule.finrank_map_subtype_eq]
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj] at h
    simp [Module.finrank_fintype_fun_eq_card] at h
    omega
  · have hmem : ∀ u : Fin n -> ZMod 2,
        u ∈ Submodule.map C.subtype (LinearMap.ker φ) ↔
          u ∈ C ∧ codeDot u v = 0 ∧ codeDot u w = 0 := by
      intro u
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hz0 : φ z = 0 := hz
        refine ⟨z.2, ?_, ?_⟩
        · have h := congrFun hz0 0
          simpa [hφ] using h
        · have h := congrFun hz0 1
          simpa [hφ] using h
      · rintro ⟨huC, huv, huw⟩
        refine ⟨⟨u, huC⟩, ?_, rfl⟩
        show φ ⟨u, huC⟩ = 0
        rw [hφ]
        funext i
        fin_cases i
        · simpa using huv
        · simpa using huw
    intro u hu horth
    obtain ⟨huC, huv, huw⟩ := (hmem u).1 hu
    apply hLCD u huC
    intro z hzC
    set z' := z + (codeDot z w) • v + (codeDot z v) • w with hz'def
    have hz'C : z' ∈ Submodule.map C.subtype (LinearMap.ker φ) := by
      rw [hmem]
      refine ⟨C.add_mem (C.add_mem hzC (C.smul_mem _ hvC))
        (C.smul_mem _ hwC), ?_, ?_⟩
      · rw [hz'def, w60_dot_add_left, w60_dot_add_left,
          w60_dot_smul_left, w60_dot_smul_left, hvv, w60_dot_comm w v, hvw]
        simp [CharTwo.add_self_eq_zero]
      · rw [hz'def, w60_dot_add_left, w60_dot_add_left,
          w60_dot_smul_left, w60_dot_smul_left, hvw, hww]
        simp [CharTwo.add_self_eq_zero]
    have hzeq : z = z' + (codeDot z w) • v + (codeDot z v) • w := by
      have h1 : (codeDot z w) • v + (codeDot z w) • v = 0 := by
        rw [← add_smul]
        simp [CharTwo.add_self_eq_zero]
      have h2 : (codeDot z v) • w + (codeDot z v) • w = 0 := by
        rw [← add_smul]
        simp [CharTwo.add_self_eq_zero]
      have hsum : z' + (codeDot z w) • v + (codeDot z v) • w = z := by
        rw [hz'def]
        calc z + (codeDot z w) • v + (codeDot z v) • w +
              (codeDot z w) • v + (codeDot z v) • w
            = z + ((codeDot z w) • v + (codeDot z w) • v) +
              ((codeDot z v) • w + (codeDot z v) • w) := by abel
          _ = z := by rw [h1, h2]; simp
      exact hsum.symm
    rw [hzeq, w60_dot_add_right, w60_dot_add_right, horth z' hz'C,
      w60_dot_smul_right, w60_dot_smul_right, huv, huw]
    simp

theorem w60_exists_orth_ne {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n -> ZMod 2)} {v : Fin n -> ZMod 2}
    (hLCD : IsLCD C) (hvC : v ∈ C) (hv0 : v ≠ 0) :
    ∃ w ∈ C, codeDot v w = 1 := by
  by_contra h
  push Not at h
  apply hv0
  apply hLCD v hvC
  intro w hwC
  rcases w60_zmod2_cases (codeDot v w) with h0 | h1
  · exact h0
  · exact absurd h1 (h w hwC)

theorem w60_even_of_alt : ∀ (k n : ℕ)
    (C : Submodule (ZMod 2) (Fin n -> ZMod 2)),
    Module.finrank (ZMod 2) C = k -> IsLCD C ->
    (∀ v ∈ C, codeDot v v = 0) -> Even k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n C hk hLCD halt
    match k with
    | 0 => exact ⟨0, rfl⟩
    | 1 =>
      obtain ⟨v, hvC, hv0⟩ := w60_exists_ne_zero_mem (C := C) (by omega)
      obtain ⟨w, hwC, hvw⟩ := w60_exists_orth_ne hLCD hvC hv0
      have hspan : Submodule.span (ZMod 2) {v} = C := by
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [Submodule.span_le]
          exact Set.singleton_subset_iff.2 hvC
        · rw [finrank_span_singleton hv0, hk]
      have hwspan : w ∈ Submodule.span (ZMod 2) {v} := by
        rw [hspan]; exact hwC
      rw [Submodule.mem_span_singleton] at hwspan
      obtain ⟨a, ha⟩ := hwspan
      rw [← ha, w60_dot_smul_right, halt v hvC] at hvw
      simp at hvw
    | k + 2 =>
      obtain ⟨v, hvC, hv0⟩ := w60_exists_ne_zero_mem (C := C) (by omega)
      obtain ⟨w, hwC, hvw⟩ := w60_exists_orth_ne hLCD hvC hv0
      obtain ⟨C', hle, hfin, hLCD'⟩ := w60_codim2_subcode hLCD hvC hwC
        (halt v hvC) (halt w hwC) hvw
      have heven : Even k :=
        ih k (by omega) n C' (by omega) hLCD'
          (fun u hu => halt u (hle hu))
      obtain ⟨r, hr⟩ := heven
      exact ⟨r + 1, by omega⟩

theorem w60_subcode_pred {n k : ℕ}
    {C : Submodule (ZMod 2) (Fin n -> ZMod 2)}
    (hk : Module.finrank (ZMod 2) C = k) (hk3 : 3 ≤ k) (hodd : Odd k)
    (hLCD : IsLCD C) :
    ∃ C' ≤ C, Module.finrank (ZMod 2) C' = k - 1 ∧ IsLCD C' := by
  by_cases h : ∃ v ∈ C, codeDot v v = 1
  · obtain ⟨v, hvC, hvv⟩ := h
    obtain ⟨C', hle, hfin, hLCD'⟩ := w60_codim1_subcode hLCD hvC hvv
    exact ⟨C', hle, by rw [hfin, hk], hLCD'⟩
  · push Not at h
    have halt : ∀ v ∈ C, codeDot v v = 0 := by
      intro v hvC
      rcases w60_zmod2_cases (codeDot v v) with h0 | h1
      · exact h0
      · exact absurd h1 (h v hvC)
    have heven := w60_even_of_alt k n C hk hLCD halt
    obtain ⟨r, hr⟩ := heven
    obtain ⟨s, hs⟩ := hodd
    omega

theorem w60_subcode_sub_two {n k : ℕ}
    {C : Submodule (ZMod 2) (Fin n -> ZMod 2)}
    (hk : Module.finrank (ZMod 2) C = k) (hk4 : 4 ≤ k) (heven : Even k)
    (hLCD : IsLCD C) :
    ∃ C' ≤ C, Module.finrank (ZMod 2) C' = k - 2 ∧ IsLCD C' := by
  by_cases h : ∃ v ∈ C, codeDot v v = 1
  · obtain ⟨v, hvC, hvv⟩ := h
    obtain ⟨C1, hle1, hfin1, hLCD1⟩ := w60_codim1_subcode hLCD hvC hvv
    rw [hk] at hfin1
    obtain ⟨C', hle, hfin, hLCD'⟩ := w60_subcode_pred hfin1 (by omega)
      (by obtain ⟨r, hr⟩ := heven; exact ⟨r - 1, by omega⟩) hLCD1
    exact ⟨C', fun u hu => hle1 (hle hu), by omega, hLCD'⟩
  · push Not at h
    have halt : ∀ v ∈ C, codeDot v v = 0 := by
      intro v hvC
      rcases w60_zmod2_cases (codeDot v v) with h0 | h1
      · exact h0
      · exact absurd h1 (h v hvC)
    obtain ⟨v, hvC, hv0⟩ := w60_exists_ne_zero_mem (C := C) (by omega)
    obtain ⟨w, hwC, hvw⟩ := w60_exists_orth_ne hLCD hvC hv0
    obtain ⟨C', hle, hfin, hLCD'⟩ := w60_codim2_subcode hLCD hvC hwC
      (halt v hvC) (halt w hwC) hvw
    exact ⟨C', hle, by rw [hfin, hk], hLCD'⟩

theorem prove_claim_6 : claim_6 := by
  intro n k hk3 hodd _
  apply w60_LCDval_le_of_forall
  rintro d ⟨C, hk, hLCD, hd⟩
  obtain ⟨C', hle, hfin, hLCD'⟩ := w60_subcode_pred hk hk3 hodd hLCD
  obtain ⟨d', hd'⟩ := w60_exists_minDist (C := C')
    (w60_ne_bot_of_finrank_pos (by omega))
  exact le_trans (w60_minDist_mono hle hd hd')
    (w60_le_LCDval C' hfin hLCD' hd')

theorem prove_claim_7 : claim_7 := by
  intro n k hk4 heven _
  apply w60_LCDval_le_of_forall
  rintro d ⟨C, hk, hLCD, hd⟩
  obtain ⟨C', hle, hfin, hLCD'⟩ := w60_subcode_sub_two hk hk4 heven hLCD
  obtain ⟨d', hd'⟩ := w60_exists_minDist (C := C')
    (w60_ne_bot_of_finrank_pos (by omega))
  exact le_trans (w60_minDist_mono hle hd hd')
    (w60_le_LCDval C' hfin hLCD' hd')

-- Proposition 4.2 via a dimension two LCD subcode.

theorem w60_subcode_two : ∀ (k n : ℕ)
    (C : Submodule (ZMod 2) (Fin n -> ZMod 2)),
    Module.finrank (ZMod 2) C = k -> 2 ≤ k -> IsLCD C ->
    ∃ C' ≤ C, Module.finrank (ZMod 2) C' = 2 ∧ IsLCD C' := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n C hk hk2 hLCD
    by_cases hk_eq : k = 2
    · exact ⟨C, le_refl C, by rw [hk, hk_eq], hLCD⟩
    · have hk3 : 3 ≤ k := by omega
      by_cases h : ∃ v ∈ C, codeDot v v = 1
      · obtain ⟨v, hvC, hvv⟩ := h
        obtain ⟨C1, hle1, hfin1, hLCD1⟩ := w60_codim1_subcode hLCD hvC hvv
        obtain ⟨C', hle, hfin, hLCD'⟩ := ih (k - 1) (by omega) n C1
          (by omega) (by omega) hLCD1
        exact ⟨C', fun u hu => hle1 (hle hu), hfin, hLCD'⟩
      · push Not at h
        have halt : ∀ v ∈ C, codeDot v v = 0 := by
          intro v hvC
          rcases w60_zmod2_cases (codeDot v v) with h0 | h1
          · exact h0
          · exact absurd h1 (h v hvC)
        have heven := w60_even_of_alt k n C hk hLCD halt
        obtain ⟨v, hvC, hv0⟩ := w60_exists_ne_zero_mem (C := C) (by omega)
        obtain ⟨w, hwC, hvw⟩ := w60_exists_orth_ne hLCD hvC hv0
        obtain ⟨C1, hle1, hfin1, hLCD1⟩ := w60_codim2_subcode hLCD hvC hwC
          (halt v hvC) (halt w hwC) hvw
        obtain ⟨C', hle, hfin, hLCD'⟩ := ih (k - 2) (by omega) n C1
          (by omega) (by obtain ⟨r, hr⟩ := heven; omega) hLCD1
        exact ⟨C', fun u hu => hle1 (hle hu), hfin, hLCD'⟩

theorem w60_dim1_no_even_dist {n D : ℕ}
    {C : Submodule (ZMod 2) (Fin n -> ZMod 2)}
    (hk : Module.finrank (ZMod 2) C = 1) (hLCD : IsLCD C)
    (hd : HasMinDist C D) (hD : Even D) : False := by
  obtain ⟨v, hvC, hv0, hv⟩ := hd.1
  have hvv : codeDot v v = 0 := by
    rw [w60_dot_self, hv]
    obtain ⟨m, hm⟩ := hD
    rw [hm, show m + m = 2 * m + 0 from by ring, w60_cast_two_mul_add]
    simp
  apply hv0
  apply hLCD v hvC
  intro w hwC
  have hspan : Submodule.span (ZMod 2) {v} = C := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      exact Set.singleton_subset_iff.2 hvC
    · rw [finrank_span_singleton hv0, hk]
  have hwspan : w ∈ Submodule.span (ZMod 2) {v} := by
    rw [hspan]; exact hwC
  rw [Submodule.mem_span_singleton] at hwspan
  obtain ⟨a, ha⟩ := hwspan
  rw [← ha, w60_dot_smul_right, hvv]
  simp

theorem prove_claim_8 : claim_8 := by
  intro n k i hnEven hk1 hi hcon
  obtain ⟨C, hk, hLCD, hd⟩ := hcon
  by_cases hk_eq : k = 1
  · subst hk_eq
    apply w60_dim1_no_even_dist hk hLCD hd
    obtain ⟨m, hm⟩ := hnEven
    exact ⟨m - i, by omega⟩
  · obtain ⟨C', hle, hfin, hLCD'⟩ := w60_subcode_two k n C hk (by omega) hLCD
    obtain ⟨d', hd'⟩ := w60_exists_minDist (C := C')
      (w60_ne_bot_of_finrank_pos (by omega))
    have hmono : n - 2 * i ≤ d' := w60_minDist_mono hle hd hd'
    have h3 : 3 * d' ≤ 2 * n := w60_dim2_three_mul_le hfin hd'
    have hn_eq : n = 6 * i := by omega
    have hd'_eq : 2 * n / 3 = d' := by omega
    rw [← hd'_eq] at hd'
    exact w60_dim2_no_achieve hfin hLCD' hd' (Or.inl (by omega))

theorem prove_claim_9 : claim_9 := by
  intro n k i hnOdd hk1 hi hcon
  obtain ⟨C, hk, hLCD, hd⟩ := hcon
  by_cases hk_eq : k = 1
  · subst hk_eq
    apply w60_dim1_no_even_dist hk hLCD hd
    obtain ⟨m, hm⟩ := hnOdd
    exact ⟨m - i, by omega⟩
  · obtain ⟨C', hle, hfin, hLCD'⟩ := w60_subcode_two k n C hk (by omega) hLCD
    obtain ⟨d', hd'⟩ := w60_exists_minDist (C := C')
      (w60_ne_bot_of_finrank_pos (by omega))
    have hmono : n - 2 * i - 1 ≤ d' := w60_minDist_mono hle hd hd'
    have h3 : 3 * d' ≤ 2 * n := w60_dim2_three_mul_le hfin hd'
    omega

end Sub.S9293
