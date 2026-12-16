import Mathlib
import Audit.A3775
import Audit.A3775s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3775s8

-- Equivalence for Audit.A3775.claim_8 (distinct from Audit.A3775.claim_9).

private lemma xi_eq_xiQ_pow (q : ℕ) (x : ZMod q) :
    Audit.A3775.xi q x = (Audit.A3775s8.xiQ q) ^ x.val := by
  unfold Audit.A3775.xi Audit.A3775s8.xiQ
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma bit_eq_bitPos (m g l : ℕ) (hl : 1 ≤ l) :
    Audit.A3775.bit m g l = Audit.A3775s8.bitPos m g (l - 1) := by
  unfold Audit.A3775.bit Audit.A3775s8.bitPos
  have h : m - 1 - (l - 1) = m - l := by omega
  rw [h]

private lemma permAt_eq_permPos {m : ℕ} (π : Equiv.Perm (Fin m)) (l : ℕ) (hl1 : 1 ≤ l) (hlm : l ≤ m) :
    Audit.A3775.permAt π l = Audit.A3775s8.permPos π (l - 1) + 1 ∧
      1 ≤ Audit.A3775.permAt π l ∧ Audit.A3775.permAt π l ≤ m := by
  have hlt : l - 1 < m := by omega
  unfold Audit.A3775.permAt Audit.A3775s8.permPos
  rw [dif_pos hlt, dif_pos hlt]
  refine ⟨rfl, ?_, ?_⟩
  · omega
  · exact (π ⟨l - 1, hlt⟩).isLt

private lemma bit_permAt_eq {m : ℕ} (π : Equiv.Perm (Fin m)) (g l : ℕ) (hl1 : 1 ≤ l) (hlm : l ≤ m) :
    Audit.A3775.bit m g (Audit.A3775.permAt π l) =
      Audit.A3775s8.bitPos m g (Audit.A3775s8.permPos π (l - 1)) := by
  obtain ⟨h1, h2, _⟩ := permAt_eq_permPos π l hl1 hlm
  rw [bit_eq_bitPos m g _ h2, h1, Nat.add_sub_cancel]

private lemma sum_Icc_one_eq_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ l ∈ Finset.Icc 1 n, f l = ∑ k ∈ Finset.range n, f (k + 1) := by
  refine Finset.sum_bij (fun l _ => l - 1) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_Icc] at hl
    rw [Finset.mem_range]
    omega
  · intro l₁ hl₁ l₂ hl₂ h
    rw [Finset.mem_Icc] at hl₁ hl₂
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro l hl
    rw [Finset.mem_Icc] at hl
    have : l - 1 + 1 = l := by omega
    rw [this]

private lemma fThm2_eq_sArr (q m : ℕ) (hm : 1 ≤ m) (π : Equiv.Perm (Fin m)) (vv : ℕ → ZMod q)
    (i : Fin 14) (g : Fin (2 ^ m)) :
    Audit.A3775.fThm2 q m π vv (fun k => Audit.A3775.bit 4 i.val k) (fun l => Audit.A3775.bit m g.val l) =
      Audit.A3775s8.sArr π vv i.val g.val := by
  unfold Audit.A3775.fThm2 Audit.A3775s8.sArr Audit.A3775s8.coeffS
    Audit.A3775s8.aPolyQ Audit.A3775s8.bPolyPrintQ Audit.A3775s8.bitQ Audit.A3775.half Audit.A3775s8.halfQ
  dsimp only
  have hb1 : Audit.A3775.bit 4 i.val 1 = Audit.A3775s8.bitPos 4 i.val 0 := bit_eq_bitPos 4 i.val 1 (by omega)
  have hb2 : Audit.A3775.bit 4 i.val 2 = Audit.A3775s8.bitPos 4 i.val 1 := bit_eq_bitPos 4 i.val 2 (by omega)
  have hb3 : Audit.A3775.bit 4 i.val 3 = Audit.A3775s8.bitPos 4 i.val 2 := bit_eq_bitPos 4 i.val 3 (by omega)
  have hb4 : Audit.A3775.bit 4 i.val 4 = Audit.A3775s8.bitPos 4 i.val 3 := bit_eq_bitPos 4 i.val 4 (by omega)
  have hpm : Audit.A3775.bit m g.val (Audit.A3775.permAt π m) =
      Audit.A3775s8.bitPos m g.val (Audit.A3775s8.permPos π (m - 1)) :=
    bit_permAt_eq π g.val m hm le_rfl
  have hs1 : ∑ l ∈ Finset.Icc 1 (m - 1),
      (Audit.A3775.bit m g.val (Audit.A3775.permAt π l) : ZMod q) *
        (Audit.A3775.bit m g.val (Audit.A3775.permAt π (l + 1)) : ZMod q) =
      ∑ k ∈ Finset.range (m - 1),
        (Audit.A3775s8.bitPos m g.val (Audit.A3775s8.permPos π k) : ZMod q) *
          (Audit.A3775s8.bitPos m g.val (Audit.A3775s8.permPos π (k + 1)) : ZMod q) := by
    rw [sum_Icc_one_eq_range]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [Finset.mem_range] at hk
    rw [bit_permAt_eq π g.val (k + 1) (by omega) (by omega),
      bit_permAt_eq π g.val (k + 1 + 1) (by omega) (by omega)]
    simp
  have hs2 : ∑ l ∈ Finset.Icc 1 m, vv l * (Audit.A3775.bit m g.val l : ZMod q) =
      ∑ l ∈ Finset.range m, vv (l + 1) * (Audit.A3775s8.bitPos m g.val l : ZMod q) := by
    rw [sum_Icc_one_eq_range]
    refine Finset.sum_congr rfl ?_
    intro l hl
    rw [Finset.mem_range] at hl
    rw [bit_eq_bitPos m g.val (l + 1) (by omega)]
    simp
  have hs3 : ∑ l ∈ Finset.Icc 1 m, vv l = ∑ l ∈ Finset.range m, vv (l + 1) :=
    sum_Icc_one_eq_range m vv
  simp only [hb1, hb2, hb3, hb4, hpm, hs1, hs2, hs3]
  ring

private lemma accf_eq_rho1 (A B : ℕ → ℂ) (L : ℕ) (u : ℤ) :
    Audit.A3775.accf L (fun i => A i.val) (fun i => B i.val) u =
      Audit.A3775s8.rho1 A B L u := by
  unfold Audit.A3775.accf Audit.A3775s8.rho1
  by_cases h1 : 0 ≤ u ∧ u < (L : ℤ)
  · rw [if_pos h1, if_pos h1]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [Finset.mem_range] at hi
    unfold Audit.A3775.seqAt
    rw [dif_pos (by omega), dif_pos (by omega)]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : -(L : ℤ) < u ∧ u < 0
    · rw [if_pos h2, if_pos ⟨h2.2, h2.1⟩]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [Finset.mem_range] at hi
      unfold Audit.A3775.seqAt
      rw [dif_pos (by omega), dif_pos (by omega)]
    · have nh2 : ¬ (u < 0 ∧ -(L : ℤ) < u) := fun h => h2 ⟨h.2, h.1⟩
      rw [if_neg h2, if_neg nh2]

private lemma isZCP_iff (A B : ℕ → ℂ) (L Z : ℕ) (hZ : 0 < Z) :
    Audit.A3775.IsZCP L Z (fun i => A i.val) (fun i => B i.val) ↔
      Audit.A3775s8.IsZCP A B L Z := by
  unfold Audit.A3775.IsZCP Audit.A3775s8.IsZCP
  constructor
  · rintro ⟨hZL, h0, hu⟩
    refine ⟨hZL, fun u ⟨hlu, huu⟩ => ?_⟩
    rw [← accf_eq_rho1, ← accf_eq_rho1]
    split_ifs with h0u
    · subst h0u; exact h0
    · exact hu u hlu huu h0u
  · rintro ⟨hZL, hu⟩
    refine ⟨hZL, ?_, ?_⟩
    · have := hu 0 ⟨by omega, by omega⟩
      simpa [accf_eq_rho1] using this
    · intro u hlu huu hne
      have := hu u ⟨hlu, huu⟩
      simpa [accf_eq_rho1, hne] using this

private lemma aacf2_eq_rho2 (C : ℕ → ℕ → ℂ) (L1 L2 : ℕ) (u1 u2 : ℤ) :
    Audit.A3775.aacf2 L1 L2 (fun i g => C i.val g.val) u1 u2 =
      Audit.A3775s8.rho2 C C L1 L2 u1 u2 := by
  unfold Audit.A3775.aacf2 Audit.A3775s8.rho2
  by_cases h1 : 0 ≤ u1 ∧ u1 < (L1 : ℤ) ∧ 0 ≤ u2 ∧ u2 < (L2 : ℤ)
  · rw [if_pos h1, if_pos h1]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.mem_range] at hi hg
    unfold Audit.A3775.arrAt
    rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : 0 ≤ u1 ∧ u1 < (L1 : ℤ) ∧ -(L2 : ℤ) < u2 ∧ u2 < 0
    · have h2' : 0 ≤ u1 ∧ u1 < (L1 : ℤ) ∧ u2 < 0 ∧ -(L2 : ℤ) < u2 := ⟨h2.1, h2.2.1, h2.2.2.2, h2.2.2.1⟩
      rw [if_pos h2, if_pos h2']
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun g hg => ?_
      rw [Finset.mem_range] at hi hg
      unfold Audit.A3775.arrAt
      rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
    · have nh2 : ¬ (0 ≤ u1 ∧ u1 < (L1 : ℤ) ∧ u2 < 0 ∧ -(L2 : ℤ) < u2) :=
        fun h => h2 ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩
      rw [if_neg h2, if_neg nh2]
      by_cases h3 : -(L1 : ℤ) < u1 ∧ u1 < 0 ∧ 0 ≤ u2 ∧ u2 < (L2 : ℤ)
      · have h3' : u1 < 0 ∧ -(L1 : ℤ) < u1 ∧ 0 ≤ u2 ∧ u2 < (L2 : ℤ) := ⟨h3.2.1, h3.1, h3.2.2⟩
        rw [if_pos h3, if_pos h3']
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun g hg => ?_
        rw [Finset.mem_range] at hi hg
        unfold Audit.A3775.arrAt
        rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
      · have nh3 : ¬ (u1 < 0 ∧ -(L1 : ℤ) < u1 ∧ 0 ≤ u2 ∧ u2 < (L2 : ℤ)) :=
          fun h => h3 ⟨h.2.1, h.1, h.2.2⟩
        rw [if_neg h3, if_neg nh3]
        by_cases h4 : -(L1 : ℤ) < u1 ∧ u1 < 0 ∧ -(L2 : ℤ) < u2 ∧ u2 < 0
        · have h4' : u1 < 0 ∧ -(L1 : ℤ) < u1 ∧ u2 < 0 ∧ -(L2 : ℤ) < u2 := ⟨h4.2.1, h4.1, h4.2.2.2, h4.2.2.1⟩
          rw [if_pos h4, if_pos h4']
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun g hg => ?_
          rw [Finset.mem_range] at hi hg
          unfold Audit.A3775.arrAt
          rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
        · have nh4 : ¬ (u1 < 0 ∧ -(L1 : ℤ) < u1 ∧ u2 < 0 ∧ -(L2 : ℤ) < u2) :=
            fun h => h4 ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
          rw [if_neg h4, if_neg nh4]

private lemma isZCAP_iff (C D : ℕ → ℕ → ℂ) (L1 L2 Z1 Z2 : ℕ) (hZ1 : 0 < Z1) (hZ2 : 0 < Z2) :
    Audit.A3775.IsZCAP L1 L2 Z1 Z2 (fun i g => C i.val g.val) (fun i g => D i.val g.val) ↔
      Audit.A3775s8.IsZCAP C D L1 L2 Z1 Z2 := by
  unfold Audit.A3775.IsZCAP Audit.A3775s8.IsZCAP
  constructor
  · rintro ⟨h0, hu⟩
    intro u1 u2 ⟨hu1, hu2⟩
    rw [← aacf2_eq_rho2, ← aacf2_eq_rho2]
    split_ifs with h00
    · rcases h00 with ⟨rfl, rfl⟩
      exact h0
    · exact hu u1 u2 hu1 hu2 (fun h => h00 (Prod.ext_iff.mp h))
  · intro hu
    refine ⟨?_, ?_⟩
    · have := hu 0 0 ⟨by simp [hZ1], by simp [hZ2]⟩
      simpa [aacf2_eq_rho2] using this
    · intro u1 u2 hu1 hu2 hne
      have hnot : ¬ (u1 = 0 ∧ u2 = 0) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
      have := hu u1 u2 ⟨hu1, hu2⟩
      simpa [aacf2_eq_rho2, hnot] using this

theorem solution : Audit.A3775.claim_8 ↔ Audit.A3775s8.claim_1 := by
  constructor
  · intro H8 q m hq hq_even hm τ v hZCP
    refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, ?_⟩
    let a : Fin 14 → ZMod 2 := fun i => Audit.A3775s8.aSeq i.val
    let b : Fin 14 → ZMod 2 := fun i => Audit.A3775s8.bSeq i.val
    let c : Fin (2 ^ m) → ZMod q := fun g =>
      Audit.A3775.half q * ∑ l ∈ Finset.Icc 1 (m - 1),
          (Audit.A3775.bit m g.val (Audit.A3775.permAt τ l) : ZMod q) *
            (Audit.A3775.bit m g.val (Audit.A3775.permAt τ (l + 1)) : ZMod q)
        + ∑ l ∈ Finset.Icc 1 m, v l * (Audit.A3775.bit m g.val l : ZMod q) + v 0
    let d : Fin (2 ^ m) → ZMod q := fun g =>
      c g + Audit.A3775.half q * (Audit.A3775.bit m g.val (Audit.A3775.permAt τ 1) : ZMod q)
    have ha : ∀ i : Fin 14, a i =
        (Audit.A3775.bit 4 i.val 1 : ZMod 2) + (Audit.A3775.bit 4 i.val 2 : ZMod 2)
          + (Audit.A3775.bit 4 i.val 1 : ZMod 2) * (Audit.A3775.bit 4 i.val 2 : ZMod 2)
          + (Audit.A3775.bit 4 i.val 1 : ZMod 2) * (Audit.A3775.bit 4 i.val 3 : ZMod 2)
          + (Audit.A3775.bit 4 i.val 2 : ZMod 2) * (Audit.A3775.bit 4 i.val 4 : ZMod 2)
          + (Audit.A3775.bit 4 i.val 1 : ZMod 2) * (Audit.A3775.bit 4 i.val 2 : ZMod 2) *
              (Audit.A3775.bit 4 i.val 4 : ZMod 2) := by
      intro i
      dsimp [a, Audit.A3775s8.aSeq, Audit.A3775s8.bitQ]
      rw [bit_eq_bitPos 4 i.val 1 (by omega), bit_eq_bitPos 4 i.val 2 (by omega),
        bit_eq_bitPos 4 i.val 3 (by omega), bit_eq_bitPos 4 i.val 4 (by omega)]
    have hb : ∀ i : Fin 14, b i =
        (Audit.A3775.bit 4 i.val 2 : ZMod 2) + (Audit.A3775.bit 4 i.val 4 : ZMod 2)
          + (Audit.A3775.bit 4 i.val 1 : ZMod 2) * (Audit.A3775.bit 4 i.val 3 : ZMod 2)
          + (Audit.A3775.bit 4 i.val 2 : ZMod 2) * (Audit.A3775.bit 4 i.val 3 : ZMod 2)
          + (Audit.A3775.bit 4 i.val 3 : ZMod 2) * (Audit.A3775.bit 4 i.val 4 : ZMod 2)
          + (Audit.A3775.bit 4 i.val 1 : ZMod 2) * (Audit.A3775.bit 4 i.val 4 : ZMod 2)
          + (Audit.A3775.bit 4 i.val 1 : ZMod 2) * (Audit.A3775.bit 4 i.val 2 : ZMod 2) *
              (Audit.A3775.bit 4 i.val 3 : ZMod 2)
          + (Audit.A3775.bit 4 i.val 1 : ZMod 2) * (Audit.A3775.bit 4 i.val 2 : ZMod 2) *
              (Audit.A3775.bit 4 i.val 4 : ZMod 2)
          + (Audit.A3775.bit 4 i.val 1 : ZMod 2) * (Audit.A3775.bit 4 i.val 3 : ZMod 2) *
              (Audit.A3775.bit 4 i.val 4 : ZMod 2) := by
      intro i
      dsimp [b, Audit.A3775s8.bSeq, Audit.A3775s8.bitQ]
      rw [bit_eq_bitPos 4 i.val 1 (by omega), bit_eq_bitPos 4 i.val 2 (by omega),
        bit_eq_bitPos 4 i.val 3 (by omega), bit_eq_bitPos 4 i.val 4 (by omega)]
    have hab : Audit.A3775.IsZCP 14 12 (fun i => Audit.A3775.xi 2 (a i))
        (fun i => Audit.A3775.xi 2 (b i)) := by
      have hfunA : (fun i : Fin 14 => Audit.A3775.xi 2 (a i)) =
          (fun i : Fin 14 => Audit.A3775s8.seqOf Audit.A3775s8.aSeq i.val) := by
        ext i; exact xi_eq_xiQ_pow 2 (Audit.A3775s8.aSeq i.val)
      have hfunB : (fun i : Fin 14 => Audit.A3775.xi 2 (b i)) =
          (fun i : Fin 14 => Audit.A3775s8.seqOf Audit.A3775s8.bSeq i.val) := by
        ext i; exact xi_eq_xiQ_pow 2 (Audit.A3775s8.bSeq i.val)
      rw [hfunA, hfunB]
      exact (isZCP_iff _ _ 14 12 (by omega)).mpr hZCP
    have hs : ∀ (i : Fin 14) (g : Fin (2 ^ m)), Audit.A3775s8.sArr τ v i.val g.val =
        Audit.A3775.fThm2 q m τ v (fun k => Audit.A3775.bit 4 i.val k)
          (fun l => Audit.A3775.bit m g.val l) :=
      fun i g => (fThm2_eq_sArr q m hm τ v i g).symm
    have ht : ∀ (i : Fin 14) (g : Fin (2 ^ m)), Audit.A3775s8.tArr τ v i.val g.val =
        Audit.A3775s8.sArr τ v i.val g.val +
          Audit.A3775.half q * (Audit.A3775.bit m g.val (Audit.A3775.permAt τ 1) : ZMod q) := by
      intro i g
      unfold Audit.A3775s8.tArr Audit.A3775s8.bitQ Audit.A3775.half Audit.A3775s8.halfQ
      rw [bit_permAt_eq τ g.val 1 (by omega) hm]
    have hZCAP8 := H8 q m hq hq_even hm τ v a b c d ha hb (fun _ => rfl) (fun _ => rfl) hab
      (fun i g => Audit.A3775s8.sArr τ v i.val g.val)
      (fun i g => Audit.A3775s8.tArr τ v i.val g.val) hs ht
    have hfunS : (fun (i : Fin 14) (g : Fin (2 ^ m)) => Audit.A3775.xi q (Audit.A3775s8.sArr τ v i.val g.val)) =
        (fun i g => Audit.A3775s8.arrOf (Audit.A3775s8.sArr τ v) i.val g.val) := by
      ext i g; exact xi_eq_xiQ_pow q (Audit.A3775s8.sArr τ v i.val g.val)
    have hfunT : (fun (i : Fin 14) (g : Fin (2 ^ m)) => Audit.A3775.xi q (Audit.A3775s8.tArr τ v i.val g.val)) =
        (fun i g => Audit.A3775s8.arrOf (Audit.A3775s8.tArr τ v) i.val g.val) := by
      ext i g; exact xi_eq_xiQ_pow q (Audit.A3775s8.tArr τ v i.val g.val)
    rw [hfunS, hfunT] at hZCAP8
    exact (isZCAP_iff _ _ 14 (2 ^ m) 12 (2 ^ m) (by omega) (Nat.pow_pos (by omega))).mp hZCAP8
  · intro H1 q m hq hq_even hm π vv a b c d ha hb hc hd hab s t hs ht
    have hZCP : Audit.A3775s8.IsZCP (Audit.A3775s8.seqOf Audit.A3775s8.aSeq)
        (Audit.A3775s8.seqOf Audit.A3775s8.bSeq) 14 12 := by
      have hfunA : (fun i : Fin 14 => Audit.A3775.xi 2 (a i)) =
          (fun i : Fin 14 => Audit.A3775s8.seqOf Audit.A3775s8.aSeq i.val) := by
        ext i
        rw [ha i, xi_eq_xiQ_pow]
        dsimp [Audit.A3775s8.seqOf, Audit.A3775s8.aSeq, Audit.A3775s8.bitQ]
        rw [bit_eq_bitPos 4 i.val 1 (by omega), bit_eq_bitPos 4 i.val 2 (by omega),
          bit_eq_bitPos 4 i.val 3 (by omega), bit_eq_bitPos 4 i.val 4 (by omega)]
      have hfunB : (fun i : Fin 14 => Audit.A3775.xi 2 (b i)) =
          (fun i : Fin 14 => Audit.A3775s8.seqOf Audit.A3775s8.bSeq i.val) := by
        ext i
        rw [hb i, xi_eq_xiQ_pow]
        dsimp [Audit.A3775s8.seqOf, Audit.A3775s8.bSeq, Audit.A3775s8.bitQ]
        rw [bit_eq_bitPos 4 i.val 1 (by omega), bit_eq_bitPos 4 i.val 2 (by omega),
          bit_eq_bitPos 4 i.val 3 (by omega), bit_eq_bitPos 4 i.val 4 (by omega)]
      rw [hfunA, hfunB] at hab
      exact (isZCP_iff _ _ 14 12 (by omega)).mp hab
    obtain ⟨_, _, hZCAP⟩ := H1 q m hq hq_even hm π vv hZCP
    have hsArr : ∀ (i : Fin 14) (g : Fin (2 ^ m)), s i g = Audit.A3775s8.sArr π vv i.val g.val := by
      intro i g
      rw [hs i g, fThm2_eq_sArr q m hm π vv i g]
    have htArr : ∀ (i : Fin 14) (g : Fin (2 ^ m)), t i g = Audit.A3775s8.tArr π vv i.val g.val := by
      intro i g
      rw [ht i g, hsArr i g]
      unfold Audit.A3775s8.tArr Audit.A3775s8.bitQ Audit.A3775.half Audit.A3775s8.halfQ
      rw [bit_permAt_eq π g.val 1 (by omega) hm]
    have hfunS : (fun (i : Fin 14) (g : Fin (2 ^ m)) => Audit.A3775.xi q (s i g)) =
        (fun i g => Audit.A3775s8.arrOf (Audit.A3775s8.sArr π vv) i.val g.val) := by
      ext i g; rw [hsArr i g]; exact xi_eq_xiQ_pow q (Audit.A3775s8.sArr π vv i.val g.val)
    have hfunT : (fun (i : Fin 14) (g : Fin (2 ^ m)) => Audit.A3775.xi q (t i g)) =
        (fun i g => Audit.A3775s8.arrOf (Audit.A3775s8.tArr π vv) i.val g.val) := by
      ext i g; rw [htArr i g]; exact xi_eq_xiQ_pow q (Audit.A3775s8.tArr π vv i.val g.val)
    rw [hfunS, hfunT]
    exact (isZCAP_iff _ _ 14 (2 ^ m) 12 (2 ^ m) (by omega) (Nat.pow_pos (by omega))).mpr hZCAP

end Sub.S3775s8
