import Mathlib
import Audit.A8980

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10950

open Audit.A8980 Finset SimpleGraph
open scoped Classical

noncomputable def badG {N : ℕ} (G : SimpleGraph (Fin N)) (U B : Finset (Fin N)) (ρ : ℝ) :=
  U.filter fun v => (((G.neighborFinset v) ∩ B).card : ℝ) < ρ/2 * B.card

noncomputable def candG {n N t : ℕ} (H : SimpleGraph (Fin n)) (G : SimpleGraph (Fin N))
    (S : Fin t → Finset (Fin N)) (c : Fin n → Fin t) (P : Finset (Fin n))
    (f : Fin n → Fin N) (v : Fin n) : Finset (Fin N) :=
  (S (c v)).filter fun x => ∀ u ∈ P, H.Adj v u → G.Adj (f u) x

noncomputable def sameG {n t : ℕ} (H : SimpleGraph (Fin n)) (c : Fin n → Fin t)
    (P : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (H.neighborFinset v).filter fun u => c u = c v ∧ u ∈ P

def keepG {n N t : ℕ} (H : SimpleGraph (Fin n)) (G : SimpleGraph (Fin N))
    (S : Fin t → Finset (Fin N)) (c : Fin n → Fin t) (ρ : ℝ) (P : Finset (Fin n))
    (f : Fin n → Fin N) : Prop :=
  ∀ w ∉ P, 1/2 * (ρ/2)^(sameG H c P w).card * (S (c w)).card ≤
    ((candG H G S c P f w).card : ℝ)

theorem unionG {ι : Type} {N : ℕ} (A : Finset ι) (B : ι → Finset (Fin N)) {b : ℝ}
    (h : ∀ i ∈ A, ((B i).card : ℝ) ≤ b) :
    ((A.biUnion B).card : ℝ) ≤ A.card * b := by
  have hc := card_biUnion_le (s := A) (t := B)
  have hr : ((A.biUnion B).card : ℝ) ≤ ∑ i ∈ A, ((B i).card : ℝ) := by exact_mod_cast hc
  exact hr.trans (by simpa using sum_le_card_nsmul A (fun i => ((B i).card : ℝ)) b h)

theorem partitionG {n t Δ : ℕ} (H : SimpleGraph (Fin n)) (hdeg : H.maxDegree ≤ Δ)
    (d : Fin t → ℕ) (hs : (∑ i, d i) + t = Δ + 1) :
    ∃ c : Fin n → Fin t, ∀ v,
      ((H.neighborFinset v).filter fun w => c w = c v).card ≤ d (c v) := by
  have ht : 0 < t := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    simp at hs
  let edge (c : Fin n → Fin t) (a b : Fin n) : ℤ :=
    if H.Adj a b ∧ c b = c a then 1 else 0
  have sym (c : Fin n → Fin t) (a b : Fin n) : edge c a b = edge c b a := by
    simp only [edge, H.adj_comm (u := a) (v := b), eq_comm]
  let cost (c : Fin n → Fin t) : ℤ :=
    (∑ a, ∑ b, edge c a b) - 2 * ∑ a, (d (c a) : ℤ)
  obtain ⟨c, _, hc⟩ := Finset.exists_min_image univ cost
    ⟨fun _ => ⟨0, ht⟩, mem_univ _⟩
  refine ⟨c, fun v => ?_⟩
  let count (i : Fin t) := ((H.neighborFinset v).filter fun w => c w = i).card
  change count (c v) ≤ d (c v)
  have good : ∃ i, count i ≤ d i := by
    by_contra! hh
    have low : (∑ i, (d i + 1)) ≤ ∑ i, count i :=
      Finset.sum_le_sum (fun i _ => hh i)
    have total : (∑ i, count i) = H.degree v := by
      simpa [count] using Finset.sum_card_fiberwise_eq_card_filter (H.neighborFinset v) univ c
    rw [Finset.sum_add_distrib, total] at low
    simp at low
    have top := (H.degree_le_maxDegree v).trans hdeg
    omega
  obtain ⟨i, hi⟩ := good
  let f := Function.update c v i
  have fv : f v = i := Function.update_self _ _ _
  have fw (w : Fin n) (hw : w ≠ v) : f w = c w := Function.update_of_ne hw _ _
  let δ (w : Fin n) := edge f v w - edge c v w
  have changeEdge (a b : Fin n) : edge f a b - edge c a b =
      (if a = v then δ b else 0) + (if b = v then δ a else 0) := by
    by_cases ha : a = v <;> by_cases hb : b = v
    · simp [ha, hb, δ, edge]
    · simp [ha, hb, δ]
    · rw [sym f a b, sym c a b]
      simp [ha, hb, δ]
    · simp [ha, hb, edge, fw _ ha, fw _ hb]
  have changeBoth : (∑ a, ∑ b, edge f a b) - (∑ a, ∑ b, edge c a b) = 2 * ∑ w, δ w := by
    simp only [← Finset.sum_sub_distrib, changeEdge, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => if a = v then δ b else 0)]
    simp [two_mul]
  have changeDegree : (∑ a, (d (f a) : ℤ)) - (∑ a, (d (c a) : ℤ)) =
      (d i : ℤ) - d (c v) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v]
    · rw [fv]
    · intro a _ ha
      simp [fw _ ha]
    · simp
  have row (g : Fin n → Fin t) (hg : ∀ w, w ≠ v → g w = c w) :
      (∑ w, edge g v w) = (count (g v) : ℤ) := by
    have r (w : Fin n) : edge g v w = if H.Adj v w ∧ c w = g v then (1 : ℤ) else 0 := by
      by_cases hw : w = v
      · simp [hw, edge]
      · simp [edge, hg w hw]
    simp only [r, count, H.neighborFinset_eq_filter, Finset.filter_filter,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have changeRow : (∑ w, δ w) = (count i : ℤ) - count (c v) := by
    unfold δ
    rw [Finset.sum_sub_distrib, row f fw, row c (fun _ _ => rfl), fv]
  have opt := hc f (mem_univ _)
  unfold cost at opt
  omega

theorem countEdgesG {N : ℕ} (G : SimpleGraph (Fin N)) (A C : Finset (Fin N)) :
    (G.interedges A C).card = ∑ v ∈ A, (G.neighborFinset v ∩ C).card := by
  unfold SimpleGraph.interedges Rel.interedges
  rw [card_filter, sum_product]
  refine sum_congr rfl fun v _ => ?_
  have he : G.neighborFinset v ∩ C = C.filter (G.Adj v) := by
    ext w
    simp [and_comm]
  rw [he, card_filter]

theorem fewBadG {N : ℕ} (G : SimpleGraph (Fin N)) (U B : Finset (Fin N)) {ε ρ : ℝ}
    (hp : 0 < ρ) (hd : BiDenseSubset G U ε ρ) (hs : B ⊆ U)
    (he : 1 ≤ ε * U.card) (hB : 4 * (ε * U.card) ≤ B.card) :
    ((badG G U B ρ).card : ℝ) ≤ ε * U.card := by
  by_contra! h
  obtain ⟨A, ha, hcard⟩ := exists_subset_card_eq (Nat.ceil_le.mpr h.le)
  have hA : ε * U.card ≤ (A.card : ℝ) := by rw [hcard]; exact Nat.le_ceil _
  have hA' : (A.card : ℝ) < ε * U.card + 1 := by
    rw [hcard]; exact Nat.ceil_lt_add_one (by linarith)
  have hh : (B.card : ℝ) ≤ ((B \ A).card : ℝ) + A.card := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := B) (t := A))
  have hC : ε * U.card ≤ ((B \ A).card : ℝ) := by linarith
  have hpA : 0 < (A.card : ℝ) := by linarith
  have hpC : 0 < ((B \ A).card : ℝ) := by linarith
  have hb := hd A (B \ A) (ha.trans (filter_subset _ _)) (sdiff_subset.trans hs)
    disjoint_sdiff (card_pos.mp (by exact_mod_cast hpA)) (card_pos.mp (by exact_mod_cast hpC)) hA hC
  rw [edgeDensity_def, countEdgesG] at hb
  push_cast at hb
  have hlo := (le_div_iff₀ (mul_pos hpA hpC)).mp hb
  have hhi : ∑ v ∈ A, (((G.neighborFinset v) ∩ (B \ A)).card : ℝ)
      < ∑ _v ∈ A, ρ * ((B \ A).card : ℝ) := by
    refine sum_lt_sum_of_nonempty (card_pos.mp (by exact_mod_cast hpA)) ?_
    intro v hv
    have hbad := (mem_filter.mp (ha hv)).2
    calc
      _ ≤ (((G.neighborFinset v) ∩ B).card : ℝ) := by
        exact_mod_cast card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)
      _ < _ := hbad
      _ ≤ _ := by
        have hhalf : (B.card : ℝ) / 2 ≤ ((B \ A).card : ℝ) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hhalf hp.le]
  rw [sum_const, nsmul_eq_mul] at hhi
  linarith

theorem arithG {Δ d n N : ℕ} {ρ α M : ℝ} (hp : 0 < ρ) (hq : ρ ≤ 1/30)
    (ha : 0 < α) (hn : 0 < n)
    (hN : 4 * (2 / ρ) ^ (2 * Δ) * α⁻¹ * (n : ℝ) ≤ (N : ℝ))
    (hM : α * N ≤ M) (hd : d ≤ Δ) :
    1 ≤ ρ^(2*d) * M ∧
    (0 < d → 4 * (ρ^(2*d) * M) ≤ 1/2 * (ρ/2)^d * M) ∧
    (n : ℝ) + d * (ρ^(2*d) * M) < 1/2 * (ρ/2)^d * M := by
  have m0 : 0 ≤ M := le_trans (by positivity) hM
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have big : 4 * (n : ℝ) ≤ (ρ/2)^(2*Δ) * M := by
    calc
      _ = ((ρ/2) * (2/ρ))^(2*Δ) * (α * α⁻¹) * (4 * (n : ℝ)) := by
        rw [show ρ/2 * (2/ρ) = 1 by field_simp, mul_inv_cancel₀ ha.ne']
        simp
      _ = (ρ/2)^(2*Δ) * (α * (4 * (2/ρ)^(2*Δ) * α⁻¹ * (n : ℝ))) := by
        rw [mul_pow]
        ring
      _ ≤ (ρ/2)^(2*Δ) * M :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hN ha.le).trans hM) (by positivity)
  have base (k : ℕ) (hk : k ≤ 2*Δ) : 4 * (n : ℝ) ≤ (ρ/2)^k * M :=
    big.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one
      (by positivity) (by linarith only [hq]) hk) m0)
  have reduce : ρ^(2*d) * M = (2*ρ)^d * ((ρ/2)^d * M) := by
    rw [pow_mul, show ρ^2 = (2*ρ)*(ρ/2) by ring, mul_pow, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · have a := (base (2*d) (by omega)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (show ρ/2 ≤ ρ by linarith only [hp]) (2*d)) m0)
    linarith only [n1, a]
  · intro pos
    have p : (2*ρ)^d ≤ 2*ρ :=
      pow_le_of_le_one (by positivity) (by linarith only [hq]) pos.ne'
    rw [reduce, ← mul_assoc, mul_assoc (1/2 : ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith only [p, hq]) (by positivity)
  · have bound : (d : ℝ) * (2*ρ)^d ≤ 1/6 := by
      by_cases z : d = 0
      · simp [z]
      calc
        _ ≤ 2^d * (2*ρ)^d := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le) (by positivity)
        _ = (4*ρ)^d := by rw [← mul_pow, show (2:ℝ) * (2*ρ) = 4*ρ by ring]
        _ ≤ 4*ρ := pow_le_of_le_one (by positivity) (by linarith only [hq]) z
        _ ≤ 1/6 := by linarith only [hq]
    have b := mul_le_mul_of_nonneg_right bound (show 0 ≤ (ρ/2)^d * M by positivity)
    rw [reduce]
    linarith only [b, base d (by omega), n1]

theorem pickG {n N t Δ : ℕ} {H : SimpleGraph (Fin n)} {G : SimpleGraph (Fin N)}
    {S : Fin t → Finset (Fin N)} {c : Fin n → Fin t} {P : Finset (Fin n)}
    {f : Fin n → Fin N} {ρ α : ℝ} {d : Fin t → ℕ}
    (hp : 0 < ρ) (hq : ρ ≤ 1/30) (ha : 0 < α) (hn : 0 < n)
    (hN : 4 * (2 / ρ) ^ (2 * Δ) * α⁻¹ * (n : ℝ) ≤ (N : ℝ))
    (hM : ∀ i, α * N ≤ ((S i).card : ℝ)) (hd : ∀ i, d i ≤ Δ)
    (bi : ∀ i, BiDenseSubset G (S i) (ρ ^ (2 * d i)) ρ)
    (part : ∀ v, ((H.neighborFinset v).filter fun w => c w = c v).card ≤ d (c v))
    (keep : keepG H G S c ρ P f) (v : Fin n) (hv : v ∉ P) :
    ∃ x ∈ candG H G S c P f v, x ∉ P.image f ∧ ∀ w ∉ P, H.Adj v w → c w = c v →
      ρ/2 * ((candG H G S c P f w).card : ℝ) ≤
        (((G.neighborFinset x) ∩ (candG H G S c P f w)).card : ℝ) := by
  let A := (H.neighborFinset v).filter fun w => c w = c v ∧ w ∉ P
  let B := candG H G S c P f
  let E := fun w => badG G (S (c v)) (B w) ρ
  let b := ρ ^ (2 * d (c v)) * ((S (c v)).card : ℝ)
  have hA : A.card ≤ d (c v) :=
    (card_le_card (monotone_filter_right _ (fun _ _ h => h.1))).trans (part v)
  obtain ⟨hb, hfour, hsum⟩ := arithG hp hq ha hn hN (hM (c v)) (hd (c v))
  have low (w : Fin n) (hw : w ∉ P) (hwc : c w = c v) :
      1/2 * (ρ/2)^(d (c v)) * (S (c v)).card ≤ ((B w).card : ℝ) := by
    have hm : (sameG H c P w).card ≤ d (c w) :=
      (card_le_card (monotone_filter_right _ (fun _ _ h => h.1))).trans (part w)
    apply le_trans _ (keep w hw)
    rw [← hwc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) (by linarith only [hq]) hm) (by norm_num))
        (by positivity)
  have bad (w : Fin n) (hw : w ∈ A) : ((E w).card : ℝ) ≤ b := by
    obtain ⟨hwc, hwp⟩ := (mem_filter.mp hw).2
    have dpos := lt_of_lt_of_le (show 0 < A.card from card_pos.mpr ⟨w, hw⟩) hA
    have sub : B w ⊆ S (c v) := by rw [← hwc]; exact filter_subset _ _
    exact fewBadG G (S (c v)) (B w) hp (bi (c v)) sub hb
      ((hfour dpos).trans (low w hwp hwc))
  have hu : ((A.biUnion E).card : ℝ) ≤ d (c v) * b :=
    (unionG A E bad).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hA) (show 0 ≤ b by unfold b; positivity))
  have hused : (P.image f).card ≤ n := card_image_le.trans (by simpa using card_le_univ P)
  have hless : (P.image f ∪ A.biUnion E).card < (B v).card := by
    apply lt_of_le_of_lt (card_union_le _ _)
    apply lt_of_le_of_lt (Nat.add_le_add_right hused _)
    have hh := lt_of_le_of_lt (add_le_add_right hu (n : ℝ)) (hsum.trans_le (low v hv rfl))
    exact_mod_cast hh
  obtain ⟨x, hx, hnx⟩ := exists_mem_notMem_of_card_lt_card hless
  refine ⟨x, hx, fun hu => hnx (mem_union_left _ hu), ?_⟩
  intro w hwp hvw hwc
  have hw : w ∈ A := mem_filter.mpr ⟨(H.mem_neighborFinset v w).mpr hvw, hwc, hwp⟩
  by_contra! hlt
  exact hnx (mem_union_right _ (mem_biUnion.mpr
    ⟨w, hw, mem_filter.mpr ⟨(mem_filter.mp hx).1, hlt⟩⟩))

theorem crossG {n N t Δ : ℕ} {H : SimpleGraph (Fin n)} {G : SimpleGraph (Fin N)}
    {S : Fin t → Finset (Fin N)} {c : Fin n → Fin t} {P : Finset (Fin n)}
    {f : Fin n → Fin N} (pos : 0 < Δ) (deg : H.maxDegree ≤ Δ)
    (cross : ∀ i j, i < j → ∀ v, v ∈ S i →
      (1 - 1 / (2 * (Δ : ℝ))) * ((S j).card : ℝ) ≤
        (((G.neighborFinset v) ∩ (S j)).card : ℝ))
    (place : ∀ i ∈ P, f i ∈ S (c i)) (w : Fin n) (early : ∀ i ∈ P, c i < c w) :
    1/2 * ((S (c w)).card : ℝ) ≤ ((candG H G S c P f w).card : ℝ) := by
  let U := S (c w)
  let A := H.neighborFinset w ∩ P
  let B (i : Fin n) := U \ G.neighborFinset (f i)
  have few (i) (hi : i ∈ A) : ((B i).card : ℝ) ≤ 1 / (2 * (Δ : ℝ)) * U.card := by
    have hp := (mem_inter.mp hi).2
    have lb := cross _ _ (early i hp) _ (place i hp)
    rw [inter_comm] at lb
    have eq : ((B i).card : ℝ) + (U ∩ G.neighborFinset (f i)).card = U.card := by
      exact_mod_cast card_sdiff_add_card_inter U (G.neighborFinset (f i))
    unfold U at *
    linarith
  have small : (A.card : ℝ) ≤ Δ := by
    have hh : A.card ≤ H.degree w := card_le_card inter_subset_left
    exact_mod_cast hh.trans ((H.degree_le_maxDegree w).trans deg)
  have ub : ((A.biUnion B).card : ℝ) ≤ 1/2 * (U.card : ℝ) := by
    refine (unionG A B few).trans ?_
    calc
      _ ≤ (Δ : ℝ) * (1 / (2 * (Δ : ℝ)) * U.card) :=
        mul_le_mul_of_nonneg_right small (by positivity)
      _ = _ := by field_simp
  have cover : U ⊆ candG H G S c P f w ∪ A.biUnion B := by
    intro x hx
    by_cases hz : x ∈ A.biUnion B
    · exact mem_union_right _ hz
    refine mem_union_left _ (mem_filter.mpr ⟨hx, ?_⟩)
    intro i hip hwi
    by_contra hn
    apply hz
    exact mem_biUnion.mpr ⟨i, mem_inter.mpr ⟨(H.mem_neighborFinset w i).mpr hwi, hip⟩,
      mem_sdiff.mpr ⟨hx, fun hm => hn ((G.mem_neighborFinset (f i) x).mp hm)⟩⟩
  have total : (U.card : ℝ) ≤ (candG H G S c P f w).card + ((A.biUnion B).card : ℝ) := by
    exact_mod_cast (card_le_card cover).trans (card_union_le _ _)
  change 1/2 * (U.card : ℝ) ≤ _
  linarith

theorem updateG {n N t : ℕ} {H : SimpleGraph (Fin n)} {G : SimpleGraph (Fin N)}
    {S : Fin t → Finset (Fin N)} {c : Fin n → Fin t} {P : Finset (Fin n)}
    {f : Fin n → Fin N} {ρ : ℝ} (hp : 0 < ρ) (keep : keepG H G S c ρ P f)
    {v : Fin n} (hv : v ∉ P) (x : Fin N) (w : Fin n) (hw : w ∉ P) (eq : c w = c v)
    (good : H.Adj v w → ρ/2 * ((candG H G S c P f w).card : ℝ) ≤
      (((G.neighborFinset x) ∩ (candG H G S c P f w)).card : ℝ)) :
    1/2 * (ρ/2)^(sameG H c (insert v P) w).card * (S (c w)).card ≤
      ((candG H G S c (insert v P) (Function.update f v x) w).card : ℝ) := by
  have advance (y : Fin N) (hy : y ∈ candG H G S c P f w)
      (hxy : H.Adj w v → G.Adj x y) :
      y ∈ candG H G S c (insert v P) (Function.update f v x) w := by
    obtain ⟨hS, before⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hS, ?_⟩
    intro u hu hwu
    rcases mem_insert.mp hu with rfl | hu
    · simpa using hxy hwu
    · have ne : u ≠ v := by rintro rfl; contradiction
      rw [Function.update_of_ne ne]
      exact before u hu hwu
  by_cases h : H.Adj w v
  · have same : sameG H c (insert v P) w = insert v (sameG H c P w) := by
      ext u
      by_cases he : u = v <;> simp [sameG, he, h, eq]
    have fresh : v ∉ sameG H c P w := by simp [sameG, hv]
    have sub : G.neighborFinset x ∩ candG H G S c P f w ⊆
        candG H G S c (insert v P) (Function.update f v x) w := by
      intro y hy
      obtain ⟨hxy, old⟩ := mem_inter.mp hy
      exact advance y old (fun _ => (G.mem_neighborFinset x y).mp hxy)
    rw [same, card_insert_of_notMem fresh, pow_succ]
    have bound := (mul_le_mul_of_nonneg_left (keep w hw) (show 0 ≤ ρ/2 by positivity)).trans
      (good h.symm)
    refine le_trans ?_ (bound.trans (Nat.cast_le.mpr (card_le_card sub)))
    exact le_of_eq (by ring)
  · have same : sameG H c (insert v P) w = sameG H c P w := by
      ext u
      by_cases he : u = v <;> simp [sameG, he, h]
    have sub : candG H G S c P f w ⊆
        candG H G S c (insert v P) (Function.update f v x) w :=
      fun y hy => advance y hy (fun a => (h a).elim)
    rw [same]
    exact (keep w hw).trans (Nat.cast_le.mpr (card_le_card sub))

def stateG {n N t : ℕ} (H : SimpleGraph (Fin n)) (G : SimpleGraph (Fin N))
    (S : Fin t → Finset (Fin N)) (c : Fin n → Fin t) (ρ : ℝ) (P : Finset (Fin n))
    (f : Fin n → Fin N) : Prop :=
  (∀ i ∈ P, f i ∈ S (c i)) ∧ Set.InjOn f P ∧
  (∀ i ∈ P, ∀ j ∈ P, H.Adj i j → G.Adj (f i) (f j)) ∧ keepG H G S c ρ P f

theorem stepG {n N t Δ : ℕ} {H : SimpleGraph (Fin n)} {G : SimpleGraph (Fin N)}
    {S : Fin t → Finset (Fin N)} {c : Fin n → Fin t} {P : Finset (Fin n)}
    {f : Fin n → Fin N} {ρ : ℝ} (hp : 0 < ρ) (pos : 0 < Δ) (deg : H.maxDegree ≤ Δ)
    (cross : ∀ i j, i < j → ∀ v, v ∈ S i → (1 - 1 / (2 * (Δ : ℝ))) * ((S j).card : ℝ) ≤
      (((G.neighborFinset v) ∩ (S j)).card : ℝ))
    (state : stateG H G S c ρ P f) {v : Fin n} (hv : v ∉ P)
    (high : ∀ i ∈ P, c i ≤ c v) (ord : ∀ w ∉ insert v P, c v ≤ c w)
    {x : Fin N} (hx : x ∈ candG H G S c P f v) (fresh : x ∉ P.image f)
    (good : ∀ w ∉ P, H.Adj v w → c w = c v →
      ρ/2 * ((candG H G S c P f w).card : ℝ) ≤
      (((G.neighborFinset x) ∩ (candG H G S c P f w)).card : ℝ)) :
    stateG H G S c ρ (insert v P) (Function.update f v x) := by
  obtain ⟨place,inj,hom,keep⟩ := state
  obtain ⟨mem,link⟩ := mem_filter.mp hx
  have old (i) (hi : i ∈ P) : Function.update f v x i = f i :=
    Function.update_of_ne (show i ≠ v from fun e => hv (e ▸ hi)) _ _
  have sep (i) (hi : i ∈ P) : f i ≠ x := fun e => fresh (mem_image.mpr ⟨i,hi,e⟩)
  have place' (i) (hi : i ∈ insert v P) : Function.update f v x i ∈ S (c i) := by
    rcases mem_insert.mp hi with rfl|hi
    · simpa using mem
    · rw [old _ hi]; exact place _ hi
  refine ⟨place', ?_, ?_, ?_⟩
  · intro i hi j hj eq
    rcases mem_insert.mp (show i ∈ insert v P from hi) with rfl|hi0 <;> rcases mem_insert.mp hj with rfl|hj0
    · rfl
    · rw [Function.update_self,old _ hj0] at eq
      exact False.elim (sep _ hj0 eq.symm)
    · rw [old _ hi0,Function.update_self] at eq
      exact False.elim (sep _ hi0 eq)
    · rw [old _ hi0,old _ hj0] at eq
      exact inj hi0 hj0 eq
  · intro i hi j hj adj
    rcases mem_insert.mp (show i ∈ insert v P from hi) with rfl|hi0 <;> rcases mem_insert.mp hj with rfl|hj0
    · exact False.elim (adj.ne rfl)
    · rw [Function.update_self,old _ hj0]
      exact (link _ hj0 adj).symm
    · rw [old _ hi0,Function.update_self]
      exact link _ hi0 adj.symm
    · rw [old _ hi0,old _ hj0]
      exact hom _ hi0 _ hj0 adj
  · intro w hw
    have hw' : w ∉ P := fun a => hw (mem_insert_of_mem a)
    rcases (ord w hw).eq_or_lt with eq|lt
    · exact updateG hp keep hv x w hw' eq.symm (fun h => good w hw' h eq.symm)
    · have early : ∀ i ∈ insert v P, c i < c w := by
        intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact lt
        · exact (high _ hi).trans_lt lt
      have z : sameG H c (insert v P) w = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨_,e,m⟩ := mem_filter.mp hi
        exact (early i m).ne e
      rw [z, card_empty, pow_zero, mul_one]
      exact crossG pos deg cross place' w early

-- [REPAIR] The positive guards on ρ, α and Δ express the denominators in L458–460 and the density parameters. Nonempty sets are required for the edge density quotient in BiDenseSubset. The case n = 0 is handled separately.
-- [REPAIR] PROOF_COMPLETION: We prove the bounded-degree partition directly by recoloring. For the bad-set bound a ceiling-sized subset can be removed from B using the stronger size estimate available here.
theorem prove_claim_1 : claim_1 := by
  intro N n Δ ρ α G hp hq ha pos hN dense H deg
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact ⟨⟨⟨Fin.elim0, fun {i} => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩⟩
  obtain ⟨t,S,d,hM,_,sz,bi,cross⟩ := dense
  obtain ⟨c,part⟩ := partitionG H deg d sz
  have hd (i) : d i ≤ Δ := by
    have le : d i ≤ ∑ j, d j := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have := i.isLt
    omega
  have npos : 0 < N := by
    by_contra! h
    have z : N = 0 := by omega
    rw [z, Nat.cast_zero] at hN
    exact (not_lt.mpr hN) (by positivity)
  have build (Q : Finset (Fin n)) (ord : ∀ i ∈ Q, ∀ j ∉ Q, c i ≤ c j) :
      ∃ f, stateG H G S c ρ Q f := by
    induction Q using Finset.strongInductionOn with
    | _ Q ih =>
      rcases Q.eq_empty_or_nonempty with rfl|hne
      · refine ⟨fun _ => ⟨0,npos⟩, by simp, by simp, by simp, ?_⟩
        intro v _
        simp [sameG, candG]
        <;> linarith [Nat.cast_nonneg (α := ℝ) (S (c v)).card]
      obtain ⟨v,hv,mx⟩ := Q.exists_max_image c hne
      let P := Q.erase v
      have vp : v ∉ P := notMem_erase _ _
      have back : insert v P = Q := insert_erase hv
      have ordP : ∀ i ∈ P, ∀ j ∉ P, c i ≤ c j := by
        intro i hi j hj
        have hi' := (mem_erase.mp hi).2
        by_cases h : j = v
        · rw [h]; exact mx i hi'
        · exact ord i hi' j (fun m => hj (mem_erase.mpr ⟨h,m⟩))
      obtain ⟨f,state⟩ := ih P (erase_ssubset hv) ordP
      obtain ⟨x,hx,hf,hg⟩ := pickG hp hq ha hn hN hM hd bi part state.2.2.2 v vp
      rw [← back]
      refine ⟨_, stepG hp pos deg cross state vp (fun i hi => mx i (mem_erase.mp hi).2)
        ?_ hx hf hg⟩
      rw [back]
      exact ord v hv
  obtain ⟨f,_,inj,hom,_⟩ := build univ (by simp)
  exact ⟨⟨⟨f, fun {i j} h => hom i (mem_univ _) j (mem_univ _) h⟩,
    fun _ _ h => inj (mem_univ _) (mem_univ _) h⟩⟩

end Sub.S10950
