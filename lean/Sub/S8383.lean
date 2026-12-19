import Mathlib
import Audit.A3384

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8383

open Audit.A3384 Finset Filter
open scoped Classical Topology

-- arXiv 1612.05495v1, Theorem 1. Slide a window across a linear
-- grid of mesh 1/N, including S spare cells at the right boundary.
-- Pair counts bound its variance without wrapping any grid indices.

noncomputable def cell (N : ℕ) (z : ℝ) := ⌊Int.fract z * (N : ℝ)⌋₊

noncomputable def cells (N S : ℕ) (z : ℝ) : Finset ℕ := Ico (cell N z) (cell N z + S)

lemma cellLt {N : ℕ} (hN : 0 < N) (z : ℝ) : cell N z < N := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  apply (Nat.floor_lt (mul_nonneg (Int.fract_nonneg z) hn.le)).mpr
  exact mul_lt_of_lt_one_left hn (Int.fract_lt_one z)

lemma cellSubset {N : ℕ} (hN : 0 < N) (S : ℕ) (z : ℝ) :
    cells N S z ⊆ range (N+S) := by
  intro j hj
  exact mem_range.mpr ((mem_Ico.mp hj).2.trans (Nat.add_lt_add_right (cellLt hN z) S))

lemma positiveDiff {a b : ℝ} (h : Int.fract b ≤ Int.fract a) :
    tdist a b ≤ Int.fract a - Int.fract b := by
  have e : Int.fract (Int.fract a - Int.fract b) = Int.fract (a-b) := by
    change Int.fract (a - (⌊a⌋ : ℝ) - (b - (⌊b⌋ : ℝ))) = _
    rw [show a - (⌊a⌋ : ℝ) - (b - (⌊b⌋ : ℝ)) =
      (a-b - (⌊a⌋ : ℝ)) + (⌊b⌋ : ℝ) by ring, Int.fract_add_intCast, Int.fract_sub_intCast]
  apply (min_le_left _ _).trans
  rw [← e]
  exact sub_le_self _ (by exact_mod_cast Int.floor_nonneg.mpr (sub_nonneg.mpr h))

lemma blockDist {N k : ℕ} (hN : 0 < N) {a b : ℝ}
    (hab : cell N a + 1 ≤ k + cell N b) (hba : cell N b + 1 ≤ k + cell N a) :
    tdist a b ≤ k / (N : ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have side (x y : ℝ) (h : cell N x + 1 ≤ k + cell N y) :
      Int.fract x - Int.fract y ≤ k / (N : ℝ) := by
    apply (le_div_iff₀ hn).mpr
    have upper : Int.fract x * (N : ℝ) < cell N x + (1 : ℝ) := Nat.lt_floor_add_one _
    have lower : (cell N y : ℝ) ≤ Int.fract y * (N : ℝ) :=
      Nat.floor_le (mul_nonneg (Int.fract_nonneg y) hn.le)
    have h' : (cell N x : ℝ) + 1 ≤ (k : ℝ) + cell N y := by exact_mod_cast h
    linarith
  rcases le_total (Int.fract b) (Int.fract a) with h | h
  · exact (positiveDiff h).trans (side a b hab)
  · rw [(Audit.A3384.prove_claim_4 a b).2.2]
    exact (positiveDiff h).trans (side b a hba)

lemma overlapCard {N : ℕ} (hN : 0 < N) (S : ℕ) (a b : ℝ) :
    ((range (N+S)).filter (fun j => j ∈ cells N S a ∧ j ∈ cells N S b)).card ≤
    ((Icc 1 S).filter (fun k : ℕ => tdist a b ≤ k / (N : ℝ))).card := by
  apply Finset.card_le_card_of_injOn (fun j => j - min (cell N a) (cell N b) + 1)
  · intro j hj
    simp only [mem_coe,mem_filter,mem_range,cells,mem_Ico] at hj
    simp only [mem_coe,mem_filter,mem_Icc]
    exact ⟨⟨by omega,by omega⟩,blockDist hN (by omega) (by omega)⟩
  · intro i hi j hj eq
    simp only [mem_coe,mem_filter,mem_range,cells,mem_Ico] at hi hj eq
    omega

lemma incidence {I J : Type} (s : Finset I) (t : Finset J)
    (p : I → J → Prop) [∀ i, DecidablePred (p i)] :
    (∑ i ∈ s, ((t.filter (p i)).card : ℝ)) =
      ∑ j ∈ t, ((s.filter (fun i => p i j)).card : ℝ) := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ t, if p i j then (1:ℝ) else 0 := by simp only [sum_boole]
    _ = _ := by rw [sum_comm]; simp only [sum_boole]

noncomputable def countW (x : ℕ → ℝ) (N S j : ℕ) : ℝ :=
  ((Icc 1 N).filter (fun i => j ∈ cells N S (x i))).card

lemma windowTotal (x : ℕ → ℝ) {N : ℕ} (hN : 0 < N) (S : ℕ) :
    (∑ j ∈ range (N+S), countW x N S j) = (N : ℝ) * S := by
  unfold countW
  rw [incidence (range (N+S)) (Icc 1 N) (fun j i => j ∈ cells N S (x i))]
  have e (i : ℕ) : (range (N+S)).filter (fun j => j ∈ cells N S (x i)) =
      cells N S (x i) := by
    ext j
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨cellSubset hN S _ h,h⟩⟩
  simp_rw [e]
  simp [cells,Nat.card_Ico,Nat.card_Icc]

lemma squareAsPairs (x : ℕ → ℝ) (N S j : ℕ) :
    countW x N S j ^ 2 =
      (((Icc 1 N ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ =>
        j ∈ cells N S (x p.1) ∧ j ∈ cells N S (x p.2))).card : ℝ) := by
  unfold countW
  rw [sq,← Nat.cast_mul,← card_product]
  congr 2
  ext p
  simp [and_assoc,and_left_comm,and_comm]

noncomputable def pairBudget (x : ℕ → ℝ) (N S : ℕ) :=
  ∑ k ∈ Icc 1 S, (pairFN x N k + 1)

lemma energy (x : ℕ → ℝ) {N : ℕ} (hN : 0 < N) (S : ℕ) :
    (∑ j ∈ range (N+S), (countW x N S j) ^ 2) ≤ (N : ℝ) * pairBudget x N S := by
  let P := Icc 1 N ×ˢ Icc 1 N
  simp_rw [squareAsPairs]
  rw [incidence (range (N+S)) P (fun j p => j ∈ cells N S (x p.1) ∧ j ∈ cells N S (x p.2))]
  calc
    _ ≤ ∑ p ∈ P, (((Icc 1 S).filter (fun k : ℕ =>
        tdist (x p.1) (x p.2) ≤ k / (N : ℝ))).card : ℝ) :=
      Finset.sum_le_sum fun p _ => Nat.cast_le.mpr (overlapCard hN S _ _)
    _ = _ := by
      rw [incidence P (Icc 1 S) (fun p k => tdist (x p.1) (x p.2) ≤ k / (N : ℝ)),
          pairBudget, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_add, mul_one]
      exact (Audit.A3384.prove_claim_6 x N k (by positivity)).symm

lemma variance (x : ℕ → ℝ) {N S : ℕ} (hN : 0 < N) (hbig : S^2 ≤ N)
    (h : pairBudget x N S ≤ (S:ℝ)^2 + 3*S) :
    (∑ j ∈ range (N+S), (countW x N S j - S)^2) ≤ 4*(N:ℝ)*S := by
  have h2 := (energy x hN S).trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N))
  have hb : (S:ℝ)^2 ≤ N := by exact_mod_cast hbig
  have eq (w : ℝ) : (w - S)^2 = w^2 - 2*(S:ℝ)*w + (S:ℝ)^2 := by ring
  simp_rw [eq]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,windowTotal x hN,
    sum_const,card_range,nsmul_eq_mul,Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg S)]

lemma massBound (x : ℕ → ℝ) {N S : ℕ} (hN : 0 < N) (hbig : S^2 ≤ N)
    (h : pairBudget x N S ≤ (S:ℝ)^2 + 3*S) {δ : ℝ} (hd : 0 < δ)
    (hS : 8 ≤ δ^2 * S) {T : Finset ℕ} (ht : T ⊆ range (N+S)) :
    (∑ j ∈ T, countW x N S j) ≤ T.card * (S:ℝ) + δ * N * S := by
  have ht' : (T.card:ℝ) ≤ 2*(N:ℝ) := by
    have l := Finset.card_le_card ht
    rw [card_range] at l
    have : S ≤ N := (Nat.le_self_pow (by decide : 2 ≠ 0) S).trans hbig
    exact_mod_cast (show T.card ≤ 2*N by omega)
  have hv : (∑ j ∈ T, (countW x N S j - S)^2) ≤ 4*(N:ℝ)*S :=
    (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)).trans (variance x hN hbig h)
  have cs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun j => countW x N S j - S)
  simp only [one_mul, one_pow, sum_const,nsmul_eq_mul,mul_one] at cs
  have hs : (∑ j ∈ T, (countW x N S j - S)) ^ 2 ≤ (δ*N*S)^2 :=
    calc
      _ ≤ (T.card:ℝ) * ∑ j ∈ T, (countW x N S j - S)^2 := cs
      _ ≤ (2*(N:ℝ)) * (4*N*S) := mul_le_mul ht' hv (by positivity) (by positivity)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hS (show 0 ≤ (N:ℝ)^2*S by positivity)]
  have hl := le_of_sq_le_sq hs (by positivity)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hl
  linarith

noncomputable def strip (N S : ℕ) (a b : ℝ) :=
  Ico ⌊a*(N:ℝ)⌋₊ (⌊b*(N:ℝ)⌋₊ + S)

lemma stripInside (N S : ℕ) {a b : ℝ} (hb : b ≤ 1) : strip N S a b ⊆ range (N+S) := by
  have h : ⌊b * (N:ℝ)⌋₊ ≤ N := by
    calc
      _ ≤ ⌊1 * (N:ℝ)⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_right hb (by positivity))
      _ = N := by simp
  intro j hj
  exact mem_range.mpr ((mem_Ico.mp hj).2.trans_le (Nat.add_le_add_right h S))

lemma stripCard (N S : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((strip N S a b).card:ℝ) ≤ (b-a)*N + S + 1 := by
  have hle : ⌊a*(N:ℝ)⌋₊ ≤ ⌊b*(N:ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hab (by positivity))
  rw [strip,Nat.card_Ico,Nat.cast_sub (by omega),Nat.cast_add]
  have l := Nat.lt_floor_add_one (a*(N:ℝ))
  have u := Nat.floor_le (mul_nonneg (ha.trans hab) (Nat.cast_nonneg N))
  linarith

lemma stripMass (x : ℕ → ℝ) (N S : ℕ) (a b : ℝ) :
    empFreq x N a b * N * S ≤ ∑ j ∈ strip N S a b, countW x N S j := by
  let A := (Icc 1 N).filter fun i => a ≤ Int.fract (x i) ∧ Int.fract (x i) ≤ b
  let T := strip N S a b
  have sub (i : ℕ) (h : i ∈ A) : cells N S (x i) ⊆ T := by
    obtain ⟨_,l,u⟩ := mem_filter.mp h
    intro j hj
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    exact mem_Ico.mpr ⟨(Nat.floor_mono (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg N))).trans hl,
      hu.trans_le (Nat.add_le_add_right (Nat.floor_mono
        (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg N))) S)⟩
  have hA : empFreq x N a b * N ≤ (A.card:ℝ) := by
    by_cases hN : N = 0
    · rw [hN,Nat.cast_zero,mul_zero]
      exact Nat.cast_nonneg _
    · change (A.card : ℝ) / (N:ℝ) * N ≤ _
      exact (div_mul_cancel₀ _ (by exact_mod_cast hN)).le
  apply (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg S)).trans
  calc
    _ = ∑ i ∈ A, ((T.filter (fun j => j ∈ cells N S (x i))).card:ℝ) := by
      have eq (i : ℕ) (hi : i ∈ A) :
          T.filter (fun j => j ∈ cells N S (x i)) = cells N S (x i) := by
        ext j
        exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨sub _ hi h,h⟩⟩
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun i hi => by rw [eq i hi]; simp [cells,Nat.card_Ico]
    _ ≤ _ := by
      rw [incidence A T (fun i j => j ∈ cells N S (x i))]
      exact Finset.sum_le_sum fun j _ => Nat.cast_le.mpr
        (Finset.card_le_card (Finset.filter_subset_filter _ (filter_subset _ _)))

lemma budgetLimit {x : ℕ → ℝ} (h : Poissonian x) (S : ℕ) :
    Tendsto (fun N => pairBudget x N S) atTop (𝓝 ((S:ℝ)^2 + 2*S)) := by
  have lim : Tendsto (fun N => pairBudget x N S) atTop
      (𝓝 (∑ k ∈ Icc 1 S, (2*(k:ℝ)+1))) :=
    tendsto_finsetSum (Icc 1 S) (fun k _ => (h k (Nat.cast_nonneg _)).add tendsto_const_nhds)
  rw [sum_add_distrib,Audit.A3384.sum_two_mul_aux,sum_const,Nat.card_Icc,
    Nat.add_sub_cancel,nsmul_eq_mul,mul_one] at lim
  convert lim using 2
  ring

lemma upperFreq {x : ℕ → ℝ} (h : Poissonian x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, empFreq x N a b < b-a + ε := by
  let δ := ε/3
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨S,hS⟩ := exists_nat_gt (8/δ^2)
  have hs : 0 < (S:ℝ) := lt_trans (by positivity) hS
  have large : 8 ≤ δ^2 * (S:ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity : 0 < δ^2)).mp hS).le
  have ok : ∀ᶠ N in atTop, pairBudget x N S < (S:ℝ)^2 + 3*S :=
    (budgetLimit h S).eventually_lt_const (by linarith)
  have big : ∀ᶠ N : ℕ in atTop, ((S:ℝ)+1)/δ < (N:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [ok,big,eventually_ge_atTop (S^2),eventually_gt_atTop (0:ℕ)]
    with N hl hb' hbig hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have overhead : (S:ℝ)+1 < (N:ℝ)*δ := (div_lt_iff₀ hd).mp hb'
  have bound := (stripMass x N S a b).trans
    (massBound x hN hbig hl.le hd large (stripInside N S hb))
  have width := mul_le_mul_of_nonneg_right (stripCard N S ha hab) hs.le
  have e : ε = 3*δ := by unfold δ; ring
  apply lt_of_mul_lt_mul_right _ (mul_nonneg hn.le hs.le)
  rw [e]
  linarith [mul_lt_mul_of_pos_right overhead hs,show 0 < δ*(N:ℝ)*S by positivity]

lemma coverFreq (x : ℕ → ℝ) {N : ℕ} (hN : 0 < N) (a b : ℝ) :
    1 ≤ empFreq x N 0 a + empFreq x N a b + empFreq x N b 1 := by
  let A (u v : ℝ) := (Icc 1 N).filter fun i => u ≤ Int.fract (x i) ∧ Int.fract (x i) ≤ v
  have sub : Icc 1 N ⊆ (A 0 a ∪ A a b) ∪ A b 1 := by
    intro i hi
    simp only [A,mem_union,mem_filter,hi,true_and]
    rcases le_total (Int.fract (x i)) a with h | h
    · exact Or.inl (Or.inl ⟨Int.fract_nonneg _,h⟩)
    rcases le_total (Int.fract (x i)) b with e | e
    · exact Or.inl (Or.inr ⟨h,e⟩)
    · exact Or.inr ⟨e,(Int.fract_lt_one _).le⟩
  have card : N ≤ (A 0 a).card + (A a b).card + (A b 1).card := by
    have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Nat.card_Icc,Nat.add_sub_cancel] at h
    exact h.trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  change 1 ≤ ((A 0 a).card:ℝ) / N + ((A a b).card:ℝ) / N + ((A b 1).card:ℝ) / N
  rw [← add_div,← add_div,le_div_iff₀ (show 0 < (N:ℝ) by exact_mod_cast hN), one_mul]
  exact_mod_cast card

theorem prove_claim_1 : Audit.A3384.claim_1 := by
  intro x _ h a b ha hab hb
  rw [Metric.tendsto_nhds]
  intro ε he
  have h3 : 0 < ε/3 := by positivity
  filter_upwards [upperFreq h ha hab hb h3,
    upperFreq h le_rfl ha (hab.trans hb) h3,
    upperFreq h (ha.trans hab) hb le_rfl h3, eventually_gt_atTop (0:ℕ)]
    with N hm hl hr hN
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [coverFreq x hN a b]

end Sub.S8383
