import Mathlib
import Audit.A3384

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8388

open Audit.A3384 Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

-- arXiv 1612.05495v1, Theorem 2. On every finite family of
-- disjoint intervals we optimize a quadratic lower bound for
-- the local pair counts. This treats singular limits as well
-- as unbounded square-integrable and non-square-integrable densities.

lemma incidence {I J : Type} (s : Finset I) (t : Finset J)
    (p : I → J → Prop) [∀ i, DecidablePred (p i)] :
    (∑ i ∈ s, ((t.filter (p i)).card : ℝ)) =
      ∑ j ∈ t, ((s.filter (fun i => p i j)).card : ℝ) := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ t, if p i j then (1:ℝ) else 0 := by simp only [sum_boole]
    _ = _ := by rw [sum_comm]; simp only [sum_boole]

noncomputable def strip (N S : ℕ) (a b : ℝ) :=
  Ico ⌊a*(N:ℝ)⌋₊ (⌊b*(N:ℝ)⌋₊ + S)

lemma stripCard (N S : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((strip N S a b).card:ℝ) ≤ (b-a)*N + S + 1 := by
  have hle : ⌊a*(N:ℝ)⌋₊ ≤ ⌊b*(N:ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hab (by positivity))
  rw [strip,Nat.card_Ico,Nat.cast_sub (by omega),Nat.cast_add]
  have l := Nat.lt_floor_add_one (a*(N:ℝ))
  have u := Nat.floor_le (mul_nonneg (ha.trans hab) (Nat.cast_nonneg N))
  linarith

noncomputable def runs (Q S : ℕ) (x : ℝ) := Ico ⌊x*(Q:ℝ)⌋₊ (⌊x*(Q:ℝ)⌋₊ + S)

noncomputable def sector (x : ℕ → ℝ) (N : ℕ) (a b : ℝ) : Finset ℕ :=
  (Icc 1 N).filter (fun i => x i ∈ Set.Ioc a b)

noncomputable def pairsIn (x : ℕ → ℝ) (N : ℕ) (A : Finset ℕ) (s : ℝ) :=
  (A ×ˢ A).filter (fun p => tdist (x p.1) (x p.2) ≤ s / N)

lemma sectorFreq (x : ℕ → ℝ) (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    cdfFreq x N b - cdfFreq x N a = (sector x N a b).card / (N:ℝ) := by
  let A (t : ℝ) := (Icc 1 N).filter fun i => 0 ≤ x i ∧ x i ≤ t
  have sub : A a ⊆ A b := by
    intro i hi
    obtain ⟨h,h₁,h₂⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h,h₁,h₂.trans hab⟩
  have e : sector x N a b = A b \ A a := by
    ext i
    simp only [A,sector,mem_filter,Set.mem_Ioc]
    grind
  change (A b).card / (N:ℝ) - (A a).card / (N:ℝ) = _
  rw [e,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),sub_div]

lemma rawNear {Q k : ℕ} (hQ : 0 < Q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : ⌊a * (Q:ℝ)⌋₊ + 1 ≤ k + ⌊b * (Q:ℝ)⌋₊)
    (hba : ⌊b * (Q:ℝ)⌋₊ + 1 ≤ k + ⌊a * (Q:ℝ)⌋₊) :
    tdist a b ≤ k / (Q:ℝ) := by
  have hq : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have side (u v : ℝ) (hv : 0 ≤ v) (huv : v ≤ u)
      (h : ⌊u * (Q:ℝ)⌋₊ + 1 ≤ k + ⌊v * (Q:ℝ)⌋₊) : tdist u v ≤ k / (Q:ℝ) := by
    apply (min_le_left (Int.fract (u-v)) _).trans
    have g : Int.fract (u-v) ≤ u-v :=
      sub_le_self _ (by exact_mod_cast Int.floor_nonneg.mpr (sub_nonneg.mpr huv))
    apply g.trans
    apply (le_div_iff₀ hq).mpr
    have upper := Nat.lt_floor_add_one (u*(Q:ℝ))
    have lower := Nat.floor_le (mul_nonneg hv hq.le)
    have h' : (⌊u*(Q:ℝ)⌋₊:ℝ) + 1 ≤ (k:ℝ) + ⌊v*(Q:ℝ)⌋₊ := by exact_mod_cast h
    linarith
  rcases le_total b a with h | h
  · exact side a b hb h hab
  · rw [(Audit.A3384.prove_claim_4 a b).2.2]
    exact side b a ha h hba

lemma overlaps {N R S : ℕ} (hN : 0 < N) (hR : 0 < R) (τ : ℕ → ℝ)
    (hτ : ∀ k ∈ Icc 1 S, (k:ℝ) ≤ R * τ k)
    (T : Finset ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (T.filter (fun j => j ∈ runs (N*R) S a ∧ j ∈ runs (N*R) S b)).card ≤
    ((Icc 1 S).filter (fun k : ℕ => tdist a b ≤ τ k / N)).card := by
  let l := min ⌊a*((N*R:ℕ):ℝ)⌋₊ ⌊b*((N*R:ℕ):ℝ)⌋₊
  apply Finset.card_le_card_of_injOn (fun j => j - l + 1)
  · intro j hj
    simp only [mem_coe,mem_filter,runs,mem_Ico] at hj
    have hj' : j-l+1 ∈ Icc 1 S := by rw [mem_Icc]; unfold l; omega
    refine mem_filter.mpr ⟨hj',?_⟩
    have h := rawNear (Nat.mul_pos hN hR) (k := j-l+1) ha hb
      (by unfold l; omega) (by unfold l; omega)
    apply h.trans
    rw [Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have he := mul_le_mul_of_nonneg_left (hτ _ hj') (Nat.cast_nonneg N)
    linarith
  · intro i hi j hj e
    simp only [mem_coe,mem_filter,runs,mem_Ico,l] at hi hj e
    omega

noncomputable def hits (x : ℕ → ℝ) (Q S : ℕ) (A : Finset ℕ) (j : ℕ) : ℝ :=
  (A.filter (fun i => j ∈ runs Q S (x i))).card

lemma summedHits (x : ℕ → ℝ) (N Q S : ℕ) (a b : ℝ) :
    (∑ j ∈ strip Q S a b, hits x Q S (sector x N a b) j) =
      ((sector x N a b).card:ℝ)*S := by
  let A := sector x N a b
  let T := strip Q S a b
  unfold hits
  rw [incidence T A (fun j i => j ∈ runs Q S (x i)),← nsmul_eq_mul,← sum_const]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨_,l,u⟩ := mem_filter.mp hi
  have sub : runs Q S (x i) ⊆ T := by
    intro j hj
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    exact mem_Ico.mpr ⟨(Nat.floor_mono (mul_le_mul_of_nonneg_right l.le
      (Nat.cast_nonneg Q))).trans hl, hu.trans_le (Nat.add_le_add_right
      (Nat.floor_mono (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg Q))) S)⟩
  have e : T.filter (fun j => j ∈ runs Q S (x i)) = runs Q S (x i) := by
    ext j
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨sub h,h⟩⟩
  rw [e]
  simp [runs,Nat.card_Ico]

lemma sumSquares (x : ℕ → ℝ) {N R S : ℕ} (hN : 0 < N) (hR : 0 < R)
    (τ : ℕ → ℝ) (hτ : ∀ k ∈ Icc 1 S, (k:ℝ) ≤ R * τ k) (T A : Finset ℕ)
    (ha : ∀ i ∈ A, 0 ≤ x i) :
    (∑ j ∈ T, hits x (N*R) S A j ^ 2) ≤
      ∑ k ∈ Icc 1 S, ((pairsIn x N A (τ k)).card:ℝ) := by
  let P := A ×ˢ A
  let h (j : ℕ) (p : ℕ × ℕ) :=
    j ∈ runs (N*R) S (x p.1) ∧ j ∈ runs (N*R) S (x p.2)
  have eq (j : ℕ) : hits x (N*R) S A j ^ 2 = ((P.filter (h j)).card:ℝ) := by
    unfold hits
    rw [sq,← Nat.cast_mul,← card_product]
    congr 2
    ext p
    simp [h,P,and_assoc,and_left_comm]
  simp_rw [eq]
  rw [incidence T P h]
  unfold pairsIn
  rw [incidence (Icc 1 S) P (fun k p => tdist (x p.1) (x p.2) ≤ τ k / N)]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨h1,h2⟩ := mem_product.mp hp
  exact Nat.cast_le.mpr (overlaps hN hR τ hτ T (ha _ h1) (ha _ h2))

lemma testInterval (x : ℕ → ℝ) {N R S : ℕ} (hN : 0 < N) (hR : 0 < R)
    (τ : ℕ → ℝ) (hτ : ∀ k ∈ Icc 1 S, (k:ℝ) ≤ R * τ k)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (u : ℝ) :
    N * (2*u*S*(cdfFreq x N b - cdfFreq x N a) -
      u^2 * ((b-a)*R + ((S:ℝ)+1)/N)) ≤
      ∑ k ∈ Icc 1 S, ((pairsIn x N (sector x N a b) (τ k)).card:ℝ) := by
  let T := strip (N*R) S a b
  let W := hits x (N*R) S (sector x N a b)
  have point (j : ℕ) (_ : j ∈ T) : 2*u*W j - u^2 ≤ W j ^ 2 := by
    nlinarith [sq_nonneg (W j - u)]
  have h := Finset.sum_le_sum point
  dsimp only [W,T] at h
  rw [sum_sub_distrib,← mul_sum,summedHits,sum_const,nsmul_eq_mul] at h
  have nn : ∀ i ∈ sector x N a b, 0 ≤ x i :=
    fun i hi => ha.trans (mem_filter.mp hi).2.1.le
  apply le_trans _ (h.trans (sumSquares x hN hR τ hτ T _ nn))
  have bound := mul_le_mul_of_nonneg_left (stripCard (N*R) S ha hab) (sq_nonneg u)
  rw [sectorFreq x N ha hab]
  have hn : (N:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul] at bound
  calc
    _ = 2*u*((sector x N a b).card*S) -
        u^2*((b-a)*((N:ℝ)*R)+S+1) := by field_simp; ring
    _ ≤ _ := by linarith

structure Cuts (n : ℕ) (a b : ℕ → ℝ) : Prop where
  ends : ∀ i ∈ range n, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1
  sep : (range n : Set ℕ).PairwiseDisjoint (fun i => Set.Ioc (a i) (b i))

variable {x : ℕ → ℝ} {F : ℝ → ENNReal} {G : ℝ → ℝ}
  {n : ℕ} {a b : ℕ → ℝ}

lemma countPairs (c : Cuts n a b) (x : ℕ → ℝ) (N : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    (∑ i ∈ range n, ((pairsIn x N (sector x N (a i) (b i)) s).card:ℝ)) ≤
      N * (pairFN x N s + 1) := by
  let T (i : ℕ) := pairsIn x N (sector x N (a i) (b i)) s
  have hdis : (range n : Set ℕ).PairwiseDisjoint T := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have fi := (mem_product.mp (mem_filter.mp hp).1).1
    have fj := (mem_product.mp (mem_filter.mp hq).1).1
    exact Set.disjoint_left.mp (c.sep hi hj hne) (mem_filter.mp fi).2 (mem_filter.mp fj).2
  have sub : (range n).biUnion T ⊆ pairsIn x N (Icc 1 N) s := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    obtain ⟨hij,d⟩ := mem_filter.mp hi
    obtain ⟨hu,hv⟩ := mem_product.mp hij
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hv).1⟩,d⟩
  have card := Finset.card_le_card sub
  rw [card_biUnion hdis] at card
  rw [mul_add, mul_one,Audit.A3384.prove_claim_6 x N s hs]
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card

lemma allTests (c : Cuts n a b) (x : ℕ → ℝ) {N R S : ℕ} (hN : 0 < N) (hR : 0 < R)
    (τ : ℕ → ℝ) (ht : ∀ k ∈ Icc 1 S, 0 < τ k)
    (hτ : ∀ k ∈ Icc 1 S, (k:ℝ) ≤ R * τ k) (u : ℕ → ℝ) :
    (∑ i ∈ range n, (2*u i*S*(cdfFreq x N (b i) - cdfFreq x N (a i)) -
      (u i)^2 * ((b i-a i)*R + ((S:ℝ)+1)/N))) ≤
      ∑ k ∈ Icc 1 S, (pairFN x N (τ k) + 1) := by
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by positivity)
  rw [mul_sum,mul_sum]
  apply le_trans (Finset.sum_le_sum (fun i hi =>
    testInterval x hN hR τ hτ (c.ends i hi).1 (c.ends i hi).2.1 (u i)))
  rw [sum_comm]
  exact Finset.sum_le_sum fun k hk => countPairs c x N (τ k) (ht k hk).le

lemma pairReal (hf : HasPairLimit x F) {t : ℝ} (ht : 0 < t) (h : F t ≠ ⊤) :
    Tendsto (fun N => pairFN x N t) atTop (𝓝 (F t).toReal) := by
  apply ((ENNReal.tendsto_toReal h).comp (hf t ht)).congr'
  exact Eventually.of_forall fun N => ENNReal.toReal_ofReal (by unfold pairFN; positivity)

lemma cdfMono (hg : HasAsympCDF x G) {l r : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) : G l ≤ G r := by
  apply le_of_tendsto_of_tendsto (hg l ⟨hl,hlr.trans hr⟩) (hg r ⟨hl.trans hlr,hr⟩)
  filter_upwards with N
  have h := sectorFreq x N hl hlr
  exact sub_nonneg.mp (h.symm ▸ (by positivity : 0 ≤ (sector x N l r).card / (N:ℝ)))

lemma testLimit (hg : HasAsympCDF x G) (hf : HasPairLimit x F) (c : Cuts n a b)
    {R S : ℕ} (hR : 0 < R) (τ : ℕ → ℝ)
    (ht : ∀ k ∈ Icc 1 S, 0 < τ k)
    (hτ : ∀ k ∈ Icc 1 S, (k:ℝ) ≤ R * τ k)
    (finite : ∀ k ∈ Icc 1 S, F (τ k) ≠ ⊤) (u : ℕ → ℝ) :
    (∑ i ∈ range n, (2*u i*S*(G (b i) - G (a i)) - (u i)^2*((b i-a i)*R))) ≤
      ∑ k ∈ Icc 1 S, ((F (τ k)).toReal + 1) := by
  have htail : Tendsto (fun N : ℕ => ((S:ℝ)+1)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lhs : Tendsto (fun N => ∑ i ∈ range n,
      (2*u i*S*(cdfFreq x N (b i) - cdfFreq x N (a i)) -
      (u i)^2 * ((b i-a i)*R + ((S:ℝ)+1)/N))) atTop
      (𝓝 (∑ i ∈ range n, (2*u i*S*(G (b i) - G (a i)) - (u i)^2*((b i-a i)*R)))) := by
    apply tendsto_finsetSum
    intro i hi
    obtain ⟨hl,hlr,hr⟩ := c.ends i hi
    have hd := (hg _ ⟨hl.trans hlr,hr⟩).sub (hg _ ⟨hl,hlr.trans hr⟩)
    simpa only [add_zero] using (hd.const_mul (2*u i*S)).sub
      ((htail.const_add ((b i-a i)*R)).const_mul (u i ^ 2))
  have rhs : Tendsto (fun N => ∑ k ∈ Icc 1 S, (pairFN x N (τ k) + 1)) atTop
      (𝓝 (∑ k ∈ Icc 1 S, ((F (τ k)).toReal + 1))) :=
    tendsto_finsetSum _ fun k hk => (pairReal hf (ht k hk) (finite k hk)).add_const 1
  apply le_of_tendsto_of_tendsto lhs rhs
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact allTests c x hN hR τ ht hτ u

lemma distEnds (hg : HasAsympCDF x G) {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) :
    G (max u v) - G (min u v) = dist (G u) (G v) := by
  rw [Real.dist_eq]
  rcases le_total u v with h | h
  · rw [max_eq_right h,min_eq_left h,abs_of_nonpos
      (sub_nonpos.mpr (cdfMono hg hu.1 h hv.2)),neg_sub]
  · rw [max_eq_left h,min_eq_right h,abs_of_nonneg
      (sub_nonneg.mpr (cdfMono hg hv.1 h hu.2))]

lemma acOfFinite (hg : HasAsympCDF x G) (hf : HasPairLimit x F)
    {s : ℝ} (hs : 0 < s) (fin : F s ≠ ⊤) :
    AbsolutelyContinuousOnInterval G 0 1 := by
  obtain ⟨R,hR⟩ := exists_nat_gt (1/s)
  have hmul : 1 ≤ (R:ℝ)*s := ((div_lt_iff₀ hs).mp hR).le
  have hpos : 0 < R := by exact_mod_cast (lt_trans (by positivity : 0 < 1/s) hR)
  rw [absolutelyContinuousOnInterval_iff]
  intro ε he
  let t := ((F s).toReal + 1)/ε
  have ht : 0 < t := by unfold t; positivity
  have te : t*ε = (F s).toReal+1 := div_mul_cancel₀ _ he.ne'
  refine ⟨ε/(t*R), by positivity, ?_⟩
  rintro ⟨n,z⟩ hz len
  let a (i : ℕ) := min (z i).1 (z i).2
  let b (i : ℕ) := max (z i).1 (z i).2
  have edges (i : ℕ) (hi : i ∈ range n) :
      (z i).1 ∈ Set.Icc (0:ℝ) 1 ∧ (z i).2 ∈ Set.Icc (0:ℝ) 1 := by
    simpa only [Set.uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using hz.1 i hi
  have cuts : Cuts n a b := by
    refine ⟨?_,hz.2⟩
    intro i hi
    obtain ⟨h₁,h₂⟩ := edges i hi
    exact ⟨le_min h₁.1 h₂.1,(min_le_left _ _).trans (le_max_left _ _),max_le h₁.2 h₂.2⟩
  have e := testLimit hg hf cuts (S := 1) hpos (fun _ => s)
    (fun _ _ => hs) (by
      intro k hk
      have hk' : k = 1 := by simp at hk; exact hk
      simpa [hk'] using hmul) (fun _ _ => fin) (fun _ => t)
  have sumEq : (∑ i ∈ range n, (2*t*(↑(1:ℕ):ℝ)*(G (b i)-G (a i)) -
      t^2*((b i-a i)*R))) =
      2*t * (∑ i ∈ range n, dist (G (z i).1) (G (z i).2)) -
      t^2 * R * (∑ i ∈ range n, dist (z i).1 (z i).2) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← distEnds hg (edges i hi).1 (edges i hi).2]
    have ew : dist (z i).1 (z i).2 = b i - a i := by
      rw [Real.dist_eq]
      exact (max_sub_min_eq_abs' _ _).symm
    rw [ew,Nat.cast_one]
    unfold a b
    ring
  rw [sumEq,Icc_self,sum_singleton] at e
  have hlen := (lt_div_iff₀ (show 0 < t*(R:ℝ) by positivity)).mp len
  dsimp only at hlen ⊢
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*t by positivity)
  linarith [mul_lt_mul_of_pos_left hlen ht]

lemma cdfFromAC (h : AbsolutelyContinuousOnInterval G 0 1) : AbsContCDF G := by
  refine ⟨deriv G, (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
    h.intervalIntegrable_deriv, ?_⟩
  intro t ht
  have sub : Set.uIcc 0 t ⊆ Set.uIcc (0:ℝ) 1 := by
    rw [Set.uIcc_of_le ht.1,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl ht.2
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1,
    (h.mono sub).integral_deriv_eq_sub]
  ring

noncomputable def pairUpper (F : ℝ → ENNReal) :=
  Filter.limsup (fun s : ℝ => F s / (2 * ENNReal.ofReal s)) Filter.atTop

lemma monotonePair (hf : HasPairLimit x F) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    F s ≤ F t := by
  apply le_of_tendsto_of_tendsto (hf s hs) (hf t (hs.trans_le hst))
  filter_upwards with N
  exact ENNReal.ofReal_le_ofReal (Audit.A3384.prove_claim_5 x N s t hst)

lemma globalLine (hf : HasPairLimit x F) (fin : pairUpper F ≠ ⊤)
    {r : ℝ} (hr : (pairUpper F).toReal < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      F k ≠ ⊤ ∧ (F k).toReal + 1 ≤ r*(2*k) + C := by
  have rp := lt_of_le_of_lt ENNReal.toReal_nonneg hr
  have e : ∀ᶠ s : ℝ in atTop, F s / (2*ENNReal.ofReal s) < ENNReal.ofReal r :=
    eventually_lt_of_limsup_lt ((ENNReal.lt_ofReal_iff_toReal_lt fin).mpr hr)
  obtain ⟨u,hu⟩ := eventually_atTop.mp e
  let T := max u 1
  have tp : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hT : u ≤ T := le_max_left _ _
  refine ⟨r*(2*T)+1,by positivity,?_⟩
  intro k hk
  have kp : 0 < (k:ℝ) := by positivity
  let s := max T (k:ℝ)
  have ks : (k:ℝ) ≤ s := le_max_right _ _
  have sp := kp.trans_le ks
  have ub : F k ≤ ENNReal.ofReal r * (2*ENNReal.ofReal s) := by
    apply (monotonePair hf kp ks).trans
    have hp : 2*ENNReal.ofReal s ≠ 0 := by positivity
    exact (ENNReal.div_le_iff hp (by finiteness)).mp
      (hu s (hT.trans (le_max_left _ _))).le
  refine ⟨ne_top_of_le_ne_top (by finiteness) ub,?_⟩
  have h := ENNReal.toReal_mono (by finiteness) ub
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal rp.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal sp.le, ENNReal.toReal_ofNat] at h
  have es : s ≤ T+k := max_le (le_add_of_nonneg_right kp.le) (le_add_of_nonneg_left tp.le)
  linarith [mul_le_mul_of_nonneg_left es rp.le]

lemma quadratic (hg : HasAsympCDF x G) (hf : HasPairLimit x F)
    (fin : pairUpper F ≠ ⊤) (c : Cuts n a b) (u : ℕ → ℝ) :
    (∑ i ∈ range n, (2*u i*(G (b i)-G (a i)) - (u i)^2*(b i-a i))) ≤
      (pairUpper F).toReal := by
  let H := ∑ i ∈ range n, (2*u i*(G (b i)-G (a i)) - (u i)^2*(b i-a i))
  by_contra! bad
  obtain ⟨r,hr,rh⟩ := exists_between bad
  have rp := lt_of_le_of_lt ENNReal.toReal_nonneg hr
  obtain ⟨C,hc,line⟩ := globalLine hf fin hr
  have hp : 0 < H-r := sub_pos.mpr rh
  obtain ⟨S,hS⟩ := exists_nat_gt ((r+C)/(H-r))
  have sp : 0 < (S:ℝ) := lt_trans (by positivity) hS
  have hi (k : ℕ) (hk : k ∈ Icc 1 S) : 0 < k := (mem_Icc.mp hk).1
  have bound : (S:ℝ)^2*H ≤ r*(S*(S+1)) + S*C := by
    calc
      _ = ∑ i ∈ range n, (2*((S:ℝ)*u i)*S*(G (b i)-G (a i)) -
          ((S:ℝ)*u i)^2*((b i-a i)*(↑(1:ℕ):ℝ))) := by
        unfold H
        rw [Finset.mul_sum]
        exact sum_congr rfl (fun i _ => by push_cast; ring)
      _ ≤ ∑ k ∈ Icc 1 S, ((F k).toReal + 1) :=
        testLimit hg hf c (R := 1) (by decide) (fun k => (k:ℝ))
          (fun k hk => by exact_mod_cast hi k hk) (fun k _ => by simp)
          (fun k hk => (line k (hi k hk)).1) (fun i => S*u i)
      _ ≤ ∑ k ∈ Icc 1 S, (r*(2*k) + C) :=
        sum_le_sum (fun k hk => (line k (hi k hk)).2)
      _ = _ := by rw [sum_add_distrib,← mul_sum,Audit.A3384.sum_two_mul_aux,
        sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  linarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp hS) sp]

noncomputable def node (N i : ℕ) : ℝ := (i:ℝ) / N

noncomputable def increment (G : ℝ → ℝ) (N i : ℕ) :=
  (N:ℝ) * (G (node N (i+1)) - G (node N i))

lemma meshCuts (N : ℕ) (hN : 0 < N) :
    Cuts N (node N) (fun i => node N (i+1)) := by
  have hn : 0 < (N:ℝ) := by positivity
  have inc {i j} (h : i ≤ j) : node N i ≤ node N j := by
    apply div_le_div_of_nonneg_right _ hn.le
    exact_mod_cast h
  constructor
  · intro i hi
    refine ⟨div_nonneg (by positivity) hn.le,inc (Nat.le_succ i),?_⟩
    rw [node,div_le_iff₀ hn,one_mul]
    exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
  · intro i _ j _ h
    apply Set.disjoint_left.mpr
    intro y hy hz
    rcases lt_or_gt_of_ne h with l | r
    · exact (lt_of_lt_of_le hz.1 hy.2).not_ge (inc (Nat.succ_le_of_lt l))
    · exact (lt_of_lt_of_le hy.1 hz.2).not_ge (inc (Nat.succ_le_of_lt r))

lemma nodeStep (N i : ℕ) : node N (i+1) - node N i = 1/(N:ℝ) := by
  unfold node
  rw [← sub_div, Nat.cast_add,Nat.cast_one,add_sub_cancel_left]

lemma incrementBound (hg : HasAsympCDF x G) (hf : HasPairLimit x F)
    (fin : pairUpper F ≠ ⊤) (N : ℕ) (hN : 0 < N) :
    (∑ i ∈ range N, (increment G N i)^2 * (1/(N:ℝ))) ≤ (pairUpper F).toReal := by
  apply le_trans _ (quadratic hg hf fin (meshCuts N hN) (increment G N))
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [nodeStep,increment]
  field_simp
  ring

noncomputable def idx (N : ℕ) (y : ℝ) := ⌊y*(N:ℝ)⌋₊

lemma contains {y : ℝ} (hy : 0 ≤ y) {N : ℕ} (hN : 0 < N) :
    y ∈ Set.Ico (node N (idx N y)) (node N (idx N y+1)) := by
  have hn : 0 < (N:ℝ) := by positivity
  constructor
  · exact (div_le_iff₀ hn).mpr (Nat.floor_le (mul_nonneg hy hn.le))
  · rw [node,lt_div_iff₀ hn, Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _

lemma idxRange {y : ℝ} (hy : y ∈ Set.Ico (0:ℝ) 1) {N : ℕ} (hN : 0 < N) :
    idx N y ∈ range N := by
  have hn : 0 < (N:ℝ) := by positivity
  exact mem_range.mpr ((Nat.floor_lt (mul_nonneg hy.1 hn.le)).mpr
    (mul_lt_of_lt_one_left hn hy.2))

lemma meshError {H : ℝ → ℝ} {y c : ℝ} (h : HasDerivAt H c y)
    (z : ℕ → ℝ) (hz : ∀ N : ℕ, 0 < N → |z N - y| ≤ 1/(N:ℝ)) :
    Tendsto (fun N : ℕ => (N:ℝ)*(H (z N)-H y - (z N-y)*c)) atTop (𝓝 0) := by
  have zlim : Tendsto z atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_atTop_nhds_zero_nat
    · exact Eventually.of_forall fun _ => dist_nonneg
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      rw [Real.dist_eq]
      exact hz N hN
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [zlim.eventually (h.isLittleO.bound (half_pos hε)),eventually_gt_atTop (0:ℕ)]
    with N hsmall hN
  simp only [Real.norm_eq_abs,smul_eq_mul] at hsmall
  have hn : 0 < (N:ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_mul,abs_of_pos hn]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (hsmall.trans (mul_le_mul_of_nonneg_left (hz N hN) (half_pos hε).le)) hn.le)
  calc
    (N:ℝ)*(ε/2*(1/N)) = ε/2 := by field_simp
    _ < _ := half_lt_self hε

lemma secantLimit {H : ℝ → ℝ} {y c : ℝ} (hy : y ∈ Set.Ico (0:ℝ) 1)
    (h : HasDerivAt H c y)
    (e : ∀ t ∈ Set.Icc (0:ℝ) 1, G t = G 0 + H t) :
    Tendsto (fun N => increment G N (idx N y)) atTop (𝓝 c) := by
  let l (N : ℕ) := node N (idx N y)
  let r (N : ℕ) := node N (idx N y+1)
  have gap (N : ℕ) : r N - l N = 1/(N:ℝ) := nodeStep _ _
  have ll := meshError h l (by
    intro N hN
    have low : l N ≤ y := (contains hy.1 hN).1
    have high : y < r N := (contains hy.1 hN).2
    rw [abs_of_nonpos (sub_nonpos.mpr low),← gap]
    linarith)
  have rr := meshError h r (by
    intro N hN
    have low : l N ≤ y := (contains hy.1 hN).1
    have high : y < r N := (contains hy.1 hN).2
    rw [abs_of_nonneg (sub_nonneg.mpr high.le),← gap]
    linarith)
  have lim := (rr.sub ll).add_const c
  rw [sub_zero,zero_add] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hn : 0 < (N:ℝ) := by positivity
  obtain ⟨hl,hlr,hr⟩ := (meshCuts N hN).ends _ (idxRange hy hN)
  change (N:ℝ)*(H (r N) - H y - (r N-y)*c) -
      (N:ℝ)*(H (l N) - H y - (l N-y)*c) + c = (N:ℝ)*(G (r N) - G (l N))
  rw [e (r N) ⟨hl.trans hlr,hr⟩, e (l N) ⟨hl,hlr.trans hr⟩]
  have h1 : (N:ℝ)*(r N-l N) = 1 := by rw [gap]; field_simp
  linear_combination -c * h1

noncomputable def cellCost (G : ℝ → ℝ) (N i : ℕ) : ℝ → ENNReal :=
  (Set.Ico (node N i) (node N (i+1))).indicator
    (fun _ => ENNReal.ofReal ((increment G N i)^2))

noncomputable def totalCost (G : ℝ → ℝ) (N : ℕ) (y : ℝ) :=
  ∑ i ∈ range N, cellCost G N i y

lemma measureCost (G : ℝ → ℝ) (N i : ℕ) : Measurable (cellCost G N i) :=
  measurable_const.indicator measurableSet_Ico

lemma integralCost (hg : HasAsympCDF x G) (hf : HasPairLimit x F)
    (fin : pairUpper F ≠ ⊤) (N : ℕ) (hN : 0 < N) :
    (∫⁻ y, totalCost G N y) ≤ pairUpper F := by
  unfold totalCost
  rw [lintegral_finsetSum _ (fun i _ => measureCost G N i)]
  have h := (ENNReal.ofReal_le_iff_le_toReal fin).mpr (incrementBound hg hf fin N hN)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)] at h
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro i _
  rw [cellCost,lintegral_indicator measurableSet_Ico,setLIntegral_const,Real.volume_Ico,
    nodeStep, ENNReal.ofReal_mul (sq_nonneg _)]

lemma densityIntegral (hg : HasAsympCDF x G) (hf : HasPairLimit x F)
    (g : ℝ → ℝ) (h : IntegrableOn g (Set.Icc 0 1) volume)
    (eq : ∀ t ∈ Set.Icc (0:ℝ) 1,
      G t = G 0 + ∫ y in Set.Icc 0 t, g y ∂volume) :
    (∫⁻ y in Set.Icc (0:ℝ) 1, ENNReal.ofReal ((g y)^2)) ≤ pairUpper F := by
  by_cases fin : pairUpper F = ⊤
  · exact fin.symm ▸ le_top
  let H (z : ℝ) := ∫ y in (0:ℝ)..z, g y
  have e : ∀ z ∈ Set.Icc (0:ℝ) 1, G z = G 0 + H z := by
    intro z hz
    unfold H
    rw [eq z hz, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hz.1]
  have hi : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr h
  have da := hi.ae_hasDerivAt_integral
  rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
  calc
    _ ≤ ∫⁻ y in Set.Ico (0:ℝ) 1, Filter.liminf (fun N => totalCost G N y) atTop := by
      apply lintegral_mono_ae
      rw [ae_restrict_iff' measurableSet_Ico]
      filter_upwards [da] with y dy hy
      have h0 : (0:ℝ) ∈ Set.uIcc 0 1 := Set.left_mem_uIcc
      have h1 : y ∈ Set.uIcc (0:ℝ) 1 := by
        rw [Set.uIcc_of_le zero_le_one]
        exact ⟨hy.1,hy.2.le⟩
      have lim := ENNReal.tendsto_ofReal ((secantLimit hy (dy h1 0 h0) e).pow 2)
      apply lim.liminf_eq.symm.le.trans
      refine Filter.liminf_le_liminf ?_
      filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      apply le_trans _ (Finset.single_le_sum (f := fun i => cellCost G N i y)
        (fun _ _ => zero_le) (idxRange hy hN))
      rw [cellCost, Set.indicator_of_mem (contains hy.1 hN)]
    _ ≤ ∫⁻ y, Filter.liminf (fun N => totalCost G N y) atTop :=
      setLIntegral_le_lintegral _ _
    _ ≤ Filter.liminf (fun N => ∫⁻ y, totalCost G N y) atTop :=
      lintegral_liminf_le (fun N => Finset.measurable_sum _ (fun i _ => measureCost G N i))
    _ ≤ pairUpper F := by
      refine le_trans (liminf_le_limsup (f := atTop)) ?_
      refine Filter.limsup_le_of_le (h := ?_)
      filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      exact integralCost hg hf fin N hN

theorem prove_claim_2 : Audit.A3384.claim_2 := by
  intro y H P _ hg hf
  refine ⟨?_,densityIntegral hg hf⟩
  intro bad s hs
  by_contra fin
  exact bad (cdfFromAC (acOfFinite hg hf hs fin))

end Sub.S8388
