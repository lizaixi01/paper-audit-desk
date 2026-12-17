import Audit.A5249
import Audit.A5249s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5645

open Audit.A5249 Audit.A5249s4 Filter Finset Topology

-- Retain both guarantees on a single two-arm comparison.
-- The halving test uses a strict improvement. Uniform sampling allows ties.
def pair17 : Prop :=
  ∀ (a b x y E : ℝ), a < b → 0 ≤ E → |x-a| ≤ E → |y-b| ≤ E →
    (y < x → b-a ≤ 2*E) ∧ (y ≤ x → b-a ≤ y-x+2*E)

def ends17 (a b : ℝ) : Limit 0 := fun i => if i = 0 then a else b

def probe17 (a b x y : ℝ) : Loss 0 :=
  fun i t => if t = 1 then ends17 x y i else ends17 a b i

theorem probeLimit17 (a b x y : ℝ) : Arrives (probe17 a b x y) (ends17 a b) := by
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 2] with t ht
  simp [probe17, show t ≠ 1 by omega]

theorem probeBand17 {a b x y E : ℝ} (h : 0 ≤ E) (ha : |x-a| ≤ E) (hb : |y-b| ≤ E)
    (i : Arm 0) (t : ℕ) : |probe17 a b x y i t - ends17 a b i| ≤ E := by
  unfold probe17 ends17
  split_ifs <;> simp_all only [sub_self, abs_zero]

theorem gamBand17 {n : ℕ} (hn : 0 < n) (L : Fin n → ℕ → ℝ) (v : Fin n → ℝ)
    {t : ℕ} {E : ℝ} (h : 0 ≤ E) (H : ∀ i j, |L i j - v i| ≤ E) :
    gammaBar hn L v t ≤ E := by
  apply sup'_le
  intro i _
  refine Real.sSup_le ?_ h
  rintro _ ⟨j,_,rfl⟩
  exact H i j

theorem probeUniform17 {a b x y : ℝ} (hy : y ≤ x) :
    winner 2 (probe17 a b x y) 1 := by
  intro i
  fin_cases i <;> norm_num [probe17,ends17]
  exact hy

theorem probeNew17 {a b x y : ℝ} (hy : y < x) :
    finalArms 2 (probe17 a b x y) = {1} := by
  have hr : rounds 0 = 1 := by decide
  have hu : (univ : Finset (Arm 0)) = {0,1} := by decide
  ext i
  fin_cases i <;> simp [finalArms,hr,liveAt,hu,probe17,ends17,hy,hy.le]

theorem probeOld17 {a b x y : ℝ} (hy : y < x) :
    ∃ S, IsSHRun (n:=2) (by decide) (probe17 a b x y) 2 S ∧ S (Nat.clog 2 2) = {1} := by
  let S : ℕ → Finset (Fin 2) := fun k => if k = 0 then univ else {1}
  have hr : Nat.clog 2 2 = 1 := by decide
  refine ⟨S, ⟨rfl,?_⟩,by simp [hr,S]⟩
  intro k hk
  rw [hr] at hk
  have : k = 0 := by omega
  subst k
  have ht : shCumPulls 2 S 0 = 1 := by simp [shCumPulls,S,hr]
  let σ : Fin (S 0).card ≃ S 0 := {
    toFun i := ⟨1 - (show Fin 2 from i),mem_univ _⟩
    invFun i := (1 : Fin 2) - i.val
    left_inv i := by fin_cases i <;> rfl
    right_inv i := by apply Subtype.ext; change 1 - (1 - i.val) = i.val; exact sub_sub_cancel _ _
  }
  refine ⟨by decide,σ,?_,?_⟩
  · intro i j hij
    rw [ht]
    change Fin 2 at i j
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hy.le
    · exact ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hij).elim
    · exact le_rfl
  · rw [ht]
    have he : (σ ⟨(S 0).card / 2 - 1, by decide⟩).val = 1 := by decide
    rw [he]
    ext i
    fin_cases i <;> simp [S,probe17,ends17,hy]


theorem endsOrd17 {a b : ℝ} (hab : a < b) : OrderedEnds (ends17 a b) := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [ends17] at *
    exact hab.le
  · intro i hi
    simp [ends17,hi,hab]

theorem originalPair17 (H : Audit.A5249.claim_4) : pair17 := by
  intro a b x y E hab hE hx hy
  have h := H 2 (by decide) 2 (probe17 a b x y) (ends17 a b) (probeLimit17 a b x y)
    (fun i => (endsOrd17 hab).1 (Fin.zero_le i))
  have hb := gamBand17 (n:=2) (by decide) (probe17 a b x y) (ends17 a b) (t:=1) hE (probeBand17 hE hx hy)
  have hr : Nat.clog 2 2 = 1 := by decide
  constructor
  · intro hlt
    obtain ⟨S,hS,hf⟩ := probeOld17 (a:=a) (b:=b) hlt
    have g := h.1 (by decide) S 1 hS hf
    rw [hr] at g
    norm_num only [Nat.cast_one,one_mul] at g
    exact g.trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  · intro hle
    have g := (h.2 (by decide) (by decide) 1 (probeUniform17 hle)).1
    exact g.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by norm_num)))

theorem secondaryPair17 (H : Audit.A5249s4.claim_1) : pair17 := by
  intro a b x y E hab hE hx hy
  have h := H 0 (probe17 a b x y) (ends17 a b) (endsOrd17 hab) (probeLimit17 a b x y) 2
  have hb : envelope (probe17 a b x y) (ends17 a b) 1 ≤ E := by
    exact Real.iSup_le (fun i => Real.iSup_le (fun j => probeBand17 hE hx hy i j.val) hE) hE
  have hr : rounds 0 = 1 := by decide
  constructor
  · intro hlt
    have g := h.1 1 (probeNew17 hlt)
    rw [hr] at g
    norm_num only [Nat.cast_one,one_mul] at g
    exact g.trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  · intro hle
    have g := (h.2 (by decide) 1 (probeUniform17 hle)).1
    exact g.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by norm_num)))


-- Chain comparisons along a surviving path. A discarded arm is replaced
-- by a retained arm with strictly smaller observed loss in that round.
theorem track17 (H : pair17) {n : ℕ} (v : Fin n → ℝ) (L : Fin n → ℕ → ℝ)
    (S : ℕ → Finset (Fin n)) (r t : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hl : ∀ i j, t ≤ j → |L i j - v i| ≤ E)
    (h : ∀ k, k < r → ∀ a ∈ S k,
      ∃ b ∈ S (k+1), b = a ∨ ∃ j, t ≤ j ∧ L b j < L a j)
    (a b : Fin n) (ha : a ∈ S 0) (hb : S r = {b}) :
    v b - v a ≤ (r : ℝ) * 2 * E := by
  have step (k : ℕ) (hk : k ≤ r) : ∃ c ∈ S k, v c - v a ≤ (k : ℝ) * 2 * E := by
    induction k with
    | zero => exact ⟨a,ha,by simp⟩
    | succ k ih =>
      obtain ⟨c,hc,hv⟩ := ih (by omega)
      obtain ⟨d,hd,hdc⟩ := h k hk c hc
      have hdiff : v d - v c ≤ 2 * E := by
        rcases hdc with rfl | ⟨j,hj,hlt⟩
        · linarith
        rcases lt_or_ge (v c) (v d) with hcd | hdc
        · exact (H _ _ _ _ _ hcd hE (hl c j hj) (hl d j hj)).1 hlt
        · linarith
      refine ⟨d,hd,?_⟩
      push_cast
      linarith
  obtain ⟨c,hc,hv⟩ := step r le_rfl
  rw [hb,mem_singleton] at hc
  exact hc ▸ hv

theorem uniform17 (H : pair17) {a b x y E : ℝ} (hab : a ≤ b)
    (hx : |x-a| ≤ E) (hy : |y-b| ≤ E) (hle : y ≤ x) :
    b-a ≤ y-x+2*E ∧ y-x+2*E ≤ 2*E := by
  refine ⟨?_, by linarith⟩
  rcases hab.eq_or_lt with rfl | h
  · obtain ⟨_,h1⟩ := abs_le.mp hx
    obtain ⟨h2,_⟩ := abs_le.mp hy
    linarith
  · exact (H a b x y E h ((abs_nonneg _).trans hx) hx hy).2 hle

theorem rangeBound17 {f : ℕ → ℝ} {b : ℝ} (h : Tendsto f atTop (𝓝 b)) :
    BddAbove (Set.range (fun j => |f j - b|)) :=
  (h.sub (tendsto_const_nhds (x:=b))).abs.bddAbove_range

theorem gammaMem17 {n : ℕ} (hn : 0 < n) {L : Fin n → ℕ → ℝ} {v : Fin n → ℝ}
    (h : ∀ i, Tendsto (L i) atTop (𝓝 (v i))) {t : ℕ} (ht : 1 ≤ t)
    (i : Fin n) (j : ℕ) (hj : t ≤ j) : |L i j - v i| ≤ gammaBar hn L v t := by
  refine le_trans (b := armGamma (L i) (v i) t) ?_ (le_sup' (fun a => armGamma (L a) (v a) t) (mem_univ i))
  refine le_csSup ?_ ⟨j,max_le (ht.trans hj) hj,rfl⟩
  apply (rangeBound17 (h i)).mono
  rintro z ⟨m,_,rfl⟩
  exact ⟨m,rfl⟩

theorem envMem17 {n : ℕ} {L : Loss n} {v : Limit n} (h : Arrives L v) (t : ℕ)
    (i : Arm n) (j : ℕ) (hj : t ≤ j) : |L i j - v i| ≤ envelope L v t := by
  refine le_trans (b := ⨆ k : Set.Ici t, |L i k.val - v i|) ?_
    (le_ciSup (f:=fun a => ⨆ k : Set.Ici t, |L a k.val - v a|) (Set.finite_range _).bddAbove i)
  refine le_ciSup (f:=fun k : Set.Ici t => |L i k.val - v i|) ?_ ⟨j,hj⟩
  apply (rangeBound17 (h i)).mono
  rintro _ ⟨u,rfl⟩
  exact ⟨u.val,rfl⟩


theorem toOriginal17 (H : pair17) : Audit.A5249.claim_4 := by
  intro n hn B L v h h0
  let z : Fin n := ⟨0,by omega⟩
  have hn0 : 0 < n := by omega
  have hr : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hn
  constructor
  · intro hB S b hs hb
    have ht := Nat.div_pos hB (Nat.mul_pos hn0 hr)
    have hl := gammaMem17 hn0 h ht
    have hE := (abs_nonneg _).trans (hl z _ le_rfl)
    refine track17 H v L S (Nat.clog 2 n) _ _ hE hl ?_ z b (by rw [hs.1]; exact mem_univ _) hb
    intro k hk a ha
    obtain ⟨hc,σ,_,hs'⟩ := hs.2 k hk
    let m : Fin (S k).card := ⟨(S k).card / 2 - 1,by omega⟩
    let c := (σ m).val
    have hj : B / (n * Nat.clog 2 n) ≤ shCumPulls B S k := by
      have hk₀ : B / ((S 0).card * Nat.clog 2 n) ≤ shCumPulls B S k :=
        single_le_sum (f:=fun j => B / ((S j).card * Nat.clog 2 n))
          (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.succ_pos k))
      simpa only [hs.1,card_univ,Fintype.card_fin] using hk₀
    by_cases hsmall : L a (shCumPulls B S k) ≤ L c (shCumPulls B S k)
    · refine ⟨a,?_,Or.inl rfl⟩
      rw [hs']
      exact mem_filter.mpr ⟨ha,hsmall⟩
    · refine ⟨c,?_,Or.inr ⟨_,hj,lt_of_not_ge hsmall⟩⟩
      rw [hs']
      exact mem_filter.mpr ⟨(σ m).property,le_rfl⟩
  · intro _ hB i hi
    have hl := gammaMem17 hn0 h (Nat.div_pos hB hn0)
    exact uniform17 H (h0 i) (hl z _ le_rfl) (hl i _ le_rfl) (hi z)

theorem toSecondary17 (H : pair17) : Audit.A5249s4.claim_1 := by
  intro n L v hv h B
  constructor
  · intro i hi
    have hl := envMem17 h (B / ((n+2) * rounds n))
    have hE := (abs_nonneg _).trans (hl 0 _ le_rfl)
    refine track17 H v L (fun k => (liveAt B L k).1) (rounds n) _ _ hE hl ?_
      0 i (by simp [liveAt]) hi
    intro k _ a ha
    let U := (liveAt B L k).1
    let t := (liveAt B L k).2 + B / (U.card * rounds n)
    let ok := fun (x : Arm n) => (U.filter fun j => L j t < L x t).card < max 1 (U.card / 2)
    have hu : U.Nonempty := ⟨a,ha⟩
    have hr : 0 < rounds n := Nat.clog_pos (by decide) (by omega)
    have hj : B / ((n+2) * rounds n) ≤ t := by
      have hle : U.card ≤ n + 2 := by simpa only [Arm,Fintype.card_fin] using U.card_le_univ
      exact le_trans (Nat.div_le_div_left (Nat.mul_le_mul_right _ hle)
        (Nat.mul_pos (card_pos.mpr hu) hr)) (Nat.le_add_left _ _)
    obtain ⟨b,hb,hmin⟩ := exists_min_image U (fun z => L z t) hu
    have good (z : Arm n) (hz : ∀ w ∈ U, L z t ≤ L w t) : ok z := by
      have hh : U.filter (fun j => L j t < L z t) = ∅ :=
        filter_eq_empty_iff.mpr (fun w hw => not_lt_of_ge (hz w hw))
      unfold ok
      rw [hh,card_empty]
      omega
    by_cases hlt : L b t < L a t
    · exact ⟨b,mem_filter.mpr ⟨hb,good b hmin⟩, Or.inr ⟨t,hj,hlt⟩⟩
    · have hgood := good a (fun w hw => (le_of_not_gt hlt).trans (hmin w hw))
      exact ⟨a,mem_filter.mpr ⟨ha,hgood⟩, Or.inl rfl⟩
  · intro _ i hi
    have hl := envMem17 h (B / (n+2))
    exact uniform17 H (hv.1 (Fin.zero_le i)) (hl 0 _ le_rfl) (hl i _ le_rfl) (hi 0)

theorem solution : Audit.A5249.claim_4 ↔ Audit.A5249s4.claim_1 :=
  ⟨fun h => toSecondary17 (originalPair17 h),fun h => toOriginal17 (secondaryPair17 h)⟩

end Sub.S5645
