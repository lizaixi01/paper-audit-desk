import Audit.A6049
import Audit.A4253s46
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Order.Filter.AtTopBot.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11122

-- The independent version belongs to A4253.claim_46. Its registered replacement is A6049.claim_46.
open Audit.A6049 Audit.A4253s46
open scoped BigOperators
variable {n k : ℕ}

private def pointBounds (k : ℕ) (H : BMSGraph n) (c p : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → l ≤ k → ∀ T : Finset (Fin n), T.card = l →
    (multiDeg H T : ℝ) ≤ c*p^(l-1)*((H.card : ℝ)/n)

private theorem degrees (H : BMSGraph n) (c p : ℝ) (hc : 0 < c) (hp : 0 ≤ p) :
    bmsCodegreeBound k H c p ↔ pointBounds k H c p := by
  constructor
  · intro h l hl hkl T hT
    apply le_trans _ (h l hl hkl)
    exact_mod_cast (show multiDeg H T ≤ bmsMaximumDegree H l from
      Finset.le_sup (f := multiDeg H)
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T,hT⟩))
  · intro h l hl hkl
    have hr : 0 ≤ c*p^(l-1)*((H.card : ℝ)/n) := by positivity
    apply (Nat.le_floor_iff hr).mp
    apply Finset.sup_le
    intro T hT
    apply (Nat.le_floor_iff hr).mpr
    exact h l hl hkl T (Finset.mem_powersetCard.mp hT).2


private theorem emptyDegree (n k : ℕ) (c p : ℝ) :
    pointBounds k (n:=n) 0 c p := by
  intro l _ _ T _
  simp [multiDeg]



private noncomputable def countAt {r : ℕ} (H : BMSGraph r)
    (B : Set (Finset (Fin r))) (δ : ℝ) (m : ℕ) :=
  indepCountWith H m (fun I => ∀ D ∈ B, δ * (m : ℝ) ≤ ((I \ D).card : ℝ))

private def estimate {r : ℕ} (H : BMSGraph r)
    (B : Set (Finset (Fin r))) (α δ ε : ℝ) (m : ℕ) : Prop :=
  (countAt H B δ m : ℝ) ≤ (1-ε)^m * (Nat.choose ⌊α * (r:ℝ)⌋₊ m : ℝ)

private theorem weaker {r : ℕ} {H : BMSGraph r}
    {B : Set (Finset (Fin r))} {α δ ε η : ℝ} {m : ℕ}
    (h : estimate H B α δ ε m) (he : ε ≤ 1) (hη : η ≤ ε) :
    estimate H B α δ η m := by
  unfold estimate at h ⊢
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact pow_le_pow_left₀ (sub_nonneg.mpr he) (sub_le_sub_left hη 1) _

private theorem indepBound {r : ℕ} (H : BMSGraph r)
    (P : Finset (Fin r) → Prop) (m : ℕ) :
    indepCountWith H m P ≤ indepCountWith 0 m P := by
  classical
  unfold indepCountWith
  apply Finset.card_le_card
  intro I hi
  obtain ⟨hmem, _,hD⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hmem,by simp [IsIndepHyper],hD⟩

private theorem dominates {r : ℕ} (H : BMSGraph r)
    (B : Set (Finset (Fin r))) (δ : ℝ) (m : ℕ) :
    countAt H B δ m ≤ countAt 0 B δ m :=
  indepBound H (fun I => ∀ D ∈ B, δ * (m:ℝ) ≤ ((I \ D).card : ℝ)) m

private def AllIndices : Prop :=
  ∀ (k : ℕ) (v : ℕ → ℕ) (H : ∀ n, BMSGraph (v n)), (∀ n, 0 < v n) →
    (∀ n, bmsUniform k (H n)) → ∀ α c : ℝ, 0 < α → α < 1 → 0 < c →
    ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
    (∀ n, bmsCodegreeBound k (H n) c (p n)) → ∀ B, IsAlphaBStable v H α B →
    ∀ δ : ℝ, 0 < δ → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ n m : ℕ, C*p n*v n ≤ (m:ℝ) → estimate (H n) (B n) α δ ε m

private theorem read_all : Audit.A6049.claim_46 ↔ AllIndices := by rfl


private theorem tailFromAll (h : AllIndices) : Audit.A4253s46.claim_1 := by
  intro k v hv H hu α ha ha' c hc p hp hb B hB δ hd
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hb
  obtain ⟨r,hr⟩ := exists_nat_gt (1 / α)
  have hl : 1 < α * (r:ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ ha).mp hr
  have hr0 : 0 < r := by
    have : (0:ℝ) < r := lt_trans (by positivity) hr
    exact_mod_cast this
  let w : ℕ → ℕ := fun t => Nat.casesOn t r (fun j => v (N+j))
  let G : ∀ t, BMSGraph (w t) := fun t =>
    Nat.casesOn (motive := fun i => BMSGraph (w i)) t 0 (fun j => H (N+j))
  let q : ℕ → ℝ := fun t => Nat.casesOn t 0 (fun j => p (N+j))
  let D : ∀ t, Set (Finset (Fin (w t))) := fun t =>
    Nat.casesOn (motive := fun i => Set (Finset (Fin (w i)))) t Set.univ (fun j => B (N+j))
  have hw : ∀ t, 0 < w t := by
    rintro (_|j)
    · exact hr0
    · exact hv (N+j)
  have hg : ∀ t, bmsUniform k (G t) := by
    rintro (_|j)
    · change bmsUniform k (n:=r) 0
      simp [bmsUniform]
    · exact hu (N+j)
  have hq : ∀ t, 0 ≤ q t ∧ q t ≤ 1 := by
    rintro (_|j)
    · exact ⟨le_rfl,zero_le_one⟩
    · exact hp (N+j)
  have he : ∀ t, bmsCodegreeBound k (G t) c (q t) := by
    intro t
    apply (degrees _ _ _ hc (hq t).1).mpr
    cases t with
    | zero => exact emptyDegree r k c 0
    | succ j => exact hN (N+j) (by omega)
  have hs : IsAlphaBStable w G α D := by
    intro z hz
    obtain ⟨η,hη,L,hL⟩ := hB z hz
    refine ⟨η,hη,L+1,?_⟩
    rintro (_|j) hj
    · omega
    · exact hL (N+j) (by omega)
  obtain ⟨ε,C,hε,hC,hG⟩ := h k w G hw hg α c ha ha' hc q hq he D hs δ hd
  have hupp : ε ≤ 1 := by
    have h0 := hG 0 1 (by change C * 0 * (r:ℝ) ≤ _; simp)
    have hpos : 0 < (Nat.choose ⌊α * (r:ℝ)⌋₊ 1 : ℝ) := by
      have hx : 1 ≤ ⌊α * (r:ℝ)⌋₊ := (Nat.one_le_floor_iff _).mpr hl.le
      rw [Nat.choose_one_right]
      positivity
    have hmul : 0 ≤ (1-ε) * (Nat.choose ⌊α * (r:ℝ)⌋₊ 1 : ℝ) := by
      unfold estimate at h0
      rw [pow_one] at h0
      exact le_trans (Nat.cast_nonneg _) h0
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right hpos).mp hmul)
  refine ⟨ε/2,by positivity,by linarith,C,hC,N,?_⟩
  intro n hn m hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact weaker (hG (j+1) m hm) hupp (by linarith)


private theorem fixedIndex (h : Audit.A4253s46.claim_1)
    (k : ℕ) (t : ℝ) (htp : 0 ≤ t ∧ t ≤ 1) {r : ℕ} (hr : 0 < r) (H : BMSGraph r)
    (B : Set (Finset (Fin r))) (α δ : ℝ) (ha : 0 < α) (ht : α < 1) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, C*t*r ≤ (m:ℝ) → estimate H B α δ ε m := by
  let v : ℕ → ℕ := fun _ => r
  let H' : ∀ n, BMSGraph (v n) := fun _ => 0
  let B' : ∀ n, Set (Finset (Fin (v n))) := fun _ => B
  have hs : IsAlphaBStable v H' α B' := by
    intro z _
    refine ⟨1,zero_lt_one,0,?_⟩
    intro n _ A _
    left
    simp [H',inducedMultiEdges]
  obtain ⟨ε,he,ht',C,hC,N,hN⟩ :=
    h k v (fun _ => hr) H' (by simp [H']) α ha ht 1 zero_lt_one
      (fun _ => t) (fun _ => htp) (Filter.Eventually.of_forall fun _ => emptyDegree r k 1 t)
      B' hs δ hd
  refine ⟨ε,he,ht',C,hC,fun m hcm => ?_⟩
  have hm : estimate 0 B α δ ε m := hN N le_rfl m hcm
  exact le_trans (Nat.cast_le.mpr (dominates H B δ m)) hm

private theorem allFromTail (h : Audit.A4253s46.claim_1) : AllIndices := by
  intro k v H hv hu α c ha ht hc p hp hb B hB δ hd
  obtain ⟨ε,hε,he,C,hC,N,hN⟩ := h k v hv H hu α ha ht c hc p hp
    (Filter.Eventually.of_forall fun n => (degrees _ c (p n) hc (hp n).1).mp (hb n)) B hB δ hd
  have extend (l : ℕ) : ∃ η A : ℝ, 0 < η ∧ η ≤ ε ∧ C ≤ A ∧ ∀ n, n < l →
      ∀ m : ℕ, A*p n*v n ≤ (m:ℝ) → estimate (H n) (B n) α δ η m := by
    induction l with
    | zero => exact ⟨ε,C,hε,le_rfl,le_rfl,fun n hn => (Nat.not_lt_zero n hn).elim⟩
    | succ l ih =>
      obtain ⟨η,A,hη,hle,hA,hL⟩ := ih
      obtain ⟨θ,hθ,hle',D,_,hh⟩ :=
        fixedIndex h k (p l) (hp l) (hv l) (H l) (B l) α δ ha ht hd
      refine ⟨min η θ,max A D,lt_min hη hθ,(min_le_left _ _).trans hle,
        hA.trans (le_max_left _ _),?_⟩
      intro n hn m hm
      have hpn := (hp n).1
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt|rfl
      · have hs : A*p n*v n ≤ (m:ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hpn) (Nat.cast_nonneg _)) hm
        exact weaker (hL n hlt m hs) (hle.trans he.le) (min_le_left _ _)
      · have hs : D*p n*v n ≤ (m:ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hpn) (Nat.cast_nonneg _)) hm
        exact weaker (hh m hs) hle'.le (min_le_right _ _)
  obtain ⟨η,A,hη,hle,hA,hL⟩ := extend N
  refine ⟨η,A,hη,hC.trans_le hA,?_⟩
  intro n m hm
  rcases lt_or_ge n N with hn|hn
  · exact hL n hn m hm
  · have hs : C*p n*v n ≤ (m:ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hA (hp n).1) (Nat.cast_nonneg _)) hm
    exact weaker (hN n hn m hs) he.le hle

theorem solution : Audit.A6049.claim_46 ↔ Audit.A4253s46.claim_1 :=
  read_all.trans ⟨tailFromAll,allFromTail⟩

end Sub.S11122
