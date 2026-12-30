import Audit.A11121
import Audit.A11121s2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11282

open Audit.A11121 Audit.A11121s2

open Finset
open scoped Classical
variable {X : Type} [Fintype X] {m n : ℕ} {H : Finset (Finset X)} {p : ℝ}

noncomputable def layer (X : Type) [Fintype X] (m : ℕ) :=
  (univ : Finset X).powersetCard m

lemma lay (W : Finset X) : W ∈ layer X m ↔ W.card = m := by simp [layer]

lemma inside (A : Finset X) (m : ℕ) :
    (layer X m).filter (fun B => B ⊆ A) = A.powersetCard m := by
  ext B
  simp only [mem_filter,lay,mem_powersetCard,and_comm]

lemma above (A : Finset X) (hn : n ≤ Fintype.card X) :
    ((layer X n).filter (fun B => A ⊆ B)).card =
    (Fintype.card X - A.card).choose (Fintype.card X-n) := by
  have he : ((layer X n).filter (fun B => A ⊆ B)).card =
      ((univ \ A).powersetCard (Fintype.card X-n)).card := by
    · refine Finset.card_bij' (fun B _ => Bᶜ) (fun C _ => Cᶜ) ?_ ?_ ?_ ?_
      · intro B hB
        obtain ⟨hb,ha⟩ := mem_filter.mp hB
        rw [mem_powersetCard,card_compl,(lay _).mp hb]
        exact ⟨compl_le_compl ha,rfl⟩
      · intro C hC
        obtain ⟨hc,he⟩ := mem_powersetCard.mp hC
        have ht : C ⊆ Aᶜ := hc
        exact mem_filter.mpr ⟨(lay _).mpr (by rw [card_compl,he];omega),le_compl_comm.mp ht⟩
      · intro B _;rw [compl_compl]
      · intro C _;rw [compl_compl]
  rw [he,card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ]

noncomputable def win (H : Finset (Finset X)) (m : ℕ) :=
  (layer X m).filter fun W => ∃ A ∈ H, A ⊆ W

lemma twoCounts (H : Finset (Finset X)) (m : ℕ) (hn : n ≤ Fintype.card X) :
    (win H m).card * (Fintype.card X-m).choose (Fintype.card X-n) ≤
      (win H n).card * n.choose m := by
  let Q (A B : Finset X) := if A ⊆ B then 1 else (0:ℕ)
  calc
    _ = ∑ A ∈ win H m, ∑ B ∈ win H n, Q A B := by
      rw [←smul_eq_mul,←sum_const]
      refine sum_congr rfl (fun A hA => ?_)
      obtain ⟨ha,S,hs,he⟩ := mem_filter.mp hA
      have hall : (win H n).filter (fun B => A ⊆ B) =
          (layer X n).filter (fun B => A ⊆ B) := by
        ext B
        simp only [win,mem_filter]
        exact ⟨fun ⟨⟨h,_⟩,h'⟩ => ⟨h,h'⟩,
          fun ⟨h,h'⟩ => ⟨⟨h,S,hs,he.trans h'⟩,h'⟩⟩
      have h := above A hn
      rw [(lay _).mp ha] at h
      unfold Q
      rw [←Finset.card_filter,hall,h]
    _ = ∑ B ∈ win H n, ∑ A ∈ win H m, Q A B := sum_comm
    _ ≤ _ := by
      rw [←smul_eq_mul,←sum_const]
      refine sum_le_sum (fun B hB => ?_)
      unfold Q
      rw [←Finset.card_filter]
      have he := (lay _).mp (mem_filter.mp hB).1
      have hs : (win H m).filter (fun A => A ⊆ B) ⊆ (layer X m).filter (fun A => A ⊆ B) :=
        fun A h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
      have h := card_le_card hs
      rwa [inside,card_powersetCard,he] at h

lemma chanceMono (H : Finset (Finset X)) (hm : m ≤ n) (hn : n ≤ Fintype.card X) :
    chance14 H m ≤ chance14 H n := by
  let N := Fintype.card X
  have h := twoCounts H m hn
  have hs := Nat.choose_symm (show n-m ≤ N-m by unfold N;omega)
  rw [show N - m - (n-m) = N-n by unfold N; omega] at hs
  rw [hs] at h
  have he := Nat.choose_mul (n:=N) hm
  change ((win H m).card:ℝ)/(layer X m).card ≤ ((win H n).card:ℝ)/(layer X n).card
  have h1 : (layer X m).card = N.choose m := by simp [layer,N]
  have h2 : (layer X n).card = N.choose n := by simp [layer,N]
  rw [h1,h2,div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (hm.trans hn)) (by exact_mod_cast Nat.choose_pos hn)]
  norm_cast
  apply le_of_mul_le_mul_right _ (Nat.choose_pos hm)
  calc
    _ = ((win H m).card * (N-m).choose (n-m)) * N.choose m := by
      rw [mul_assoc,he]; ring
    _ ≤ ((win H n).card * n.choose m) * N.choose m := Nat.mul_le_mul_right _ h
    _ = _ := by ring

lemma largeEnough (H : Finset (Finset X)) (h : ¬lowCost14 H p) (he : ∅ ∉ H) :
    1/2 < p * Fintype.card X := by
  let G := (univ : Finset X).image (fun x => ({x} : Finset X))
  by_contra! hs
  apply h
  refine ⟨G,?_,?_⟩
  · intro A hA
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr (show A ≠ ∅ from fun e => he (e ▸ hA))
    exact ⟨{a},mem_image.mpr ⟨a,mem_univ _,rfl⟩,singleton_subset_iff.mpr ha⟩
  unfold G
  rw [Finset.sum_image (fun x _ y _ e => by simpa using e)]
  simpa [nsmul_eq_mul,mul_comm] using hs

lemma emptyWin (he : ∅ ∈ H) (hm : m ≤ Fintype.card X) : chance14 H m = 1 := by
  have hn : (0:ℝ) < (layer X m).card := by
    exact_mod_cast Finset.card_pos.mpr (powersetCard_nonempty.mpr (by simpa using hm))
  have hh : win H m = layer X m := filter_true_of_mem fun _ _ => ⟨∅,he,empty_subset _⟩
  change ((win H m).card:ℝ) / (layer X m).card = _
  rw [hh,div_self hn.ne']

lemma fullHit (hH : H.Nonempty) : chance14 H (Fintype.card X) = 1 := by
  have h : layer X (Fintype.card X) = {univ} := by
    simpa only [card_univ,layer] using powersetCard_self (univ : Finset X)
  obtain ⟨A,hA⟩ := hH
  have hm : ∃ S ∈ H, S ⊆ (univ : Finset X) := ⟨A,hA,subset_univ A⟩
  change ((win H (Fintype.card X)).card:ℝ) / (layer X (Fintype.card X)).card = _
  unfold win
  rw [h]
  have hw : ({univ} : Finset (Finset X)).filter (fun W => ∃ A ∈ H, A ⊆ W) = {univ} := by
    refine filter_true_of_mem (fun B hB => ?_)
    rwa [mem_singleton.mp hB]
  rw [hw]
  simp

lemma slack {ℓ L : ℝ} (hℓ : 2 ≤ ℓ) (hL : 1 ≤ L) (hp : 0 ≤ p)
    (hc : ¬lowCost14 H p) (he : ∅ ∉ H) :
    1/2 < L*p*Real.logb 2 ℓ*Fintype.card X := by
  have hlog : 1 ≤ Real.logb 2 ℓ := by
    rw [←Real.logb_self_eq_one (b:=(2:ℝ)) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hℓ
  have h : 1 ≤ L*Real.logb 2 ℓ := one_le_mul_of_one_le_of_one_le hL hlog
  calc
    _ < p*Fintype.card X := largeEnough H hc he
    _ ≤ (p*Fintype.card X) * (L*Real.logb 2 ℓ) := le_mul_of_one_le_right (by positivity) h
    _ = _ := by ring

lemma ceilMargin {x y u : ℝ}
    (hu : x+1 ≤ u) (hm : |(m:ℝ)-u| < 1) (hle : y ≤ x) : ⌈y⌉₊ ≤ m := by
  apply Nat.ceil_le.mpr
  linarith [(abs_lt.mp hm).1]

lemma counts {ε : ℝ} (hm : m ≤ Fintype.card X) :
    1-ε ≤ chance14 H m ↔
      (1-ε) * ((layer X m).card:ℝ) ≤ (((layer X m).filter (kkHit H)).card:ℝ) := by
  have hn : (0:ℝ) < (layer X m).card := by
    exact_mod_cast Finset.card_pos.mpr (powersetCard_nonempty.mpr (by simpa using hm))
  change 1-ε ≤ ((win H m).card:ℝ) / (layer X m).card ↔ _
  have eq : win H m = (layer X m).filter (kkHit H) := by
    ext W
    simp [win,kkHit]
  rw [eq,le_div_iff₀ hn]

lemma forward (h : Audit.A11121.claim_2) : Audit.A11121s2.claim_1 := by
  obtain ⟨L,hL,H⟩ := h
  let B := max L 1
  have hb : 1 ≤ B := le_max_right _ _
  have hb' : L ≤ B := le_max_left _ _
  refine ⟨3*B, by linarith,?_⟩
  intro ε hε
  obtain ⟨l₀,g⟩ := H ε hε
  refine ⟨max l₀ 2,le_max_right _ _,?_⟩
  intro ℓ hℓ X inst G p hG hcard hp hc m hm hd
  by_cases he : ∅ ∈ G
  · rw [emptyWin he hm];linarith
  obtain ⟨h1,h2⟩ := max_le_iff.mp hℓ
  have hnc : ¬ cheap G p := fun e => hc e.2
  let n := sampleSize (Fintype.card X) (L*p*Real.logb 2 ℓ)
  have hn : n ≤ Fintype.card X := min_le_left _ _
  have hhit : 1-ε ≤ chance14 G n :=
    (counts hn).mpr (g ℓ h2 h1 X G p hG hcard hp hnc)
  refine hhit.trans (chanceMono G ?_ hm)
  apply le_trans (min_le_right _ _)
  have hw := slack h2 hb hp.1 hc he
  refine ceilMargin (x:=B*p*Real.logb 2 ℓ*Fintype.card X) ?_ hd ?_
  · linarith
  · have ha := Real.logb_nonneg (show (1:ℝ) < 2 by norm_num) (show 1 ≤ ℓ by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb' hp.1) ha) (by positivity)

lemma backward (h : Audit.A11121s2.claim_1) : Audit.A11121.claim_2 := by
  obtain ⟨L,hL,H⟩ := h
  refine ⟨L,hL,?_⟩
  intro ε hε
  obtain ⟨M,hM,g⟩ := H ε hε
  refine ⟨M,?_⟩
  intro ℓ hℓ hMℓ X inst dec G p hG hcard hp hc
  let x := L*p*Real.logb 2 ℓ*Fintype.card X
  let n := sampleSize (Fintype.card X) (L*p*Real.logb 2 ℓ)
  have hn : n ≤ Fintype.card X := min_le_left _ _
  refine (counts (H:=G) (ε:=ε) hn).mp ?_
  by_cases hle : Fintype.card X ≤ ⌈x⌉₊
  · rw [show n = Fintype.card X from min_eq_left hle,fullHit hG]
    linarith
  have hnc : ¬ lowCost14 G p := fun e => hc ⟨hp,e⟩
  apply g ℓ hMℓ X G p hG hcard hp hnc n hn
  rw [show n = ⌈x⌉₊ from min_eq_right (le_of_not_ge hle)]
  have ha := Real.logb_nonneg (show (1:ℝ) < 2 by norm_num) (show 1 ≤ ℓ by linarith)
  have hx : 0 ≤ x := by have := hp.1;unfold x;positivity
  change |(⌈x⌉₊:ℝ) - x| < 1
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.le_ceil x))]
  linarith [Nat.ceil_lt_add_one hx]

theorem solution : Audit.A11121.claim_2 ↔ Audit.A11121s2.claim_1 :=
  ⟨forward,backward⟩

end Sub.S11282
