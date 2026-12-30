import Audit.A11176
import Audit.A11176s1
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Lattice.Fold

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11196

open Audit.A11176 Audit.A11176s1
open Finset
variable {k : ℕ} {m s x : ℝ}

theorem cap164 (hk : 2 < k) (m s : ℝ) :
    qLevel m (width2 k s) (k-1) = m+s := by
  have a : (1:ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have b : 0 < (k:ℝ)-1 := sub_pos.mpr a
  rw [qLevel,width2, Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,mul_div_cancel₀ _ b.ne']

theorem grid164 (hk : 2 < k) (hm : m ≤ x) (hs : x ≤ m+s) :
    let c := qGrid (k-1) m (width2 k s) x
    (x = m+s ∧ c.hi = x) ∨
    (¬ (x = m+s ∨ s = 0) ∧ c.lo = left2 k m s x ∧
      c.hi = left2 k m s x + width2 k s ∧ 0 < width2 k s) := by
  let w := width2 k s
  let t := Classical.epsilon (qContains (k-1) m w x)
  have k1 : 1 ≤ k := by omega
  have wp : 0 ≤ w := by
    have s0 : 0 ≤ s := by linarith
    have a : (1:ℝ) ≤ k := by exact_mod_cast k1
    exact div_nonneg s0 (sub_nonneg.mpr a)
  have cap : qLevel m w (k-1) = m+s := cap164 hk m s
  have inc : Monotone (qLevel m w) := by
    intro a b h
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h : (a:ℝ) ≤ b) wp) _
  have ht : qContains (k-1) m w x t := by
    apply Classical.epsilon_spec
    by_cases e : x = m+s
    · have h2 : k - 2 + 1 = k - 1 := by omega
      exact ⟨k-2,by omega,(inc (by omega : k-2 ≤ k-1)).trans (cap.trans e.symm).le,
        by rw [h2,cap,e],Or.inr h2⟩
    have pos : 0 < w := by
      have k0 : (1:ℝ) < k := by exact_mod_cast (by omega : 1 < k)
      exact div_pos (by linarith [hs.lt_of_ne e]) (sub_pos.mpr k0)
    let r := ⌊(x-m)/w⌋₊
    have l : qLevel m w r ≤ x := by
      have := (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hm) wp))
      unfold qLevel r
      linarith
    have u : x < qLevel m w (r+1) := by
      have := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one ((x-m)/w))
      rw [qLevel,Nat.cast_add,Nat.cast_one]
      unfold r
      linarith
    refine ⟨r,?_,l,u.le,Or.inl u⟩
    by_contra! h
    linarith [inc h,hs.lt_of_ne e]
  change (x = m+s ∧ qLevel m w (t+1) = x) ∨ _
  by_cases e : x = m+s
  · exact Or.inl ⟨e,le_antisymm ((inc (by have := ht.1; omega : t+1 ≤ k-1)).trans
      (cap.trans e.symm).le) ht.2.2.1⟩
  have s0 : 0 < s := by linarith [hs.lt_of_ne e]
  have k0 : (1:ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have pos : 0 < w := div_pos s0 (sub_pos.mpr k0)
  have nh : ¬ (x = m+s ∨ s = 0) := not_or.mpr ⟨e,s0.ne'⟩
  have u : x < qLevel m w (t+1) := by
    rcases ht.2.2.2 with u|u
    · exact u
    · rw [u,cap];exact hs.lt_of_ne e
  have l := ht.2.1
  rw [qLevel,Nat.cast_add,Nat.cast_one] at u
  rw [qLevel] at l
  have fl : ⌊(x-m)/w⌋₊ = t := (Nat.floor_eq_iff (div_nonneg (sub_nonneg.mpr hm) wp)).mpr
    ⟨(le_div_iff₀ pos).mpr (by linarith), (div_lt_iff₀ pos).mpr (by linarith)⟩
  have a : left2 k m s x = m + (t:ℝ)*w := by
    rw [left2,ite_eq_right nh]
    change m + (⌊(x-m)/w⌋₊ : ℝ)*w = _
    rw [fl]
  refine Or.inr ⟨nh,a.symm,?_,pos⟩
  change qLevel m w (t+1) = _ + w
  rw [a,qLevel,Nat.cast_add,Nat.cast_one]
  ring

theorem local164 (hk : 2 < k) (hm : m ≤ x) (hs : x ≤ m+s) (f : ℝ → ℝ) :
    let c := qGrid (k-1) m (width2 k s) x
    (∑ b : Bool, coin2 (qProb c) b * f (qOut c b)) =
    ∑ b : Bool, coin2 (up2 k m s x) b * f (out2 k m s x b) := by
  let c := qGrid (k-1) m (width2 k s) x
  have ce : c.x = x := rfl
  change (∑ b : Bool, coin2 (qProb c) b * f (qOut c b)) = _
  have g : (x = m+s ∧ c.hi = x) ∨
      (¬ (x = m+s ∨ s = 0) ∧ c.lo = left2 k m s x ∧
        c.hi = left2 k m s x + width2 k s ∧ 0 < width2 k s) := grid164 hk hm hs
  rcases g with ⟨h,e⟩ | ⟨h,l,t,pos⟩
  · have hb : x = m+s ∨ s = 0 := Or.inl h
    by_cases hl : c.lo = x
    · simp [out2,up2,hb,coin2,qOut,e,hl]
      ring
    · have one : qProb c = 1 := by
        rw [qProb,e,ce,ite_eq_right hl,div_self (sub_ne_zero.mpr (Ne.symm hl))]
      simp [out2,up2,hb,coin2,qOut,e,one]
  · have hne : c.lo ≠ c.hi := by linarith
    have ep : qProb c = up2 k m s x := by
      rw [qProb,ite_eq_right hne,ce,l,t,add_sub_cancel_left,up2,ite_eq_right h]
    simp only [ep,qOut,t,l,out2,ite_eq_right h]



theorem law164 (hk : 2 < k) (hm : m ≤ x) (hs : x ≤ m+s) :
    up2 k m s x ∈ Set.Icc 0 1 ∧
    (∑ b : Bool, coin2 (up2 k m s x) b * (out2 k m s x b-x)) = 0 ∧
    (∑ b : Bool, coin2 (up2 k m s x) b * (out2 k m s x b-x)^2) ≤ (width2 k s)^2 / 4 := by
  by_cases h : x = m+s ∨ s = 0
  · simp [up2,out2,h]
    positivity
  have sp : 0 < s := by linarith [hs.lt_of_ne (not_or.mp h).1]
  have kp : 0 < (k:ℝ)-1 := by
    have : (2:ℝ) < k := by exact_mod_cast hk
    linarith
  have wp : 0 < width2 k s := div_pos sp kp
  have l := (le_div_iff₀ wp).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hm) wp.le))
  have u := (div_lt_iff₀ wp).mp (Nat.lt_floor_add_one ((x-m)/width2 k s))
  have gl : left2 k m s x ≤ x := by rw [left2,ite_eq_right h];linarith
  have gu : x < left2 k m s x + width2 k s := by rw [left2,ite_eq_right h];linarith
  simp only [up2,out2,h,ite_false,Fintype.sum_bool,coin2,Bool.false_eq_true,ite_true]
  refine ⟨⟨div_nonneg (sub_nonneg.mpr gl) wp.le,(div_le_one wp).mpr (by linarith)⟩,?_,?_⟩
  · field_simp
    ring
  · have ie : (x - left2 k m s x) / width2 k s * (left2 k m s x + width2 k s - x)^2 +
        (1 - (x - left2 k m s x) / width2 k s) * (left2 k m s x - x)^2 =
        (x-left2 k m s x) * (left2 k m s x + width2 k s - x) := by field_simp; ring
    rw [ie]
    nlinarith [sq_nonneg (2*(x-left2 k m s x)-width2 k s)]



variable {I : Type} [Fintype I] [DecidableEq I]

theorem oneSite164 (p : I → ℝ) (g : I → Bool → ℝ) (i : I) :
    (∑ b : I → Bool, (∏ a, coin2 (p a) (b a)) * g i (b i)) =
      ∑ c : Bool, coin2 (p i) c * g i c := by
  let h := fun a c => coin2 (p a) c * if a = i then g a c else 1
  calc
    _ = ∑ b : I → Bool, ∏ a, h a (b a) := by
      apply sum_congr rfl
      intro b _
      simp only [h,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]
    _ = ∏ a, ∑ c, h a c := (Fintype.prod_sum h).symm
    _ = _ := by
      rw [prod_eq_single_of_mem i (mem_univ i)]
      · simp [h]
      · intro a _ ha
        simp [h,ha,coin2]

theorem cross164 (p : I → ℝ) (g : I → Bool → ℝ)
    (h0 : ∀ i, ∑ c : Bool, coin2 (p i) c * g i c = 0) {i j : I} (ne : i ≠ j) :
    (∑ b : I → Bool, (∏ a, coin2 (p a) (b a)) * (g i (b i) * g j (b j))) = 0 := by
  let h := fun a c => coin2 (p a) c *
    ((if a = i then g a c else 1) * (if a = j then g a c else 1))
  calc
    _ = ∑ b : I → Bool, ∏ a, h a (b a) := by
      apply sum_congr rfl
      intro b _
      simp only [h,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]
    _ = ∏ a, ∑ c, h a c := (Fintype.prod_sum h).symm
    _ = _ := by
      apply Finset.prod_eq_zero (mem_univ i)
      simpa [h,ne] using h0 i



theorem square164 (p : I → ℝ) (g : I → Bool → ℝ)
    (h0 : ∀ i, ∑ c : Bool, coin2 (p i) c * g i c = 0) :
    (∑ b : I → Bool, (∏ a, coin2 (p a) (b a)) * (∑ i, g i (b i))^2) =
      ∑ i, ∑ c : Bool, coin2 (p i) c * (g i c)^2 := by
  simp_rw [sq,sum_mul_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_comm,sum_eq_single_of_mem i (mem_univ _)]
  · exact oneSite164 p (fun a c => g a c * g a c) i
  · intro j _ h
    exact cross164 p g h0 h.symm


variable {n d : ℕ}

theorem extrema164 (hd : 0 < d) (v : Fin d → ℝ) :
    IsLeast (Set.range v) (qMin hd v) ∧ IsGreatest (Set.range v) (qMax hd v) := by
  have h : (univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩,mem_univ _⟩
  obtain ⟨a,_,ha⟩ := exists_mem_eq_inf' h v
  obtain ⟨b,_,hb⟩ := exists_mem_eq_sup' h v
  refine ⟨⟨⟨a,ha.symm⟩,?_⟩,⟨⟨b,hb.symm⟩,?_⟩⟩
  · rintro _ ⟨j,rfl⟩
    exact inf'_le v (mem_univ j)
  · rintro _ ⟨j,rfl⟩
    exact le_sup' v (mem_univ j)

theorem slice164 (p : Fin n × Fin d → ℝ) (g : Fin n × Fin d → Bool → ℝ)
    (h0 : ∀ i, ∑ c : Bool, coin2 (p i) c * g i c = 0) (j : Fin d) :
    (∑ b : Fin n × Fin d → Bool, (∏ a, coin2 (p a) (b a)) * (∑ i, g (i,j) (b (i,j)))^2) =
      ∑ i, ∑ c : Bool, coin2 (p (i,j)) c * (g (i,j) c)^2 := by
  simp_rw [sq,sum_mul_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_comm,sum_eq_single_of_mem i (mem_univ _)]
  · exact oneSite164 p (fun a c => g a c * g a c) (i,j)
  · intro u _ h
    exact cross164 p g h0 (i := (i,j)) (j := (u,j)) (fun e => h (congrArg Prod.fst e.symm))


theorem mse164 (hd : 0 < d) (hk : 2 < k) (X : Fin n → Fin d → ℝ) (s : Fin n → ℝ)
    (bounds : ∀ i, qMax hd (X i) - qMin hd (X i) ≤ s i) :
    qMSE X (qCells hd k X s) = mse2 k X (fun i => qMin hd (X i)) s := by
  let c := qCells hd k X s
  let m := fun i => qMin hd (X i)
  let p := fun u => qProb (c u)
  let err := fun (u : Fin n × Fin d) (b : Bool) => qOut (c u) b - X u.1 u.2
  let pr := fun j i => up2 k (m i) (s i) (X i j)
  let er := fun j i b => out2 k (m i) (s i) (X i j) b - X i j
  have low (i) (j) : m i ≤ X i j := (extrema164 hd (X i)).1.2 ⟨j,rfl⟩
  have high (i) (j) : X i j ≤ m i + s i := by
    have e : X i j ≤ qMax hd (X i) := (extrema164 hd (X i)).2.2 ⟨j,rfl⟩
    unfold m
    linarith [bounds i]
  have mean (j i) : ∑ b : Bool, coin2 (pr j i) b * er j i b = 0 :=
    (law164 hk (low i j) (high i j)).2.1
  have cent : ∀ u, ∑ b : Bool, coin2 (p u) b * err u b = 0 := by
    rintro ⟨i,j⟩
    exact (local164 hk (low i j) (high i j) (fun y => y - X i j)).trans (mean j i)
  unfold qMSE qE mse2
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  unfold qEstimate qMean
  simp_rw [← sub_div,← sum_sub_distrib,div_pow,← mul_div_assoc,← Finset.sum_div]
  change (∑ b : Fin n × Fin d → Bool, (∏ a, coin2 (p a) (b a)) *
      (∑ i, err (i,j) (b (i,j)))^2) / (n:ℝ)^2 =
    (∑ b : Fin n → Bool, (∏ a, coin2 (pr j a) (b a)) *
      (∑ i, er j i (b i))^2) / (n:ℝ)^2
  rw [slice164 p err cent j,square164 (pr j) (er j) (mean j)]
  congr 1
  refine sum_congr rfl (fun i _ => ?_)
  exact local164 hk (low i j) (high i j) (fun y => (y-X i j)^2)


theorem solution : Audit.A11176.claim_1 ↔ Audit.A11176s1.claim_1 := by
  constructor
  · intro H n d k hn hd hk X m M s h
    have em : m = fun i => qMin hd (X i) :=
      funext (fun i => (h i).1.unique (extrema164 hd (X i)).1)
    have eM : M = fun i => qMax hd (X i) :=
      funext (fun i => (h i).2.1.unique (extrema164 hd (X i)).2)
    subst m
    subst M
    have b := H n d k hn hd hk X s (fun i => (h i).2.2)
    rw [mse164 hd hk X s (fun i => (h i).2.2.1),mul_assoc] at b
    exact b
  · intro H n d k hn hd hk X s h
    rw [mse164 hd hk X s (fun i => (h i).1),mul_assoc]
    exact H n d k hn hd hk X (fun i => qMin hd (X i)) (fun i => qMax hd (X i)) s
      (fun i => ⟨(extrema164 hd (X i)).1,(extrema164 hd (X i)).2,h i⟩)

end Sub.S11196
