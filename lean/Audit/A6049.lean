import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.CardEmbedding

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6049

abbrev BMSGraph (n : ℕ) := Multiset (Finset (Fin n))

def bmsUniform {n : ℕ} (k : ℕ) (H : BMSGraph n) : Prop :=
  ∀ e ∈ H, e.card = k

def bmsIndependent {n : ℕ} (H : BMSGraph n) (I : Finset (Fin n)) : Prop :=
  ∀ e ∈ H, ¬ e ⊆ I

noncomputable def bmsInduced {n : ℕ} (H : BMSGraph n) (I : Finset (Fin n)) : BMSGraph n := by
  classical
  exact H.filter (fun e => e ⊆ I)

noncomputable def bmsMaximumDegree {n : ℕ} (H : BMSGraph n) (l : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n)).powersetCard l).sup
    (fun I => (H.filter (fun e => I ⊆ e)).card)

def bmsCodegreeBound {n : ℕ} (k : ℕ) (H : BMSGraph n) (c p : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → l ≤ k → (bmsMaximumDegree H l : ℝ) ≤ c*p^(l-1)*((H.card : ℝ)/n)

private def bmsMainConclusion (k : ℕ) (c ε C : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ H : BMSGraph n, bmsUniform k H →
      ∀ F : Set (Finset (Fin n)), (∀ ⦃A B⦄, A ∈ F → A ⊆ B → B ∈ F) →
        (∀ A ∈ F, ε*n ≤ (A.card : ℝ)) →
        (∀ A ∈ F, ε*H.card ≤ ((bmsInduced H A).card : ℝ)) →
        ∀ p : ℝ, 0 < p → p < 1 → bmsCodegreeBound k H c p →
          ∃ S : Finset (Finset (Fin n)), (∀ s ∈ S, (s.card : ℝ) ≤ C*p*n) ∧
            ∃ f : {s // s ∈ S} → {A // A ∉ F},
              ∃ g : {I // bmsIndependent H I} → {s // s ∈ S},
                ∀ I, (g I).val ⊆ I.val ∧ I.val \ (g I).val ⊆ (f (g I)).val

def claim_18 : Prop :=
  ∀ k : ℕ, ∀ c ε : ℝ, 0 < c → 0 < ε → ∃ C : ℝ, 0 < C ∧ bmsMainConclusion k c ε C

def claim_19 : Prop :=
  ∀ k : ℕ, ∀ c : ℝ, 0 < c → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, 0 < C ∧ C ≤ A*ε^(-B) ∧ bmsMainConclusion k c ε C

def claim_20 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧
    ∀ n : ℕ, 0 < n → ∀ H : BMSGraph n, bmsUniform k H →
      ∀ p : ℝ, 0 < p → p < 1 → bmsCodegreeBound k H c p →
        ∃ S : Finset (Finset (Fin n)), (∀ s ∈ S, (s.card : ℝ) ≤ ((k:ℝ)-1)*p*n) ∧
          ∃ f : {s // s ∈ S} → Finset (Fin n),
            ∃ g : {I // bmsIndependent H I} → {s // s ∈ S},
              (∀ I, (g I).val ⊆ I.val ∧ I.val ⊆ f (g I) ∪ (g I).val ∧
                ((f (g I)).card : ℝ) ≤ (1-δ)*n) ∧
              (∀ I I', (g I).val ⊆ I'.val → (g I').val ⊆ I.val → g I = g I')

private theorem bmsZeroCodegree (n k : ℕ) (c p : ℝ) :
    bmsCodegreeBound k (0 : BMSGraph n) c p := by
  intro l _ _
  simp [bmsMaximumDegree]

private theorem bmsZeroIndependent (n : ℕ) (I : Finset (Fin n)) :
    bmsIndependent (0 : BMSGraph n) I := by
  simp [bmsIndependent]

private theorem bmsSmallSet {n : ℕ} (A : Finset (Fin n)) (h : (A.card : ℝ) < 1) : A = ∅ := by
  apply Finset.card_eq_zero.mp
  have hc : A.card < 1 := by exact_mod_cast h
  omega

private theorem bmsMainCounterexample (C : ℝ) (hC : 0 < C) : ¬ bmsMainConclusion 2 1 1 C := by
  classical
  intro h
  let p : ℝ := 1/(2*(C+1))
  have hp : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < 2*(C+1))).mpr
    linarith
  have hpC : C*p < 1 := by
    change C*(1/(2*(C+1))) < 1
    rw [mul_one_div]
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < 2*(C+1))).mpr
    linarith
  let F : Set (Finset (Fin 1)) := {A | A = Finset.univ}
  have hup : ∀ ⦃A B⦄, A ∈ F → A ⊆ B → B ∈ F := by
    intro A B hA hB
    change A = Finset.univ at hA
    exact Finset.eq_univ_of_forall (fun v => hB (hA.symm ▸ Finset.mem_univ v))
  have hsize : ∀ A ∈ F, (1:ℝ)*(1:ℕ) ≤ A.card := by
    rintro A (rfl : A = Finset.univ)
    simp
  obtain ⟨S,hS,f,g,hcover⟩ := h 1 (by decide) 0 (by simp [bmsUniform]) F hup hsize
    (by simp [bmsInduced]) p hp hp1 (bmsZeroCodegree 1 2 1 p)
  let I : {I // bmsIndependent (0 : BMSGraph 1) I} := ⟨Finset.univ,bmsZeroIndependent 1 _⟩
  have hg : (g I).val = ∅ := bmsSmallSet _ ((by simpa using hS (g I).val (g I).property :
    ((g I).val.card : ℝ) ≤ C*p).trans_lt hpC)
  apply (f (g I)).property
  change (f (g I)).val = Finset.univ
  apply Finset.eq_univ_of_forall
  intro v
  apply (hcover I).2
  rw [hg, Finset.sdiff_empty]
  exact Finset.mem_univ v

theorem refute_claim_18 : ¬ claim_18 := by
  intro h
  obtain ⟨C,hC,h⟩ := h 2 1 1 (by norm_num) (by norm_num)
  exact bmsMainCounterexample C hC h

theorem refute_claim_19 : ¬ claim_19 := by
  intro h
  obtain ⟨A,B,_,_,h⟩ := h 2 1 (by norm_num)
  obtain ⟨C,hC,_,h⟩ := h 1 (by norm_num) (by norm_num)
  exact bmsMainCounterexample C hC h

theorem refute_claim_20 : ¬ claim_20 := by
  classical
  intro h
  obtain ⟨δ,hδ,h⟩ := h 2 (by decide) 1 (by norm_num)
  obtain ⟨S,hS,f,g,hcover,_⟩ := h 1 (by decide) 0 (by simp [bmsUniform])
    (1/2) (by norm_num) (by norm_num) (bmsZeroCodegree 1 2 1 (1/2))
  let I : {I // bmsIndependent (0 : BMSGraph 1) I} := ⟨Finset.univ,bmsZeroIndependent 1 _⟩
  have hb := hS (g I).val (g I).property
  norm_num at hb
  have hg : (g I).val = ∅ := bmsSmallSet _ (hb.trans_lt (by norm_num))
  have hf : f (g I) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    have hv := (hcover I).2.1 (show v ∈ I.val from Finset.mem_univ v)
    rwa [hg, Finset.union_empty] at hv
  have hc := (hcover I).2.2
  rw [hf] at hc
  simp at hc
  linarith

def claim_31 : Prop :=
  ∀ a b : ℕ, b ≤ a → (a.choose b : ℝ) ≤ (Real.exp 1*a/b)^b

set_option maxHeartbeats 600000 in
theorem prove_claim_31 : claim_31 := by
  intro a b _
  rcases eq_or_ne b 0 with rfl | h
  · simp
  have hb : 0 < b := Nat.pos_of_ne_zero h
  have hb' : 0 < (b:ℝ) := by positivity
  calc
    (a.choose b : ℝ) ≤ (a:ℝ)^b/b.factorial := Nat.choose_le_pow_div b a
    _ = ((a:ℝ)/b)^b * ((b:ℝ)^b/b.factorial) := by rw [div_pow]; field_simp
    _ ≤ ((a:ℝ)/b)^b * Real.exp b := by
      exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (b:ℝ) (Nat.cast_nonneg b) b) (by positivity)
    _ = _ := by
      have h : Real.exp (b : ℝ) = (Real.exp 1)^b := by simpa using Real.exp_nat_mul 1 b
      rw [h, ← mul_pow]
      congr 1
      ring

private lemma bmsChooseRatio {a b c : ℕ} (R : ℝ) (hc : c ≤ b) (hab : b ≤ a)
    (hR : 0 ≤ R) (h : ∀ i < c, (b:ℝ)-i ≤ R*((a:ℝ)-i)) :
    (b.descFactorial c : ℝ) ≤ R^c*(a.descFactorial c : ℝ) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hcb : c ≤ b := by omega
    have hca : c ≤ a := hcb.trans hab
    have he := h c (Nat.lt_succ_self c)
    have hr := ih hcb (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self c)))
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hcb, Nat.cast_sub hca, pow_succ]
    calc
      _ ≤ (R*((a:ℝ)-c))*(R^c*(a.descFactorial c:ℝ)) :=
        mul_le_mul he hr (Nat.cast_nonneg _) (mul_nonneg hR (sub_nonneg.mpr (by exact_mod_cast hca)))
      _ = _ := by ring

private lemma bmsRatioDivide {a b c : ℕ} {R : ℝ}
    (h : (b.descFactorial c : ℝ) ≤ R^c * (a.descFactorial c : ℝ)) :
    (b.choose c : ℝ) ≤ R^c*(a.choose c : ℝ) := by
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at h
  apply le_of_mul_le_mul_left _ (show 0 < (c.factorial : ℝ) by positivity)
  nlinarith only [h]

def claim_33 : Prop :=
  ∀ a b c : ℕ, c ≤ b → b ≤ a →
    (b.choose c : ℝ) ≤ ((b:ℝ)/a)^c*(a.choose c : ℝ)

theorem prove_claim_33 : claim_33 := by
  intro a b c hc hab
  rcases eq_or_ne a 0 with rfl | h
  · have hb : b = 0 := by omega
    have hc0 : c = 0 := by omega
    simp [hb,hc0]
  have ha : 0 < a := Nat.pos_of_ne_zero h
  have ha' : (0:ℝ) < a := by positivity
  have hb' : (b:ℝ) ≤ a := by exact_mod_cast hab
  apply bmsRatioDivide
  apply bmsChooseRatio ((b:ℝ)/a) hc hab (by positivity)
  intro i hi
  calc
    (b:ℝ)-i ≤ (b*(a-i))/a := by
      apply (le_div_iff₀ ha').mpr
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr hb')]
    _ = _ := by ring

def claim_32 : Prop :=
  ∀ a b c : ℕ, c ≤ b → b ≤ a → (b < a ∨ c = 0) →
    (a.choose (b-c) : ℝ) ≤ ((b:ℝ)/((a:ℝ)-b))^c*(a.choose b : ℝ)

theorem prove_claim_32 : claim_32 := by
  intro a b c hc _ hdom
  rcases hdom with hab | hzero
  swap
  · simp [hzero]
  let R := (b:ℝ)/((a:ℝ)-b)
  have hp : (0:ℝ) < (a:ℝ)-b := sub_pos.mpr (by exact_mod_cast hab)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  change (a.choose (b-c) : ℝ) ≤ R^c*(a.choose b : ℝ)
  induction c with
  | zero => simp
  | succ c ih =>
    let d := b-c-1
    have he : d+1 = b-c := by omega
    have he' : d = b-(c+1) := by omega
    have hd : d ≤ b := by omega
    have hd' : d ≤ a := hd.trans hab.le
    have hdb : ((d:ℝ)+1) ≤ b := by exact_mod_cast (show d+1 ≤ b by omega)
    have haub : (a:ℝ)-b ≤ (a:ℝ)-d := by have h := (show (d:ℝ) ≤ b by exact_mod_cast hd); linarith
    have h := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_succ_right_eq a d)
    push_cast [Nat.cast_sub hd'] at h
    have hstep : (a.choose d : ℝ) ≤ R*(a.choose (d+1):ℝ) := by
      change (a.choose d : ℝ) ≤ ((b:ℝ)/((a:ℝ)-b))*(a.choose (d+1):ℝ)
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hp).mpr
      calc
        _ ≤ (a.choose d : ℝ)*((a:ℝ)-d) := mul_le_mul_of_nonneg_left haub (by positivity)
        _ = (a.choose (d+1) : ℝ)*((d:ℝ)+1) := h.symm
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hdb (Nat.cast_nonneg (a.choose (d+1)))]
    rw [← he']
    calc
      _ ≤ R*(a.choose (d+1):ℝ) := hstep
      _ ≤ R*(R^c*(a.choose b:ℝ)) := mul_le_mul_of_nonneg_left (he.symm ▸ ih (by omega)) hR
      _ = _ := by rw [pow_succ]; ring

def claim_34 : Prop :=
  ∀ a b c : ℕ, c ≤ b → b ≤ a → (c < b ∨ c = 0) →
    (a.choose c : ℝ) ≤ (((a:ℝ)-c)/((b:ℝ)-c))^c*(b.choose c : ℝ)

theorem prove_claim_34 : claim_34 := by
  intro a b c _ hab hdom
  rcases hdom with hc | hzero
  swap
  · simp [hzero]
  have hbc : 0 < (b:ℝ)-c := sub_pos.mpr (by exact_mod_cast hc)
  have hba : (b:ℝ) ≤ a := by exact_mod_cast hab
  let R := ((a:ℝ)-c)/((b:ℝ)-c)
  have hR : 0 ≤ R := by dsimp [R]; exact div_nonneg (by linarith) hbc.le
  apply bmsRatioDivide
  have aux (j : ℕ) (hj : j ≤ c) : (a.descFactorial j:ℝ) ≤ R^j*(b.descFactorial j:ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hjb : j ≤ b := by omega
      have hja : j ≤ a := hjb.trans hab
      have hjc : (j:ℝ) ≤ c := by exact_mod_cast (show j ≤ c by omega)
      have hs : (a:ℝ)-j ≤ R*((b:ℝ)-j) := by
        dsimp [R]
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hbc).mpr
        nlinarith only [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hjc)]
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hjb, Nat.cast_sub hja, pow_succ]
      calc
        _ ≤ (R*((b:ℝ)-j))*(R^j*(b.descFactorial j:ℝ)) :=
          mul_le_mul hs (ih (by omega)) (by positivity) (mul_nonneg hR (by linarith))
        _ = _ := by ring
  exact aux c le_rfl

private def bmsIncreasing {n : ℕ} (F : Set (Finset (Fin n))) : Prop :=
  ∀ ⦃A B⦄, A ∈ F → A ⊆ B → B ∈ F

private def bmsDense {n : ℕ} (H : BMSGraph n) (F : Set (Finset (Fin n))) (ε : ℝ) : Prop :=
  ∀ A ∈ F, ε*H.card ≤ ((bmsInduced H A).card : ℝ)

private def bmsCanonicalDenseFamily {n : ℕ} (H : BMSGraph n) (ε : ℝ) :
    Set (Finset (Fin n)) := {A | ε*H.card ≤ ((bmsInduced H A).card : ℝ)}

private lemma bmsInduced_mono {n : ℕ} (H : BMSGraph n)
    {A B : Finset (Fin n)} (h : A ⊆ B) : bmsInduced H A ≤ bmsInduced H B := by
  classical
  apply Multiset.monotone_filter_right
  intro e he
  exact he.trans h

def claim_17 : Prop :=
  ∀ n : ℕ, ∀ H : BMSGraph n, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    bmsIncreasing (bmsCanonicalDenseFamily H ε) ∧
      bmsDense H (bmsCanonicalDenseFamily H ε) ε ∧
      ∀ F : Set (Finset (Fin n)), bmsIncreasing F →
        (bmsDense H F ε ↔ F ⊆ bmsCanonicalDenseFamily H ε)

theorem prove_claim_17 : claim_17 := by
  intro n H ε _ _
  refine ⟨?_, fun _ h => h, fun _ _ => Iff.rfl⟩
  intro A B hA hAB
  have hB : ((bmsInduced H A).card : ℝ) ≤ ((bmsInduced H B).card : ℝ) := by
    exact_mod_cast Multiset.card_le_card (bmsInduced_mono H hAB)
  exact hA.trans hB

private def bmsStageDegreeBound (D : ℕ → ℝ) (p : ℝ) : ℕ → ℕ → ℝ
  | 0, l => D l
  | j+1, l => max (2 * bmsStageDegreeBound D p j (l+1)) (p * bmsStageDegreeBound D p j l)

private lemma bmsStageDegreeBoundExpand (D : ℕ → ℝ) (p : ℝ) (j l : ℕ) :
    ∃ s : ℕ, s ≤ j ∧ bmsStageDegreeBound D p j l = 2^s*p^(j-s)*D (l+s) := by
  induction j generalizing l with
  | zero => exact ⟨0,by simp,by simp [bmsStageDegreeBound]⟩
  | succ j ih =>
    rw [bmsStageDegreeBound]
    rcases le_total (2 * bmsStageDegreeBound D p j (l+1)) (p * bmsStageDegreeBound D p j l) with hp | h₂
    · obtain ⟨s,hs,he⟩ := ih l
      refine ⟨s,by omega,?_⟩
      rw [max_eq_right hp, he, show j+1-s = j-s+1 by omega, pow_succ]
      ring
    · obtain ⟨s,hs,he⟩ := ih (l+1)
      refine ⟨s+1,by omega,?_⟩
      rw [max_eq_left h₂, he, show j+1-(s+1)=j-s by omega, show l+1+s=l+(s+1) by omega, pow_succ]
      ring

def claim_26 : Prop :=
  ∀ n k : ℕ, ∀ H : BMSGraph n, ∀ p : ℝ, 0 < p → p < 1 →
    ∀ i l : ℕ, 1 ≤ i → i ≤ k → 1 ≤ l → l ≤ i →
      ∃ s : ℕ, s ≤ k-i ∧
        bmsStageDegreeBound (fun l => bmsMaximumDegree H l) p (k-i) l =
          2^s*p^(k-i-s)*(bmsMaximumDegree H (l+s) : ℝ)

theorem prove_claim_26 : claim_26 := by
  intro n k H p _ _ i l _ _ _ _
  exact bmsStageDegreeBoundExpand _ p (k-i) l

def claim_25 : Prop :=
  ∀ n k : ℕ, 0 < n → ∀ H : BMSGraph n, bmsUniform k H → ∀ c p : ℝ, 0 < c → 0 < p → p < 1 →
    bmsCodegreeBound k H c p → ∀ i : ℕ, 1 ≤ i → i ≤ k →
      bmsStageDegreeBound (fun l => bmsMaximumDegree H l) p (k-i) 1 ≤
        c*2^k*p^(k-i)*((H.card : ℝ)/n)

theorem prove_claim_25 : claim_25 := by
  intro n k _ H _ c p hc hp _ h i hi hik
  obtain ⟨j,hj,he⟩ := bmsStageDegreeBoundExpand (fun l => bmsMaximumDegree H l) p (k-i) 1
  rw [he]
  have hk := h (1+j) (by omega) (by omega)
  rw [show 1+j-1 = j by omega] at hk
  have hpow : (2:ℝ)^j ≤ 2^k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsplit : k-i-j+j = k-i := by omega
  have hpj : p^(k-i-j)*p^j = p^(k-i) := by rw [← pow_add, hsplit]
  calc
    _ ≤ 2^j*p^(k-i-j)*(c*p^j*((H.card:ℝ)/n)) := mul_le_mul_of_nonneg_left hk (by positivity)
    _ = 2^j*(c*p^(k-i)*((H.card:ℝ)/n)) := by
      rw [← hpj]
      ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hpow (show 0 ≤ c*p^(k-i)*((H.card:ℝ)/n) by positivity)]

open scoped BigOperators

private def bmsProbabilities (p : ℕ → ℝ) : Prop := ∀ n, 0 ≤ p n ∧ p n ≤ 1

private def bmsAlphaDense {v : ℕ → ℕ} (H : (n : ℕ) → BMSGraph (v n)) (α : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ U : Finset (Fin (v n)), (α+δ)*v n ≤ (U.card : ℝ) →
      ε*(H n).card ≤ ((bmsInduced (H n) U).card : ℝ)

private def bmsStable {v : ℕ → ℕ} (H : (n : ℕ) → BMSGraph (v n)) (α : ℝ)
    (B : (n : ℕ) → Set (Finset (Fin (v n)))) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ U : Finset (Fin (v n)), (α-ε)*v n ≤ (U.card : ℝ) →
      ε*(H n).card ≤ ((bmsInduced (H n) U).card : ℝ) ∨
        ∃ D ∈ B n, ((U \ D).card : ℝ) ≤ δ*v n

private noncomputable def bmsBernoulli {n : ℕ} (q : ℝ) (E : Finset (Fin n) → Prop) : ℝ := by
  classical
  exact ∑ U ∈ (Finset.univ : Finset (Fin n)).powerset,
    if E U then q^U.card*(1-q)^(n-U.card) else 0

private lemma bmsBernoulli_one {n : ℕ} (E : Finset (Fin n) → Prop)
    (h : ¬ E Finset.univ) : bmsBernoulli 1 E = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro U _
  by_cases hU : U = Finset.univ
  · subst U; simp [h]
  · have hcard : U.card < n := by
      simpa using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ U,hU⟩)
    simp [zero_pow (show n-U.card ≠ 0 by omega)]

private noncomputable def bmsIndependentCount {n : ℕ} (H : BMSGraph n) (m : ℕ)
    (E : Finset (Fin n) → Prop := fun _ => True) : ℕ := by
  classical
  exact (((Finset.univ : Finset (Fin n)).powersetCard m).filter
    (fun I => bmsIndependent H I ∧ E I)).card

private noncomputable def bmsIndependenceNumber {n : ℕ} (H : BMSGraph n)
    (U : Finset (Fin n)) : ℕ := by
  classical
  exact (U.powerset.filter (bmsIndependent H)).sup Finset.card

private def bmsSequenceDegrees {v : ℕ → ℕ} (k : ℕ) (H : (n : ℕ) → BMSGraph (v n))
    (c : ℝ) (p : ℕ → ℝ) (n : ℕ) : Prop := bmsCodegreeBound k (H n) c (p n)

def claim_39 : Prop :=
  ∀ (k : ℕ) (v : ℕ → ℕ) (H : (n : ℕ) → BMSGraph (v n)), (∀ n, 0 < v n) → (∀ n, bmsUniform k (H n)) →
    ∀ α c : ℝ, 0 ≤ α → α < 1 → 0 < c → ∀ p : ℕ → ℝ, bmsProbabilities p →
      (∀ᶠ n in Filter.atTop, bmsSequenceDegrees k H c p n) → bmsAlphaDense H α →
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ → ℝ, bmsProbabilities q →
        (∀ᶠ n in Filter.atTop, C*p n ≤ q n) →
        Filter.Tendsto (fun n => q n*v n) Filter.atTop Filter.atTop →
        Filter.Tendsto (fun n => bmsBernoulli (q n) (fun U =>
          (bmsIndependenceNumber (H n) U : ℝ) ≤ (α+δ)*q n*v n)) Filter.atTop (nhds 1)

def claim_44 : Prop :=
  ∀ (k : ℕ) (v : ℕ → ℕ) (H : (n : ℕ) → BMSGraph (v n)), (∀ n, 0 < v n) → (∀ n, bmsUniform k (H n)) →
    ∀ α c : ℝ, 0 ≤ α → α < 1 → 0 < c → ∀ p : ℕ → ℝ, bmsProbabilities p →
      (∀ᶠ n in Filter.atTop, bmsSequenceDegrees k H c p n) → bmsAlphaDense H α →
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, C*p n*v n ≤ (m:ℝ) →
        bmsIndependentCount (H n) m ≤ (⌊(α+δ)*v n⌋₊).choose m

def claim_45 : Prop :=
  ∀ (k : ℕ) (v : ℕ → ℕ) (H : (n : ℕ) → BMSGraph (v n)), (∀ n, 0 < v n) → (∀ n, bmsUniform k (H n)) →
    ∀ α c : ℝ, 0 < α → α < 1 → 0 < c → ∀ p : ℕ → ℝ, bmsProbabilities p →
      (∀ n, bmsSequenceDegrees k H c p n) → ∀ B, bmsStable H α B →
      ∀ δ : ℝ, 0 < δ → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ q : ℕ → ℝ, bmsProbabilities q →
        (∀ᶠ n in Filter.atTop, C*p n ≤ q n) →
        Filter.Tendsto (fun n => q n*v n) Filter.atTop Filter.atTop →
        Filter.Tendsto (fun n => bmsBernoulli (q n) (fun U =>
          ∀ I ⊆ U, bmsIndependent (H n) I → (α-ε)*q n*v n ≤ (I.card : ℝ) →
            ∃ D ∈ B n, ((I \ D).card : ℝ) < δ*q n*v n)) Filter.atTop (nhds 1)

def claim_46 : Prop :=
  ∀ (k : ℕ) (v : ℕ → ℕ) (H : (n : ℕ) → BMSGraph (v n)), (∀ n, 0 < v n) → (∀ n, bmsUniform k (H n)) →
    ∀ α c : ℝ, 0 < α → α < 1 → 0 < c → ∀ p : ℕ → ℝ, bmsProbabilities p →
      (∀ n, bmsSequenceDegrees k H c p n) → ∀ B, bmsStable H α B →
      ∀ δ : ℝ, 0 < δ → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ n m : ℕ, C*p n*v n ≤ (m:ℝ) →
        (bmsIndependentCount (H n) m (fun I => ∀ D ∈ B n, δ*m ≤ ((I \ D).card : ℝ)) : ℝ) ≤
          (1-ε)^m*((⌊α*v n⌋₊).choose m : ℝ)

private abbrev bmsEvenSize (n : ℕ) : ℕ := 2*(n+1)

private abbrev bmsEmptySequence (n : ℕ) : BMSGraph (bmsEvenSize n) := 0

private lemma bmsEmptyDense (α : ℝ) : bmsAlphaDense bmsEmptySequence α := by
  intro δ _
  exact ⟨1,by norm_num,0,by simp [bmsInduced]⟩

private lemma bmsEmptyStable (α : ℝ) (B : (n : ℕ) → Set (Finset (Fin (bmsEvenSize n)))) :
    bmsStable bmsEmptySequence α B := by
  intro δ _
  refine ⟨1,by norm_num,0,?_⟩
  intro n _ U _
  exact Or.inl (by simp [bmsInduced])

private lemma bmsEvenSizeLimit : Filter.Tendsto (fun n => (bmsEvenSize n : ℝ)) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro x
  obtain ⟨j,hj⟩ := exists_nat_ge x
  refine ⟨j,fun n hn => hj.trans ?_⟩
  exact_mod_cast (show j ≤ bmsEvenSize n by dsimp [bmsEvenSize]; omega)

private lemma bmsEmptyCount (n : ℕ) : bmsIndependentCount (0 : BMSGraph n) n = 1 := by
  classical
  have hs : ((Finset.univ : Finset (Fin n)).powersetCard n) = {Finset.univ} := by
    ext I
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ I)
      simp [h]
    · intro h
      simp [h]
  simp [bmsIndependentCount,hs,bmsZeroIndependent]

private lemma bmsEmptyIndependence (n : ℕ) :
    n ≤ bmsIndependenceNumber (0 : BMSGraph n) Finset.univ := by
  classical
  have hm : (Finset.univ : Finset (Fin n)) ∈
      (Finset.univ.powerset : Finset (Finset (Fin n))).filter (bmsIndependent (0 : BMSGraph n)) := by
    simp [bmsZeroIndependent]
  have h := Finset.le_sup (f := Finset.card) hm
  rwa [Finset.card_univ,Fintype.card_fin] at h

theorem refute_claim_39 : ¬ claim_39 := by
  intro h
  obtain ⟨C,hC,h⟩ := h 2 bmsEvenSize bmsEmptySequence (by intro n; dsimp [bmsEvenSize]; omega)
    (by simp [bmsUniform]) 0 1 (by norm_num) (by norm_num) (by norm_num) (fun _ => 0)
    (by simp [bmsProbabilities]) (Filter.Eventually.of_forall fun n => bmsZeroCodegree (bmsEvenSize n) 2 1 0)
    (bmsEmptyDense 0) (1/2) (by norm_num)
  have ht := h (fun _ => 1) (by simp [bmsProbabilities]) (by simp) (by simpa using bmsEvenSizeLimit)
  have hz : ∀ n, bmsBernoulli (1:ℝ) (fun U =>
      (bmsIndependenceNumber (0 : BMSGraph (bmsEvenSize n)) U : ℝ) ≤ (0+1/2)*1*bmsEvenSize n) = 0 := by
    intro n
    apply bmsBernoulli_one
    intro h
    have hc : (bmsEvenSize n : ℝ) ≤ bmsIndependenceNumber (0 : BMSGraph (bmsEvenSize n)) Finset.univ := by
      exact_mod_cast bmsEmptyIndependence (bmsEvenSize n)
    have hp : (0:ℝ) < bmsEvenSize n := by dsimp [bmsEvenSize]; positivity
    linarith
  simp only [hz] at ht
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)

private lemma bmsHalfFloor (n : ℕ) : ⌊(1/2:ℝ)*bmsEvenSize n⌋₊ = n+1 := by
  have h : (1/2:ℝ)*bmsEvenSize n = ((n+1:ℕ):ℝ) := by dsimp [bmsEvenSize]; push_cast; ring
  rw [h, Nat.floor_natCast]

theorem refute_claim_44 : ¬ claim_44 := by
  intro h
  obtain ⟨C,hC,N,h⟩ := h 2 bmsEvenSize bmsEmptySequence (by intro n; dsimp [bmsEvenSize]; omega)
    (by simp [bmsUniform]) 0 1 (by norm_num) (by norm_num) (by norm_num) (fun _ => 0)
    (by simp [bmsProbabilities]) (Filter.Eventually.of_forall fun n => bmsZeroCodegree (bmsEvenSize n) 2 1 0)
    (bmsEmptyDense 0) (1/2) (by norm_num)
  have hbad := h N le_rfl (bmsEvenSize N) (by simp only [mul_zero,zero_mul]; positivity)
  rw [zero_add,bmsHalfFloor, Nat.choose_eq_zero_of_lt (show N+1 < bmsEvenSize N by dsimp [bmsEvenSize]; omega), bmsEmptyCount] at hbad
  omega

def claim_40 : Prop :=
  ∀ (k : ℕ) (v : ℕ → ℕ) (H : (n : ℕ) → BMSGraph (v n)), (∀ n, 0 < v n) → (∀ n, bmsUniform k (H n)) →
    ∀ α c : ℝ, 0 ≤ α → α < 1 → 0 < c → ∀ p : ℕ → ℝ, bmsProbabilities p →
      (∀ᶠ n in Filter.atTop, bmsSequenceDegrees k H c p n) → bmsAlphaDense H α →
      ∀ δ : ℝ, 0 < δ → ∃ C b K : ℝ, 0 < C ∧ 0 < b ∧ 0 < K ∧ ∀ q : ℕ → ℝ, bmsProbabilities q →
        (∀ᶠ n in Filter.atTop, C*p n ≤ q n) →
        Filter.Tendsto (fun n => q n*v n) Filter.atTop Filter.atTop →
        ∀ᶠ n in Filter.atTop, 1-bmsBernoulli (q n) (fun U =>
          (bmsIndependenceNumber (H n) U : ℝ) ≤ (α+δ)*q n*v n) ≤ K*Real.exp (-b*p n*v n)

theorem refute_claim_40 : ¬ claim_40 := by
  intro h
  let v (n : ℕ) := (n+1)^2
  let H (n : ℕ) : BMSGraph (v n) := 0
  let p (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hv (n : ℕ) : 0 < v n := by dsimp [v]; positivity
  have hp : bmsProbabilities p := by
    intro n
    refine ⟨by dsimp [p]; positivity,?_⟩
    apply (div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hD : bmsAlphaDense H 0 := by
    intro δ _
    exact ⟨1,by norm_num,0,by simp [H,bmsInduced]⟩
  obtain ⟨C,b,K,hC,hb,hK,h⟩ := h 2 v H hv (by simp [H,bmsUniform]) 0 1
    (by norm_num) (by norm_num) (by norm_num) p hp
    (Filter.Eventually.of_forall (fun n => bmsZeroCodegree (v n) 2 1 (p n))) hD (1/2) (by norm_num)
  obtain ⟨M,hM⟩ := exists_nat_ge C
  have hq : ∀ᶠ n : ℕ in Filter.atTop, C*p n ≤ 1 := by
    refine Filter.eventually_atTop.mpr ⟨M,?_⟩
    intro n hn
    have hN : (M:ℝ) ≤ n := by exact_mod_cast hn
    change C*(1/((n:ℝ)+1)) ≤ 1
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr
    linarith
  have hsize : Filter.Tendsto (fun n => (v n:ℝ)) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_atTop.mpr
    intro x
    obtain ⟨j,hj⟩ := exists_nat_ge x
    refine ⟨j,fun n hn => hj.trans ?_⟩
    have hmn : n ≤ v n := by dsimp [v]; nlinarith
    exact_mod_cast hn.trans hmn
  have he := h (fun _ => 1) (by simp [bmsProbabilities]) (by simpa using hq) (by simpa using hsize)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp he
  obtain ⟨L,hL⟩ := exists_nat_gt (K/b)
  let n := max N L
  have hnN : N ≤ n := le_max_left _ _
  have hzero : bmsBernoulli (1:ℝ) (fun U =>
      (bmsIndependenceNumber (H n) U : ℝ) ≤ (0+1/2)*1*v n) = 0 := by
    apply bmsBernoulli_one
    intro hzero
    have hge : (v n:ℝ) ≤ bmsIndependenceNumber (H n) Finset.univ := by exact_mod_cast bmsEmptyIndependence (v n)
    have hpos : (0:ℝ) < v n := by exact_mod_cast hv n
    linarith
  have hbad := hN n hnN
  rw [hzero,sub_zero] at hbad
  have hnl : (L:ℝ) ≤ n := by exact_mod_cast le_max_right N L
  have hvp : p n*v n = (n:ℝ)+1 := by dsimp [p,v]; push_cast; field_simp
  have hlt : K < b*(p n*v n) := by
    rw [hvp,mul_comm]
    apply (div_lt_iff₀ hb).mp
    linarith
  have he := Real.add_one_le_exp (b*(p n*v n))
  have hkexp : K < Real.exp (b*(p n*v n)) := by linarith
  have hexp : -b*p n*v n = -(b*(p n*v n)) := by ring
  rw [hexp,Real.exp_neg,← div_eq_mul_inv] at hbad
  have hle := (le_div_iff₀ (Real.exp_pos _)).mp hbad
  simp at hle
  exact (not_lt_of_ge hle) hkexp

theorem refute_claim_45 : ¬ claim_45 := by
  intro h
  let B (n : ℕ) : Set (Finset (Fin (bmsEvenSize n))) := ∅
  obtain ⟨ε,C,hε,hC,h⟩ := h 2 bmsEvenSize bmsEmptySequence (by intro n; dsimp [bmsEvenSize]; omega)
    (by simp [bmsUniform]) (1/2) 1 (by norm_num) (by norm_num) (by norm_num) (fun _ => 0)
    (by simp [bmsProbabilities]) (fun n => bmsZeroCodegree (bmsEvenSize n) 2 1 0) B
    (bmsEmptyStable (1/2) B) (1/4) (by norm_num)
  have ht := h (fun _ => 1) (by simp [bmsProbabilities]) (by simp) (by simpa using bmsEvenSizeLimit)
  have hfalse (n : ℕ) : ¬ (∀ I ⊆ (Finset.univ : Finset (Fin (bmsEvenSize n))),
      bmsIndependent (0 : BMSGraph (bmsEvenSize n)) I → (1/2-ε)*1*bmsEvenSize n ≤ (I.card : ℝ) →
        ∃ D ∈ B n, ((I \ D).card : ℝ) < (1/4:ℝ)*1*bmsEvenSize n) := by
    intro h
    obtain ⟨D,hD,_⟩ := h Finset.univ (Finset.Subset.refl _) (bmsZeroIndependent _ _) (by
      simp only [mul_one,Finset.card_univ,Fintype.card_fin]
      have hp : (0:ℝ) ≤ bmsEvenSize n := by positivity
      nlinarith only [mul_nonneg hε.le hp])
    exact hD
  have heq (n : ℕ) : bmsBernoulli (1:ℝ) (fun U =>
      ∀ I ⊆ U, bmsIndependent (0 : BMSGraph (bmsEvenSize n)) I →
        (1/2-ε)*1*bmsEvenSize n ≤ (I.card : ℝ) →
        ∃ D ∈ B n, ((I \ D).card : ℝ) < (1/4:ℝ)*1*bmsEvenSize n) = 0 :=
    bmsBernoulli_one (fun U => ∀ I ⊆ U, bmsIndependent (0 : BMSGraph (bmsEvenSize n)) I →
      (1/2-ε)*1*bmsEvenSize n ≤ (I.card : ℝ) →
      ∃ D ∈ B n, ((I \ D).card : ℝ) < (1/4:ℝ)*1*bmsEvenSize n) (hfalse n)
  simp only [heq] at ht
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)

theorem refute_claim_46 : ¬ claim_46 := by
  intro h
  let B (n : ℕ) : Set (Finset (Fin (bmsEvenSize n))) := ∅
  obtain ⟨ε,C,hε,hC,h⟩ := h 2 bmsEvenSize bmsEmptySequence (by intro n; dsimp [bmsEvenSize]; omega)
    (by simp [bmsUniform]) (1/2) 1 (by norm_num) (by norm_num) (by norm_num) (fun _ => 0)
    (by simp [bmsProbabilities]) (fun n => bmsZeroCodegree (bmsEvenSize n) 2 1 0) B
    (bmsEmptyStable (1/2) B) (1/4) (by norm_num)
  have hbad := h 0 (bmsEvenSize 0) (by simp)
  have heq : (fun I : Finset (Fin (bmsEvenSize 0)) =>
      ∀ D ∈ B 0, (1/4:ℝ)*bmsEvenSize 0 ≤ ((I \ D).card : ℝ)) = fun _ => True := by
    funext I
    apply propext
    simp [B]
  rw [heq,bmsHalfFloor,Nat.choose_eq_zero_of_lt (by decide : 0+1 < bmsEvenSize 0),bmsEmptyCount] at hbad
  norm_num at hbad

private def bmsIsAP {n : ℕ} (k : ℕ) (R : Finset (Fin n)) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ t : Fin n,
    t ∈ R ↔ ∃ j < k, t.val+1 = a+d*j

private noncomputable def bmsAPFamily {n : ℕ} (k : ℕ) (U : Finset (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact (U.powersetCard k).filter (bmsIsAP k)

private def bmsAPFree {n : ℕ} (k : ℕ) (U : Finset (Fin n)) : Prop := bmsAPFamily k U = ∅

private def bmsRelativeSzemeredi {n : ℕ} (k : ℕ) (δ : ℝ) (U : Finset (Fin n)) : Prop :=
  ∀ Z ⊆ U, δ*U.card ≤ (Z.card : ℝ) → ¬ bmsAPFree k Z

private noncomputable def bmsFiniteFamilyCount {α : Type} [Fintype α] [DecidableEq α]
    (E : Finset α → Prop) (m : ℕ) : ℕ := by
  classical
  exact ((Finset.univ.powersetCard m).filter E).card

private noncomputable def bmsAPThreshold (n k : ℕ) : ℝ := (n:ℝ)^(-(1:ℝ)/((k:ℝ)-1))

def claim_1 : Prop :=
  ∀ β : ℝ, 0 < β → ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
    C*(n:ℝ)^(1-1/((k:ℝ)-1)) ≤ (m:ℝ) →
      bmsFiniteFamilyCount (bmsAPFree (n := n) k) m ≤ (⌊β*n⌋₊).choose m

def claim_2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ p : ℕ → ℝ, bmsProbabilities p →
      (∀ᶠ n in Filter.atTop, C*bmsAPThreshold n k ≤ p n) →
      Filter.Tendsto (fun n => bmsBernoulli (p n) (bmsRelativeSzemeredi (n := n) k δ)) Filter.atTop (nhds 1)

def claim_28 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ β : ℝ, 0 < β → β < 1 → ∃ c : ℝ, 0 < c ∧
    ∀ n m : ℕ, (m:ℝ) ≤ c*(n:ℝ)^(1-1/((k:ℝ)-1)) →
      (1-β)^m*(n.choose m : ℝ) ≤ bmsFiniteFamilyCount (bmsAPFree (n := n) k) m

def claim_29 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c : ℝ, 0 < c ∧
    ∀ p : ℕ → ℝ, bmsProbabilities p →
      (∀ᶠ n in Filter.atTop, p n ≤ c*bmsAPThreshold n k) →
      Filter.Tendsto (fun n => bmsBernoulli (p n) (bmsRelativeSzemeredi (n := n) k δ)) Filter.atTop (nhds 0)

def claim_30 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
    ∀ n ≥ N, ∀ p : ℝ, 0 ≤ p → p ≤ 1 → C*bmsAPThreshold n k ≤ p →
      1-2*Real.exp (-p*n/8) ≤ bmsBernoulli p (bmsRelativeSzemeredi (n := n) k δ)

def claim_35 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ k : ℕ, 1 ≤ k → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ n ≥ N, k ≤ n → ∀ U : Finset (Fin n), δ*n ≤ (U.card : ℝ) →
      ε*(n:ℝ)^2 ≤ (bmsAPFamily k U).card

theorem refute_claim_35 : ¬ claim_35 := by
  classical
  intro h
  obtain ⟨ε,hε,N,h⟩ := h 1 (by norm_num) 1 (by decide)
  obtain ⟨m,hm⟩ := exists_nat_gt ε⁻¹
  let n := max 1 (max m N)
  have hn : 1 ≤ n := le_max_left _ _
  have hnN : N ≤ n := (le_max_right m N).trans (le_max_right 1 _)
  have hnm : m ≤ n := (le_max_left m N).trans (le_max_right 1 _)
  have hcard : ((bmsAPFamily 1 (Finset.univ : Finset (Fin n))).card : ℝ) ≤ n := by
    have hh := Finset.card_filter_le (s := ((Finset.univ : Finset (Fin n)).powersetCard 1)) (bmsIsAP 1)
    rw [Finset.card_powersetCard, Finset.card_univ,Fintype.card_fin,Nat.choose_one_right] at hh
    exact_mod_cast hh
  have hh := h n hnN hn Finset.univ (by simp)
  have hr : ε⁻¹ < (n:ℝ) := hm.trans_le (by exact_mod_cast hnm)
  have hr' : 1 < (n:ℝ)*ε := (inv_lt_iff_one_lt_mul₀ hε).mp hr
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  nlinarith only [hcard,hh,mul_lt_mul_of_pos_right hr' hpos]

private def bmsHasHomothetic {l n : ℕ} (F : Finset (Fin l → ℕ))
    (U : Finset (Fin l → Fin n)) : Prop :=
  ∃ (a : Fin l → ℕ) (b : ℤ), b ≠ 0 ∧ ∀ x ∈ F, ∃ t ∈ U,
    ∀ i : Fin l, ((t i).val+1 : ℤ) = (a i : ℤ)+b*(x i)

def claim_36 : Prop :=
  ∀ β : ℝ, 0 < β → ∀ l : ℕ, ∀ F : Finset (Fin l → ℕ), 2 ≤ F.card →
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
      C*(n:ℝ)^((l:ℝ)-1/((F.card:ℝ)-1)) ≤ (m:ℝ) →
        bmsFiniteFamilyCount (fun U => ¬ bmsHasHomothetic (n := n) F U) m ≤ (⌊β*(n:ℝ)^l⌋₊).choose m

private def bmsHasPowerAP {n : ℕ} (k r : ℕ) (U : Finset (Fin n)) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ j ≤ k, ∃ t ∈ U, t.val+1 = a+j*d^r

def claim_37 : Prop :=
  ∀ β : ℝ, 0 < β → ∀ k r : ℕ, 0 < k → 0 < r → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
    C*(n:ℝ)^(1-1/((k:ℝ)*r)) ≤ (m:ℝ) →
      bmsFiniteFamilyCount (fun U => ¬ bmsHasPowerAP (n := n) k r U) m ≤ (⌊β*n⌋₊).choose m

private lemma bmsAPTwoPair {n : ℕ} {u v : Fin n} (huv : u < v) :
    bmsIsAP 2 ({u,v} : Finset (Fin n)) := by
  refine ⟨u.val+1, v.val-u.val, by omega, ?_⟩
  intro t
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0,by decide,by simp⟩
    · refine ⟨1,by decide,?_⟩
      simp only [Nat.mul_one]
      omega
  · rintro ⟨j,hj,ht⟩
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · left
      apply Fin.ext
      simpa using ht
    · right
      apply Fin.ext
      simp only [Nat.mul_one] at ht
      omega

private lemma bmsAPTwo_of_card_ge_two {n : ℕ} (Z : Finset (Fin n)) (hZ : 2 ≤ Z.card) :
    ¬ bmsAPFree 2 Z := by
  classical
  obtain ⟨u,v,hu,hv,huv⟩ := Finset.one_lt_card_iff.mp hZ
  have hend (u v : Fin n) (hu : u ∈ Z) (hv : v ∈ Z) (hlt : u < v) :
      ({u,v} : Finset (Fin n)) ∈ bmsAPFamily 2 Z := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨?_, by simp [Finset.card_insert_of_notMem,hlt.ne]⟩,
      bmsAPTwoPair hlt⟩
    exact Finset.insert_subset_iff.mpr ⟨hu,Finset.singleton_subset_iff.mpr hv⟩
  intro he
  change bmsAPFamily 2 Z = ∅ at he
  rcases lt_or_gt_of_ne huv with hlt | hlt
  · exact Finset.notMem_empty _ (he ▸ hend u v hu hv hlt)
  · exact Finset.notMem_empty _ (he ▸ hend v u hv hu hlt)

private lemma bmsAPRelativeTwo_of_card_ge_three {n : ℕ} (U : Finset (Fin n))
    (hU : 3 ≤ U.card) : bmsRelativeSzemeredi 2 (1/2) U := by
  intro Z _ hZ
  have hUr : (3:ℝ) ≤ U.card := by exact_mod_cast hU
  apply bmsAPTwo_of_card_ge_two
  by_contra! hbad
  have hbad' : (Z.card:ℝ) ≤ 1 := by exact_mod_cast (by omega : Z.card ≤ 1)
  linarith

private lemma bmsAPBernoulliComplement {n : ℕ} (p : ℝ) (E : Finset (Fin n) → Prop) :
    bmsBernoulli p E + bmsBernoulli p (fun U => ¬ E U) = 1 := by
  classical
  unfold bmsBernoulli
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ U ∈ (Finset.univ : Finset (Fin n)).powerset, p^U.card*(1-p)^(n-U.card) := by
      apply Finset.sum_congr rfl
      intro U _
      by_cases hE : E U <;> simp [hE]
    _ = 1 := by
      simpa using (Finset.sum_pow_mul_eq_add_pow p (1-p) (Finset.univ : Finset (Fin n)))

private lemma bmsAPBernoulliCardLower {n j : ℕ} {p : ℝ} {E : Finset (Fin n) → Prop}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hE : ∀ U, U.card = j → E U) :
    (n.choose j : ℝ)*p^j*(1-p)^(n-j) ≤ bmsBernoulli p E := by
  classical
  let U := (Finset.univ : Finset (Fin n))
  change _ ≤ ∑ A ∈ U.powerset, if E A then p^A.card*(1-p)^(n-A.card) else 0
  have hs : U.powersetCard j ⊆ U.powerset := fun A hA =>
    Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hA).1
  calc
    _ = ∑ A ∈ U.powersetCard j, if E A then p^A.card*(1-p)^(n-A.card) else 0 := by
      have he (A) (hA : A ∈ U.powersetCard j) :
          (if E A then p^A.card*(1-p)^(n-A.card) else 0) = p^j*(1-p)^(n-j) := by
        have hc := (Finset.mem_powersetCard.mp hA).2
        simp [hE _ hc,hc]
      rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
      simp [U,mul_assoc]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (by
      intro i hi hi'
      split_ifs <;> positivity)

private noncomputable def bmsAPAtInverseRate (C : ℝ) (n : ℕ) : ℝ :=
  min (1/2) (C/(n:ℝ))

private lemma bmsAPInverseRateProb {C : ℝ} (hC : 0 < C) : bmsProbabilities (bmsAPAtInverseRate C) := by
  intro n
  exact ⟨le_min (by norm_num) (by positivity), (min_le_left ..).trans (by norm_num)⟩

private lemma bmsAPInverseRateEventual {C : ℝ} :
    ∀ᶠ n in Filter.atTop, 4 ≤ n ∧ bmsAPAtInverseRate C n = C/(n:ℝ) ∧ C/(n:ℝ) ≤ 1/2 := by
  have h := Filter.eventually_ge_atTop (max 4 ⌈2*C⌉₊)
  filter_upwards [h] with n hn
  have h4 := (le_max_left 4 ⌈2*C⌉₊).trans hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr : 2*C ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right 4 ⌈2*C⌉₊).trans hn))
  have hhalf : C/(n:ℝ) ≤ (1:ℝ)/2 := (div_le_iff₀ hn').mpr (by linarith)
  exact ⟨h4,min_eq_right hhalf,hhalf⟩

private lemma bmsAPExpLower {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 0 < n)
    (hp' : C/(n:ℝ) ≤ 1/2) : Real.exp (-2*C) ≤ (1-C/(n:ℝ))^n := by
  let p := C/(n:ℝ)
  have hp : 0 ≤ p := by positivity
  have hq : 0 < 1-p := by linarith
  have hInv : (1-p)⁻¹ ≤ 1+2*p := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hq).mpr
    nlinarith [mul_nonneg hp (show 0 ≤ 1-2*p by linarith)]
  have hLog : -2*p ≤ Real.log (1-p) := by
    have h := Real.one_sub_inv_le_log_of_pos hq
    linarith
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    Real.exp (-2*C) = Real.exp ((n:ℝ)*(-2*p)) := by
      congr 1
      dsimp [p]
      field_simp
    _ ≤ Real.exp ((n:ℝ)*Real.log (1-p)) := Real.exp_le_exp.mpr (by gcongr)
    _ = (1-p)^n := by rw [Real.exp_nat_mul, Real.exp_log hq]

theorem refute_claim_2 : ¬ claim_2 := by
  classical
  intro h
  obtain ⟨C,hC,h⟩ := h (1/2) (by norm_num) (by norm_num) 2 (by decide)
  let p := bmsAPAtInverseRate (C+1)
  have hC' : 0 < C+1 := by linarith
  have hp := bmsAPInverseRateProb hC'
  have hev := bmsAPInverseRateEventual (C := C+1)
  have hthreshold : ∀ᶠ n in Filter.atTop, C*bmsAPThreshold n 2 ≤ p n := by
    filter_upwards [hev] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    change C*bmsAPThreshold n 2 ≤ bmsAPAtInverseRate (C+1) n
    rw [hn.2.1]
    norm_num [bmsAPThreshold, Real.rpow_neg_one]
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  have hlim := h p hp hthreshold
  have hub : ∀ᶠ n in Filter.atTop,
      bmsBernoulli (p n) (bmsRelativeSzemeredi (n := n) 2 (1/2)) ≤ 1-Real.exp (-2*(C+1)) := by
    filter_upwards [hev] with n hn
    have hnot : ¬ bmsRelativeSzemeredi 2 (1/2) (∅ : Finset (Fin n)) := by
      intro hz
      exact hz ∅ (Finset.Subset.refl _) (by simp) (by simp [bmsAPFree,bmsAPFamily])
    have hc (U : Finset (Fin n)) (hU : U.card = 0) : ¬ bmsRelativeSzemeredi 2 (1/2) U :=
      (Finset.card_eq_zero.mp hU).symm ▸ hnot
    have hlower := bmsAPBernoulliCardLower (hp n).1 (hp n).2 hc
    have hl : Real.exp (-2*(C+1)) ≤ bmsBernoulli (p n) (fun U => ¬ bmsRelativeSzemeredi (n := n) 2 (1/2) U) := by
      calc
        _ ≤ (1-p n)^n := by
          change _ ≤ (1-bmsAPAtInverseRate (C+1) n)^n
          rw [hn.2.1]
          exact bmsAPExpLower hC' (by omega) hn.2.2
        _ ≤ _ := by simpa using hlower
    have hsum := bmsAPBernoulliComplement (p n) (bmsRelativeSzemeredi (n := n) 2 (1/2))
    linarith
  have hbound : (1:ℝ) ≤ 1-Real.exp (-2*(C+1)) := le_of_tendsto hlim hub
  linarith [Real.exp_pos (-2*(C+1))]

private lemma bmsAPChooseThreeLower {n : ℕ} (hn : 4 ≤ n) :
    (n:ℝ)^3/24 ≤ (n.choose 3 : ℝ) := by
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose n 3
  simp [Nat.descFactorial, Nat.factorial] at hdesc
  have hdesc' := congrArg (fun x : ℕ => (x : ℝ)) hdesc
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega)] at hdesc'
  have h₁ : (n:ℝ)/2 ≤ (n:ℝ)-1 := by
    have h : (4:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h₂ : (n:ℝ)/2 ≤ (n:ℝ)-2 := by
    have h : (4:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hprod : ((n:ℝ)/2)*((n:ℝ)/2) ≤ ((n:ℝ)-1)*((n:ℝ)-2) :=
    mul_le_mul h₁ h₂ (by positivity) (by linarith [show (0:ℝ) ≤ (n:ℝ)/2 by positivity])
  have hprod' := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (α := ℝ) n)
  nlinarith only [hprod',hdesc']

theorem refute_claim_29 : ¬ claim_29 := by
  classical
  intro h
  obtain ⟨c,hc,h⟩ := h 2 (by decide) (1/2) (by norm_num) (by norm_num)
  let p := bmsAPAtInverseRate (c/2)
  have hc' : 0 < c/2 := by positivity
  have hp := bmsAPInverseRateProb hc'
  have hev := bmsAPInverseRateEventual (C := c/2)
  have hthreshold : ∀ᶠ n in Filter.atTop, p n ≤ c*bmsAPThreshold n 2 := by
    filter_upwards [hev] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    change bmsAPAtInverseRate (c/2) n ≤ c*bmsAPThreshold n 2
    rw [hn.2.1]
    norm_num [bmsAPThreshold, Real.rpow_neg_one]
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  have hlim := h p hp hthreshold
  let Γ := (c/2)^3/24*Real.exp (-2*(c/2))
  have hGl : ∀ᶠ n in Filter.atTop,
      Γ ≤ bmsBernoulli (p n) (bmsRelativeSzemeredi (n := n) 2 (1/2)) := by
    filter_upwards [hev] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hp_eq : p n = (c/2)/(n:ℝ) := hn.2.1
    have hc3 : (c/2)^3/24 ≤ (n.choose 3 : ℝ)*p n^3 := by
      calc
        _ = ((n:ℝ)^3/24)*p n^3 := by rw [hp_eq]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (bmsAPChooseThreeLower hn.1) (pow_nonneg (hp n).1 _)
    have hq : Real.exp (-2*(c/2)) ≤ (1-p n)^(n-3) := by
      calc
        _ ≤ (1-p n)^n := by rw [hp_eq]; exact bmsAPExpLower hc' (by omega) hn.2.2
        _ ≤ _ := pow_le_pow_of_le_one (by linarith [(hp n).2]) (by linarith [(hp n).1]) (Nat.sub_le _ _)
    have hcardp : 0 ≤ (n.choose 3 : ℝ)*p n^3 := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hp n).1 _)
    exact (mul_le_mul hc3 hq (Real.exp_pos _).le hcardp).trans
      (bmsAPBernoulliCardLower (hp n).1 (hp n).2 (fun U hU => bmsAPRelativeTwo_of_card_ge_three U (by omega)))
  have hnG : Γ ≤ (0:ℝ) := ge_of_tendsto hlim hGl
  have hG : 0 < Γ := by dsimp [Γ]; positivity
  linarith

abbrev BMSEdges (n : ℕ) := Finset (Finset (Fin n))

private def bmsAllEdges (n t : ℕ) : BMSEdges n :=
  (Finset.univ : Finset (Fin n)).powersetCard t

private def bmsCopyEdges {h n : ℕ} (H : BMSEdges h) (f : Fin h ↪ Fin n) : BMSEdges n :=
  H.map ⟨Finset.map f, Finset.map_injective f⟩

private def bmsHFree {h n : ℕ} (H : BMSEdges h) (G : BMSEdges n) : Prop :=
  ∀ f : Fin h ↪ Fin n, ¬ bmsCopyEdges H f ⊆ G

private noncomputable def bmsHFreeFamily {h n : ℕ} (H : BMSEdges h) (G : BMSEdges n) :
    Finset (BMSEdges n) := by
  classical
  exact G.powerset.filter (bmsHFree H)

private noncomputable def bmsEx {h n : ℕ} (H : BMSEdges h) (G : BMSEdges n) : ℕ :=
  (bmsHFreeFamily H G).sup Finset.card

private noncomputable def bmsCopyCount {h n : ℕ} (H : BMSEdges h) (G : BMSEdges n) : ℕ := by
  classical
  let F := (Finset.univ : Finset (Fin h ↪ Fin n)).filter fun f => bmsCopyEdges H f ⊆ G
  exact (F.image fun f => ((Finset.univ : Finset (Fin h)).map f, bmsCopyEdges H f)).card

private noncomputable def bmsDensity {h : ℕ} (H : BMSEdges h) (t : ℕ) : ℝ := by
  classical
  let support := ((Finset.univ : Finset (Fin h)).powerset).filter (fun V => t < V.card)
  let candidates := support.biUnion (fun V => (H.filter (fun e => e ⊆ V)).powerset.image (fun S => (V,S)))
  exact sSup ((fun x : Finset (Fin h) × BMSEdges h => (x.2.card-1:ℝ)/((x.1.card:ℝ)-t)) '' (candidates : Set _))

private noncomputable def bmsTuran {h : ℕ} (H : BMSEdges h) (t : ℕ) : ℝ :=
  sInf (Set.range (fun j : ℕ => (bmsEx H (bmsAllEdges (j+t) t) : ℝ)/((j+t).choose t)))

private def bmsPartite {n : ℕ} (G : BMSEdges n) (k : ℕ) : Prop :=
  ∃ f : Fin n → Fin k, ∀ e ∈ G, Set.InjOn f (e : Set (Fin n))

private noncomputable def bmsChromatic {n : ℕ} (G : BMSEdges n) : ℕ :=
  sInf {k : ℕ | bmsPartite G k}

private def bmsRemovableToPartite {n : ℕ} (G : BMSEdges n) (k : ℕ) (bound : ℝ) : Prop :=
  ∃ J ⊆ G, bmsPartite J k ∧ ((G \ J).card : ℝ) ≤ bound

private def bmsUniformEdges {n : ℕ} (t : ℕ) (G : BMSEdges n) : Prop := G ⊆ bmsAllEdges n t

private def bmsDegreeAtLeastTwo {n : ℕ} (H : BMSEdges n) : Prop := by
  classical
  exact ∃ v : Fin n, 2 ≤ (H.filter (fun e => v ∈ e)).card

private noncomputable def bmsThreshold {h : ℕ} (H : BMSEdges h) (t n : ℕ) : ℝ :=
  (n:ℝ)^(-1/bmsDensity H t)

private noncomputable def bmsGraphProb (n t : ℕ) (p : ℝ) (E : BMSEdges n → Prop) : ℝ := by
  classical
  exact ∑ G ∈ (bmsAllEdges n t).powerset,
    if E G then p^G.card*(1-p)^((bmsAllEdges n t).card-G.card) else 0

private noncomputable def bmsCountFixedEdges {h n : ℕ} (H : BMSEdges h) (t m : ℕ)
    (E : BMSEdges n → Prop := fun _ => True) : ℕ := by
  classical
  exact (((bmsAllEdges n t).powersetCard m).filter (fun G => bmsHFree H G ∧ E G)).card

private lemma bmsHFreeFamily_nonempty {h n : ℕ} {H : BMSEdges h} (hH : 0 < H.card) (G : BMSEdges n) :
    (bmsHFreeFamily H G).Nonempty := by
  classical
  refine ⟨∅, Finset.mem_filter.mpr ⟨by simp,?_⟩⟩
  intro f hf
  have hb := Finset.card_le_card hf
  rw [bmsCopyEdges,Finset.card_map,Finset.card_empty] at hb
  omega

def claim_6 : Prop :=
  ∀ h : ℕ, ∀ H : BMSEdges h, 0 < H.card → bmsUniformEdges 2 H → ∀ n : ℕ,
    2^(bmsEx H (bmsAllEdges n 2)) ≤ (bmsHFreeFamily H (bmsAllEdges n 2)).card

theorem prove_claim_6 : claim_6 := by
  classical
  intro h H hH _ n
  let F := bmsHFreeFamily H (bmsAllEdges n 2)
  obtain ⟨S,hS,hmax⟩ := Finset.exists_mem_eq_sup _ (bmsHFreeFamily_nonempty hH _) Finset.card
  have hs : S.powerset ⊆ F := by
    intro I hI
    have hi := Finset.mem_powerset.mp hI
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hi.trans (Finset.mem_powerset.mp ha)),
      fun f hf => hb f (hf.trans hi)⟩
  have bound := Finset.card_le_card hs
  rwa [Finset.card_powerset, ← hmax] at bound

def bmsHFreeFixedLower : Prop :=
  ∀ h t : ℕ, ∀ H : BMSEdges h, 0 < H.card → bmsUniformEdges t H → ∀ n m : ℕ,
    (bmsEx H (bmsAllEdges n t)).choose m ≤ bmsCountFixedEdges (n := n) H t m

theorem bmsHFreeFixedLower_proved : bmsHFreeFixedLower := by
  classical
  intro h t H hH _ n m
  obtain ⟨S,hS,hmax⟩ := Finset.exists_mem_eq_sup _ (bmsHFreeFamily_nonempty hH (bmsAllEdges n t)) Finset.card
  have hs : S.powersetCard m ⊆ ((bmsAllEdges n t).powersetCard m).filter (fun I => bmsHFree H I ∧ True) := by
    intro I hI
    obtain ⟨hi,hcard⟩ := Finset.mem_powersetCard.mp hI
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hi.trans (Finset.mem_powerset.mp ha),hcard⟩,
      fun f hf => hb f (hf.trans hi),trivial⟩
  have bound := Finset.card_le_card hs
  simpa only [bmsEx,bmsCountFixedEdges,Finset.card_powersetCard, ← hmax] using bound

private def bmsEventAlmostSure (eventProb : ℕ → ℝ) : Prop :=
  Filter.Tendsto eventProb Filter.atTop (nhds 1)

def claim_4 : Prop :=
  ∀ h : ℕ, ∀ H : BMSEdges h, bmsUniformEdges 2 H → bmsDegreeAtLeastTwo H → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ → ℝ, bmsProbabilities p → (∀ᶠ n in Filter.atTop, C*bmsThreshold H 2 n ≤ p n) →
      bmsEventAlmostSure (fun n => bmsGraphProb n 2 (p n) (fun G => (bmsEx H G : ℝ) ≤
        (1-1/((bmsChromatic H:ℝ)-1)+δ)*(n.choose 2)*p n))

def claim_3 : Prop :=
  ∀ h : ℕ, ∀ H : BMSEdges h, bmsUniformEdges 2 H → bmsDegreeAtLeastTwo H →
    ∀ δ : ℝ, 0 < δ → δ < 1/((bmsChromatic H:ℝ)-1) →
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ → ℝ, bmsProbabilities p → (∀ᶠ n in Filter.atTop, p n ≤ c*bmsThreshold H 2 n) →
      bmsEventAlmostSure (fun n => bmsGraphProb n 2 (p n) (fun G =>
        (1-1/((bmsChromatic H:ℝ)-1)+δ)*(n.choose 2)*p n < (bmsEx H G : ℝ)))

private lemma bmsGraphProb_zero (n t : ℕ) (E : BMSEdges n → Prop) (h : ¬ E ∅) :
    bmsGraphProb n t 0 E = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro G _
  by_cases hG : G = ∅
  · subst G; simp [h]
  · simp [zero_pow (show G.card ≠ 0 by simpa using hG)]

private lemma bmsChromaticTriangle : bmsChromatic (bmsAllEdges 3 2) = 3 := by
  classical
  change sInf {k : ℕ | bmsPartite (bmsAllEdges 3 2) k} = 3
  apply IsLeast.csInf_eq
  refine ⟨⟨id,fun _ _ => fun _ _ _ _ h => h⟩,?_⟩
  rintro k ⟨f,hf⟩
  have hi : Function.Injective f := by
    intro v w hw
    by_contra hne
    have he : ({v,w} : Finset (Fin 3)) ∈ bmsAllEdges 3 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair hne⟩
    exact hne (hf _ he (by simp) (by simp) hw)
  simpa using Fintype.card_le_of_injective f hi

theorem refute_claim_3 : ¬ claim_3 := by
  classical
  intro h
  let H := bmsAllEdges 3 2
  have hh : bmsChromatic H = 3 := bmsChromaticTriangle
  have hv : bmsDegreeAtLeastTwo H := by
    refine ⟨0,?_⟩
    decide
  obtain ⟨c,hc,h⟩ := h 3 H (Finset.Subset.refl _) hv (1/4) (by norm_num) (by rw [hh]; norm_num)
  have ht := h (fun _ => 0) (by simp [bmsProbabilities])
    (Filter.Eventually.of_forall (fun n => mul_nonneg hc.le
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)))
  have hz (n : ℕ) : bmsGraphProb n 2 0 (fun G =>
      (1-1/((bmsChromatic H:ℝ)-1)+1/4)*(n.choose 2)*0 < (bmsEx H G : ℝ)) = 0 := by
    apply bmsGraphProb_zero
    have hE : (bmsHFreeFamily H (∅ : BMSEdges n)) ⊆ {∅} := by
      intro I hI
      simpa using Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
    have h0 : bmsEx H (∅ : BMSEdges n) = 0 := by
      apply Nat.eq_zero_of_le_zero
      calc
        _ ≤ ({∅}:Finset (BMSEdges n)).sup Finset.card := Finset.sup_mono hE
        _ = _ := by simp
    simp [h0]
  unfold bmsEventAlmostSure at ht
  simp only [hz] at ht
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)

def claim_5 : Prop :=
  ∀ h : ℕ, ∀ H : BMSEdges h, bmsUniformEdges 2 H → bmsDegreeAtLeastTwo H → ∀ δ : ℝ, 0 < δ →
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ p : ℕ → ℝ, bmsProbabilities p →
      (∀ᶠ n in Filter.atTop, C*bmsThreshold H 2 n ≤ p n) →
      bmsEventAlmostSure (fun n => bmsGraphProb n 2 (p n) (fun G => ∀ I ⊆ G, bmsHFree H I →
        (1-1/((bmsChromatic H:ℝ)-1)-ε)*(n.choose 2)*p n ≤ (I.card:ℝ) →
          bmsRemovableToPartite I (bmsChromatic H-1) (δ*(n:ℝ)^2*p n)))

private def bmsSparseCountStatement (t : ℕ) (upper : Bool) : Prop :=
  ∀ h : ℕ, t < h → ∀ H : BMSEdges h, bmsUniformEdges t H → 0 < bmsDensity H t → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, m ≤ n.choose t → C*(n:ℝ)^((t:ℝ)-1/bmsDensity H t) ≤ (m:ℝ) →
      let ex := bmsEx H (bmsAllEdges n t)
      if upper then bmsCountFixedEdges (n := n) H t m ≤ (⌊ex+δ*(n:ℝ)^t⌋₊).choose m
      else ex.choose m ≤ bmsCountFixedEdges (n := n) H t m

private lemma bmsPositiveDensity_hasEdges (h t : ℕ) (H : BMSEdges h) (hd : 0 < bmsDensity H t) : 0 < H.card := by
  classical
  by_contra! h0
  have hH : H = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
  subst H
  let support := ((Finset.univ : Finset (Fin h)).powerset).filter (fun V => t < V.card)
  let candidates := support.biUnion (fun V => ((∅ : BMSEdges h).filter (fun e => e ⊆ V)).powerset.image (fun S => (V,S)))
  let ρ (P : Finset (Fin h) × BMSEdges h) := (P.2.card-1:ℝ)/((P.1.card:ℝ)-t)
  change 0 < sSup (ρ '' (candidates : Set _)) at hd
  by_cases he : (ρ '' (candidates : Set _)).Nonempty
  · apply (not_lt_of_ge (csSup_le he ?_)) hd
    rintro _ ⟨⟨V,S⟩,hVS,rfl⟩
    obtain ⟨W,hW,hT⟩ := Finset.mem_biUnion.mp (show (V,S) ∈ candidates from hVS)
    obtain ⟨T,hT',he⟩ := Finset.mem_image.mp hT
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hTe : T = ∅ := by simpa using Finset.mem_powerset.mp hT'
    subst T
    exact div_nonpos_of_nonpos_of_nonneg (by simp)
      (sub_nonneg.mpr (by exact_mod_cast (Finset.mem_filter.mp hW).2.le))
  · simp [Set.not_nonempty_iff_eq_empty.mp he] at hd

private theorem bmsSparseCountLower (t : ℕ) : bmsSparseCountStatement t false := by
  intro h _ H hH hd δ _
  refine ⟨1,by norm_num,?_⟩
  intro n m _ _
  exact bmsHFreeFixedLower_proved h t H (bmsPositiveDensity_hasEdges h t H hd) hH n m

def claim_7 : Prop :=
  bmsSparseCountStatement 2 false

theorem prove_claim_7 : claim_7 := bmsSparseCountLower 2

def claim_8 : Prop :=
  bmsSparseCountStatement 2 true

def claim_51 : Prop :=
  ∀ t : ℕ, 1 ≤ t → bmsSparseCountStatement t false

theorem prove_claim_51 : claim_51 := by
  intro t _
  exact bmsSparseCountLower t

def claim_52 : Prop :=
  ∀ t : ℕ, 1 ≤ t → bmsSparseCountStatement t true

private def bmsFractionTendsZero {h : ℕ} (H : BMSEdges h) (t : ℕ) (m : ℕ → ℕ)
    (E : (n : ℕ) → BMSEdges n → Prop) : Prop :=
  Filter.Tendsto (fun n => (bmsCountFixedEdges H t (m n) (E n) : ℝ) /
    (bmsCountFixedEdges (n := n) H t (m n) : ℝ)) Filter.atTop (nhds 0)

def claim_9 : Prop :=
  ∀ h : ℕ, ∀ H : BMSEdges h, bmsUniformEdges 2 H → 3 ≤ bmsChromatic H → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ → ℕ, (∀ n, m n ≤ n.choose 2) →
      (∀ᶠ (n : ℕ) in Filter.atTop, 0 < bmsCountFixedEdges (n := n) H 2 (m n)) →
      (∀ᶠ (n : ℕ) in Filter.atTop, C*(n:ℝ)^(2-1/bmsDensity H 2) ≤ (m n:ℝ)) →
      bmsFractionTendsZero H 2 m (fun n G => ¬ bmsRemovableToPartite G (bmsChromatic H-1) (δ*m n))

def claim_10 : Prop :=
  ∀ h : ℕ, ∀ H : BMSEdges h, bmsUniformEdges 2 H → 3 ≤ bmsChromatic H → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, m ≤ n.choose 2 →
       C*(n:ℝ)^(2-1/bmsDensity H 2) ≤ (m:ℝ) → (m:ℝ) ≤ (n:ℝ)^2/C →
      let pH := (bmsCountFixedEdges (n := n) H 2 m : ℝ)/(n.choose 2).choose m
      let x := ((bmsChromatic H:ℝ)-2)/((bmsChromatic H:ℝ)-1)
      (x-ε)^m ≤ pH ∧ pH ≤ (x+ε)^m

private lemma bmsDensityTriangle : bmsDensity (bmsAllEdges 3 2) 2 = 2 := by
  classical
  let H := bmsAllEdges 3 2
  let support := ((Finset.univ : Finset (Fin 3)).powerset).filter (fun V => 2 < V.card)
  let candidates := support.biUnion (fun V => (H.filter (fun e => e ⊆ V)).powerset.image (fun S => (V,S)))
  let ρ (P : Finset (Fin 3) × BMSEdges 3) := (P.2.card-1:ℝ)/((P.1.card:ℝ)-2)
  have hH : H.card = 3 := by decide
  have hmem : (Finset.univ,H) ∈ candidates := by
    apply Finset.mem_biUnion.mpr
    refine ⟨Finset.univ,by simp [support],?_⟩
    apply Finset.mem_image.mpr
    exact ⟨H,by simp,rfl⟩
  have h2 : (2:ℝ) ∈ ρ '' (candidates : Set _) := by
    exact ⟨(Finset.univ,H),hmem,by norm_num [ρ,hH]⟩
  change sSup (ρ '' (candidates : Set _)) = 2
  apply le_antisymm _ (le_csSup (candidates.finite_toSet.image ρ).bddAbove h2)
  apply csSup_le ⟨_,h2⟩
  rintro _ ⟨⟨V,S⟩,hS,rfl⟩
  obtain ⟨U,hU,hUS⟩ := Finset.mem_biUnion.mp (show (V,S) ∈ candidates from hS)
  obtain ⟨T,hT,he⟩ := Finset.mem_image.mp hUS
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have hU' : U.card = 3 := by
    have hcard := Finset.card_le_univ U
    have hl := (Finset.mem_filter.mp hU).2
    simp at hcard
    omega
  have hn : T.card ≤ 3 := by
    have hle := Finset.card_le_card ((Finset.mem_powerset.mp hT).trans (Finset.filter_subset _ _))
    exact hle.trans hH.le
  have hn' : (T.card:ℝ) ≤ 3 := by exact_mod_cast hn
  norm_num [ρ,hU']
  linarith

theorem refute_claim_10 : ¬ claim_10 := by
  classical
  intro h
  let H := bmsAllEdges 3 2
  have hχ : bmsChromatic H = 3 := bmsChromaticTriangle
  have hρ : bmsDensity H 2 = 2 := bmsDensityTriangle
  obtain ⟨C,hC,N,h⟩ := h 3 H (Finset.Subset.refl _) (by rw [hχ]) 2 (by norm_num)
  obtain ⟨D,hD⟩ := exists_nat_ge (2*C)
  let M := max 8 (max D N)
  let n := M^4
  let m := 2*M^7
  have hM : 8 ≤ M := le_max_left _ _
  have hMC : 2*C ≤ (M:ℝ) := hD.trans (by exact_mod_cast (le_max_left D N).trans (le_max_right 8 _))
  have hMpos : 0 < M := by omega
  have hNM : N ≤ M := (le_max_right _ _).trans (le_max_right 8 _)
  have hNn : N ≤ n := hNM.trans (by simpa using Nat.pow_le_pow_right hMpos (show 1 ≤ 4 by decide))
  have hm : m ≤ n.choose 2 := by
    have hch := Nat.choose_succ_right_eq n 1
    rw [Nat.choose_one_right, show 1+1 = 2 by decide, Nat.mul_sub_left_distrib, Nat.mul_one] at hch
    have h7 : M^4 ≤ M^7 := Nat.pow_le_pow_right hMpos (by decide)
    have h8 : 8*M^7 ≤ M^8 := by rw [pow_succ,mul_comm 8]; exact Nat.mul_le_mul_left _ hM
    change (n.choose 2)*2 = n*n-n at hch
    have nn : n*n = M^8 := by dsimp [n]; rw [← pow_add]
    rw [nn] at hch
    dsimp [n,m] at *
    omega
  have hnr : (n:ℝ) = (M:ℝ)^4 := by norm_cast
  have hmr : (m:ℝ) = 2*(M:ℝ)^7 := by norm_cast
  have hL : C*(n:ℝ)^(2-1/bmsDensity H 2) ≤ m := by
    rw [hρ,hnr,hmr]
    have he : (((M:ℝ)^4:ℝ)^(2-1/(2:ℝ))) = (M:ℝ)^6 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M)]
      norm_num
    rw [he]
    have hm' : C ≤ 2*(M:ℝ) := by linarith
    calc
      _ ≤ (2*(M:ℝ))*(M:ℝ)^6 := mul_le_mul_of_nonneg_right hm' (by positivity)
      _ = _ := by ring
  have hU : (m:ℝ) ≤ (n:ℝ)^2/C := by
    rw [hmr,hnr]
    apply (le_div_iff₀ hC).mpr
    calc
      _ = (2*C)*(M:ℝ)^7 := by ring
      _ ≤ (M:ℝ)*(M:ℝ)^7 := mul_le_mul_of_nonneg_right hMC (by positivity)
      _ = _ := by ring
  have hl := (h n hNn m hm hL hU).1
  have hp : (bmsCountFixedEdges (n := n) H 2 m : ℝ)/(n.choose 2).choose m ≤ 1 := by
    apply (div_le_iff₀ (show (0:ℝ) < (n.choose 2).choose m by exact_mod_cast Nat.choose_pos hm)).mpr
    rw [one_mul]
    unfold bmsCountFixedEdges
    exact_mod_cast (show (_ : ℕ) ≤ _ by simpa [bmsAllEdges, Finset.card_powersetCard] using
      (Finset.card_filter_le (s := (bmsAllEdges n 2).powersetCard m) (fun G => bmsHFree H G ∧ True)))
  rw [hχ] at hl
  have hstrict : (1:ℝ) < (((3:ℝ)-2)/(3-1)-2)^m := by
    dsimp [m]
    rw [pow_mul]
    exact one_lt_pow₀ (by norm_num) (by positivity)
  exact (not_lt_of_ge (hl.trans hp)) hstrict

def claim_47 : Prop :=
  ∀ h t : ℕ, 2 ≤ t → ∀ H : BMSEdges h, bmsUniformEdges t H → bmsDegreeAtLeastTwo H → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ → ℝ, bmsProbabilities p → (∀ᶠ n in Filter.atTop, C*bmsThreshold H t n ≤ p n) →
      bmsEventAlmostSure (fun n => bmsGraphProb n t (p n) (fun G =>
        (bmsEx H G : ℝ) ≤ (bmsTuran H t+δ)*(p n)*(n.choose t)))

def claim_48 : Prop :=
  ∀ h t : ℕ, 2 ≤ t → ∀ H : BMSEdges h, bmsUniformEdges t H → bmsDegreeAtLeastTwo H → ∀ δ : ℝ, 0 < δ →
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ p : ℕ → ℝ, bmsProbabilities p →
      (∀ᶠ n in Filter.atTop, C*bmsThreshold H t n ≤ p n) →
      ∀ᶠ (n : ℕ) in Filter.atTop, 1-Real.exp (-b*p n*(n:ℝ)^t) ≤ bmsGraphProb n t (p n) (fun G =>
        (bmsEx H G : ℝ) ≤ (bmsTuran H t+δ)*(p n)*(n.choose t))

def claim_50 : Prop :=
  ∀ h : ℕ, ∀ H : BMSEdges h, bmsUniformEdges 2 H → 2 ≤ bmsChromatic H → ∀ δ : ℝ, 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ∀ G : BMSEdges n, bmsUniformEdges 2 G →
      (1-1/((bmsChromatic H:ℝ)-1)-ε)*(n.choose 2) ≤ (G.card : ℝ) →
        bmsRemovableToPartite G (bmsChromatic H-1) (δ*(n:ℝ)^2) ∨
          ε*(n:ℝ)^h ≤ (bmsCopyCount H G : ℝ)

private def bmsTriangleInFour : BMSEdges 4 :=
  bmsCopyEdges (bmsAllEdges 3 2) (Fin.castLEEmb (by decide : 3 ≤ 4))

private lemma bmsChromaticTriangleInFour : bmsChromatic bmsTriangleInFour = 3 := by
  classical
  let inj : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)
  change sInf {k : ℕ | bmsPartite bmsTriangleInFour k} = 3
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨fun v => ⟨v.val%3,by omega⟩,?_⟩
    intro e he v hv w hw hEq
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hw
    apply Fin.ext
    have he' := congrArg Fin.val hEq
    change x.val%3 = y.val%3 at he'
    simpa [Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using he'
  · rintro k ⟨f,hf⟩
    have hc : bmsPartite (bmsAllEdges 3 2) k := by
      refine ⟨f ∘ inj,?_⟩
      intro e he v hv w hw hvw
      have hmem : e.map inj ∈ bmsTriangleInFour := Finset.mem_map.mpr ⟨e,he,rfl⟩
      apply inj.injective
      exact hf (e.map inj) hmem (Finset.mem_map_of_mem inj hv) (Finset.mem_map_of_mem inj hw) hvw
    have hu : bmsChromatic (bmsAllEdges 3 2) ≤ k := Nat.sInf_le hc
    rwa [bmsChromaticTriangle] at hu

theorem refute_claim_50 : ¬ claim_50 := by
  classical
  intro h
  let H := bmsTriangleInFour
  let G := bmsAllEdges 3 2
  have hχ : bmsChromatic H = 3 := bmsChromaticTriangleInFour
  have hH : bmsUniformEdges 2 H := by
    intro e he
    obtain ⟨S,hS,rfl⟩ := Finset.mem_map.mp he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by
      change (S.map (Fin.castLEEmb (by decide : 3 ≤ 4))).card = 2
      rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp hS).2⟩
  have hG : G.card = 3 := by decide
  obtain ⟨ε,hε,h⟩ := h 4 H hH (by rw [hχ]; decide) (1/100) (by norm_num)
  have hlow : (1-1/((bmsChromatic H:ℝ)-1)-ε)*((3:ℕ).choose 2) ≤ (G.card : ℝ) := by
    rw [hχ,hG]
    norm_num
    linarith
  rcases h 3 G (Finset.Subset.refl _) hlow with hp | hc
  · obtain ⟨J,hJG,hcol,hdel⟩ := hp
    rw [hχ] at hcol
    have h0 : (G \ J).card = 0 := by
      have hsmall : (G \ J).card < 1 := by exact_mod_cast hdel.trans_lt (by norm_num : (1/100:ℝ)*3^2 < 1)
      omega
    have hGJ : G ⊆ J := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    have hEq := Finset.Subset.antisymm hJG hGJ
    have hh : bmsChromatic G ≤ 2 := Nat.sInf_le (hEq ▸ hcol)
    change bmsChromatic (bmsAllEdges 3 2) ≤ 2 at hh
    rw [bmsChromaticTriangle] at hh
    omega
  · have h0 : bmsCopyCount H G = 0 := by
      letI : IsEmpty (Fin 4 ↪ Fin 3) := ⟨fun f => by have hb := Fintype.card_le_of_injective f f.injective; simp at hb⟩
      simp [bmsCopyCount]
    rw [h0] at hc
    exact (not_le_of_gt (by positivity : (0:ℝ) < ε*3^4)) hc

private def bmsF5 : BMSEdges 5 := {{0,1,2},{0,1,3},{2,3,4}}

def claim_53 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ → ℕ, (∀ n, m n ≤ n.choose 3) →
    (∀ᶠ (n : ℕ) in Filter.atTop, C*(n:ℝ)^2 ≤ (m n:ℝ)) →
      bmsFractionTendsZero bmsF5 3 m (fun n G => ¬ bmsRemovableToPartite G 3 (δ*m n))

private def bmsLargeFamily {n : ℕ} (α δ : ℝ) : Set (Finset (Fin n)) :=
  {U | (α+δ)*n ≤ (U.card : ℝ)}

def claim_38 : Prop :=
  ∀ (v : ℕ → ℕ) (H : (n : ℕ) → BMSGraph (v n)) (α : ℝ),
    bmsAlphaDense H α ↔ ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ n ≥ N, bmsDense (H n) (bmsLargeFamily α δ) ε

theorem prove_claim_38 : claim_38 := by
  intro v H α
  rfl

def claim_43 : Prop :=
  ∀ n : ℕ, ∀ H H' : BMSGraph n, H' ≤ H → ∀ F : Set (Finset (Fin n)),
    ∀ ε : ℝ, 0 < ε → bmsDense H F (2*ε) → (1-ε)*H.card ≤ (H'.card : ℝ) →
      bmsDense H' F ε

theorem prove_claim_43 : claim_43 := by
  classical
  intro n H H' hsub F ε hε hD he A hA
  let R := H-H'
  have hsum : R+H' = H := tsub_add_cancel_of_le hsub
  have hcard : (R.card:ℝ)+(H'.card:ℝ) = H.card := by
    rw [← Nat.cast_add, ← Multiset.card_add, hsum]
  have hcut : (R.card : ℝ) ≤ ε*H.card := by nlinarith only [he,hcard]
  have hADe := hD A hA
  have hsplit : ((bmsInduced H A).card : ℝ) = (bmsInduced R A).card+(bmsInduced H' A).card := by
    rw [← Nat.cast_add, ← Multiset.card_add]
    congr 1
    unfold bmsInduced
    rw [← Multiset.filter_add, hsum]
  have hb : ((bmsInduced R A).card : ℝ) ≤ R.card := by
    exact_mod_cast Multiset.card_le_card (Multiset.filter_le _ R)
  have hprime : (H'.card:ℝ) ≤ H.card := by exact_mod_cast Multiset.card_le_card hsub
  nlinarith only [hADe,hsplit,hb,hcut,mul_le_mul_of_nonneg_left hprime hε.le]

private noncomputable def bmsRelativeDegree {n : ℕ} (i : ℕ) (H : BMSGraph n)
    (u : Fin n) (U : Finset (Fin n)) : ℕ := by
  classical
  exact (H.filter (fun e => u ∈ e ∧ i ≤ (e ∩ U.erase u).card)).card

private noncomputable def bmsSquareExpectation {n : ℕ} (i : ℕ) (H : BMSGraph n) (q : ℝ) : ℝ := by
  classical
  exact ∑ U ∈ (Finset.univ : Finset (Fin n)).powerset,
    (q^U.card*(1-q)^(n-U.card))*∑ u : Fin n, (bmsRelativeDegree i H u U : ℝ)^2

private def bmsKBounded {v : ℕ → ℕ} (k : ℕ) (H : (n : ℕ) → BMSGraph (v n)) (K : ℝ)
    (p : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i < k → ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℝ, p n ≤ q → q < 1 →
    bmsSquareExpectation i (H n) q ≤ K*q^(2*i)*((H n).card:ℝ)^2/v n

def claim_41 : Prop :=
  ∀ (k : ℕ) (c : ℝ), 0 < c → ∃ K : ℝ, 1 ≤ K ∧
    ∀ (v : ℕ → ℕ) (H : (n : ℕ) → BMSGraph (v n)), (∀ n, 0 < v n) → (∀ n, bmsUniform k (H n)) →
      ∀ p : ℕ → ℝ, (∀ n, 0 < p n ∧ p n < 1) →
        (∀ᶠ n in Filter.atTop, bmsSequenceDegrees k H c p n) → bmsKBounded k H K p

def claim_42 : Prop :=
  ∀ (k : ℕ) (K ε : ℝ), 1 ≤ K → 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ (v : ℕ → ℕ) (H : (n : ℕ) → BMSGraph (v n)), (∀ n, 0 < v n) → (∀ n, bmsUniform k (H n)) →
      ∀ p : ℕ → ℝ, (∀ n, 0 < p n ∧ p n < 1) → bmsKBounded k H K p →
        ∃ N : ℕ, ∀ n ≥ N, ∃ H' : BMSGraph (v n), H' ≤ H n ∧
          (1-ε)*(H n).card ≤ (H'.card : ℝ) ∧ bmsCodegreeBound k H' c (p n)

private noncomputable def bmsDegree {n : ℕ} (H : BMSGraph n) (T : Finset (Fin n)) : ℕ := by
  classical
  exact (H.filter (fun e => T ⊆ e)).card

private noncomputable def bmsHighestDegreeMember {n : ℕ} (rank : Fin n ≃ Fin n)
    (H : BMSGraph n) (V : Finset (Fin n)) (hne : V.Nonempty) : {u // u ∈ V} := by
  classical
  let w (u : Fin n) := bmsDegree (bmsInduced H V) {u}
  let M := V.filter (fun u => w u = V.sup w)
  have hm : M.Nonempty := by
    obtain ⟨u,hu,he⟩ := Finset.exists_mem_eq_sup V hne w
    exact ⟨u,Finset.mem_filter.mpr ⟨hu,he.symm⟩⟩
  have hm' : (M.map rank.toEmbedding).Nonempty := hm.map
  let a := (M.map rank.toEmbedding).min' hm'
  refine ⟨rank.symm a,?_⟩
  obtain ⟨u,hu,he⟩ := Finset.mem_map.mp (Finset.min'_mem _ hm')
  have eq : rank u = a := he
  rw [← eq, Equiv.symm_apply_apply]
  exact (Finset.mem_filter.mp hu).1

private noncomputable def bmsHighestDegree {n : ℕ} (rank : Fin n ≃ Fin n)
    (H : BMSGraph n) (V : Finset (Fin n)) (hne : V.Nonempty) : Fin n :=
  (bmsHighestDegreeMember rank H V hne).val

private lemma bmsHighestDegree_mem {n : ℕ} (rank : Fin n ≃ Fin n)
    (H : BMSGraph n) (V : Finset (Fin n)) (hne : V.Nonempty) :
    bmsHighestDegree rank H V hne ∈ V := by
  exact (bmsHighestDegreeMember rank H V hne).property

private noncomputable def bmsScan {n : ℕ} (rank : Fin n ≃ Fin n) (H : BMSGraph n)
    (I : Finset (Fin n)) : ℕ → Finset (Fin n) → Option (Fin n × Finset (Fin n))
  | 0, _ => none
  | t+1, V => by
    classical
    exact if hV : V.Nonempty then
      let u := bmsHighestDegree rank H V hV
      if u ∈ I then some (u,{u}) else
        (bmsScan rank H I t (V.erase u)).map (fun (v,W) => (v,insert u W))
      else none

private lemma bmsScan_succ {n : ℕ} (rank : Fin n ≃ Fin n) (H : BMSGraph n)
    (I : Finset (Fin n)) (b : ℕ) (V : Finset (Fin n)) (hV : V.Nonempty) :
    bmsScan rank H I (b+1) V =
      let v := bmsHighestDegree rank H V hV
      if v ∈ I then some (v,{v}) else
        (bmsScan rank H I b (V.erase v)).map (fun (u,W) => (u,insert v W)) := by
  classical
  simp [bmsScan,hV]

private noncomputable def bmsLink {n : ℕ} (H : BMSGraph n) (u : Fin n) : BMSGraph n := by
  classical
  exact (H.filter (fun e => u ∈ e)).map (fun e => e.erase u)

private noncomputable def bmsAfterRemoval {n : ℕ} (V' : Finset (Fin n)) (H J : BMSGraph n)
    (i : ℕ) (cap : ℕ → ℝ) : BMSGraph n := by
  classical
  exact H.filter fun e => e ⊆ V' ∧
    ∀ T ⊆ e, 1 ≤ T.card → T.card ≤ i → (bmsDegree J T : ℝ) < cap T.card/2

private structure BMSScytheOutput (n : ℕ) where
  vertices : Finset (Fin n)
  fingerprint : Finset (Fin n)
  output : BMSGraph n

private noncomputable def bmsScytheLoop {n : ℕ} (i : ℕ) (rank : Fin n ≃ Fin n)
    (I : Finset (Fin n)) (cap : ℕ → ℝ) :
    ℕ → Finset (Fin n) → BMSGraph n → BMSGraph n → BMSScytheOutput n
  | 0, V, _, J => ⟨V,∅,J⟩
  | b+1, V, H, J => by
    classical
    exact match bmsScan rank H I V.card V with
    | none => ⟨∅,∅,0⟩
    | some (u,W) =>
      let V' := V \ W
      let J' := J+bmsLink H u
      let H' := bmsAfterRemoval V' H J' i cap
      let out := bmsScytheLoop i rank I cap b V' H' J'
      {out with fingerprint := insert u out.fingerprint}

private noncomputable def bmsScythe {n : ℕ} (i b : ℕ) (rank : Fin n ≃ Fin n)
    (H : BMSGraph n) (I : Finset (Fin n)) (cap : ℕ → ℝ) : BMSScytheOutput n :=
  bmsScytheLoop i rank I cap b Finset.univ H 0

private noncomputable def bmsCap {n : ℕ} (H : BMSGraph n) (k i : ℕ) (p : ℝ) : ℕ → ℝ :=
  bmsStageDegreeBound (fun l => bmsMaximumDegree H l) p (k-i)

private lemma bmsLink_uniform {n i : ℕ} (H : BMSGraph n) (u : Fin n) (hH : bmsUniform (i+1) H) :
    bmsUniform i (bmsLink H u) := by
  classical
  intro e he
  obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.mp he
  obtain ⟨hm,hu⟩ := Multiset.mem_filter.mp hf
  rw [Finset.card_erase_of_mem hu, hH _ hm, Nat.add_sub_cancel]

private lemma bmsLink_independent {n : ℕ} (H : BMSGraph n) (u : Fin n) (I : Finset (Fin n))
    (hI : bmsIndependent H I) (hu : u ∈ I) : bmsIndependent (bmsLink H u) I := by
  classical
  intro e he hf
  obtain ⟨f,hf',rfl⟩ := Multiset.mem_map.mp he
  obtain ⟨hm,hu'⟩ := Multiset.mem_filter.mp hf'
  apply hI f hm
  rw [← Finset.insert_erase hu']
  exact Finset.insert_subset_iff.mpr ⟨hu,hf⟩

private lemma bmsScan_some {n : ℕ} (rank : Fin n ≃ Fin n) (H : BMSGraph n)
    (I : Finset (Fin n)) (b : ℕ) (V : Finset (Fin n)) (u : Fin n) (W : Finset (Fin n))
    (h : bmsScan rank H I b V = some (u,W)) : u ∈ W ∧ W ⊆ V ∧ W ∩ I = {u} := by
  classical
  induction b generalizing V W u with
  | zero => simp [bmsScan] at h
  | succ b ih =>
    by_cases hV : V.Nonempty
    · let v := bmsHighestDegree rank H V hV
      have hv := bmsHighestDegree_mem rank H V hV
      have hs : bmsScan rank H I (b+1) V = (if v ∈ I then some (v,{v}) else
        (bmsScan rank H I b (V.erase v)).map (fun (u,W) => (u,insert v W))) := bmsScan_succ rank H I b V hV
      rw [hs] at h
      by_cases hvI : v ∈ I
      · have he : (v,({v}:Finset (Fin n))) = (u,W) := by
          simpa [hvI] using h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact ⟨by simp,Finset.singleton_subset_iff.mpr hv,by simp [hvI]⟩
      · cases hx : bmsScan rank H I b (V.erase v) with
        | none => simp [hvI,hx] at h
        | some q =>
          obtain ⟨a,B⟩ := q
          have he : a = u ∧ insert v B = W := by simpa [hvI,hx] using h
          obtain ⟨rfl,rfl⟩ := he
          obtain ⟨ha,hB,hint⟩ := ih _ _ _ hx
          refine ⟨Finset.mem_insert_of_mem ha, Finset.insert_subset_iff.mpr ⟨hv,hB.trans (Finset.erase_subset _ _)⟩, ?_⟩
          simpa [Finset.insert_inter_of_notMem,hvI] using hint
    · simp [bmsScan,hV] at h

private lemma bmsScan_none {n : ℕ} (rank : Fin n ≃ Fin n) (H : BMSGraph n)
    (I : Finset (Fin n)) (b : ℕ) (V : Finset (Fin n)) (hb : V.card ≤ b)
    (h : bmsScan rank H I b V = none) : V ∩ I = ∅ := by
  classical
  induction b generalizing V with
  | zero => simp [Finset.card_eq_zero.mp (by omega : V.card = 0)]
  | succ b ih =>
    by_cases hV : V.Nonempty
    · let v := bmsHighestDegree rank H V hV
      have hv := bmsHighestDegree_mem rank H V hV
      have hs : bmsScan rank H I (b+1) V = (if v ∈ I then some (v,{v}) else
        (bmsScan rank H I b (V.erase v)).map (fun (u,W) => (u,insert v W))) := bmsScan_succ rank H I b V hV
      rw [hs] at h
      by_cases hvI : v ∈ I
      · simp [hvI] at h
      · have he : bmsScan rank H I b (V.erase v) = none := by simpa [hvI] using h
        have hh := ih (V.erase v) (by rw [Finset.card_erase_of_mem hv]; omega) he
        rwa [Finset.erase_inter,Finset.erase_eq_of_notMem (fun hv' => hvI (Finset.mem_inter.mp hv').2)] at hh
    · simp [Finset.not_nonempty_iff_eq_empty.mp hV]

private lemma bmsScan_consistent {n : ℕ} (rank : Fin n ≃ Fin n) (H : BMSGraph n)
    (I I' : Finset (Fin n)) (b : ℕ) (V : Finset (Fin n)) (u u' : Fin n) (W W' : Finset (Fin n))
    (h : bmsScan rank H I b V = some (u,W)) (h' : bmsScan rank H I' b V = some (u',W'))
    (hu : u ∈ I') (hu' : u' ∈ I) : (u,W) = (u',W') := by
  classical
  induction b generalizing V u u' W W' with
  | zero => simp [bmsScan] at h
  | succ b ih =>
    by_cases hV : V.Nonempty
    · let v := bmsHighestDegree rank H V hV
      have hs (J : Finset (Fin n)) : bmsScan rank H J (b+1) V = (if v ∈ J then some (v,{v}) else
        (bmsScan rank H J b (V.erase v)).map (fun (u,W) => (u,insert v W))) := bmsScan_succ rank H J b V hV
      rw [hs] at h h'
      by_cases hv : v ∈ I
      · have he : (v,({v}:Finset (Fin n))) = (u,W) := by simpa [hv] using h
        have hvu : v = u := congrArg Prod.fst he
        have hv' : v ∈ I' := by rw [hvu]; exact hu
        exact he.symm.trans (by simpa [hv'] using h')
      · by_cases hv' : v ∈ I'
        · have he : (v,({v}:Finset (Fin n))) = (u',W') := by simpa [hv'] using h'
          have hvu : v = u' := congrArg Prod.fst he
          exact (hv (by rw [hvu]; exact hu')).elim
        · cases h₁ : bmsScan rank H I b (V.erase v) with
          | none => simp [hv,h₁] at h
          | some A =>
            cases h₂ : bmsScan rank H I' b (V.erase v) with
            | none => simp [hv',h₂] at h'
            | some B =>
              obtain ⟨a,S⟩ := A
              obtain ⟨b',T⟩ := B
              have he : a = u ∧ insert v S = W := by simpa [hv,h₁] using h
              have he' : b' = u' ∧ insert v T = W' := by simpa [hv',h₂] using h'
              obtain ⟨rfl,rfl⟩ := he
              obtain ⟨rfl,rfl⟩ := he'
              exact congrArg (fun q : Fin n × Finset (Fin n) => (q.1,insert v q.2))
                (ih (V.erase v) a b' S T h₁ h₂ hu hu')
    · simp [bmsScan,hV] at h

private lemma bmsScytheLoop_invariants {n : ℕ} (i : ℕ) (rank : Fin n ≃ Fin n)
    (I : Finset (Fin n)) (cap : ℕ → ℝ) (b : ℕ) (V : Finset (Fin n)) (H J : BMSGraph n)
    (hH : bmsUniform (i+1) H) (hJ : bmsUniform i J) (hIH : bmsIndependent H I) (hIJ : bmsIndependent J I) :
    let out := bmsScytheLoop i rank I cap b V H J
    bmsUniform i out.output ∧ bmsIndependent out.output I ∧
      out.fingerprint ⊆ I ∧ V ∩ I ⊆ out.vertices ∪ out.fingerprint := by
  classical
  dsimp only
  induction b generalizing V H J with
  | zero => exact ⟨hJ,hIJ,Finset.empty_subset _,by simp [bmsScytheLoop]⟩
  | succ b ih =>
    cases hscan : bmsScan rank H I V.card V with
    | none =>
      have h0 := bmsScan_none rank H I _ V le_rfl hscan
      simp [bmsScytheLoop,hscan,bmsUniform,bmsIndependent,h0]
    | some q =>
      obtain ⟨u,W⟩ := q
      obtain ⟨hu,hW,hWI⟩ := bmsScan_some rank H I V.card V u W hscan
      have huI : u ∈ I := (Finset.mem_inter.mp (hWI.symm ▸ Finset.mem_singleton_self u)).2
      let V' := V \ W
      let J' := J+bmsLink H u
      let H' := bmsAfterRemoval V' H J' i cap
      have hJ' : bmsUniform i J' := by
        intro e he
        rcases Multiset.mem_add.mp he with h | h
        · exact hJ _ h
        · exact bmsLink_uniform H u hH _ h
      have hIJ' : bmsIndependent J' I := by
        intro e he
        rcases Multiset.mem_add.mp he with h | h
        · exact hIJ _ h
        · exact bmsLink_independent H u I hIH huI _ h
      have hsub : H' ≤ H := Multiset.filter_le _ _
      obtain ⟨hOut,hInd,hFp,hInc⟩ := ih V' H' J' (fun e he => hH e (Multiset.mem_of_le hsub he)) hJ'
        (fun e he => hIH e (Multiset.mem_of_le hsub he)) hIJ'
      simp only [bmsScytheLoop,hscan]
      exact ⟨hOut,hInd,Finset.insert_subset_iff.mpr ⟨huI,hFp⟩,fun v hv => by
        obtain ⟨hvV,hvI⟩ := Finset.mem_inter.mp hv
        by_cases hvW : v ∈ W
        · have hEq : v = u := Finset.mem_singleton.mp (hWI ▸ Finset.mem_inter.mpr ⟨hvW,hvI⟩)
          subst v
          exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · have h' := hInc (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvV,hvW⟩,hvI⟩)
          rcases Finset.mem_union.mp h' with hvA | hvB
          · exact Finset.mem_union_left _ hvA
          · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hvB)⟩

def claim_21 : Prop :=
  ∀ n i b : ℕ, 1 ≤ i → ∀ rank : Fin n ≃ Fin n, ∀ H : BMSGraph n, bmsUniform (i+1) H →
    ∀ cap : ℕ → ℝ, ∀ I : Finset (Fin n), bmsIndependent H I →
      let out := bmsScythe i b rank H I cap
      bmsUniform i out.output ∧ bmsIndependent out.output I ∧
        out.fingerprint ⊆ I ∧ I ⊆ out.vertices ∪ out.fingerprint

theorem prove_claim_21 : claim_21 := by
  intro n i b _ rank H hH cap I hI
  have hi := bmsScytheLoop_invariants i rank I cap b Finset.univ H 0 hH
    (by simp [bmsUniform]) hI (bmsZeroIndependent n I)
  simpa [bmsScythe] using hi

def claim_23 : Prop :=
  ∀ n i b : ℕ, 1 ≤ i → ∀ rank : Fin n ≃ Fin n, ∀ H : BMSGraph n, bmsUniform (i+1) H →
    ∀ cap : ℕ → ℝ, ∀ I I' : Finset (Fin n), bmsIndependent H I → bmsIndependent H I' →
      let out := bmsScythe i b rank H I cap
      let out' := bmsScythe i b rank H I' cap
      out.fingerprint ⊆ I' → out'.fingerprint ⊆ I → out = out'

private lemma bmsScytheLoop_consistent {n : ℕ} (i : ℕ) (rank : Fin n ≃ Fin n)
    (I I' : Finset (Fin n)) (cap : ℕ → ℝ) (b : ℕ) (V : Finset (Fin n)) (H J : BMSGraph n) :
    let out := bmsScytheLoop i rank I cap b V H J
    let out' := bmsScytheLoop i rank I' cap b V H J
    out.fingerprint ⊆ I' → out'.fingerprint ⊆ I → out = out' := by
  classical
  dsimp only
  induction b generalizing V H J with
  | zero => intro _ _; rfl
  | succ b ih =>
    cases h : bmsScan rank H I V.card V with
    | none =>
      cases h' : bmsScan rank H I' V.card V with
      | none => simp [bmsScytheLoop,h,h']
      | some u' =>
        obtain ⟨u,W⟩ := u'
        obtain ⟨hu,hW,_⟩ := bmsScan_some rank H I' _ V u W h'
        have hx := bmsScan_none rank H I _ V le_rfl h
        simp only [bmsScytheLoop,h,h']
        intro _ hs
        have huI := hs (Finset.mem_insert_self _ _)
        exact (Finset.notMem_empty u (hx ▸ Finset.mem_inter.mpr ⟨hW hu,huI⟩)).elim
    | some u =>
      obtain ⟨u,W⟩ := u
      cases h' : bmsScan rank H I' V.card V with
      | none =>
        obtain ⟨hu,hW,_⟩ := bmsScan_some rank H I _ V u W h
        have hx := bmsScan_none rank H I' _ V le_rfl h'
        simp only [bmsScytheLoop,h,h']
        intro hs _
        have huI := hs (Finset.mem_insert_self _ _)
        exact (Finset.notMem_empty u (hx ▸ Finset.mem_inter.mpr ⟨hW hu,huI⟩)).elim
      | some u' =>
        obtain ⟨u',W'⟩ := u'
        intro ha hb
        simp only [bmsScytheLoop,h,h'] at ha hb
        have he := bmsScan_consistent rank H I I' V.card V u u' W W' h h'
          (ha (Finset.mem_insert_self _ _)) (hb (Finset.mem_insert_self _ _))
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        simp only [bmsScytheLoop,h,h']
        let J' := J+bmsLink H u
        let V' := V \ W
        let H' := bmsAfterRemoval V' H J' i cap
        exact congrArg (fun out : BMSScytheOutput n => {out with fingerprint := insert u out.fingerprint})
          (ih V' H' J' (fun _ hm => ha (Finset.mem_insert_of_mem hm)) (fun _ hm => hb (Finset.mem_insert_of_mem hm)))

theorem prove_claim_23 : claim_23 := by
  intro n i b _ rank H _ cap I I' _ _
  exact bmsScytheLoop_consistent i rank I I' cap b Finset.univ H 0

def claim_22 : Prop :=
  ∀ n i b : ℕ, 1 ≤ i → ∀ rank : Fin n ≃ Fin n, ∀ H : BMSGraph n, bmsUniform (i+1) H →
    ∀ cap : ℕ → ℝ, ∀ I I' : Finset (Fin n), bmsIndependent H I → bmsIndependent H I' →
      let out := bmsScythe i b rank H I cap
      let out' := bmsScythe i b rank H I' cap
      out.fingerprint = out'.fingerprint → out.output = out'.output ∧ out.vertices = out'.vertices

theorem prove_claim_22 : claim_22 := by
  intro n i b hi rank H hH cap I I' hI hI'
  dsimp only
  intro he
  have ha := (prove_claim_21 n i b hi rank H hH cap I hI).2.2.1
  have hb := (prove_claim_21 n i b hi rank H hH cap I' hI').2.2.1
  have h := prove_claim_23 n i b hi rank H hH cap I I' hI hI' (he.symm ▸ hb) (he ▸ ha)
  exact ⟨congrArg BMSScytheOutput.output h,congrArg BMSScytheOutput.vertices h⟩

def claim_24 : Prop :=
  ∀ n k i l b : ℕ, 1 ≤ i → i < k → 1 ≤ l → l ≤ i → ∀ rank : Fin n ≃ Fin n,
    ∀ H Q : BMSGraph n, bmsUniform (i+1) Q → ∀ p : ℝ, 0 < p → p < 1 → (b:ℝ) = p*n →
      ∀ I : Finset (Fin n), bmsIndependent Q I →
      (bmsMaximumDegree Q (l+1) : ℝ) ≤ bmsCap H k (i+1) p (l+1) →
      let out := bmsScythe i b rank Q I (bmsCap H k i p)
      (bmsMaximumDegree out.output l : ℝ) ≤ bmsCap H k i p l

private noncomputable def bmsCi (k i : ℕ) (c : ℝ) : ℝ := (c*k*2^(k+1))^((i:ℝ)-k)

def claim_27 : Prop :=
  ∀ n k i b : ℕ, 0 < n → 1 ≤ i → i < k → ∀ rank : Fin n ≃ Fin n,
    ∀ H Q : BMSGraph n, bmsUniform k H → bmsUniform (i+1) Q → ∀ c p : ℝ, 1 ≤ c → 0 < p → p < 1 →
      (b:ℝ) = p*n → bmsCodegreeBound k H c p → ∀ I : Finset (Fin n), bmsIndependent Q I →
      bmsCi k (i+1) c * p^(k-(i+1))*H.card ≤ (Q.card:ℝ) →
      (∀ l : ℕ, 1 ≤ l → l ≤ i+1 → (bmsMaximumDegree Q l : ℝ) ≤ bmsCap H k (i+1) p l) →
      let out := bmsScythe i b rank Q I (bmsCap H k i p)
      ((p/(c*2^(k+1)*k))*Q.card ≤ (out.output.card:ℝ) ∧
        bmsCi k i c*p^(k-i)*H.card ≤ (p/(c*2^(k+1)*k))*Q.card) ∨
        (out.vertices.card : ℝ) ≤ (1-bmsCi k i c)*n

private lemma bmsDegree_add_readback {n : ℕ} (J K : BMSGraph n) (T : Finset (Fin n)) :
    bmsDegree (J+K) T = bmsDegree J T+bmsDegree K T := by
  simp [bmsDegree, Multiset.filter_add]

private lemma bmsDegree_le_max_readback {n : ℕ} (Q : BMSGraph n) (T : Finset (Fin n)) :
    bmsDegree Q T ≤ bmsMaximumDegree Q T.card := by
  classical
  unfold bmsMaximumDegree bmsDegree
  exact Finset.le_sup (f := fun I : Finset (Fin n) => (Q.filter (fun e => I ⊆ e)).card)
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, rfl⟩)

private lemma bmsLink_degree_le_readback {n : ℕ} {H Q : BMSGraph n}
    (sub : H ≤ Q) (u : Fin n) (T : Finset (Fin n)) :
    bmsDegree (bmsLink H u) T ≤ bmsMaximumDegree Q (T.card+1) := by
  classical
  unfold bmsDegree bmsLink
  rw [Multiset.filter_map, Multiset.card_map]
  by_cases hu : u ∈ T
  · have hfilter : ((H.filter (fun e => u ∈ e)).filter
          ((fun e => T ⊆ e) ∘ (fun e => e.erase u))) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro e _ h
      exact Finset.notMem_erase u e (h hu)
    rw [hfilter, Multiset.card_zero]
    exact Nat.zero_le _
  · have hfiltered : ((H.filter (fun e => u ∈ e)).filter
          ((fun e => T ⊆ e) ∘ (fun e => e.erase u))) ≤
          Q.filter (fun e => insert u T ⊆ e) := by
      apply Multiset.le_filter.mpr
      refine ⟨(Multiset.filter_le _ _).trans ((Multiset.filter_le _ _).trans sub), ?_⟩
      intro e he
      obtain ⟨heU, heT⟩ := Multiset.mem_filter.mp he
      exact Finset.insert_subset_iff.mpr
        ⟨(Multiset.mem_filter.mp heU).2, heT.trans (Finset.erase_subset u e)⟩
    have hmax := bmsDegree_le_max_readback Q (insert u T)
    rw [Finset.card_insert_of_notMem hu] at hmax
    exact (Multiset.card_le_card hfiltered).trans hmax

private lemma bmsLink_degree_zero_readback {n : ℕ} (H : BMSGraph n) (u : Fin n)
    (T : Finset (Fin n)) (hexclude : ∀ e ∈ H, ¬ T ⊆ e) :
    bmsDegree (bmsLink H u) T = 0 := by
  classical
  unfold bmsDegree bmsLink
  rw [Multiset.filter_map, Multiset.card_map]
  have hfilter : ((H.filter (fun e => u ∈ e)).filter
          ((fun e => T ⊆ e) ∘ (fun e => e.erase u))) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro e he h
    exact hexclude e (Multiset.mem_filter.mp he).1 (h.trans (Finset.erase_subset u e))
  rw [hfilter, Multiset.card_zero]

private lemma bmsScytheLoop_degree_readback {n : ℕ} (i b : ℕ) (rank : Fin n ≃ Fin n)
    (I : Finset (Fin n)) (cap : ℕ → ℝ) (Q : BMSGraph n) (T : Finset (Fin n))
    (hT : 1 ≤ T.card) (hTi : T.card ≤ i)
    (hmax : (bmsMaximumDegree Q (T.card+1) : ℝ) ≤ cap T.card/2)
    (V : Finset (Fin n)) (H J : BMSGraph n) (hHQ : H ≤ Q)
    (hJ : (bmsDegree J T : ℝ) ≤ cap T.card)
    (hH : cap T.card/2 < (bmsDegree J T : ℝ) → ∀ e ∈ H, ¬ T ⊆ e) :
    (bmsDegree (bmsScytheLoop i rank I cap b V H J).output T : ℝ) ≤ cap T.card := by
  classical
  induction b generalizing V H J with
  | zero => exact hJ
  | succ b ih =>
    cases hscan : bmsScan rank H I V.card V with
    | none =>
      simp only [bmsScytheLoop, hscan, bmsDegree, Multiset.filter_zero,
        Multiset.card_zero, Nat.cast_zero]
      exact (Nat.cast_nonneg (bmsDegree J T)).trans hJ
    | some chosen =>
      obtain ⟨u,W⟩ := chosen
      let V' := V \ W
      let J' := J+bmsLink H u
      let H' := bmsAfterRemoval V' H J' i cap
      have hJ' : (bmsDegree J' T : ℝ) ≤ cap T.card := by
        dsimp only [J']
        rw [bmsDegree_add_readback, Nat.cast_add]
        by_cases hbelow : (bmsDegree J T : ℝ) ≤ cap T.card/2
        · have hlink : (bmsDegree (bmsLink H u) T : ℝ) ≤ bmsMaximumDegree Q (T.card+1) := by
            exact_mod_cast bmsLink_degree_le_readback hHQ u T
          linarith [hlink.trans hmax]
        · rw [bmsLink_degree_zero_readback H u T (hH (lt_of_not_ge hbelow)), Nat.cast_zero, add_zero]
          exact hJ
      have hH' : cap T.card/2 < (bmsDegree J' T : ℝ) → ∀ e ∈ H', ¬ T ⊆ e := by
        intro h e he hTe
        have hbound := (Multiset.mem_filter.mp he).2.2 T hTe hT hTi
        exact (not_lt_of_ge h.le) hbound
      have hH'Q : H' ≤ Q := (Multiset.filter_le _ _).trans hHQ
      simpa only [bmsScytheLoop, hscan, V', J', H'] using ih V' H' J' hH'Q hJ' hH'

theorem prove_claim_24 : claim_24 := by
  classical
  intro n k i l b _ hik hl hli rank H Q _ p _ _ _ I _ hmax
  let cap := bmsCap H k i p
  have hdouble : 2*bmsCap H k (i+1) p (l+1) ≤ cap l := by
    have hsteps : k-i = (k-(i+1))+1 := by omega
    dsimp only [cap, bmsCap]
    rw [hsteps, bmsStageDegreeBound]
    exact le_max_left _ _
  have hn : 0 ≤ cap l := by
    have hh : 0 ≤ (bmsMaximumDegree Q (l+1) : ℝ) := Nat.cast_nonneg _
    linarith [hh.trans hmax]
  have hdeg (T : Finset (Fin n)) (hT : T.card = l) :
      (bmsDegree (bmsScythe i b rank Q I cap).output T : ℝ) ≤ cap l := by
    have hmaxT : (bmsMaximumDegree Q (T.card+1) : ℝ) ≤ cap T.card/2 := by
      rw [hT]
      linarith
    have hJ : (bmsDegree (0 : BMSGraph n) T : ℝ) ≤ cap T.card := by
      simpa [bmsDegree, hT] using hn
    have hH : cap T.card/2 < (bmsDegree (0 : BMSGraph n) T : ℝ) → ∀ e ∈ Q, ¬ T ⊆ e := by
      have : 0 ≤ cap T.card/2 := by rw [hT]; positivity
      simp [bmsDegree, not_lt_of_ge this]
    have h := bmsScytheLoop_degree_readback i b rank I cap Q T (hT ▸ hl) (hT ▸ hli)
      hmaxT Finset.univ Q 0 le_rfl hJ hH
    simpa only [bmsScythe, hT] using h
  dsimp only
  unfold bmsMaximumDegree
  apply Finset.sup_induction (p := fun (d : ℕ) => (d : ℝ) ≤ cap l)
  · simpa [cap] using hn
  · intro a ha b hb
    simpa [Nat.cast_max] using max_le ha hb
  · intro T hT
    exact hdeg T (Finset.mem_powersetCard.mp hT).2

private lemma bmsDegree_mono39 {n : ℕ} {J K : BMSGraph n} (h : J ≤ K) (T : Finset (Fin n)) :
    bmsDegree J T ≤ bmsDegree K T := by
  classical
  unfold bmsDegree
  exact Multiset.card_le_card (Multiset.filter_le_filter _ h)

private lemma bmsDegree_cons39 {n : ℕ} (H : BMSGraph n) (e T : Finset (Fin n)) :
    bmsDegree (e ::ₘ H) T = (if T ⊆ e then 1 else 0) + bmsDegree H T := by
  classical
  by_cases h : T ⊆ e <;> simp [bmsDegree, h, Nat.add_comm]

private lemma bmsVertexDegreeSum39 {n r : ℕ} (H : BMSGraph n) (hH : bmsUniform r H) :
    ∑ v : Fin n, bmsDegree H {v} = r * H.card := by
  classical
  induction H using Multiset.induction_on with
  | empty => simp [bmsDegree]
  | cons e H ih =>
    simp only [bmsDegree_cons39, Finset.singleton_subset_iff, Finset.sum_add_distrib]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hr : bmsUniform r H := fun f hf => hH f (Multiset.mem_cons_of_mem hf)
    rw [hH e (Multiset.mem_cons_self _ _), ih hr, Multiset.card_cons, Nat.mul_succ, add_comm]
    rfl

private lemma bmsSupportDegreeSum39 {n i : ℕ} (H : BMSGraph n) (hH : bmsUniform i H)
    (S : Finset (Finset (Fin n))) :
    ∑ T ∈ S, bmsDegree H T ≤ 2^i * H.card := by
  classical
  induction H using Multiset.induction_on with
  | empty => simp [bmsDegree]
  | cons e H ih =>
    simp only [bmsDegree_cons39, Finset.sum_add_distrib, Finset.sum_boole, Multiset.card_cons,
      Nat.mul_succ]
    have hsum : (S.filter (fun T => T ⊆ e)).card ≤ 2^i := by
      rw [← hH e (Multiset.mem_cons_self _ _), ← Finset.card_powerset]
      apply Finset.card_le_card
      intro T hT
      exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hT).2
    exact (add_le_add hsum (ih (fun f hf => hH f (Multiset.mem_cons_of_mem hf)))).trans_eq (add_comm _ _)

private lemma bmsHighestDegree_max39 {n : ℕ} (rank : Fin n ≃ Fin n) (H : BMSGraph n)
    (V : Finset (Fin n)) (hne : V.Nonempty) :
    bmsDegree (bmsInduced H V) {bmsHighestDegree rank H V hne} =
      V.sup (fun v => bmsDegree (bmsInduced H V) {v}) := by
  classical
  let f (v : Fin n) := bmsDegree (bmsInduced H V) {v}
  let M := V.filter (fun v => f v = V.sup f)
  have hm : M.Nonempty := by
    obtain ⟨v,hv,hEq⟩ := Finset.exists_mem_eq_sup V hne f
    exact ⟨v,Finset.mem_filter.mpr ⟨hv,hEq.symm⟩⟩
  let a := (M.map rank.toEmbedding).min' hm.map
  change f (rank.symm a) = V.sup f
  obtain ⟨u, hu, hEq⟩ := Finset.mem_map.mp (Finset.min'_mem (M.map rank.toEmbedding) hm.map)
  change rank u = a at hEq
  rw [← hEq, Equiv.symm_apply_apply]
  exact (Finset.mem_filter.mp hu).2

private lemma bmsScan_max39 {n : ℕ} (rank : Fin n ≃ Fin n) (H : BMSGraph n)
    (I : Finset (Fin n)) (b : ℕ) (V : Finset (Fin n)) (u : Fin n) (W : Finset (Fin n))
    (h : bmsScan rank H I b V = some (u,W)) :
    ∀ v ∈ insert u (V \ W),
      bmsDegree (bmsInduced H (insert u (V \ W))) {v} ≤ bmsDegree H {u} := by
  classical
  induction b generalizing V u W with
  | zero => simp [bmsScan] at h
  | succ b ih =>
    by_cases hV : V.Nonempty
    · let x := bmsHighestDegree rank H V hV
      have hx : x ∈ V := bmsHighestDegree_mem rank H V hV
      have hstep : bmsScan rank H I (b+1) V = (if x ∈ I then some (x,{x}) else
        (bmsScan rank H I b (V.erase x)).map (fun (u,W) => (u,insert x W))) := bmsScan_succ rank H I b V hV
      rw [hstep] at h
      by_cases hxI : x ∈ I
      · have he : x = u ∧ ({x} : Finset (Fin n)) = W := by simpa [hxI] using h
        obtain ⟨rfl,rfl⟩ := he
        have hV' : insert x (V \ ({x} : Finset (Fin n))) = V := by
          ext v
          by_cases hv : v = x <;> simp [hv,hx]
        rw [hV']
        intro v hv
        have hvmax : bmsDegree (bmsInduced H V) {v} ≤ bmsDegree (bmsInduced H V) {x} := by
          rw [bmsHighestDegree_max39 rank H V hV]
          exact Finset.le_sup (f := fun y => bmsDegree (bmsInduced H V) {y}) hv
        exact hvmax.trans (bmsDegree_mono39 (Multiset.filter_le _ _) _)
      · cases hs : bmsScan rank H I b (V.erase x) with
        | none => simp [hxI,hs] at h
        | some out =>
          obtain ⟨u', W'⟩ := out
          have he : u' = u ∧ insert x W' = W := by simpa [hxI,hs] using h
          obtain ⟨rfl,rfl⟩ := he
          have hS : V \ insert x W' = V.erase x \ W' := by
            ext v
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
            tauto
          rw [hS]
          exact ih _ _ _ hs
    · simp [bmsScan,hV] at h

private lemma bmsLink_card39 {n : ℕ} (H : BMSGraph n) (u : Fin n) :
    (bmsLink H u).card = bmsDegree H {u} := by
  simp [bmsLink,bmsDegree]

private lemma bmsLink_average39 {n i : ℕ} (H R : BMSGraph n) (S : Finset (Fin n)) (u : Fin n)
    (hR : R ≤ bmsInduced H S) (hr : bmsUniform (i+1) R)
    (hmax : ∀ v ∈ S, bmsDegree (bmsInduced H S) {v} ≤ bmsDegree H {u}) :
    (i+1)*R.card ≤ n * (bmsLink H u).card := by
  classical
  rw [← bmsVertexDegreeSum39 R hr, bmsLink_card39]
  calc
    _ ≤ ∑ _ : Fin n, bmsDegree H {u} := by
      apply Finset.sum_le_sum
      intro v _
      apply (bmsDegree_mono39 hR {v}).trans
      by_cases hv : v ∈ S
      · exact hmax v hv
      · have hzero : bmsDegree (bmsInduced H S) {v} = 0 := by
          unfold bmsDegree bmsInduced
          suffices h : ((H.filter (fun e => e ⊆ S)).filter
            (fun e => ({v} : Finset (Fin n)) ⊆ e)) = 0 by rw [h, Multiset.card_zero]
          apply Multiset.filter_eq_nil.mpr
          intro e he hb
          exact hv ((Multiset.mem_filter.mp he).2 (Finset.singleton_subset_iff.mp hb))
        rw [hzero]; exact Nat.zero_le _
    _ = _ := by simp

private def bmsClean39 {n : ℕ} (i : ℕ) (cap : ℕ → ℝ) (out : BMSScytheOutput n)
    (e : Finset (Fin n)) : Prop :=
  e ⊆ out.vertices ∧ ∀ T ⊆ e, 1 ≤ T.card → T.card ≤ i → (bmsDegree out.output T : ℝ) < cap T.card/2

open scoped Classical in
private lemma bmsScythe_retained39 {n : ℕ} (i b : ℕ) (rank : Fin n ≃ Fin n) (I : Finset (Fin n))
    (cap : ℕ → ℝ) (V : Finset (Fin n)) (H J : BMSGraph n) (hH : bmsUniform (i+1) H) :
    let out := bmsScytheLoop i rank I cap b V H J
    out.vertices.Nonempty → ∃ R : BMSGraph n,
      R ≤ H ∧ H.filter (bmsClean39 i cap out) ≤ R ∧ J ≤ out.output ∧ out.vertices ⊆ V ∧
      n * J.card + b * (i+1) * R.card ≤ n * out.output.card := by
  classical
  dsimp only
  induction b generalizing V H J with
  | zero =>
    intro _
    exact ⟨H,le_rfl,Multiset.filter_le _ _,le_rfl,Finset.Subset.refl _,by simp [bmsScytheLoop]⟩
  | succ b ih =>
    cases hscan : bmsScan rank H I V.card V with
    | none => simp [bmsScytheLoop,hscan]
    | some q =>
      obtain ⟨u,W⟩ := q
      let V' := V \ W
      let J' := J+bmsLink H u
      let H' := bmsAfterRemoval V' H J' i cap
      let out := bmsScytheLoop i rank I cap b V' H' J'
      have hH' : H' ≤ H := Multiset.filter_le _ _
      have hUH' : bmsUniform (i+1) H' := fun e he => hH e (Multiset.mem_of_le hH' he)
      simp only [bmsScytheLoop,hscan]
      intro hA
      obtain ⟨R,hRH',hclean,hJ',hV',hcard⟩ := ih V' H' J' hUH' hA
      have hsub : H.filter (bmsClean39 i cap out) ≤ H' := by
        apply Multiset.le_filter.mpr
        refine ⟨Multiset.filter_le _ _,?_⟩
        intro e he
        obtain ⟨heV, heT⟩ := (Multiset.mem_filter.mp he).2
        refine ⟨heV.trans hV',fun T hTe hTl hTi => ?_⟩
        exact lt_of_le_of_lt (by exact_mod_cast bmsDegree_mono39 hJ' T) (heT T hTe hTl hTi)
      have hfinal : H.filter (bmsClean39 i cap out) ≤ R := by
        apply le_trans _ hclean
        exact Multiset.le_filter.mpr ⟨hsub, fun _ he => (Multiset.mem_filter.mp he).2⟩
      have hH'S : H' ≤ bmsInduced H (insert u V') := by
        apply Multiset.le_filter.mpr
        refine ⟨hH', fun e he => ?_⟩
        exact (Multiset.mem_filter.mp he).2.1.trans (Finset.subset_insert _ _)
      have havg := bmsLink_average39 H R (insert u V') u (hRH'.trans hH'S)
        (fun e he => hUH' e (Multiset.mem_of_le hRH' he))
        (bmsScan_max39 rank H I V.card V u W hscan)
      refine ⟨R,hRH'.trans hH', ?_, ?_, hV'.trans Finset.sdiff_subset, ?_⟩
      · exact hfinal
      · exact (Multiset.le_add_right J _).trans hJ'
      · change n * J.card + (b+1) * (i+1) * R.card ≤ n * out.output.card
        calc
          _ ≤ n * J'.card + b * (i+1) * R.card := by
            dsimp only [J']
            rw [Multiset.card_add]
            nlinarith only [havg]
          _ ≤ _ := hcard

private lemma bmsFilter_card_cons39 {n : ℕ} (P : Finset (Fin n) → Prop) [DecidablePred P]
    (e : Finset (Fin n)) (H : BMSGraph n) :
    ((e ::ₘ H).filter P).card = (if P e then 1 else 0) + (H.filter P).card := by
  by_cases he : P e <;> simp [he,Nat.add_comm]

private lemma bmsUnretained39 {n : ℕ} (P : Finset (Fin n) → Prop) [DecidablePred P]
    (D : Finset (Fin n)) (S : Finset (Finset (Fin n))) (H : BMSGraph n)
    (h : ∀ e ∈ H, ¬ P e → (∃ v ∈ D, v ∈ e) ∨ (∃ T ∈ S, T ⊆ e)) :
    H.card ≤ (H.filter P).card + (∑ v ∈ D, bmsDegree H {v}) + ∑ T ∈ S, bmsDegree H T := by
  classical
  induction H using Multiset.induction_on with
  | empty => simp
  | cons e H ih =>
    have hb := ih (fun f hf => h f (Multiset.mem_cons_of_mem hf))
    simp only [Multiset.card_cons,bmsFilter_card_cons39,bmsDegree_cons39,
      Finset.singleton_subset_iff,Finset.sum_add_distrib]
    by_cases he : P e
    · simp only [ite_eq_left he]; omega
    · simp only [ite_eq_right he]
      rcases h e (Multiset.mem_cons_self _ _) he with ⟨v,hv,hve⟩ | ⟨T,hT,hTe⟩
      · have hmark : 1 ≤ ∑ w ∈ D, if w ∈ e then 1 else 0 := by
          have ht := Finset.single_le_sum (f := fun w => if w ∈ e then (1:ℕ) else 0)
            (fun _ _ => Nat.zero_le _) hv
          simpa [hve] using ht
        omega
      · have hmark : 1 ≤ ∑ U ∈ S, if U ⊆ e then 1 else 0 := by
          have ht := Finset.single_le_sum (f := fun U => if U ⊆ e then (1:ℕ) else 0)
            (fun _ _ => Nat.zero_le _) hT
          simpa [hTe] using ht
        omega

private noncomputable def bmsHighSets39 {n : ℕ} (i : ℕ) (cap : ℕ → ℝ) (J : BMSGraph n) :
    Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ : Finset (Fin n)).powerset.filter
    (fun T => 1 ≤ T.card ∧ T.card ≤ i ∧ cap T.card/2 ≤ (bmsDegree J T : ℝ))

open scoped Classical in
private lemma bmsUnretained_clean39 {n : ℕ} (i : ℕ) (cap : ℕ → ℝ) (out : BMSScytheOutput n)
    (Q : BMSGraph n) :
    Q.card ≤ (Q.filter (bmsClean39 i cap out)).card +
      (∑ v ∈ Finset.univ \ out.vertices, bmsDegree Q {v}) +
      ∑ T ∈ bmsHighSets39 i cap out.output, bmsDegree Q T := by
  classical
  apply bmsUnretained39
  intro e _ he
  by_contra hbad
  apply he
  refine ⟨?_,?_⟩
  · intro v hv
    by_contra hvA
    exact hbad (Or.inl ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hvA⟩,hv⟩)
  · intro T hTe hTl hTi
    by_contra ht
    exact hbad (Or.inr ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      hTl,hTi,le_of_not_gt ht⟩,hTe⟩)

private lemma bmsCap_step39 {n : ℕ} (H : BMSGraph n) (k i : ℕ) (hi : i < k) (p : ℝ) (l : ℕ) :
    p * bmsCap H k (i+1) p l ≤ bmsCap H k i p l := by
  dsimp only [bmsCap]
  rw [show k-i = (k-(i+1))+1 by omega,bmsStageDegreeBound]
  exact le_max_right _ _

private lemma bmsHigh_count39 {n k i : ℕ} (hi : i < k) (H Q J : BMSGraph n) (hJ : bmsUniform i J)
    (p : ℝ) (hp : 0 ≤ p)
    (hmax : ∀ l : ℕ, 1 ≤ l → l ≤ i+1 → (bmsMaximumDegree Q l : ℝ) ≤ bmsCap H k (i+1) p l) :
    p * (∑ T ∈ bmsHighSets39 i (bmsCap H k i p) J, bmsDegree Q T : ℕ) ≤ 2^(i+1) * (J.card : ℝ) := by
  classical
  let S := bmsHighSets39 i (bmsCap H k i p) J
  have hT (T : Finset (Fin n)) (hT : T ∈ S) :
      p*(bmsDegree Q T : ℝ) ≤ 2*(bmsDegree J T : ℝ) := by
    obtain ⟨_,hl,hli,hq⟩ := Finset.mem_filter.mp hT
    have hdeg : (bmsDegree Q T : ℝ) ≤ bmsMaximumDegree Q T.card := by
      exact_mod_cast bmsDegree_le_max_readback Q T
    have hbound := (mul_le_mul_of_nonneg_left (hdeg.trans (hmax T.card hl (by omega))) hp).trans
      (bmsCap_step39 H k i hi p T.card)
    linarith
  have hj : ((∑ T ∈ S, bmsDegree J T : ℕ):ℝ) ≤ (2:ℝ)^i * (J.card:ℝ) := by
    exact_mod_cast bmsSupportDegreeSum39 J hJ S
  change p * (↑(∑ T ∈ S, bmsDegree Q T) : ℝ) ≤ _
  rw [Nat.cast_sum,Finset.mul_sum,pow_succ]
  calc
    _ ≤ ∑ T ∈ S, (2:ℝ)*(bmsDegree J T : ℝ) := Finset.sum_le_sum hT
    _ = 2 * ((∑ T ∈ S, bmsDegree J T : ℕ) : ℝ) := by rw [Nat.cast_sum,Finset.mul_sum]
    _ ≤ _ := by nlinarith only [hj]

private lemma bmsOutside_count39 {n : ℕ} (Q : BMSGraph n) (A : Finset (Fin n)) (B : ℝ)
    (hB : (bmsMaximumDegree Q 1 : ℝ) ≤ B) :
    (↑(∑ v ∈ Finset.univ \ A, bmsDegree Q {v}) : ℝ) ≤ (n - (A.card:ℝ)) * B := by
  classical
  have hdeg (v : Fin n) : (bmsDegree Q {v} : ℝ) ≤ B := by
    have hv := bmsDegree_le_max_readback Q {v}
    simp only [Finset.card_singleton] at hv
    exact (Nat.cast_le.mpr hv).trans hB
  have hcard : ((Finset.univ \ A).card : ℝ) = n - (A.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Nat.cast_sub (by simpa using Finset.card_le_card (Finset.subset_univ A))]
  rw [Nat.cast_sum, ← hcard,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum (fun v _ => hdeg v)

theorem prove_claim_27 : claim_27 := by
  classical
  intro n k i b hn hi hik rank H Q hH hQ c p hc hp _ hb hsource I _ hinput hmax
  let cap := bmsCap H k i p
  let out := bmsScythe i b rank Q I cap
  let d : ℝ := c*k*2^(k+1)
  let a := bmsCi k i c
  let a' := bmsCi k (i+1) c
  let w : ℝ := p^(k-(i+1))*(H.card:ℝ)
  let E : ℝ := Q.card
  let j : ℝ := out.output.card
  have hk : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have htwo : (1:ℝ) ≤ (2:ℝ)^(k+1) := one_le_pow₀ (by norm_num)
  have hck : (2:ℝ) ≤ c*k := by nlinarith only [hc,hk,mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hk)]
  have hd1 : 1 ≤ d := by
    dsimp [d]
    nlinarith only [hck,htwo,mul_nonneg (sub_nonneg.mpr hck) (sub_nonneg.mpr htwo)]
  have hd : 0 < d := by linarith
  have hapos : 0 < a := Real.rpow_pos_of_pos hd _
  have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd1 (by exact sub_nonpos.mpr (by exact_mod_cast hik.le))
  have hstep : d*a = a' := by
    change d*d^((i:ℝ)-k) = d^(((i+1:ℕ):ℝ)-k)
    have hx : (((i+1:ℕ):ℝ)-k) = (i:ℝ)-k+1 := by push_cast; ring
    rw [hx,Real.rpow_add_one hd.ne']
    ring
  have hdorder : c*2^(k+1)*k = d := by dsimp [d]; ring
  have hE : a'*w ≤ E := by dsimp [a',w,E]; simpa [mul_assoc] using hinput
  have hElower : a*p^(k-i)*(H.card : ℝ) ≤ p/d*E := by
    calc
      _ = (p/d)*(a'*w) := by
        rw [show k-i = (k-(i+1))+1 by omega,pow_succ,← hstep]
        dsimp only [w]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hE (by positivity)
  change ((p/(c*2^(k+1)*k))*Q.card ≤ (out.output.card:ℝ) ∧
      a*p^(k-i)*(H.card:ℝ) ≤ (p/(c*2^(k+1)*k))*Q.card) ∨ (out.vertices.card:ℝ) ≤ (1-a)*n
  rw [hdorder]
  by_cases hA : (out.vertices.card : ℝ) ≤ (1-a)*n
  · exact Or.inr hA
  refine Or.inl ⟨?_,hElower⟩
  change p/d*E ≤ j
  by_contra! hj
  have hA' : (1-a)*n < (out.vertices.card : ℝ) := lt_of_not_ge hA
  have hA0 : out.vertices.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast (show (0:ℝ) < (out.vertices.card:ℝ) from
      (mul_nonneg (sub_nonneg.mpr ha1) hnR.le).trans_lt hA')
  obtain ⟨R,_,hret,_,_,havg⟩ := bmsScythe_retained39 i b rank I cap Finset.univ Q 0 hQ hA0
  have hJ := (prove_claim_21 n i b hi rank Q hQ cap I (by assumption)).1
  let outside : ℝ := (↑(∑ v ∈ Finset.univ \ out.vertices, bmsDegree Q {v}) : ℝ)
  let high : ℝ := (↑(∑ T ∈ bmsHighSets39 i cap out.output, bmsDegree Q T) : ℝ)
  let cap₁ := bmsCap H k (i+1) p 1
  have hcap₁ : 0 ≤ cap₁ := (Nat.cast_nonneg _).trans (hmax 1 le_rfl (by omega))
  have houtside : outside ≤ (n-(out.vertices.card:ℝ))*cap₁ :=
    bmsOutside_count39 Q out.vertices cap₁ (hmax 1 le_rfl (by omega))
  have hcapmass : (n:ℝ)*cap₁ ≤ c*2^k*w := by
    have hδ := prove_claim_25 n k hn H hH c p (zero_lt_one.trans_le hc) hp (by assumption)
      hsource (i+1) (by omega) (by omega)
    change cap₁ ≤ c*2^k*p^(k-(i+1))*((H.card:ℝ)/n) at hδ
    calc
      _ ≤ (n:ℝ)*(c*2^k*p^(k-(i+1))*((H.card:ℝ)/n)) := mul_le_mul_of_nonneg_left hδ hnR.le
      _ = _ := by dsimp [w]; field_simp
  have hbase : (2*(k:ℝ))*c*2^k = d := by dsimp [d]; rw [pow_succ]; ring
  have hweighted : (2*(k:ℝ))*outside ≤ E := by
    have hv : (n:ℝ) - out.vertices.card ≤ a*n := by linarith
    have hAupper := houtside.trans (mul_le_mul_of_nonneg_right hv hcap₁)
    have h2k : 0 ≤ (2:ℝ)*k := by positivity
    calc
      _ ≤ (2*(k:ℝ))*(a*n*cap₁) := mul_le_mul_of_nonneg_left hAupper h2k
      _ = ((2*(k:ℝ))*a)*(n*cap₁) := by ring
      _ ≤ ((2*(k:ℝ))*a)*(c*2^k*w) := mul_le_mul_of_nonneg_left hcapmass (by positivity)
      _ = (d*a)*w := by rw [← hbase]; ring
      _ ≤ E := by rw [hstep]; exact hE
  have houtside' : 4*outside ≤ E := by
    have hout0 : 0 ≤ outside := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_right (by linarith : (4:ℝ) ≤ 2*k) hout0).trans hweighted
  have hhigh : p*high ≤ 2^(i+1)*j := bmsHigh_count39 hik H Q out.output hJ p hp.le hmax
  have hsmallpow : (2:ℝ)^(i+1) ≤ 2^k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hfactor : 4*(2:ℝ)^(i+1) ≤ d := by
    calc
      _ ≤ 4*(2:ℝ)^k := mul_le_mul_of_nonneg_left hsmallpow (by norm_num)
      _ = 2*(2:ℝ)^(k+1) := by rw [pow_succ]; ring
      _ ≤ d := mul_le_mul_of_nonneg_right hck (by positivity)
  have hhigh' : 4*high ≤ E := by
    apply le_of_mul_le_mul_left _ hp
    have hj0 : 0 ≤ j := Nat.cast_nonneg _
    calc
      p*(4*high) = 4*(p*high) := by ring
      _ ≤ 4*(2^(i+1)*j) := mul_le_mul_of_nonneg_left hhigh (by norm_num)
      _ = (4*2^(i+1))*j := by ring
      _ ≤ d*j := mul_le_mul_of_nonneg_right hfactor hj0
      _ ≤ d*(p/d*E) := mul_le_mul_of_nonneg_left hj.le hd.le
      _ = p*E := by field_simp
  have hcarnat := (bmsUnretained_clean39 i cap out Q).trans (Nat.add_le_add_right
    (Nat.add_le_add_right (Multiset.card_le_card hret) _) _)
  have hloss : E ≤ (R.card:ℝ)+outside+high := by
    have hc : (↑Q.card : ℝ) ≤ ↑(R.card + (∑ v ∈ Finset.univ \ out.vertices, bmsDegree Q {v}) +
        ∑ T ∈ bmsHighSets39 i cap out.output, bmsDegree Q T) := Nat.cast_le.mpr hcarnat
    simpa only [Nat.cast_add,E,outside,high] using hc
  have hR : E ≤ 2*(R.card:ℝ) := by linarith
  have hiR : (2:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast (show 2 ≤ i+1 by omega)
  have hRi : E ≤ ((i:ℝ)+1)*(R.card:ℝ) := hR.trans (mul_le_mul_of_nonneg_right hiR (Nat.cast_nonneg _))
  have havgR : (b:ℝ)*((i:ℝ)+1)*(R.card:ℝ) ≤ n*j := by
    have hh : b*(i+1)*R.card ≤ n*out.output.card := by simpa [bmsScythe,out] using havg
    have hhR : (↑(b*(i+1)*R.card) : ℝ) ≤ ↑(n*out.output.card) := Nat.cast_le.mpr hh
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,j] using hhR
  have hlarge : p*E ≤ j := by
    apply le_of_mul_le_mul_left _ hnR
    calc
      (n:ℝ)*(p*E) = (b:ℝ)*E := by rw [hb]; ring
      _ ≤ (b:ℝ)*(((i:ℝ)+1)*R.card) := mul_le_mul_of_nonneg_left hRi (Nat.cast_nonneg _)
      _ ≤ n*j := by rwa [← mul_assoc]
  have hpE : 0 ≤ p*E := mul_nonneg hp.le (Nat.cast_nonneg _)
  have horder : p/d*E ≤ p*E := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hd).mpr (by nlinarith only [mul_nonneg hpE (sub_nonneg.mpr hd1)])
  exact (not_lt_of_ge (horder.trans hlarge)) hj

private def bmsSingletonSequence53 (n : ℕ) : BMSGraph (n+1) :=
  {({0} : Finset (Fin (n+1)))}

theorem refute_claim_42 : ¬ claim_42 := by
  classical
  intro h
  obtain ⟨c,hc,hc'⟩ := h 1 1 (1/2) (by norm_num) (by norm_num)
  let v (n : ℕ) := n+1
  let H : (n : ℕ) → BMSGraph (v n) := bmsSingletonSequence53
  have hunif (n : ℕ) : bmsUniform 1 (H n) := by
    intro e he
    have hE : e = ({0} : Finset (Fin (n+1))) := Multiset.mem_singleton.mp he
    simp [hE]
  have hbounded : bmsKBounded 1 H 1 (fun _ => 1/2) := by
    intro i hi hi'
    omega
  obtain ⟨N,hN⟩ := hc' v H (fun n => Nat.succ_pos n) hunif (fun _ => 1/2)
    (fun _ => by norm_num) hbounded
  obtain ⟨m,hm⟩ := exists_nat_gt c
  let n := max m N
  obtain ⟨H',hsub,hcard,hbound⟩ := hN n (le_max_right _ _)
  have hHcard : (H n).card = 1 := rfl
  have hH'card : 1 ≤ H'.card := by
    rw [hHcard] at hcard
    by_contra! hlt
    have hz : H'.card = 0 := by omega
    norm_num [hz] at hcard
  have hEq : H' = H n := Multiset.eq_of_le_of_card_le hsub (hHcard ▸ hH'card)
  have hdeg : 1 ≤ bmsMaximumDegree (H n) 1 := by
    let T : Finset (Fin (v n)) := {0}
    have hm : T ∈ (Finset.univ : Finset (Fin (v n))).powersetCard 1 := by
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_singleton _⟩
    unfold bmsMaximumDegree
    have hsup := Finset.le_sup (f := fun U => ((H n).filter (fun e => U ⊆ e)).card) hm
    have het : ((H n).filter (fun e => T ⊆ e)).card = 1 := by
      change (({T} : Multiset (Finset (Fin (v n)))).filter (fun e => T ⊆ e)).card = 1
      simp [Multiset.filter_singleton]
    rwa [het] at hsup
  have hb := hbound 1 le_rfl le_rfl
  rw [hEq,hHcard] at hb
  norm_num at hb
  have hv : 0 < (v n : ℝ) := by exact_mod_cast (Nat.succ_pos n)
  have hg : 1 ≤ c * (1/(v n : ℝ)) := by
    rw [one_div]
    exact (by exact_mod_cast hdeg : (1:ℝ) ≤ bmsMaximumDegree (H n) 1).trans hb
  have hvle : (v n : ℝ) ≤ c := by
    rw [mul_one_div] at hg
    simpa using (le_div_iff₀ hv).mp hg
  exact (not_lt_of_ge hvle) (hm.trans_le (by exact_mod_cast (show m ≤ v n by dsimp [v,n]; omega)))

private def bmsSupportFamily53 {n : ℕ} (i : ℕ) (u : Fin n) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).erase u).powersetCard i

private noncomputable def bmsSupportWeight53 {n : ℕ} (q : ℝ) (U : Finset (Fin n)) : ℝ :=
  q^U.card*(1-q)^(n-U.card)

private lemma bmsSupportMass53 {n : ℕ} (q : ℝ) (T : Finset (Fin n)) :
    ∑ U ∈ (Finset.univ : Finset (Fin n)).powerset,
      (if T ⊆ U then bmsSupportWeight53 q U else 0) = q^T.card := by
  classical
  let V : Finset (Fin n) := Finset.univ \ T
  have hV : V.card = n-T.card := by
    simp [V,Finset.card_sdiff_of_subset (Finset.subset_univ T)]
  rw [← Finset.sum_filter]
  calc
    _ = ∑ U ∈ V.powerset, q^T.card*(q^U.card*(1-q)^(V.card-U.card)) := by
      apply Finset.sum_bij (fun U _ => U \ T)
      · intro U _
        exact Finset.mem_powerset.mpr (by
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hx).2⟩)
      · intro U hU W hW he
        have hUT := (Finset.mem_filter.mp hU).2
        have hWT := (Finset.mem_filter.mp hW).2
        calc
          U = (U \ T)∪T := (Finset.sdiff_union_of_subset hUT).symm
          _ = (W \ T)∪T := congrArg (fun S : Finset (Fin n) => S∪T) he
          _ = W := Finset.sdiff_union_of_subset hWT
      · intro U hU
        have hsub := Finset.mem_powerset.mp hU
        refine ⟨U∪T,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),Finset.subset_union_right⟩,?_⟩
        ext u
        have hu : u ∈ U → u ∉ T := fun hu => (Finset.mem_sdiff.mp (hsub hu)).2
        simp only [Finset.mem_sdiff,Finset.mem_union]
        tauto
      · intro U hU
        have hsub := (Finset.mem_filter.mp hU).2
        have hc : (U \ T).card+T.card = U.card := by
          rw [Finset.card_sdiff_of_subset hsub,Nat.sub_add_cancel (Finset.card_le_card hsub)]
        have hd : V.card-(U \ T).card = n-U.card := by rw [hV]; omega
        rw [bmsSupportWeight53,hd,← hc,pow_add]
        ring
    _ = q^T.card := by
      rw [← Finset.mul_sum]
      have htotal : (∑ U ∈ V.powerset, q^U.card*(1-q)^(V.card-U.card)) = 1 := by
        calc
          _ = ∑ U ∈ V.powerset, (∏ _ ∈ U, q) * ∏ _ ∈ V \ U, (1-q) := by
            apply Finset.sum_congr rfl
            intro U hU
            rw [Finset.prod_const,Finset.prod_const,Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hU)]
          _ = ∏ _ ∈ V, (q+(1-q)) := (Finset.prod_add _ _ _).symm
          _ = 1 := by simp
      rw [htotal,mul_one]

private lemma bmsWitnessUpper53 {n : ℕ} (i : ℕ) (H : BMSGraph n) (u : Fin n)
    (U : Finset (Fin n)) :
    bmsRelativeDegree i H u U ≤ ∑ T ∈ bmsSupportFamily53 i u,
      if T ⊆ U then bmsDegree H (insert u T) else 0 := by
  classical
  induction H using Multiset.induction_on with
  | empty => simp [bmsRelativeDegree,bmsDegree]
  | cons e H ih =>
    have hcount : bmsRelativeDegree i (e ::ₘ H) u U =
        (if u ∈ e ∧ i ≤ (e ∩ U.erase u).card then 1 else 0) + bmsRelativeDegree i H u U := by
      by_cases he : u ∈ e ∧ i ≤ (e ∩ U.erase u).card <;> simp [bmsRelativeDegree,he,Nat.add_comm]
    have hsum : (∑ T ∈ bmsSupportFamily53 i u, if T ⊆ U then bmsDegree (e ::ₘ H) (insert u T) else 0) =
        (∑ T ∈ bmsSupportFamily53 i u, if T ⊆ U ∧ insert u T ⊆ e then 1 else 0) +
        (∑ T ∈ bmsSupportFamily53 i u, if T ⊆ U then bmsDegree H (insert u T) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro T _
      by_cases ht : T ⊆ U <;> simp [ht,bmsDegree_cons39]
    rw [hcount,hsum]
    apply add_le_add _ ih
    by_cases he : u ∈ e ∧ i ≤ (e∩U.erase u).card
    · obtain ⟨T,hT,hTcard⟩ := Finset.exists_subset_card_eq he.2
      have hTu : T ⊆ U.erase u := hT.trans Finset.inter_subset_right
      have hm : T ∈ bmsSupportFamily53 i u := Finset.mem_powersetCard.mpr
        ⟨fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hTu hx)).1, Finset.mem_univ _⟩,hTcard⟩
      have hw : T ⊆ U ∧ insert u T ⊆ e :=
        ⟨hTu.trans (Finset.erase_subset _ _), Finset.insert_subset_iff.mpr ⟨he.1,hT.trans Finset.inter_subset_left⟩⟩
      have hs := Finset.single_le_sum (f := fun T => if T ⊆ U ∧ insert u T ⊆ e then (1:ℕ) else 0)
        (fun _ _ => Nat.zero_le _) hm
      simpa [he,hw] using hs
    · simp [he]

private lemma bmsSupportDegreeUpper53 {n k : ℕ} (H : BMSGraph n) (hH : bmsUniform k H)
    (u : Fin n) (L : Finset (Fin n)) (S : Finset (Finset (Fin n)))
    (hs : ∀ T ∈ S, u ∉ T ∧ L ⊆ T) :
    ∑ T ∈ S, bmsDegree H (insert u T) ≤ 2^k * bmsDegree H (insert u L) := by
  classical
  let J := H.filter (fun e => insert u L ⊆ e)
  have hJ : bmsUniform k J := fun e he => hH e (Multiset.mem_filter.mp he).1
  have hdeg (T : Finset (Fin n)) (hT : T ∈ S) :
      bmsDegree H (insert u T) = bmsDegree J (insert u T) := by
    unfold bmsDegree
    dsimp [J]
    rw [Multiset.filter_filter]
    apply congrArg Multiset.card
    apply Multiset.filter_congr
    intro e _
    exact ⟨fun he => ⟨he, (Finset.insert_subset_insert u (hs T hT).2).trans he⟩, And.left⟩
  have hinj : Set.InjOn (insert u) (S : Set (Finset (Fin n))) := by
    intro A hA B hB hAB
    have h := congrArg (fun T : Finset (Fin n) => T.erase u) hAB
    simpa [(hs A hA).1,(hs B hB).1] using h
  calc
    _ = ∑ T ∈ S, bmsDegree J (insert u T) := Finset.sum_congr rfl hdeg
    _ = ∑ T ∈ S.image (insert u), bmsDegree J T := (Finset.sum_image hinj).symm
    _ ≤ 2^k * bmsDegree H (insert u L) := bmsSupportDegreeSum39 J hJ _

private lemma bmsSupportRowUpper53 {n k i : ℕ} (H : BMSGraph n) (hH : bmsUniform k H)
    (hi : i < k) (u : Fin n) (c p q : ℝ) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hpq : p ≤ q) (hmax : bmsCodegreeBound k H c p) (S : Finset (Fin n))
    (hS : S ∈ bmsSupportFamily53 i u) :
    ∑ T ∈ bmsSupportFamily53 i u, q^(S∪T).card*(bmsDegree H (insert u T) : ℝ) ≤
      (2:ℝ)^(2*k)*c*q^(2*i)*((H.card:ℝ)/n) := by
  classical
  let A := bmsSupportFamily53 i u
  let D (T : Finset (Fin n)) : ℝ := bmsDegree H (insert u T)
  let e : ℝ := (H.card:ℝ)/n
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hq := hp.trans hpq
  obtain ⟨hSu,hScard⟩ := Finset.mem_powersetCard.mp hS
  have hNu : u ∉ S := fun hu => Finset.notMem_erase _ _ (hSu hu)
  have hsum L (hL : L ∈ S.powerset) :
      ∑ T ∈ A, (if L ⊆ T then q^(2*i-L.card)*D T else 0) ≤ (2:ℝ)^k*c*q^(2*i)*e := by
    have hLs := Finset.mem_powerset.mp hL
    have hLi : L.card ≤ i := hScard ▸ Finset.card_le_card hLs
    have hLu : u ∉ L := fun hu => hNu (hLs hu)
    have hLcard : (insert u L).card = L.card+1 := Finset.card_insert_of_notMem hLu
    have hcount : (↑(∑ T ∈ A.filter (fun T => L ⊆ T), bmsDegree H (insert u T)) : ℝ) ≤ (2:ℝ)^k * D L := by
      have hnat := bmsSupportDegreeUpper53 H hH u L (A.filter (fun T => L ⊆ T)) (by
        intro T hT
        obtain ⟨hA,hLT⟩ := Finset.mem_filter.mp hT
        exact ⟨fun hu => Finset.notMem_erase _ _ ((Finset.mem_powersetCard.mp hA).1 hu),hLT⟩)
      have hr := (Nat.cast_le (α := ℝ)).mpr hnat
      simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,D] using hr
    have hDL : D L ≤ c * p^L.card * e := by
      have hdeg : D L ≤ (bmsMaximumDegree H (L.card+1):ℝ) := by
        dsimp [D]
        rw [← hLcard]
        exact_mod_cast bmsDegree_le_max_readback H (insert u L)
      apply hdeg.trans
      simpa only [Nat.add_sub_cancel,e] using hmax (L.card+1) (by omega) (by omega)
    rw [← Finset.sum_filter,← Finset.mul_sum]
    have hcast : ∑ T ∈ A.filter (fun T => L ⊆ T), D T ≤ (2:ℝ)^k*D L := by
      simpa [D, Nat.cast_sum] using hcount
    calc
      _ ≤ q^(2*i-L.card)*((2:ℝ)^k*D L) := mul_le_mul_of_nonneg_left hcast (by positivity)
      _ ≤ q^(2*i-L.card)*((2:ℝ)^k*(c*p^L.card*e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDL (by positivity)) (by positivity)
      _ = ((2:ℝ)^k*c*e)*(q^(2*i-L.card)*p^L.card) := by ring
      _ ≤ ((2:ℝ)^k*c*e)*(q^(2*i-L.card)*q^L.card) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hpq _) (by positivity)) (by positivity)
      _ = _ := by rw [← pow_add,show 2*i-L.card+L.card = 2*i by omega]; ring
  have hpoint T (hT : T ∈ A) :
      q^(S∪T).card*D T ≤ ∑ L ∈ S.powerset, if L ⊆ T then q^(2*i-L.card)*D T else 0 := by
    have hgood : S∩T ∈ S.powerset := Finset.mem_powerset.mpr Finset.inter_subset_left
    have hTcard := (Finset.mem_powersetCard.mp hT).2
    have hcard : (S∪T).card = 2*i-(S∩T).card := by
      have heq := Finset.card_union_add_card_inter S T
      omega
    have hsingle := Finset.single_le_sum
      (f := fun L : Finset (Fin n) => if L ⊆ T then q^(2*i-L.card)*D T else 0)
      (fun L _ => by split_ifs <;> (try dsimp [D]) <;> positivity) hgood
    simpa only [Finset.inter_subset_right,ite_true,← hcard] using hsingle
  change ∑ T ∈ A, q^(S∪T).card*D T ≤ _
  calc
    _ ≤ ∑ T ∈ A, ∑ L ∈ S.powerset, if L ⊆ T then q^(2*i-L.card)*D T else 0 := Finset.sum_le_sum hpoint
    _ = ∑ L ∈ S.powerset, ∑ T ∈ A, if L ⊆ T then q^(2*i-L.card)*D T else 0 := Finset.sum_comm
    _ ≤ ∑ _L ∈ S.powerset, (2:ℝ)^k*c*q^(2*i)*e := Finset.sum_le_sum hsum
    _ = (2:ℝ)^i*((2:ℝ)^k*c*q^(2*i)*e) := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,hScard,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ (2:ℝ)^k*((2:ℝ)^k*c*q^(2*i)*e) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi.le) (by positivity)
    _ = _ := by rw [two_mul,pow_add]; ring

private lemma bmsSquareExpectationUpper53 {n k i : ℕ} (H : BMSGraph n) (hH : bmsUniform k H)
    (hi : i < k) (c p q : ℝ) (hc : 0 ≤ c) (hp : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    (hmax : bmsCodegreeBound k H c p) :
    bmsSquareExpectation i H q ≤ (c*k*(2:ℝ)^(3*k))*q^(2*i)*(H.card:ℝ)^2/n := by
  classical
  let A (u : Fin n) := bmsSupportFamily53 i u
  let D (u : Fin n) (T : Finset (Fin n)) : ℝ := bmsDegree H (insert u T)
  let W := bmsSupportWeight53 (n := n) q
  let e : ℝ := (H.card:ℝ)/n
  let B : ℝ := (2:ℝ)^(2*k)*c*q^(2*i)*e
  have hq := hp.trans hpq
  have hW (U : Finset (Fin n)) : 0 ≤ W U := by dsimp [W,bmsSupportWeight53]; positivity
  have hB : 0 ≤ B := by dsimp [B,e]; positivity
  have hpoint (U : Finset (Fin n)) (u : Fin n) :
      (bmsRelativeDegree i H u U : ℝ)^2 ≤ ∑ S ∈ A u, ∑ T ∈ A u,
        if S∪T ⊆ U then D u S*D u T else 0 := by
    have hlin : (bmsRelativeDegree i H u U : ℝ) ≤ ∑ T ∈ A u, if T ⊆ U then D u T else 0 := by
      have haux : (bmsRelativeDegree i H u U : ℝ) ≤
          ↑(∑ T ∈ A u, if T ⊆ U then bmsDegree H (insert u T) else (0:ℕ)) :=
        Nat.cast_le.mpr (bmsWitnessUpper53 i H u U)
      push_cast at haux
      exact haux
    calc
      _ ≤ (∑ T ∈ A u, if T ⊆ U then D u T else 0)^2 := pow_le_pow_left₀ (by positivity) hlin _
      _ = _ := by
        rw [pow_two,Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        apply Finset.sum_congr rfl
        intro T _
        by_cases hs : S ⊆ U <;> by_cases ht : T ⊆ U <;> simp [Finset.union_subset_iff,hs,ht]
  have hTerm (u : Fin n) (S T : Finset (Fin n)) :
      ∑ U ∈ (Finset.univ : Finset (Fin n)).powerset,
        W U*(if S∪T ⊆ U then D u S*D u T else 0) =
        q^(S∪T).card*(D u S*D u T) := by
    rw [← bmsSupportMass53 q (S∪T), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro U _
    by_cases h : S∪T ⊆ U <;> simp [h,W]
  have hsum : ∑ u : Fin n, ∑ S ∈ A u, D u S ≤ (2:ℝ)^k*k*(H.card:ℝ) := by
    calc
      _ ≤ ∑ u : Fin n, (2:ℝ)^k*(bmsDegree H {u}:ℝ) := by
        apply Finset.sum_le_sum
        intro u _
        have hs (T : Finset (Fin n)) (hT : T ∈ A u) : u ∉ T ∧ (∅ : Finset (Fin n)) ⊆ T :=
          ⟨fun hu => Finset.notMem_erase _ _ ((Finset.mem_powersetCard.mp hT).1 hu),Finset.empty_subset _⟩
        have hnat := bmsSupportDegreeUpper53 H hH u ∅ (A u) hs
        have hreal := (Nat.cast_le (α := ℝ)).mpr hnat
        simpa [Nat.cast_sum,D] using hreal
      _ = _ := by rw [← Finset.mul_sum,← Nat.cast_sum,bmsVertexDegreeSum39 H hH,Nat.cast_mul]; ring
  calc
    bmsSquareExpectation i H q ≤ ∑ U ∈ (Finset.univ : Finset (Fin n)).powerset,
        W U * ∑ u : Fin n, ∑ S ∈ A u, ∑ T ∈ A u, if S∪T ⊆ U then D u S*D u T else 0 := by
      unfold bmsSquareExpectation
      apply Finset.sum_le_sum
      intro U _
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hpoint U u) (hW U)
    _ = ∑ u : Fin n, ∑ S ∈ A u, ∑ T ∈ A u, ∑ U ∈ (Finset.univ : Finset (Fin n)).powerset,
        W U * (if S∪T ⊆ U then D u S*D u T else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.sum_comm]
    _ = ∑ u : Fin n, ∑ S ∈ A u, D u S * (∑ T ∈ A u, q^(S∪T).card*D u T) := by
      simp_rw [hTerm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro T _
      ring
    _ ≤ ∑ u : Fin n, ∑ S ∈ A u, D u S*B := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_left (bmsSupportRowUpper53 H hH hi u c p q hc hp hpq hmax S hS) (by dsimp [D]; positivity)
    _ = (∑ u : Fin n, ∑ S ∈ A u, D u S)*B := by simp_rw [Finset.sum_mul]
    _ ≤ ((2:ℝ)^k*k*(H.card:ℝ))*B := mul_le_mul_of_nonneg_right hsum hB
    _ = _ := by dsimp [B,e]; rw [show 3*k=2*k+k by omega,pow_add]; ring

theorem prove_claim_41 : claim_41 := by
  intro k c hc
  let C : ℝ := c*k*(2:ℝ)^(3*k)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨1+C,by linarith,?_⟩
  intro v H _ hH p hp he i _ hi
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp he
  refine ⟨N,fun n hn q hpq hq1 => ?_⟩
  have hbound := bmsSquareExpectationUpper53 (H n) (hH n) hi c (p n) q hc.le (hp n).1.le hpq hq1.le (hN n hn)
  exact hbound.trans (by
    change C*q^(2*i)*(↑(H n).card:ℝ)^2/v n ≤ _
    have hle : C ≤ 1+C := by linarith
    have hq0 := (hp n).1.le.trans hpq
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (pow_nonneg hq0 _)) (sq_nonneg _))
      (Nat.cast_nonneg _))

private abbrev BMSBlowUpVertex {h : ℕ} (sizes : Fin h → ℕ) := Σ j : Fin h, Fin (sizes j)
private abbrev BMSBlowUpEdges {h : ℕ} (sizes : Fin h → ℕ) := Finset (Finset (BMSBlowUpVertex sizes))

private noncomputable def bmsBlowUpPairs {h : ℕ} (H : BMSEdges h) (sizes : Fin h → ℕ) :
    BMSBlowUpEdges sizes := by
  classical
  exact ((Finset.univ : Finset (BMSBlowUpVertex sizes)).powersetCard 2).filter
    (fun e => e.image Sigma.fst ∈ H)

private noncomputable def bmsBetween {α : Type} [DecidableEq α]
    (G : Finset (Finset α)) (A B : Finset α) : Finset (Finset α) := by
  classical
  exact G.filter (fun e => ∃ a ∈ A, ∃ b ∈ B, e = {a,b})

private noncomputable def bmsBipartiteDensity {α : Type} [DecidableEq α]
    (G : Finset (Finset α)) (A B : Finset α) : ℝ :=
  ((bmsBetween G A B).card : ℝ)/((A.card:ℝ)*B.card)

private def bmsRegularPair {α : Type} [DecidableEq α] (G : Finset (Finset α))
    (A B : Finset α) (ε p : ℝ) : Prop :=
  ∀ A' ⊆ A, ∀ B' ⊆ B, ε*A.card ≤ (A'.card:ℝ) → ε*B.card ≤ (B'.card:ℝ) →
    |bmsBipartiteDensity G A' B' - bmsBipartiteDensity G A B| ≤ ε*p

private noncomputable def bmsBlowUpPart {h : ℕ} (sizes : Fin h → ℕ) (j : Fin h) :
    Finset (BMSBlowUpVertex sizes) := by
  classical
  exact Finset.univ.filter (fun v => v.1 = j)

private def bmsKLRGraph {h : ℕ} (H : BMSEdges h) (n m : ℕ) (p ε : ℝ)
    (G : BMSBlowUpEdges (fun _ : Fin h => n)) : Prop := by
  classical
  let V := bmsBlowUpPart (fun _ : Fin h => n)
  exact G ⊆ bmsBlowUpPairs H (fun _ => n) ∧
    ∀ i j : Fin h, i ≠ j → ({i,j}:Finset (Fin h)) ∈ H →
      (bmsBetween G (V i) (V j)).card = m ∧ bmsRegularPair G (V i) (V j) ε p

private def bmsCanonicalCopy {h : ℕ} (H : BMSEdges h) {sizes : Fin h → ℕ}
    (G : BMSBlowUpEdges sizes) (f : (j : Fin h) → Fin (sizes j)) : Prop := by
  classical
  exact ∀ e ∈ H, e.image (fun j => (⟨j,f j⟩ : BMSBlowUpVertex sizes)) ∈ G

private noncomputable def bmsCanonicalCount {h : ℕ} (H : BMSEdges h) {sizes : Fin h → ℕ}
    (G : BMSBlowUpEdges sizes) : ℕ := by
  classical
  exact (Finset.univ.filter (bmsCanonicalCopy H G)).card

def claim_55 : Prop :=
  ∀ h n : ℕ, ∀ H : BMSEdges h, bmsUniformEdges 2 H →
    bmsCanonicalCount H (bmsBlowUpPairs H (fun _ => n)) = n^h

theorem prove_claim_55 : claim_55 := by
  classical
  intro h n H hH
  unfold bmsCanonicalCount
  rw [Finset.filter_true_of_mem]
  · simp [Fintype.card_fun]
  · intro f _ e he
    let mapVertex : Fin h ↪ BMSBlowUpVertex (fun _ : Fin h => n) :=
      ⟨fun i => ⟨i,f i⟩,fun i j h => congrArg Sigma.fst h⟩
    change e.image mapVertex ∈ bmsBlowUpPairs H (fun _ => n)
    rw [← Finset.map_eq_image]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,?_⟩
    · rw [Finset.card_map]
      exact (Finset.mem_powersetCard.mp (hH he)).2
    · have hc : (e.map mapVertex).image Sigma.fst = e := by
        ext i
        simp [Finset.map_eq_image,Finset.image_image,mapVertex]
        change (∃ a ∈ e, a = i) ↔ i ∈ e
        exact ⟨fun ⟨a,ha,h⟩ => h ▸ ha,fun hi => ⟨i,hi,rfl⟩⟩
      rwa [hc]

private noncomputable def bmsInsideDensity {n : ℕ} (G : BMSEdges n) (W : Finset (Fin n)) : ℝ := by
  classical
  exact ((G.filter (fun e => e ⊆ W)).card : ℝ)/(W.card.choose 2)

private def bmsUpperUniform {n : ℕ} (G : BMSEdges n) (η p K : ℝ) : Prop :=
  ∀ W : Finset (Fin n), η*n ≤ (W.card:ℝ) → bmsInsideDensity G W ≤ K*p

private def bmsRegularPartition {n : ℕ} (G : BMSEdges n) (r : ℕ) (ε p : ℝ) : Prop := by
  classical
  exact ∃ f : Fin n → Fin r, Function.Surjective f ∧
    let V (i : Fin r) := (Finset.univ : Finset (Fin n)).filter (fun a => f a = i)
    (∀ i j, |((V i).card : ℝ)-(V j).card| ≤ 1) ∧
      ((((Finset.univ : Finset (Fin r × Fin r)).filter (fun (i,j) => i < j ∧
        ¬ bmsRegularPair G (V i) (V j) ε p)).card : ℝ) ≤ ε*(r:ℝ)^2)

def claim_11 : Prop :=
  ∀ ε K : ℝ, 0 < ε → 0 < K → ∀ r₀ : ℕ, 0 < r₀ → ∃ η : ℝ, 0 < η ∧ ∃ R : ℕ,
    ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ n ≥ r₀, ∀ G : BMSEdges n, bmsUniformEdges 2 G →
      bmsUpperUniform G ε p K → ∃ r : ℕ, r₀ ≤ r ∧ r ≤ R ∧ bmsRegularPartition G r ε p

def claim_12 : Prop :=
  ∀ h : ℕ, ∀ H : BMSEdges h, bmsUniformEdges 2 H → ∀ d : ℝ, 0 < d →
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, m ≤ n^2 → d*(n:ℝ)^2 ≤ (m:ℝ) →
      ∀ G : BMSBlowUpEdges (fun _ : Fin h => n), bmsKLRGraph H n m 1 ε G →
        ∃ f : Fin h → Fin n, bmsCanonicalCopy H G f

private noncomputable def bmsKLRBadCount {h : ℕ} (H : BMSEdges h) (n m : ℕ) (p ε : ℝ) : ℕ := by
  classical
  exact (((bmsBlowUpPairs H (fun _ => n)).powerset).filter (fun G =>
    bmsKLRGraph H n m p ε G ∧ bmsCanonicalCount H G = 0)).card

def claim_13 : Prop :=
  ∀ h : ℕ, 2 < h → ∀ H : BMSEdges h, bmsUniformEdges 2 H → 0 < bmsDensity H 2 →
    ∀ β : ℝ, 0 < β → ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∃ N : ℕ, 0 < N ∧
      ∀ n ≥ N, ∀ m : ℕ, m ≤ n^2 → C*(n:ℝ)^(2-1/bmsDensity H 2) ≤ (m:ℝ) →
        (bmsKLRBadCount H n m ((m:ℝ)/(n:ℝ)^2) ε : ℝ) ≤ β^m*(((n^2).choose m : ℝ)^H.card)

private noncomputable def bmsCanonHypergraph {h : ℕ} (H : BMSEdges h) (n : ℕ) :
    Multiset (BMSBlowUpEdges (fun _ : Fin h => n)) := by
  classical
  exact (Finset.univ : Finset (Fin h → Fin n)).val.map
    (fun f => H.image (fun e => e.image (fun i => (⟨i,f i⟩ : BMSBlowUpVertex (fun _ => n)))))

private noncomputable def bmsCanonMaxDegree {h : ℕ} (H : BMSEdges h) (n l : ℕ) : ℕ := by
  classical
  exact ((bmsBlowUpPairs H (fun _ => n)).powersetCard l).sup
    (fun T => ((bmsCanonHypergraph H n).filter (fun e => T ⊆ e)).card)

def claim_56 : Prop :=
  ∀ h : ℕ, 2 < h → ∀ H : BMSEdges h, bmsUniformEdges 2 H → 0 < bmsDensity H 2 →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      let p : ℝ := (n:ℝ)^(2-1/bmsDensity H 2)
      0 < p ∧ p < 1 ∧ ∀ l : ℕ, 1 ≤ l → l ≤ H.card →
        (bmsCanonMaxDegree H n l : ℝ) ≤
          c*p^(l-1)*((bmsCanonHypergraph H n).card : ℝ)/(bmsBlowUpPairs H (fun _ => n)).card

theorem refute_claim_56 : ¬ claim_56 := by
  intro h
  let H := bmsAllEdges 3 2
  have hd : bmsDensity H 2 = 2 := bmsDensityTriangle
  obtain ⟨c,_,N,h⟩ := h 3 (by decide) H (Finset.Subset.refl _) (by rw [hd]; norm_num)
  have hn : (1:ℝ) ≤ (N+1:ℕ) := by exact_mod_cast Nat.succ_pos N
  have hp := (h (N+1) (by omega)).2.1
  rw [hd] at hp
  have hp' : (1:ℝ) ≤ (((N+1:ℕ):ℝ))^(2-1/(2:ℝ)) := Real.one_le_rpow hn (by norm_num)
  exact (not_lt_of_ge hp') hp

def claim_54 : Prop :=
  ∀ h : ℕ, ∀ H : BMSEdges h, bmsUniformEdges 2 H →
    ∀ δ : {a : ℝ // 0 < a ∧ a ≤ 1} → {p : ℝ // 0 < p ∧ p < 1},
      ∃ α₀ ξ : ℝ, 0 < α₀ ∧ 0 < ξ ∧ ∃ N : ℕ, 0 < N ∧
        ∀ sizes : Fin h → ℕ, (∀ i, N ≤ sizes i) → ∀ G : BMSBlowUpEdges sizes,
          G ⊆ bmsBlowUpPairs H sizes →
          ξ*(∏ i, (sizes i : ℝ)) ≤ (bmsCanonicalCount H G : ℝ) ∨
          ∃ a : {a : ℝ // 0 < a ∧ a ≤ 1}, α₀ ≤ a.val ∧ ∃ i j : Fin h, i ≠ j ∧
            ({i,j}:Finset (Fin h)) ∈ H ∧
            ∃ A ⊆ bmsBlowUpPart sizes i, ∃ B ⊆ bmsBlowUpPart sizes j,
              a.val*sizes i ≤ (A.card:ℝ) ∧ a.val*sizes j ≤ (B.card:ℝ) ∧
              bmsBipartiteDensity G A B < (δ a).val

private def bmsCycle {h : ℕ} (H : BMSEdges h) : Prop :=
  ∃ len : ℕ, 3 ≤ len ∧ ∃ f : Fin len ↪ Fin h, ∀ i : Fin len,
    ∃ hpos : 0 < len, ({f i,f ⟨(i.val+1)%len,Nat.mod_lt _ hpos⟩}:Finset (Fin h)) ∈ H

private def bmsRamsey {n r : ℕ} (G : BMSEdges n)
    (v : Fin r → ℕ) (H : (i : Fin r) → BMSEdges (v i)) : Prop :=
  ∀ color : {e // e ∈ G} → Fin r, ∃ i : Fin r, ∃ f : Fin (v i) ↪ Fin n,
    ∃ hsub : bmsCopyEdges (H i) f ⊆ G, ∀ e : {e // e ∈ bmsCopyEdges (H i) f},
      color ⟨e.val,hsub e.property⟩ = i

def claim_14 : Prop :=
  ∀ h : ℕ, ∀ H : BMSEdges h, bmsUniformEdges 2 H → bmsCycle H → ∀ r : ℕ, 0 < r →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : ℕ → ℝ, bmsProbabilities p →
      let pr := fun n => bmsGraphProb n 2 (p n) (fun G => bmsRamsey G (fun _ : Fin r => h) (fun _ => H))
      ((∀ᶠ n in Filter.atTop, C*bmsThreshold H 2 n ≤ p n) → bmsEventAlmostSure pr) ∧
      ((∀ᶠ n in Filter.atTop, p n ≤ c*bmsThreshold H 2 n) → Filter.Tendsto pr Filter.atTop (nhds 0))

private noncomputable def bmsAsymmetricDensity {h j : ℕ} (H : BMSEdges h) (J : BMSEdges j) : ℝ := by
  classical
  let support := ((Finset.univ : Finset (Fin h)).powerset).filter (fun V => 2 < V.card)
  let pairs := support.biUnion (fun V => (H.filter (fun e => e ⊆ V)).powerset.image (fun S => (V,S)))
  exact sSup ((fun x : Finset (Fin h) × BMSEdges h =>
    (x.2.card:ℝ)/((x.1.card:ℝ)-2+1/bmsDensity J 2)) '' (pairs : Set _))

private def bmsStrictlyBalanced {h : ℕ} (H : BMSEdges h) : Prop := by
  classical
  exact 2 < h ∧ ∀ V : Finset (Fin h), 2 < V.card → ∀ S ⊆ H,
    (∀ e ∈ S, e ⊆ V) → (V ≠ Finset.univ ∨ S ≠ H) →
      (S.card-1:ℝ)/((V.card:ℝ)-2) < (H.card-1:ℝ)/((h:ℝ)-2)

private def bmsRamseyInputs {r : ℕ} {v : Fin r → ℕ} (H : (i : Fin r) → BMSEdges (v i)) : Prop :=
  (∀ i, bmsUniformEdges 2 (H i) ∧ 1 < bmsDensity (H i) 2) ∧
    Antitone (fun i => bmsDensity (H i) 2)

def claim_15 : Prop :=
  ∀ r : ℕ, ∀ hr : 2 ≤ r, ∀ v : Fin r → ℕ, ∀ H : (i : Fin r) → BMSEdges (v i),
    bmsRamseyInputs H →
      let d := bmsAsymmetricDensity (H ⟨0,by omega⟩) (H ⟨1,by omega⟩)
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : ℕ → ℝ, bmsProbabilities p →
        let pr := fun n => bmsGraphProb n 2 (p n) (fun G => bmsRamsey G v H)
        ((∀ᶠ (n : ℕ) in Filter.atTop, C*(n:ℝ)^(-1/d) ≤ p n) → bmsEventAlmostSure pr) ∧
        ((∀ᶠ (n : ℕ) in Filter.atTop, p n ≤ c*(n:ℝ)^(-1/d)) → Filter.Tendsto pr Filter.atTop (nhds 0))

def claim_16 : Prop :=
  ∀ r : ℕ, ∀ hr : 2 ≤ r, ∀ v : Fin r → ℕ, ∀ H : (i : Fin r) → BMSEdges (v i),
    bmsRamseyInputs H → bmsStrictlyBalanced (H ⟨0,by omega⟩) →
      let d := bmsAsymmetricDensity (H ⟨0,by omega⟩) (H ⟨1,by omega⟩)
      ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ → ℝ, bmsProbabilities p →
        (∀ᶠ (n : ℕ) in Filter.atTop, C*(n:ℝ)^(-1/d) ≤ p n) →
        bmsEventAlmostSure (fun n => bmsGraphProb n 2 (p n) (fun G => bmsRamsey G v H))

open scoped BigOperators

private noncomputable def bmsReadbackNeighbors {α : Type} [DecidableEq α]
    (G : Finset (Finset α)) (a : α) (B : Finset α) : Finset α := by
  classical
  exact B.filter (fun b => ({a,b} : Finset α) ∈ G)

private lemma bmsReadbackBetweenCard {α : Type} [DecidableEq α]
    (G : Finset (Finset α)) (A B : Finset α) (hAB : Disjoint A B) :
    (bmsBetween G A B).card = ∑ a ∈ A, (bmsReadbackNeighbors G a B).card := by
  classical
  let edges (a : α) := (bmsReadbackNeighbors G a B).image (fun b => ({a,b} : Finset α))
  have hE : bmsBetween G A B = A.biUnion edges := by
    ext e
    constructor
    · intro he
      obtain ⟨heG,a,ha,b,hb,rfl⟩ := Finset.mem_filter.mp he
      exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,heG⟩,rfl⟩⟩
    · intro he
      obtain ⟨a,ha,hea⟩ := Finset.mem_biUnion.mp he
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hea
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2,a,ha,b,(Finset.mem_filter.mp hb).1,rfl⟩
  have hd : (A : Set α).PairwiseDisjoint edges := by
    intro a ha a' ha' hne
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b',hb',hE'⟩ := Finset.mem_image.mp he'
    have heq : a = a' ∨ a = b' := Finset.mem_insert.mp (hE'.symm ▸ Finset.mem_insert_self a {b}) |>.imp_right Finset.mem_singleton.mp
    rcases heq with rfl | rfl
    · exact hne rfl
    · exact Finset.disjoint_left.mp hAB ha (Finset.mem_filter.mp hb').1
  rw [hE,Finset.card_biUnion hd]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.card_image_of_injOn
  intro b hb b' hb' hbb
  have hneq : b ≠ a := by
    rintro rfl
    exact Finset.disjoint_left.mp hAB ha (Finset.mem_filter.mp hb).1
  change ({a,b}:Finset α) = {a,b'} at hbb
  have hmem : b ∈ ({a,b'} : Finset α) := hbb ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hmem).resolve_left hneq)

private def bmsReadbackPartInjection {h : ℕ} {sizes : Fin h → ℕ} (i : Fin h) :
    Fin (sizes i) ↪ BMSBlowUpVertex sizes :=
  ⟨fun x => ⟨i,x⟩,fun _ _ h => by simpa using h⟩

private lemma bmsReadbackPartMapSubset {h : ℕ} {sizes : Fin h → ℕ} {i : Fin h}
    (A : Finset (Fin (sizes i))) : A.map (bmsReadbackPartInjection i) ⊆ bmsBlowUpPart sizes i := by
  classical
  intro x hx
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩

private lemma bmsReadbackPartMapUniv {h : ℕ} {sizes : Fin h → ℕ} (i : Fin h) :
    Finset.univ.map (@bmsReadbackPartInjection h sizes i) = bmsBlowUpPart sizes i := by
  classical
  apply Finset.Subset.antisymm (bmsReadbackPartMapSubset _)
  rintro ⟨j,v⟩ hx
  have he : j = i := (Finset.mem_filter.mp hx).2
  subst j
  exact Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩

private lemma bmsReadbackPartCard {h : ℕ} {sizes : Fin h → ℕ} (i : Fin h) :
    (bmsBlowUpPart sizes i).card = sizes i := by
  rw [← bmsReadbackPartMapUniv,Finset.card_map,Finset.card_univ,Fintype.card_fin]

private def bmsReadbackAdjacent {h : ℕ} {sizes : Fin h → ℕ} (G : BMSBlowUpEdges sizes)
    (i j : Fin h) (a : Fin (sizes i)) (b : Fin (sizes j)) : Prop :=
  ({⟨i,a⟩,⟨j,b⟩} : Finset (BMSBlowUpVertex sizes)) ∈ G

private noncomputable def bmsReadbackPartNeighbors {h : ℕ} {sizes : Fin h → ℕ}
    (G : BMSBlowUpEdges sizes) (i j : Fin h) (a : Fin (sizes i)) (B : Finset (Fin (sizes j))) :
    Finset (Fin (sizes j)) := by
  classical
  exact B.filter (bmsReadbackAdjacent G i j a)

private lemma bmsReadbackPartDensity {h : ℕ} {sizes : Fin h → ℕ} (G : BMSBlowUpEdges sizes)
    {i j : Fin h} (hij : i ≠ j) (A : Finset (Fin (sizes i))) (B : Finset (Fin (sizes j))) :
    bmsBipartiteDensity G (A.map (bmsReadbackPartInjection i)) (B.map (bmsReadbackPartInjection j)) =
    (∑ a ∈ A, ((bmsReadbackPartNeighbors G i j a B).card : ℝ)) / ((A.card:ℝ)*B.card) := by
  classical
  have hab : Disjoint (A.map (bmsReadbackPartInjection i)) (B.map (bmsReadbackPartInjection j)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hy
    exact hij (congrArg Sigma.fst he).symm
  unfold bmsBipartiteDensity
  rw [bmsReadbackBetweenCard _ _ _ hab,Finset.card_map,Finset.card_map,Finset.sum_map,Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  have he : bmsReadbackNeighbors G (bmsReadbackPartInjection i a) (B.map (bmsReadbackPartInjection j)) =
      (bmsReadbackPartNeighbors G i j a B).map (bmsReadbackPartInjection j) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hb,hAdj⟩ := Finset.mem_filter.mp hx
      obtain ⟨b,hb',rfl⟩ := Finset.mem_map.mp hb
      exact Finset.mem_map.mpr ⟨b,Finset.mem_filter.mpr ⟨hb',hAdj⟩,rfl⟩
    · intro hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨b,(Finset.mem_filter.mp hb).1,rfl⟩,(Finset.mem_filter.mp hb).2⟩
  rw [he,Finset.card_map]

private lemma bmsReadbackCanonicalPairs {h : ℕ} {H : BMSEdges h} (hH : bmsUniformEdges 2 H)
    {sizes : Fin h → ℕ} (G : BMSBlowUpEdges sizes) (f : ∀ i, Fin (sizes i)) :
    bmsCanonicalCopy H G f ↔ ∀ i j : Fin h, i ≠ j → ({i,j}:Finset (Fin h)) ∈ H →
      bmsReadbackAdjacent G i j (f i) (f j) := by
  classical
  constructor
  · intro hf i j _ hij
    simpa [bmsReadbackAdjacent] using hf {i,j} hij
  · intro hf e he
    have hcard : e.card = 2 := (Finset.mem_powersetCard.mp (hH he)).2
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hcard
    simpa [bmsReadbackAdjacent] using hf i j hij he

private abbrev BMSReadbackRatio := {a : ℝ // 0 < a ∧ a ≤ 1}
private abbrev BMSReadbackDensity := {a : ℝ // 0 < a ∧ a < 1}

private def bmsReadbackNoHole {h : ℕ} {H : BMSEdges h} {sizes : Fin h → ℕ}
    (G : BMSBlowUpEdges sizes) (δ : BMSReadbackRatio → BMSReadbackDensity) (α₀ : ℝ) : Prop :=
  ∀ a : BMSReadbackRatio, α₀ ≤ a.val → ∀ i j : Fin h, i ≠ j → ({i,j}:Finset (Fin h)) ∈ H →
    ∀ A ⊆ bmsBlowUpPart sizes i, ∀ B ⊆ bmsBlowUpPart sizes j,
      a.val*sizes i ≤ (A.card:ℝ) → a.val*sizes j ≤ (B.card:ℝ) →
      (δ a).val ≤ bmsBipartiteDensity G A B

private lemma bmsReadbackFewBadRows {h : ℕ} {H : BMSEdges h} {sizes : Fin h → ℕ}
    (G : BMSBlowUpEdges sizes) (δ : BMSReadbackRatio → BMSReadbackDensity) (α₀ : ℝ)
    (hhole : bmsReadbackNoHole (H := H) G δ α₀) (hpos : ∀ i, 0 < sizes i)
    (a : BMSReadbackRatio) (ha : α₀ ≤ a.val) {i j : Fin h} (hij : i≠j)
    (he : ({i,j}:Finset (Fin h)) ∈ H) (A : Finset (Fin (sizes i))) (B : Finset (Fin (sizes j)))
    (hB : a.val*sizes j ≤ (B.card:ℝ)) :
    (((A.filter (fun u => ((bmsReadbackPartNeighbors G i j u B).card:ℝ) < (δ a).val*B.card)).card):ℝ) ≤
      a.val*sizes i := by
  classical
  let bad := A.filter (fun u => ((bmsReadbackPartNeighbors G i j u B).card:ℝ) < (δ a).val*B.card)
  change (bad.card:ℝ) ≤ a.val*sizes i
  by_contra! hbad
  have hpa : (0:ℝ) < a.val * sizes i := mul_pos a.property.1 (by exact_mod_cast hpos i)
  have hpb : (0:ℝ) < a.val * sizes j := mul_pos a.property.1 (by exact_mod_cast hpos j)
  have hbadpos : (0:ℝ) < bad.card := hpa.trans hbad
  have hbadne : bad.Nonempty := Finset.card_pos.mp (by exact_mod_cast hbadpos)
  have hlo := hhole a ha i j hij he (bad.map (bmsReadbackPartInjection i))
    (bmsReadbackPartMapSubset _) (B.map (bmsReadbackPartInjection j)) (bmsReadbackPartMapSubset _)
    (by simpa only [Finset.card_map] using hbad.le) (by rwa [Finset.card_map])
  rw [bmsReadbackPartDensity G hij] at hlo
  have hlo' := (le_div_iff₀ (mul_pos hbadpos (hpb.trans_le hB))).mp hlo
  have hsum : (∑ u ∈ bad, ((bmsReadbackPartNeighbors G i j u B).card:ℝ)) <
      ∑ _u ∈ bad, (δ a).val * B.card := by
    apply Finset.sum_lt_sum_of_nonempty hbadne
    intro u hu
    exact (Finset.mem_filter.mp hu).2
  simp only [Finset.sum_const,nsmul_eq_mul] at hsum
  linarith only [hlo',hsum]

private noncomputable def bmsReadbackScale (h : ℕ) (b : BMSReadbackRatio) : BMSReadbackRatio :=
  ⟨b.val/(2*(h+1)),
    div_pos b.property.1 (by positivity),
    (div_le_one (by positivity)).mpr (by linarith [b.property.2, Nat.cast_nonneg (α := ℝ) h])⟩

private noncomputable def bmsReadbackSchedule (h : ℕ) (δ : BMSReadbackRatio → BMSReadbackDensity) :
    ℕ → BMSReadbackRatio
  | 0 => ⟨1,by norm_num,le_rfl⟩
  | n+1 =>
    let b := bmsReadbackSchedule h δ n
    let q := δ (bmsReadbackScale h b)
    ⟨b.val*q.val,mul_pos b.property.1 q.property.1,
      (mul_le_of_le_one_right b.property.1.le q.property.2.le).trans b.property.2⟩

private lemma bmsReadbackScheduleAnti (h : ℕ) (δ : BMSReadbackRatio → BMSReadbackDensity) :
    Antitone (fun n => (bmsReadbackSchedule h δ n).val) := by
  apply antitone_nat_of_succ_le
  intro n
  exact mul_le_of_le_one_right (bmsReadbackSchedule h δ n).property.1.le
    (δ (bmsReadbackScale h (bmsReadbackSchedule h δ n))).property.2.le

private lemma bmsReadbackScaleMono (h : ℕ) {b b' : BMSReadbackRatio} (hle : b.val ≤ b'.val) :
    (bmsReadbackScale h b).val ≤ (bmsReadbackScale h b').val := div_le_div_of_nonneg_right hle (by positivity)

private noncomputable def bmsReadbackGoodRows {h : ℕ} {H : BMSEdges h} {sizes : Fin h → ℕ}
    (G : BMSBlowUpEdges sizes) (C : ∀ i, Finset (Fin (sizes i)))
    (R : Finset (Fin h)) (i : Fin h) (q : ℝ) : Finset (Fin (sizes i)) := by
  classical
  exact (C i).filter (fun u => ∀ j ∈ R.erase i, ({i,j}:Finset (Fin h)) ∈ H →
    q*(C j).card ≤ ((bmsReadbackPartNeighbors G i j u (C j)).card:ℝ))

private lemma bmsReadbackGoodRowsLarge {h : ℕ} {H : BMSEdges h} {sizes : Fin h → ℕ}
    (G : BMSBlowUpEdges sizes) (δ : BMSReadbackRatio → BMSReadbackDensity) (α₀ : ℝ)
    (hhole : bmsReadbackNoHole (H := H) G δ α₀) (hpos : ∀ i, 0 < sizes i)
    (b : BMSReadbackRatio) (ha : α₀ ≤ (bmsReadbackScale h b).val)
    (C : ∀ i, Finset (Fin (sizes i))) (R : Finset (Fin h)) (i : Fin h) (hi : i ∈ R)
    (hC : ∀ j ∈ R, b.val*sizes j ≤ ((C j).card:ℝ)) :
    (b.val/2)*sizes i ≤ ((bmsReadbackGoodRows (H := H) G C R i (δ (bmsReadbackScale h b)).val).card:ℝ) := by
  classical
  let a := bmsReadbackScale h b
  let q := (δ a).val
  let Adj := (R.erase i).filter (fun j => ({i,j}:Finset (Fin h)) ∈ H)
  let bad (j : Fin h) := (C i).filter (fun u => ((bmsReadbackPartNeighbors G i j u (C j)).card:ℝ) < q*(C j).card)
  let Good := bmsReadbackGoodRows (H := H) G C R i q
  change (b.val/2)*sizes i ≤ (Good.card:ℝ)
  have ha_le : a.val ≤ b.val := by
    change b.val/(2*(h+1)) ≤ b.val
    exact div_le_self b.property.1.le (by linarith [Nat.cast_nonneg (α := ℝ) h])
  have hbad (j : Fin h) (hj : j ∈ Adj) : ((bad j).card:ℝ) ≤ a.val*sizes i := by
    have hr := Finset.mem_filter.mp hj
    have hjR := Finset.mem_erase.mp hr.1
    exact bmsReadbackFewBadRows G δ α₀ hhole hpos a ha hjR.1.symm hr.2 (C i) (C j)
      ((mul_le_mul_of_nonneg_right ha_le (by positivity)).trans (hC j hjR.2))
  have hcompl : (C i).filter (fun u => u ∉ Good) ⊆ Adj.biUnion bad := by
    intro u hu
    obtain ⟨huC, huG⟩ := Finset.mem_filter.mp hu
    have hfailed : ¬ ∀ j ∈ R.erase i, ({i,j}:Finset (Fin h)) ∈ H →
        q*(C j).card ≤ ((bmsReadbackPartNeighbors G i j u (C j)).card:ℝ) := by
      intro hp
      exact huG (Finset.mem_filter.mpr ⟨huC,hp⟩)
    push Not at hfailed
    obtain ⟨j,hj,he,hdeg⟩ := hfailed
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,he⟩,Finset.mem_filter.mpr ⟨huC,hdeg⟩⟩
  have hcount : (((C i).filter (fun u => u ∉ Good)).card:ℝ) ≤ b.val/2 * sizes i := by
    have hh : (Adj.card:ℝ) ≤ h+1 := by
      exact_mod_cast (show Adj.card ≤ h+1 from (Finset.card_le_univ _).trans (by simp))
    calc
      _ ≤ ((Adj.biUnion bad).card:ℝ) := by exact_mod_cast Finset.card_le_card hcompl
      _ ≤ ∑ j ∈ Adj, ((bad j).card:ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s := Adj) (t := bad))
      _ ≤ ∑ _j ∈ Adj, a.val*sizes i := Finset.sum_le_sum hbad
      _ = (Adj.card:ℝ)*(a.val*sizes i) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (h+1)*(a.val*sizes i) := mul_le_mul_of_nonneg_right hh (mul_nonneg a.property.1.le (by positivity))
      _ = b.val/2*sizes i := by
        change (h+1)*((b.val/(2*(h+1)))*(sizes i:ℝ)) = _
        have he : (h:ℝ)+1 ≠ 0 := by positivity
        field_simp
  have hGood : (C i).filter (fun u => u ∈ Good) = Good := by
    ext u
    exact Finset.mem_filter.trans ⟨And.right,fun hu => ⟨(Finset.mem_filter.mp hu).1,hu⟩⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := C i) (p := fun u => u ∈ Good)
  rw [hGood] at hsum
  have hsum' : (Good.card:ℝ)+((C i).filter (fun u => u ∉ Good)).card = (C i).card := by exact_mod_cast hsum
  linarith [hC i hi]

private noncomputable def bmsReadbackWithin {h : ℕ} (H : BMSEdges h) {sizes : Fin h → ℕ}
    (G : BMSBlowUpEdges sizes) (C : ∀ i, Finset (Fin (sizes i))) :
    Finset (∀ i, Fin (sizes i)) := by
  classical
  exact (Fintype.piFinset C).filter (bmsCanonicalCopy H G)

private def bmsReadbackFixedCompatible {h : ℕ} (H : BMSEdges h) {sizes : Fin h → ℕ}
    (G : BMSBlowUpEdges sizes) (C : ∀ i, Finset (Fin (sizes i))) (R : Finset (Fin h)) : Prop :=
  ∀ i ∉ R, ∀ j, i ≠ j → ({i,j}:Finset (Fin h)) ∈ H → ∀ x ∈ C i, ∀ y ∈ C j,
    bmsReadbackAdjacent G i j x y

private noncomputable def bmsReadbackNext {h : ℕ} (H : BMSEdges h) {sizes : Fin h → ℕ}
    (G : BMSBlowUpEdges sizes) (C : ∀ i, Finset (Fin (sizes i))) (R : Finset (Fin h))
    (i : Fin h) (u : Fin (sizes i)) (j : Fin h) : Finset (Fin (sizes j)) := by
  classical
  exact if he : i = j then {he ▸ u}
    else if j ∈ R ∧ ({i,j}:Finset (Fin h)) ∈ H then bmsReadbackPartNeighbors G i j u (C j) else C j

private lemma bmsReadbackNextOwn {h : ℕ} (H : BMSEdges h) {sizes : Fin h → ℕ}
    (G : BMSBlowUpEdges sizes) (C : ∀ i, Finset (Fin (sizes i))) (R : Finset (Fin h))
    (i : Fin h) (u : Fin (sizes i)) : bmsReadbackNext H G C R i u i = {u} := by
  simp [bmsReadbackNext]

private lemma bmsReadbackNextSubset {h : ℕ} (H : BMSEdges h) {sizes : Fin h → ℕ}
    (G : BMSBlowUpEdges sizes) (C : ∀ i, Finset (Fin (sizes i))) (R : Finset (Fin h))
    (i : Fin h) (u : Fin (sizes i)) (hu : u ∈ C i) (j : Fin h) :
    bmsReadbackNext H G C R i u j ⊆ C j := by
  classical
  by_cases hij : i=j
  · subst j
    simpa [bmsReadbackNext] using Finset.singleton_subset_iff.mpr hu
  · by_cases he : j ∈ R ∧ ({i,j}:Finset (Fin h)) ∈ H
    · simp only [bmsReadbackNext,hij,dite_false,he]
      exact Finset.filter_subset _ _
    · simp [bmsReadbackNext,hij,he]

private lemma bmsReadbackNextCompatible {h : ℕ} (H : BMSEdges h) {sizes : Fin h → ℕ}
    (G : BMSBlowUpEdges sizes) (C : ∀ i, Finset (Fin (sizes i))) (R : Finset (Fin h))
    (i : Fin h) (u : Fin (sizes i)) (hu : u ∈ C i)
    (hfix : bmsReadbackFixedCompatible H G C (insert i R)) :
    bmsReadbackFixedCompatible H G (bmsReadbackNext H G C R i u) R := by
  classical
  intro a ha b hab he x hx y hy
  have hyC := bmsReadbackNextSubset H G C R i u hu b hy
  by_cases hai : a=i
  · subst a
    rw [bmsReadbackNextOwn] at hx
    have hxu : x = u := Finset.mem_singleton.mp hx
    subst x
    by_cases hbR : b ∈ R
    · simp only [bmsReadbackNext, hab,dite_false,hbR,he,and_self,ite_true] at hy
      exact (Finset.mem_filter.mp hy).2
    · have hb : b ∉ insert i R := by simp [hab.symm,hbR]
      have he' : ({b,i}:Finset (Fin h)) ∈ H := Finset.pair_comm i b ▸ he
      have hreverse := hfix b hb i hab.symm he' y hyC u hu
      change ({⟨b,y⟩,⟨i,u⟩}:Finset (BMSBlowUpVertex sizes)) ∈ G at hreverse
      change ({⟨i,u⟩,⟨b,y⟩}:Finset (BMSBlowUpVertex sizes)) ∈ G
      exact Finset.pair_comm (⟨b,y⟩ : BMSBlowUpVertex sizes) ⟨i,u⟩ ▸ hreverse
  · have ha' : a ∉ insert i R := by simp [hai,ha]
    exact hfix a ha' b hab he x (bmsReadbackNextSubset H G C R i u hu a hx) y hyC

private lemma bmsReadbackCount {h : ℕ} (H : BMSEdges h) (hH : bmsUniformEdges 2 H)
    {sizes : Fin h → ℕ} (G : BMSBlowUpEdges sizes) (hpos : ∀ i, 0 < sizes i)
    (δ : BMSReadbackRatio → BMSReadbackDensity)
    (hhole : bmsReadbackNoHole (H := H) G δ (bmsReadbackScale h (bmsReadbackSchedule h δ h)).val)
    (R : Finset (Fin h)) (t : ℕ) (ht : t+R.card = h) (C : ∀ i, Finset (Fin (sizes i)))
    (hlarge : ∀ i ∈ R, (bmsReadbackSchedule h δ t).val*sizes i ≤ ((C i).card:ℝ))
    (hne : ∀ i ∉ R, (C i).Nonempty) (hfix : bmsReadbackFixedCompatible H G C R) :
    (((bmsReadbackSchedule h δ h).val/2)^R.card) * (∏ i ∈ R, (sizes i:ℝ)) ≤
      ((bmsReadbackWithin H G C).card:ℝ) := by
  classical
  induction R using Finset.induction_on generalizing t C with
  | empty =>
    let f (i : Fin h) := Classical.choose (hne i (by simp))
    have hf (i : Fin h) : f i ∈ C i := Classical.choose_spec (hne i (by simp))
    have hC : bmsCanonicalCopy H G f := by
      apply (bmsReadbackCanonicalPairs hH G f).mpr
      intro i j hij he
      exact hfix i (by simp) j hij he (f i) (hf i) (f j) (hf j)
    have hmem : f ∈ bmsReadbackWithin H G C := Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hf,hC⟩
    simp only [Finset.card_empty,pow_zero,Finset.prod_empty,mul_one]
    exact_mod_cast (Finset.card_pos.mpr ⟨f,hmem⟩)
  | @insert i R hi ih =>
    let b := bmsReadbackSchedule h δ t
    let a := bmsReadbackScale h b
    let q := (δ a).val
    let γ := (bmsReadbackSchedule h δ h).val/2
    have hchart : (insert i R).card = R.card+1 := Finset.card_insert_of_notMem hi
    have ht' : (t+1)+R.card = h := by rw [hchart] at ht; omega
    have hb0 : (bmsReadbackSchedule h δ h).val ≤ b.val := bmsReadbackScheduleAnti h δ (by omega)
    have ha0 : (bmsReadbackScale h (bmsReadbackSchedule h δ h)).val ≤ a.val := bmsReadbackScaleMono h hb0
    let Good := bmsReadbackGoodRows (H := H) G C (insert i R) i q
    have hGood : γ*sizes i ≤ (Good.card:ℝ) := by
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb0 (by norm_num)) (by positivity)).trans
        (bmsReadbackGoodRowsLarge G δ _ hhole hpos b ha0 C (insert i R) i (Finset.mem_insert_self _ _) hlarge)
    let Next (u : Fin (sizes i)) := bmsReadbackNext H G C R i u
    let fibers (u : Fin (sizes i)) := bmsReadbackWithin H G (Next u)
    have hg (u : Fin (sizes i)) (hu : u ∈ Good) : u∈C i ∧
        ∀ j ∈ R, ({i,j}:Finset (Fin h)) ∈ H → q*(C j).card ≤ ((bmsReadbackPartNeighbors G i j u (C j)).card:ℝ) := by
      have hd := Finset.mem_filter.mp hu
      exact ⟨hd.1,fun j hj he => hd.2 j (by simp [Finset.erase_insert hi,hj]) he⟩
    have hrec (u : Fin (sizes i)) (hu : u ∈ Good) :
        γ^R.card * (∏ j ∈ R, (sizes j:ℝ)) ≤ (fibers u).card := by
      have hD (j : Fin h) (hj : j ∈ R) : (bmsReadbackSchedule h δ (t+1)).val*sizes j ≤ ((Next u j).card:ℝ) := by
        have hij : i≠j := fun he => hi (he.symm ▸ hj)
        have hj' : j∈insert i R := Finset.mem_insert_of_mem hj
        change (b.val*q)*sizes j ≤ ((Next u j).card:ℝ)
        by_cases he : ({i,j}:Finset (Fin h)) ∈ H
        · simp only [Next,bmsReadbackNext,hij,dite_false,hj,he,and_self,ite_true]
          have h₁ := mul_le_mul_of_nonneg_left (hlarge j hj') (δ a).property.1.le
          have h₂ := (hg u hu).2 j hj he
          linarith only [h₁,h₂]
        · simp only [Next,bmsReadbackNext,hij,dite_false,hj,he,and_false,ite_false]
          exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right b.property.1.le (δ a).property.2.le)
            (by positivity)).trans (hlarge j hj')
      have hDne (j : Fin h) (hj : j∉R) : (Next u j).Nonempty := by
        by_cases hij : i=j
        · subst j
          simp [Next,bmsReadbackNextOwn]
        · simp only [Next,bmsReadbackNext,hij,dite_false,hj,false_and,ite_false]
          exact hne j (by simp [Ne.symm hij,hj])
      exact ih (t+1) ht' (Next u) hD hDne (bmsReadbackNextCompatible H G C R i u (hg u hu).1 hfix)
    have hDis : (Good : Set (Fin (sizes i))).PairwiseDisjoint fibers := by
      intro u hu v hv huv
      apply Finset.disjoint_left.mpr
      intro f hf hg'
      have hfu := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1 i
      have hfv := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hg').1 i
      rw [show Next u i = {u} from bmsReadbackNextOwn H G C R i u] at hfu
      rw [show Next v i = {v} from bmsReadbackNextOwn H G C R i v] at hfv
      exact huv ((Finset.mem_singleton.mp hfu).symm.trans (Finset.mem_singleton.mp hfv))
    have hsub : Good.biUnion fibers ⊆ bmsReadbackWithin H G C := by
      intro f hf
      obtain ⟨u,hu,huf⟩ := Finset.mem_biUnion.mp hf
      obtain ⟨hA,hCf⟩ := Finset.mem_filter.mp huf
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j =>
        bmsReadbackNextSubset H G C R i u (hg u hu).1 j (Fintype.mem_piFinset.mp hA j)),hCf⟩
    change γ^(insert i R).card * (∏ j ∈ insert i R, (sizes j:ℝ)) ≤ _
    rw [hchart,Finset.prod_insert hi,pow_succ]
    calc
      _ = (γ*sizes i)*(γ^R.card * (∏ j ∈ R, (sizes j:ℝ))) := by ring
      _ ≤ Good.card * (γ^R.card * (∏ j ∈ R, (sizes j:ℝ))) := by
        apply mul_le_mul_of_nonneg_right hGood
        have hγ : 0 < γ := div_pos (bmsReadbackSchedule h δ h).property.1 (by norm_num)
        positivity
      _ = ∑ _u ∈ Good, γ^R.card * (∏ j ∈ R, (sizes j:ℝ)) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ u ∈ Good, ((fibers u).card:ℝ) := Finset.sum_le_sum hrec
      _ = ((Good.biUnion fibers).card:ℝ) := by rw [Finset.card_biUnion hDis,Nat.cast_sum]
      _ ≤ _ := by exact_mod_cast Finset.card_le_card hsub

theorem prove_claim_54 : claim_54 := by
  classical
  intro h H hH δ
  let b := bmsReadbackSchedule h δ h
  let α₀ := (bmsReadbackScale h b).val
  let γ := b.val/2
  have hγ : 0 < γ := div_pos b.property.1 (by norm_num)
  refine ⟨α₀,γ^h,(bmsReadbackScale h b).property.1,pow_pos hγ _,1,by decide,?_⟩
  intro sizes hsz G hG
  by_cases hHole : ∃ a : BMSReadbackRatio, α₀ ≤ a.val ∧ ∃ i j : Fin h, i ≠ j ∧
      ({i,j}:Finset (Fin h)) ∈ H ∧ ∃ A ⊆ bmsBlowUpPart sizes i, ∃ B ⊆ bmsBlowUpPart sizes j,
        a.val*sizes i ≤ (A.card:ℝ) ∧ a.val*sizes j ≤ (B.card:ℝ) ∧ bmsBipartiteDensity G A B < (δ a).val
  · exact Or.inr hHole
  · left
    have hn : bmsReadbackNoHole (H := H) G δ α₀ := by
      intro a ha i j hij he A hA B hB hAc hBc
      exact le_of_not_gt (fun hl => hHole ⟨a,ha,i,j,hij,he,A,hA,B,hB,hAc,hBc,hl⟩)
    let C (i : Fin h) : Finset (Fin (sizes i)) := Finset.univ
    have hC (i : Fin h) : (bmsReadbackSchedule h δ 0).val*sizes i ≤ ((C i).card:ℝ) := by
      simp [bmsReadbackSchedule,C]
    have heq : Fintype.piFinset C = (Finset.univ : Finset (∀ i, Fin (sizes i))) := by
      ext f
      simp [C]
    have hcount := bmsReadbackCount H hH G hsz δ hn Finset.univ 0 (by simp) C
      (fun i _ => hC i) (by simp) (by simp [bmsReadbackFixedCompatible])
    unfold bmsReadbackWithin at hcount
    rw [heq,Finset.card_univ,Fintype.card_fin] at hcount
    exact hcount

theorem prove_claim_12 : claim_12 := by
  classical
  intro h H hH d hd
  let q := min (d/2) (1/2)
  have hq : 0 < q := lt_min (by positivity) (by norm_num)
  have hq₁ : q < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let δ : BMSReadbackRatio → BMSReadbackDensity := fun _ => ⟨q,hq,hq₁⟩
  obtain ⟨α₀,ξ,hα,hξ,N,hN,hL⟩ := prove_claim_54 h H hH δ
  let ε := min α₀ q
  have hε : 0 < ε := lt_min hα hq
  refine ⟨ε,hε,N,?_⟩
  intro n hn m _ hm G hG
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (hN.trans_le hn)
  have hx : bmsCanonicalCount H G > 0 := by
    rcases hL (fun _ => n) (fun _ => hn) G hG.1 with hc | hh
    · exact_mod_cast (mul_pos hξ (Finset.prod_pos (fun _ _ => hn'))).trans_le hc
    · obtain ⟨a,ha,i,j,hij,he,A,hA,B,hB,hAc,hBc,hδ⟩ := hh
      have hεa : ε ≤ a.val := (min_le_left α₀ q).trans ha
      obtain ⟨hm',hreg⟩ := hG.2 i j hij he
      have eA : ε*(bmsBlowUpPart (fun _ : Fin h => n) i).card ≤ (A.card:ℝ) := by
        rw [bmsReadbackPartCard]
        exact (mul_le_mul_of_nonneg_right hεa hn'.le).trans hAc
      have eB : ε*(bmsBlowUpPart (fun _ : Fin h => n) j).card ≤ (B.card:ℝ) := by
        rw [bmsReadbackPartCard]
        exact (mul_le_mul_of_nonneg_right hεa hn'.le).trans hBc
      have hlower : d ≤ bmsBipartiteDensity G (bmsBlowUpPart (fun _ : Fin h => n) i)
          (bmsBlowUpPart (fun _ : Fin h => n) j) := by
        unfold bmsBipartiteDensity
        rw [hm',bmsReadbackPartCard,bmsReadbackPartCard]
        exact (le_div_iff₀ (mul_pos hn' hn')).mpr (by simpa [pow_two] using hm)
      have hreg' := (abs_le.mp (hreg A hA B hB eA eB)).1
      have hq_le : q ≤ d/2 := min_le_left _ _
      have hεq : ε ≤ q := min_le_right _ _
      change bmsBipartiteDensity G A B < q at hδ
      linarith
  obtain ⟨f,hf⟩ := Finset.card_pos.mp hx
  exact ⟨f,(Finset.mem_filter.mp hf).2⟩

open scoped BigOperators

private noncomputable def bmsRamseyMass {α : Type*} (p : ℝ) (U : Finset α) (E : Finset α → Prop) : ℝ := by
  classical
  exact ∑ G ∈ U.powerset, if E G then p^G.card * (1-p)^(U.card-G.card) else 0

private lemma bmsRamseyMass_total {α : Type*} (p : ℝ) (U : Finset α) :
    bmsRamseyMass p U (fun _ => True) = 1 := by
  classical
  unfold bmsRamseyMass
  simp only [ite_true]
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.sum_powerset_insert ha]
    have first : (∑ G ∈ U.powerset, p^G.card * (1-p)^(U.card+1-G.card)) = 1-p := by
      calc
        _ = (1-p) * (∑ G ∈ U.powerset, p^G.card * (1-p)^(U.card-G.card)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro G hG
          have hcard := Finset.card_le_card (Finset.mem_powerset.mp hG)
          rw [show U.card+1-G.card = (U.card-G.card)+1 by omega, pow_succ]
          ring
        _ = 1-p := by rw [ih, mul_one]
    have second : (∑ G ∈ U.powerset, p^(insert a G).card * (1-p)^(U.card+1-(insert a G).card)) = p := by
      calc
        _ = p * (∑ G ∈ U.powerset, p^G.card * (1-p)^(U.card-G.card)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro G hG
          have hs := Finset.mem_powerset.mp hG
          have hnot : a ∉ G := fun h => ha (hs h)
          rw [Finset.card_insert_of_notMem hnot, Nat.add_sub_add_right, pow_succ]
          ring
        _ = p := by rw [ih, mul_one]
    rw [first, second]
    ring

private def bmsRamseyTriangle : BMSEdges 3 := {{0,1},{0,2},{1,2}}

private lemma bmsRamseyTriangle_uniform : bmsUniformEdges 2 bmsRamseyTriangle := by
  unfold bmsUniformEdges bmsAllEdges
  decide

private lemma bmsRamseyTriangle_cycle : bmsCycle bmsRamseyTriangle := by
  refine ⟨3,by decide,Function.Embedding.refl _,?_⟩
  intro j
  refine ⟨by decide,?_⟩
  fin_cases j <;> decide

private lemma bmsRamseyTriangle_density : bmsDensity bmsRamseyTriangle 2 = 2 := by
  classical
  unfold bmsDensity
  let support := ((Finset.univ : Finset (Fin 3)).powerset).filter (fun V => 2 < V.card)
  let candidates := support.biUnion
    (fun V => (bmsRamseyTriangle.filter (fun e => e ⊆ V)).powerset.image (fun S => (V,S)))
  let f := fun x : Finset (Fin 3) × BMSEdges 3 => (x.2.card-1:ℝ)/((x.1.card:ℝ)-2)
  change sSup (f '' (candidates : Set _)) = 2
  have hTwo : 2 ∈ f '' (candidates : Set _) := by
    refine ⟨(Finset.univ,bmsRamseyTriangle),?_,?_⟩
    · apply Finset.mem_biUnion.mpr
      refine ⟨Finset.univ,?_,?_⟩
      · simp [support]
      · apply Finset.mem_image.mpr
        exact ⟨bmsRamseyTriangle, by simp, rfl⟩
    · have hcard : bmsRamseyTriangle.card = 3 := by decide
      norm_num [f,hcard]
  apply le_antisymm
  · apply csSup_le ⟨2,hTwo⟩
    rintro _ ⟨⟨V,S⟩,hmem,rfl⟩
    obtain ⟨W,hW,hw⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨T,hT,heq⟩ := Finset.mem_image.mp hw
    have h1 : W = V := congrArg Prod.fst heq
    have h2 : T = S := congrArg Prod.snd heq
    subst W
    subst T
    have hv := (Finset.mem_filter.mp hW).2
    have hc : V.card ≤ 3 := by simpa using Finset.card_le_univ V
    have hv3 : V.card = 3 := by omega
    have hcard : bmsRamseyTriangle.card = 3 := by decide
    have hs : S.card ≤ 3 := by
      exact (Finset.card_le_card ((Finset.mem_powerset.mp hT).trans (Finset.filter_subset _ _))).trans_eq hcard
    have hs' : (S.card : ℝ) ≤ 3 := by exact_mod_cast hs
    norm_num [f,hv3]
    linarith
  · exact le_csSup (candidates.finite_toSet.image f).bddAbove hTwo

private def bmsRamseyPackedA {k : ℕ} (x : Fin k × Fin k) : Fin (4*k) := ⟨x.1,by omega⟩
private def bmsRamseyPackedB {k : ℕ} (x : Fin k × Fin k) : Fin (4*k) := ⟨k+x.2,by omega⟩
private def bmsRamseyPackedC {k : ℕ} (x : Fin k × Fin k) : Fin (4*k) := ⟨2*k+x.1+x.2,by omega⟩

private def bmsRamseyPackedEmbedding {k : ℕ} (x : Fin k × Fin k) : Fin 3 ↪ Fin (4*k) := by
  refine ⟨![bmsRamseyPackedA x,bmsRamseyPackedB x,bmsRamseyPackedC x],?_⟩
  intro a b e
  have h := congrArg Fin.val e
  fin_cases a <;> fin_cases b <;> simp [bmsRamseyPackedA,bmsRamseyPackedB,bmsRamseyPackedC] at h ⊢ <;> omega

private def bmsRamseyPackedTriangle {k : ℕ} (x : Fin k × Fin k) : BMSEdges (4*k) :=
  bmsCopyEdges bmsRamseyTriangle (bmsRamseyPackedEmbedding x)

private lemma bmsRamseyPackedTriangle_card {k : ℕ} (x : Fin k × Fin k) :
    (bmsRamseyPackedTriangle x).card = 3 := by
  have hcard : bmsRamseyTriangle.card = 3 := by decide
  simpa [bmsRamseyPackedTriangle,bmsCopyEdges] using hcard

private lemma bmsRamseyPackedTriangle_edges {k : ℕ} (x : Fin k × Fin k) :
    bmsRamseyPackedTriangle x = {{bmsRamseyPackedA x,bmsRamseyPackedB x},
      {bmsRamseyPackedA x,bmsRamseyPackedC x}, {bmsRamseyPackedB x,bmsRamseyPackedC x}} := by
  simp [bmsRamseyPackedTriangle,bmsCopyEdges,bmsRamseyTriangle,bmsRamseyPackedEmbedding]
  rfl

private lemma bmsRamseyPackedTriangle_subset {k : ℕ} (x : Fin k × Fin k) :
    bmsRamseyPackedTriangle x ⊆ bmsAllEdges (4*k) 2 := by
  classical
  intro e he
  obtain ⟨E,hE,rfl⟩ := Finset.mem_map.mp he
  have hc := (Finset.mem_powersetCard.mp (bmsRamseyTriangle_uniform hE)).2
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simpa using hc⟩

private lemma bmsRamseyOrderedPair {n : ℕ} {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (e : ({a,b} : Finset (Fin n)) = {c,d}) : a = c ∧ b = d := by
  classical
  have ha : a = c ∨ a = d := by
    have h : a ∈ ({a,b}:Finset (Fin n)) := by simp
    rw [e] at h
    simpa using h
  have hb : b = c ∨ b = d := by
    have h : b ∈ ({a,b}:Finset (Fin n)) := by simp
    rw [e] at h
    simpa using h
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · rw [ha,hb] at hab; exact (lt_irrefl _ hab).elim
  · exact ⟨ha,hb⟩
  · rw [ha,hb] at hab; exact (lt_asymm hcd hab).elim
  · rw [ha,hb] at hab; exact (lt_irrefl _ hab).elim

private lemma bmsRamseyPacked_unique {k : ℕ} (x y : Fin k × Fin k) {e : Finset (Fin (4*k))}
    (hx : e ∈ bmsRamseyPackedTriangle x) (hy : e ∈ bmsRamseyPackedTriangle y) : x = y := by
  classical
  rw [bmsRamseyPackedTriangle_edges] at hx hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
  all_goals
    obtain ⟨hl,hr⟩ := bmsRamseyOrderedPair
      (by simp [bmsRamseyPackedA,bmsRamseyPackedB,bmsRamseyPackedC]; omega)
      (by simp [bmsRamseyPackedA,bmsRamseyPackedB,bmsRamseyPackedC]; omega) (hx.symm.trans hy)
    have h₁ := congrArg (fun z : Fin (4*k) => z.val) hl
    have h₂ := congrArg (fun z : Fin (4*k) => z.val) hr
    simp [bmsRamseyPackedA,bmsRamseyPackedB,bmsRamseyPackedC] at h₁ h₂
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma bmsRamseyMass_le {α : Type*} (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (U : Finset α) (E F : Finset α → Prop) (h : ∀ G ⊆ U, E G → F G) :
    bmsRamseyMass p U E ≤ bmsRamseyMass p U F := by
  classical
  unfold bmsRamseyMass
  apply Finset.sum_le_sum
  intro G hG
  by_cases hE : E G
  · simp [hE,h G (Finset.mem_powerset.mp hG) hE]
  · simp only [hE,ite_false]
    split_ifs <;> positivity

private lemma bmsRamseyMass_congr {α : Type*} (p : ℝ) (U : Finset α) (E F : Finset α → Prop)
    (h : ∀ G ⊆ U, E G ↔ F G) : bmsRamseyMass p U E = bmsRamseyMass p U F := by
  classical
  unfold bmsRamseyMass
  apply Finset.sum_congr rfl
  intro G hG
  rw [propext (h G (Finset.mem_powerset.mp hG))]

private lemma bmsRamseyMass_compl {α : Type*} (p : ℝ) (U : Finset α) (E : Finset α → Prop) :
    bmsRamseyMass p U (fun G => ¬ E G) = 1 - bmsRamseyMass p U E := by
  classical
  apply eq_sub_of_add_eq
  calc
    _ = bmsRamseyMass p U (fun _ => True) := by
      unfold bmsRamseyMass
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro G _
      by_cases hG : E G <;> simp [hG]
    _ = 1 := bmsRamseyMass_total p U

private lemma bmsRamseyMass_full {α : Type*} (p : ℝ) (U : Finset α) :
    bmsRamseyMass p U (fun G => U ⊆ G) = p^U.card := by
  classical
  unfold bmsRamseyMass
  rw [Finset.sum_eq_single U]
  · simp
  · intro G hG hne
    have hnot : ¬ U ⊆ G := fun hh => hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hG) hh)
    simp [hnot]
  · simp

private lemma bmsRamseyMass_union {α : Type*} [DecidableEq α] (p : ℝ)
    (A B : Finset α) (hab : Disjoint A B) (P Q : Finset α → Prop) :
    bmsRamseyMass p (A∪B) (fun G => P (G∩A) ∧ Q (G∩B)) =
      bmsRamseyMass p A P * bmsRamseyMass p B Q := by
  classical
  unfold bmsRamseyMass
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product A.powerset B.powerset (fun x =>
    (if P x.1 then p^x.1.card * (1-p)^(A.card-x.1.card) else 0) *
    (if Q x.2 then p^x.2.card * (1-p)^(B.card-x.2.card) else 0))]
  apply Finset.sum_bij (fun G _ => (G∩A,G∩B))
  · intro G hG
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro G hG J hJ hEq
    have h₁ : G∩A = J∩A := congrArg Prod.fst hEq
    have h₂ : G∩B = J∩B := congrArg Prod.snd hEq
    have hg : (G∩A)∪(G∩B) = G := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hG)]
    have hj : (J∩A)∪(J∩B) = J := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hJ)]
    rw [← hg, ← hj, h₁, h₂]
  · rintro ⟨G,J⟩ h
    obtain ⟨hG,hJ⟩ := Finset.mem_product.mp h
    have hG' := Finset.mem_powerset.mp hG
    have hJ' := Finset.mem_powerset.mp hJ
    have ha : (G∪J)∩A = G := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hG',
        Finset.disjoint_iff_inter_eq_empty.mp (hab.symm.mono_left hJ'),Finset.union_empty]
    have hb : (G∪J)∩B = J := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hJ',
        Finset.disjoint_iff_inter_eq_empty.mp (hab.mono_left hG'),Finset.empty_union]
    exact ⟨G∪J,Finset.mem_powerset.mpr (Finset.union_subset_union hG' hJ'),by simp [ha,hb]⟩
  · intro G hG
    have hs := Finset.mem_powerset.mp hG
    have hdis : Disjoint (G∩A) (G∩B) := hab.mono Finset.inter_subset_right Finset.inter_subset_right
    have hadd : (G∩A).card+(G∩B).card = G.card := by
      rw [← Finset.card_union_of_disjoint hdis, ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hs]
    have hca : (G∩A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
    have hcb : (G∩B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    have hsub : (A∪B).card-G.card = (A.card-(G∩A).card)+(B.card-(G∩B).card) := by
      rw [Finset.card_union_of_disjoint hab,← hadd]
      omega
    dsimp
    by_cases ha : P (G∩A) <;> by_cases hb : Q (G∩B) <;> simp [ha,hb]
    rw [hsub,← hadd,pow_add,pow_add]
    ring

private lemma bmsRamseyMass_noBlocks {α β : Type*} [DecidableEq α] [DecidableEq β]
    (p : ℝ) (U : Finset α) (I : Finset β) (B : β → Finset α)
    (hsub : ∀ i ∈ I, B i ⊆ U) (hcard : ∀ i ∈ I, (B i).card = 3)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) :
    bmsRamseyMass p U (fun G => ∀ i ∈ I, ¬ B i ⊆ G) = (1-p^3)^I.card := by
  classical
  induction I using Finset.induction_on generalizing U with
  | empty => simpa using bmsRamseyMass_total p U
  | @insert i I hi ih =>
    have hiu : B i ⊆ U := hsub i (Finset.mem_insert_self _ _)
    let R := U\B i
    have hU : B i∪R = U := Finset.union_sdiff_of_subset hiu
    have hdis : Disjoint (B i) R := Finset.disjoint_sdiff
    have hjr (j : β) (hj : j ∈ I) : B j ⊆ R := by
      have hj' : j ∈ insert i I := Finset.mem_insert_of_mem hj
      have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
      apply Finset.subset_sdiff.mpr
      exact ⟨hsub j hj', (hpair i (Finset.mem_insert_self _ _) j hj' hij).symm⟩
    have heq := bmsRamseyMass_congr p U (fun G => ∀ j ∈ insert i I, ¬ B j ⊆ G)
      (fun G => (¬ B i ⊆ G∩B i) ∧ ∀ j ∈ I, ¬ B j ⊆ G∩R) (by
        intro G _
        rw [Finset.forall_mem_insert]
        have he : (B i ⊆ G∩B i) ↔ B i ⊆ G :=
          ⟨fun h => h.trans Finset.inter_subset_left,fun h => Finset.subset_inter h (Finset.Subset.refl _)⟩
        simp_rw [he]
        constructor
        · rintro ⟨hf,h⟩
          exact ⟨hf,fun j hj hg => h j hj (hg.trans Finset.inter_subset_left)⟩
        · rintro ⟨hf,h⟩
          exact ⟨hf,fun j hj hg => h j hj (Finset.subset_inter hg (hjr j hj))⟩)
    rw [heq, ← hU, bmsRamseyMass_union p _ _ hdis (fun G => ¬ B i ⊆ G)
      (fun G => ∀ j ∈ I, ¬ B j ⊆ G), bmsRamseyMass_compl, bmsRamseyMass_full,
      hcard i (Finset.mem_insert_self _ _), ih R hjr
        (fun j hj => hcard j (Finset.mem_insert_of_mem hj))
        (fun j hj k hk => hpair j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)),
      Finset.card_insert_of_notMem hi, pow_succ]
    ring

private lemma bmsRamseyPacked_lower (k : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    1-(1-p^3)^(k*k) ≤ bmsGraphProb (4*k) 2 p (fun G =>
      bmsRamsey G (fun _ : Fin 1 => 3) (fun _ => bmsRamseyTriangle)) := by
  classical
  let U := bmsAllEdges (4*k) 2
  let I : Finset (Fin k × Fin k) := Finset.univ
  let Q := fun G => ∀ x ∈ I, ¬ bmsRamseyPackedTriangle x ⊆ G
  have h := bmsRamseyMass_noBlocks p U I bmsRamseyPackedTriangle
    (fun x _ => bmsRamseyPackedTriangle_subset x)
    (fun x _ => bmsRamseyPackedTriangle_card x)
    (fun x _ y _ hne => Finset.disjoint_left.mpr (fun e hx hy => hne (bmsRamseyPacked_unique x y hx hy)))
  have hcard : I.card = k*k := by simp [I,Fintype.card_prod]
  rw [← hcard,← h,← bmsRamseyMass_compl]
  change bmsRamseyMass p U (fun G => ¬ Q G) ≤ bmsRamseyMass p U (fun G =>
      bmsRamsey G (fun _ : Fin 1 => 3) (fun _ => bmsRamseyTriangle))
  apply bmsRamseyMass_le p hp hp1
  intro G _ hQ color
  obtain ⟨x,_,hx⟩ : ∃ x ∈ I, bmsRamseyPackedTriangle x ⊆ G := by
    by_contra hnone
    exact hQ (fun x hx hsub => hnone ⟨x,hx,hsub⟩)
  refine ⟨0,bmsRamseyPackedEmbedding x,hx,?_⟩
  intro e
  exact Subsingleton.elim _ _

private noncomputable def bmsRamseyOneColorRate (a : ℝ) (n : ℕ) : ℝ :=
  if n=0 then 0 else a*(n:ℝ)^(-1/2:ℝ)

private lemma bmsRamseyOneColorRate_prob {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    bmsProbabilities (bmsRamseyOneColorRate a) := by
  intro n
  by_cases hn : n=0
  · simp [bmsRamseyOneColorRate,hn]
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h : (n:ℝ)^(-1/2:ℝ) ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  rw [bmsRamseyOneColorRate,ite_eq_right hn]
  exact ⟨by positivity, (mul_le_of_le_one_right ha.le h).trans ha1⟩

private lemma bmsRamseyOneColorRate_at_square (a : ℝ) {m : ℕ} (hm : 0 < m) :
    bmsRamseyOneColorRate a (4*(m*m)) = a/(2*(m:ℝ)) := by
  have hn : 4*(m*m) ≠ 0 := by positivity
  have hbase : ((4*(m*m) : ℕ) : ℝ) = ((2:ℝ)*m)^2 := by push_cast; ring
  rw [bmsRamseyOneColorRate,ite_eq_right hn,hbase,← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity : 0 ≤ (2:ℝ)*m)]
  norm_num [Real.rpow_neg_one,div_eq_mul_inv]

theorem refute_claim_14 : ¬ claim_14 := by
  intro printed
  obtain ⟨c,C,hc,_,h⟩ := printed 3 bmsRamseyTriangle bmsRamseyTriangle_uniform bmsRamseyTriangle_cycle 1 (by decide)
  let a := min c 1
  have ha : 0 < a := lt_min hc zero_lt_one
  have hac : a ≤ c := min_le_left _ _
  have ha1 : a ≤ 1 := min_le_right _ _
  let p := bmsRamseyOneColorRate a
  let pr := fun n => bmsGraphProb n 2 (p n) (fun G =>
      bmsRamsey G (fun _ : Fin 1 => 3) (fun _ => bmsRamseyTriangle))
  have hp : bmsProbabilities p := bmsRamseyOneColorRate_prob ha ha1
  have hrate : ∀ᶠ n in Filter.atTop, p n ≤ c*bmsThreshold bmsRamseyTriangle 2 n :=
    Filter.Eventually.of_forall fun n => by
      rw [bmsThreshold,bmsRamseyTriangle_density]
      by_cases hn : n=0
      · simp only [p,bmsRamseyOneColorRate,hn,ite_true]
        positivity
      · change bmsRamseyOneColorRate a n ≤ _
        rw [bmsRamseyOneColorRate,ite_eq_right hn]
        exact mul_le_mul_of_nonneg_right hac (by positivity)
  have h0 : Filter.Tendsto pr Filter.atTop (nhds 0) := (h p hp).2 hrate
  have hindex : Filter.Tendsto (fun m : ℕ => 4*(m*m)) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_atTop.mpr
    intro n
    refine ⟨max n 1,fun m hm => ?_⟩
    have hnm : n ≤ m := (le_max_left _ _).trans hm
    have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
    have hmul := Nat.mul_le_mul_left m hm1
    simp only [Nat.mul_one] at hmul
    omega
  have hsmall := (tendsto_order.mp (h0.comp hindex)).2 (1/2) (by norm_num)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hsmall
  obtain ⟨K,hK⟩ := exists_nat_gt (8/a^3)
  let m := max N (max K 1)
  have hm : 0 < m := by dsimp [m]; omega
  have hmN : N ≤ m := le_max_left _ _
  have hma : 8/a^3 < (m:ℝ) := hK.trans_le (by exact_mod_cast
    (show K ≤ m from (le_max_left K 1).trans (le_max_right N (max K 1))))
  have hLower := bmsRamseyPacked_lower (m*m) (p (4*(m*m))) (hp _).1 (hp _).2
  have hp0 := (hp (4*(m*m))).1
  have hp1 := (hp (4*(m*m))).2
  let q := p (4*(m*m))
  let T := (m*m)*(m*m)
  have hpow : (1-q^3)^T ≤ Real.exp (-(q^3)*(T:ℝ)) := by
    have hbase : 1-q^3 ≤ Real.exp (-(q^3)) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(q^3))
    have hq3 : q^3 ≤ 1 := (pow_le_pow_left₀ hp0 hp1 3).trans_eq (by norm_num)
    calc
      (1-q^3)^T ≤ (Real.exp (-(q^3)))^T := pow_le_pow_left₀ (sub_nonneg.mpr hq3) hbase T
      _ = Real.exp (-(q^3)*(T:ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]
  have hMany : 1 < q^3*(T:ℝ) := by
    have hmR : (0:ℝ) < m := by positivity
    have hmul : 8 < (m:ℝ)*a^3 := (div_lt_iff₀ (by positivity)).mp hma
    have heq : q^3*(T:ℝ) = ((m:ℝ)*a^3)/8 := by
      dsimp [q,p,T]
      rw [bmsRamseyOneColorRate_at_square a hm]
      push_cast
      field_simp
      ring
    rw [heq]
    linarith
  have hexp : Real.exp (-(q^3)*(T:ℝ)) ≤ 1/2 := by
    rw [neg_mul,Real.exp_neg,inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    linarith [Real.add_one_le_exp (q^3*(T:ℝ))]
  have hge : 1/2 ≤ pr (4*(m*m)) := by
    change 1-(1-q^3)^T ≤ pr (4*(m*m)) at hLower
    linarith [hpow.trans hexp]
  exact (not_lt_of_ge hge) (hN m hmN)

private noncomputable def bmsCopyFamily {h : ℕ} (H : BMSEdges h) (n : ℕ) :
    Finset (Finset (Fin n) × BMSEdges n) := by
  classical
  exact (Finset.univ : Finset (Fin h ↪ Fin n)).image
    (fun f => ((Finset.univ : Finset (Fin h)).map f,bmsCopyEdges H f))

private noncomputable def bmsCopyDegree {h n : ℕ} (H : BMSEdges h) (S : BMSEdges n) : ℕ := by
  classical
  exact ((bmsCopyFamily H n).filter (fun pair => S ⊆ pair.2)).card

private noncomputable def bmsCopyMaxDegree {h : ℕ} (H : BMSEdges h) (n t l : ℕ) : ℕ :=
  ((bmsAllEdges n t).powersetCard l).sup (bmsCopyDegree H)

def claim_49 : Prop :=
  ∀ h t : ℕ, 2 ≤ t → t < h → ∀ H : BMSEdges h, bmsUniformEdges t H → 0 < bmsDensity H t →
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, t ≤ n → ∀ l : ℕ, 1 ≤ l → l ≤ H.card →
      (bmsCopyMaxDegree H n t l : ℝ) ≤
        c*(bmsThreshold H t n)^(l-1)*((bmsCopyFamily H n).card:ℝ)/(n.choose t)

private noncomputable def bmsEmbeddingsCovering (h n : ℕ) (V : Finset (Fin n)) :
    Finset (Fin h ↪ Fin n) := by
  classical
  exact Finset.univ.filter (fun f => (V : Set (Fin n)) ⊆ Set.range f)

private lemma bmsDependentValues {h n : ℕ} {A : Type} {U : A → Fin h → Prop}
    {i j : A} {f : {u // U i u} → Fin n} {g : {u // U j u} → Fin n}
    (eq : (⟨i,f⟩ : Σ k, {u // U k u} → Fin n) = ⟨j,g⟩)
    (u : Fin h) (hi : U i u) (hj : U j u) : f ⟨u,hi⟩ = g ⟨u,hj⟩ := by
  obtain ⟨h₁,h₂⟩ := Sigma.mk.inj_iff.mp eq
  cases h₁
  rw [eq_of_heq h₂]

private lemma bmsCountEmbeddingsCovering {h n : ℕ} (V : Finset (Fin n)) (hV : V.card ≤ h) :
    (bmsEmbeddingsCovering h n V).card ≤ h.factorial*n^(h-V.card) := by
  classical
  let F := bmsEmbeddingsCovering h n V
  have hmap (f : F) (v : V) : ∃ j : Fin h, f.val j = v.val :=
    (Finset.mem_filter.mp f.property).2 v.property
  choose inv hinv using hmap
  let G (f : F) : V ↪ Fin h := ⟨inv f, fun x y hxy => Subtype.ext (by rw [← hinv f x, ← hinv f y,hxy])⟩
  let U (g : V ↪ Fin h) := {j : Fin h // j ∉ Set.range g}
  let ψ (f : F) : Σ g : V ↪ Fin h, U g → Fin n := ⟨G f, fun j => f.val j.val⟩
  have hinj : Function.Injective ψ := by
    intro f g he
    have hG : G f = G g := congrArg Sigma.fst he
    apply Subtype.ext
    apply Function.Embedding.ext
    intro j
    by_cases hj : j ∈ Set.range (G f)
    · obtain ⟨v,hv⟩ := hj
      have hGv : G f v = G g v := congrArg (fun j : V ↪ Fin h => j v) hG
      have hGv' : G g v = j := hGv.symm.trans hv
      exact ((congrArg f.val hv.symm).trans (hinv f v)).trans
        ((congrArg g.val hGv'.symm).trans (hinv g v)).symm
    · have hj' : j ∉ Set.range (G g) := hG ▸ hj
      exact bmsDependentValues (A := V ↪ Fin h) (U := fun k j => j ∉ Set.range k)
        (f := fun j => f.val j.val) (g := fun j => g.val j.val) he j hj hj'
  have hcard (g : V ↪ Fin h) : Fintype.card (U g) = h-V.card := by
    unfold U
    rw [Fintype.card_subtype_compl]
    have hRg : Fintype.card (Set.range g : Set (Fin h)) = Fintype.card V :=
      Fintype.card_congr (Equiv.ofInjective g g.injective).symm
    rw [hRg]
    simp
  have hF := Fintype.card_le_of_injective ψ hinj
  rw [Fintype.card_sigma] at hF
  have hsum : (∑ g : V ↪ Fin h, Fintype.card (U g → Fin n)) =
      h.descFactorial V.card*n^(h-V.card) := by
    simp [Fintype.card_fun, Fintype.card_embedding_eq, hcard, nsmul_eq_mul]
  rw [hsum] at hF
  have hd : h.descFactorial V.card ≤ h.factorial := by
    have he := Nat.factorial_mul_descFactorial hV
    have hh : 1 ≤ (h-V.card).factorial := Nat.factorial_pos _
    exact (by simpa using (Nat.mul_le_mul_right (h.descFactorial V.card) hh).trans_eq he)
  exact (by simpa [F] using hF.trans (Nat.mul_le_mul_right _ hd))

private lemma bmsCopyCoverBound {h n : ℕ} (H : BMSEdges h) (S : BMSEdges n)
    (hS : (S.biUnion id).card ≤ h) : bmsCopyDegree H S ≤ h.factorial*n^(h-(S.biUnion id).card) := by
  classical
  let F := bmsEmbeddingsCovering h n (S.biUnion id)
  let cp (f : Fin h ↪ Fin n) := ((Finset.univ : Finset (Fin h)).map f,bmsCopyEdges H f)
  have hi : ((bmsCopyFamily H n).filter (fun pair => S ⊆ pair.2)) ⊆ F.image cp := by
    intro e he
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
    refine Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    intro v hv
    obtain ⟨E,hE,hev⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨Q,_,rfl⟩ := Finset.mem_map.mp ((Finset.mem_filter.mp he).2 hE)
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hev
    exact ⟨u,rfl⟩
  exact ((Finset.card_le_card hi).trans Finset.card_image_le).trans (bmsCountEmbeddingsCovering _ hS)

private lemma bmsCopyFamilyLower {h : ℕ} (H : BMSEdges h) (n : ℕ) :
    n.choose h ≤ (bmsCopyFamily H n).card := by
  classical
  let V := (Finset.univ : Finset (Fin n)).powersetCard h
  have hex : ∀ i : V, ∃ f : Fin h ↪ Fin n, (Finset.univ : Finset (Fin h)).map f = i.val := by
    intro i
    let inv : i.val ≃ Fin h := Fintype.equivFinOfCardEq (by simpa using (Finset.mem_powersetCard.mp i.property).2)
    let f : Fin h ↪ Fin n := inv.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    refine ⟨f,?_⟩
    ext v
    constructor
    · intro hv
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
      exact (inv.symm j).property
    · intro hv
      exact Finset.mem_map.mpr ⟨inv ⟨v,hv⟩,Finset.mem_univ _,by simp [f]⟩
  choose f hf using hex
  let P (i : V) : bmsCopyFamily H n :=
    ⟨((Finset.univ : Finset (Fin h)).map (f i),bmsCopyEdges H (f i)),Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hinj : Function.Injective P := by
    intro i j hEq
    exact Subtype.ext ((hf i).symm.trans ((congrArg (Prod.fst ∘ Subtype.val) hEq).trans (hf j)))
  simpa [V,Finset.card_powersetCard] using Fintype.card_le_of_injective P hinj

private lemma bmsCopyUnionImage {h n : ℕ} (S : BMSEdges h) (f : Fin h ↪ Fin n) :
    (bmsCopyEdges S f).biUnion id = (S.biUnion id).map f := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨a,ha,hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_map.mpr ⟨u,Finset.mem_biUnion.mpr ⟨b,hb,hu⟩,rfl⟩
  · intro hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨b,hb,hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_map_of_mem _ hb,Finset.mem_map_of_mem _ hu⟩

private lemma bmsDensity_ge {h t : ℕ} (H T : BMSEdges h) (V : Finset (Fin h))
    (ht : t < V.card) (hT : T ⊆ H) (hs : ∀ e ∈ T, e ⊆ V) :
      (T.card-1:ℝ)/((V.card:ℝ)-t) ≤ bmsDensity H t := by
  classical
  let support := ((Finset.univ : Finset (Fin h)).powerset).filter (fun V => t < V.card)
  let candidates := support.biUnion (fun V => (H.filter (fun e => e ⊆ V)).powerset.image (fun S => (V,S)))
  let ρ (P : Finset (Fin h) × BMSEdges h) := (P.2.card-1:ℝ)/((P.1.card:ℝ)-t)
  change ρ (V,T) ≤ sSup (ρ '' (candidates : Set _))
  apply le_csSup (candidates.finite_toSet.image ρ).bddAbove
  refine ⟨(V,T),Finset.mem_biUnion.mpr ⟨V,Finset.mem_filter.mpr ⟨by simp,ht⟩,?_⟩,rfl⟩
  exact Finset.mem_image.mpr ⟨T,Finset.mem_powerset.mpr (fun e he => Finset.mem_filter.mpr ⟨hT he,hs e he⟩),rfl⟩

private lemma bmsChooseLowerRescaled (h n : ℕ) (hh : 0 < h) (hn : h ≤ n) :
    (n:ℝ)^h ≤ (h:ℝ)^h*h.factorial*(n.choose h : ℝ) := by
  let a : ℝ := ((n+1-h:ℕ):ℝ)
  have ha : a = (n:ℝ)+1-h := by dsimp [a]; rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hn' : (h:ℝ) ≤ n := by exact_mod_cast hn
  have hna : (n:ℝ) ≤ h*a := by
    rw [ha]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh') (sub_nonneg.mpr hn')]
  have hfact : (0:ℝ) < h.factorial := by positivity
  have hp : a^h ≤ (n.choose h : ℝ)*h.factorial := (div_le_iff₀ hfact).mp (Nat.pow_le_choose h n)
  calc
    _ ≤ ((h:ℝ)*a)^h := pow_le_pow_left₀ (Nat.cast_nonneg _) hna _
    _ = (h:ℝ)^h*a^h := mul_pow _ _ _
    _ ≤ _ := by
      have hx := mul_le_mul_of_nonneg_left hp (show 0 ≤ (h:ℝ)^h by positivity)
      simpa only [mul_left_comm,mul_comm,mul_assoc] using hx

private lemma bmsCopyDegreePower {h t n l : ℕ} (ht : 0 < t) (hn : t ≤ n)
    (H : BMSEdges h) (hH : bmsUniformEdges t H) (hd : 0 < bmsDensity H t)
    (S : BMSEdges n) (hS : S ∈ (bmsAllEdges n t).powersetCard l) (hl : 1 ≤ l) :
    (bmsCopyDegree H S : ℝ) ≤ (h.factorial:ℝ)*(bmsThreshold H t n)^(l-1)*(n:ℝ)^(h-t) := by
  classical
  let d := bmsDensity H t
  have hn' : (0:ℝ) < n := by exact_mod_cast ht.trans_le hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast ht.trans_le hn
  by_cases he : bmsCopyDegree H S = 0
  · rw [he,Nat.cast_zero]
    apply mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.rpow_nonneg hn'.le _) _)) (by positivity)
  have hnon : ((bmsCopyFamily H n).filter (fun pair => S ⊆ pair.2)).Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero he)
  obtain ⟨B,hB⟩ := hnon
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
  have hBsub : S ⊆ bmsCopyEdges H f := (Finset.mem_filter.mp hB).2
  let T := H.filter (fun e => e.map f ∈ S)
  have hTS : bmsCopyEdges T f = S := by
    ext e
    constructor
    · intro he
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp he
      exact (Finset.mem_filter.mp hz).2
    · intro he
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp (hBsub he)
      exact Finset.mem_map.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,he⟩,rfl⟩
  let V := T.biUnion id
  let u := V.card
  have hu : u ≤ h := by simpa using Finset.card_le_univ V
  have huS : (S.biUnion id).card = u := by rw [← hTS,bmsCopyUnionImage,Finset.card_map]
  have hcardT : T.card = l := by
    have hh := congrArg Finset.card hTS
    rw [bmsCopyEdges,Finset.card_map,(Finset.mem_powersetCard.mp hS).2] at hh
    exact hh
  have hx : ∀ e ∈ T, e ⊆ V := by
    intro e he v hv
    exact Finset.mem_biUnion.mpr ⟨e,he,hv⟩
  have htu : t ≤ u := by
    obtain ⟨e,he⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have hle := Finset.card_le_card (hx e he)
    rw [(Finset.mem_powersetCard.mp (hH (Finset.mem_filter.mp he).1)).2] at hle
    exact hle
  have hratio : ((l-1:ℕ):ℝ)/d ≤ (u:ℝ)-t := by
    by_cases hl1 : l = 1
    · rw [hl1,Nat.sub_self,Nat.cast_zero,zero_div]
      exact sub_nonneg.mpr (by exact_mod_cast htu)
    · have hlt : t < u := by
        have he : T ⊆ V.powersetCard t := fun e he => Finset.mem_powersetCard.mpr
          ⟨hx e he,(Finset.mem_powersetCard.mp (hH (Finset.mem_filter.mp he).1)).2⟩
        have hle : l ≤ u.choose t := by
          simpa [hcardT, u, Finset.card_powersetCard] using Finset.card_le_card he
        by_contra! hn
        have heq : u=t := le_antisymm hn htu
        simp [heq] at hle
        omega
      have hge := bmsDensity_ge H T V hlt (Finset.filter_subset _ _) hx
      change (T.card-1:ℝ)/((u:ℝ)-t) ≤ d at hge
      rw [hcardT] at hge
      have hpos : (0:ℝ) < (u:ℝ)-t := sub_pos.mpr (by exact_mod_cast hlt)
      apply (div_le_iff₀ hd).mpr
      rw [Nat.cast_sub hl, Nat.cast_one]
      simpa [mul_comm] using (div_le_iff₀ hpos).mp hge
  have hexp : ((h-u:ℕ):ℝ) ≤ ((h-t:ℕ):ℝ) + (-1/d)*((l-1:ℕ):ℝ) := by
    rw [Nat.cast_sub hu, Nat.cast_sub (htu.trans hu)]
    rw [show (-1/d)*((l-1:ℕ):ℝ) = -(((l-1:ℕ):ℝ)/d) by ring]
    linarith
  have hpow : (n:ℝ)^(h-u) ≤ (bmsThreshold H t n)^(l-1)*(n:ℝ)^(h-t) := by
    unfold bmsThreshold
    change (n:ℝ)^(h-u) ≤ ((n:ℝ)^(-1/d))^(l-1)*(n:ℝ)^(h-t)
    calc
      _ = (n:ℝ)^((h-u:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (n:ℝ)^(((h-t:ℕ):ℝ)+(-1/d)*((l-1:ℕ):ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 hexp
      _ = _ := by rw [Real.rpow_add hn', Real.rpow_natCast, Real.rpow_mul_natCast hn'.le, mul_comm]
  have hc := bmsCopyCoverBound H S (huS.symm ▸ hu)
  rw [huS] at hc
  calc
    _ ≤ (h.factorial:ℝ)*(n:ℝ)^(h-u) := by exact_mod_cast hc
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg h.factorial)

theorem prove_claim_49 : claim_49 := by
  classical
  intro h t ht hth H hH hd
  let c₁ : ℝ := (h:ℝ)^h*h.factorial
  let c : ℝ := h.factorial*c₁
  have hh : 0 < h := by omega
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro n hn l hl _
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < bmsThreshold H t n := Real.rpow_pos_of_pos hn' _
  have hv : (0:ℝ) < n.choose t := by exact_mod_cast Nat.choose_pos hn
  by_cases hsmall : n < h
  · have hnone : IsEmpty (Fin h ↪ Fin n) := ⟨fun f => by
      have hx := Fintype.card_le_of_injective f f.injective
      simpa [not_le_of_gt hsmall] using hx⟩
    letI := hnone
    simp [bmsCopyMaxDegree,bmsCopyDegree,bmsCopyFamily]
  · have hhn : h ≤ n := le_of_not_gt hsmall
    have hmax : (bmsCopyMaxDegree H n t l : ℝ) ≤
        (h.factorial:ℝ)*(bmsThreshold H t n)^(l-1)*(n:ℝ)^(h-t) := by
      unfold bmsCopyMaxDegree
      by_cases hnon : ((bmsAllEdges n t).powersetCard l).Nonempty
      · obtain ⟨S,hS,he⟩ := Finset.exists_mem_eq_sup _ hnon (bmsCopyDegree H)
        rw [he]
        exact bmsCopyDegreePower (by omega) hn H hH hd S hS hl
      · rw [Finset.not_nonempty_iff_eq_empty.mp hnon, Finset.sup_empty]
        change (0:ℝ) ≤ _
        positivity
    have hvmax : (n.choose t:ℝ) ≤ (n:ℝ)^t := by exact_mod_cast Nat.choose_le_pow n t
    have hcal : (n:ℝ)^(h-t)*(n.choose t : ℝ) ≤ c₁*(bmsCopyFamily H n).card := by
      calc
        _ ≤ (n:ℝ)^(h-t)*(n:ℝ)^t := mul_le_mul_of_nonneg_left hvmax (by positivity)
        _ = (n:ℝ)^h := by rw [← pow_add, Nat.sub_add_cancel hth.le]
        _ ≤ c₁*(n.choose h : ℝ) := bmsChooseLowerRescaled h n hh hhn
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast bmsCopyFamilyLower H n) hc₁.le
    apply (le_div_iff₀ hv).mpr
    calc
      _ ≤ ((h.factorial:ℝ)*(bmsThreshold H t n)^(l-1)*(n:ℝ)^(h-t))*(n.choose t : ℝ) :=
        mul_le_mul_of_nonneg_right hmax hv.le
      _ = ((h.factorial:ℝ)*(bmsThreshold H t n)^(l-1))*((n:ℝ)^(h-t)*(n.choose t:ℝ)) := by ring
      _ ≤ ((h.factorial:ℝ)*(bmsThreshold H t n)^(l-1))*(c₁*(bmsCopyFamily H n).card) :=
        mul_le_mul_of_nonneg_left hcal (by positivity)
      _ = _ := by dsimp [c]; ring

end Audit.A6049
