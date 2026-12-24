import Mathlib
import Audit.A9106

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9691

open Polynomial Finset

def aux640u {F : Type*} [Field F] {n : ℕ} (alpha : Fin n → F) (i : Fin n) : F :=
  ∏ j ∈ Finset.univ.erase i, (alpha i - alpha j)⁻¹

def aux640pair {F : Type*} [Field F] {n : ℕ} (alpha : Fin n → F)
    (s : Finset (Fin n)) : F :=
  ∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j), alpha i * alpha j

lemma aux640_pair_insert {F : Type*} [Field F] {n : ℕ} (alpha : Fin n → F)
    {a : Fin n} {s : Finset (Fin n)} (ha : a ∉ s) :
    aux640pair alpha (insert a s) =
      aux640pair alpha s + alpha a * ∑ j ∈ s, alpha j := by
  have hsplit : alpha a * ∑ j ∈ s, alpha j =
      (∑ j ∈ s.filter (fun j => a < j), alpha a * alpha j) +
        ∑ i ∈ s.filter (fun i => i < a), alpha i * alpha a := by
    rw [Finset.mul_sum]
    have h1 : ∑ j ∈ s, alpha a * alpha j =
        (∑ j ∈ s.filter (fun j => a < j), alpha a * alpha j) +
          ∑ j ∈ s.filter (fun j => ¬ a < j), alpha a * alpha j :=
      (Finset.sum_filter_add_sum_filter_not s (fun j => a < j)
        (fun j => alpha a * alpha j)).symm
    rw [h1]
    congr 1
    apply Finset.sum_congr _ (fun j hj => ?_)
    · ext j
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hjs, hj2⟩
        refine ⟨hjs, ?_⟩
        rcases lt_trichotomy j a with h | h | h
        · exact h
        · exact absurd (h ▸ hjs) ha
        · exact absurd h hj2
      · rintro ⟨hjs, hj2⟩
        exact ⟨hjs, not_lt.mpr (le_of_lt hj2)⟩
    · rw [mul_comm]
  unfold aux640pair
  rw [Finset.sum_insert ha]
  have hfilta : (insert a s).filter (fun j => a < j) =
      s.filter (fun j => a < j) := by
    rw [Finset.filter_insert]
    simp
  rw [hfilta]
  have hrest : ∑ i ∈ s, ∑ j ∈ (insert a s).filter (fun j => i < j),
        alpha i * alpha j =
      (∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j), alpha i * alpha j) +
        ∑ i ∈ s.filter (fun i => i < a), alpha i * alpha a := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => i < a)
      (fun i => ∑ j ∈ (insert a s).filter (fun j => i < j), alpha i * alpha j)]
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => i < a)
      (fun i => ∑ j ∈ s.filter (fun j => i < j), alpha i * alpha j)]
    have hlt : ∀ i ∈ s.filter (fun i => i < a),
        ∑ j ∈ (insert a s).filter (fun j => i < j), alpha i * alpha j =
          (∑ j ∈ s.filter (fun j => i < j), alpha i * alpha j) +
            alpha i * alpha a := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have hfeq : (insert a s).filter (fun j => i < j) =
          insert a (s.filter (fun j => i < j)) := by
        rw [Finset.filter_insert]
        simp [hi.2]
      rw [hfeq, Finset.sum_insert]
      · rw [add_comm]
      · simp only [Finset.mem_filter]
        rintro ⟨h1, -⟩
        exact ha h1
    have hge : ∀ i ∈ s.filter (fun i => ¬ i < a),
        ∑ j ∈ (insert a s).filter (fun j => i < j), alpha i * alpha j =
          ∑ j ∈ s.filter (fun j => i < j), alpha i * alpha j := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have hfeq : (insert a s).filter (fun j => i < j) =
          s.filter (fun j => i < j) := by
        rw [Finset.filter_insert]
        simp [hi.2]
      rw [hfeq]
    rw [Finset.sum_congr rfl hlt, Finset.sum_congr rfl hge,
      Finset.sum_add_distrib]
    ring
  rw [hrest, hsplit]
  ring

lemma aux640_sq {F : Type*} [Field F] {n : ℕ} (alpha : Fin n → F)
    (s : Finset (Fin n)) :
    (∑ i ∈ s, alpha i) ^ 2 =
      (∑ i ∈ s, alpha i ^ 2) + 2 * aux640pair alpha s := by
  induction s using Finset.induction with
  | empty => simp [aux640pair]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      aux640_pair_insert alpha ha]
    have hexp : (alpha a + ∑ i ∈ s, alpha i) ^ 2 =
        alpha a ^ 2 + 2 * alpha a * (∑ i ∈ s, alpha i) +
          (∑ i ∈ s, alpha i) ^ 2 := by ring
    rw [hexp, ih]
    ring

lemma aux640_coeff_pair {F : Type*} [Field F] {n : ℕ} (alpha : Fin n → F)
    (s : Finset (Fin n)) (hs : 2 ≤ s.card) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (alpha i))).coeff (s.card - 2) =
      aux640pair alpha s := by
  induction s using Finset.induction with
  | empty => simp at hs
  | insert a s ha ih =>
    by_cases hs1 : s.card = 1
    · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hs1
      subst hb
      simp only [Finset.mem_singleton] at ha
      have ha' : a ∉ ({b} : Finset (Fin n)) := by simp [ha]
      have hpairb : aux640pair alpha {b} = 0 := by
        unfold aux640pair
        rw [Finset.sum_singleton,
          Finset.filter_false_of_mem (by simp)]
        simp
      have hpair : aux640pair alpha (insert a {b}) = alpha a * alpha b := by
        rw [aux640_pair_insert alpha ha', hpairb, Finset.sum_singleton]
        simp
      rw [hpair]
      have hcard : (insert a ({b} : Finset (Fin n))).card = 2 := by
        rw [Finset.card_insert_of_notMem ha']
        simp
      rw [hcard]
      norm_num
      rw [Finset.prod_insert ha', Finset.prod_singleton]
      have hexp : (Polynomial.X - Polynomial.C (alpha a)) *
            (Polynomial.X - Polynomial.C (alpha b)) =
          Polynomial.X ^ 2 - Polynomial.C (alpha a + alpha b) * Polynomial.X +
            Polynomial.C (alpha a * alpha b) := by
        simp only [Polynomial.C_add, Polynomial.C_mul]
        ring
      rw [hexp]
      simp
    · have hs2 : 2 ≤ s.card := by
        have hcard : (insert a s).card = s.card + 1 :=
          Finset.card_insert_of_notMem ha
        omega
      have hcard : (insert a s).card = s.card + 1 :=
        Finset.card_insert_of_notMem ha
      rw [hcard, Finset.prod_insert ha, aux640_pair_insert alpha ha,
        ← ih hs2]
      have hcoeff1 : (∏ i ∈ s, (Polynomial.X - Polynomial.C (alpha i))).coeff
          (s.card - 1) = -∑ i ∈ s, alpha i :=
        Polynomial.prod_X_sub_C_coeff_card_pred s alpha (by omega)
      have hexp : s.card + 1 - 2 = (s.card - 2) + 1 := by omega
      rw [hexp]
      have hfactor : (Polynomial.X - Polynomial.C (alpha a)) *
            (∏ i ∈ s, (Polynomial.X - Polynomial.C (alpha i))) =
          Polynomial.X * (∏ i ∈ s, (Polynomial.X - Polynomial.C (alpha i))) -
            Polynomial.C (alpha a) *
              (∏ i ∈ s, (Polynomial.X - Polynomial.C (alpha i))) := by ring
      rw [hfactor]
      have hcoeff1' : (∏ i ∈ s, (Polynomial.X - Polynomial.C (alpha i))).coeff
          (s.card - 2 + 1) = -∑ i ∈ s, alpha i := by
        rw [show s.card - 2 + 1 = s.card - 1 by omega]
        exact hcoeff1
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul, hcoeff1']
      ring

lemma aux640_mono {F : Type*} [Field F] {n : ℕ} (alpha : Fin n → F)
    (hinj : Function.Injective alpha) (hn : 2 ≤ n) (m : ℕ) (hm : m ≤ n + 1) :
    ∑ i, aux640u alpha i * alpha i ^ m =
      (if m = n - 1 then 1 else 0) +
        (if m = n then ∑ i, alpha i else 0) +
        (if m = n + 1 then
          (∑ i, alpha i ^ 2) + aux640pair alpha Finset.univ else 0) := by
  classical
  set B : Fin n → Polynomial F :=
    fun i => ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (alpha j))
    with hBdef
  set Q : Polynomial F :=
    ∏ i, (Polynomial.X - Polynomial.C (alpha i)) with hQdef
  set H : Polynomial F := Polynomial.X ^ m -
    ∑ i, Polynomial.C (alpha i ^ m * aux640u alpha i) * B i with hHdef
  have hBdeg : ∀ i, (B i).natDegree = n - 1 := by
    intro i
    rw [hBdef]
    show (∏ j ∈ Finset.univ.erase i,
      (Polynomial.X - Polynomial.C (alpha j))).natDegree = n - 1
    rw [Polynomial.natDegree_prod _ _
      (fun j _ => Polynomial.X_sub_C_ne_zero (alpha j))]
    simp [Polynomial.natDegree_X_sub_C]
  have hBmonic : ∀ i, (B i).Monic := by
    intro i
    apply Polynomial.monic_prod_of_monic
    intro j _
    exact Polynomial.monic_X_sub_C (alpha j)
  have hBcoeff : ∀ i, (B i).coeff (n - 1) = 1 := by
    intro i
    have h := (hBmonic i).leadingCoeff
    unfold Polynomial.leadingCoeff at h
    rwa [hBdeg i] at h
  have hQdeg : Q.natDegree = n := by
    rw [hQdef]
    show (∏ i, (Polynomial.X - Polynomial.C (alpha i))).natDegree = n
    rw [Polynomial.natDegree_prod _ _
      (fun j _ => Polynomial.X_sub_C_ne_zero (alpha j))]
    simp [Polynomial.natDegree_X_sub_C]
  have hQmonic : Q.Monic := by
    apply Polynomial.monic_prod_of_monic
    intro j _
    exact Polynomial.monic_X_sub_C (alpha j)
  have hQcoeffn : Q.coeff n = 1 := by
    have h := hQmonic.leadingCoeff
    unfold Polynomial.leadingCoeff at h
    rwa [hQdeg] at h
  have hQcoeffpred : Q.coeff (n - 1) = -∑ i, alpha i := by
    have h := Polynomial.prod_X_sub_C_coeff_card_pred Finset.univ alpha
      (by simp; omega)
    simpa using h
  have hQcoeffpred2 : Q.coeff (n - 2) = aux640pair alpha Finset.univ := by
    have h := aux640_coeff_pair alpha Finset.univ (by simp; omega)
    simpa using h
  have hBeval : ∀ i t, (B i).eval (alpha t) =
      if i = t then ∏ j ∈ Finset.univ.erase i, (alpha i - alpha j) else 0 := by
    intro i t
    by_cases hit : i = t
    · subst hit
      simp [hBdef, Polynomial.eval_prod]
    · rw [if_neg hit]
      rw [hBdef]
      show (∏ j ∈ Finset.univ.erase i,
        (Polynomial.X - Polynomial.C (alpha j))).eval (alpha t) = 0
      rw [Polynomial.eval_prod]
      apply Finset.prod_eq_zero
        (Finset.mem_erase.mpr ⟨fun h => hit h.symm, Finset.mem_univ t⟩)
      simp
  have hu_ne : ∀ i, aux640u alpha i ≠ 0 := by
    intro i
    unfold aux640u
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [Finset.mem_erase] at hj
    exact inv_ne_zero (sub_ne_zero.mpr (fun h => hj.1 (hinj h).symm))
  have hHeval : ∀ t, H.eval (alpha t) = 0 := by
    intro t
    rw [hHdef]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    have hsum : ∑ i, alpha i ^ m * aux640u alpha i * (B i).eval (alpha t) =
        alpha t ^ m := by
      rw [Finset.sum_eq_single t]
      · rw [hBeval t t, if_pos rfl]
        have hu_eq : aux640u alpha t =
            (∏ j ∈ Finset.univ.erase t, (alpha t - alpha j))⁻¹ := by
          unfold aux640u
          rw [Finset.prod_inv_distrib]
        have hprod_ne : (∏ j ∈ Finset.univ.erase t,
            (alpha t - alpha j)) ≠ 0 := by
          apply Finset.prod_ne_zero_iff.mpr
          intro j hj
          rw [Finset.mem_erase] at hj
          exact sub_ne_zero.mpr (fun h => hj.1 (hinj h).symm)
        rw [hu_eq, mul_assoc, inv_mul_cancel₀ hprod_ne, mul_one]
      · intro i _ hit
        rw [hBeval i t, if_neg hit]
        ring
      · simp
    rw [hsum, sub_self]
  have hQeval : ∀ t, Q.eval (alpha t) = 0 := by
    intro t
    rw [hQdef]
    show (∏ i, (Polynomial.X - Polynomial.C (alpha i))).eval (alpha t) = 0
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp)
  have hHcoeffpred : H.coeff (n - 1) =
      (if m = n - 1 then 1 else 0) - ∑ i, aux640u alpha i * alpha i ^ m := by
    rw [hHdef]
    simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, hBcoeff, mul_one]
    rw [Polynomial.coeff_X_pow]
    have hsumswap : ∑ i, alpha i ^ m * aux640u alpha i =
        ∑ i, aux640u alpha i * alpha i ^ m :=
      Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [hsumswap]
    congr 1
    by_cases h : m = n - 1
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun hh => h hh.symm)]
  have hHdeg : H.natDegree ≤ max m (n - 1) := by
    rw [hHdef]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le_max ?_ ?_)
    · exact Polynomial.natDegree_X_pow_le m
    · refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ
        (fun i => Polynomial.C (alpha i ^ m * aux640u alpha i) * B i) (fun i _ => ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq (hBdeg i))
  have hHcoeff_hi : ∀ N, max m (n - 1) < N → H.coeff N = 0 :=
    fun N hN => Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hHdeg hN)
  have hsumterm : ∀ N, n - 1 < N →
      (∑ i, Polynomial.C (alpha i ^ m * aux640u alpha i) * B i).coeff N = 0 := by
    intro N hN
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    rw [Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hBdeg i]; exact hN),
      mul_zero]
  have hzero_of : ∀ P : Polynomial F, (∀ t, P.eval (alpha t) = 0) →
      P.natDegree ≤ n - 1 → P = 0 := by
    intro P hPev hPdeg
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hinj hPev
    rw [Fintype.card_fin]
    omega
  have hHcoeff : ∀ N, n - 1 < N →
      H.coeff N = if N = m then 1 else 0 := by
    intro N hN
    rw [hHdef]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, hsumterm N hN,
      sub_zero]
  by_cases hm1 : m ≤ n - 1
  · have hH0 : H = 0 := hzero_of H hHeval
      (le_trans hHdeg (max_le hm1 le_rfl))
    have hc := hHcoeffpred
    rw [hH0] at hc
    simp only [Polynomial.coeff_zero] at hc
    have e1 : m ≠ n := by omega
    have e2 : m ≠ n + 1 := by omega
    rw [if_neg e1, if_neg e2, add_zero, add_zero]
    linear_combination hc
  · by_cases hmn : m = n
    · rw [hmn] at hHcoeffpred hHcoeff ⊢
      have hHQ : H = Q := by
        have hdiff : H - Q = 0 := by
          apply hzero_of
          · intro t
            simp [hHeval t, hQeval t]
          · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro N hN
            rw [Polynomial.coeff_sub, hHcoeff N hN]
            by_cases hNn : N = n
            · subst hNn
              rw [if_pos rfl, hQcoeffn, sub_self]
            · rw [if_neg hNn,
                Polynomial.coeff_eq_zero_of_natDegree_lt
                  (by rw [hQdeg]; omega), sub_zero]
        exact sub_eq_zero.mp hdiff
      have hc := hHcoeffpred
      rw [hHQ, hQcoeffpred] at hc
      have e1 : n ≠ n - 1 := by omega
      have e2 : n ≠ n + 1 := by omega
      rw [if_neg e1] at hc
      rw [if_neg e1, if_pos rfl, if_neg e2]
      simp only [zero_add, add_zero] at hc ⊢
      linear_combination hc
    · have hmn1 : m = n + 1 := by omega
      rw [hmn1] at hHcoeffpred hHcoeff ⊢
      set S : F := ∑ i, alpha i with hSdef
      have hHQ : H = (Polynomial.X + Polynomial.C S) * Q := by
        have hdiff : H - (Polynomial.X + Polynomial.C S) * Q = 0 := by
          apply hzero_of
          · intro t
            simp [hHeval t, hQeval t]
          · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro N hN
            have hcoeff2 : ((Polynomial.X + Polynomial.C S) * Q).coeff N =
                Q.coeff (N - 1) + S * Q.coeff N := by
              have hexp : (Polynomial.X + Polynomial.C S) * Q =
                  Polynomial.X * Q + Polynomial.C S * Q := by ring
              rw [hexp]
              simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
              congr 1
              conv_lhs => rw [show N = (N - 1) + 1 by omega]
              rw [Polynomial.coeff_X_mul]
            rw [Polynomial.coeff_sub, hHcoeff N hN, hcoeff2]
            by_cases hNn : N = n
            · rw [hNn, if_neg (by omega : n ≠ n + 1), hQcoeffpred, hQcoeffn]
              simp [hSdef]
            · by_cases hNn1 : N = n + 1
              · have h1 : (n + 1) - 1 = n := by omega
                rw [hNn1, if_pos rfl, h1, hQcoeffn,
                  Polynomial.coeff_eq_zero_of_natDegree_lt
                    (by rw [hQdeg]; omega)]
                simp
              · rw [if_neg hNn1,
                  Polynomial.coeff_eq_zero_of_natDegree_lt
                    (by rw [hQdeg]; omega),
                  Polynomial.coeff_eq_zero_of_natDegree_lt
                    (by rw [hQdeg]; omega)]
                simp
        exact sub_eq_zero.mp hdiff
      have hc := hHcoeffpred
      rw [hHQ] at hc
      have hcoeffpred2 : ((Polynomial.X + Polynomial.C S) * Q).coeff (n - 1) =
          aux640pair alpha Finset.univ - S ^ 2 := by
        have hexp : (Polynomial.X + Polynomial.C S) * Q =
            Polynomial.X * Q + Polynomial.C S * Q := by ring
        rw [hexp]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, hQcoeffpred]
        have h1 : n - 1 = (n - 2) + 1 := by omega
        conv_lhs => rw [h1]
        rw [Polynomial.coeff_X_mul, hQcoeffpred2]
        ring
      rw [hcoeffpred2] at hc
      have e1 : n + 1 ≠ n - 1 := by omega
      have e2 : n + 1 ≠ n := by omega
      rw [if_neg e1] at hc
      rw [if_neg e1, if_neg e2, if_pos rfl]
      simp only [zero_add, add_zero] at hc ⊢
      have hsq := aux640_sq alpha Finset.univ
      rw [← hSdef] at hsq
      linear_combination hc + hsq

lemma aux640_dotP {F : Type*} [Field F] {n : ℕ} (alpha v : Fin n → F)
    (hinj : Function.Injective alpha) (hn : 2 ≤ n) (lambda : F)
    (hlam : ∀ j, lambda * aux640u alpha j = v j ^ 2)
    (P : Polynomial F) (hP : P.natDegree ≤ n + 1) :
    ∑ j, v j ^ 2 * P.eval (alpha j) =
      lambda * (P.coeff (n - 1) + (∑ i, alpha i) * P.coeff n +
        ((∑ i, alpha i ^ 2) + aux640pair alpha Finset.univ) *
          P.coeff (n + 1)) := by
  classical
  have heval : ∀ j, P.eval (alpha j) =
      ∑ m ∈ Finset.range (n + 2), P.coeff m * alpha j ^ m := by
    intro j
    rw [Polynomial.eval_eq_sum_range]
    apply Finset.sum_subset
    · intro m hm
      rw [Finset.mem_range] at hm ⊢
      omega
    · intro m hm1 hm2
      rw [Finset.mem_range] at hm1 hm2
      push_neg at hm2
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have hstep : ∑ j, v j ^ 2 * P.eval (alpha j) =
      lambda * ∑ m ∈ Finset.range (n + 2), P.coeff m *
        (∑ j, aux640u alpha j * alpha j ^ m) := by
    have hterm : ∀ j, v j ^ 2 * P.eval (alpha j) =
        ∑ m ∈ Finset.range (n + 2),
          lambda * (P.coeff m * (aux640u alpha j * alpha j ^ m)) := by
      intro j
      rw [heval j, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      have h := hlam j
      show v j ^ 2 * (P.coeff m * alpha j ^ m) =
          lambda * (P.coeff m * (aux640u alpha j * alpha j ^ m))
      rw [← h]; ring
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_comm,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum, ← Finset.mul_sum]
  rw [hstep]
  congr 1
  have hmono : ∀ m ∈ Finset.range (n + 2),
      P.coeff m * (∑ j, aux640u alpha j * alpha j ^ m) =
        P.coeff m * ((if m = n - 1 then 1 else 0) +
          (if m = n then ∑ i, alpha i else 0) +
          (if m = n + 1 then
            (∑ i, alpha i ^ 2) + aux640pair alpha Finset.univ else 0)) := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [aux640_mono alpha hinj hn m (by omega)]
  rw [Finset.sum_congr rfl hmono]
  have hsub : ∑ m ∈ Finset.range (n + 2), P.coeff m *
        ((if m = n - 1 then (1 : F) else 0) +
          (if m = n then ∑ i, alpha i else 0) +
          (if m = n + 1 then
            (∑ i, alpha i ^ 2) + aux640pair alpha Finset.univ else 0)) =
      ∑ m ∈ ({n - 1, n, n + 1} : Finset ℕ), P.coeff m *
        ((if m = n - 1 then (1 : F) else 0) +
          (if m = n then ∑ i, alpha i else 0) +
          (if m = n + 1 then
            (∑ i, alpha i ^ 2) + aux640pair alpha Finset.univ else 0)) := by
    apply Eq.symm
    apply Finset.sum_subset
    · intro m hm
      have hm' : m = n - 1 ∨ m = n ∨ m = n + 1 := by simpa using hm
      rw [Finset.mem_range]
      rcases hm' with rfl | rfl | rfl <;> omega
    · intro m _ hm
      have hm' : ¬ (m = n - 1 ∨ m = n ∨ m = n + 1) := by simpa using hm
      push_neg at hm'
      rw [if_neg hm'.1, if_neg hm'.2.1, if_neg hm'.2.2]
      simp
  rw [hsub]
  have hd1 : n - 1 ≠ n := by omega
  have hd2 : n - 1 ≠ n + 1 := by omega
  have hd3 : n ≠ n + 1 := by omega
  rw [Finset.sum_insert (by simp [hd1, hd2]),
    Finset.sum_insert (by simp [hd3]), Finset.sum_singleton]
  simp only [if_pos rfl, if_neg hd1, if_neg hd2, if_neg (Ne.symm hd1),
    if_neg hd3, if_neg (Ne.symm hd2), if_neg (Ne.symm hd3), if_true]
  ring

lemma aux640_so {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F)
    (hrow : ∀ i i', ∑ j, G i j * G i' j = 0)
    (x : Fin n → F) (hx : x ∈ Submodule.span F (Set.range (fun i => G i)))
    (y : Fin n → F) (hy : y ∈ Submodule.span F (Set.range (fun i => G i))) :
    ∑ j, x j * y j = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i', rfl⟩ := hy
      exact hrow i i'
    | zero => simp
    | add y z _ _ ihy ihz =>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ihy, ihz,
        add_zero]
    | smul a y _ ihy =>
      have hfact : ∑ j, G i j * (a • y) j = a * ∑ j, G i j * y j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [hfact, ihy, mul_zero]
  | zero => simp
  | add x z _ _ ihx ihz =>
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ihx, ihz,
      add_zero]
  | smul a x _ ihx =>
    have hfact : ∑ j, (a • x) j * y j = a * ∑ j, x j * y j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfact, ihx, mul_zero]

noncomputable def aux643rp {F : Type*} [Field F] {k : ℕ} (eta0 : F)
    (i : Fin k) : Polynomial F :=
  if i.val = k - 1 then
    Polynomial.X ^ (k - 1) + Polynomial.C eta0 * Polynomial.X ^ k
  else Polynomial.X ^ i.val

lemma aux643rp_last {F : Type*} [Field F] {k : ℕ} (hk : 2 ≤ k)
    (eta0 : F) :
    aux643rp eta0 (⟨k - 1, by omega⟩ : Fin k) =
      Polynomial.X ^ (k - 1) + Polynomial.C eta0 * Polynomial.X ^ k := by
  unfold aux643rp
  rw [if_pos rfl]

lemma aux643rp_deg_le {F : Type*} [Field F] {k : ℕ} (eta0 : F)
    (i : Fin k) : (aux643rp eta0 i).natDegree ≤ k := by
  by_cases hi : i.val = k - 1
  · unfold aux643rp
    rw [if_pos hi]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_X_pow_le _) (by omega)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
        (Polynomial.natDegree_X_pow_le _)
  · unfold aux643rp
    rw [if_neg hi]
    refine le_trans (Polynomial.natDegree_X_pow_le _) ?_
    have hi2 := i.isLt
    omega

lemma aux643L_sq {F : Type*} [Field F] {k : ℕ} (hk : 2 ≤ k) (eta0 : F) :
    (Polynomial.X ^ (k - 1) + Polynomial.C eta0 * Polynomial.X ^ k) *
      (Polynomial.X ^ (k - 1) + Polynomial.C eta0 * Polynomial.X ^ k) =
    Polynomial.X ^ (2 * k - 2) +
      Polynomial.C (2 * eta0) * Polynomial.X ^ (2 * k - 1) +
      Polynomial.C (eta0 ^ 2) * Polynomial.X ^ (2 * k) := by
  have h1 : (Polynomial.X : Polynomial F) ^ (k - 1) *
      Polynomial.X ^ (k - 1) = Polynomial.X ^ (2 * k - 2) := by
    rw [← pow_add]
    congr 1
    omega
  have h2 : (Polynomial.X : Polynomial F) ^ (k - 1) *
      Polynomial.X ^ k = Polynomial.X ^ (2 * k - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have h3 : (Polynomial.X : Polynomial F) ^ k *
      Polynomial.X ^ k = Polynomial.X ^ (2 * k) := by
    rw [← pow_add]
    congr 1
    omega
  have hexp : (Polynomial.X ^ (k - 1) +
        Polynomial.C eta0 * Polynomial.X ^ k) *
      (Polynomial.X ^ (k - 1) + Polynomial.C eta0 * Polynomial.X ^ k) =
      Polynomial.X ^ (k - 1) * Polynomial.X ^ (k - 1) +
        2 * (Polynomial.C eta0 *
          (Polynomial.X ^ (k - 1) * Polynomial.X ^ k)) +
        Polynomial.C (eta0 ^ 2) * (Polynomial.X ^ k * Polynomial.X ^ k) := by
    simp only [Polynomial.C_mul, Polynomial.C_pow]
    ring
  rw [hexp, h1, h2, h3]
  have hC2 : (2 : Polynomial F) *
        (Polynomial.C eta0 * Polynomial.X ^ (2 * k - 1)) =
      Polynomial.C (2 * eta0) * Polynomial.X ^ (2 * k - 1) := by
    rw [show (2 : Polynomial F) = Polynomial.C 2 by rw [Polynomial.C_ofNat],
      ← mul_assoc, ← Polynomial.C_mul]
  rw [hC2]

lemma aux643L_sq_coeff {F : Type*} [Field F] {k : ℕ} (hk : 2 ≤ k)
    (eta0 : F) (a : ℕ) :
    ((Polynomial.X ^ (k - 1) + Polynomial.C eta0 * Polynomial.X ^ k) *
      (Polynomial.X ^ (k - 1) + Polynomial.C eta0 * Polynomial.X ^ k)).coeff a =
    (if a = 2 * k - 2 then 1 else 0) +
      (if a = 2 * k - 1 then 2 * eta0 else 0) +
      (if a = 2 * k then eta0 ^ 2 else 0) := by
  rw [aux643L_sq hk eta0]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X_pow]

theorem prove_claim_1 : Audit.A9106.claim_1 := by
  intro p m hp hm F _ _ _ hcard n k alpha v eta0 hk hkn hdist hv heta0
    hcases
  have hinj : Function.Injective alpha := by
    intro a b hab
    by_contra hne
    exact hdist a b hne hab
  have hn2 : 2 ≤ n := by omega
  set G := Audit.A9106.twistedGenerator (n := n) (k := k) alpha v eta0
    with hGdef
  have hentry : ∀ i j, G i j = v j * (aux643rp eta0 i).eval (alpha j) := by
    intro i j
    by_cases hi : i.val = k - 1
    · have h1 : G i j = v j * (alpha j ^ (k - 1) + eta0 * alpha j ^ k) := by
        rw [hGdef]
        unfold Audit.A9106.twistedGenerator
        simp [hi]
      rw [h1]
      congr 1
      unfold aux643rp
      rw [if_pos hi]
      simp
    · have h1 : G i j = v j * alpha j ^ i.val := by
        rw [hGdef]
        unfold Audit.A9106.twistedGenerator
        simp [hi]
      rw [h1]
      congr 1
      unfold aux643rp
      rw [if_neg hi]
      simp
  -- inner product of the last row with itself, given lambda
  have hlast_inner : ∀ lambda : F,
      (∀ j, lambda * aux640u alpha j = v j ^ 2) → n = 2 * k →
      ∑ j, G (⟨k - 1, by omega⟩ : Fin k) j *
          G (⟨k - 1, by omega⟩ : Fin k) j =
        lambda * (2 * eta0 + (∑ i, alpha i) * eta0 ^ 2) := by
    intro lambda hlam hn_eq
    have hsum : ∑ j, G (⟨k - 1, by omega⟩ : Fin k) j *
          G (⟨k - 1, by omega⟩ : Fin k) j =
        ∑ j, v j ^ 2 * (aux643rp eta0 (⟨k - 1, by omega⟩ : Fin k) *
          aux643rp eta0 (⟨k - 1, by omega⟩ : Fin k)).eval (alpha j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hentry, Polynomial.eval_mul]
      ring
    have hdeg : (aux643rp eta0 (⟨k - 1, by omega⟩ : Fin k) *
        aux643rp eta0 (⟨k - 1, by omega⟩ : Fin k)).natDegree ≤ n + 1 := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      have h1 := aux643rp_deg_le eta0 (⟨k - 1, by omega⟩ : Fin k)
      omega
    rw [hsum, aux640_dotP alpha v hinj hn2 lambda hlam _ hdeg]
    have hcoeff : ∀ a : ℕ,
        (aux643rp eta0 (⟨k - 1, by omega⟩ : Fin k) *
          aux643rp eta0 (⟨k - 1, by omega⟩ : Fin k)).coeff a =
        (if a = 2 * k - 2 then 1 else 0) +
          (if a = 2 * k - 1 then 2 * eta0 else 0) +
          (if a = 2 * k then eta0 ^ 2 else 0) := by
      intro a
      rw [aux643rp_last hk eta0]
      exact aux643L_sq_coeff hk eta0 a
    rw [hcoeff (n - 1), hcoeff n, hcoeff (n + 1)]
    have e1 : n - 1 ≠ 2 * k - 2 := by omega
    have e2 : n - 1 = 2 * k - 1 := by omega
    have e3 : n - 1 ≠ 2 * k := by omega
    have e4 : n ≠ 2 * k - 2 := by omega
    have e5 : n ≠ 2 * k - 1 := by omega
    have e6 : n = 2 * k := by omega
    have e7 : n + 1 ≠ 2 * k - 2 := by omega
    have e8 : n + 1 ≠ 2 * k - 1 := by omega
    have e9 : n + 1 ≠ 2 * k := by omega
    simp only [if_neg e1, if_pos e2, if_neg e3, if_neg e4, if_neg e5,
      if_pos e6, if_neg e7, if_neg e8, if_neg e9]
    ring
  have hrow0_of_so : Audit.A9106.IsEuclideanSO G →
      ∀ i i' : Fin k, ∑ j, G i j * G i' j = 0 := by
    intro hSO i i'
    apply hSO
    · exact Submodule.subset_span (Set.mem_range_self i)
    · exact Submodule.subset_span (Set.mem_range_self i')
  -- key: a row pair whose product polynomial has degree ≤ n-1 and
  -- nonzero coefficient at n-1 contradicts self-orthogonality
  have key : ∀ (lambda : F) (i i' : Fin k),
      (∀ j, lambda * aux640u alpha j = v j ^ 2) → lambda ≠ 0 →
      (aux643rp eta0 i * aux643rp eta0 i').natDegree ≤ n - 1 →
      (aux643rp eta0 i * aux643rp eta0 i').coeff (n - 1) ≠ 0 →
      ¬ Audit.A9106.IsEuclideanSO G := by
    intro lambda i i' hlam hlambda_ne hdeg hcoeff hSO
    have hsum0 := hrow0_of_so hSO i i'
    have hsum : ∑ j, G i j * G i' j =
        ∑ j, v j ^ 2 *
          (aux643rp eta0 i * aux643rp eta0 i').eval (alpha j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hentry, hentry, Polynomial.eval_mul]
      ring
    rw [hsum, aux640_dotP alpha v hinj hn2 lambda hlam _ (by omega)]
      at hsum0
    have hc1 : (aux643rp eta0 i * aux643rp eta0 i').coeff n = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hc2 : (aux643rp eta0 i * aux643rp eta0 i').coeff (n + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hc1, hc2] at hsum0
    simp only [mul_zero, add_zero] at hsum0
    rcases mul_eq_zero.mp hsum0 with h | h
    · exact hlambda_ne h
    · exact hcoeff h
  -- in the n = 2k cases, self-orthogonality forces v^2 = lambda * u
  have hderive : n = 2 * k → 6 ≤ 2 * k →
      Audit.A9106.IsEuclideanSO G →
      ∃ lambda : F, lambda ≠ 0 ∧
        ∀ j, lambda * aux640u alpha j = v j ^ 2 := by
    intro hn_eq hk6 hSO
    have hrow0 := hrow0_of_so hSO
    set s : ℕ → F := fun m => ∑ j, v j ^ 2 * alpha j ^ m with hsdef
    have hmom_small : ∀ m : ℕ, m ≤ 2 * k - 4 → s m = 0 := by
      intro m hm
      set i : Fin k := ⟨min m (k - 2), by omega⟩ with hidef
      set i' : Fin k := ⟨m - min m (k - 2), by omega⟩ with hi'def
      have hi : i.val ≠ k - 1 := by
        show min m (k - 2) ≠ k - 1
        omega
      have hi' : i'.val ≠ k - 1 := by
        show m - min m (k - 2) ≠ k - 1
        omega
      have hsum : ∑ j, G i j * G i' j = s m := by
        rw [hsdef]
        apply Finset.sum_congr rfl
        intro j _
        rw [hentry, hentry]
        unfold aux643rp
        rw [if_neg hi, if_neg hi']
        simp only [Polynomial.eval_pow, Polynomial.eval_X]
        have hval : i.val + i'.val = m := by
          show min m (k - 2) + (m - min m (k - 2)) = m
          omega
        rw [← hval, pow_add]
        ring
      rw [← hsum]
      exact hrow0 i i'
    have hlast_mom : ∀ i : Fin k, i.val ≠ k - 1 →
        s (k - 1 + i.val) + eta0 * s (k + i.val) = 0 := by
      intro i hi
      have hsum : ∑ j, G (⟨k - 1, by omega⟩ : Fin k) j * G i j =
          s (k - 1 + i.val) + eta0 * s (k + i.val) := by
        rw [hsdef, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [hentry, hentry, aux643rp_last hk eta0]
        unfold aux643rp
        rw [if_neg hi]
        simp only [Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
        rw [pow_add, pow_add]
        ring
      rw [← hsum]
      exact hrow0 _ i
    have hs1 : s (2 * k - 3) = 0 := by
      have h := hlast_mom (⟨k - 3, by omega⟩ : Fin k) (by show k - 3 ≠ k - 1; omega)
      change s (k - 1 + (k - 3)) + eta0 * s (k + (k - 3)) = 0 at h
      rw [show k - 1 + (k - 3) = 2 * k - 4 by omega,
        show k + (k - 3) = 2 * k - 3 by omega,
        hmom_small _ (by omega), zero_add] at h
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' heta0
      · exact h'
    have hs2 : s (2 * k - 2) = 0 := by
      have h := hlast_mom (⟨k - 2, by omega⟩ : Fin k) (by show k - 2 ≠ k - 1; omega)
      change s (k - 1 + (k - 2)) + eta0 * s (k + (k - 2)) = 0 at h
      rw [show k - 1 + (k - 2) = 2 * k - 3 by omega,
        show k + (k - 2) = 2 * k - 2 by omega, hs1, zero_add] at h
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' heta0
      · exact h'
    have hmom : ∀ m : ℕ, m ≤ n - 2 → s m = 0 := by
      intro m hm
      by_cases h1 : m ≤ 2 * k - 4
      · exact hmom_small m h1
      · have h2 : m = 2 * k - 3 ∨ m = 2 * k - 2 := by omega
        rcases h2 with rfl | rfl
        · exact hs1
        · exact hs2
    -- Lagrange polynomial at i identifies v i ^ 2 / u i with s (n-1)
    have heq : ∀ i : Fin n,
        v i ^ 2 * ∏ t ∈ Finset.univ.erase i, (alpha i - alpha t) =
          s (n - 1) := by
      intro i
      set P : Polynomial F :=
        ∏ t ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (alpha t))
        with hPdef
      have hA : ∑ j, v j ^ 2 * P.eval (alpha j) =
          v i ^ 2 * ∏ t ∈ Finset.univ.erase i, (alpha i - alpha t) := by
        rw [Finset.sum_eq_single i]
        · congr 1
          rw [hPdef, Polynomial.eval_prod]
          apply Finset.prod_congr rfl
          intro t _
          simp
        · intro j _ hji
          have heval0 : P.eval (alpha j) = 0 := by
            rw [hPdef, Polynomial.eval_prod]
            apply Finset.prod_eq_zero
              (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
            simp
          rw [heval0, mul_zero]
        · simp
      have hPdeg : P.natDegree ≤ n - 1 := by
        refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
        simp [Polynomial.natDegree_X_sub_C_le,
          Finset.card_erase_of_mem (Finset.mem_univ i)]
      have hPcoeff : P.coeff (n - 1) = 1 := by
        have hmonic : P.Monic := by
          rw [hPdef]
          apply Polynomial.monic_prod_of_monic
          intro t _
          exact Polynomial.monic_X_sub_C (alpha t)
        have hdegP : P.natDegree = n - 1 := by
          rw [hPdef, Polynomial.natDegree_prod _ _
            (fun t _ => Polynomial.X_sub_C_ne_zero (alpha t))]
          simp [Polynomial.natDegree_X_sub_C,
            Finset.card_erase_of_mem (Finset.mem_univ i)]
        have hlead := hmonic.leadingCoeff
        unfold Polynomial.leadingCoeff at hlead
        rw [hdegP] at hlead
        exact hlead
      have hB : ∑ j, v j ^ 2 * P.eval (alpha j) = s (n - 1) := by
        have heval : ∀ j, P.eval (alpha j) =
            ∑ m ∈ Finset.range n, P.coeff m * alpha j ^ m := by
          intro j
          rw [Polynomial.eval_eq_sum_range]
          apply Finset.sum_subset
          · intro m hm
            rw [Finset.mem_range] at hm ⊢
            omega
          · intro m hm1 hm2
            rw [Finset.mem_range] at hm1 hm2
            push_neg at hm2
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
              zero_mul]
        have hstep : ∑ j, v j ^ 2 * P.eval (alpha j) =
            ∑ m ∈ Finset.range n, P.coeff m * s m := by
          have hterm : ∀ j, v j ^ 2 * P.eval (alpha j) =
              ∑ m ∈ Finset.range n,
                P.coeff m * (v j ^ 2 * alpha j ^ m) := by
            intro j
            rw [heval j, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro m _
            ring
          rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro m _
          rw [hsdef, Finset.mul_sum]
        rw [hstep, Finset.sum_eq_single (n - 1)]
        · rw [hPcoeff, one_mul]
        · intro m hm hne
          rw [Finset.mem_range] at hm
          rw [hmom m (by omega), mul_zero]
        · intro h
          rw [Finset.mem_range] at h
          omega
      exact hA.symm.trans hB
    refine ⟨s (n - 1), ?_, ?_⟩
    · intro hlam0
      have h0 := heq ⟨0, by omega⟩
      rw [hlam0] at h0
      have hne : v (⟨0, by omega⟩ : Fin n) ^ 2 *
          ∏ t ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
            (alpha ⟨0, by omega⟩ - alpha t) ≠ 0 := by
        apply mul_ne_zero (pow_ne_zero 2 (hv _))
        rw [Finset.prod_ne_zero_iff]
        intro t ht
        rw [Finset.mem_erase] at ht
        exact sub_ne_zero.mpr (hdist _ _ (Ne.symm ht.1))
      exact hne h0
    · intro j
      have hDne : ∏ t ∈ Finset.univ.erase j, (alpha j - alpha t) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro t ht
        rw [Finset.mem_erase] at ht
        exact sub_ne_zero.mpr (hdist _ _ (Ne.symm ht.1))
      unfold aux640u
      rw [Finset.prod_inv_distrib, ← div_eq_mul_inv,
        div_eq_iff hDne]
      exact (heq j).symm
  rcases hcases with ⟨hn_eq, hk6, hSne, hSeq⟩ |
    ⟨hn_eq, hk6, hSne, hSne2, hchar⟩ |
    ⟨hn_eq, hk6, hSeq, hchar⟩ |
    ⟨hn_eq, lambda, hlambda_ne, hlambda⟩
  · intro hSO
    obtain ⟨lambda, hlambda_ne, hlam⟩ := hderive hn_eq hk6 hSO
    have h0 := hrow0_of_so hSO (⟨k - 1, by omega⟩ : Fin k)
      (⟨k - 1, by omega⟩ : Fin k)
    rw [hlast_inner lambda hlam hn_eq] at h0
    unfold Audit.A9106.alphaSum at hSeq
    have hfactor : 2 * eta0 + (∑ i, alpha i) * eta0 ^ 2 = eta0 := by
      linear_combination eta0 * hSeq
    rw [hfactor] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact hlambda_ne h
    · exact heta0 h
  · intro hSO
    obtain ⟨lambda, hlambda_ne, hlam⟩ := hderive hn_eq hk6 hSO
    have h0 := hrow0_of_so hSO (⟨k - 1, by omega⟩ : Fin k)
      (⟨k - 1, by omega⟩ : Fin k)
    rw [hlast_inner lambda hlam hn_eq] at h0
    unfold Audit.A9106.alphaSum at hSne
    have h2 : (2 : F) = 0 := by
      have h := CharP.cast_eq_zero F (ringChar F)
      rw [hchar] at h
      exact_mod_cast h
    rw [h2, zero_mul, zero_add] at h0
    have hne : lambda * ((∑ i, alpha i) * eta0 ^ 2) ≠ 0 :=
      mul_ne_zero hlambda_ne
        (mul_ne_zero hSne (pow_ne_zero 2 heta0))
    exact hne h0
  · intro hSO
    obtain ⟨lambda, hlambda_ne, hlam⟩ := hderive hn_eq hk6 hSO
    have h0 := hrow0_of_so hSO (⟨k - 1, by omega⟩ : Fin k)
      (⟨k - 1, by omega⟩ : Fin k)
    rw [hlast_inner lambda hlam hn_eq] at h0
    unfold Audit.A9106.alphaSum at hSeq
    rw [hSeq, zero_mul, add_zero] at h0
    have h2 : (2 : F) ≠ 0 := by
      intro h2eq
      have hdvd : ringChar F ∣ 2 := by
        have h : ((2 : ℕ) : F) = 0 := by exact_mod_cast h2eq
        exact (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h
      have hle : ringChar F ≤ 2 :=
        Nat.le_of_dvd (by norm_num) hdvd
      have hne1 : ringChar F ≠ 1 := CharP.ringChar_ne_one (R := F)
      have hne0 : ringChar F ≠ 0 := by
        intro h0'
        rw [h0'] at hdvd
        simp at hdvd
      omega
    have hne : lambda * (2 * eta0) ≠ 0 :=
      mul_ne_zero hlambda_ne (mul_ne_zero h2 heta0)
    exact hne h0
  · have hlam : ∀ j, lambda * aux640u alpha j = v j ^ 2 := by
      intro j
      have h := hlambda j
      unfold Audit.A9106.uValue at h
      unfold aux640u
      rw [← h]
    refine key lambda (⟨k - 1, by omega⟩ : Fin k)
      (⟨k - 1, by omega⟩ : Fin k) hlam hlambda_ne ?_ ?_
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have h1 := aux643rp_deg_le eta0 (⟨k - 1, by omega⟩ : Fin k)
      omega
    · have hcoeff : (aux643rp eta0 (⟨k - 1, by omega⟩ : Fin k) *
          aux643rp eta0 (⟨k - 1, by omega⟩ : Fin k)).coeff (n - 1) =
          eta0 ^ 2 := by
        rw [aux643rp_last hk eta0, aux643L_sq_coeff hk eta0 (n - 1)]
        have e1 : n - 1 ≠ 2 * k - 2 := by omega
        have e2 : n - 1 ≠ 2 * k - 1 := by omega
        have e3 : n - 1 = 2 * k := by omega
        simp only [e3, if_neg (by omega : ¬ 2 * k = 2 * k - 2),
          if_neg (by omega : ¬ 2 * k = 2 * k - 1), if_pos rfl, if_true,
          zero_add]
      rw [hcoeff]
      exact pow_ne_zero 2 heta0

end Sub.S9691
