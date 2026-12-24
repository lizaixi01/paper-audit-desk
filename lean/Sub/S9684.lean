import Mathlib
import Audit.A9176

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9684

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


def aux641h {F : Type*} [Field F] {n : ℕ} (alpha : Fin n → F) (t : ℕ) : F :=
  ∑ e ∈ Finset.univ.filter (fun e : Fin n → Fin (t + 1) => ∑ i, (e i).val = t),
    ∏ i, alpha i ^ (e i).val

def aux641e {F : Type*} [Field F] {n : ℕ} (alpha : Fin n → F) (s : ℕ) : F :=
  ∑ S ∈ Finset.powersetCard s Finset.univ, ∏ i ∈ S, alpha i

lemma aux641h_zero {F : Type*} [Field F] {n : ℕ} (alpha : Fin n → F) :
    aux641h alpha 0 = 1 := by
  unfold aux641h
  simp

lemma aux641e_zero {F : Type*} [Field F] {n : ℕ} (alpha : Fin n → F) :
    aux641e alpha 0 = 1 := by
  unfold aux641e
  simp

lemma aux641e_of_gt {F : Type*} [Field F] {n : ℕ} (alpha : Fin n → F)
    {s : ℕ} (hs : n < s) : aux641e alpha s = 0 := by
  unfold aux641e
  rw [Finset.powersetCard_eq_empty.mpr (by simp; omega)]
  simp

lemma aux641_coeff_sum_C_X_pow {F : Type*} [Field F] {ι : Type*}
    (s : Finset ι) (c : ι → F) (d : ι → ℕ) (t : ℕ) :
    (∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ (d i)).coeff t =
      ∑ i ∈ s.filter (fun i => d i = t), c i := by
  rw [Finset.sum_filter]
  have hcoeff : (∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ (d i)).coeff t =
      ∑ i ∈ s, (Polynomial.C (c i) * Polynomial.X ^ (d i)).coeff t := by simp
  rw [hcoeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : d i = t
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (fun hh => h hh.symm), if_neg h]

lemma aux641_prod_neg_C_X {F : Type*} [Field F] {n : ℕ} (a : Fin n → F)
    (S : Finset (Fin n)) :
    ∏ i ∈ S, (-(Polynomial.C (a i) * Polynomial.X)) =
      Polynomial.C ((-1) ^ S.card * ∏ i ∈ S, a i) * Polynomial.X ^ S.card := by
  have h1 : ∀ i ∈ S, (-(Polynomial.C (a i) * Polynomial.X)) =
      Polynomial.C (-a i) * Polynomial.X := by
    intro i _
    simp [Polynomial.C_neg, neg_mul]
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib]
  simp [← Polynomial.C_mul', Finset.prod_neg, Finset.prod_const]

lemma aux641_prod_neg_C {F : Type*} [Field F] {n : ℕ} (a : Fin n → F)
    (S : Finset (Fin n)) :
    ∏ i ∈ S, (-Polynomial.C (a i)) =
      Polynomial.C ((-1) ^ S.card * ∏ i ∈ S, a i) := by
  have h1 : ∀ i ∈ S, (-Polynomial.C (a i)) = Polynomial.C (-a i) := by
    intro i _
    simp [Polynomial.C_neg]
  rw [Finset.prod_congr rfl h1]
  simp [← Polynomial.C_mul', Finset.prod_neg]

lemma aux641_coeff_E {F : Type*} [Field F] {n : ℕ} (alpha : Fin n → F)
    (s : ℕ) :
    (∏ i, (1 - Polynomial.C (alpha i) * Polynomial.X)).coeff s =
      (-1) ^ s * aux641e alpha s := by
  have hexp : (∏ i, (1 - Polynomial.C (alpha i) * Polynomial.X)) =
      ∑ S ∈ Finset.univ.powerset,
        Polynomial.C ((-1) ^ S.card * ∏ i ∈ S, alpha i) *
          Polynomial.X ^ S.card := by
    have h1 : ∀ i : Fin n, (1 - Polynomial.C (alpha i) * Polynomial.X) =
        (-(Polynomial.C (alpha i) * Polynomial.X)) + 1 := by
      intro i
      ring
    rw [Finset.prod_congr rfl (fun i _ => h1 i),
      Finset.prod_add (fun i => -(Polynomial.C (alpha i) * Polynomial.X))
        (fun _ => 1) Finset.univ]
    apply Finset.sum_congr rfl
    intro S _
    rw [aux641_prod_neg_C_X alpha S]
    simp
  rw [hexp, aux641_coeff_sum_C_X_pow]
  have hfil : (Finset.univ : Finset (Fin n)).powerset.filter (fun S => S.card = s) =
      Finset.powersetCard s (Finset.univ : Finset (Fin n)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  rw [hfil]
  unfold aux641e
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.mem_powersetCard] at hS
  rw [hS.2]

lemma aux641_coeff_Q {F : Type*} [Field F] {n : ℕ} (alpha : Fin n → F)
    {s : ℕ} (hs : s ≤ n) :
    (∏ i, (Polynomial.X - Polynomial.C (alpha i))).coeff (n - s) =
      (-1) ^ s * aux641e alpha s := by
  have hexp : (∏ i, (Polynomial.X - Polynomial.C (alpha i))) =
      ∑ S ∈ Finset.univ.powerset,
        Polynomial.C ((-1) ^ S.card * ∏ i ∈ S, alpha i) *
          Polynomial.X ^ (n - S.card) := by
    have h1 : ∀ i : Fin n, (Polynomial.X - Polynomial.C (alpha i)) =
        (-Polynomial.C (alpha i)) + Polynomial.X := by
      intro i
      ring
    rw [Finset.prod_congr rfl (fun i _ => h1 i),
      Finset.prod_add (fun i => -Polynomial.C (alpha i))
        (fun _ => Polynomial.X) Finset.univ]
    apply Finset.sum_congr rfl
    intro S hS
    rw [aux641_prod_neg_C alpha S]
    have hcard : (Finset.univ \ S).card = n - S.card := by
      rw [Finset.card_sdiff]
      simp
    simp [Finset.prod_const, hcard]
  rw [hexp, aux641_coeff_sum_C_X_pow]
  have hfil : (Finset.univ : Finset (Fin n)).powerset.filter (fun S => n - S.card = n - s) =
      Finset.powersetCard s (Finset.univ : Finset (Fin n)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsub, hcard⟩
      refine ⟨hsub, ?_⟩
      have hle : S.card ≤ n := by
        calc S.card ≤ Finset.univ.card := Finset.card_le_card hsub
          _ = n := by simp
      omega
    · rintro ⟨hsub, rfl⟩
      exact ⟨hsub, rfl⟩
  rw [hfil]
  unfold aux641e
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.mem_powersetCard] at hS
  rw [hS.2]

lemma aux641h_eq_sum_fin {F : Type*} [Field F] {n : ℕ} (alpha : Fin n → F)
    {u T : ℕ} (huT : u ≤ T) :
    aux641h alpha u =
      ∑ p ∈ Finset.univ.filter
          (fun p : Fin n → Fin (T + 1) => ∑ i, (p i).val = u),
        ∏ i, alpha i ^ (p i).val := by
  unfold aux641h
  apply Finset.sum_bij (fun e _ i => Fin.castLE (by omega) (e i))
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    calc ∑ i, (Fin.castLE (by omega) (e i)).val = ∑ i, (e i).val := rfl
      _ = u := he.2
  · intro e _ e' _ h
    funext i
    have hi := congrFun h i
    have hval : (e i).val = (e' i).val := congrArg (fun x : Fin (T + 1) => x.val) hi
    exact Fin.ext hval
  · intro p hp
    rw [Finset.mem_filter] at hp
    have hle : ∀ i, (p i).val ≤ u := by
      intro i
      calc (p i).val ≤ ∑ j, (p j).val :=
            Finset.single_le_sum (f := fun j => (p j).val) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = u := hp.2
    refine ⟨fun i => ⟨(p i).val, by have := hle i; omega⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hp.2⟩
    · funext i
      exact Fin.ext rfl
  · intro e _
    apply Finset.prod_congr rfl
    intro i _
    rfl

lemma aux641_coeff_geomProd {F : Type*} [Field F] {n : ℕ}
    (alpha : Fin n → F) {t u : ℕ} (hu : u ≤ t) :
    (∏ i, ∑ e : Fin (t + 1),
      Polynomial.C (alpha i ^ e.val) * Polynomial.X ^ e.val).coeff u =
      aux641h alpha u := by
  rw [Fintype.prod_sum]
  have hterm : ∀ p : Fin n → Fin (t + 1),
      (∏ i, Polynomial.C (alpha i ^ (p i).val) *
        Polynomial.X ^ (p i).val) =
        Polynomial.C (∏ i, alpha i ^ (p i).val) *
          Polynomial.X ^ (∑ i, (p i).val) := by
    intro p
    rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C,
      Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_congr rfl (fun p _ => hterm p),
    aux641_coeff_sum_C_X_pow, aux641h_eq_sum_fin alpha hu]

lemma aux641_coeff_R {F : Type*} [Field F] {n : ℕ} (alpha : Fin n → F)
    {t : ℕ} (ht : 1 ≤ t) :
    (∏ i, (1 - (Polynomial.C (alpha i) * Polynomial.X) ^ (t + 1))).coeff t =
      0 := by
  have hexp : (∏ i, (1 - (Polynomial.C (alpha i) * Polynomial.X) ^ (t + 1))) =
      ∑ S ∈ Finset.univ.powerset,
        Polynomial.C ((-1) ^ S.card * ∏ i ∈ S, alpha i ^ (t + 1)) *
          Polynomial.X ^ (S.card * (t + 1)) := by
    have h1 : ∀ i : Fin n,
        (1 - (Polynomial.C (alpha i) * Polynomial.X) ^ (t + 1)) =
          (-(Polynomial.C (alpha i ^ (t + 1)) * Polynomial.X ^ (t + 1))) + 1 := by
      intro i
      rw [mul_pow, Polynomial.C_pow]
      ring
    rw [Finset.prod_congr rfl (fun i _ => h1 i),
      Finset.prod_add
        (fun i => -(Polynomial.C (alpha i ^ (t + 1)) * Polynomial.X ^ (t + 1)))
        (fun _ => 1) Finset.univ]
    apply Finset.sum_congr rfl
    intro S _
    have hprod : ∏ i ∈ S,
        (-(Polynomial.C (alpha i ^ (t + 1)) * Polynomial.X ^ (t + 1))) =
        Polynomial.C ((-1) ^ S.card * ∏ i ∈ S, alpha i ^ (t + 1)) *
          Polynomial.X ^ (S.card * (t + 1)) := by
      have h2 : ∀ i ∈ S,
          (-(Polynomial.C (alpha i ^ (t + 1)) * Polynomial.X ^ (t + 1))) =
            Polynomial.C (-(alpha i ^ (t + 1))) * Polynomial.X ^ (t + 1) := by
        intro i _
        simp [Polynomial.C_neg, neg_mul]
      rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib,
        Finset.prod_const, ← pow_mul, mul_comm (t + 1) S.card]
      simp [← Polynomial.C_mul', Finset.prod_neg]
    rw [hprod]
    simp
  rw [hexp, aux641_coeff_sum_C_X_pow]
  apply Finset.sum_eq_zero
  intro S hS
  rw [Finset.mem_filter] at hS
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0] at hS
    simp at hS
    omega
  · have : t + 1 ≤ S.card * (t + 1) := by
      calc t + 1 = 1 * (t + 1) := by ring
        _ ≤ S.card * (t + 1) := by
            apply Nat.mul_le_mul_right
            omega
    omega

lemma aux641h_rec {F : Type*} [Field F] {n : ℕ} (alpha : Fin n → F)
    {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ Finset.range (t + 1),
      (-1) ^ s * aux641e alpha s * aux641h alpha (t - s) = 0 := by
  classical
  set E : Polynomial F := ∏ i, (1 - Polynomial.C (alpha i) * Polynomial.X)
    with hEdef
  set G : Polynomial F := ∏ i, ∑ e : Fin (t + 1),
    Polynomial.C (alpha i ^ e.val) * Polynomial.X ^ e.val with hGdef
  have hEG : E * G =
      ∏ i, (1 - (Polynomial.C (alpha i) * Polynomial.X) ^ (t + 1)) := by
    rw [hEdef, hGdef, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hgeom : (∑ e : Fin (t + 1),
        Polynomial.C (alpha i ^ e.val) * Polynomial.X ^ e.val) =
        ∑ e ∈ Finset.range (t + 1), (Polynomial.C (alpha i) * Polynomial.X) ^ e := by
      rw [Fin.sum_univ_eq_sum_range
        (fun e => Polynomial.C (alpha i ^ e) * Polynomial.X ^ e) (t + 1)]
      apply Finset.sum_congr rfl
      intro e _
      rw [mul_pow, Polynomial.C_pow]
    rw [hgeom]
    have h := geom_sum_mul (Polynomial.C (alpha i) * Polynomial.X) (t + 1)
    linear_combination -h
  have hcoeff := congrArg (fun P : Polynomial F => P.coeff t) hEG
  rw [aux641_coeff_R alpha ht] at hcoeff
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => E.coeff a * G.coeff b) t] at hcoeff
  rw [← hcoeff]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_range] at hs
  rw [hEdef, aux641_coeff_E, hGdef,
    aux641_coeff_geomProd alpha (by omega : t - s ≤ t)]

lemma aux641S_eq_h {F : Type*} [Field F] {n : ℕ} (alpha : Fin n → F)
    (hinj : Function.Injective alpha) (hn : 2 ≤ n) (t : ℕ) :
    ∑ i, aux640u alpha i * alpha i ^ (n - 1 + t) = aux641h alpha t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have h := aux640_mono alpha hinj hn (n - 1) (by omega)
      simp only [add_zero] at h ⊢
      rw [h, aux641h_zero]
      have e1 : n - 1 ≠ n := by omega
      have e2 : n - 1 ≠ n + 1 := by omega
      simp [e1, e2]
    · classical
      set Q : Polynomial F := ∏ i, (Polynomial.X - Polynomial.C (alpha i))
        with hQdef
      have hQdeg : Q.natDegree ≤ n := by
        rw [hQdef]
        refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
        simp [Polynomial.natDegree_X_sub_C_le]
      have hroot : ∀ i : Fin n,
          alpha i ^ n + ∑ s ∈ Finset.Icc 1 n,
            (-1) ^ s * aux641e alpha s * alpha i ^ (n - s) = 0 := by
        intro i
        have heval : Q.eval (alpha i) = 0 := by
          rw [hQdef, Polynomial.eval_prod]
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp
        have hexp : Q.eval (alpha i) =
            ∑ m ∈ Finset.range (n + 1), Q.coeff m * alpha i ^ m := by
          rw [Polynomial.eval_eq_sum_range]
          apply Finset.sum_subset
          · intro m hm
            rw [Finset.mem_range] at hm ⊢
            omega
          · intro m hm1 hm2
            rw [Finset.mem_range] at hm1 hm2
            push_neg at hm2
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        rw [hexp] at heval
        have hsplit : ∑ m ∈ Finset.range (n + 1), Q.coeff m * alpha i ^ m =
            alpha i ^ n + ∑ s ∈ Finset.Icc 1 n,
              (-1) ^ s * aux641e alpha s * alpha i ^ (n - s) := by
          have h1 : ∑ m ∈ Finset.range (n + 1), Q.coeff m * alpha i ^ m =
              Q.coeff n * alpha i ^ n +
                ∑ m ∈ Finset.range n, Q.coeff m * alpha i ^ m := by
            rw [Finset.sum_range_succ]
            ring
          have hQn : Q.coeff n = 1 := by
            have h := aux641_coeff_Q alpha (s := 0) (by omega)
            simp [aux641e_zero] at h
            simpa using h
          rw [h1, hQn, one_mul]
          congr 1
          have h2 : ∑ m ∈ Finset.range n, Q.coeff m * alpha i ^ m =
              ∑ s ∈ Finset.Icc 1 n, Q.coeff (n - s) * alpha i ^ (n - s) := by
            apply Finset.sum_bij (fun m _ => n - m)
            · intro m hm
              rw [Finset.mem_range] at hm
              rw [Finset.mem_Icc]
              omega
            · intro a ha b hb hab
              rw [Finset.mem_range] at ha hb
              omega
            · intro s hs
              rw [Finset.mem_Icc] at hs
              refine ⟨n - s, by rw [Finset.mem_range]; omega, by omega⟩
            · intro m hm
              rw [Finset.mem_range] at hm
              have : n - (n - m) = m := by omega
              rw [this]
          rw [h2]
          apply Finset.sum_congr rfl
          intro s hs
          rw [Finset.mem_Icc] at hs
          rw [hQdef, aux641_coeff_Q alpha hs.2]
        rw [hsplit] at heval
        exact heval
      have hS : ∑ i, aux640u alpha i * alpha i ^ (n - 1 + t) =
          -∑ s ∈ Finset.Icc 1 n,
            (-1) ^ s * aux641e alpha s *
              (∑ i, aux640u alpha i * alpha i ^ (n - s + (t - 1))) := by
        have hterm : ∀ i : Fin n,
            aux640u alpha i * alpha i ^ (n - 1 + t) =
              -∑ s ∈ Finset.Icc 1 n,
                (-1) ^ s * aux641e alpha s *
                  (aux640u alpha i * alpha i ^ (n - s + (t - 1))) := by
          intro i
          have hpow : alpha i ^ (n - 1 + t) =
              alpha i ^ (t - 1) * alpha i ^ n := by
            rw [← pow_add]
            congr 1
            omega
          have hroot' : alpha i ^ n =
              -∑ s ∈ Finset.Icc 1 n,
                (-1) ^ s * aux641e alpha s * alpha i ^ (n - s) := by
            have h := hroot i
            linear_combination h
          have hstep : aux640u alpha i * alpha i ^ (n - 1 + t) =
              (aux640u alpha i * alpha i ^ (t - 1)) * alpha i ^ n := by
            rw [hpow]
            ring
          rw [hstep, hroot', mul_neg, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro s _
          have hpow2 : alpha i ^ (n - s + (t - 1)) =
              alpha i ^ (t - 1) * alpha i ^ (n - s) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hpow2]
          ring
        rw [Finset.sum_congr rfl (fun i _ => hterm i),
          Finset.sum_neg_distrib, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum]
      have hinner : ∀ s ∈ Finset.Icc 1 n,
          (∑ i, aux640u alpha i * alpha i ^ (n - s + (t - 1))) =
            if s ≤ t then aux641h alpha (t - s) else 0 := by
        intro s hs
        rw [Finset.mem_Icc] at hs
        by_cases hst : s ≤ t
        · rw [if_pos hst]
          have hexp : n - s + (t - 1) = n - 1 + (t - s) := by omega
          rw [hexp]
          exact ih (t - s) (by omega)
        · rw [if_neg hst]
          have h := aux640_mono alpha hinj hn (n - s + (t - 1)) (by omega)
          rw [h]
          have e1 : n - s + (t - 1) ≠ n - 1 := by omega
          have e2 : n - s + (t - 1) ≠ n := by omega
          have e3 : n - s + (t - 1) ≠ n + 1 := by omega
          simp [e1, e2, e3]
      rw [hS, Finset.sum_congr rfl (fun s hs => by
        rw [hinner s hs])]
      have hrec := aux641h_rec alpha ht
      have hsplit : ∑ s ∈ Finset.range (t + 1),
            (-1) ^ s * aux641e alpha s * aux641h alpha (t - s) =
          aux641h alpha t +
            ∑ s ∈ Finset.Icc 1 n,
              (-1) ^ s * aux641e alpha s *
                (if s ≤ t then aux641h alpha (t - s) else 0) := by
        have h1 : ∑ s ∈ Finset.range (t + 1),
              (-1) ^ s * aux641e alpha s * aux641h alpha (t - s) =
            aux641h alpha t +
              ∑ s ∈ Finset.Icc 1 t,
                (-1) ^ s * aux641e alpha s * aux641h alpha (t - s) := by
          rw [Finset.sum_range_succ']
          simp only [aux641e_zero, pow_zero, one_mul, Nat.sub_zero]
          rw [add_comm]
          congr 1
          apply Finset.sum_bij (fun (s : ℕ) _ => s + 1)
          · intro s hs
            rw [Finset.mem_range] at hs
            rw [Finset.mem_Icc]
            omega
          · intro a _ b _ hab
            omega
          · intro s hs
            rw [Finset.mem_Icc] at hs
            exact ⟨s - 1, by rw [Finset.mem_range]; omega, by omega⟩
          · intro s _
            ring_nf
        rw [h1]
        congr 1
        by_cases htn : t ≤ n
        · have h2 : ∑ s ∈ Finset.Icc 1 n,
                (-1) ^ s * aux641e alpha s *
                  (if s ≤ t then aux641h alpha (t - s) else 0) =
              ∑ s ∈ Finset.Icc 1 t,
                (-1) ^ s * aux641e alpha s * aux641h alpha (t - s) := by
            refine (Finset.sum_subset (s₁ := Finset.Icc 1 t) (s₂ := Finset.Icc 1 n) ?_ ?_).symm.trans ?_
            · intro s hs
              rw [Finset.mem_Icc] at hs ⊢
              omega
            · intro s hs1 hs2
              rw [Finset.mem_Icc] at hs1 hs2
              have : ¬ s ≤ t := by omega
              simp [this]
            · apply Finset.sum_congr rfl
              intro s hs
              rw [Finset.mem_Icc] at hs
              simp [hs.2]
          rw [h2]
        · have h2 : ∑ s ∈ Finset.Icc 1 t,
                (-1) ^ s * aux641e alpha s * aux641h alpha (t - s) =
              ∑ s ∈ Finset.Icc 1 n,
                (-1) ^ s * aux641e alpha s * aux641h alpha (t - s) := by
            apply Eq.symm
            apply Finset.sum_subset
            · intro s hs
              rw [Finset.mem_Icc] at hs ⊢
              omega
            · intro s hs1 hs2
              rw [Finset.mem_Icc] at hs1 hs2
              have hsn : n < s := by omega
              simp [aux641e_of_gt alpha hsn]
          rw [h2]
          apply Finset.sum_congr rfl
          intro s hs
          rw [Finset.mem_Icc] at hs
          simp [show s ≤ t by omega]
      rw [hsplit] at hrec
      linear_combination -hrec

lemma aux641_dotP {F : Type*} [Field F] {n : ℕ} (alpha v : Fin n → F)
    (hinj : Function.Injective alpha) (hn : 2 ≤ n) (lambda : F)
    (hlam : ∀ j, lambda * aux640u alpha j = v j ^ 2)
    (P : Polynomial F) {ell : ℕ} (hP : P.natDegree ≤ n - 1 + ell) :
    ∑ j, v j ^ 2 * P.eval (alpha j) =
      lambda * ∑ t ∈ Finset.range (ell + 1),
        P.coeff (n - 1 + t) * aux641h alpha t := by
  classical
  have heval : ∀ j, P.eval (alpha j) =
      ∑ m ∈ Finset.range (n + ell), P.coeff m * alpha j ^ m := by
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
      lambda * ∑ m ∈ Finset.range (n + ell), P.coeff m *
        (∑ j, aux640u alpha j * alpha j ^ m) := by
    have hterm : ∀ j, v j ^ 2 * P.eval (alpha j) =
        ∑ m ∈ Finset.range (n + ell),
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
  have hsplit : ∑ m ∈ Finset.range (n + ell), P.coeff m *
        (∑ j, aux640u alpha j * alpha j ^ m) =
      ∑ t ∈ Finset.range (ell + 1),
        P.coeff (n - 1 + t) * aux641h alpha t := by
    have hrange : n + ell = (n - 1) + (ell + 1) := by omega
    rw [hrange, Finset.sum_range_add]
    have hzero : ∑ m ∈ Finset.range (n - 1), P.coeff m *
        (∑ j, aux640u alpha j * alpha j ^ m) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      rw [Finset.mem_range] at hm
      have h := aux640_mono alpha hinj hn m (by omega)
      rw [h]
      have e1 : m ≠ n - 1 := by omega
      have e2 : m ≠ n := by omega
      have e3 : m ≠ n + 1 := by omega
      simp [e1, e2, e3]
    rw [hzero, zero_add]
    apply Finset.sum_congr rfl
    intro t _
    rw [aux641S_eq_h alpha hinj hn t]
  exact hsplit

lemma aux641_coeff_Epoly {F : Type*} [Field F] {ell : ℕ}
    (eta : Fin (ell + 1) → F) (a : ℕ) :
    (∑ s : Fin (ell + 1), Polynomial.C (eta s) *
      Polynomial.X ^ s.val).coeff a =
      if h : a ≤ ell then eta ⟨a, by omega⟩ else 0 := by
  have hcoeff : (∑ s : Fin (ell + 1), Polynomial.C (eta s) *
        Polynomial.X ^ s.val).coeff a =
      ∑ s : Fin (ell + 1),
        (Polynomial.C (eta s) * Polynomial.X ^ s.val).coeff a := by simp
  rw [hcoeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases ha : a ≤ ell
  · rw [dif_pos ha]
    rw [Finset.sum_eq_single ⟨a, by omega⟩]
    · simp
    · intro s _ hs
      have hne : a ≠ s.val := by
        intro h
        apply hs
        exact Fin.ext h.symm
      simp [hne]
    · simp
  · rw [dif_neg ha]
    apply Finset.sum_eq_zero
    intro s _
    have hne : a ≠ s.val := by
      have hs := s.isLt
      omega
    simp [hne]

lemma aux641_Epoly_natDegree_le {F : Type*} [Field F] {ell : ℕ}
    (eta : Fin (ell + 1) → F) :
    (∑ s : Fin (ell + 1), Polynomial.C (eta s) *
      Polynomial.X ^ s.val).natDegree ≤ ell := by
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  apply Finset.sup_le
  intro s _
  refine le_trans (Polynomial.natDegree_C_mul_le _ _)
    (le_trans (Polynomial.natDegree_X_pow_le _) (by have := s.isLt; omega))

lemma aux641_coeff_last_sq {F : Type*} [Field F] {k ell : ℕ}
    (hk : 2 ≤ k) (eta : Fin (ell + 1) → F) {t : ℕ} (ht : t ≤ ell) :
    ((Polynomial.X ^ (k - 1) +
        ∑ s : Fin (ell + 1), Polynomial.C (eta s) *
          Polynomial.X ^ (k + s.val)) ^ 2).coeff (2 * k + ell + t) =
      ∑ i : Fin (ell + 1),
        if h : t ≤ i.val then
          eta i * eta ⟨ell + t - i.val, by have hi := i.isLt; omega⟩
        else 0 := by
  classical
  set E : Polynomial F := ∑ s : Fin (ell + 1), Polynomial.C (eta s) *
    Polynomial.X ^ s.val with hEdef
  have hrp : (Polynomial.X ^ (k - 1) +
        ∑ s : Fin (ell + 1), Polynomial.C (eta s) *
          Polynomial.X ^ (k + s.val)) =
      Polynomial.X ^ (k - 1) * (1 + Polynomial.X * E) := by
    have hsum : (∑ s : Fin (ell + 1), Polynomial.C (eta s) *
          Polynomial.X ^ (k + s.val)) = Polynomial.X ^ k * E := by
      rw [hEdef, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [pow_add]
      ring
    rw [hsum]
    have hk1 : (Polynomial.X : Polynomial F) ^ (k - 1) * Polynomial.X =
        Polynomial.X ^ k := by
      rw [← pow_succ]
      congr 1
      omega
    linear_combination (-E) * hk1
  have hcoeffE2 : (E ^ 2).coeff (ell + t) =
      ∑ i : Fin (ell + 1),
        if h : t ≤ i.val then
          eta i * eta ⟨ell + t - i.val, by have hi := i.isLt; omega⟩
        else 0 := by
    have hanti : (E ^ 2).coeff (ell + t) =
        ∑ a ∈ Finset.range (ell + t + 1),
          E.coeff a * E.coeff (ell + t - a) := by
      rw [pow_two, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => E.coeff a * E.coeff b) (ell + t)]
    have hterm : ∀ a : ℕ, E.coeff a * E.coeff (ell + t - a) =
        if h : t ≤ a ∧ a ≤ ell then
          eta ⟨a, by omega⟩ * eta ⟨ell + t - a, by omega⟩ else 0 := by
      intro a
      rw [hEdef, aux641_coeff_Epoly, aux641_coeff_Epoly]
      by_cases ha : a ≤ ell
      · by_cases hta : t ≤ a
        · have hb : ell + t - a ≤ ell := by omega
          rw [dif_pos ha, dif_pos hb, dif_pos ⟨hta, ha⟩]
        · have hb : ¬ ell + t - a ≤ ell := by omega
          rw [dif_pos ha, dif_neg hb, dif_neg (by omega : ¬ (t ≤ a ∧ a ≤ ell))]
          simp
      · rw [dif_neg ha, dif_neg (by omega : ¬ (t ≤ a ∧ a ≤ ell))]
        simp
    have hrange : ∑ a ∈ Finset.range (ell + t + 1),
          E.coeff a * E.coeff (ell + t - a) =
        ∑ a ∈ Finset.range (ell + 1),
          if h : t ≤ a ∧ a ≤ ell then
            eta ⟨a, by omega⟩ * eta ⟨ell + t - a, by omega⟩ else 0 := by
      rw [Finset.sum_congr rfl (fun a _ => hterm a)]
      apply Eq.symm
      apply Finset.sum_subset
      · intro a ha
        rw [Finset.mem_range] at ha ⊢
        omega
      · intro a ha1 ha2
        rw [Finset.mem_range] at ha1 ha2
        rw [dif_neg (by omega : ¬ (t ≤ a ∧ a ≤ ell))]
    have hfin : ∑ i : Fin (ell + 1),
          (if h : t ≤ i.val then
            eta i * eta ⟨ell + t - i.val, by have hi := i.isLt; omega⟩
          else 0) =
        ∑ a ∈ Finset.range (ell + 1),
          if h : t ≤ a ∧ a ≤ ell then
            eta ⟨a, by omega⟩ * eta ⟨ell + t - a, by omega⟩ else 0 := by
      have h1 : ∀ i : Fin (ell + 1),
          (if h : t ≤ i.val then
            eta i * eta ⟨ell + t - i.val, by have hi := i.isLt; omega⟩
          else 0) =
          if h : t ≤ i.val ∧ i.val ≤ ell then
            eta ⟨i.val, by omega⟩ *
              eta ⟨ell + t - i.val, by omega⟩ else 0 := by
        intro i
        have hi := i.isLt
        by_cases h : t ≤ i.val
        · rw [dif_pos h, dif_pos ⟨h, by omega⟩]
        · rw [dif_neg h, dif_neg (by omega : ¬ (t ≤ i.val ∧ i.val ≤ ell))]
      rw [Finset.sum_congr rfl (fun i _ => h1 i)]
      exact Fin.sum_univ_eq_sum_range
        (fun a => if h : t ≤ a ∧ a ≤ ell then
          eta ⟨a, by omega⟩ * eta ⟨ell + t - a, by omega⟩ else 0)
        (ell + 1)
    rw [hanti, hrange, ← hfin]
  have hsq : ((Polynomial.X ^ (k - 1) +
        ∑ s : Fin (ell + 1), Polynomial.C (eta s) *
          Polynomial.X ^ (k + s.val)) ^ 2) =
      Polynomial.X ^ (2 * k - 2) * (1 + Polynomial.X * E) ^ 2 := by
    rw [hrp, mul_pow, ← pow_mul]
    congr 2
    omega
  rw [hsq]
  have hidx : 2 * k + ell + t = (ell + t + 2) + (2 * k - 2) := by omega
  rw [hidx, Polynomial.coeff_X_pow_mul]
  have hexp : (1 + Polynomial.X * E) ^ 2 =
      1 + (Polynomial.X * E + Polynomial.X * E) +
        Polynomial.X ^ 2 * E ^ 2 := by ring
  rw [hexp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one]
  have h1 : (Polynomial.X * E).coeff (ell + t + 2) = 0 := by
    have h2 : (Polynomial.X * E).coeff (ell + t + 2) =
        E.coeff (ell + t + 1) := by
      rw [show (Polynomial.X : Polynomial F) =
        Polynomial.X ^ 1 from (pow_one _).symm,
        show ell + t + 2 = (ell + t + 1) + 1 from rfl,
        Polynomial.coeff_X_pow_mul]
    rw [h2]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hdeg := aux641_Epoly_natDegree_le eta
    rw [← hEdef] at hdeg
    omega
  have h4 : (Polynomial.X ^ 2 * E ^ 2).coeff (ell + t + 2) =
      (E ^ 2).coeff (ell + t) := by
    rw [show ell + t + 2 = (ell + t) + 2 from rfl,
      Polynomial.coeff_X_pow_mul]
  rw [h1, h4, hcoeffE2]
  simp

noncomputable def aux641rp {F : Type*} [Field F] {k ell : ℕ} (eta : Fin (ell + 1) → F)
    (i : Fin k) : Polynomial F :=
  if i.val = k - 1 then
    Polynomial.X ^ (k - 1) + ∑ t : Fin (ell + 1),
      Polynomial.C (eta t) * Polynomial.X ^ (k + t.val)
  else Polynomial.X ^ i.val

theorem prove_claim_1 : Audit.A9176.claim_1 := by
  intro p m hp hm F _ _ _ hcard n k ell alpha v eta hk hkn hell hn hdist hv
    _ hetaell hlam hconv
  obtain ⟨lambda, _hlambda_ne, hlambda⟩ := hlam
  have hinj : Function.Injective alpha := by
    intro a b hab
    by_contra hne
    exact hdist a b hne hab
  have hn2 : 2 ≤ n := by omega
  set G := Audit.A9176.twistedGeneratorGeneral (n := n) (k := k) (ell := ell)
    alpha v eta with hGdef
  have hentry : ∀ i j, G i j = v j * (aux641rp eta i).eval (alpha j) := by
    intro i j
    by_cases hi : i.val = k - 1
    · have h1 : G i j = v j * (alpha j ^ (k - 1) +
          ∑ t : Fin (ell + 1), eta t * alpha j ^ (k + t.val)) := by
        rw [hGdef]
        unfold Audit.A9176.twistedGeneratorGeneral
        simp [hi]
      rw [h1]
      congr 1
      unfold aux641rp
      rw [if_pos hi, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X]
      congr 1
      show (∑ t : Fin (ell + 1), eta t * alpha j ^ (k + t.val)) =
        Polynomial.evalRingHom (alpha j)
          (∑ t : Fin (ell + 1),
            Polynomial.C (eta t) * Polynomial.X ^ (k + t.val))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro t _
      simp
    · have h1 : G i j = v j * alpha j ^ i.val := by
        rw [hGdef]
        unfold Audit.A9176.twistedGeneratorGeneral
        simp [hi]
      rw [h1]
      congr 1
      unfold aux641rp
      rw [if_neg hi]
      simp
  have hdeg_all : ∀ i : Fin k, (aux641rp eta i).natDegree ≤ k + ell := by
    intro i
    by_cases hi : i.val = k - 1
    · unfold aux641rp
      rw [if_pos hi]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_X_pow_le _) (by omega)
      · refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        apply Finset.sup_le
        intro t _
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        refine le_trans (Polynomial.natDegree_X_pow_le _) ?_
        have ht := t.isLt
        omega
    · unfold aux641rp
      rw [if_neg hi]
      refine le_trans (Polynomial.natDegree_X_pow_le _) ?_
      have hi2 := i.isLt
      omega
  have hdeg_small : ∀ i : Fin k, i.val ≠ k - 1 →
      (aux641rp eta i).natDegree ≤ k - 2 := by
    intro i hi
    unfold aux641rp
    rw [if_neg hi]
    refine le_trans (Polynomial.natDegree_X_pow_le _) ?_
    have hi2 := i.isLt
    omega
  have hrow : ∀ i i' : Fin k, ∑ j, G i j * G i' j = 0 := by
    intro i i'
    have hQdeg : (aux641rp eta i * aux641rp eta i').natDegree ≤
        n - 1 + ell := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      have h1 := hdeg_all i
      have h2 := hdeg_all i'
      omega
    have hsum : ∑ j, G i j * G i' j =
        ∑ j, v j ^ 2 * (aux641rp eta i * aux641rp eta i').eval (alpha j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hentry i j, hentry i' j, Polynomial.eval_mul]
      ring
    rw [hsum, aux641_dotP alpha v hinj hn2 lambda hlambda
      (aux641rp eta i * aux641rp eta i') hQdeg]
    have hsum0 : ∑ t ∈ Finset.range (ell + 1),
        (aux641rp eta i * aux641rp eta i').coeff (n - 1 + t) *
          aux641h alpha t = 0 := by
      by_cases hboth : i.val = k - 1 ∧ i'.val = k - 1
      · obtain ⟨hi, hi'⟩ := hboth
        have hrp_eq : aux641rp eta i * aux641rp eta i' =
            (Polynomial.X ^ (k - 1) + ∑ s : Fin (ell + 1),
              Polynomial.C (eta s) * Polynomial.X ^ (k + s.val)) ^ 2 := by
          unfold aux641rp
          rw [if_pos hi, if_pos hi', pow_two]
        have h1 : ∀ t ∈ Finset.range (ell + 1),
            (aux641rp eta i * aux641rp eta i').coeff (n - 1 + t) *
                aux641h alpha t =
              Audit.A9176.completeSymmetric alpha t *
                (∑ s : Fin (ell + 1), if h : t ≤ s.val then
                  eta s * eta ⟨ell + t - s.val, by omega⟩ else 0) := by
          intro t ht
          rw [Finset.mem_range] at ht
          have hcoeff : (aux641rp eta i * aux641rp eta i').coeff
                (n - 1 + t) =
              ∑ s : Fin (ell + 1), if h : t ≤ s.val then
                eta s * eta ⟨ell + t - s.val, by omega⟩ else 0 := by
            rw [hrp_eq, show n - 1 + t = 2 * k + ell + t by omega]
            exact aux641_coeff_last_sq hk eta (by omega)
          rw [hcoeff]
          exact mul_comm _ _
        rw [Finset.sum_congr rfl h1, ← Fin.sum_univ_eq_sum_range]
        exact hconv
      · have hQsmall : (aux641rp eta i * aux641rp eta i').natDegree ≤
            n - 3 := by
          refine le_trans Polynomial.natDegree_mul_le ?_
          by_cases hi : i.val = k - 1
          · have hi' : i'.val ≠ k - 1 := fun h => hboth ⟨hi, h⟩
            have h1 := hdeg_all i
            have h2 := hdeg_small i' hi'
            omega
          · have h1 := hdeg_small i hi
            have h2 := hdeg_all i'
            omega
        apply Finset.sum_eq_zero
        intro t ht
        have hcoeff : (aux641rp eta i * aux641rp eta i').coeff
            (n - 1 + t) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hcoeff, zero_mul]
    rw [hsum0, mul_zero]
  intro x hx y hy
  exact aux640_so G hrow x hx y hy

end Sub.S9684
