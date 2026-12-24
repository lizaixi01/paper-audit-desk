import Mathlib
import Audit.A9188

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9690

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

noncomputable def aux642rp {F : Type*} [Field F] {k ell : ℕ}
    (eta : Fin (ell + 1) → F) (i : Fin k) : Polynomial F :=
  if i.val = k - 1 then
    Polynomial.X ^ (k - 1) + ∑ t : Fin (ell + 1),
      Polynomial.C (eta t) * Polynomial.X ^ (k + t.val)
  else Polynomial.X ^ i.val

lemma aux642rp_last {F : Type*} [Field F] {k ell : ℕ} (hk : 2 ≤ k)
    (eta : Fin (ell + 1) → F) :
    aux642rp eta (⟨k - 1, by omega⟩ : Fin k) =
      Polynomial.X ^ (k - 1) + ∑ t : Fin (ell + 1),
        Polynomial.C (eta t) * Polynomial.X ^ (k + t.val) := by
  unfold aux642rp
  rw [if_pos rfl]

lemma aux642rp_coeff_top {F : Type*} [Field F] {k ell : ℕ} (hk : 2 ≤ k)
    (eta : Fin (ell + 1) → F) :
    (aux642rp eta (⟨k - 1, by omega⟩ : Fin k)).coeff (k + ell) =
      eta ⟨ell, by omega⟩ := by
  rw [aux642rp_last hk eta, Polynomial.coeff_add]
  have h1 : (Polynomial.X ^ (k - 1) : Polynomial F).coeff (k + ell) = 0 := by
    rw [Polynomial.coeff_X_pow]
    exact if_neg (by omega)
  have h2 : (∑ t : Fin (ell + 1),
        Polynomial.C (eta t) * Polynomial.X ^ (k + t.val)).coeff
        (k + ell) = eta ⟨ell, by omega⟩ := by
    have hcoeff : (∑ t : Fin (ell + 1),
          Polynomial.C (eta t) * Polynomial.X ^ (k + t.val)).coeff
          (k + ell) =
        ∑ t : Fin (ell + 1),
          (Polynomial.C (eta t) * Polynomial.X ^ (k + t.val)).coeff
            (k + ell) := by simp
    rw [hcoeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ⟨ell, by omega⟩]
    · simp
    · intro t _ ht
      have hne : ell ≠ t.val := by
        intro h
        apply ht
        exact Fin.ext h.symm
      simp [hne]
    · simp
  rw [h1, h2, zero_add]

lemma aux642rp_deg_le {F : Type*} [Field F] {k ell : ℕ}
    (eta : Fin (ell + 1) → F) (i : Fin k) :
    (aux642rp eta i).natDegree ≤ k + ell := by
  by_cases hi : i.val = k - 1
  · unfold aux642rp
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
  · unfold aux642rp
    rw [if_neg hi]
    refine le_trans (Polynomial.natDegree_X_pow_le _) ?_
    have hi2 := i.isLt
    omega

lemma aux642rp_deg_small {F : Type*} [Field F] {k ell : ℕ}
    (eta : Fin (ell + 1) → F) (i : Fin k) (hi : i.val ≠ k - 1) :
    (aux642rp eta i).natDegree ≤ i.val := by
  unfold aux642rp
  rw [if_neg hi]
  exact Polynomial.natDegree_X_pow_le _

theorem prove_claim_1 : Audit.A9188.claim_1 := by
  intro p m hp hm F _ _ _ hcard n k ell alpha v eta hk hkn hell1 helln
    hdist hv _heta_some hetaell hlam hcases
  obtain ⟨lambda, hlambda_ne, hlambda⟩ := hlam
  have hinj : Function.Injective alpha := by
    intro a b hab
    by_contra hne
    exact hdist a b hne hab
  have hn2 : 2 ≤ n := by omega
  set G := Audit.A9188.twistedGeneratorGeneral (n := n) (k := k)
    (ell := ell) alpha v eta with hGdef
  have hentry : ∀ i j, G i j = v j * (aux642rp eta i).eval (alpha j) := by
    intro i j
    by_cases hi : i.val = k - 1
    · have h1 : G i j = v j * (alpha j ^ (k - 1) +
          ∑ t : Fin (ell + 1), eta t * alpha j ^ (k + t.val)) := by
        rw [hGdef]
        unfold Audit.A9188.twistedGeneratorGeneral
        simp [hi]
      rw [h1]
      congr 1
      unfold aux642rp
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
        unfold Audit.A9188.twistedGeneratorGeneral
        simp [hi]
      rw [h1]
      congr 1
      unfold aux642rp
      rw [if_neg hi]
      simp
  have hlam' : ∀ j, lambda * aux640u alpha j = v j ^ 2 := by
    intro j
    have h := hlambda j
    unfold Audit.A9188.uValue at h
    unfold aux640u
    exact h
  have key : ∀ i i' : Fin k,
      (aux642rp eta i * aux642rp eta i').natDegree ≤ n - 1 →
      (aux642rp eta i * aux642rp eta i').coeff (n - 1) ≠ 0 →
      ¬ Audit.A9188.IsEuclideanSO G := by
    intro i i' hdeg hcoeff hSO
    have hsum0 : ∑ j, G i j * G i' j = 0 := by
      apply hSO
      · exact Submodule.subset_span (Set.mem_range_self i)
      · exact Submodule.subset_span (Set.mem_range_self i')
    have hsum : ∑ j, G i j * G i' j =
        ∑ j, v j ^ 2 *
          (aux642rp eta i * aux642rp eta i').eval (alpha j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hentry i j, hentry i' j, Polynomial.eval_mul]
      ring
    rw [hsum, aux640_dotP alpha v hinj hn2 lambda hlam'
      (aux642rp eta i * aux642rp eta i') (by omega)] at hsum0
    have hc1 : (aux642rp eta i * aux642rp eta i').coeff n = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hc2 : (aux642rp eta i * aux642rp eta i').coeff (n + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hc1, hc2] at hsum0
    simp only [mul_zero, add_zero] at hsum0
    rcases mul_eq_zero.mp hsum0 with h | h
    · exact hlambda_ne h
    · exact hcoeff h
  rcases hcases with ⟨hn_eq, hell1'⟩ | ⟨hn_eq, hell2⟩ | ⟨hn_eq, hell_eq⟩
  · -- n = 2k, 1 ≤ ell: row k-1-ell against the last row
    have hell_le : ell ≤ k - 1 := by omega
    refine key (⟨k - 1 - ell, by omega⟩ : Fin k) (⟨k - 1, by omega⟩ : Fin k) ?_ ?_
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have h1 := aux642rp_deg_small eta (⟨k - 1 - ell, by omega⟩ : Fin k)
        (by simp only; omega)
      have h2 := aux642rp_deg_le eta (⟨k - 1, by omega⟩ : Fin k)
      simp only at h1
      omega
    · have hrp : aux642rp eta (⟨k - 1 - ell, by omega⟩ : Fin k) =
          Polynomial.X ^ (k - 1 - ell) := by
        unfold aux642rp
        rw [if_neg (by simp only; omega)]
      rw [hrp, show n - 1 = (k + ell) + (k - 1 - ell) by omega,
        Polynomial.coeff_X_pow_mul, aux642rp_coeff_top hk eta]
      exact hetaell
  · -- n = 2k+1, 2 ≤ ell: row k-ell against the last row
    have hell_le : ell ≤ k := by omega
    refine key (⟨k - ell, by omega⟩ : Fin k) (⟨k - 1, by omega⟩ : Fin k) ?_ ?_
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have h1 := aux642rp_deg_small eta (⟨k - ell, by omega⟩ : Fin k)
        (by simp only; omega)
      have h2 := aux642rp_deg_le eta (⟨k - 1, by omega⟩ : Fin k)
      simp only at h1
      omega
    · have hrp : aux642rp eta (⟨k - ell, by omega⟩ : Fin k) =
          Polynomial.X ^ (k - ell) := by
        unfold aux642rp
        rw [if_neg (by simp only; omega)]
      rw [hrp, show n - 1 = (k + ell) + (k - ell) by omega,
        Polynomial.coeff_X_pow_mul, aux642rp_coeff_top hk eta]
      exact hetaell
  · -- n = 2k+3, ell = 1: last row against itself
    subst hell_eq
    refine key (⟨k - 1, by omega⟩ : Fin k) (⟨k - 1, by omega⟩ : Fin k) ?_ ?_
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have h2 := aux642rp_deg_le eta (⟨k - 1, by omega⟩ : Fin k)
      omega
    · have hdegL : (aux642rp eta (⟨k - 1, by omega⟩ : Fin k)).natDegree ≤ k + 1 :=
        aux642rp_deg_le eta _
      have htop : (aux642rp eta (⟨k - 1, by omega⟩ : Fin k)).coeff (k + 1) =
          eta ⟨1, by omega⟩ := aux642rp_coeff_top hk eta
      rw [show n - 1 = 2 * k + 2 by omega, Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (k + 1, k + 1)]
      · rw [htop]
        exact mul_ne_zero hetaell hetaell
      · rintro ⟨a, b⟩ hab hne
        have hab : a + b = 2 * k + 2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        by_cases ha : k + 1 < a
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt hdegL ha), zero_mul]
        · have hb : k + 1 < b := by
            by_contra hb
            apply hne
            have : a = k + 1 ∧ b = k + 1 := by omega
            rw [Prod.ext_iff]
            exact this
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt hdegL hb), mul_zero]
      · intro h
        exfalso
        apply h
        exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)

end Sub.S9690
