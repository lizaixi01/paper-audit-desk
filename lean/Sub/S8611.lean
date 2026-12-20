import Mathlib
import Audit.A2548

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8611

open Audit.A2548
open Finset Polynomial
open scoped Polynomial
abbrev w68_gcd {α:Type} [EuclideanDomain α] [DecidableEq α]:α → α → α := EuclideanDomain.gcd
theorem w68_bn:phi1=X-1 := rfl
theorem w68_bu (p:ℕ) :
    phi2 p=∑ i ∈ range p, X ^ i := by
  unfold phi2
  apply Finset.sum_congr rfl
  intro i _
  rw [X_pow_eq_monomial]
theorem w68_cb (p:ℕ) :
    phi3 p=∑ l ∈ range p, (X ^ p) ^ l := by
  unfold phi3
  apply Finset.sum_congr rfl
  intro l _
  rw [← X_pow_eq_monomial, ← pow_mul, mul_comm l p]
theorem w68_bo (p:ℕ) :
    phi1*phi2 p=X ^ p-1 := by
  rw [w68_bn, w68_bu, mul_comm, geom_sum_mul]
theorem w68_bh (p:ℕ) :
    (phi1*phi2 p)*phi3 p=X ^ (p ^ 2)-1 := by
  rw [w68_bo, w68_cb, mul_comm, geom_sum_mul, ← pow_mul,
    pow_two p]
theorem w68_cg:(2:(ZMod 2)[X])=0 := by
  have h1:((2:ℕ):(ZMod 2)[X]) =
      C (((2:ℕ):ZMod 2)) := by
    rw [C_eq_natCast]
  have h2:(((2:ℕ):ZMod 2))=0 := by decide
  rw [h2] at h1
  simpa using h1
theorem w68_cd (n:ℕ) :
    (X ^ n-1:(ZMod 2)[X]) ^ 2 =
      X ^ (2*n)-1 := by
  have h2 := w68_cg
  calc (X ^ n-1:(ZMod 2)[X]) ^ 2
     =X ^ (2*n)-2*X ^ n+1 := by ring
    _=X ^ (2*n)-1 := by
        rw [h2]
        simp
        linear_combination h2
theorem w68_q (p:ℕ) :
    X ^ (2*p ^ 2)-1 =
      phi1 ^ 2*phi2 p ^ 2*phi3 p ^ 2 := by
  have h1:(X:(ZMod 2)[X]) ^ (2*p ^ 2)-1 =
      (X ^ (p ^ 2)-1) ^ 2 := by
    rw [w68_cd]
  rw [h1, ← w68_bh p]
  ring
theorem w68_bp:phi1.natDegree=1 := by
  rw [w68_bn]
  compute_degree!
theorem w68_bq:phi1 ≠ 0 := by
  intro h
  have := w68_bp
  rw [h] at this
  simp at this
theorem w68_i {p i:ℕ} (hi:i < p) :
    (phi2 p).coeff i=1 := by
  unfold phi2
  rw [aux_coeff_finset_sum]
  refine (Finset.sum_eq_single i ?_ ?_).trans ?_
  · intro j hj hne
    rw [mem_range] at hj
    simp only [coeff_monomial, Finsupp.single_apply]
    rw [if_neg]
    exact fun hexp => hne hexp
  · intro hnot
    rw [mem_range] at hnot
    exact absurd hi hnot
  · simp
theorem w68_bv {p:ℕ} (hp:0 < p) :
    (phi2 p).natDegree=p-1 := by
  apply le_antisymm
  · unfold phi2
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro i hi
    rw [mem_range] at hi
    exact le_trans (natDegree_monomial_le _) (by omega)
  · have hcoeff:(phi2 p).coeff (p-1)=1 :=
      w68_i (by omega)
    exact le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
theorem w68_bw {p:ℕ} (hp:0 < p):phi2 p ≠ 0 := by
  intro h
  have hcoeff:(phi2 p).coeff (p-1)=1 :=
    w68_i (by omega)
  rw [h] at hcoeff
  simp at hcoeff
theorem w68_am {p u:ℕ} (hp:0 < p) (hu:u < 2*p ^ 2) :
    (genPoly p).coeff u=(ebit p u:ZMod 2) := by
  unfold genPoly seqPoly
  rw [aux_coeff_finset_sum]
  refine (Finset.sum_eq_single u ?_ ?_).trans ?_
  · intro n hn hne
    rw [mem_range] at hn
    simp only [coeff_monomial, Finsupp.single_apply]
    rw [if_neg]
    exact fun hexp => hne hexp
  · intro hnot
    rw [mem_range] at hnot
    exact absurd hu hnot
  · simp
theorem w68_an {p:ℕ} (hp:0 < p) :
    (genPoly p).natDegree < 2*p ^ 2 :=
  aux_seqPoly_natDegree_lt hp _
noncomputable def w68_r (N M:ℕ) (S:(ZMod 2)[X]) :
    (ZMod 2)[X] :=
  ∑ i ∈ range N,
    monomial i (∑ t ∈ range M, S.coeff (i+t*N))
theorem w68_u {N M i:ℕ} (hi:i < N) (S:(ZMod 2)[X]) :
    (w68_r N M S).coeff i=∑ t ∈ range M, S.coeff (i+t*N) := by
  unfold w68_r
  rw [aux_coeff_finset_sum]
  refine (Finset.sum_eq_single i ?_ ?_).trans ?_
  · intro j hj hne
    rw [mem_range] at hj
    simp only [coeff_monomial, Finsupp.single_apply]
    rw [if_neg]
    exact fun hexp => hne hexp
  · intro hnot
    rw [mem_range] at hnot
    exact absurd hi hnot
  · simp
theorem w68_v {N M i:ℕ} (hi:N ≤ i)
    (S:(ZMod 2)[X]):(w68_r N M S).coeff i=0 := by
  unfold w68_r
  rw [aux_coeff_finset_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [mem_range] at hj
  simp only [coeff_monomial, Finsupp.single_apply]
  rw [if_neg]
  omega
theorem w68_ad {N M:ℕ} (hN:0 < N)
    (S:(ZMod 2)[X]):(w68_r N M S).natDegree < N := by
  have hle:(w68_r N M S).natDegree ≤ N-1 := by
    unfold w68_r
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro i hi
    rw [mem_range] at hi
    exact le_trans (natDegree_monomial_le _) (by omega)
  omega
theorem w68_cc {K:ℕ} {S:(ZMod 2)[X]}
    (hS:S.natDegree < K) :
    S=∑ n ∈ range K, monomial n (S.coeff n) := by
  calc S=∑ n ∈ range K, C (S.coeff n)*X ^ n :=
        as_sum_range_C_mul_X_pow' S hS
    _=∑ n ∈ range K, monomial n (S.coeff n) := by
        apply Finset.sum_congr rfl
        intro n _
        rw [C_mul_X_pow_eq_monomial]
theorem w68_bb (i:ℕ) {M:ℕ} (c:ℕ → ZMod 2) :
    monomial i (∑ t ∈ range M, c t) =
      ∑ t ∈ range M, monomial i (c t) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, sum_range_succ, aux_monomial_add, ih]
theorem w68_p {N M:ℕ} (hN:0 < N) {S:(ZMod 2)[X]}
    (hS:S.natDegree < N*M) :
    X ^ N-1 ∣ S-w68_r N M S := by
  have hSrep:S=∑ t ∈ range M, ∑ i ∈ range N,
      monomial (i+t*N) (S.coeff (i+t*N)) := by
    calc S=∑ n ∈ range (N*M),
          monomial n (S.coeff n) :=
          w68_cc hS
      _=∑ t ∈ range M, ∑ i ∈ range N,
            monomial (i+t*N) (S.coeff (i+t*N)) := by
          rw [mul_comm N M, aux_sum_range_mul_gen hN]
  have hfoldrep:w68_r N M S=∑ t ∈ range M,
      ∑ i ∈ range N, monomial i (S.coeff (i+t*N)) := by
    unfold w68_r
    calc (∑ i ∈ range N,
          monomial i (∑ t ∈ range M, S.coeff (i+t*N)))
       =∑ i ∈ range N, ∑ t ∈ range M,
            monomial i (S.coeff (i+t*N)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact w68_bb i _
      _=∑ t ∈ range M, ∑ i ∈ range N,
            monomial i (S.coeff (i+t*N)) :=
          Finset.sum_comm
  nth_rewrite 1 [hSrep]
  rw [hfoldrep, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro t _
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  have hterm:monomial (i+t*N) (S.coeff (i+t*N)) -
        monomial i (S.coeff (i+t*N)) =
      monomial i (S.coeff (i+t*N)) *
        (X ^ (t*N)-1) := by
    have hmul:monomial (i+t*N) (S.coeff (i+t*N)) =
        monomial i (S.coeff (i+t*N)) *
          X ^ (t*N) := by
      rw [X_pow_eq_monomial, monomial_mul_monomial]
      simp [add_comm]
    rw [hmul]
    ring
  rw [hterm]
  apply dvd_mul_of_dvd_right
  have hdvd:(X:(ZMod 2)[X]) ^ N-1 ∣
      (X ^ N) ^ t-1 :=
    sub_one_dvd_pow_sub_one _ _
  rwa [← pow_mul, mul_comm N t] at hdvd
theorem w68_x {N M:ℕ} (hN:0 < N) {S D:(ZMod 2)[X]}
    (hS:S.natDegree < N*M)
    (hD:D ∣ X ^ N-1) :
    D ∣ S ↔ D ∣ w68_r N M S := by
  have hsub:D ∣ S-w68_r N M S :=
    dvd_trans hD (w68_p hN hS)
  constructor
  · intro h
    have:D ∣ S-(S-w68_r N M S) := dvd_sub h hsub
    rwa [sub_sub_cancel] at this
  · intro h
    have:D ∣ (S-w68_r N M S)+w68_r N M S := dvd_add hsub h
    rwa [sub_add_cancel] at this
theorem w68_t {N M i:ℕ} (hi:i < N)
    (S T:(ZMod 2)[X]) :
    (w68_r N M (S+T)).coeff i =
      (w68_r N M S).coeff i+(w68_r N M T).coeff i := by
  rw [w68_u hi, w68_u hi, w68_u hi,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [coeff_add]
theorem w68_e {N M:ℕ} (hN:0 < N) (P:ℕ → Prop)
    [DecidablePred P] :
    ((range (N*M)).filter P).card =
      ∑ i ∈ range N,
        ((range M).filter (fun t => P (i+t*N))).card := by
  rw [card_filter, mul_comm N M, aux_sum_range_mul_gen hN,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [card_filter]
theorem w68_ce {K:ℕ} {E:(ZMod 2)[X]}
    (hE:E.natDegree < K) :
    E.support.card =
      ((range K).filter (fun u => E.coeff u ≠ 0)).card := by
  congr 1
  ext u
  simp only [mem_support_iff, mem_filter, mem_range]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra hlt
    push_neg at hlt
    exact h (coeff_eq_zero_of_natDegree_lt (by omega))
  · intro h
    exact h.2
theorem w68_y {N M:ℕ} (hN:0 < N) {E:(ZMod 2)[X]}
    (hE:E.natDegree < N*M) :
    ((range N).filter
      (fun i => (w68_r N M E).coeff i ≠ 0)).card ≤ E.support.card := by
  rw [w68_ce hE, w68_e hN]
  rw [card_filter]
  apply Finset.sum_le_sum
  intro i hi
  rw [mem_range] at hi
  by_cases hfold:(w68_r N M E).coeff i ≠ 0
  · rw [if_pos hfold]
    rw [w68_u hi] at hfold
    obtain ⟨t, ht, hne⟩:∃ t ∈ range M, E.coeff (i+t*N) ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hfold (Finset.sum_eq_zero hall)
    exact Finset.card_pos.mpr
      ⟨t, mem_filter.mpr ⟨ht, hne⟩⟩
  · rw [if_neg hfold]
    exact Nat.zero_le _
theorem w68_ch {n m:ℕ} (h:Nat.Coprime 2 n) :
    (ZMod.unitOfCoprime 2 h) ^ m=1 ↔ 2 ^ m ≡ 1 [MOD n] := by
  have key:(((ZMod.unitOfCoprime 2 h) ^ m:(ZMod n)ˣ):ZMod n) =
      ((2 ^ m:ℕ):ZMod n) := by
    simp
  constructor
  · intro h1
    apply (ZMod.natCast_eq_natCast_iff (2 ^ m) 1 n).mp
    have h2 := congrArg Units.val h1
    rw [key] at h2
    simpa using h2
  · intro h1
    apply Units.ext
    rw [key]
    have h2 := (ZMod.natCast_eq_natCast_iff (2 ^ m) 1 n).mpr h1
    simpa using h2
theorem w68_bf {n d:ℕ} (hcop:Nat.Coprime 2 n) (hd:0 < d)
    (hpow:2 ^ d ≡ 1 [MOD n])
    (hmin:∀ m:ℕ, 0 < m → m < d → ¬ 2 ^ m ≡ 1 [MOD n]) :
    orderOf (ZMod.unitOfCoprime 2 hcop)=d := by
  rw [orderOf_eq_iff hd]
  refine ⟨(w68_ch hcop).mpr hpow, ?_⟩
  intro m hm hm0 h1
  exact hmin m hm0 hm ((w68_ch hcop).mp h1)
theorem w68_at {p a:ℕ} (hp:0 < p) (ha:0 < a)
    (h:a ≡ 1 [MOD p]):a ^ p ≡ 1 [MOD p ^ 2] := by
  have hdvd:p ∣ a-1 := (Nat.modEq_iff_dvd' ha).mp h.symm
  obtain ⟨t, ht⟩ := hdvd
  have ha_eq:a=1+p*t := by omega
  haveI:NeZero (p ^ 2) := ⟨by positivity⟩
  have hb2:(((p*t:ℕ)):ZMod (p ^ 2)) *
      (((p*t:ℕ)):ZMod (p ^ 2))=0 :=
    aux_cast_sq_zero ⟨t ^ 2, by ring⟩
  have hexp := aux_binom_sq_zero (R := ZMod (p ^ 2))
    (a := (1:ZMod (p ^ 2))) (b := (((p*t:ℕ)):ZMod (p ^ 2)))
    (n := p-1) hb2
  have hpm1:p-1+1=p := by omega
  rw [hpm1] at hexp
  have hterm:(((p:ℕ)):ZMod (p ^ 2))*(1:ZMod (p ^ 2)) ^ (p-1) *
      (((p*t:ℕ)):ZMod (p ^ 2))=0 := by
    have hdvd2:p ^ 2 ∣ p*(p*t) := ⟨t, by ring⟩
    have hcast:((p*(p*t):ℕ):ZMod (p ^ 2))=0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd2
    push_cast at hcast
    push_cast
    calc ((p:ℕ):ZMod (p ^ 2))*1 ^ (p-1) *
          ((p:ZMod (p ^ 2))*(t:ZMod (p ^ 2)))
       =((p:ℕ):ZMod (p ^ 2))*((p:ZMod (p ^ 2))*(t:ZMod (p ^ 2))) := by
          ring
      _=0 := hcast
  rw [hterm, add_zero] at hexp
  have hcast2:((a ^ p:ℕ):ZMod (p ^ 2))=((1:ℕ):ZMod (p ^ 2)) := by
    rw [ha_eq]
    push_cast
    push_cast at hexp
    simpa using hexp
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast2
theorem w68_n {p:ℕ} (hp:Nat.Prime p) (h3:3 < p) :
    Nat.Coprime 2 p :=
  (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
theorem w68_bz {p:ℕ} (hp:Nat.Prime p) :
    phi3 p=cyclotomic (p ^ 2) (ZMod 2) := by
  have h := cyclotomic_prime_pow_eq_geom_sum (R := ZMod 2) hp (n := 1)
  rw [w68_cb]
  simpa using h.symm
theorem w68_bs {p:ℕ} (hp:Nat.Prime p) :
    phi2 p=cyclotomic p (ZMod 2) := by
  have h := cyclotomic_prime_pow_eq_geom_sum (R := ZMod 2) hp (n := 0)
  rw [w68_bu]
  simpa using h.symm
theorem w68_ap:Irreducible phi1 := by
  have h:phi1=X-C (1:ZMod 2) := by
    simp [phi1]
  rw [h]
  exact irreducible_X_sub_C 1
theorem w68_ar {p:ℕ} (hp:Nat.Prime p) (h3:3 < p)
    (hprim:∀ d:ℕ, 2 ^ d ≡ 1 [MOD p ^ 2] → p*(p-1) ∣ d) :
    Irreducible (phi3 p) := by
  have hcop:Nat.Coprime 2 (p ^ 2) := Nat.Coprime.pow_right 2 (w68_n hp h3)
  have horder:orderOf (ZMod.unitOfCoprime 2 hcop)=p*(p-1) := by
    apply w68_bf hcop (Nat.mul_pos (by omega) (by omega))
    · have h := Nat.ModEq.pow_totient hcop
      rw [Nat.totient_prime_pow hp (show 0 < 2 by norm_num)] at h
      simpa using h
    · intro m hm0 hm hmodeq
      have hdvd := hprim m hmodeq
      have hle := Nat.le_of_dvd hm0 hdvd
      omega
  have hdeg:(phi3 p).natDegree=orderOf (ZMod.unitOfCoprime 2 hcop) := by
    rw [horder, aux_phi3_natDegree (by omega)]
    ring
  have hndvd:¬ 2 ∣ p ^ 2 := by
    intro hd
    have hd2:2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd
    obtain ⟨k, hk⟩ := aux_odd_prime hp h3
    obtain ⟨c, hc⟩ := hd2
    omega
  exact ZMod.irreducible_of_dvd_cyclotomic_of_natDegree hndvd
    (by rw [w68_bz hp]) hdeg
theorem w68_aq {p:ℕ} (hp:Nat.Prime p) (h3:3 < p)
    (hprim:∀ d:ℕ, 2 ^ d ≡ 1 [MOD p ^ 2] → p*(p-1) ∣ d) :
    Irreducible (phi2 p) := by
  have hcop:Nat.Coprime 2 p := w68_n hp h3
  have horder:orderOf (ZMod.unitOfCoprime 2 hcop)=p-1 := by
    apply w68_bf hcop (by omega)
    · have h := Nat.ModEq.pow_totient hcop
      rwa [Nat.totient_prime hp] at h
    · intro m hm0 hm hmodeq
      have hlift:(2 ^ m) ^ p ≡ 1 [MOD p ^ 2] :=
        w68_at (by omega) (by positivity) hmodeq
      rw [← pow_mul] at hlift
      have hdvd := hprim (m*p) hlift
      have hdvd2:p-1 ∣ m := by
        have h1:p*(p-1) ∣ m*p := hdvd
        have h2:(p-1)*p ∣ m*p := by
          rwa [mul_comm p (p-1)] at h1
        exact Nat.dvd_of_mul_dvd_mul_right (by omega) h2
      have hle := Nat.le_of_dvd hm0 hdvd2
      omega
  have hdeg:(phi2 p).natDegree=orderOf (ZMod.unitOfCoprime 2 hcop) := by
    rw [horder, w68_bv (by omega)]
  have hndvd:¬ 2 ∣ p := by
    intro hd
    obtain ⟨k, hk⟩ := aux_odd_prime hp h3
    obtain ⟨c, hc⟩ := hd
    omega
  exact ZMod.irreducible_of_dvd_cyclotomic_of_natDegree hndvd
    (by rw [w68_bs hp]) hdeg
theorem w68_b {n:ℕ} (hn:0 < n) :
    (X:(ZMod 2)[X]) ^ n-1 ≠ 0 := by
  intro h
  have hcoeff := congrArg (fun Q:(ZMod 2)[X] => Q.coeff n) h
  simp only [coeff_sub, coeff_X_pow,
    coeff_one, coeff_zero, if_true,
    if_neg (show ¬ n=0 by omega), sub_zero] at hcoeff
  exact one_ne_zero hcoeff
theorem w68_ak {p:ℕ} (hp:0 < p) (S:(ZMod 2)[X]) :
    w68_gcd
      (X ^ (2*p ^ 2)-1) S ≠ 0 := by
  intro h
  have hdvd := EuclideanDomain.gcd_dvd_left
    (X ^ (2*p ^ 2)-1) S
  simp only [w68_gcd] at h
  rw [h] at hdvd
  exact w68_b (by positivity) (zero_dvd_iff.mp hdvd)
theorem w68_aj {p:ℕ} {S A phi:(ZMod 2)[X]}
    (hirr:Irreducible phi) (hnot:¬ phi ∣ S)
    (hdiv:w68_gcd
      (X ^ (2*p ^ 2)-1) S ∣ A*phi ^ 2) :
    w68_gcd
      (X ^ (2*p ^ 2)-1) S ∣ A := by
  set g := EuclideanDomain.gcd
    (X ^ (2*p ^ 2)-1) S with hg
  have hgS:g ∣ S := EuclideanDomain.gcd_dvd_right _ _
  have hnotg:¬ phi ∣ g := fun h => hnot (dvd_trans h hgS)
  have hcop:IsCoprime phi g := (hirr.coprime_iff_not_dvd).mpr hnotg
  have hcop2:IsCoprime g (phi ^ 2) := hcop.symm.pow_right
  apply hcop2.dvd_of_dvd_mul_left
  rwa [mul_comm A (phi ^ 2)] at hdiv
theorem w68_ai {p:ℕ} (S:(ZMod 2)[X]) :
    w68_gcd
      (X ^ (2*p ^ 2)-1) S ∣
      phi1 ^ 2*phi2 p ^ 2*phi3 p ^ 2 := by
  apply dvd_trans (EuclideanDomain.gcd_dvd_left _ _)
  rw [w68_q p]
theorem w68_o {p:ℕ} (hp:0 < p) :
    (phi1 ^ 2*phi2 p ^ 2).natDegree=2*p := by
  rw [natDegree_mul (pow_ne_zero 2 w68_bq)
    (pow_ne_zero 2 (w68_bw hp)), natDegree_pow,
    natDegree_pow, w68_bp, w68_bv hp]
  omega
theorem w68_ah {p:ℕ} (hp:Nat.Prime p) (h3:3 < p)
    (hprim:∀ d:ℕ, 2 ^ d ≡ 1 [MOD p ^ 2] → p*(p-1) ∣ d)
    {S:(ZMod 2)[X]} (hnot:¬ phi3 p ∣ S) :
    (w68_gcd
      (X ^ (2*p ^ 2)-1) S).natDegree ≤
      2*p := by
  have hdvd:w68_gcd
      (X ^ (2*p ^ 2)-1) S ∣
      phi1 ^ 2*phi2 p ^ 2 :=
    w68_aj (w68_ar hp h3 hprim) hnot
      (w68_ai S)
  calc (w68_gcd
        (X ^ (2*p ^ 2)-1) S).natDegree
      ≤ (phi1 ^ 2*phi2 p ^ 2).natDegree :=
        natDegree_le_of_dvd hdvd
          (mul_ne_zero (pow_ne_zero 2 w68_bq)
            (pow_ne_zero 2 (w68_bw (by omega))))
    _=2*p := w68_o (by omega)
theorem w68_af {p:ℕ} (hp:Nat.Prime p)
    (h3:3 < p)
    (hprim:∀ d:ℕ, 2 ^ d ≡ 1 [MOD p ^ 2] → p*(p-1) ∣ d)
    {S:(ZMod 2)[X]} (hnot1:¬ phi1 ∣ S)
    (hnot3:¬ phi3 p ∣ S) :
    (w68_gcd
      (X ^ (2*p ^ 2)-1) S).natDegree ≤
      2*(p-1) := by
  have hdvd1:w68_gcd
      (X ^ (2*p ^ 2)-1) S ∣
      phi1 ^ 2*phi2 p ^ 2 :=
    w68_aj (w68_ar hp h3 hprim) hnot3
      (w68_ai S)
  have hdvd2:w68_gcd
      (X ^ (2*p ^ 2)-1) S ∣
      phi2 p ^ 2 := by
    apply w68_aj w68_ap hnot1
    rwa [mul_comm (phi1 ^ 2) (phi2 p ^ 2)] at hdvd1
  calc (w68_gcd
        (X ^ (2*p ^ 2)-1) S).natDegree
      ≤ (phi2 p ^ 2).natDegree :=
        natDegree_le_of_dvd hdvd2
          (pow_ne_zero 2 (w68_bw (by omega)))
    _=2*(p-1) := by
        rw [natDegree_pow, w68_bv (by omega)]
theorem w68_ag {p:ℕ} (hp:Nat.Prime p)
    (h3:3 < p)
    (hprim:∀ d:ℕ, 2 ^ d ≡ 1 [MOD p ^ 2] → p*(p-1) ∣ d)
    {S:(ZMod 2)[X]} (hnot2:¬ phi2 p ∣ S)
    (hnot3:¬ phi3 p ∣ S) :
    (w68_gcd
      (X ^ (2*p ^ 2)-1) S).natDegree ≤
      2 := by
  have hdvd1:w68_gcd
      (X ^ (2*p ^ 2)-1) S ∣
      phi1 ^ 2*phi2 p ^ 2 :=
    w68_aj (w68_ar hp h3 hprim) hnot3
      (w68_ai S)
  have hdvd2:w68_gcd
      (X ^ (2*p ^ 2)-1) S ∣
      phi1 ^ 2 :=
    w68_aj (w68_aq hp h3 hprim) hnot2 hdvd1
  calc (w68_gcd
        (X ^ (2*p ^ 2)-1) S).natDegree
      ≤ (phi1 ^ 2).natDegree :=
        natDegree_le_of_dvd hdvd2
          (pow_ne_zero 2 w68_bq)
    _=2 := by
        rw [natDegree_pow, w68_bp]
theorem w68_av {p D target:ℕ} {S:(ZMod 2)[X]}
    (hdeg:(w68_gcd
      (X ^ (2*p ^ 2)-1) S).natDegree ≤ D)
    (htarget:target+D=2*p ^ 2) :
    target ≤ linComp p S := by
  unfold linComp
  simp only [w68_gcd] at hdeg
  omega
theorem w68_au {p D target:ℕ} {S:(ZMod 2)[X]}
    (hdeg:(w68_gcd
      (X ^ (2*p ^ 2)-1) S).natDegree=D)
    (htarget:target+D=2*p ^ 2) :
    linComp p S=target := by
  unfold linComp
  simp only [w68_gcd] at hdeg
  omega
theorem w68_ae {p:ℕ} (hp:0 < p) {S D:(ZMod 2)[X]}
    (hD1:D ∣ X ^ (2*p ^ 2)-1)
    (hD2:D ∣ S)
    (hdeg_le:(w68_gcd
      (X ^ (2*p ^ 2)-1) S).natDegree ≤
      D.natDegree) :
    (w68_gcd
      (X ^ (2*p ^ 2)-1) S).natDegree =
      D.natDegree :=
  le_antisymm hdeg_le
    (natDegree_le_of_dvd (EuclideanDomain.dvd_gcd hD1 hD2)
      (w68_ak hp S))
theorem w68_as {p k target:ℕ}
    (hexists:∃ E:(ZMod 2)[X], E.natDegree < 2*p ^ 2 ∧
      E.support.card ≤ k ∧ linComp p (genPoly p+E)=target)
    (hlower:∀ E:(ZMod 2)[X], E.natDegree < 2*p ^ 2 →
      E.support.card ≤ k → target ≤ linComp p (genPoly p+E)) :
    kErrLC p k=target := by
  unfold kErrLC
  apply le_antisymm
  · obtain ⟨E, hdeg, hcard, hval⟩ := hexists
    apply Nat.sInf_le
    exact ⟨E, hdeg, hcard, hval.symm⟩
  · apply le_csInf
    · obtain ⟨E, hdeg, hcard, hval⟩ := hexists
      exact ⟨target, E, hdeg, hcard, hval.symm⟩
    · intro n hn
      obtain ⟨E, hdeg, hcard, rfl⟩ := hn
      exact hlower E hdeg hcard
theorem w68_al {p:ℕ} (hp:0 < p)
    {E:(ZMod 2)[X]} (hE:E.natDegree < 2*p ^ 2) :
    (genPoly p+E).natDegree < 2*p ^ 2 :=
  lt_of_le_of_lt (natDegree_add_le _ _)
    (max_lt (w68_an hp) hE)
theorem w68_f {p M:ℕ} (f:ℕ → ℕ) :
    (∑ t ∈ range M, (ebit p (f t):ZMod 2)) =
      (((range M).filter (fun t => ebit p (f t) ≠ 0)).card:ZMod 2) := by
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro t _
  rcases aux_ebit_eq_zero_or_one p (f t) with h | h <;> simp [h]
theorem w68_ac {p j l:ℕ} (hp:0 < p) (hj:j < p) (hl:l < p) :
    (w68_r (p ^ 2) 2 (genPoly p)).coeff (j+l*p) =
      (ebit p (j+l*p):ZMod 2) +
        (ebit p (j+p ^ 2+l*p):ZMod 2) := by
  have hlt:j+l*p < p ^ 2 := by
    calc j+l*p < p+l*p := by omega
      _=(l+1)*p := by ring
      _ ≤ p*p := Nat.mul_le_mul (by omega) (le_refl p)
      _=p ^ 2 := by ring
  rw [w68_u hlt]
  rw [sum_range_succ, sum_range_succ]
  simp only [Finset.sum_range_zero, zero_add]
  have h0:(genPoly p).coeff (j+l*p+0*p ^ 2) =
      (ebit p (j+l*p):ZMod 2) := by
    have e:j+l*p+0*p ^ 2=j+l*p := by ring
    rw [e]
    exact w68_am hp (by
      calc j+l*p < p ^ 2 := hlt
        _ ≤ 2*p ^ 2 := by omega)
  have h1:(genPoly p).coeff (j+l*p+1*p ^ 2) =
      (ebit p (j+p ^ 2+l*p):ZMod 2) := by
    have e:j+l*p+1*p ^ 2=j+p ^ 2+l*p := by ring
    rw [e]
    exact w68_am hp (by
      have:j+p ^ 2+l*p=p ^ 2+(j+l*p) := by ring
      rw [this]
      omega)
  rw [h0, h1]
theorem w68_z {p i:ℕ} (hp:0 < p) (hi:i < 2*p) :
    (w68_r (2*p) p (genPoly p)).coeff i=((wtA p i:ℕ):ZMod 2) := by
  rw [w68_u hi]
  have hsum:(∑ t ∈ range p, (genPoly p).coeff (i+t*(2*p))) =
      ∑ t ∈ range p, (ebit p (i+2*t*p):ZMod 2) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [mem_range] at ht
    have e:i+t*(2*p)=i+2*t*p := by ring
    rw [e]
    apply w68_am hp
    calc i+2*t*p < 2*p+2*t*p := by omega
      _=2*(t+1)*p := by ring
      _ ≤ 2*p*p := by
          apply Nat.mul_le_mul _ (le_refl p)
          omega
      _=2*p ^ 2 := by ring
  rw [hsum, w68_f]
  rfl
theorem w68_ab {p j:ℕ} (hp:0 < p) (hj:j < p) :
    (w68_r p (2*p) (genPoly p)).coeff j=((wtB p j:ℕ):ZMod 2) := by
  rw [w68_u hj]
  have hsum:(∑ t ∈ range (2*p), (genPoly p).coeff (j+t*p)) =
      ∑ t ∈ range (2*p), (ebit p (j+t*p):ZMod 2) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [mem_range] at ht
    apply w68_am hp
    calc j+t*p < p+t*p := by omega
      _=(t+1)*p := by ring
      _ ≤ (2*p)*p := Nat.mul_le_mul (by omega) (le_refl p)
      _=2*p ^ 2 := by ring
  rw [hsum, w68_f]
  rfl
theorem w68_ao {p:ℕ} (hp:Nat.Prime p) (h3:3 < p) :
    (genPoly p).support.card=(p-1) ^ 2 / 2 := by
  have hp0:0 < p := by omega
  have hcard:(genPoly p).support.card =
      ∑ i ∈ range (2*p), wtA p i := by
    rw [w68_ce (w68_an hp0)]
    have hrange:2*p ^ 2=(2*p)*p := by ring
    rw [hrange, w68_e (by omega)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold wtA
    congr 1
    apply Finset.filter_congr
    intro t ht
    rw [mem_range] at ht
    have e:i+t*(2*p)=i+2*t*p := by ring
    have hcoeff:(genPoly p).coeff (i+t*(2*p)) =
        (ebit p (i+2*t*p):ZMod 2) := by
      rw [e]
      apply w68_am hp0
      calc i+2*t*p < 2*p+2*t*p := by omega
        _=2*(t+1)*p := by ring
        _ ≤ 2*p*p := Nat.mul_le_mul (by omega) (le_refl p)
        _=2*p ^ 2 := by ring
    rw [hcoeff]
    constructor
    · intro h hzero
      rw [hzero] at h
      simp at h
    · intro h
      exact fun hzero => h (by
        have:(ebit p (i+2*t*p):ZMod 2)=0 := hzero
        rcases aux_ebit_eq_zero_or_one p (i+2*t*p) with h0 | h1
        · exact h0
        · rw [h1] at this
          simp at this)
  rw [hcard]
  have hsum:(∑ i ∈ range (2*p), wtA p i) =
      (p-1)*((p-1) / 2) := by
    have hterm:∀ i ∈ range (2*p),
        wtA p i=if Nat.Coprime i (2*p) then (p-1) / 2 else 0 := by
      intro i hi
      rw [mem_range] at hi
      exact prove_claim_7 p hp h3 i hi
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    rw [Finset.sum_const, smul_eq_mul]
    have hfilter:((range (2*p)).filter
        (fun i => Nat.Coprime i (2*p))).card=p-1 := by
      have h1:((range (2*p)).filter
          (fun i => Nat.Coprime i (2*p))) =
          (range (2*p)).filter (fun i => Nat.Coprime (2*p) i) := by
        apply Finset.filter_congr
        intro i _
        exact Nat.coprime_comm
      rw [h1, ← Nat.totient_eq_card_coprime, aux_totient hp h3]
    rw [hfilter, mul_comm]
  rw [hsum]
  obtain ⟨k, hk⟩ := aux_odd_prime hp h3
  have hpe:p=2*k+1 := hk
  rw [hpe]
  have h1:2*k+1-1=2*k := by omega
  rw [h1]
  have h2:2*k / 2=k := by omega
  rw [h2]
  have h3':(2*k) ^ 2 / 2=2*k ^ 2 := by
    rw [show (2*k) ^ 2=2*(2*k ^ 2) by ring]
    omega
  rw [h3']
  ring
theorem w68_d {p:ℕ} (hp:Odd p) :
    (p-1)*((p-1) / 2)=(p-1) ^ 2 / 2 := by
  obtain ⟨k, hk⟩ := hp
  have hpe:p=2*k+1 := hk
  rw [hpe]
  have h1:2*k+1-1=2*k := by omega
  rw [h1]
  have h2:2*k / 2=k := by omega
  rw [h2]
  have h3':(2*k) ^ 2 / 2=2*k ^ 2 := by
    rw [show (2*k) ^ 2=2*(2*k ^ 2) by ring]
    omega
  rw [h3']
  ring
theorem w68_ca {p:ℕ} (hp:Nat.Prime p) (h3:3 < p)
    {E:(ZMod 2)[X]} (hEdeg:E.natDegree < 2*p ^ 2)
    (hdiv:phi3 p ∣ genPoly p+E) :
    (p-1) ^ 2 / 2 ≤ E.support.card := by
  have hp0:0 < p := by omega
  have hSdeg:(genPoly p+E).natDegree < p ^ 2*2 := by
    have h := w68_al hp0 hEdeg
    have e:p ^ 2*2=2*p ^ 2 := by ring
    rwa [e]
  have hfold_dvd:phi3 p ∣ w68_r (p ^ 2) 2 (genPoly p+E) :=
    (w68_x (by positivity) hSdeg (aux_phi3_dvd p)).mp hdiv
  obtain ⟨Q, hQ⟩ := hfold_dvd
  have hconst:∀ j:ℕ, j < p → ∀ l:ℕ, l < p →
      (w68_r (p ^ 2) 2 (genPoly p+E)).coeff (j+l*p)=Q.coeff j := by
    intro j hj l hl
    by_cases hQ0:Q=0
    · rw [hQ, hQ0]
      simp
    · have hQdeg:Q.natDegree < p := by
        have hdeg:(w68_r (p ^ 2) 2 (genPoly p+E)).natDegree =
            (p-1)*p+Q.natDegree := by
          rw [hQ, natDegree_mul (aux_phi3_ne_zero hp0) hQ0,
            aux_phi3_natDegree hp0]
        have hlt := w68_ad (N := p ^ 2) (M := 2)
          (by positivity) (genPoly p+E)
        have hde:(p-1)*p+p=p ^ 2 := by
          have h1:(p-1)+1=p := Nat.sub_add_cancel hp0
          calc (p-1)*p+p=((p-1)+1)*p := by ring
            _=p*p := by rw [h1]
            _=p ^ 2 := by rw [pow_two]
        omega
      have hFoldEq:w68_r (p ^ 2) 2 (genPoly p+E) =
          ∑ j' ∈ range p, ∑ l' ∈ range p,
            monomial (j'+l'*p) (Q.coeff j') := by
        calc w68_r (p ^ 2) 2 (genPoly p+E)=phi3 p*Q := hQ
          _=phi3 p*(∑ j ∈ range p,
                monomial j (Q.coeff j)) :=
              congrArg (fun T => phi3 p*T) (aux_poly_eq_sum_monomial hQdeg)
          _=∑ j' ∈ range p, ∑ l' ∈ range p,
                monomial (j'+l'*p) (Q.coeff j') :=
              aux_phi_mul_sum _
      rw [hFoldEq]
      exact aux_coeff_double (fun j l => Q.coeff j) hj hl
  have hflip_le:((range (p ^ 2)).filter
      (fun a => (w68_r (p ^ 2) 2 E).coeff a ≠ 0)).card ≤
      E.support.card := by
    apply w68_y (by positivity)
    have e:p ^ 2*2=2*p ^ 2 := by ring
    rwa [e]
  have hterm:∀ j:ℕ, 1 ≤ j → j < p →
      (p-1) / 2 ≤ ((range p).filter
        (fun l => (w68_r (p ^ 2) 2 E).coeff (j+l*p) ≠ 0)).card := by
    intro j hj1 hj
    have hwtE:wtE p j=(p-1) / 2 := by
      have h8 := prove_claim_8 p hp h3 j hj
      rw [← h8.1.2]
      exact h8.2.2 hj1
    have hfilter_eq:(range p).filter
        (fun l => (w68_r (p ^ 2) 2 E).coeff (j+l*p) ≠ 0) =
        (range p).filter
          (fun l => (w68_r (p ^ 2) 2 (genPoly p)).coeff (j+l*p) ≠
            Q.coeff j) := by
      apply Finset.filter_congr
      intro l hl
      rw [mem_range] at hl
      have hlt:j+l*p < p ^ 2 := by
        calc j+l*p < p+l*p := by omega
          _=(l+1)*p := by ring
          _ ≤ p*p := Nat.mul_le_mul (by omega) (le_refl p)
          _=p ^ 2 := by ring
      have hadd := w68_t (N := p ^ 2) (M := 2) hlt
        (genPoly p) E
      rw [hconst j hj l hl] at hadd
      have hx := aux_zmod2_eq_zero_or_one
        ((w68_r (p ^ 2) 2 (genPoly p)).coeff (j+l*p))
      have hy := aux_zmod2_eq_zero_or_one
        ((w68_r (p ^ 2) 2 E).coeff (j+l*p))
      have hc := aux_zmod2_eq_zero_or_one (Q.coeff j)
      rcases hx with hx | hx <;> rcases hy with hy | hy <;>
        rcases hc with hc | hc <;> simp_all
    rw [hfilter_eq]
    rcases aux_zmod2_eq_zero_or_one (Q.coeff j) with hc | hc
    · have hcard:((range p).filter
          (fun l => (w68_r (p ^ 2) 2 (genPoly p)).coeff (j+l*p) ≠
            Q.coeff j)).card=wtE p j := by
        unfold wtE
        congr 1
        apply Finset.filter_congr
        intro l hl
        rw [mem_range] at hl
        rw [w68_ac hp0 hj hl, hc]
      rw [hcard, hwtE]
    · have hcard_ne:((range p).filter
          (fun l => (w68_r (p ^ 2) 2 (genPoly p)).coeff (j+l*p) ≠
            0)).card=wtE p j := by
        unfold wtE
        congr 1
        apply Finset.filter_congr
        intro l hl
        rw [mem_range] at hl
        rw [w68_ac hp0 hj hl]
      have hsplit := card_filter_add_card_filter_not
        (s := range p)
        (p := fun l => (w68_r (p ^ 2) 2 (genPoly p)).coeff (j+l*p) ≠ 0)
      rw [card_range, hcard_ne, hwtE] at hsplit
      have hfilter_eq2:(range p).filter
          (fun l => (w68_r (p ^ 2) 2 (genPoly p)).coeff (j+l*p) ≠
            Q.coeff j) =
          (range p).filter
            (fun l => ¬ (w68_r (p ^ 2) 2 (genPoly p)).coeff (j+l*p) ≠
              0) := by
        apply Finset.filter_congr
        intro l _
        rw [hc]
        have hx := aux_zmod2_eq_zero_or_one
          ((w68_r (p ^ 2) 2 (genPoly p)).coeff (j+l*p))
        rcases hx with hx | hx <;> simp [hx]
      rw [hfilter_eq2]
      omega
  have hcard_eq:((range (p ^ 2)).filter
      (fun a => (w68_r (p ^ 2) 2 E).coeff a ≠ 0)).card =
      ∑ j ∈ range p, ((range p).filter
        (fun l => (w68_r (p ^ 2) 2 E).coeff (j+l*p) ≠ 0)).card := by
    have e:p ^ 2=p*p := by ring
    rw [e, w68_e hp0]
  have hsum_ge:(p-1)*((p-1) / 2) ≤
      ∑ j ∈ range p, ((range p).filter
        (fun l => (w68_r (p ^ 2) 2 E).coeff (j+l*p) ≠ 0)).card := by
    have hsplit_sum:(∑ j ∈ range p, ((range p).filter
          (fun l => (w68_r (p ^ 2) 2 E).coeff (j+l*p) ≠ 0)).card) =
        (∑ j ∈ range (p-1), ((range p).filter
          (fun l => (w68_r (p ^ 2) 2 E).coeff (j+1+l*p) ≠ 0)).card) +
        ((range p).filter
          (fun l => (w68_r (p ^ 2) 2 E).coeff (0+l*p) ≠ 0)).card := by
      have h := sum_range_succ'
        (fun j => ((range p).filter
          (fun l => (w68_r (p ^ 2) 2 E).coeff (j+l*p) ≠ 0)).card)
        (p-1)
      rwa [show p-1+1=p by omega] at h
    rw [hsplit_sum]
    have hle:∑ j ∈ range (p-1), (p-1) / 2 ≤
        ∑ j ∈ range (p-1), ((range p).filter
          (fun l => (w68_r (p ^ 2) 2 E).coeff (j+1+l*p) ≠ 0)).card := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mem_range] at hj
      exact hterm (j+1) (by omega) (by omega)
    rw [Finset.sum_const, card_range, smul_eq_mul] at hle
    omega
  rw [← w68_d (aux_odd_prime hp h3)]
  exact le_trans hsum_ge (by rwa [hcard_eq] at hflip_le)
theorem w68_be {p:ℕ} (hp:Nat.Prime p) (h3:3 < p)
    {E:(ZMod 2)[X]} (hEdeg:E.natDegree < 2*p ^ 2)
    (hwt:E.support.card < (p-1) ^ 2 / 2) :
    ¬ phi3 p ∣ genPoly p+E :=
  fun hdiv => by
    have h := w68_ca hp h3 hEdeg hdiv
    omega
theorem w68_g (k:ℕ):((2*k:ℕ):ZMod 2)=0 :=
  (ZMod.natCast_eq_zero_iff _ _).mpr ⟨k, rfl⟩
theorem w68_h (k:ℕ) :
    ((2*k+1:ℕ):ZMod 2)=1 := by
  have h:2*k+1 ≡ 1 [MOD 2] := by
    unfold Nat.ModEq
    omega
  have h2 := (ZMod.natCast_eq_natCast_iff (2*k+1) 1 2).mpr h
  simpa using h2
theorem w68_ci {p:ℕ} (hp:Nat.Prime p) (h3:3 < p)
    (hmod:p ≡ 1 [MOD 4]) {i:ℕ} (hi:i < 2*p) :
    ((wtA p i:ℕ):ZMod 2)=0 := by
  rw [prove_claim_7 p hp h3 i hi]
  by_cases hcop:Nat.Coprime i (2*p)
  · rw [if_pos hcop]
    have hpe:p=4*(p / 4)+1 := by
      have h := hmod
      unfold Nat.ModEq at h
      omega
    have hdiv:(p-1) / 2=2*(p / 4) := by omega
    rw [hdiv]
    exact w68_g _
  · rw [if_neg hcop]
    simp
theorem w68_cj {p:ℕ} (hp:Nat.Prime p) (h3:3 < p)
    (hmod:p ≡ 3 [MOD 4]) {i:ℕ} (hi:i < 2*p) :
    ((wtA p i:ℕ):ZMod 2) =
      if Nat.Coprime i (2*p) then 1 else 0 := by
  rw [prove_claim_7 p hp h3 i hi]
  by_cases hcop:Nat.Coprime i (2*p)
  · rw [if_pos hcop, if_pos hcop]
    have hpe:p=4*(p / 4)+3 := by
      have h := hmod
      unfold Nat.ModEq at h
      omega
    have hdiv:(p-1) / 2=2*(p / 4)+1 := by omega
    rw [hdiv]
    exact w68_h _
  · rw [if_neg hcop, if_neg hcop]
    simp
theorem w68_bl {p:ℕ} :
    phi1 ^ 2*phi2 p ^ 2 =
      X ^ (2*p)-1 := by
  have h1:phi1 ^ 2*phi2 p ^ 2=(phi1*phi2 p) ^ 2 := by ring
  rw [h1, w68_bo, w68_cd]
theorem w68_bk {p:ℕ} (hp:0 < p)
    {S:(ZMod 2)[X]} (hSdeg:S.natDegree < 2*p ^ 2)
    (hfold:w68_r (2*p) p S=0) :
    phi1 ^ 2*phi2 p ^ 2 ∣ S := by
  have hdeg:S.natDegree < (2*p)*p := by
    have e:(2*p)*p=2*p ^ 2 := by ring
    rwa [e]
  apply (w68_x (by omega) hdeg ?_).mpr
  · rw [hfold]
    exact dvd_zero _
  · rw [w68_bl]
theorem w68_aa {p:ℕ} (hp:Nat.Prime p) (h3:3 < p)
    (hmod:p ≡ 1 [MOD 4]) :
    w68_r (2*p) p (genPoly p)=0 := by
  ext i
  by_cases hi:i < 2*p
  · rw [w68_z (by omega) hi, w68_ci hp h3 hmod hi]
    simp
  · rw [w68_v (by omega)]
    simp
theorem w68_bj {p:ℕ} (hp:Nat.Prime p) (h3:3 < p)
    (hmod:p ≡ 1 [MOD 4]) :
    phi1 ^ 2*phi2 p ^ 2 ∣ genPoly p :=
  w68_bk (by omega)
    (w68_an (by omega))
    (w68_aa hp h3 hmod)
theorem w68_br {p:ℕ} (hp:Nat.Prime p) (h3:3 < p) :
    phi1 ^ 2 ∣ genPoly p := by
  have hp0:0 < p := by omega
  have hfold:w68_r 2 (p ^ 2) (genPoly p)=0 := by
    ext i
    by_cases hi:i < 2
    · interval_cases i
      · rw [w68_u (by norm_num)]
        apply Finset.sum_eq_zero
        intro t ht
        rw [mem_range] at ht
        have hcoeff:(genPoly p).coeff (0+t*2) =
            (ebit p (0+t*2):ZMod 2) := by
          apply w68_am hp0
          have ht2:t < p ^ 2 := ht
          nlinarith [ht2, hp0]
        rw [hcoeff]
        by_cases he:ebit p (0+t*2)=0
        · rw [he]
          simp
        · have hodd := aux_ebit_ne_zero_odd hp he
          obtain ⟨k, hk⟩ := hodd
          omega
      · rw [w68_u (by norm_num)]
        have hsum:(∑ t ∈ range (p ^ 2),
            (genPoly p).coeff (1+t*2)) =
            (((range (p ^ 2)).filter
              (fun t => ebit p (1+2*t) ≠ 0)).card:ZMod 2) := by
          have hterm:∀ t ∈ range (p ^ 2),
              (genPoly p).coeff (1+t*2) =
                (ebit p (1+2*t):ZMod 2) := by
            intro t ht
            rw [mem_range] at ht
            have e:1+t*2=1+2*t := by ring
            rw [e]
            apply w68_am hp0
            nlinarith [ht, hp0]
          rw [Finset.sum_congr rfl hterm, w68_f]
        rw [hsum]
        have hcard:((range (p ^ 2)).filter
            (fun t => ebit p (1+2*t) ≠ 0)).card =
            (genPoly p).support.card := by
          rw [w68_ce (w68_an hp0)]
          have hrange:2*p ^ 2=2*p ^ 2 := rfl
          rw [w68_e (show 0 < 2 by norm_num)]
          rw [sum_range_succ, sum_range_succ]
          simp only [Finset.sum_range_zero, zero_add]
          have hzero_term:((range (p ^ 2)).filter
              (fun t => (genPoly p).coeff (t*2) ≠ 0)).card=0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro t ht
            rw [mem_range] at ht
            have hcoeff:(genPoly p).coeff (t*2) =
                (ebit p (t*2):ZMod 2) := by
              apply w68_am hp0
              nlinarith [ht, hp0]
            rw [hcoeff]
            by_cases he:ebit p (t*2)=0
            · rw [he]
              simp
            · have hodd := aux_ebit_ne_zero_odd hp he
              obtain ⟨k, hk⟩ := hodd
              omega
          have hone_term:((range (p ^ 2)).filter
              (fun t => (genPoly p).coeff (1+t*2) ≠ 0)).card =
              ((range (p ^ 2)).filter
                (fun t => ebit p (1+2*t) ≠ 0)).card := by
            congr 1
            apply Finset.filter_congr
            intro t ht
            rw [mem_range] at ht
            have e:1+t*2=1+2*t := by ring
            have hcoeff:(genPoly p).coeff (1+t*2) =
                (ebit p (1+2*t):ZMod 2) := by
              rw [e]
              apply w68_am hp0
              nlinarith [ht, hp0]
            rw [hcoeff]
            constructor
            · intro h hzero
              rw [hzero] at h
              simp at h
            · intro h hzero
              apply h
              rcases aux_ebit_eq_zero_or_one p (1+2*t) with h0 | h1
              · exact h0
              · rw [h1] at hzero
                simp at hzero
          rw [hzero_term, hone_term, zero_add]
        rw [hcard, w68_ao hp h3]
        obtain ⟨k, hk⟩ := aux_odd_prime hp h3
        have hpe:p=2*k+1 := hk
        have hval:(p-1) ^ 2 / 2=2*k ^ 2 := by
          rw [hpe]
          have h1:2*k+1-1=2*k := by omega
          rw [h1]
          rw [show (2*k) ^ 2=2*(2*k ^ 2) by ring]
          omega
        rw [hval]
        have e:2*k ^ 2=2*(k ^ 2) := rfl
        rw [e]
        exact w68_g _
    · rw [w68_v (by omega)]
      simp
  have hdeg:(genPoly p).natDegree < 2*p ^ 2 :=
    w68_an hp0
  apply (w68_x (show 0 < 2 by norm_num) hdeg ?_).mpr
  · rw [hfold]
    exact dvd_zero _
  · have h1:phi1 ^ 2 =
        X ^ 2-1 := by
      rw [w68_bn]
      have h := w68_cd 1
      simpa using h
    rw [h1]
theorem w68_bm {p:ℕ} (hp:Nat.Prime p) (h3:3 < p) :
    phi1 ∣ genPoly p :=
  dvd_trans (dvd_pow_self phi1 (show 2 ≠ 0 by norm_num))
    (w68_br hp h3)
theorem w68_ck {p:ℕ} (hp:Nat.Prime p) (h3:3 < p)
    (hmod:p ≡ 3 [MOD 4]) {j:ℕ} (hj:j < p) :
    ((wtB p j:ℕ):ZMod 2)=if j=0 then 0 else 1 := by
  have h8 := prove_claim_8 p hp h3 j hj
  by_cases hj0:j=0
  · rw [if_pos hj0, h8.2.1 hj0]
    simp
  · rw [if_neg hj0, h8.2.2 (by omega)]
    have hpe:p=4*(p / 4)+3 := by
      have h := hmod
      unfold Nat.ModEq at h
      omega
    have hdiv:(p-1) / 2=2*(p / 4)+1 := by omega
    rw [hdiv]
    exact w68_h _
theorem w68_bt {p:ℕ} (hp:0 < p)
    {S:(ZMod 2)[X]} (hSdeg:S.natDegree < 2*p ^ 2)
    (hdiv:phi2 p ∣ S) :
    ∃ c:ZMod 2, ∀ j:ℕ, j < p →
      (w68_r p (2*p) S).coeff j=c := by
  have hdeg:S.natDegree < p*(2*p) := by
    have e:p*(2*p)=2*p ^ 2 := by ring
    rwa [e]
  have hdvdX:phi2 p ∣ X ^ p-1 := by
    rw [← w68_bo p]
    exact dvd_mul_left _ _
  have hfold_dvd:phi2 p ∣ w68_r p (2*p) S :=
    (w68_x hp hdeg hdvdX).mp hdiv
  obtain ⟨Q, hQ⟩ := hfold_dvd
  refine ⟨Q.coeff 0, ?_⟩
  intro j hj
  by_cases hQ0:Q=0
  · rw [hQ, hQ0]
    simp
  · have hQdeg:Q.natDegree < 1 := by
      have hdeg2:(w68_r p (2*p) S).natDegree =
          (p-1)+Q.natDegree := by
        rw [hQ, natDegree_mul (w68_bw hp) hQ0,
          w68_bv hp]
      have hlt := w68_ad (N := p) (M := 2*p) hp S
      omega
    have hQC:Q=C (Q.coeff 0) := by
      have h := aux_poly_eq_sum_monomial hQdeg
      rw [h]
      simp
    conv_lhs => rw [hQ, hQC]
    rw [coeff_mul_C, w68_i hj, one_mul]
theorem w68_bd {p:ℕ} (hp:Nat.Prime p)
    (h3:3 < p) (hmod:p ≡ 3 [MOD 4])
    {E:(ZMod 2)[X]} (hEdeg:E.natDegree < 2*p ^ 2)
    (hwt:E.support.card < p-1)
    (hphi1:phi1 ∣ genPoly p+E) :
    ¬ phi2 p ∣ genPoly p+E := by
  intro hphi2
  have hp0:0 < p := by omega
  obtain ⟨c, hc⟩ := w68_bt hp0
    (w68_al hp0 hEdeg) hphi2
  have hfoldE:∀ j:ℕ, j < p →
      (w68_r p (2*p) E).coeff j =
        if j=0 then c else c+1 := by
    intro j hj
    have hadd := w68_t (N := p) (M := 2*p) hj
      (genPoly p) E
    rw [hc j hj, w68_ab hp0 hj,
      w68_ck hp h3 hmod hj] at hadd
    have hy := aux_zmod2_eq_zero_or_one
      ((w68_r p (2*p) E).coeff j)
    have hc01 := aux_zmod2_eq_zero_or_one c
    by_cases hj0:j=0
    · rw [if_pos hj0] at hadd
      rw [if_pos hj0]
      rcases hy with hy | hy <;> rcases hc01 with hc01 | hc01 <;>
        simp_all <;> decide
    · rw [if_neg hj0] at hadd
      rw [if_neg hj0]
      rcases hy with hy | hy <;> rcases hc01 with hc01 | hc01 <;>
        simp_all <;> decide
  rcases aux_zmod2_eq_zero_or_one c with hc0 | hc1
  · have hflip:((range p).filter
        (fun j => (w68_r p (2*p) E).coeff j ≠ 0)).card ≤
        E.support.card := by
      apply w68_y hp0
      have e:p*(2*p)=2*p ^ 2 := by ring
      rwa [e]
    have hsubset:(range p).filter (fun j => 1 ≤ j) ⊆
        (range p).filter
          (fun j => (w68_r p (2*p) E).coeff j ≠ 0) := by
      intro j hj
      rw [mem_filter, mem_range] at hj
      rw [mem_filter, mem_range]
      refine ⟨hj.1, ?_⟩
      rw [hfoldE j hj.1, if_neg (by omega), hc0]
      simp
    have hcard_filter:((range p).filter (fun j => 1 ≤ j)).card =
        p-1 := by
      have hset:(range p).filter (fun j => 1 ≤ j) =
          Finset.Ico 1 p := by
        ext j
        simp only [mem_filter, mem_range, Finset.mem_Ico]
        omega
      rw [hset, Nat.card_Ico]
    have hle := Finset.card_le_card hsubset
    rw [hcard_filter] at hle
    omega
  · have hfoldE_eq_one:w68_r p (2*p) E=1 := by
      ext j
      by_cases hj:j < p
      · rw [hfoldE j hj]
        by_cases hj0:j=0
        · rw [if_pos hj0, hc1, hj0]
          simp
        · rw [if_neg hj0, hc1]
          have h11:(1:ZMod 2)+1=0 := by decide
          rw [h11, coeff_one, if_neg (show ¬ j=0 by omega)]
      · rw [w68_v (by omega), coeff_one,
          if_neg (show ¬ j=0 by omega)]
    have hnot_phi1_E:¬ phi1 ∣ E := by
      have hdeg:E.natDegree < p*(2*p) := by
        have e:p*(2*p)=2*p ^ 2 := by ring
        rwa [e]
      have hdvdX:phi1 ∣ X ^ p-1 := by
        rw [← w68_bo p]
        exact dvd_mul_right _ _
      intro h
      have hfold_dvd:phi1 ∣ w68_r p (2*p) E :=
        (w68_x hp0 hdeg hdvdX).mp h
      rw [hfoldE_eq_one] at hfold_dvd
      exact w68_ap.not_isUnit (isUnit_of_dvd_one hfold_dvd)
    apply hnot_phi1_E
    have hsub:phi1 ∣ (genPoly p+E)-genPoly p :=
      dvd_sub hphi1 (w68_bm hp h3)
    rwa [add_sub_cancel_left] at hsub
theorem w68_s {p i:ℕ} (hp:0 < p) (hi:i < 2*p) :
    (w68_r (2*p) p (X ^ p)).coeff i =
      if i=p then 1 else 0 := by
  rw [w68_u hi]
  by_cases hip:i=p
  · rw [if_pos hip]
    refine (Finset.sum_eq_single 0 ?_ ?_).trans ?_
    · intro t ht ht0
      rw [mem_range] at ht
      rw [coeff_X_pow]
      rw [if_neg]
      intro hexp
      have ht1:1 ≤ t := by omega
      nlinarith [ht1, hp, hexp]
    · intro hnot
      rw [mem_range] at hnot
      omega
    · rw [coeff_X_pow]
      simp [hip]
  · rw [if_neg hip]
    apply Finset.sum_eq_zero
    intro t ht
    rw [mem_range] at ht
    rw [coeff_X_pow, if_neg]
    intro hexp
    by_cases ht0:t=0
    · subst ht0
      simp at hexp
      exact hip hexp
    · have ht1:1 ≤ t := by omega
      nlinarith [ht1, hp, hexp, hi]
theorem w68_bx {p m:ℕ} :
    ((phi2 p) ^ 2).coeff m =
      if ∃ t:ℕ, t < p ∧ m=2*t then 1 else 0 := by
  have hrep:(phi2 p) ^ 2 =
      ∑ t ∈ range p, monomial (2*t) (1:ZMod 2) := by
    unfold phi2
    rw [sum_pow_char]
    apply Finset.sum_congr rfl
    intro t _
    rw [monomial_pow]
    simp only [one_pow]
    congr 1
    ring
  rw [hrep, aux_coeff_finset_sum]
  by_cases hex:∃ t:ℕ, t < p ∧ m=2*t
  · rw [if_pos hex]
    obtain ⟨t, ht, rfl⟩ := hex
    refine (Finset.sum_eq_single t ?_ ?_).trans ?_
    · intro s hs hne
      rw [mem_range] at hs
      simp only [coeff_monomial, Finsupp.single_apply]
      rw [if_neg]
      intro hexp
      apply hne
      omega
    · intro hnot
      rw [mem_range] at hnot
      omega
    · simp
  · rw [if_neg hex]
    apply Finset.sum_eq_zero
    intro t ht
    rw [mem_range] at ht
    simp only [coeff_monomial, Finsupp.single_apply]
    rw [if_neg]
    intro hexp
    exact hex ⟨t, ht, hexp.symm⟩
theorem w68_by {p:ℕ} (hp:Nat.Prime p)
    (h3:3 < p) (hmod:p ≡ 3 [MOD 4]) :
    phi2 p ^ 2 ∣ genPoly p+X ^ p := by
  have hp0:0 < p := by omega
  have hSdeg:(genPoly p +
      X ^ p).natDegree < 2*p ^ 2 := by
    apply w68_al hp0
    rw [natDegree_X_pow]
    nlinarith [hp0, h3]
  have hfold:w68_r (2*p) p
      (genPoly p+X ^ p) =
      X*phi2 p ^ 2 := by
    ext i
    by_cases hi:i < 2*p
    · have hadd := w68_t (N := 2*p) (M := p) hi
        (genPoly p) (X ^ p)
      rw [hadd, w68_z hp0 hi, w68_cj hp h3 hmod hi,
        w68_s hp0 hi]
      have hodd_iff:Odd i ↔ Nat.Coprime i (2*p) ∨ i=p := by
        constructor
        · intro hodd
          by_cases hip:i=p
          · exact Or.inr hip
          · left
            have hndvd:¬ p ∣ i := by
              intro hd
              obtain ⟨c, hc⟩ := hd
              have hc_lt:c < 2 := by
                by_contra hge
                push_neg at hge
                nlinarith [hge, hp0, hi, hc]
              interval_cases c
              · have hi0:i=0 := by rw [hc]; simp
                rw [hi0] at hodd
                obtain ⟨k, hk⟩ := hodd
                omega
              · have hip2:i=p := by rw [hc]; simp
                exact hip hip2
            exact (aux_coprime_two_mul_iff_odd hp hndvd).mpr hodd
        · intro h
          rcases h with hcop | hip
          · have hndvd:¬ p ∣ i := by
              intro hd
              have h1:p ∣ Nat.gcd i (2*p) :=
                Nat.dvd_gcd hd (dvd_mul_left p 2)
              rw [hcop] at h1
              have := Nat.le_of_dvd (by norm_num) h1
              omega
            exact (aux_coprime_two_mul_iff_odd hp hndvd).mp hcop
          · rw [hip]
            exact aux_odd_prime hp h3
      by_cases hodd:Odd i
      · have hRHS:(X*phi2 p ^ 2).coeff i=1 := by
          obtain ⟨k, hk⟩ := hodd
          have hi_eq:i=2*k+1 := hk
          rw [hi_eq]
          rw [coeff_X_mul]
          rw [w68_bx, if_pos ⟨k, by omega, rfl⟩]
        rw [hRHS]
        rcases hodd_iff.mp hodd with hcop | hip
        · rw [if_pos hcop, if_neg (by
            intro hip
            rw [hip] at hcop
            have h1:p ∣ Nat.gcd p (2*p) :=
              Nat.dvd_gcd dvd_rfl (dvd_mul_left p 2)
            rw [hcop] at h1
            have := Nat.le_of_dvd (by norm_num) h1
            omega)]
          decide
        · rw [if_pos hip]
          have hncop:¬ Nat.Coprime i (2*p) := by
            rw [hip]
            intro hcop
            have h1:p ∣ Nat.gcd p (2*p) :=
              Nat.dvd_gcd dvd_rfl (dvd_mul_left p 2)
            rw [hcop] at h1
            have := Nat.le_of_dvd (by norm_num) h1
            omega
          rw [if_neg hncop]
          simp
      · have hRHS:(X*phi2 p ^ 2).coeff i=0 := by
          rcases Nat.even_or_odd i with hev | hodd2
          · obtain ⟨k, hk⟩ := hev
            have hi_eq:i=k+k := hk
            by_cases hk0:k=0
            · rw [hi_eq, hk0]
              simp
            · have hi_eq2:i=(2*k-1)+1 := by omega
              rw [hi_eq2, coeff_X_mul, w68_bx,
                if_neg]
              rintro ⟨t, ht, hte⟩
              omega
          · exact absurd hodd2 hodd
        rw [hRHS]
        have hncop:¬ Nat.Coprime i (2*p) := by
          intro hcop
          exact hodd (hodd_iff.mpr (Or.inl hcop))
        have hne_p:i ≠ p := by
          intro hip
          exact hodd (hodd_iff.mpr (Or.inr hip))
        rw [if_neg hncop, if_neg hne_p]
        simp
    · rw [w68_v (by omega)]
      have hRHS:(X*phi2 p ^ 2).coeff i=0 := by
        apply coeff_eq_zero_of_natDegree_lt
        calc (X*phi2 p ^ 2).natDegree
            ≤ 1+2*(p-1) := by
              refine le_trans natDegree_mul_le ?_
              rw [natDegree_X, natDegree_pow,
                w68_bv hp0]
          _ < i := by omega
      rw [hRHS]
  have hdeg:(genPoly p +
      X ^ p).natDegree < (2*p)*p := by
    have e:(2*p)*p=2*p ^ 2 := by ring
    rwa [e]
  apply (w68_x (by omega) hdeg ?_).mpr
  · rw [hfold]
    exact dvd_mul_left _ _
  · have hdvd:phi2 p ∣ X ^ p-1 := by
      rw [← w68_bo p]
      exact dvd_mul_left _ _
    have hsq:phi2 p ^ 2 ∣
        (X ^ p-1) ^ 2 :=
      pow_dvd_pow_of_dvd hdvd 2
    rwa [w68_cd] at hsq
theorem w68_bc {p:ℕ} (hp:Nat.Prime p)
    (h3:3 < p) :
    ¬ phi1 ∣ genPoly p+X ^ p := by
  intro h
  have hsub:phi1 ∣ (genPoly p +
      X ^ p)-genPoly p :=
    dvd_sub h (w68_bm hp h3)
  rw [add_sub_cancel_left] at hsub
  have hphi1:phi1=X-C (1:ZMod 2) := by
    simp [phi1]
  rw [hphi1, dvd_iff_isRoot] at hsub
  unfold IsRoot at hsub
  simp at hsub
noncomputable def w68_j (p:ℕ):(ZMod 2)[X] :=
  ∑ i ∈ (range (2*p)).filter (fun i => Nat.Coprime i (2*p)),
    monomial i 1
theorem w68_k {p n:ℕ} :
    (w68_j p).coeff n =
      if n < 2*p ∧ Nat.Coprime n (2*p) then 1 else 0 := by
  unfold w68_j
  rw [aux_coeff_finset_sum]
  by_cases hn:n < 2*p ∧ Nat.Coprime n (2*p)
  · rw [if_pos hn]
    refine (Finset.sum_eq_single n ?_ ?_).trans ?_
    · intro i hi hne
      rw [mem_filter, mem_range] at hi
      simp only [coeff_monomial, Finsupp.single_apply]
      rw [if_neg]
      exact fun hexp => hne hexp
    · intro hnot
      rw [mem_filter, mem_range] at hnot
      exact (hnot hn).elim
    · simp
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro i hi
    rw [mem_filter, mem_range] at hi
    simp only [coeff_monomial, Finsupp.single_apply]
    rw [if_neg]
    intro hexp
    exact hn ⟨hexp ▸ hi.1, hexp ▸ hi.2⟩
theorem w68_m {p:ℕ} (hp:Nat.Prime p)
    (h3:3 < p) :
    (w68_j p).support.card=p-1 := by
  have hsupport:(w68_j p).support =
      (range (2*p)).filter (fun i => Nat.Coprime i (2*p)) := by
    ext n
    rw [mem_support_iff, w68_k]
    by_cases hn:n < 2*p ∧ Nat.Coprime n (2*p)
    · rw [if_pos hn]
      exact iff_of_true one_ne_zero
        (mem_filter.mpr ⟨mem_range.mpr hn.1, hn.2⟩)
    · rw [if_neg hn]
      refine iff_of_false (by simp) ?_
      intro hmem
      rw [mem_filter, mem_range] at hmem
      exact hn hmem
  rw [hsupport]
  have h1:(range (2*p)).filter (fun i => Nat.Coprime i (2*p)) =
      (range (2*p)).filter (fun i => Nat.Coprime (2*p) i) := by
    apply Finset.filter_congr
    intro i _
    exact Nat.coprime_comm
  rw [h1, ← Nat.totient_eq_card_coprime, aux_totient hp h3]
theorem w68_l {p:ℕ} (hp:0 < p) :
    (w68_j p).natDegree < 2*p ^ 2 := by
  have hle:(w68_j p).natDegree ≤ 2*p-1 := by
    unfold w68_j
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro i hi
    rw [mem_filter, mem_range] at hi
    exact le_trans (natDegree_monomial_le _) (by omega)
  have hpp:p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
  omega
theorem w68_w {p i:ℕ} (hp:0 < p) (hi:i < 2*p) :
    (w68_r (2*p) p (w68_j p)).coeff i =
      if Nat.Coprime i (2*p) then 1 else 0 := by
  rw [w68_u hi]
  refine (Finset.sum_eq_single 0 ?_ ?_).trans ?_
  · intro t ht ht0
    rw [mem_range] at ht
    rw [w68_k, if_neg]
    push_neg
    intro hlt
    have ht1:1 ≤ t := by omega
    nlinarith [ht1, hp, hlt]
  · intro hnot
    rw [mem_range] at hnot
    omega
  · simp only [zero_mul, add_zero]
    rw [w68_k]
    by_cases hcop:Nat.Coprime i (2*p)
    · simp [hcop, hi]
    · simp [hcop]
theorem w68_bi {p:ℕ} (hp:Nat.Prime p)
    (h3:3 < p) (hmod:p ≡ 3 [MOD 4]) :
    phi1 ^ 2*phi2 p ^ 2 ∣ genPoly p+w68_j p := by
  have hp0:0 < p := by omega
  apply w68_bk hp0
    (w68_al hp0 (w68_l hp0))
  ext i
  by_cases hi:i < 2*p
  · have hadd := w68_t (N := 2*p) (M := p) hi
      (genPoly p) (w68_j p)
    rw [hadd, w68_z hp0 hi, w68_cj hp h3 hmod hi,
      w68_w hp0 hi]
    by_cases hcop:Nat.Coprime i (2*p)
    · rw [if_pos hcop]
      simp only [coeff_zero]
      decide
    · rw [if_neg hcop]
      simp
  · rw [w68_v (by omega)]
    simp
theorem w68_cf {p:ℕ} (h3:3 < p) :
    0 < (p-1) ^ 2 / 2 := by
  have hq:3 ≤ p-1 := by omega
  have h:9 ≤ (p-1) ^ 2 := by
    rw [pow_two]
    calc 9=3*3 := by norm_num
      _ ≤ (p-1)*(p-1) := Nat.mul_le_mul hq hq
  omega
theorem w68_bg {p:ℕ} (h3:3 < p) :
    p-1 < (p-1) ^ 2 / 2 := by
  have hq:3 ≤ p-1 := by omega
  have h:3*(p-1) ≤ (p-1) ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right (p-1) hq
  have hdiv := Nat.div_add_mod ((p-1) ^ 2) 2
  have hmod2 := Nat.mod_lt ((p-1) ^ 2) (show 0 < 2 by norm_num)
  omega
theorem w68_az {p:ℕ} (hp:Nat.Prime p) (h3:3 < p)
    (hmod:p ≡ 1 [MOD 4])
    (hprim:∀ d:ℕ, 2 ^ d ≡ 1 [MOD p ^ 2] → p*(p-1) ∣ d) :
    linComp p (genPoly p)=2*(p ^ 2-p) := by
  have hp0:0 < p := by omega
  have hnot3:¬ phi3 p ∣ genPoly p := by
    have h := w68_be hp h3 (E := 0)
      (by simp only [natDegree_zero]; have hpp:0 < p ^ 2 := pow_pos hp0 2; omega) (by
        simp [w68_cf h3])
    simpa using h
  have hdeg_eq:(w68_gcd
      (X ^ (2*p ^ 2)-1)
      (genPoly p)).natDegree=2*p := by
    have h := w68_ae hp0
      (D := phi1 ^ 2*phi2 p ^ 2) ?_ (w68_bj hp h3 hmod)
      ?_
    · rwa [w68_o hp0] at h
    · rw [w68_q p]
      exact dvd_mul_right _ _
    · rw [w68_o hp0]
      exact w68_ah hp h3 hprim hnot3
  apply w68_au hdeg_eq
  have hpp:p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
  omega
theorem w68_ba {p:ℕ} (hp:Nat.Prime p) (h3:3 < p)
    (hmod:p ≡ 3 [MOD 4])
    (hprim:∀ d:ℕ, 2 ^ d ≡ 1 [MOD p ^ 2] → p*(p-1) ∣ d) :
    linComp p (genPoly p)=2*(p ^ 2-1) := by
  have hp0:0 < p := by omega
  have hnot3:¬ phi3 p ∣ genPoly p := by
    have h := w68_be hp h3 (E := 0)
      (by simp only [natDegree_zero]; have hpp:0 < p ^ 2 := pow_pos hp0 2; omega) (by
        simp [w68_cf h3])
    simpa using h
  have hnot2:¬ phi2 p ∣ genPoly p := by
    have h := w68_bd hp h3 hmod (E := 0)
      (by simp only [natDegree_zero]; have hpp:0 < p ^ 2 := pow_pos hp0 2; omega) (by simp only [support_zero, Finset.card_empty]; omega) (by
        simpa using w68_bm hp h3)
    simpa using h
  have hdeg_eq:(w68_gcd
      (X ^ (2*p ^ 2)-1)
      (genPoly p)).natDegree=2 := by
    have h := w68_ae hp0 (D := phi1 ^ 2) ?_
      (w68_br hp h3) ?_
    · have hdeg:(phi1 ^ 2).natDegree=2 := by
        rw [natDegree_pow, w68_bp]
      rwa [hdeg] at h
    · rw [w68_q p]
      exact ⟨phi2 p ^ 2*phi3 p ^ 2, by ring⟩
    · have hdeg:(phi1 ^ 2).natDegree=2 := by
        rw [natDegree_pow, w68_bp]
      rw [hdeg]
      exact w68_ag hp h3 hprim hnot2 hnot3
  apply w68_au hdeg_eq
  have hpp:1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp0
  omega
theorem w68_c {p:ℕ} :
    ((X:(ZMod 2)[X]) ^ p).support.card=1 := by
  rw [X_pow_eq_monomial,
    support_monomial p one_ne_zero]
  simp
theorem w68_a {p:ℕ} (h3:3 < p) :
    ((X:(ZMod 2)[X]) ^ p).natDegree < 2*p ^ 2 := by
  rw [natDegree_X_pow]
  nlinarith [h3]
theorem w68_aw {p:ℕ} (hp:Nat.Prime p) (h3:3 < p)
    (hmod:p ≡ 3 [MOD 4])
    (hprim:∀ d:ℕ, 2 ^ d ≡ 1 [MOD p ^ 2] → p*(p-1) ∣ d) :
    linComp p (genPoly p+X ^ p) =
      2*(p ^ 2-p+1) := by
  have hp0:0 < p := by omega
  have hnot3:¬ phi3 p ∣
      genPoly p+X ^ p :=
    w68_be hp h3 (w68_a h3) (by
      rw [w68_c]
      have h := w68_cf h3
      have h2 := w68_bg h3
      omega)
  have hnot1:¬ phi1 ∣
      genPoly p+X ^ p :=
    w68_bc hp h3
  have hdeg_eq:(w68_gcd
      (X ^ (2*p ^ 2)-1)
      (genPoly p+X ^ p)).natDegree =
      2*(p-1) := by
    have h := w68_ae hp0 (D := phi2 p ^ 2) ?_
      (w68_by hp h3 hmod) ?_
    · have hdeg:(phi2 p ^ 2).natDegree=2*(p-1) := by
        rw [natDegree_pow, w68_bv hp0]
      rwa [hdeg] at h
    · rw [w68_q p]
      exact ⟨phi1 ^ 2*phi3 p ^ 2, by ring⟩
    · have hdeg:(phi2 p ^ 2).natDegree=2*(p-1) := by
        rw [natDegree_pow, w68_bv hp0]
      rw [hdeg]
      exact w68_af hp h3 hprim hnot1 hnot3
  apply w68_au hdeg_eq
  have hpp:p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
  omega
theorem w68_ax {p:ℕ} (hp:Nat.Prime p)
    (h3:3 < p) (hmod:p ≡ 3 [MOD 4])
    (hprim:∀ d:ℕ, 2 ^ d ≡ 1 [MOD p ^ 2] → p*(p-1) ∣ d) :
    linComp p (genPoly p+w68_j p)=2*(p ^ 2-p) := by
  have hp0:0 < p := by omega
  have hnot3:¬ phi3 p ∣ genPoly p+w68_j p :=
    w68_be hp h3 (w68_l hp0) (by
      rw [w68_m hp h3]
      exact w68_bg h3)
  have hdeg_eq:(w68_gcd
      (X ^ (2*p ^ 2)-1)
      (genPoly p+w68_j p)).natDegree=2*p := by
    have h := w68_ae hp0 (D := phi1 ^ 2*phi2 p ^ 2) ?_
      (w68_bi hp h3 hmod) ?_
    · rwa [w68_o hp0] at h
    · rw [w68_q p]
      exact dvd_mul_right _ _
    · rw [w68_o hp0]
      exact w68_ah hp h3 hprim hnot3
  apply w68_au hdeg_eq
  have hpp:p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
  omega
theorem w68_ay {p:ℕ} (hp:0 < p) :
    linComp p (genPoly p+genPoly p)=0 := by
  have hsum:genPoly p+genPoly p=0 := by
    have h:genPoly p+genPoly p=2*genPoly p := by ring
    rw [h, w68_cg, zero_mul]
  rw [hsum]
  have hdeg_eq:(w68_gcd
      (X ^ (2*p ^ 2)-1)
      (0:(ZMod 2)[X])).natDegree=2*p ^ 2 := by
    have hDdeg:((X:(ZMod 2)[X]) ^ (2*p ^ 2)-1).natDegree =
        2*p ^ 2 := by
      apply le_antisymm
      · refine le_trans (natDegree_sub_le _ _) ?_
        rw [natDegree_X_pow]
        simp [hp]
      · apply le_natDegree_of_ne_zero
        have hn:0 < 2*p ^ 2 := by positivity
        simp only [coeff_sub, coeff_X_pow,
          coeff_one, if_true,
          if_neg (show ¬ 2*p ^ 2=0 by omega), sub_zero]
        exact one_ne_zero
    have h := w68_ae hp
      (D := X ^ (2*p ^ 2)-1)
      dvd_rfl (dvd_zero _) ?_
    · rwa [hDdeg] at h
    · exact natDegree_le_of_dvd
        (EuclideanDomain.gcd_dvd_left
          (X ^ (2*p ^ 2)-1) 0)
        (w68_b (show 0 < 2*p ^ 2 by positivity))
  apply w68_au hdeg_eq
  omega
theorem prove_claim_9:Audit.A2548.claim_9 := by
  intro p hp h3 hmod hprim k
  have hp0:0 < p := by omega
  constructor
  · intro hk
    apply w68_as
    · refine ⟨0, by simp only [natDegree_zero]; have hpp:0 < p ^ 2 := pow_pos hp0 2; omega, by simp [hk], ?_⟩
      simpa using w68_az hp h3 hmod hprim
    · intro E hEdeg hEcard
      have hnot3:¬ phi3 p ∣ genPoly p+E :=
        w68_be hp h3 hEdeg (by omega)
      apply w68_av
        (w68_ah hp h3 hprim hnot3)
      have hpp:p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
      omega
  · intro hk
    apply w68_as
    · refine ⟨genPoly p, w68_an hp0, ?_,
        w68_ay hp0⟩
      rw [w68_ao hp h3]
      exact hk
    · intro E _ _
      exact Nat.zero_le _
theorem prove_claim_10:Audit.A2548.claim_10 := by
  intro p hp h3 hmod hprim k
  have hp0:0 < p := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hk
    apply w68_as
    · refine ⟨0, by simp only [natDegree_zero]; have hpp:0 < p ^ 2 := pow_pos hp0 2; omega, by simp [hk], ?_⟩
      simpa using w68_ba hp h3 hmod hprim
    · intro E hEdeg hEcard
      have hE0:E=0 := by
        have hcard:E.support.card=0 := by omega
        rw [Finset.card_eq_zero] at hcard
        exact support_eq_empty.mp hcard
      rw [hE0, add_zero, w68_ba hp h3 hmod hprim]
  · intro hk1 hk2
    apply w68_as
    · refine ⟨X ^ p,
        w68_a h3, ?_,
        w68_aw hp h3 hmod hprim⟩
      rw [w68_c]
      exact hk1
    · intro E hEdeg hEcard
      have hnot3:¬ phi3 p ∣ genPoly p+E :=
        w68_be hp h3 hEdeg (by
          have h := w68_bg h3
          omega)
      have hdeg_le:(w68_gcd
          (X ^ (2*p ^ 2)-1)
          (genPoly p+E)).natDegree ≤ 2*(p-1) := by
        by_cases hphi1:phi1 ∣ genPoly p+E
        · have hnot2:¬ phi2 p ∣ genPoly p+E :=
            w68_bd hp h3 hmod hEdeg
              (by omega) hphi1
          have h := w68_ag hp h3 hprim
            hnot2 hnot3
          omega
        · exact w68_af hp h3 hprim hphi1 hnot3
      apply w68_av hdeg_le
      have hpp:p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
      omega
  · intro hk1 hk2
    apply w68_as
    · refine ⟨w68_j p, w68_l hp0, ?_,
        w68_ax hp h3 hmod hprim⟩
      rw [w68_m hp h3]
      exact hk1
    · intro E hEdeg hEcard
      have hnot3:¬ phi3 p ∣ genPoly p+E :=
        w68_be hp h3 hEdeg (by omega)
      apply w68_av
        (w68_ah hp h3 hprim hnot3)
      have hpp:p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
      omega
  · intro hk
    apply w68_as
    · refine ⟨genPoly p, w68_an hp0, ?_,
        w68_ay hp0⟩
      rw [w68_ao hp h3]
      exact hk
    · intro E _ _
      exact Nat.zero_le _

end Sub.S8611
