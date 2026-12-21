import Mathlib
import Audit.A2504
import Audit.A2504s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2504s15

private theorem polyRecip_eq_reciprocalPoly (f : Polynomial (ZMod 4)) :
    Audit.A2504.polyRecip f = Audit.A2504s15.reciprocalPoly f := by
  unfold Audit.A2504.polyRecip Audit.A2504s15.reciprocalPoly
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.mem_range] at hi
  have h1 : f.natDegree + 1 - 1 - i = f.natDegree - i := by omega
  have h2 : f.natDegree - (f.natDegree - i) = i := by omega
  rw [h1, h2]

private theorem phiMap_eq_phi (r s : ℕ) (c1 c2 : Polynomial (ZMod 4) × Polynomial (ZMod 4)) :
    Audit.A2504.phiMap r s c1 c2 = Audit.A2504s15.phi r s c1 c2 := by
  unfold Audit.A2504.phiMap Audit.A2504s15.phi
  rw [polyRecip_eq_reciprocalPoly c2.1, polyRecip_eq_reciprocalPoly c2.2]
  rfl

private theorem thetaPoly_comp (m : ℕ) (p : Polynomial (ZMod 4)) :
    (Audit.A2504.thetaPoly m).comp p = ∑ i ∈ Finset.range m, p ^ i := by
  induction m with
  | zero => simp [Audit.A2504.thetaPoly]
  | succ m ih =>
    unfold Audit.A2504.thetaPoly at ih ⊢
    change (∑ i ∈ Finset.range (m + 1), Polynomial.X ^ i).eval₂ Polynomial.C p = _
    change (∑ i ∈ Finset.range m, Polynomial.X ^ i).eval₂ Polynomial.C p = _ at ih
    rw [Finset.sum_range_succ, Polynomial.eval₂_add, ih, Finset.sum_range_succ,
      Polynomial.eval₂_pow, Polynomial.eval₂_X]

private theorem thetaPoly_one_comp (p : Polynomial (ZMod 4)) :
    (Audit.A2504.thetaPoly 1).comp p = 1 := by
  simp [Audit.A2504.thetaPoly]

private theorem mul_sum_pow_eq (x : Polynomial (ZMod 4)) (m : ℕ) :
    (x - 1) * (∑ i ∈ Finset.range m, x ^ i) = x ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private theorem X_pow_sub_one_mul_theta {d k : ℕ} (hdk : d ∣ k) :
    (Polynomial.X ^ d - 1 : Polynomial (ZMod 4)) *
      (Audit.A2504.thetaPoly (k / d)).comp (Polynomial.X ^ d) =
    Polynomial.X ^ k - 1 := by
  rw [thetaPoly_comp, mul_sum_pow_eq, ← pow_mul, Nat.mul_div_cancel' hdk]

private theorem X_pow_sub_one_monic {d : ℕ} (hd : 0 < d) :
    (Polynomial.X ^ d - 1 : Polynomial (ZMod 4)).Monic := by
  simpa only [map_one] using Polynomial.monic_X_pow_sub_C (1 : ZMod 4) (Nat.ne_of_gt hd)

private theorem X_pow_sub_one_natDegree {d : ℕ} (hd : 0 < d) :
    (Polynomial.X ^ d - 1 : Polynomial (ZMod 4)).natDegree = d := by
  haveI : Fact (1 < 4) := ⟨by omega⟩
  have h1 : (Polynomial.C (1 : ZMod 4) : Polynomial (ZMod 4)).natDegree <
      ((Polynomial.X : Polynomial (ZMod 4)) ^ d).natDegree := by
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
    exact hd
  have hsub : (Polynomial.X ^ d - 1 : Polynomial (ZMod 4)) =
      Polynomial.X ^ d - Polynomial.C 1 := by rw [map_one]
  rw [hsub, Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]

private theorem natDegree_modByMonic_X_pow_sub_one_lt {d : ℕ} (hd : 0 < d)
    (p : Polynomial (ZMod 4)) :
    (p %ₘ (Polynomial.X ^ d - 1)).natDegree < d := by
  haveI : Fact (1 < 4) := ⟨by omega⟩
  by_cases hp : p %ₘ (Polynomial.X ^ d - 1) = 0
  · rw [hp, Polynomial.natDegree_zero]
    exact hd
  · have hdeg := Polynomial.degree_modByMonic_lt p (X_pow_sub_one_monic hd)
    rw [Polynomial.degree_eq_natDegree hp,
      Polynomial.degree_eq_natDegree (X_pow_sub_one_monic hd).ne_zero,
      X_pow_sub_one_natDegree hd] at hdeg
    exact_mod_cast hdeg

private theorem cycMk_X_pow_self (k : ℕ) :
    Audit.A2504.cycMk k (Polynomial.X ^ k) = 1 := by
  have h0 : Audit.A2504.cycMk k (Polynomial.X ^ k - 1) = 0 := by
    change Ideal.Quotient.mk _ (Polynomial.X ^ k - 1) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  change Ideal.Quotient.mk _ (Polynomial.X ^ k - 1) = 0 at h0
  rw [map_sub, map_one] at h0
  exact sub_eq_zero.mp h0

private theorem cycMk_X_mul_inv {k : ℕ} (hk : 0 < k) :
    Audit.A2504.cycMk k Polynomial.X * Audit.A2504.cycMk k (Polynomial.X ^ (k - 1)) = 1 := by
  change Ideal.Quotient.mk _ Polynomial.X * Ideal.Quotient.mk _ (Polynomial.X ^ (k - 1)) = 1
  rw [← map_mul, ← pow_succ', Nat.sub_add_cancel hk]
  exact cycMk_X_pow_self k

private theorem cycMk_X_pow_mul_eq_zero {k m : ℕ} (hk : 0 < k) {x : Audit.A2504.cycRing k}
    (hx : (Audit.A2504.cycMk k Polynomial.X) ^ m * x = 0) : x = 0 := by
  let u := Audit.A2504.cycMk k (Polynomial.X ^ (k - 1))
  have hux : u * Audit.A2504.cycMk k Polynomial.X = 1 := by
    rw [mul_comm]
    exact cycMk_X_mul_inv hk
  have h := congrArg (u ^ m * ·) hx
  rw [mul_zero, ← mul_assoc, ← mul_pow, hux, one_pow, one_mul] at h
  exact h

private theorem cycMk_X_pow_mul_eval₂_eq_polyRecip {k : ℕ} (hk : 0 < k)
    (f : Polynomial (ZMod 4)) :
    (Audit.A2504.cycMk k Polynomial.X) ^ f.natDegree *
      f.eval₂ ((Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ k - 1} : Set (Polynomial (ZMod 4))))).comp Polynomial.C)
        (Audit.A2504.cycMk k (Polynomial.X ^ (k - 1))) =
    Audit.A2504.cycMk k (Audit.A2504.polyRecip f) := by
  let q := Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ k - 1} : Set (Polynomial (ZMod 4))))
  let u := Audit.A2504.cycMk k (Polynomial.X ^ (k - 1))
  have hxu : Audit.A2504.cycMk k Polynomial.X * u = 1 := cycMk_X_mul_inv hk
  rw [polyRecip_eq_reciprocalPoly]
  unfold Audit.A2504s15.reciprocalPoly
  rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  change ∑ i ∈ Finset.range (f.natDegree + 1),
      q Polynomial.X ^ f.natDegree * (q (Polynomial.C (f.coeff i)) * u ^ i) =
    q (∑ i ∈ Finset.range (f.natDegree + 1),
      Polynomial.C (f.coeff i) * Polynomial.X ^ (f.natDegree - i))
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow]
  have hpow : q Polynomial.X ^ f.natDegree * u ^ i = q Polynomial.X ^ (f.natDegree - i) := by
    have hd : f.natDegree = (f.natDegree - i) + i := by omega
    conv_lhs => rw [hd, pow_add]
    rw [mul_assoc, ← mul_pow]
    change q Polynomial.X ^ (f.natDegree - i) * (Audit.A2504.cycMk k Polynomial.X * u) ^ i = _
    rw [hxu, one_pow, mul_one]
  calc
    q Polynomial.X ^ f.natDegree * (q (Polynomial.C (f.coeff i)) * u ^ i)
      = q (Polynomial.C (f.coeff i)) * (q Polynomial.X ^ f.natDegree * u ^ i) := by ring
    _ = q (Polynomial.C (f.coeff i)) * q Polynomial.X ^ (f.natDegree - i) := by rw [hpow]

private theorem cycMk_modByMonic_mul_theta {d k : ℕ} (hdk : d ∣ k)
    (f : Polynomial (ZMod 4)) :
    Audit.A2504.cycMk k f *
      Audit.A2504.cycMk k ((Audit.A2504.thetaPoly (k / d)).comp (Polynomial.X ^ d)) =
    Audit.A2504.cycMk k (f %ₘ (Polynomial.X ^ d - 1)) *
      Audit.A2504.cycMk k ((Audit.A2504.thetaPoly (k / d)).comp (Polynomial.X ^ d)) := by
  let g : Polynomial (ZMod 4) := Polynomial.X ^ d - 1
  let th := (Audit.A2504.thetaPoly (k / d)).comp (Polynomial.X ^ d)
  have hgt : Audit.A2504.cycMk k g * Audit.A2504.cycMk k th = 0 := by
    change Ideal.Quotient.mk _ g * Ideal.Quotient.mk _ th = 0
    rw [← map_mul, X_pow_sub_one_mul_theta hdk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hdiv : f = f %ₘ g + g * (f /ₘ g) := (Polynomial.modByMonic_add_div f g).symm
  conv_lhs => rw [hdiv]
  change Ideal.Quotient.mk _ (f %ₘ g + g * (f /ₘ g)) * Audit.A2504.cycMk k th = _
  rw [map_add, map_mul, add_mul]
  change Audit.A2504.cycMk k (f %ₘ g) * Audit.A2504.cycMk k th +
    Audit.A2504.cycMk k g * Audit.A2504.cycMk k (f /ₘ g) * Audit.A2504.cycMk k th = _
  calc
    Audit.A2504.cycMk k (f %ₘ g) * Audit.A2504.cycMk k th +
        Audit.A2504.cycMk k g * Audit.A2504.cycMk k (f /ₘ g) * Audit.A2504.cycMk k th
      = Audit.A2504.cycMk k (f %ₘ g) * Audit.A2504.cycMk k th +
          (Audit.A2504.cycMk k g * Audit.A2504.cycMk k th) * Audit.A2504.cycMk k (f /ₘ g) := by ring
    _ = Audit.A2504.cycMk k (f %ₘ g) * Audit.A2504.cycMk k th := by rw [hgt, zero_mul, add_zero]

private theorem cycMk_polyRecip_modByMonic_mul_theta {d k : ℕ} (hk : 0 < k) (hdk : d ∣ k)
    (f : Polynomial (ZMod 4)) :
    (Audit.A2504.cycMk k Polynomial.X) ^ (f %ₘ (Polynomial.X ^ d - 1)).natDegree *
      Audit.A2504.cycMk k (Audit.A2504.polyRecip f) *
      Audit.A2504.cycMk k ((Audit.A2504.thetaPoly (k / d)).comp (Polynomial.X ^ d)) =
    (Audit.A2504.cycMk k Polynomial.X) ^ f.natDegree *
      Audit.A2504.cycMk k (Audit.A2504.polyRecip (f %ₘ (Polynomial.X ^ d - 1))) *
      Audit.A2504.cycMk k ((Audit.A2504.thetaPoly (k / d)).comp (Polynomial.X ^ d)) := by
  let g : Polynomial (ZMod 4) := Polynomial.X ^ d - 1
  let th := (Audit.A2504.thetaPoly (k / d)).comp (Polynomial.X ^ d)
  let q := Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ k - 1} : Set (Polynomial (ZMod 4))))
  let u := Audit.A2504.cycMk k (Polynomial.X ^ (k - 1))
  let ev := q.comp Polynomial.C
  have hxu : Audit.A2504.cycMk k Polynomial.X * u = 1 := cycMk_X_mul_inv hk
  have hgt : q g * q th = 0 := by
    rw [← map_mul, X_pow_sub_one_mul_theta hdk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hgd : q (Polynomial.X ^ d) * q th = q th := by
    have hsub : q (Polynomial.X ^ d - 1) * q th = 0 := hgt
    rw [map_sub, map_one, sub_mul, one_mul] at hsub
    exact sub_eq_zero.mp hsub
  have huv : u ^ d * q th = q th := by
    have h1 : q Polynomial.X ^ d * q th = q th := by
      rw [← map_pow]
      exact hgd
    have h2 : u ^ d * (q Polynomial.X ^ d * q th) = u ^ d * q th := congrArg (u ^ d * ·) h1
    rw [← mul_assoc, ← mul_pow] at h2
    have hux : u * q Polynomial.X = 1 := by
      rw [mul_comm]
      exact hxu
    rw [hux, one_pow, one_mul] at h2
    exact h2.symm
  have hgev : g.eval₂ ev u * q th = 0 := by
    have hsub : g.eval₂ ev u = u ^ d - 1 := by
      change (Polynomial.X ^ d - 1 : Polynomial (ZMod 4)).eval₂ ev u = u ^ d - 1
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
    rw [hsub, sub_mul, one_mul, huv, sub_self]
  have hev : f.eval₂ ev u * q th = (f %ₘ g).eval₂ ev u * q th := by
    have hdiv : f = f %ₘ g + g * (f /ₘ g) := (Polynomial.modByMonic_add_div f g).symm
    conv_lhs => rw [hdiv]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, add_mul]
    calc
      (f %ₘ g).eval₂ ev u * q th + g.eval₂ ev u * (f /ₘ g).eval₂ ev u * q th
        = (f %ₘ g).eval₂ ev u * q th + (g.eval₂ ev u * q th) * (f /ₘ g).eval₂ ev u := by ring
      _ = (f %ₘ g).eval₂ ev u * q th := by rw [hgev, zero_mul, add_zero]
  have hf := cycMk_X_pow_mul_eval₂_eq_polyRecip hk f
  have hf' := cycMk_X_pow_mul_eval₂_eq_polyRecip hk (f %ₘ g)
  change (Audit.A2504.cycMk k Polynomial.X) ^ (f %ₘ g).natDegree *
      Audit.A2504.cycMk k (Audit.A2504.polyRecip f) * q th =
    (Audit.A2504.cycMk k Polynomial.X) ^ f.natDegree *
      Audit.A2504.cycMk k (Audit.A2504.polyRecip (f %ₘ g)) * q th
  rw [← hf, ← hf']
  change (q Polynomial.X) ^ (f %ₘ g).natDegree * ((q Polynomial.X) ^ f.natDegree * f.eval₂ ev u) * q th =
    (q Polynomial.X) ^ f.natDegree * ((q Polynomial.X) ^ (f %ₘ g).natDegree * (f %ₘ g).eval₂ ev u) * q th
  calc
    (q Polynomial.X) ^ (f %ₘ g).natDegree * ((q Polynomial.X) ^ f.natDegree * f.eval₂ ev u) * q th
      = (q Polynomial.X) ^ (f %ₘ g).natDegree * (q Polynomial.X) ^ f.natDegree * (f.eval₂ ev u * q th) := by ring
    _ = (q Polynomial.X) ^ (f %ₘ g).natDegree * (q Polynomial.X) ^ f.natDegree * ((f %ₘ g).eval₂ ev u * q th) := by rw [hev]
    _ = (q Polynomial.X) ^ f.natDegree * ((q Polynomial.X) ^ (f %ₘ g).natDegree * (f %ₘ g).eval₂ ev u) * q th := by ring

private theorem cycMk_mul_polyRecip_eq_zero_of_reduced {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (hdk : d ∣ k) (F1 l : Polynomial (ZMod 4))
    (hphi : Audit.A2504.cycMk k
      (F1 * (Audit.A2504.thetaPoly (k / d)).comp (Polynomial.X ^ d) *
        Polynomial.X ^ (k - 1 - l.natDegree) * Audit.A2504.polyRecip l) = 0)
    (hred : Audit.A2504.cycMk k
      ((F1 %ₘ (Polynomial.X ^ d - 1)) * (Audit.A2504.thetaPoly (k / d)).comp (Polynomial.X ^ d) *
        Polynomial.X ^ (k - 1 - (l %ₘ (Polynomial.X ^ d - 1)).natDegree) *
        Audit.A2504.polyRecip (l %ₘ (Polynomial.X ^ d - 1))) = 0 →
      Audit.A2504.cycMk d
        ((F1 %ₘ (Polynomial.X ^ d - 1)) *
          Audit.A2504.polyRecip (l %ₘ (Polynomial.X ^ d - 1))) = 0) :
    Audit.A2504.cycMk d (F1 * Audit.A2504.polyRecip l) = 0 := by
  let g : Polynomial (ZMod 4) := Polynomial.X ^ d - 1
  let th := (Audit.A2504.thetaPoly (k / d)).comp (Polynomial.X ^ d)
  let F1' := F1 %ₘ g
  let l' := l %ₘ g
  let qk := Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ k - 1} : Set (Polynomial (ZMod 4))))
  have h1 : (Audit.A2504.cycMk k Polynomial.X) ^ (k - 1 - l.natDegree) *
      (Audit.A2504.cycMk k F1 * Audit.A2504.cycMk k (Audit.A2504.polyRecip l) *
        Audit.A2504.cycMk k th) = 0 := by
    have heq : Audit.A2504.cycMk k (F1 * th * Polynomial.X ^ (k - 1 - l.natDegree) * Audit.A2504.polyRecip l) =
        (Audit.A2504.cycMk k Polynomial.X) ^ (k - 1 - l.natDegree) *
          (Audit.A2504.cycMk k F1 * Audit.A2504.cycMk k (Audit.A2504.polyRecip l) *
            Audit.A2504.cycMk k th) := by
      change qk (F1 * th * Polynomial.X ^ (k - 1 - l.natDegree) * Audit.A2504.polyRecip l) =
        qk Polynomial.X ^ (k - 1 - l.natDegree) * (qk F1 * qk (Audit.A2504.polyRecip l) * qk th)
      simp only [map_mul, map_pow]
      ring
    rw [← heq]
    exact hphi
  have h2 : Audit.A2504.cycMk k F1 * Audit.A2504.cycMk k (Audit.A2504.polyRecip l) *
      Audit.A2504.cycMk k th = 0 := cycMk_X_pow_mul_eq_zero hk h1
  have hF_mod : Audit.A2504.cycMk k F1 * Audit.A2504.cycMk k th =
      Audit.A2504.cycMk k F1' * Audit.A2504.cycMk k th :=
    cycMk_modByMonic_mul_theta hdk F1
  have hl_mod : (Audit.A2504.cycMk k Polynomial.X) ^ l'.natDegree *
      Audit.A2504.cycMk k (Audit.A2504.polyRecip l) * Audit.A2504.cycMk k th =
      (Audit.A2504.cycMk k Polynomial.X) ^ l.natDegree *
      Audit.A2504.cycMk k (Audit.A2504.polyRecip l') * Audit.A2504.cycMk k th :=
    cycMk_polyRecip_modByMonic_mul_theta hk hdk l
  have h3 : (Audit.A2504.cycMk k Polynomial.X) ^ l.natDegree *
      (Audit.A2504.cycMk k F1' * Audit.A2504.cycMk k (Audit.A2504.polyRecip l') *
        Audit.A2504.cycMk k th) = 0 := by
    calc
      (Audit.A2504.cycMk k Polynomial.X) ^ l.natDegree *
          (Audit.A2504.cycMk k F1' * Audit.A2504.cycMk k (Audit.A2504.polyRecip l') *
            Audit.A2504.cycMk k th)
        = Audit.A2504.cycMk k F1' *
            ((Audit.A2504.cycMk k Polynomial.X) ^ l.natDegree *
              Audit.A2504.cycMk k (Audit.A2504.polyRecip l') * Audit.A2504.cycMk k th) := by ring
      _ = Audit.A2504.cycMk k F1' *
            ((Audit.A2504.cycMk k Polynomial.X) ^ l'.natDegree *
              Audit.A2504.cycMk k (Audit.A2504.polyRecip l) * Audit.A2504.cycMk k th) := by rw [← hl_mod]
      _ = (Audit.A2504.cycMk k F1' * Audit.A2504.cycMk k th) *
            ((Audit.A2504.cycMk k Polynomial.X) ^ l'.natDegree *
              Audit.A2504.cycMk k (Audit.A2504.polyRecip l)) := by ring
      _ = (Audit.A2504.cycMk k F1 * Audit.A2504.cycMk k th) *
            ((Audit.A2504.cycMk k Polynomial.X) ^ l'.natDegree *
              Audit.A2504.cycMk k (Audit.A2504.polyRecip l)) := by rw [← hF_mod]
      _ = (Audit.A2504.cycMk k Polynomial.X) ^ l'.natDegree *
            (Audit.A2504.cycMk k F1 * Audit.A2504.cycMk k (Audit.A2504.polyRecip l) *
              Audit.A2504.cycMk k th) := by ring
      _ = 0 := by rw [h2, mul_zero]
  have h4 : Audit.A2504.cycMk k F1' * Audit.A2504.cycMk k (Audit.A2504.polyRecip l') *
      Audit.A2504.cycMk k th = 0 := cycMk_X_pow_mul_eq_zero hk h3
  have hphi' : Audit.A2504.cycMk k (F1' * th * Polynomial.X ^ (k - 1 - l'.natDegree) *
      Audit.A2504.polyRecip l') = 0 := by
    have heq : Audit.A2504.cycMk k (F1' * th * Polynomial.X ^ (k - 1 - l'.natDegree) *
        Audit.A2504.polyRecip l') =
        (Audit.A2504.cycMk k Polynomial.X) ^ (k - 1 - l'.natDegree) *
          (Audit.A2504.cycMk k F1' * Audit.A2504.cycMk k (Audit.A2504.polyRecip l') *
            Audit.A2504.cycMk k th) := by
      change qk (F1' * th * Polynomial.X ^ (k - 1 - l'.natDegree) * Audit.A2504.polyRecip l') =
        qk Polynomial.X ^ (k - 1 - l'.natDegree) * (qk F1' * qk (Audit.A2504.polyRecip l') * qk th)
      simp only [map_mul, map_pow]
      ring
    rw [heq, h4, mul_zero]
  have hred0 : Audit.A2504.cycMk d (F1' * Audit.A2504.polyRecip l') = 0 := hred hphi'
  have hth_d : Audit.A2504.cycMk d ((Audit.A2504.thetaPoly (d / d)).comp (Polynomial.X ^ d)) = 1 := by
    rw [Nat.div_self hd, thetaPoly_one_comp]
    change Ideal.Quotient.mk _ 1 = 1
    exact map_one _
  have hF_mod_d : Audit.A2504.cycMk d F1 = Audit.A2504.cycMk d F1' := by
    have htmp := cycMk_modByMonic_mul_theta (dvd_refl d) F1
    rw [hth_d, mul_one, mul_one] at htmp
    exact htmp
  have hl_mod_d : (Audit.A2504.cycMk d Polynomial.X) ^ l'.natDegree *
      Audit.A2504.cycMk d (Audit.A2504.polyRecip l) =
      (Audit.A2504.cycMk d Polynomial.X) ^ l.natDegree *
      Audit.A2504.cycMk d (Audit.A2504.polyRecip l') := by
    have htmp := cycMk_polyRecip_modByMonic_mul_theta hd (dvd_refl d) l
    rw [hth_d, mul_one, mul_one] at htmp
    exact htmp
  have h5 : (Audit.A2504.cycMk d Polynomial.X) ^ l'.natDegree *
      Audit.A2504.cycMk d (F1 * Audit.A2504.polyRecip l) = 0 := by
    have hmul : Audit.A2504.cycMk d (F1 * Audit.A2504.polyRecip l) =
        Audit.A2504.cycMk d F1 * Audit.A2504.cycMk d (Audit.A2504.polyRecip l) := by
      change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ * Ideal.Quotient.mk _ _
      exact map_mul _ _ _
    have hmul' : Audit.A2504.cycMk d (F1' * Audit.A2504.polyRecip l') =
        Audit.A2504.cycMk d F1' * Audit.A2504.cycMk d (Audit.A2504.polyRecip l') := by
      change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ * Ideal.Quotient.mk _ _
      exact map_mul _ _ _
    rw [hmul'] at hred0
    rw [hmul]
    calc
      (Audit.A2504.cycMk d Polynomial.X) ^ l'.natDegree *
          (Audit.A2504.cycMk d F1 * Audit.A2504.cycMk d (Audit.A2504.polyRecip l))
        = Audit.A2504.cycMk d F1' *
            ((Audit.A2504.cycMk d Polynomial.X) ^ l'.natDegree *
              Audit.A2504.cycMk d (Audit.A2504.polyRecip l)) := by rw [hF_mod_d]; ring
      _ = Audit.A2504.cycMk d F1' *
            ((Audit.A2504.cycMk d Polynomial.X) ^ l.natDegree *
              Audit.A2504.cycMk d (Audit.A2504.polyRecip l')) := by rw [hl_mod_d]
      _ = (Audit.A2504.cycMk d Polynomial.X) ^ l.natDegree *
            (Audit.A2504.cycMk d F1' * Audit.A2504.cycMk d (Audit.A2504.polyRecip l')) := by ring
      _ = 0 := by rw [hred0, mul_zero]
  exact cycMk_X_pow_mul_eq_zero hd h5

theorem solution : Audit.A2504.claim_15 ↔ Audit.A2504s15.claim_1 := by
  constructor
  · intro h r s hr hs hor hos
    have hk_pos : 0 < Nat.lcm r s := Nat.lcm_pos hr hs
    have hspec := h r s hor hos
    constructor
    · intro F1 l F2 _ hl _ hphi
      have hl' : l.natDegree < Nat.lcm r s :=
        lt_of_lt_of_le hl (Nat.le_of_dvd hk_pos (Nat.dvd_lcm_left r s))
      rw [← phiMap_eq_phi] at hphi
      rw [← polyRecip_eq_reciprocalPoly]
      exact hspec.1 F1 l F2 hl' hphi
    · intro D1 m D2 _ _ hD2 hphi
      have hD2' : D2.natDegree < Nat.lcm r s :=
        lt_of_lt_of_le hD2 (Nat.le_of_dvd hk_pos (Nat.dvd_lcm_right r s))
      rw [← phiMap_eq_phi] at hphi
      rw [← polyRecip_eq_reciprocalPoly]
      exact hspec.2 D1 m D2 hD2' hphi
  · intro h r s hor hos
    have hr : 0 < r := by
      rcases hor with ⟨t, rfl⟩
      omega
    have hs : 0 < s := by
      rcases hos with ⟨t, rfl⟩
      omega
    have hk_pos : 0 < Nat.lcm r s := Nat.lcm_pos hr hs
    have hspec := h r s hr hs hor hos
    constructor
    · intro F1 l F2 _ hphi
      have hphi0 : Audit.A2504.cycMk (Nat.lcm r s)
          (F1 * (Audit.A2504.thetaPoly (Nat.lcm r s / r)).comp (Polynomial.X ^ r) *
            Polynomial.X ^ (Nat.lcm r s - 1 - l.natDegree) * Audit.A2504.polyRecip l) = 0 := by
        unfold Audit.A2504.phiMap at hphi
        simpa only [zero_mul, add_zero] using hphi
      exact cycMk_mul_polyRecip_eq_zero_of_reduced hr hk_pos (Nat.dvd_lcm_left r s) F1 l hphi0
        (fun hphi' => by
          have hphi'' : Audit.A2504s15.phi r s
              (F1 %ₘ (Polynomial.X ^ r - 1), 0) (l %ₘ (Polynomial.X ^ r - 1), 0) = 0 := by
            rw [← phiMap_eq_phi]
            unfold Audit.A2504.phiMap
            simpa only [zero_mul, add_zero] using hphi'
          have hF1' : (F1 %ₘ (Polynomial.X ^ r - 1)).natDegree < r :=
            natDegree_modByMonic_X_pow_sub_one_lt hr F1
          have hl' : (l %ₘ (Polynomial.X ^ r - 1)).natDegree < r :=
            natDegree_modByMonic_X_pow_sub_one_lt hr l
          have h0 : (0 : Polynomial (ZMod 4)).natDegree < s := by
            rw [Polynomial.natDegree_zero]
            exact hs
          have hres := hspec.1 (F1 %ₘ (Polynomial.X ^ r - 1)) (l %ₘ (Polynomial.X ^ r - 1)) 0
            hF1' hl' h0 hphi''
          rw [← polyRecip_eq_reciprocalPoly] at hres
          exact hres)
    · intro D1 m D2 _ hphi
      have hphi0 : Audit.A2504.cycMk (Nat.lcm r s)
          (D1 * (Audit.A2504.thetaPoly (Nat.lcm r s / s)).comp (Polynomial.X ^ s) *
            Polynomial.X ^ (Nat.lcm r s - 1 - D2.natDegree) * Audit.A2504.polyRecip D2) = 0 := by
        unfold Audit.A2504.phiMap at hphi
        simpa only [zero_mul, zero_add] using hphi
      exact cycMk_mul_polyRecip_eq_zero_of_reduced hs hk_pos (Nat.dvd_lcm_right r s) D1 D2 hphi0
        (fun hphi' => by
          have hphi'' : Audit.A2504s15.phi r s
              (0, D1 %ₘ (Polynomial.X ^ s - 1)) (0, D2 %ₘ (Polynomial.X ^ s - 1)) = 0 := by
            rw [← phiMap_eq_phi]
            unfold Audit.A2504.phiMap
            simpa only [zero_mul, zero_add] using hphi'
          have hD1' : (D1 %ₘ (Polynomial.X ^ s - 1)).natDegree < s :=
            natDegree_modByMonic_X_pow_sub_one_lt hs D1
          have h0 : (0 : Polynomial (ZMod 4)).natDegree < r := by
            rw [Polynomial.natDegree_zero]
            exact hr
          have hD2' : (D2 %ₘ (Polynomial.X ^ s - 1)).natDegree < s :=
            natDegree_modByMonic_X_pow_sub_one_lt hs D2
          have hres := hspec.2 (D1 %ₘ (Polynomial.X ^ s - 1)) 0 (D2 %ₘ (Polynomial.X ^ s - 1))
            hD1' h0 hD2' hphi''
          rw [← polyRecip_eq_reciprocalPoly] at hres
          exact hres)

end Sub.S2504s15
