import Mathlib
import Audit.A3064
import Audit.A3064s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3064s15

set_option maxHeartbeats 100000 in
private theorem rowSummable3064 (A : ℕ → ℕ → ℂ) (hA : Summable (Function.uncurry A)) :
    Summable (fun n : ℕ => ∑ k ∈ Finset.range (n / 2 + 1), A n (n - 2 * k)) := by
  let f : (Σ n : ℕ, Fin (n / 2 + 1)) → ℕ × ℕ := fun x => (x.1, x.1 - 2 * x.2.val)
  have hf : Function.Injective f := by
    rintro ⟨n,i⟩ ⟨m,j⟩ h
    have hnm : n = m := congrArg Prod.fst h
    subst m
    have hij : n - 2 * i.val = n - 2 * j.val := congrArg Prod.snd h
    have hi := i.isLt
    have hj := j.isLt
    have hval : i.val = j.val := by omega
    cases Fin.ext hval
    rfl
  have hs : Summable (fun x : (Σ n : ℕ, Fin (n / 2 + 1)) => A x.1 (x.1 - 2 * x.2.val)) :=
    hA.comp_injective hf
  have ht := hs.sigma
  change Summable (fun n : ℕ => ∑' i : Fin (n / 2 + 1), A n (n - 2 * i.val)) at ht
  have he : (fun n : ℕ => ∑' i : Fin (n / 2 + 1), A n (n - 2 * i.val)) =
      (fun n : ℕ => ∑ k ∈ Finset.range (n / 2 + 1), A n (n - 2 * k)) := by
    funext n
    rw [tsum_fintype]
    exact Fin.sum_univ_eq_sum_range (fun k : ℕ => A n (n - 2 * k)) (n / 2 + 1)
  rw [he] at ht
  exact ht

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3064.claim_15 ↔ Audit.A3064s15.claim_1 := by
  unfold Audit.A3064.claim_15 Audit.A3064s15.claim_1
  constructor
  · intro h A hA
    have hc : Summable (Function.uncurry (fun n k => (A n k : ℂ))) :=
      Complex.summable_ofReal.mpr hA
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_tsum, Complex.ofReal_sum]
    exact h (fun n k => (A n k : ℂ)) hc
  · intro h A hA
    have hr : Summable (Function.uncurry (fun n k => (A n k).re)) :=
      Complex.reCLM.summable hA
    have hi : Summable (Function.uncurry (fun n k => (A n k).im)) :=
      Complex.imCLM.summable hA
    have hs : Summable (fun n : ℕ => ∑' k : ℕ, A n k) := hA.prod
    have ht := rowSummable3064 A hA
    have hrow (n : ℕ) : Summable (A n) := hA.prod_factor n
    apply Complex.ext
    · rw [Complex.re_tsum hs, Complex.re_tsum ht]
      simp only [Complex.re_tsum (hrow _), Complex.re_sum]
      exact h (fun n k => (A n k).re) hr
    · rw [Complex.im_tsum hs, Complex.im_tsum ht]
      simp only [Complex.im_tsum (hrow _), Complex.im_sum]
      exact h (fun n k => (A n k).im) hi

end Sub.S3064s15
