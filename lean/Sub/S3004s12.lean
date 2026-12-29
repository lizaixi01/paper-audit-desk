import Mathlib
import Audit.A3004
import Audit.A3004s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3004s12

open Audit.A3004 Audit.A3004s12 Finset

private def flags {k : ℕ} (s : Equiv.Perm (Fin k)) : (Fin k → ℤˣ) ≃ (Fin k → Bool) where
  toFun := fun a i => if a (s i) = 1 then false else true
  invFun := fun b j => if b (s.symm j) then -1 else 1
  left_inv := by
    intro a
    funext j
    simp only [Equiv.apply_symm_apply]
    rcases Int.units_eq_one_or (a j) with ha|ha <;> rw [ha] <;> decide
  right_inv := by
    intro b
    funext i
    simp only [Equiv.symm_apply_apply]
    cases b i <;> decide

private noncomputable abbrev embed (k : ℕ) := algebraMap (MvPolynomial (Fin k) ℚ) (RationalExpressions k)

private theorem varImage {k : ℕ} (s : Equiv.Perm (Fin k)) (a : Fin k → ℤˣ) (i : Fin k) :
    embed k (signedActPoly (s,a) (MvPolynomial.X i)) =
      if flags s a i then 1 - variableAt (s i) else variableAt (s i) := by
  simp only [signedActPoly, AlgEquiv.trans_apply, permActPoly, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, signActPoly, AlgEquiv.ofAlgHom_apply, signActHom, MvPolynomial.aeval_X]
  by_cases z : a (s i) = 1 <;> simp [flags,z,signVar,embed,variableAt]

private theorem translate (k : ℕ) (a : Fin k → ℕ) :
    (∑ g : SignedPerm k, signedActRat g
      (embed k ((∏ i : Fin k, MvPolynomial.X i ^ (k - a i + (i.val + 1))) * deltaPoly k) /
       embed k (∏ i : Fin k, MvPolynomial.X i ^ (2*k) * (1 - MvPolynomial.X i) ^ (2*k)))) =
      ∑ s : Equiv.Perm (Fin k), ∑ b : Fin k → Bool,
        residualExpression a (fun i => if b i then 1 - variableAt (s i) else variableAt (s i)) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro s _
  apply Fintype.sum_equiv (flags s)
  intro u
  have filt (i : Fin k) : Ioi i = univ.filter (fun j => i < j) := by ext; simp
  have ve := varImage s u
  unfold embed RationalExpressions at ve
  simp only [embed, RationalExpressions, map_div₀, signedActRat,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap, AlgEquiv.coe_ringEquiv,
    deltaPoly, map_prod, map_pow, map_mul, map_sub, map_one, map_ofNat, map_add, ve,
    residualExpression, alternatingFactor, filt, Nat.add_assoc]

theorem solution : Audit.A3004.claim_12 ↔ Audit.A3004s12.claim_1 := by
  constructor
  · intro h k a hk ha bounds
    rw [← translate k a]
    exact h k hk a (fun i => (bounds i).2) (fun i => (bounds i).1) (fun _ _ p => ha p)
  · intro h k hk a h1 h2 ha
    exact (translate k a).trans (h k a hk (fun i j => ha i j) (fun i => ⟨h2 i,h1 i⟩))

end Sub.S3004s12
