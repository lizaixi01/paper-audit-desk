import Mathlib
import Audit.A10246
import Audit.A10246s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10246s1

open Audit.A10246 Audit.A10246s1
variable {S A : Type} [Fintype S] [Fintype A]

def trW (M : Env S A) : S → A → S → ℝ := fun i a => (M.tr i a).w
def polW (p : Act S A) : S → A → ℝ := fun i => (p i).w

noncomputable def atTime (M : Env S A) (p : Act S A) (n : ℕ) :=
  stateProb M.mu.w (trW M) (polW p) n

theorem atTime_step (M : Env S A) (p : Act S A) (n : ℕ) (t : S) :
    atTime M p (n+1) t = ∑ s, atTime M p n s * (ker M p s).w t := by
  unfold atTime
  rw [stateProb]
  rfl

theorem stateNN (M : Env S A) (p : Act S A) (n : ℕ) (t : S) :
    0 ≤ atTime M p n t := by
  induction n generalizing t with
  | zero => simpa only [atTime, stateProb] using M.mu.nn t
  | succ n ih =>
    rw [atTime_step]
    exact Finset.sum_nonneg fun s _ => mul_nonneg (ih s) ((ker M p s).nn t)

theorem stateMass (M : Env S A) (p : Act S A) (n : ℕ) :
    ∑ s, atTime M p n s = 1 := by
  induction n with
  | zero => simpa only [atTime, stateProb] using M.mu.mass
  | succ n ih =>
    simp_rw [atTime_step]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, Law.mass, mul_one]
    exact ih

theorem stateSum (M : Env S A) (p : Act S A) (s : S) :
    Summable (fun n : ℕ => M.g ^ n * atTime M p n s) := by
  apply Summable.of_nonneg_of_le _ _ (summable_geometric_of_lt_one M.pos M.disc)
  · exact fun n => mul_nonneg (pow_nonneg M.pos _) (stateNN M p n s)
  · intro n
    apply mul_le_of_le_one_right (pow_nonneg M.pos _)
    exact (Finset.single_le_sum (fun i _ => stateNN M p n i) (Finset.mem_univ s)).trans_eq
      (stateMass M p n)

noncomputable def occ (M : Env S A) (p : Act S A) (s : S) :=
  discountedStateDist M.mu.w (trW M) M.g (polW p) s

theorem integrate_occ (M : Env S A) (p : Act S A) (v : S → ℝ) :
    (∑ s, occ M p s * v s) = (1-M.g) * ∑' n : ℕ, M.g ^ n * ∑ s, atTime M p n s * v s := by
  have h : ∀ s ∈ (Finset.univ : Finset S),
      Summable (fun n : ℕ => (M.g ^ n * atTime M p n s) * v s) :=
    fun s _ => (stateSum M p s).mul_right _
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Summable.tsum_finsetSum h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [tsum_mul_right, ← mul_assoc]
  rfl

noncomputable def buildProc (M : Env S A) (p : Act S A) : Proc M where
  pol := p
  d :=
    { w := occ M p
      nn := fun s => mul_nonneg (gap M).le
        (tsum_nonneg (fun n => mul_nonneg (pow_nonneg M.pos n) (stateNN M p n s)))
      mass := by
        have h := integrate_occ M p (fun _ => 1)
        simpa only [mul_one, stateMass, tsum_geometric_of_lt_one M.pos M.disc,
          mul_inv_cancel₀ (gap M).ne'] using h }
  flow := by
    intro t
    change (1-M.g) * (∑' n : ℕ, M.g ^ n * atTime M p n t) = (1-M.g) * M.mu.w t +
      M.g * ∑ s, occ M p s * (ker M p s).w t
    rw [(stateSum M p t).tsum_eq_zero_add, integrate_occ M p (fun s => (ker M p s).w t)]
    have zero : atTime M p 0 t = M.mu.w t := by simp only [atTime, stateProb]
    simp_rw [zero, pow_zero, one_mul, atTime_step, pow_succ', mul_assoc]
    rw [tsum_mul_left]
    ring

variable {M : Env S A}

theorem occ_unique (P : Proc M) : P.d.w = occ M P.pol := by
  classical
  have a := solveFlow P
  have b := solveFlow (buildProc M P.pol)
  exact a.trans b.symm

theorem income_eq (P : Proc M) (R : Pay S A) :
    income P R = expectedReturn R (trW M) M.mu.w M.g (polW P.pol) := by
  change (∑ s, P.d.w s * pay P R s) / (1-M.g) = _
  rw [occ_unique, integrate_occ, mul_div_cancel_left₀ _ (gap M).ne']
  rfl

theorem mass_prob {X : Type} [Fintype X] (x : Law X) : isProbDist x.w := by
  refine ⟨fun i => ⟨x.nn i, ?_⟩, x.mass⟩
  exact (Finset.single_le_sum (fun j _ => x.nn j) (Finset.mem_univ i)).trans_eq x.mass

def asLaw {X : Type} [Fintype X] (w : X → ℝ) (hw : isProbDist w) : Law X :=
  ⟨w, fun x => (hw.1 x).1, hw.2⟩

omit [Fintype S] in
theorem pol_inj (p q : Act S A) : polW p = polW q ↔ p = q := by
  constructor
  · intro eq
    funext i
    have hw : (p i).w = (q i).w := congrFun eq i
    generalize p i = x, q i = y at *
    cases x
    cases y
    simp only at hw
    subst_vars
    rfl
  · exact congrArg polW

theorem peak_exists (Q : Proc M) (R : Pay S A) (f : S → ℝ) :
    peak Q R f (epsilon R (trW M) M.g f (polW Q.pol)) := by
  classical
  have hn : Nonempty S := by
    by_contra! hempty
    have hx := M.mu.mass
    simp at hx
  let g := fun s => |res Q R f s|
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  have h : IsGreatest (Set.range g) (g s) := by
    refine ⟨Set.mem_range_self s, ?_⟩
    rintro _ ⟨j,rfl⟩
    exact hs j (Finset.mem_univ j)
  change IsGreatest (Set.range g) (sSup (Set.range g))
  rw [h.csSup_eq]
  exact h

theorem center_eq (P Q : Proc M) (R : Pay S A) (f : S → ℝ) :
    center P Q R f =
      surrogateL R (trW M) M.mu.w M.g (polW P.pol) f (polW Q.pol) / (1-M.g) := by
  unfold center importance surrogateL
  congr 1
  simp only [avg, occ_unique, occ, condExpect, polW, trW, delta, td]
  refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : (P.pol s).w a = 0
  · simp [ha]
  rw [ite_eq_right ha]
  apply congrArg ((P.pol s).w a * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem drift_eq (P Q : Proc M) :
    drift P Q = ∑ s, discountedStateDist M.mu.w (trW M) M.g (polW P.pol) s *
      dTV (polW Q.pol) (polW P.pol) s := by
  simp only [drift, avg, tv, ell, Pi.sub_apply, occ_unique, occ, dTV, polW]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem bracket_iff (P Q : Proc M) (R : Pay S A) (f : S → ℝ) (e : ℝ) (he : peak Q R f e) :
    bracket P Q R f (err M e (drift P Q)) ↔
    let J := expectedReturn R (trW M) M.mu.w M.g
    let D := boundD R (trW M) M.mu.w M.g (polW P.pol) f (polW Q.pol)
    (D true ≥ J (polW Q.pol) - J (polW P.pol) ∧
      J (polW Q.pol) - J (polW P.pol) ≥ D false) ∧
    (polW Q.pol = polW P.pol → D true = 0 ∧
      J (polW Q.pol) - J (polW P.pol) = 0 ∧ D false = 0) := by
  have heq : epsilon R (trW M) M.g f (polW Q.pol) = e := he.csSup_eq
  have hp : polW Q.pol = polW P.pol ↔ P.pol = Q.pol := (pol_inj _ _).trans eq_comm
  simp only [bracket, exactAtSelf, center_eq, income_eq, err, drift_eq, boundD, heq, hp,
    Bool.false_eq_true, ↓reduceIte, ge_iff_le, and_assoc]

theorem solution : Audit.A10246.claim_1 ↔ Audit.A10246s1.claim_1 := by
  constructor
  · intro h S A _ _ R T μ g hT hμ hg f q p hq hp
    let M : Env S A :=
      ⟨g, hg.1, hg.2, asLaw μ hμ, fun i a => asLaw (T i a) (hT i a)⟩
    let P := buildProc M (fun s => asLaw (p s) (hp s))
    let Q := buildProc M (fun s => asLaw (q s) (hq s))
    have pk := peak_exists Q R f
    exact (bracket_iff P Q R f _ pk).mp (h S A M P Q R f _ pk)
  · intro h S A _ _ M P Q R f e he
    apply (bracket_iff P Q R f e he).mpr
    exact h S A R (trW M) M.mu.w M.g (fun s a => mass_prob (M.tr s a)) (mass_prob M.mu)
      ⟨M.pos,M.disc⟩ f (polW Q.pol) (polW P.pol)
      (fun s => mass_prob (Q.pol s)) (fun s => mass_prob (P.pol s))

end Sub.S10246s1
