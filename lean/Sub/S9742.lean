import Audit.A9536
import Audit.A9536s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9742

open Audit.A9536
open scoped BigOperators

-- Pointwise correctness of a specified pair of local circuits.
def Wins (P : TwoCall Triple Triple) (f : Triple → Triple → Bool) : Prop :=
  ∀ s t a b c d, (a ^^ b) = (P.qA1 s && P.qB1 t) →
    (c ^^ d) = (P.qA2 s && P.qB2 t) →
    (P.postA s a c ^^ P.postB t b d) = f s t

-- Decode the four row classes using the changes in two probe columns.
def origin : Triple := (false, false, false)
def key (s : Triple) := (s.1 ^^ s.2.1, s.1 ^^ s.2.2)
def signatureOf (f : Triple → Triple → Bool) (s : Triple) :=
  (f s (false,false,true) ^^ f s origin, f s (false,true,false) ^^ f s origin)

theorem decodeKey : ∀ s : Triple, signatureOf majFun s = key s := by
  rintro ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> rfl

theorem keyAnchor (z : Bool × Bool) : key (false,z) = z := by
  rcases z with ⟨u,v⟩
  cases u <;> cases v <;> rfl

-- Equal Alice queries allow identical box outcomes against any Bob input.
-- Thus the two output rows can differ only by a fixed local flip.
theorem sameRow {P : TwoCall Triple Triple} {f : Triple → Triple → Bool}
    (h : Wins P f) {s s' : Triple} (e : (P.qA1 s, P.qA2 s) = (P.qA1 s', P.qA2 s')) :
    ∀ t, (f s t ^^ f s origin) = (f s' t ^^ f s' origin) := by
  have h₁ := congrArg Prod.fst e
  have h₂ := congrArg Prod.snd e
  change P.qA1 s = P.qA1 s' at h₁
  change P.qA2 s = P.qA2 s' at h₂
  have run (u v : Triple) :
      f u v = (P.postA u false false ^^ P.postB v
        (P.qA1 u && P.qB1 v) (P.qA2 u && P.qB2 v)) :=
    (h u v false _ false _ (by simp) (by simp)).symm
  intro t
  rw [run s t, run s origin, run s' t, run s' origin, h₁, h₂]
  exact (show ∀ a b c d : Bool, ((a ^^ c) ^^ (a ^^ d)) =
    ((b ^^ c) ^^ (b ^^ d)) by decide) _ _ _ _

-- A two-query strategy for any target with these probe values forces all
-- normalized rows to be reconstructed from the four first-bit-zero rows.
theorem extendRows {P : TwoCall Triple Triple} {f : Triple → Triple → Bool}
    (h : Wins P f) (sig : ∀ s, signatureOf f s = key s) (s t : Triple) :
    (f s t ^^ f s origin) = (f (false,key s) t ^^ f (false,key s) origin) := by
  let code := fun u => (P.qA1 u, P.qA2 u)
  have recover {u v} (he : code u = code v) : key u = key v := by
    rw [← sig u, ← sig v]
    exact Prod.ext (sameRow h he _) (sameRow h he _)
  have inj : Function.Injective (fun z : Bool × Bool => code (false,z)) := by
    intro z w he
    exact (keyAnchor z).symm.trans ((recover he).trans (keyAnchor w))
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective inj (code s)
  have hz' : key s = z := (recover hz.symm).trans (keyAnchor z)
  rw [hz']
  exact sameRow h hz.symm t

-- Only the four representatives are calibrated against the paper's wiring.
theorem anchorRun (z : Bool × Bool) (t : Triple) (a b c d : Bool)
    (h₁ : (a ^^ b) = (xP (false,z) && yQ t))
    (h₂ : (c ^^ d) = (xQ (false,z) && yP t)) :
    (lemma5TwoCall.postA (false,z) a c ^^ lemma5TwoCall.postB t b d) =
      majFun (false,z) t := by
  have solveBit : ∀ r s v : Bool, (r ^^ s) = v → s = (r ^^ v) := by decide
  rw [solveBit _ _ _ h₁, solveBit _ _ _ h₂]
  clear h₁ h₂ b d
  rcases z with ⟨i,j⟩
  rcases t with ⟨u,v,w⟩
  revert i j u v w a c
  decide

theorem liftRun {P : TwoCall Triple Triple} (h : Wins P majFun) :
    Wins lemma5TwoCall majFun := by
  intro s t a b c d h₁ h₂
  have reduce : ∀ u : Triple, xP u = xP (false,key u) ∧ xQ u = xQ (false,key u) ∧
      ∀ r q : Bool, (lemma5TwoCall.postA u r q ^^ majFun u origin) =
        (lemma5TwoCall.postA (false,key u) r q ^^ majFun (false,key u) origin) := by
    rintro ⟨i,j,k⟩
    revert i j k
    decide
  obtain ⟨e₁,e₂,post⟩ := reduce s
  change (a ^^ b) = (xP s && yQ t) at h₁
  change (c ^^ d) = (xQ s && yP t) at h₂
  rw [e₁] at h₁
  rw [e₂] at h₂
  have glue : ∀ x y z i j u v : Bool, (x ^^ i) = (y ^^ j) →
      (y ^^ z) = v → (u ^^ i) = (v ^^ j) → (x ^^ z) = u := by decide
  exact glue _ _ _ _ _ _ _ (post a c) (anchorRun (key s) t a b c d h₁ h₂)
    (extendRows h decodeKey s t)

theorem unpackStrategy (h : Audit.A9536s5.claim_1) :
    ∃ P : TwoCall Triple Triple, Wins P majFun := by
  obtain ⟨f,g,i,j,A,B,win⟩ := h
  exact ⟨⟨fun s => f s.1 s.2.1 s.2.2, fun t => i t.1 t.2.1 t.2.2,
           fun s => g s.1 s.2.1 s.2.2, fun t => j t.1 t.2.1 t.2.2,
           fun s => A s.1 s.2.1 s.2.2, fun t => B t.1 t.2.1 t.2.2⟩,
         fun s t => win s.1 s.2.1 s.2.2 t.1 t.2.1 t.2.2⟩

theorem packStrategy (P : TwoCall Triple Triple) (h : Wins P majFun) :
    Audit.A9536s5.claim_1 := by
  exact ⟨fun x y z => P.qA1 (x,y,z), fun x y z => P.qA2 (x,y,z),
         fun x y z => P.qB1 (x,y,z), fun x y z => P.qB2 (x,y,z),
         fun x y z => P.postA (x,y,z), fun x y z => P.postB (x,y,z),
         fun x y z u v w => h (x,y,z) (u,v,w)⟩

-- Equality of a finite event's mass with total mass holds exactly when
-- that event contains every point whose weight is nonzero.
theorem massSupport {ι : Type} [Fintype ι] (w : ι → ι → ℝ) (E : ι → ι → Prop)
    [DecidableRel E] (nn : ∀ i j, 0 ≤ w i j) (tot : ∑ i, ∑ j, w i j = 1) :
    (∑ i, ∑ j, if E i j then w i j else 0) = 1 ↔
      ∀ i j, w i j ≠ 0 → E i j := by
  have le (i j : ι) : (if E i j then w i j else 0) ≤ w i j := by
    split
    · exact le_rfl
    · exact nn i j
  constructor
  · intro he i j hw
    have row (k : ι) (_ : k ∈ Finset.univ) :
        (∑ l, if E k l then w k l else 0) ≤ ∑ l, w k l :=
      Finset.sum_le_sum (fun l _ => le k l)
    have rows := (Finset.sum_eq_sum_iff_of_le row).mp (he.trans tot.symm)
    have cell := (Finset.sum_eq_sum_iff_of_le (fun l _ => le i l)).mp
      (rows i (Finset.mem_univ _)) j (Finset.mem_univ _)
    by_contra hbad
    rw [ite_eq_right hbad] at cell
    exact hw cell.symm
  · intro h
    refine Eq.trans ?_ tot
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hz : w i j = 0
    · simp [hz]
    · exact ite_eq_left (h i j hz)

noncomputable def fairBox (u v a b : Bool) : ℝ :=
  if (a ^^ b) = (u && v) then 1 / 2 else 0

theorem fairIsBox : IsBox fairBox := by
  constructor
  · intro u v
    constructor
    · intro a b
      unfold fairBox
      split <;> norm_num
    · cases u <;> cases v <;> norm_num [Fintype.sum_bool, fairBox]
  · constructor
    · intro u v v' a
      cases u <;> cases v <;> cases v' <;> cases a <;>
        norm_num [Fintype.sum_bool, fairBox]
    · intro u u' v b
      cases u <;> cases u' <;> cases v <;> cases b <;>
        norm_num [Fintype.sum_bool, fairBox]

theorem fairPerfect : ∀ u v, Succ fairBox (fun i j => i && j) u v = 1 := by
  intro u v
  cases u <;> cases v <;> norm_num [Succ, Fintype.sum_bool, fairBox]

theorem productMass {R : Bool → Bool → Bool → Bool → ℝ} (hR : IsBox R)
    (P : TwoCall Triple Triple) (f : Triple → Triple → Bool) (s t : Triple) :
    twoCallSuccess R P f s t = 1 ↔
    ∀ p q : Bool × Bool, R (P.qA1 s) (P.qB1 t) p.1 p.2 *
      R (P.qA2 s) (P.qB2 t) q.1 q.2 ≠ 0 →
      (P.postA s p.1 q.1 ^^ P.postB t p.2 q.2) = f s t := by
  let A := R (P.qA1 s) (P.qB1 t)
  let B := R (P.qA2 s) (P.qB2 t)
  have hA : IsDist A := hR.1 _ _
  have hB : IsDist B := hR.1 _ _
  refine massSupport (fun p q : Bool × Bool => A p.1 p.2 * B q.1 q.2)
    (fun p q => (P.postA s p.1 q.1 ^^ P.postB t p.2 q.2) = f s t)
    (fun _ _ => mul_nonneg (hA.1 _ _) (hB.1 _ _)) ?_
  have sumA : (∑ p : Bool × Bool, A p.1 p.2) = 1 := by
    rw [Fintype.sum_prod_type]
    exact hA.2
  have sumB : (∑ p : Bool × Bool, B p.1 p.2) = 1 := by
    rw [Fintype.sum_prod_type]
    exact hB.2
  simp only [← Finset.mul_sum, sumB, mul_one, sumA]

theorem recoverWiring (h : Audit.A9536.claim_5) : Wins lemma5TwoCall majFun := by
  intro s t a b c d he hf
  apply (productMass fairIsBox lemma5TwoCall majFun s t).mp
    (h fairBox fairIsBox fairPerfect s t) (a,b) (c,d)
  change fairBox _ _ a b * fairBox _ _ c d ≠ 0
  unfold fairBox
  rw [ite_eq_left he, ite_eq_left hf]
  norm_num

-- Lemma 5, L489-516. No change to either registered proposition.
-- [REPAIR] SAFE_GENERALIZATION (A9536.claim_5): the paper's explicit wiring
-- is verified under every normalized no-signalling perfect law. Pointwise
-- success covers its entire support and hence the two independent calls.
-- [REPAIR] SAFE_GENERALIZATION (A9536s5.claim_1): one fixed nonadaptive
-- strategy must work on the entire perfect support, hence for fair random bits.
-- pcc_cert for the equivalence (quant-ph/0508042v1):
--   target_span: L489-L491, target_proof_span: L493-L516
--   boxes: L181-L197, distributed outputs: L309-L319, majority: L382-L393
--   local wiring: L471-L486 and L497-L502, all cases: L503-L515
--   disclosed_repairs: the two strengthenings above, no additional premises
--   forward: a fair box has full perfect support, then curry its local maps
--   reverse: two query bits bound the number of rows up to complement by four
--            and the probe columns identify all four, so calibration extends
--            to every input and every supported pair of box outcomes.
theorem solution : Audit.A9536.claim_5 ↔ Audit.A9536s5.claim_1 := by
  constructor
  · intro h
    exact packStrategy lemma5TwoCall (recoverWiring h)
  · intro h R hR perfect s t
    obtain ⟨P,hP⟩ := unpackStrategy h
    have law (u v a b : Bool) (hw : R u v a b ≠ 0) : (a ^^ b) = (u && v) :=
      (massSupport (R u v) (fun a b => (a ^^ b) = (u && v))
        (hR.1 u v).1 (hR.1 u v).2).mp (perfect u v) a b hw
    apply (productMass hR lemma5TwoCall majFun s t).mpr
    intro p q hpq
    exact liftRun hP s t p.1 p.2 q.1 q.2
      (law _ _ _ _ (left_ne_zero_of_mul hpq)) (law _ _ _ _ (right_ne_zero_of_mul hpq))

end Sub.S9742
