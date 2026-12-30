import Audit.A9224
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Data.Fintype.Sum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11077

open Audit.A9224.Friedman0405020PolynomialReadback (coefficientNorm)
open Audit.A9224.Friedman0405020LateReadback (outgoing)
open Audit.A9224 Audit.A9224.Friedman0405020TangleReadback Audit.A9224.Friedman0405020LateReadback Finset Equiv
open scoped BigOperators Nat
open scoped Classical
variable {s n v e : ℕ} {V E W F : Type}
-- Theorem 4.7. Each independent permutation supplies two oriented labels.
private abbrev Draw (s n : ℕ) := Fin s → Perm (Fin n)
private noncomputable def rigid (G : TaggedGraph s V E) : Prop :=
  ∀ ⦃a b : E⦄, G.source a = G.source b → G.tag a = G.tag b → a = b

private theorem hostRigid (p : Draw s n) : rigid (taggedPermutationGraph p) := by
  rintro ⟨⟨i,x⟩,b⟩ ⟨⟨j,y⟩,c⟩ h h'
  change (i,b) = (j,c) at h'
  cases h'
  cases b
  · exact congrArg (fun k => ((i,k),false)) (show x = y from h)
  · exact congrArg (fun k => ((i,k),true)) ((p i).injective (show p i x = p i y from h))

private theorem localRigid {G : TaggedGraph s V E} (hg : G.isPermutationTangle) : rigid G := by
  obtain ⟨_,_,p,_,fv,fe,_,h⟩ := hg
  intro a b he ht
  apply fe.injective
  apply hostRigid p
  · rw [← (h a).2.1,← (h b).2.1,he]
  · rw [← (h a).2.2.2,← (h b).2.2.2,ht]


-- A vertex injection uniquely determines the arcs whenever its forward constraints hold.
private noncomputable def tests (G : TaggedGraph s V E) (f : V ↪ Fin n) (p : Draw s n) : Prop :=
  ∀ a : E, (G.tag a).2 = false → p (G.tag a).1 (f (G.source a)) = f (G.target a)

private noncomputable def port (G : TaggedGraph s V E) (f : V ↪ Fin n) (a : E) : Fin s × Fin n :=
  ((G.tag a).1, f (G.source a))

private noncomputable def wire (G : TaggedGraph s V E) (f : V ↪ Fin n) (a : E) :
    (Fin s × Fin n) × Bool :=
  (if (G.tag a).2 then port G f (G.opposite a) else port G f a, (G.tag a).2)

private theorem flipBit (G : TaggedGraph s V E) (a : E) :
    (G.tag (G.opposite a)).2 = !(G.tag a).2 := by rw [G.tag_opposite]; rfl

private theorem flipTag (G : TaggedGraph s V E) (a : E) :
    (G.tag (G.opposite a)).1 = (G.tag a).1 := by rw [G.tag_opposite]; rfl

private theorem flipWire (G : TaggedGraph s V E) (f : V ↪ Fin n) (a : E) :
    wire G f (G.opposite a) = ((wire G f a).1,!(wire G f a).2) := by
  simp only [wire,flipBit,G.opposite_involutive a]
  cases (G.tag a).2 <;> rfl

private theorem wireSrc (G : TaggedGraph s V E) (f : V ↪ Fin n) (p : Draw s n)
    (h : tests G f p) (a : E) :
    f (G.source a) = (taggedPermutationGraph p).source (wire G f a) := by
  cases ha : (G.tag a).2
  · simp [wire,ha,port,taggedPermutationGraph,permutationGraph]
  · have hu := h (G.opposite a) (by rw [flipBit,ha]; rfl)
    simp only [PairedGraph.target,G.opposite_involutive a] at hu
    simpa [wire,ha,port,taggedPermutationGraph,permutationGraph] using hu.symm

private theorem wireLabel (G : TaggedGraph s V E) (f : V ↪ Fin n) (a : E) :
    G.tag a = ((wire G f a).1.1,(wire G f a).2) := by
  apply Prod.ext
  · cases ha : (G.tag a).2 <;> simp [wire,ha,port,flipTag]
  · rfl

private noncomputable def toInc {G : TaggedGraph s V E} (rg : rigid G) (f : V ↪ Fin n) (p : Draw s n)
    (h : tests G f p) : LabelInclusion G (taggedPermutationGraph p) where
  vertices := f
  arcs := ⟨wire G f, by
    intro a b eq
    apply rg
    · apply f.injective
      rw [wireSrc G f p h a,wireSrc G f p h b,eq]
    · rw [wireLabel G f a,wireLabel G f b,eq]⟩
  source_comm := wireSrc G f p h
  opposite_comm := flipWire G f
  label_comm := wireLabel G f

private theorem fromInc {G : TaggedGraph s V E} {p : Draw s n}
    (h : LabelInclusion G (taggedPermutationGraph p)) : tests G h.vertices p := by
  intro a ha
  have e := h.label_comm a
  change G.tag a = ((h.arcs a).1.1,(h.arcs a).2) at e
  rw [h.source_comm,PairedGraph.target,h.source_comm,h.opposite_comm,e]
  rw [e] at ha
  simp only at ha
  simp [taggedPermutationGraph,permutationGraph,ha]

private theorem sameInc {G : TaggedGraph s V E} {H : TaggedGraph s W F}
    (rh : rigid H) {i j : LabelInclusion G H}
    (he : ∀ x, i.vertices x = j.vertices x) : i = j := by
  have hv : i.vertices = j.vertices := by ext; apply he
  have ha : i.arcs = j.arcs := by
    ext a
    apply rh
    · rw [← i.source_comm,← j.source_comm,hv]
    · rw [← i.label_comm,← j.label_comm]
  cases i; cases j; congr

private theorem singleCount [Fintype V] {G : TaggedGraph s V E} (rg : rigid G)
    (p : Draw s n) :
    inclusionCount G (taggedPermutationGraph p) =
      (univ.filter (fun f : V ↪ Fin n => tests G f p)).card := by
  let T := {f : V ↪ Fin n // tests G f p}
  let b : LabelInclusion G (taggedPermutationGraph p) ≃ T := {
    toFun i := ⟨i.vertices,fromInc i⟩
    invFun f := toInc rg f.1 p f.2
    left_inv i := sameInc (hostRigid p) (fun _ => rfl)
    right_inv f := rfl }
  rw [inclusionCount,Nat.card_congr b,Nat.card_eq_fintype_card]
  exact Fintype.card_subtype _

private theorem feasible [Fintype E] {G : TaggedGraph s V E} (rg : rigid G)
    (f : V ↪ Fin n) : ∃ p, tests G f p := by
  have h (j : Fin s) : ∃ q : Perm (Fin n), ∀ a : {a // G.tag a = (j,false)},
      q (f (G.source a.val)) = f (G.target a.val) := by
    apply Perm.exists_extending_pair
    · intro a b eq
      exact Subtype.ext (rg (f.injective eq) (a.property.trans b.property.symm))
    · intro a b eq
      apply Subtype.ext
      apply G.opposite_involutive.injective
      apply rg (f.injective eq)
      rw [G.tag_opposite,G.tag_opposite,a.property,b.property]
  choose p hp using h
  refine ⟨p,fun a ha => hp (G.tag a).1 ⟨a,?_⟩⟩
  exact Prod.ext rfl ha


-- Use the false tag in each opposite pair, including loops, to compute the order.
private noncomputable def posArcs [Fintype E] (G : TaggedGraph s V E) : Finset E :=
  univ.filter (fun a => (G.tag a).2 = false)

private noncomputable def pairs [Fintype E] (G : TaggedGraph s V E) : ℕ :=
  (posArcs G).card

private theorem inPos [Fintype E] (G : TaggedGraph s V E) (a : E) :
    a ∈ posArcs G ↔ (G.tag a).2 = false := by simp [posArcs]

private theorem arcCount [Fintype E] (G : TaggedGraph s V E) :
    Fintype.card E = 2 * pairs G := by
  have he : (posArcs G).card = (univ.filter (fun a : E => ¬ (G.tag a).2 = false)).card := by
    refine card_bij (fun a _ => G.opposite a) ?_ ?_ ?_
    · intro a ha
      simp [flipBit,(inPos G a).mp ha]
    · intro a _ b _ hab
      exact G.opposite_involutive.injective hab
    · intro a ha
      refine ⟨G.opposite a,?_,G.opposite_involutive a⟩
      simp [inPos,flipBit, (mem_filter.mp ha).2]
  have h := card_filter_add_card_filter_not (s:=univ) (fun a => (G.tag a).2 = false)
  rw [← he,card_univ] at h
  rw [← h,two_mul]; rfl

private theorem ordPairs [Fintype V] [Fintype E] (G : TaggedGraph s V E) :
    G.toPairedGraph.order = (pairs G : ℤ) - Fintype.card V := by
  let q : ↥(posArcs G) → Quotient G.toPairedGraph.edgePairSetoid :=
    fun a => Quotient.mk _ a.val
  have hb : Function.Bijective q := by
    constructor
    · intro a b he
      have h : b.val = a.val ∨ b.val = G.opposite a.val := Quotient.exact he
      rcases h with h|h
      · exact Subtype.ext h.symm
      · have ha := (inPos G _).mp a.property
        have hc := (inPos G _).mp b.property
        simp [h,flipBit,ha] at hc
    · intro x
      induction x using Quotient.inductionOn with
      | _ a =>
        by_cases ha : (G.tag a).2 = false
        · exact ⟨⟨a,(inPos G a).mpr ha⟩,rfl⟩
        · refine ⟨⟨G.opposite a,by simp [inPos,flipBit,ha]⟩,?_⟩
          exact Eq.symm (Quotient.sound (show G.opposite a = a ∨ G.opposite a = G.opposite a from Or.inr rfl))
  rw [PairedGraph.order,← Nat.card_congr (Equiv.ofBijective q hb),
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl


private noncomputable def coords [Fintype E] (G : TaggedGraph s V E) (f : V ↪ Fin n) :=
  (posArcs G).image (port G f)

private theorem coordCount [Fintype E] {G : TaggedGraph s V E} (rg : rigid G)
    (f : V ↪ Fin n) : (coords G f).card = pairs G := by
  apply card_image_of_injOn
  intro a ha b hb he
  apply rg
  · exact f.injective (congrArg Prod.snd he)
  · exact Prod.ext (congrArg (fun z : Fin s × Fin n => z.1) he) (((inPos G _).mp ha).trans ((inPos G _).mp hb).symm)

private noncomputable def agrees (S : Finset (Fin s × Fin n)) (p q : Draw s n) : Prop :=
  ∀ t ∈ S, q t.1 t.2 = p t.1 t.2

private theorem eqTest [Fintype E] {G : TaggedGraph s V E} {f : V ↪ Fin n}
    {p : Draw s n} (h : tests G f p) (q : Draw s n) :
    tests G f q ↔ agrees (coords G f) p q := by
  constructor
  · intro hq t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    exact (hq a ((inPos G _).mp ha)).trans (h a ((inPos G _).mp ha)).symm
  · intro hq a ha
    exact (hq (port G f a) (mem_image_of_mem _ ((inPos G _).mpr ha))).trans (h a ha)

private noncomputable def col (S : Finset (Fin s × Fin n)) (i : Fin s) :=
  univ.filter (fun x : Fin n => (i,x) ∈ S)

private theorem colsum (S : Finset (Fin s × Fin n)) :
    ∑ i, (col S i).card = S.card := by
  have h (i : Fin s) : (col S i).card = (S.filter (fun x => x.1 = i)).card := by
    refine card_bij (fun x _ => (i,x)) ?_ ?_ ?_
    · exact fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).2,rfl⟩
    · exact fun _ _ _ _ e => congrArg Prod.snd e
    · rintro ⟨j,x⟩ he
      obtain ⟨hj,hj'⟩ := mem_filter.mp he
      change j = i at hj'
      subst j
      exact ⟨x,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
  simp only [h]
  simpa using sum_card_fiberwise_eq_card_filter S univ Prod.fst

private noncomputable def ways (S : Finset (Fin s × Fin n)) : ℕ :=
  ∏ i, n.descFactorial (col S i).card

-- Count independent permutations with prescribed values, then bound the falling factorials.
private theorem agreeFormula (S : Finset (Fin s × Fin n)) (p : Draw s n) :
    (univ.filter (agrees S p)).card * ways S = Fintype.card (Draw s n) := by
  let T (j : Fin s) := univ.filter (fun r : Perm (Fin n) => ∀ x ∈ col S j, r x = p j x)
  have he : univ.filter (agrees S p) = Fintype.piFinset T := by
    ext q
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,T]
    constructor
    · exact fun h i x hx => h (i,x) (mem_filter.mp hx).2
    · rintro h ⟨i,x⟩ hx
      exact h i x (mem_filter.mpr ⟨mem_univ _,hx⟩)
  rw [he,Fintype.card_piFinset,ways,← prod_mul_distrib,Fintype.card_pi]
  apply prod_congr rfl
  intro i _
  unfold T
  have ht : (univ.filter (fun r : Perm (Fin n) => ∀ x ∈ col S i, r x = p i x)).card =
      (Fintype.card (Fin n)-(col S i).card).factorial  := by
    refine Eq.trans ?_ (countPermutationsAgree (col S i) (p i))
    congr 1
    ext x
    simp
  rw [ht,Fintype.card_perm,Fintype.card_fin,
    Nat.factorial_mul_descFactorial]
  simpa using card_le_univ (col S i)


private theorem waysLow {k : ℕ} (S : Finset (Fin s × Fin n)) (hk : S.card ≤ k) :
    (n-k) ^ S.card ≤ ways S := by
  rw [← colsum S,← prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro i hi
  have he : (col S i).card ≤ k := by
    rw [← colsum S] at hk
    exact (single_le_sum (f:=fun j => (col S j).card) (fun _ _ => Nat.zero_le _) hi).trans hk
  apply le_trans _ (Nat.pow_sub_le_descFactorial n _)
  exact Nat.pow_le_pow_left (by omega) _

private theorem waysHigh (S : Finset (Fin s × Fin n)) : ways S ≤ n ^ S.card := by
  rw [← colsum S,← prod_pow_eq_pow_sum]
  exact prod_le_prod fun i _ => Nat.descFactorial_le_pow n _

private noncomputable def err (k n : ℕ) : ℝ := (k:ℝ)^2 / n

private theorem errSmall {k : ℕ} (hn : 0 < n) (hk : 2*k^2 ≤ n) :
    err k n ≤ 1/2 := by
  have h : 2*(k:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast hk
  unfold err
  rw [div_le_iff₀ (by positivity : (0:ℝ)<n)]
  linarith

private theorem bern {k t : ℕ} (hn : 0 < n) (hk : 2*k^2 ≤ n) (ht : t ≤ k) :
    (1 - err k n) * (n:ℝ)^t ≤ ((n-k:ℕ) : ℝ)^t := by
  have hl : k ≤ n := by nlinarith
  have hf : (k:ℝ) ≤ n := by exact_mod_cast hl
  have ht' : (t:ℝ) ≤ k := by exact_mod_cast ht
  have hpos : (0:ℝ) < n := by positivity
  have hh := one_add_mul_le_pow (a:=-((k:ℝ)/n)) (by
    have : (k:ℝ)/n ≤ 1 := (div_le_one hpos).mpr hf
    linarith) t
  rw [Nat.cast_sub hl]
  calc
    _ ≤ (1+(t:ℝ) * -((k:ℝ)/n)) * (n:ℝ)^t := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold err
        rw [mul_neg,← mul_div_assoc,← sub_eq_add_neg]
        exact sub_le_sub_left (div_le_div_of_nonneg_right (by nlinarith) hpos.le) _
    _ ≤ (1 + -((k:ℝ)/n))^t * (n:ℝ)^t := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; field_simp; ring


private noncomputable def chance (A : Draw s n → Prop) : ℝ :=
  ((univ.filter A).card : ℝ) / Fintype.card (Draw s n)

private theorem chancePos (A : Draw s n → Prop) : 0 ≤ chance A := by
  unfold chance
  positivity

private theorem agreeOne (S : Finset (Fin s × Fin n)) (p : Draw s n) :
    chance (agrees S p) * ways S = 1 := by
  unfold chance
  rw [div_mul_eq_mul_div,← Nat.cast_mul,agreeFormula,div_self]
  exact_mod_cast Fintype.card_ne_zero

private theorem agreeLo (S : Finset (Fin s × Fin n)) (p : Draw s n) :
    1 ≤ chance (agrees S p) * (n:ℝ)^S.card := by
  have ht : (ways S:ℝ) ≤ (n:ℝ)^S.card := by exact_mod_cast waysHigh S
  exact (agreeOne S p).ge.trans (mul_le_mul_of_nonneg_left ht (chancePos _))

private theorem agreeHi {k t : ℕ} (S : Finset (Fin s × Fin n)) (p : Draw s n)
    (hn : 0 < n) (hk : 2*k^2 ≤ n) (ht : t ≤ S.card) (hu : S.card ≤ k) :
    chance (agrees S p) * (n:ℝ)^t ≤ 1 + 2*err k n := by
  have hq := errSmall hn hk
  have hpos : 0 < 1 - err k n := by linarith
  have hb := (bern hn hk hu).trans (show ((n-k:ℕ):ℝ)^S.card ≤ (ways S:ℝ) by
    exact_mod_cast waysLow S hu)
  have he : (n:ℝ)^t ≤ (n:ℝ)^S.card := pow_le_pow_right₀ (by exact_mod_cast hn) ht
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = chance (agrees S p) * ((1 - err k n) * (n:ℝ)^t) := by ring
    _ ≤ chance (agrees S p) * ways S :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left he hpos.le).trans hb) (chancePos _)
    _ = 1 := agreeOne S p
    _ ≤ _ := by
      have he : 0 ≤ err k n := by unfold err; positivity
      nlinarith

private theorem chanceSum {I : Type} [Fintype I] (A : I → Draw s n → Prop) :
    (∑ p : Draw s n, ((univ.filter (fun i : I => A i p)).card:ℝ)) /
      Fintype.card (Draw s n) = ∑ i : I, chance (A i) := by
  unfold chance
  simp_rw [← sum_boole]
  rw [sum_comm,sum_div]

private theorem meanBounds {k r : ℕ} (G : TaggedGraph s (Fin v) (Fin e))
    (rg : rigid G) (hr : pairs G = v+r) (hk : pairs G ≤ k) (hn : 0 < n) (hl : 2*k^2 ≤ n) :
    1 - err k n ≤ expectedTangleCount G n * (n:ℝ)^r ∧
    expectedTangleCount G n * (n:ℝ)^r ≤ 1 + 2*err k n := by
  have ha (f : Fin v ↪ Fin n) :
      1 ≤ chance (tests G f) * (n:ℝ)^(v+r) ∧
      chance (tests G f) * (n:ℝ)^(v+r) ≤ 1+2*err k n := by
    obtain ⟨p,hp⟩ := feasible rg f
    have eq : tests G f = agrees (coords G f) p := funext fun q => propext (eqTest hp q)
    rw [eq,← hr,← coordCount rg f]
    exact ⟨agreeLo _ _,agreeHi _ _ hn hl le_rfl ((coordCount rg f).le.trans hk)⟩
  have hsum : expectedTangleCount G n = ∑ f : Fin v ↪ Fin n, chance (tests G f) := by
    unfold expectedTangleCount
    simp_rw [singleCount rg]
    exact chanceSum (fun f : Fin v ↪ Fin n => tests G f)
  have hc : Fintype.card (Fin v ↪ Fin n) = n.descFactorial v := by
    simp [Fintype.card_embedding_eq]
  have hp : 0 < (n:ℝ)^v := by positivity
  have he : 0 ≤ 1 + 2*err k n := by unfold err; positivity
  have hb : (1 - err k n) * (n:ℝ)^v ≤ (n.descFactorial v:ℝ) := by
    have h : v ≤ k := by omega
    apply (bern hn hl h).trans
    exact_mod_cast (Nat.pow_le_pow_left (show n-k ≤ n+1-v by omega) v).trans
      (Nat.pow_sub_le_descFactorial _ _)
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [hsum, mul_assoc,← pow_add,add_comm r,sum_mul]
    have hh := sum_le_sum (s:=univ) (fun f _ => (ha f).1)
    simp only [sum_const,card_univ, nsmul_eq_mul,mul_one,hc] at hh
    exact hb.trans hh
  · apply le_of_mul_le_mul_right _ hp
    rw [hsum,mul_assoc,← pow_add,add_comm r,sum_mul]
    have hh := sum_le_sum (s:=univ) (fun f _ => (ha f).2)
    simp only [sum_const,card_univ,nsmul_eq_mul,hc] at hh
    rw [mul_comm (1 + 2 * err k n)]
    exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow n v) he)


private noncomputable def linked (G : PairedGraph V E) : Prop :=
  ∀ (B : V → Prop), (∀ a : E, B (G.source a) ↔ B (G.target a)) →
    ∀ x y, B x ↔ B y

private theorem linkedOf {G : PairedGraph V E} (h : G.connected) : linked G := by
  obtain ⟨z,h⟩ := h
  intro B he x y
  have h' (t : V) : B z ↔ B t := by
    have hh := h t
    induction hh with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨a,rfl,rfl⟩ := step
      exact ih.trans (he a)
  exact (h' x).symm.trans (h' y)

private noncomputable def linkedPart (G : PairedGraph (Fin v) (Fin e)) (P : PruningState v e) : Prop :=
  ∀ (B : Fin v → Prop), (∀ a ∈ P.2, B (G.source a) ↔ B (G.target a)) →
    ∀ x ∈ P.1, ∀ y ∈ P.1, B x ↔ B y

private theorem noSelfFlip (G : TaggedGraph s V E) (a : E) : G.opposite a ≠ a := by
  intro he
  have h := flipBit G a
  rw [he] at h
  cases (G.tag a).2 <;> simp_all

-- Each leaf step preserves connectedness and the difference between edge and vertex counts.
private theorem afterPrune (G : TaggedGraph s (Fin v) (Fin e))
    (hc : G.toPairedGraph.connected) {P : PruningState v e}
    (h : Relation.ReflTransGen (isPruningStep G.toPairedGraph) (univ,univ) P) :
    validPruningState G.toPairedGraph P ∧ linkedPart G.toPairedGraph P ∧
      P.1.Nonempty ∧ P.2.card + 2*v = e + 2*P.1.card := by
  induction h with
  | refl =>
    refine ⟨fun _ _ => ⟨mem_univ _,mem_univ _⟩,?_,⟨hc.choose,mem_univ _⟩,by simp⟩
    exact fun B h x _ y _ => linkedOf hc B (fun a => h a (mem_univ _)) x y
  | @tail P Q _ step ih =>
    obtain ⟨hv,hl,_,hn⟩ := ih
    obtain ⟨x,hx,a,ha,rfl⟩ := step
    have hleaf (b : Fin e) : b ∈ P.2 ∧ G.source b = x ↔ b = a := by
      have : b ∈ pruneOutgoing G.toPairedGraph P x ↔ b = a := by rw [ha,mem_singleton]
      simpa [pruneOutgoing] using this
    obtain ⟨hpa,hs⟩ := (hleaf a).mpr rfl
    have hop := (hv a hpa).2
    have ht : G.source (G.opposite a) ≠ x := fun e => noSelfFlip G a ((hleaf _).mp ⟨hop,e⟩)
    have hu : G.source (G.opposite a) ∈ P.1.erase x :=
      mem_erase.mpr ⟨ht,(hv _ hop).1⟩
    let S := (P.2.erase a).erase (G.opposite a)
    have hnex (b : Fin e) (hb : b ∈ S) : b ∈ P.2 ∧ G.source b ≠ x ∧
        G.source (G.opposite b) ≠ x ∧ G.opposite b ∈ S := by
      obtain ⟨hba,hb⟩ := mem_erase.mp hb
      obtain ⟨hb',hb⟩ := mem_erase.mp hb
      have hbo : G.opposite b ≠ a := by
        intro he
        exact hba ((G.opposite_involutive b).symm.trans (congrArg G.opposite he))
      have hbo' := (hv b hb).2
      exact ⟨hb,fun e => hb' ((hleaf _).mp ⟨hb,e⟩),
        fun e => hbo ((hleaf _).mp ⟨hbo',e⟩),mem_erase.mpr
          ⟨fun e => hb' (G.opposite_involutive.injective e),mem_erase.mpr ⟨hbo,hbo'⟩⟩⟩
    refine ⟨?_,?_,⟨_,hu⟩,?_⟩
    · intro b hb
      have hu' := hnex b hb
      exact ⟨mem_erase.mpr ⟨hu'.2.1,(hv b hu'.1).1⟩,hu'.2.2.2⟩
    · intro B hb y hy z hz
      let D (w : Fin v) : Prop := B (if w = x then G.source (G.opposite a) else w)
      have hd (b : Fin e) (hbp : b ∈ P.2) : D (G.source b) ↔ D (G.target b) := by
        unfold PairedGraph.target
        by_cases hba : b = a
        · subst b; simp [D,hs,ht]
        by_cases hbb : b = G.opposite a
        · subst b; simp [D,G.opposite_involutive a,hs,ht]
        have he : b ∈ S := mem_erase.mpr ⟨hbb,mem_erase.mpr ⟨hba,hbp⟩⟩
        have hj := hnex b he
        simp only [D,ite_eq_right hj.2.1,ite_eq_right hj.2.2.1]
        exact hb b he
      have hy' := mem_erase.mp hy
      have hz' := mem_erase.mp hz
      simpa [D,hy'.1,hz'.1] using hl D hd y hy'.2 z hz'.2
    · have hone := mem_erase.mpr ⟨noSelfFlip G a,hop⟩
      have hx' := card_pos.mpr (show P.1.Nonempty from ⟨x,hx⟩)
      have ht' := card_pos.mpr (show (P.2.erase a).Nonempty from ⟨_,hone⟩)
      rw [card_erase_of_mem hpa] at ht'
      dsimp only
      rw [card_erase_of_mem hone,card_erase_of_mem hpa,card_erase_of_mem hx]
      omega


private noncomputable def fibre [Fintype E] [DecidableEq V] (G : TaggedGraph s V E) (x : V) :=
  univ.filter (fun a : E => G.source a = x)

private theorem atLeastTwo [Fintype V] [DecidableEq V] [Fintype E] (G : TaggedGraph s V E)
    (hc : linked G.toPairedGraph) (hg : Fintype.card V ≤ pairs G)
    (hl : ∀ x, (fibre G x).card ≠ 1) (x : V) : 2 ≤ (fibre G x).card := by
  have hp : 0 < (fibre G x).card := by
    by_contra! h
    have hnone (a : E) : G.source a ≠ x := by
      intro ha
      have hm : a ∈ fibre G x := mem_filter.mpr ⟨mem_univ _,ha⟩
      exact (not_lt_of_ge h) (card_pos.mpr ⟨a,hm⟩)
    have hz (a : E) : G.source a = x ↔ G.target a = x :=
      iff_of_false (hnone _) (hnone _)
    have hempty : IsEmpty E := ⟨fun a => hnone a ((hc (· = x) hz x (G.source a)).mp rfl)⟩
    have he := arcCount G
    have hi : Fintype.card E = 0 := Fintype.card_eq_zero
    have : Nonempty V := ⟨x⟩
    have : 0 < Fintype.card V := Fintype.card_pos
    omega
  have := hl x
  omega

private theorem prunedFacts {G : TaggedGraph s (Fin v) (Fin e)}
    (hg : G.isPermutationTangle) {r : ℕ} (hr : pairs G = v+r)
    {P : PruningState v e} (hp : validPruningState G.toPairedGraph P)
    (hl : fullyPruned G.toPairedGraph P) :
    let H := prunedGraph G P hp
    P.1.Nonempty ∧ rigid H ∧ pairs H = Fintype.card ↥P.1 + r ∧
      linked H.toPairedGraph ∧ ∀ x, 2 ≤ (fibre H x).card := by
  let H := prunedGraph G P hp
  obtain ⟨_,hc,hne,hs⟩ := afterPrune G hg.1 hl.1
  have hh : rigid H := by
    intro a b he ht
    exact Subtype.ext (localRigid hg (congrArg Subtype.val he) ht)
  have he : pairs H = Fintype.card ↥P.1 + r := by
    have ha := arcCount G
    have hb := arcCount H
    rw [Fintype.card_fin] at ha
    rw [Fintype.card_coe] at hb ⊢
    omega
  have hu : linked H.toPairedGraph := by
    intro B h x y
    let C (z : Fin v) := ∃ hz : z ∈ P.1, B ⟨z,hz⟩
    have hes (a : Fin e) (ha : a ∈ P.2) : C (G.source a) ↔ C (G.target a) := by
      constructor
      · rintro ⟨_,h'⟩
        exact ⟨(hp _ (hp _ ha).2).1,(h ⟨a,ha⟩).mp h'⟩
      · rintro ⟨_,h'⟩
        exact ⟨(hp _ ha).1,(h ⟨a,ha⟩).mpr h'⟩
    have ex (z : ↥P.1) : C z.val ↔ B z := ⟨fun h => h.choose_spec, fun h => ⟨z.property,h⟩⟩
    exact (ex x).symm.trans ((hc C hes _ x.property _ y.property).trans (ex y))
  refine ⟨hne,hh,he,hu,atLeastTwo H hu (by omega) ?_⟩
  intro x
  have eq : (fibre H x).card = (pruneOutgoing G.toPairedGraph P x.val).card := by
    refine card_bij (fun a _ => a.val) ?_ ?_ ?_
    · exact fun a ha => mem_filter.mpr ⟨a.property,congrArg Subtype.val (mem_filter.mp ha).2⟩
    · exact fun a _ b _ h => Subtype.ext h
    · intro b hb
      obtain ⟨hh',he'⟩ := mem_filter.mp hb
      exact ⟨⟨b,hh'⟩,mem_filter.mpr ⟨mem_univ _,Subtype.ext he'⟩,rfl⟩
  rw [eq]
  exact hl.2 x.val x.property

-- Any surviving vertex determines the label-preserving embedding of the original graph.
private theorem restrictedBound {G : TaggedGraph s (Fin v) (Fin e)}
    (hc : G.toPairedGraph.connected) {P : PruningState v e}
    (hp : validPruningState G.toPairedGraph P) (hne : P.1.Nonempty)
    (p : Draw s n) : inclusionCount G (taggedPermutationGraph p) ≤
      inclusionCount (prunedGraph G P hp) (taggedPermutationGraph p) := by
  let H := prunedGraph G P hp
  let K := taggedPermutationGraph p
  let cut (i : LabelInclusion G K) : LabelInclusion H K := {
    vertices := ⟨fun x => i.vertices x.val,i.vertices.injective.comp Subtype.val_injective⟩
    arcs := ⟨fun a => i.arcs a.val,i.arcs.injective.comp Subtype.val_injective⟩
    source_comm a := i.source_comm a.val
    opposite_comm a := i.opposite_comm a.val
    label_comm a := i.label_comm a.val }
  apply Nat.card_le_card_of_injective cut
  intro i j hij
  let B (x : Fin v) := i.vertices x = j.vertices x
  have hd (a : Fin e) (h : B (G.source a)) : B (G.target a) := by
    have he : i.arcs a = j.arcs a := by
      apply hostRigid p
      · rw [← i.source_comm,← j.source_comm]; exact h
      · rw [← i.label_comm,← j.label_comm]
    unfold B PairedGraph.target
    rw [i.source_comm,j.source_comm,i.opposite_comm,j.opposite_comm,he]
  have hb (a : Fin e) : B (G.source a) ↔ B (G.target a) := by
    refine ⟨hd a,fun h => ?_⟩
    have := hd (G.opposite a) h
    rwa [PairedGraph.target,G.opposite_involutive a] at this
  obtain ⟨x,hx⟩ := hne
  apply sameInc (hostRigid p)
  exact fun y => (linkedOf hc B hb x y).mp (congrArg (fun k => k.vertices ⟨x,hx⟩) hij)


private noncomputable def land [Fintype V] (f : V ↪ Fin n) := univ.image f
private noncomputable def foot [Fintype E] (G : TaggedGraph s V E) (f : V ↪ Fin n) :=
  univ.image (wire G f)
private noncomputable def viewOf [Fintype V] [Fintype E] (G : TaggedGraph s V E)
    (f : V ↪ Fin n) := (land f,foot G f)

private theorem feet [Fintype E] (G : TaggedGraph s V E) (f : V ↪ Fin n) :
    foot G f = coords G f ×ˢ (univ : Finset Bool) := by
  ext t
  rcases t with ⟨t,b⟩
  rw [mem_product,and_iff_left (mem_univ b)]
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := mem_image.mp h
    have ht : (wire G f a).1 = t := congrArg Prod.fst ha
    rw [← ht]
    cases hbit : (G.tag a).2
    · simp only [wire,hbit,Bool.false_eq_true,ite_false]
      exact mem_image_of_mem _ ((inPos G _).mpr hbit)
    · simp only [wire,hbit,ite_true]
      exact mem_image_of_mem _ ((inPos G _).mpr (by rw [flipBit,hbit]; rfl))
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have hb := (inPos G a).mp ha
    cases b
    · exact mem_image.mpr ⟨a,mem_univ _,by simp [wire,hb]⟩
    · exact mem_image.mpr ⟨G.opposite a,mem_univ _,by rw [flipWire];simp [wire,hb]⟩

private theorem liftAlong {X Y : Type} [Fintype X] [DecidableEq Y]
    (f g : X ↪ Y) (he : univ.image f = univ.image g) :
    ∃ h : X ↪ X, ∀ x, f (h x) = g x := by
  have h (x : X) : ∃ y, f y = g x := by
    have : g x ∈ univ.image f := he.symm ▸ mem_image_of_mem g (mem_univ x)
    obtain ⟨y,_,hy⟩ := mem_image.mp this
    exact ⟨y,hy⟩
  choose w hw using h
  exact ⟨⟨w,fun a b e => g.injective ((hw a).symm.trans ((congrArg f e).trans (hw b)))⟩,hw⟩

private noncomputable def composeInc {G : TaggedGraph s V E}
    {p : Draw s n} (a : LabelInclusion G G) (i : LabelInclusion G (taggedPermutationGraph p)) :
    LabelInclusion G (taggedPermutationGraph p) := {
    vertices := a.vertices.trans i.vertices
    arcs := a.arcs.trans i.arcs
    source_comm b := (congrArg i.vertices (a.source_comm b)).trans (i.source_comm _)
    opposite_comm b := (congrArg i.arcs (a.opposite_comm b)).trans (i.opposite_comm _)
    label_comm b := (a.label_comm b).trans (i.label_comm _) }

private theorem recoverAuto [Fintype V] [Fintype E] {G : TaggedGraph s V E}
    {p : Draw s n} (i j : LabelInclusion G (taggedPermutationGraph p))
    (hv : univ.image i.vertices = univ.image j.vertices)
    (he : univ.image i.arcs = univ.image j.arcs) :
    ∃ a : LabelInclusion G G, a.vertices.trans i.vertices = j.vertices := by
  obtain ⟨f,hf⟩ := liftAlong i.vertices j.vertices hv
  obtain ⟨g,hg⟩ := liftAlong i.arcs j.arcs he
  refine ⟨⟨f,g,?_,?_,?_⟩,?_⟩
  · intro a
    apply i.vertices.injective
    rw [hf,j.source_comm,i.source_comm,hg]
  · intro a
    apply i.arcs.injective
    rw [hg,j.opposite_comm,i.opposite_comm,hg]
  · intro a
    rw [i.label_comm (g a),hg,← j.label_comm]
  · exact Function.Embedding.ext hf


private theorem permImage {A B : Type} [Fintype A] [DecidableEq B] (a : A ↪ A)
    (f : A ↪ B) : univ.image (a.trans f) = univ.image f := by
  ext y
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem f (mem_univ (a x))
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    obtain ⟨z,rfl⟩ := Finite.surjective_of_injective a.injective x
    exact mem_image_of_mem (a.trans f) (mem_univ z)

private noncomputable def places [Fintype V] (G : TaggedGraph s V E) (p : Draw s n) :=
  univ.filter (fun f : V ↪ Fin n => tests G f p)

private theorem memPlace [Fintype V] (G : TaggedGraph s V E) (p : Draw s n)
    (f : V ↪ Fin n) : f ∈ places G p ↔ tests G f p := by simp [places]

-- Two copies with one image differ by a unique automorphism of the pruned tangle.
private theorem familyCount [Fintype V] [Fintype E] {G : TaggedGraph s V E}
    (rg : rigid G) {p : Draw s n} {f : V ↪ Fin n} (hf : f ∈ places G p) :
    ((places G p).filter (fun g => viewOf G g = viewOf G f)).card = inclusionCount G G := by
  let i := toInc rg f p ((memPlace G p _).mp hf)
  let : Fintype (LabelInclusion G G) := Fintype.ofFinite _
  rw [inclusionCount,Nat.card_eq_fintype_card,← card_univ]
  symm
  refine card_bij (fun a _ => a.vertices.trans f) ?_ ?_ ?_
  · intro a _
    let j := composeInc a i
    have ht : tests G (a.vertices.trans f) p := fromInc j
    have hj : toInc rg (a.vertices.trans f) p ht = j := sameInc (hostRigid p) (fun _ => rfl)
    refine mem_filter.mpr ⟨(memPlace G p _).mpr ht,Prod.ext (permImage a.vertices f) ?_⟩
    change univ.image (toInc rg (a.vertices.trans f) p ht).arcs = univ.image i.arcs
    rw [hj]
    exact permImage a.arcs i.arcs
  · intro a _ b _ he
    exact sameInc rg (fun x => f.injective (congrArg (fun z : V ↪ Fin n => z x) he))
  · intro g hg
    obtain ⟨h,h'⟩ := mem_filter.mp hg
    let j := toInc rg g p ((memPlace G p _).mp h)
    obtain ⟨a,ha⟩ := recoverAuto i j (congrArg Prod.fst h'.symm) (congrArg Prod.snd h'.symm)
    exact ⟨a,mem_univ _,ha⟩

private theorem autosPos [Fintype V] [Fintype E] (G : TaggedGraph s V E) :
    0 < inclusionCount G G := by
  let z : LabelInclusion G G :=
    ⟨Function.Embedding.refl _,Function.Embedding.refl _,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  let : Nonempty (LabelInclusion G G) := ⟨z⟩
  exact Nat.card_pos


private noncomputable def apart [Fintype V] [Fintype E] (G : TaggedGraph s V E)
    (z : (V ↪ Fin n) × (V ↪ Fin n)) (p : Draw s n) : Prop :=
  tests G z.1 p ∧ tests G z.2 p ∧ viewOf G z.1 ≠ viewOf G z.2

private noncomputable def duals [Fintype V] [Fintype E] (G : TaggedGraph s V E) (p : Draw s n) :=
  univ.filter (fun z : (V ↪ Fin n) × (V ↪ Fin n) => apart G z p)

-- One full fibre versus its complement counts both orders of every cross pair.
private theorem twoBlocks [Fintype V] [Fintype E] {G : TaggedGraph s V E}
    (rg : rigid G) (p : Draw s n) (hex : (places G p).Nonempty) :
    2*inclusionCount G G * (places G p).card ≤
      2*(inclusionCount G G)^2 + (duals G p).card := by
  obtain ⟨f,hf⟩ := hex
  let S := (places G p).filter (fun g => viewOf G g = viewOf G f)
  let T := places G p \ S
  have hs : S.card = inclusionCount G G := familyCount rg hf
  have ht : T.card + S.card = (places G p).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have hst (x y : V ↪ Fin n) (hx : x ∈ S) (hy : y ∈ T) :
      tests G x p ∧ tests G y p ∧ viewOf G x ≠ viewOf G y := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    obtain ⟨h3,h4⟩ := mem_sdiff.mp hy
    exact ⟨(memPlace _ _ _).mp h1,(memPlace _ _ _).mp h3,
      fun e => h4 (mem_filter.mpr ⟨h3,e.symm.trans h2⟩)⟩
  have hb : (S ×ˢ T) ∪ (T ×ˢ S) ⊆ duals G p := by
    rintro ⟨x,y⟩ h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp h with h|h
    · exact hst x y (mem_product.mp h).1 (mem_product.mp h).2
    · obtain ⟨a,b,c⟩ := hst y x (mem_product.mp h).2 (mem_product.mp h).1
      exact ⟨b,a,Ne.symm c⟩
  have hd : Disjoint (S ×ˢ T) (T ×ˢ S) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp (mem_product.mp b).1).2 (mem_product.mp a).1
  have ha := card_le_card hb
  rw [card_union_of_disjoint hd,card_product,card_product] at ha
  rw [← ht,← hs]
  nlinarith

private theorem incPossible {G : TaggedGraph s V E} (p : Draw s n) :
    G.includes (taggedPermutationGraph p) ↔ Nonempty (LabelInclusion G (taggedPermutationGraph p)) := by
  constructor
  · rintro ⟨f,g,_,h⟩
    exact ⟨⟨f,g,fun a => (h a).2.1,fun a => (h a).2.2.1,fun a => (h a).2.2.2⟩⟩
  · rintro ⟨i⟩
    exact ⟨i.vertices,i.arcs,fun _ => Set.mem_univ _,fun a =>
      ⟨Set.mem_univ _,i.source_comm a,i.opposite_comm a,i.label_comm a⟩⟩

private theorem hitCost {G : TaggedGraph s (Fin v) (Fin e)} {H : TaggedGraph s V E}
    [Fintype V] [Fintype E] (rh : rigid H) (p : Draw s n)
    (hr : inclusionCount G (taggedPermutationGraph p) ≤ inclusionCount H (taggedPermutationGraph p)) :
    2*(inclusionCount H H:ℝ)*(inclusionCount G (taggedPermutationGraph p):ℝ) ≤
    2*(inclusionCount H H:ℝ)^2*(if G.includes (taggedPermutationGraph p) then 1 else 0) +
      (duals H p).card := by
  split
  next h =>
    rw [mul_one]
    have hh : 0 < inclusionCount G (taggedPermutationGraph p) := by
      have := (incPossible p).mp h
      exact Nat.card_pos
    rw [singleCount rh] at hr
    have hn := card_pos.mp (hh.trans_le hr)
    exact_mod_cast (Nat.mul_le_mul_left (2*inclusionCount H H) hr).trans (twoBlocks rh p hn)
  next h =>
    have hi : IsEmpty (LabelInclusion G (taggedPermutationGraph p)) :=
      not_nonempty_iff.mp (mt (incPossible p).mpr h)
    simp [inclusionCount]


private theorem avgBound {G : TaggedGraph s (Fin v) (Fin e)} {H : TaggedGraph s V E}
    [Fintype V] [Fintype E] (rh : rigid H)
    (hr : ∀ p : Draw s n, inclusionCount G (taggedPermutationGraph p) ≤
      inclusionCount H (taggedPermutationGraph p)) :
    2*(inclusionCount H H:ℝ)*expectedTangleCount G n ≤
      2*(inclusionCount H H:ℝ)^2*probabilityContains G n +
        ∑ z : (V ↪ Fin n) × (V ↪ Fin n), chance (apart H z) := by
  have hn : 0 ≤ (Fintype.card (Draw s n) : ℝ) := by positivity
  have hh := sum_le_sum (s:=univ) (fun p _ => hitCost rh p (hr p))
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_boole] at hh
  have hb : probabilityContains G n =
      ((univ.filter (fun p : Draw s n => G.includes (taggedPermutationGraph p))).card : ℝ) /
        Fintype.card (Draw s n) := by
    simp [probabilityContains,uniformOf,Draw]
  rw [hb, expectedTangleCount,← chanceSum (fun z : (V ↪ Fin n) × (V ↪ Fin n) =>
      fun p : Draw s n => apart H z p),← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hh hn


private noncomputable def fresh [Fintype V] (f g : V ↪ Fin n) : Finset V :=
  univ.filter fun x => g x ∉ land f

private theorem memFresh [Fintype V] (f g : V ↪ Fin n) (x : V) :
    x ∈ fresh f g ↔ g x ∉ land f := by simp [fresh]

private theorem newArcs [Fintype V] [DecidableEq V] [Fintype E]
    {G : TaggedGraph s V E} (hd : ∀ x, 2 ≤ (fibre G x).card)
    (U : Finset V) : 2 * U.card ≤ (univ.filter (fun a : E => G.source a ∈ U)).card := by
  rw [← sum_card_fiberwise_eq_card_filter univ U G.source,mul_comm,← smul_eq_mul,
    ← sum_const]
  exact sum_le_sum (fun x _ => hd x)

private theorem unionFoot [Fintype E] (G : TaggedGraph s V E) (f g : V ↪ Fin n) :
    (foot G f ∪ foot G g).card = (coords G f ∪ coords G g).card * 2 := by
  rw [feet,feet,← union_product,card_product,card_univ,Fintype.card_bool]

private theorem sizeFoot [Fintype E] {G : TaggedGraph s V E} (rg : rigid G)
    (f : V ↪ Fin n) : (foot G f).card = pairs G * 2 := by
  rw [feet,card_product,card_univ,Fintype.card_bool,coordCount rg]

private theorem newWire [Fintype V] [Fintype E] {G : TaggedGraph s V E}
    {p : Draw s n} {f g : V ↪ Fin n} (hf : tests G f p) (hg : tests G g p)
    (a : E) (h : G.source a ∈ fresh f g) : wire G g a ∉ foot G f := by
  intro hx
  obtain ⟨b,_,he⟩ := mem_image.mp hx
  apply (memFresh f g _).mp h
  refine mem_image.mpr ⟨G.source b,mem_univ _,?_⟩
  rw [wireSrc G f p hf b,wireSrc G g p hg a,he]

private theorem noMeet [Fintype V] [Fintype E] {G : TaggedGraph s V E}
    (rg : rigid G) {p : Draw s n} {f g : V ↪ Fin n} (hf : tests G f p) (hg : tests G g p)
    (hm : fresh f g = univ) : (coords G f ∪ coords G g).card = 2*pairs G := by
  have hh : Disjoint (foot G f) (foot G g) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz'
    exact newWire hf hg a (by rw [hm]; exact mem_univ _) hz
  have eq := card_union_of_disjoint hh
  rw [unionFoot,sizeFoot rg,sizeFoot rg] at eq
  omega


-- For distinct intersecting images every fresh vertex contributes two outgoing arcs. Equality would exclude all boundary edges, forcing the images to coincide.
private theorem strictMeet [Fintype V] [DecidableEq V] [Fintype E] {G : TaggedGraph s V E}
    (rg : rigid G) (hc : linked G.toPairedGraph) (hd : ∀ x, 2 ≤ (fibre G x).card)
    {p : Draw s n} {f g : V ↪ Fin n} (h : apart G (f,g) p) (hm : fresh f g ≠ univ) :
    pairs G + (fresh f g).card + 1 ≤ (coords G f ∪ coords G g).card := by
  obtain ⟨hf,hg,hne⟩ := h
  let A := univ.filter (fun a : E => G.source a ∈ fresh f g)
  let S := A.image (wire G g)
  have hwi : Function.Injective (wire G g) := (toInc rg g p hg).arcs.injective
  have hst : S ⊆ foot G g := image_mono (wire G g) (filter_subset _ _)
  have hdis : Disjoint (foot G f) S := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz'
    exact newWire hf hg a (mem_filter.mp ha).2 hz
  have hdif : foot G f ∪ S ⊂ foot G f ∪ foot G g := by
    refine ⟨union_subset_union (Subset.refl _) hst,?_⟩
    intro hsub
    have close (a : E) (ha : G.source a ∈ fresh f g) : G.target a ∈ fresh f g := by
      have hw : wire G g (G.opposite a) ∈ foot G f ∪ S :=
        hsub (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
      rcases mem_union.mp hw with h1|h2
      · obtain ⟨b,_,hb⟩ := mem_image.mp h1
        exfalso
        apply newWire hf hg a ha
        refine mem_image.mpr ⟨G.opposite b,mem_univ _,?_⟩
        rw [flipWire,hb,flipWire]
        simp
      · obtain ⟨b,hb,he⟩ := mem_image.mp h2
        have hbo := hwi he
        rw [hbo] at hb
        exact (mem_filter.mp hb).2
    have closed (a : E) : G.source a ∈ fresh f g ↔ G.target a ∈ fresh f g := by
      refine ⟨close a,fun h' => ?_⟩
      have := close (G.opposite a) h'
      rwa [PairedGraph.target,G.opposite_involutive a] at this
    have empty (x : V) : x ∉ fresh f g := by
      intro hx
      apply hm
      exact eq_univ_iff_forall.mpr (fun y => (hc (· ∈ fresh f g) closed x y).mp hx)
    have lands : land g ⊆ land f := by
      intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact Classical.byContradiction (fun he => empty x ((memFresh f g x).mpr he))
    have sub : foot G g ⊆ foot G f := by
      intro z hz
      rcases mem_union.mp (hsub (mem_union_right _ hz)) with h'|h'
      · exact h'
      · obtain ⟨a,ha,_⟩ := mem_image.mp h'
        exact (empty (G.source a) (mem_filter.mp ha).2).elim
    apply hne
    symm
    apply Prod.ext
    · exact eq_of_subset_of_card_le lands (by
        simp [viewOf,land,card_image_of_injective _ f.injective,card_image_of_injective _ g.injective])
    · exact eq_of_subset_of_card_le sub (by simp [viewOf,sizeFoot rg])
  have hh := card_lt_card hdif
  have ha : 2*(fresh f g).card ≤ A.card := newArcs hd _
  have hw : S.card = A.card := card_image_of_injective _ hwi
  rw [card_union_of_disjoint hdis,hw,sizeFoot rg,unionFoot] at hh
  omega


private theorem jointHi [Fintype V] [Fintype E] {G : TaggedGraph s V E}
    (rg : rigid G) {k t : ℕ} (f g : V ↪ Fin n) (hn : 0 < n)
    (hk : 2*k^2 ≤ n) (hu : 2*pairs G ≤ k)
    (hh : ∀ p : Draw s n, apart G (f,g) p → t ≤ (coords G f ∪ coords G g).card) :
    chance (apart G (f,g)) * (n:ℝ)^t ≤ 1 + 2 * err k n := by
  by_cases hb : ∃ p, apart G (f,g) p
  · obtain ⟨p,h⟩ := hb
    have he : apart G (f,g) = agrees (coords G f ∪ coords G g) p := by
      funext q
      apply propext
      change (tests G f q ∧ tests G g q ∧ viewOf G f ≠ viewOf G g) ↔ _
      rw [eqTest h.1 q,eqTest h.2.1 q]
      constructor
      · rintro ⟨h1,h2,_⟩ x hx
        exact (mem_union.mp hx).elim (h1 x) (h2 x)
      · exact fun hq => ⟨fun x hx => hq x (mem_union_left _ hx),
          fun x hx => hq x (mem_union_right _ hx),h.2.2⟩
    rw [he]
    apply agreeHi _ _ hn hk (hh p h)
    have := card_union_le (coords G f) (coords G g)
    rw [coordCount rg,coordCount rg] at this
    omega
  · have hz : univ.filter (apart G (f,g)) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun p hp => hb ⟨p,(mem_filter.mp hp).2⟩
    rw [chance,hz]
    simp only [card_empty,Nat.cast_zero,zero_div,zero_mul]
    unfold err
    positivity


private noncomputable def patterns (v : ℕ) : ℕ := (v+1)^v

private noncomputable def overlapTag (f g : V ↪ Fin n) (x : V) : Option V :=
  if h : ∃ y, f y = g x then some h.choose else none

private theorem tagReal [Fintype V] (f g : V ↪ Fin n) (x : V) (hx : x ∉ fresh f g) :
    Option.map f (overlapTag f g x) = some (g x) := by
  have h : g x ∈ land f := by
    by_contra h'
    exact hx ((memFresh f g x).mpr h')
  obtain ⟨y,_,hy⟩ := mem_image.mp h
  have hh : ∃ y, f y = g x := ⟨y,hy⟩
  rw [overlapTag,dite_eq_left hh,Option.map_some,hh.choose_spec]

private noncomputable def bucket [Fintype V] [DecidableEq V] (f : V ↪ Fin n) (U : Finset V) :=
  univ.filter (fun g : V ↪ Fin n => fresh f g = U)

-- Encode the fresh vertices freely and use old preimages on the remaining vertices.
private theorem bucketCount [Fintype V] [DecidableEq V] (f : V ↪ Fin n) (U : Finset V) :
    (bucket f U).card ≤ n^U.card * patterns (Fintype.card V) := by
  let enc (g : V ↪ Fin n) : (↥U → Fin n) × (V → Option V) :=
    (fun x => g x.val,overlapTag f g)
  have hh : Set.InjOn enc ↑(bucket f U) := by
    intro a ha b hb he
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hb).2
    apply Function.Embedding.ext
    intro x
    by_cases hx : x ∈ U
    · exact congrArg (fun t : (↥U → Fin n) × (V → Option V) => t.1 ⟨x,hx⟩) he
    · have heq : overlapTag f a x = overlapTag f b x :=
        congrArg (fun t : (↥U → Fin n) × (V → Option V) => t.2 x) he
      apply Option.some.inj
      rw [← tagReal f a x (by rwa [h1]),← tagReal f b x (by rwa [h2]),heq]
  have hb := (card_image_iff.mpr hh).symm.le.trans (card_le_univ _)
  simpa [Fintype.card_prod,Fintype.card_fun,patterns] using hb

private theorem allMaps [Fintype V] :
    Fintype.card (V ↪ Fin n) ≤ n^Fintype.card V := by
  rw [Fintype.card_embedding_eq,Fintype.card_fin]
  exact Nat.descFactorial_le_pow _ _


private theorem groupEstimate {I : Type} {d t m : ℕ} (T : Finset I)
    (F : I → ℝ) (B : ℝ) (hb : 0 ≤ B) (hn : 0 < n) (h : T.card ≤ n^d * m)
    (he : ∀ i ∈ T, F i * (n:ℝ)^(d+t) ≤ B) :
    (∑ i ∈ T, F i) ≤ m*B/(n:ℝ)^t := by
  have hp : 0 < (n:ℝ)^d := by positivity
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)^t)]
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,← pow_add,add_comm t d,sum_mul]
  have hh := sum_le_card_nsmul T (fun i => F i * (n:ℝ)^(d+t)) B he
  rw [nsmul_eq_mul] at hh
  apply hh.trans
  have hc : (T.card:ℝ) ≤ (n:ℝ)^d * m := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_right hc hb).trans_eq (by ring)

private theorem bucketBound [Fintype V] [DecidableEq V] [Fintype E] {G : TaggedGraph s V E}
    (rg : rigid G) (hc : linked G.toPairedGraph) (hd : ∀ x, 2 ≤ (fibre G x).card)
    {k r : ℕ} (hr : pairs G = Fintype.card V + r) (hn : 0 < n)
    (hk : 2*k^2 ≤ n) (hu : 2*pairs G ≤ k) (f : V ↪ Fin n) (U : Finset V) :
    (∑ g ∈ bucket f U, chance (apart G (f,g))) ≤
      (if U = univ then (1 + 2*err k n)/(n:ℝ)^(Fintype.card V + 2*r) else 0)
        + (patterns (Fintype.card V) : ℝ)*2/(n:ℝ)^(Fintype.card V + (r+1)) := by
  by_cases he : U = univ
  · rw [ite_eq_left he]
    apply le_add_of_le_of_nonneg _ (by positivity)
    have hb : (bucket f U).card ≤ n^Fintype.card V * 1 := by
      rw [mul_one];exact (card_le_univ _).trans allMaps
    have hi := groupEstimate (t:=Fintype.card V + 2*r)
      (bucket f U) (fun g => chance (apart G (f,g))) (1 + 2*err k n)
      (by unfold err; positivity) hn hb
    rw [Nat.cast_one,one_mul] at hi
    apply hi
    intro g hg
    apply jointHi rg f g hn hk hu
    intro p hp
    rw [noMeet rg hp.1 hp.2.1 ((mem_filter.mp hg).2.trans he)]
    omega
  · rw [ite_eq_right he,zero_add]
    apply groupEstimate _ _ _ (by norm_num) hn (bucketCount f U)
    intro g hg
    apply le_trans _ (show 1 + 2*err k n ≤ 2 by linarith [errSmall hn hk])
    apply jointHi rg f g hn hk hu
    intro p hp
    have hg' : fresh f g = U := (mem_filter.mp hg).2
    have ht := strictMeet rg hc hd hp (fun h => he (hg'.symm.trans h))
    rw [hg'] at ht
    omega


private noncomputable def constantPart (v : ℕ) : ℝ :=
  (2:ℝ)^v * patterns v * 2

-- Separate the disjoint term with its exact leading coefficient from the intersecting terms.
private theorem allBuckets [Fintype V] [DecidableEq V] [Fintype E] {G : TaggedGraph s V E}
    (rg : rigid G) (hc : linked G.toPairedGraph) (hd : ∀ x, 2 ≤ (fibre G x).card)
    {k r : ℕ} (hr : pairs G = Fintype.card V + r) (hn : 0 < n)
    (hk : 2*k^2 ≤ n) (hu : 2*pairs G ≤ k) :
    (∑ z : (V ↪ Fin n) × (V ↪ Fin n), chance (apart G z)) ≤
      (1 + 2*err k n)/(n:ℝ)^(2*r) + constantPart (Fintype.card V)/(n:ℝ)^(r+1) := by
  let B := (1 + 2*err k n)/(n:ℝ)^(2*r) + constantPart (Fintype.card V)/(n:ℝ)^(r+1)
  have hb : 0 ≤ B := by unfold B err constantPart; positivity
  have hcard : (univ : Finset (V ↪ Fin n)).card ≤ n^Fintype.card V * 1 := by
    rw [card_univ,mul_one]; exact allMaps
  rw [Fintype.sum_prod_type]
  have hh := groupEstimate (t:=0)
    univ (fun f : V ↪ Fin n => ∑ g : V ↪ Fin n, chance (apart G (f,g))) B hb hn hcard
  simp only [add_zero,Nat.cast_one,one_mul,pow_zero,div_one] at hh
  apply hh
  intro f _
  have hv := sum_le_sum (s:=univ) (fun U _ => bucketBound rg hc hd hr hn hk hu f U)
  unfold bucket at hv
  rw [sum_fiberwise, sum_add_distrib] at hv
  simp only [sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,Fintype.card_finset,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hv
  apply (mul_le_mul_of_nonneg_right hv (show 0 ≤ (n:ℝ)^Fintype.card V by positivity)).trans
  unfold B constantPart
  rw [pow_add, pow_add _ (Fintype.card V)]
  have hp : 0 < (n:ℝ) := by positivity
  apply le_of_eq
  field_simp


private theorem extractEstimates {x m y p c b A : ℝ}
    (hx : 1 ≤ x) (hy : 0 < y) (hc : 0 < c) (hb : 0 ≤ b) (_ha : 0 ≤ A)
    (lo : 1 - b/y ≤ m*x) (hi : m*x ≤ 1 + 2*(b/y))
    (pr : 2*c*m ≤ 2*c^2*p + ((1 + 2*(b/y))/x^2 + A/(x*y))) :
    |m - 1/x| ≤ (1+2*b)/(x*y) ∧
    1/(c*x) - 1/(2*c^2*x^2) - ((2*c*b + 2*b + A + 1)/(2*c^2))/(x*y) ≤ p := by
  have xp : 0 < x := by linarith
  have hl : y-b ≤ m*x*y := by
    have := mul_le_mul_of_nonneg_right lo hy.le
    rwa [sub_mul,div_mul_cancel₀ _ hy.ne',one_mul] at this
  have hu : m*x*y ≤ y+2*b := by
    have := mul_le_mul_of_nonneg_right hi hy.le
    rwa [add_mul,one_mul,mul_assoc 2,div_mul_cancel₀ _ hy.ne'] at this
  constructor
  · rw [abs_sub_le_iff]
    constructor <;> field_simp <;> linarith
  · have hk : 2*c*m*x^2*y ≤ 2*c^2*p*x^2*y + y + 2*b + A*x := by
      have := mul_le_mul_of_nonneg_right pr (show 0 ≤ x^2*y by positivity)
      convert this using 1
      · ring
      · field_simp
        ring
    have h1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*c*x by positivity)
    have h2 := mul_le_mul_of_nonneg_left hx hb
    field_simp
    linarith

theorem solution : Audit.A9224.claim_28 := by
  intro s v e G _ hg ho P hp hl
  let r := G.toPairedGraph.order.toNat
  have hr : pairs G = v + r := by
    have he := ordPairs G
    rw [Fintype.card_fin] at he
    unfold r
    omega
  let H := prunedGraph G P hp
  obtain ⟨hne,rh,hc,hlink,hd⟩ := prunedFacts hg hr hp hl
  let k := 2*pairs H + pairs G
  let c : ℝ := inclusionCount H H
  let b : ℝ := (k:ℝ)^2
  let A := constantPart (Fintype.card ↥P.1)
  have hb : 0 ≤ b := by unfold b; positivity
  have hc' : 0 < c := by unfold c; exact_mod_cast autosPos H
  have ha : 0 ≤ A := by unfold A constantPart; positivity
  refine ⟨1+2*b,(2*c*b + 2*b + A + 1)/(2*c^2),by positivity,by positivity,2*k^2,?_⟩
  intro n hn hn'
  have hm := meanBounds G (r:=r) (k:=k) (localRigid hg) hr (by unfold k;omega) hn hn'
  have he := avgBound (H:=H) rh (n:=n) (restrictedBound hg.1 hp hne)
  have hpairs := allBuckets (G:=H) rh hlink hd hc hn hn' (by unfold k;omega)
  have hprob := he.trans (add_le_add_right hpairs _)
  have hz : G.toPairedGraph.order = (r:ℤ) := (Int.toNat_of_nonneg ho).symm
  have hy : 0 < (n:ℝ) := by positivity
  have hx : 1 ≤ (n:ℝ)^r := one_le_pow₀ (by exact_mod_cast hn)
  rw [hz,zpow_natCast,zpow_add₀ hy.ne',zpow_natCast,zpow_one,
    mul_comm 2 (r:ℤ),zpow_mul,zpow_natCast]
  rw [mul_comm 2 r,pow_mul,pow_succ] at hprob
  exact extractEstimates hx hy hc' hb ha hm.1 hm.2 hprob

end Sub.S11077
