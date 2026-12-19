import Mathlib
import Audit.A4030
import Audit.A4030s84

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8113

open Polynomial Audit.A4030 Audit.A4030s84

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {D : Finset K} {k : ℕ}

omit [Fintype K] in
theorem belowDegree {p : K[X]} (hk : 0 < k) :
    p.natDegree < k ↔ p.degree < (k : WithBot ℕ) := by
  by_cases z : p = 0
  · simp [z,hk]
  exact natDegree_lt_iff_degree_lt z

omit [Fintype K] in
theorem sameDifference (D : Finset K) (a b : K[X]) :
    hamRS D (evalRS D a) (evalRS D b) = mismatches D a b := by
  classical
  unfold hamRS mismatches
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact and_congr_right fun hx => by rw [extEvalRS _ hx,extEvalRS _ hx]

omit [Fintype K] in
theorem translateLeast (hk : 0 < k) (u : K[X]) :
    deepRS D k (evalRS D u) ↔ deep D k u := by
  let A : Set ℕ := {m | ∃ f : K[X], f.natDegree < k ∧ mismatches D u f = m}
  have eq : distRS D k (evalRS D u) = sInf A := by
    unfold distRS
    apply congrArg sInf
    ext t
    constructor
    · rintro ⟨_,⟨f,hf,rfl⟩,e⟩
      exact ⟨f,(belowDegree hk).mpr hf,(sameDifference D u f).symm.trans e⟩
    rintro ⟨f,hf,e⟩
    exact ⟨_,⟨f,(belowDegree hk).mp hf,rfl⟩,(sameDifference D u f).trans e⟩
  have m : sInf A ∈ A := Nat.sInf_mem ⟨_,0,by simp [hk],rfl⟩
  rw [deepRS,eq]
  constructor
  · intro h
    exact ⟨h ▸ m,fun _ h' => h ▸ Nat.sInf_le h'⟩
  intro h
  exact le_antisymm (Nat.sInf_le h.1) (h.2 m)

theorem bridgeWord (hk : 0 < k) (u : ↥D → K) :
    deepRS D k u ↔ deep D k (polyRS D u) := by
  rw [← translateLeast hk,evalPolyRS]

variable {L : Type} [Field L] [DecidableEq L] [Fintype L]

theorem cardNonzero (K : Type) [Field K] [DecidableEq K] [Fintype K] :
    (nzS K).card = Fintype.card K - 1 := by simp [nzS,fullS]

omit [DecidableEq K] [Fintype K] [DecidableEq L] [Fintype L] in
theorem transportDegree (e : K ≃+* L) (p : K[X]) :
    (p.map e.toRingHom).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective e.injective p

theorem transportMismatches (e : K ≃+* L) (u f : K[X]) :
    mismatches (nzS K) u f =
      mismatches (nzS L) (u.map e.toRingHom) (f.map e.toRingHom) := by
  classical
  unfold mismatches
  have relate (x : K) :
      ((e x) ∈ nzS L ∧ (u.map e.toRingHom).eval (e x) ≠ (f.map e.toRingHom).eval (e x)) ↔
      (x ∈ nzS K ∧ u.eval x ≠ f.eval x) := by
    have ev (p : K[X]) : (p.map e.toRingHom).eval (e x) = e (p.eval x) :=
      eval_map_apply e.toRingHom x
    rw [ev,ev]
    simp [nzS,fullS]
  refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact (relate x).mpr hx
  intro y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  refine ⟨x,?_,rfl⟩
  simp only [Finset.mem_filter] at hy ⊢
  exact (relate x).mp hy

omit [DecidableEq K] [Fintype K] [DecidableEq L] [Fintype L] in
theorem transportRoundtrip (e : K ≃+* L) (p : K[X]) :
    (p.map e.toRingHom).map e.symm.toRingHom = p := by
  rw [Polynomial.map_map]
  have eq : e.symm.toRingHom.comp e.toRingHom = RingHom.id K :=
    RingHom.ext fun x => e.symm_apply_apply x
  rw [eq,Polynomial.map_id]

theorem sameFieldProperty (e : K ≃+* L) (u : K[X]) :
    deep (nzS K) k u ↔ deep (nzS L) k (u.map e.toRingHom) := by
  have sets : {t : ℕ | ∃ f : K[X], f.natDegree < k ∧ mismatches (nzS K) u f = t} =
      {t : ℕ | ∃ f : L[X], f.natDegree < k ∧ mismatches (nzS L) (u.map e.toRingHom) f = t} := by
    ext t
    constructor
    · rintro ⟨f,hf,h⟩
      exact ⟨_,(transportDegree e f).trans_lt hf,(transportMismatches e u f).symm.trans h⟩
    rintro ⟨f,hf,h⟩
    have q := transportMismatches e.symm (u.map e.toRingHom) f
    rw [transportRoundtrip] at q
    exact ⟨_,(transportDegree e.symm f).trans_lt hf,q.symm.trans h⟩
  rw [deep,deep,sets,cardNonzero,cardNonzero,Fintype.card_congr e.toEquiv]

def classified (K : Type) [Field K] [DecidableEq K] [Fintype K] (k : ℕ) :=
  ∀ p : K[X], k ≤ p.natDegree → p.natDegree < Fintype.card K - 1 →
    (deep (nzS K) k p ↔ p.natDegree = k)

theorem sameClassification (hk : 1 ≤ k) (short : k < Fintype.card K - 1) :
    cmRS K k ↔ classified K k := by
  have cap : k < (nzS K).card := by rwa [cardNonzero]
  constructor
  · intro cm p lo hi
    have nz : p ≠ 0 := by intro h;rw [h,natDegree_zero] at lo;omega
    have less := (natDegree_lt_iff_degree_lt nz).mp
      (show p.natDegree < (nzS K).card by rwa [cardNonzero])
    have e := cm (evalRS (nzS K) p)
    rwa [polyEvalRS less,degree_eq_iff_natDegree_eq nz,translateLeast hk] at e
  intro cls u
  have small := degRS (nzS K) u
  let f := polyRS (nzS K) u
  by_cases low : f.degree < (k : WithBot ℕ)
  · have nd : ¬deepRS (nzS K) k u := by
      rw [bridgeWord hk]
      intro h
      have l : (nzS K).card - k ≤ 0 :=
        h.2 (show 0 ∈ {t : ℕ | ∃ p : K[X], p.natDegree < k ∧ mismatches (nzS K) f p = t}
          from ⟨f,(belowDegree hk).mpr low,by simp [mismatches]⟩)
      omega
    exact iff_of_false nd low.ne
  have lb := not_lt.mp low
  have nz : f ≠ 0 := by intro e;rw [e,degree_zero] at lb;simp at lb
  have h := cls f (not_lt.mp (mt (belowDegree hk).mp low))
    (by rw [← cardNonzero K];exact (natDegree_lt_iff_degree_lt nz).mpr small)
  exact (bridgeWord hk u).trans (h.trans (degree_eq_iff_natDegree_eq nz).symm)

theorem classificationInvariant (e : K ≃+* L) (h : classified K k) : classified L k := by
  intro f lo hi
  have d := transportDegree e.symm f
  have c := Fintype.card_congr e.toEquiv
  have t := h (f.map e.symm.toRingHom) (lo.trans_eq d.symm) (by rwa [d,c])
  rw [d] at t
  exact (sameFieldProperty e.symm f).trans t

-- Separate the field change from the quantifier change. No shift
-- depending on k is necessary: the polynomial range is empty at k=p-1.
theorem atPrime {p : ℕ} (hp : p.Prime) [Fact p.Prime] (card : Fintype.card K = p)
    (hk : 1 ≤ k) (lt : k < p-1) : cmRS K k ↔ classified (ZMod p) k := by
  have eq := ZMod.ringEquivOfPrime K hp card
  refine (sameClassification hk (by rw [card];exact lt)).trans ?_
  exact ⟨classificationInvariant eq.symm,classificationInvariant eq⟩

theorem solution : Audit.A4030.claim_84 ↔ Audit.A4030s84.claim_1 := by
  constructor
  · intro old k hk
    obtain ⟨B,hB⟩ := old k hk
    refine ⟨B+1,?_⟩
    intro p hp large bound
    let : Fact p.Prime := ⟨hp⟩
    by_cases short : k < p-1
    · have z := hB (ZMod p) p (ZMod.card p) large short
      have c := (atPrime hp (ZMod.card p) hk short).mp z
      unfold classified at c
      rw [ZMod.card] at c
      exact c
    intro u lo hi
    omega
  intro other k hk
  obtain ⟨P,hP⟩ := other k hk
  refine ⟨P,?_⟩
  intro F _ _ _ p _ card big lt
  have hp : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right (by omega)
  let : Fact p.Prime := ⟨hp⟩
  apply (atPrime hp card hk lt).mpr
  unfold classified
  rw [ZMod.card]
  exact hP p hp big.le lt.le

end Sub.S8113
