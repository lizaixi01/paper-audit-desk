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
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11023

/- arXiv cs/0405020v1, pp. 7, 33, 36-37, 39-40, Thm 4.12.
The degree is FOUR, so the global lower bound on p. 7 is satisfied.
Take every ordered pair of permutations having no common fixed point once,
and the identity pair ((n-1)!)^2 times. Uniformly relabel all vertices.
For every fixed connected labelled test graph the leading expected inclusion
count is unchanged. The one-vertex graph with both labelled loops occurs
only in the identity sample, with probability at most 2/n^2, contradicting
the asserted order-one lower bound. Disconnected tests would detect the
dependence. No assertion about the independent model in Thm 4.7. -/
open Audit.A9224.Friedman0405020PolynomialReadback (coefficientNorm)
open Audit.A9224 Audit.A9224.Friedman0405020TangleReadback
  Audit.A9224.Friedman0405020LateReadback MeasureTheory
open scoped ENNReal Classical

private abbrev Lab := Bool × Bool
private abbrev Pm (n : ℕ) := Equiv.Perm (Fin n)
private abbrev Draw (n : ℕ) := Pm n × Pm n
private abbrev TG (v e : ℕ) := GeneralTaggedGraph Lab (Fin v) (Fin e)
private abbrev Obj (n : ℕ) := LabeledSample Lab n
private def flipL (z : Lab) : Lab := (z.1,!z.2)
private theorem ff : Function.Involutive flipL := by intro z; simp [flipL]
private abbrev arcN (n : ℕ) := Fintype.card (Lab × Fin n)
private noncomputable def idx (n : ℕ) : Fin (arcN n) ≃ Lab × Fin n :=
  (Fintype.equivFin _).symm
private def permAt {n : ℕ} (p : Draw n) (c : Bool) : Pm n :=
  if c then p.2 else p.1
private def dirMap {n : ℕ} (p : Draw n) (l : Lab) : Pm n :=
  if l.2 then permAt p l.1 else (permAt p l.1).symm
private theorem back {n : ℕ} (p : Draw n) (l : Lab) :
    dirMap p (flipL l) = (dirMap p l).symm := by
  rcases l with ⟨a,_|_⟩ <;> rfl

private noncomputable def net {n : ℕ} (p : Draw n) (π : Pm n) : TG n (arcN n) where
  source i := π (idx n i).2
  opposite i := (idx n).symm (flipL (idx n i).1, dirMap p (idx n i).1 (idx n i).2)
  opposite_involutive := by
    intro i
    simp only [Equiv.apply_symm_apply,back,ff _,Equiv.symm_apply_apply, Prod.mk.eta]
  label i := (idx n i).1
private noncomputable def obj {n : ℕ} (p : Draw n) (π : Pm n) : Obj n :=
  ⟨arcN n,net p π⟩
private theorem regNet {n : ℕ} (p : Draw n) (π : Pm n) :
    regular (net p π).toPairedGraph 4 ∧ respectsOpposite flipL (net p π) := by
  constructor
  · intro x
    let f : Lab ↪ Fin (arcN n) :=
      ⟨fun z => (idx n).symm (z, π.symm x),
       fun _ _ h => congrArg Prod.fst ((idx n).symm.injective h)⟩
    have h : outgoing (net p π).toPairedGraph x = Finset.univ.map f := by
      ext i
      simp only [outgoing,Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and]
      change π (idx n i).2 = x ↔ _
      constructor
      · intro he
        exact ⟨(idx n i).1,by simp [f,← he]⟩
      · rintro ⟨z,rfl⟩
        change π (idx n ((idx n).symm (z, π.symm x))).2 = x
        simp
    rw [h,Finset.card_map,Finset.card_univ]
    simp [Lab]
  · intro a; simp [net]

private def correct {v e : ℕ} (T : TG v e) :=
  respectsOpposite flipL T ∧ Function.Injective (fun i => (T.label i,T.source i))
private def follows {v e n : ℕ} (T : TG v e) (p : Draw n) (f : Fin v ↪ Fin n) :=
  ∀ i, dirMap p (T.label i) (f (T.source i)) = f (T.target i)

private theorem shape {v e n : ℕ} {T : TG v e} {p : Draw n} {π : Pm n}
    (a : GeneralInclusion T (net p π)) : correct T := by
  constructor
  · intro i
    rw [a.label_comm, a.opposite_comm,(regNet p π).2,← a.label_comm]
  · intro i j h
    apply a.arcs.injective
    apply (idx n).injective
    refine Prod.ext ?_ (π.injective ?_)
    · change (net p π).label _ = (net p π).label _
      rw [← a.label_comm,← a.label_comm]
      exact congrArg Prod.fst h
    · change (net p π).source _ = (net p π).source _
      rw [← a.source_comm,← a.source_comm]
      exact congrArg a.vertices (congrArg Prod.snd h)

private def vb {v e n : ℕ} {T : TG v e} {p : Draw n} {π : Pm n}
    (a : GeneralInclusion T (net p π)) := a.vertices.trans π.symm.toEmbedding
private theorem key {v e n : ℕ} {T : TG v e} {p : Draw n} {π : Pm n}
    (a : GeneralInclusion T (net p π)) (i : Fin e) :
    idx n (a.arcs i) = (T.label i,vb a (T.source i)) := by
  refine Prod.ext (a.label_comm i).symm ?_
  change _ = π.symm (a.vertices (T.source i))
  rw [a.source_comm]
  exact (π.symm_apply_apply _).symm

private noncomputable def codes {v e n : ℕ} {T : TG v e} (ht : correct T)
    (p : Draw n) (π : Pm n) :
    GeneralInclusion T (net p π) ≃ {f : Fin v ↪ Fin n // follows T p f} where
  toFun a := ⟨vb a,by
    intro i
    have h := key a (T.opposite i)
    rw [a.opposite_comm] at h
    have he : idx n ((net p π).opposite (a.arcs i)) =
        (flipL (T.label i),dirMap p (T.label i) (vb a (T.source i))) := by
      change idx n ((idx n).symm _) = _
      rw [Equiv.apply_symm_apply,key]
    exact congrArg Prod.snd (he.symm.trans h)⟩
  invFun x := {
    vertices := x.1.trans π.toEmbedding
    arcs := ⟨fun i => (idx n).symm (T.label i,x.1 (T.source i)),by
      intro i j h
      have e' := (idx n).symm.injective h
      have lj : T.label i = T.label j := congrArg Prod.fst e'
      have vj : x.1 (T.source i) = x.1 (T.source j) := congrArg Prod.snd e'
      exact ht.2 (Prod.ext lj (x.1.injective vj))⟩
    source_comm := by
      intro i
      change π (x.1 (T.source i)) = π (idx n ((idx n).symm (T.label i,x.1 (T.source i)))).2
      rw [Equiv.apply_symm_apply]
    opposite_comm := by
      intro i
      let z := (T.label i,x.1 (T.source i))
      change (idx n).symm (T.label (T.opposite i),x.1 (T.source (T.opposite i))) =
        (idx n).symm (flipL (idx n ((idx n).symm z)).1,
          dirMap p (idx n ((idx n).symm z)).1 (idx n ((idx n).symm z)).2)
      rw [Equiv.apply_symm_apply,ht.1]
      exact congrArg (idx n).symm (Prod.ext rfl (x.2 i).symm)
    label_comm := by
      intro i
      change T.label i = (idx n ((idx n).symm (T.label i,x.1 (T.source i)))).1
      rw [Equiv.apply_symm_apply] }
  left_inv := by
    intro a
    have ve : (vb a).trans π.toEmbedding = a.vertices := by ext i; simp [vb]
    have ae : (fun i => (idx n).symm (T.label i,vb a (T.source i))) = a.arcs := by
      funext i
      rw [← key,Equiv.symm_apply_apply]
    cases a
    dsimp only
    congr 1
    exact Function.Embedding.ext (congrFun ae)
  right_inv := by
    rintro ⟨f,h⟩
    apply Subtype.ext
    ext i
    simp [vb]

private def sel {v e : ℕ} (T : TG v e) (c : Bool) :=
  Finset.univ.filter fun i => T.label i = (c,true)
private def deg {v e : ℕ} (T : TG v e) (c : Bool) := (sel T c).card
private theorem posCard {v e : ℕ} {T : TG v e} (ht : correct T) :
    T.toPairedGraph.order = (deg T false : ℤ) + deg T true - v := by
  let V := Finset.univ.filter (fun i => (T.label i).2 = true)
  have sq : ∀ i, (T.label (T.opposite i)).2 = !(T.label i).2 :=
    fun i => by rw [ht.1];rfl
  let F : (↑V : Type) → Quotient T.toPairedGraph.edgePairSetoid := fun i => Quotient.mk _ i.val
  have hb : Function.Bijective F := by
    constructor
    · rintro ⟨i,hi⟩ ⟨j,hj⟩ h
      rcases (show j = i ∨ j = T.opposite i from Quotient.exact h) with rfl | rfl
      · rfl
      · simp [V,sq] at hi hj
        simp [hi] at hj
    · intro q
      refine Quotient.inductionOn q (fun i => ?_)
      by_cases hi : (T.label i).2 = true
      · exact ⟨⟨i,by simp [V,hi]⟩,rfl⟩
      · exact ⟨⟨T.opposite i,by simp [V,sq,hi]⟩,Eq.symm (Quotient.sound (Or.inr rfl))⟩
  have hd : Disjoint (sel T false) (sel T true) := by
    apply Finset.disjoint_left.mpr
    intro i h1 h2
    simp only [sel,Finset.mem_filter] at h1 h2
    simp [h1.2] at h2
  have he : V = sel T false ∪ sel T true := by
    ext i
    simp only [V,sel,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases T.label i with ⟨_|_,_|_⟩ <;> decide
  unfold PairedGraph.order
  rw [← Nat.card_congr (Equiv.ofBijective F hb),Nat.card_eq_fintype_card,
    Fintype.card_coe,he,Finset.card_union_of_disjoint hd,Nat.card_fin,Nat.cast_add]
  rfl

private def matchAt {v e n : ℕ} (T : TG v e) (f : Fin v ↪ Fin n) (c : Bool)
    (p : Pm n) : Prop := ∀ i ∈ sel T c, p (f (T.source i)) = f (T.target i)
private noncomputable def fiber {v e n : ℕ} (T : TG v e) (f : Fin v ↪ Fin n) (c : Bool) :=
  Finset.univ.filter (matchAt T f c)
private noncomputable def hits {v e n : ℕ} (T : TG v e) (f : Fin v ↪ Fin n) :=
  Finset.univ.filter (fun p : Draw n => follows T p f)

private theorem hits_eq {v e n : ℕ} {T : TG v e} (ht : correct T) (f : Fin v ↪ Fin n) :
    hits T f = fiber T f false ×ˢ fiber T f true := by
  ext p
  simp only [hits,fiber,Finset.mem_product,Finset.mem_filter,Finset.mem_univ,true_and]
  have h : follows T p f ↔ ∀ c, matchAt T f c (permAt p c) := by
    constructor
    · intro h c i hi
      have he := h i
      rw [show T.label i = (c,true) from (Finset.mem_filter.mp hi).2] at he
      exact he
    · intro h i
      cases e' : (T.label i).2
      · have hi : T.opposite i ∈ sel T (T.label i).1 := by simp [sel,ht.1 i,flipL,e']
        have k := h _ _ hi
        rw [PairedGraph.target,T.opposite_involutive] at k
        simp only [dirMap,e',Bool.false_eq_true,ite_false,PairedGraph.target]
        exact (Equiv.symm_apply_eq _).mpr k.symm
      · have hi : i ∈ sel T (T.label i).1 := by simp [sel,Prod.ext_iff,e']
        simp only [dirMap,e',ite_true]
        exact h _ _ hi
  rw [h,Bool.forall_bool]
  rfl

private theorem fromInj {v e : ℕ} {T : TG v e} (ht : correct T) (c : Bool) :
    Function.Injective (fun i : ↑(sel T c) => T.source i.val) := by
  intro i j h
  exact Subtype.ext (ht.2 (Prod.ext (((Finset.mem_filter.mp i.property).2).trans
    (Finset.mem_filter.mp j.property).2.symm) h))

private theorem toInj {v e : ℕ} {T : TG v e} (ht : correct T) (c : Bool) :
    Function.Injective (fun i : ↑(sel T c) => T.target i.val) := by
  intro i j h
  apply Subtype.ext
  apply T.opposite_involutive.injective
  apply ht.2
  refine Prod.ext ?_ h
  change T.label (T.opposite i.val) = T.label (T.opposite j.val)
  rw [ht.1,ht.1,(Finset.mem_filter.mp i.property).2,(Finset.mem_filter.mp j.property).2]

private theorem deg_le {v e : ℕ} {T : TG v e} (ht : correct T) (c : Bool) :
    deg T c ≤ v := by
  simpa [deg] using Fintype.card_le_of_injective _ (fromInj ht c)

private def domainF {v e n : ℕ} (T : TG v e) (f : Fin v ↪ Fin n) (c : Bool) :=
  (sel T c).image fun i => f (T.source i)
private theorem domSize {v e n : ℕ} {T : TG v e} (ht : correct T)
    (f : Fin v ↪ Fin n) (c : Bool) : (domainF T f c).card = deg T c := by
  refine Finset.card_image_of_injOn ?_
  intro i hi j hj h
  exact congrArg Subtype.val (fromInj ht c (a₁:=⟨i,hi⟩) (a₂:=⟨j,hj⟩) (f.injective h))

private theorem agree {v e n : ℕ} {T : TG v e} {f : Fin v ↪ Fin n} {c : Bool} {p : Pm n}
    (hp : matchAt T f c p) (q : Pm n) :
    matchAt T f c q ↔ ∀ x ∈ domainF T f c, q x = p x := by
  constructor
  · intro h x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    rw [h i hi,hp i hi]
  · intro h i hi
    exact (h _ (Finset.mem_image_of_mem _ hi)).trans (hp i hi)

private theorem eachCard {v e n : ℕ} {T : TG v e} (ht : correct T) (f : Fin v ↪ Fin n) (c : Bool) :
    (fiber T f c).card = (n-deg T c).factorial := by
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair _ _
      (f.injective.comp (fromInj ht c)) (f.injective.comp (toInj ht c))
  have a : matchAt T f c p := fun i hi => hp ⟨i,hi⟩
  have eq : fiber T f c = Finset.univ.filter (fun q : Pm n =>
      ∀ x ∈ domainF T f c, q x = p x) := by
    ext q; simp only [fiber,Finset.mem_filter,agree a]
  have h := countPermutationsAgree (domainF T f c) p
  rw [Fintype.card_fin,domSize ht] at h
  rw [eq]
  refine Eq.trans ?_ h
  apply congrArg Finset.card
  ext q
  simp

private def fixed {n : ℕ} (p : Draw n) (j : Fin n) := p.1 j = j ∧ p.2 j = j
private def clean {n : ℕ} (p : Draw n) : Prop := ∀ j, ¬fixed p j
private noncomputable def pool (n : ℕ) : Finset (Draw n) :=
  Finset.univ.filter clean
private theorem fixAll {n : ℕ} (p : Draw n) (j : Fin n) (hf : fixed p j)
    (l : Lab) : dirMap p l j = j := by
  have h : permAt p l.1 j = j := by unfold permAt; split; exact hf.2; exact hf.1
  unfold dirMap
  split
  · exact h
  · exact (Equiv.symm_apply_eq _).mpr h.symm

private theorem oneIf {v e n : ℕ} {T : TG v e} (hc : T.toPairedGraph.connected)
    {f : Fin v ↪ Fin n} {p : Draw n} (h : follows T p f) {j : Fin n}
    (hf : fixed p j) (hx : ∃ i, f i = j) : v = 1 := by
  obtain ⟨r,hr⟩ := hc
  have he (u) : f r = j ↔ f u = j := by
    induction hr u with
    | refl => exact Iff.rfl
    | tail _ a ih =>
      obtain ⟨i,rfl,rfl⟩ := a
      rw [ih,← h i,← (dirMap p (T.label i)).injective.eq_iff (a:=f (T.source i)) (b:=j),
        fixAll p j hf]
  obtain ⟨i,hi⟩ := hx
  have hh : ∀ u, u = r := fun u => f.injective (((he u).mp ((he i).mpr hi)).trans
    ((he i).mpr hi).symm)
  have : Finset.univ = ({r} : Finset (Fin v)) := by ext x; simp [hh x]
  simpa using congrArg Finset.card this

private theorem trimCard {v e n : ℕ} {T : TG v e} (ht : correct T)
    (f : Fin v ↪ Fin n) (c : Bool) (j : Fin n) (hj : j ∉ domainF T f c) :
    ((fiber T f c).filter fun q => q j = j).card ≤ (n - deg T c - 1).factorial := by
  by_cases hp : ((fiber T f c).filter fun q => q j = j).Nonempty
  · obtain ⟨p,hp⟩ := hp
    obtain ⟨hm,hj'⟩ := Finset.mem_filter.mp hp
    have ha : matchAt T f c p := (Finset.mem_filter.mp hm).2
    have sub : ((fiber T f c).filter fun q => q j = j) ⊆
        Finset.univ.filter (fun q : Pm n => ∀ x ∈ insert j (domainF T f c), q x = p x) := by
      intro q hq
      obtain ⟨hm,hq⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|he
      · exact hq.trans hj'.symm
      · exact (agree ha q).mp (Finset.mem_filter.mp hm).2 x he
    apply (Finset.card_le_card sub).trans
    have h := countPermutationsAgree (insert j (domainF T f c)) p
    rw [Finset.card_insert_of_notMem hj,domSize ht,Fintype.card_fin,← Nat.sub_sub] at h
    refine (Eq.trans ?_ h).le
    apply congrArg Finset.card
    ext q
    simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hp,Finset.card_empty]
    exact Nat.zero_le _

private noncomputable def cut {n : ℕ} (s : Finset (Pm n)) (j : Fin n) :=
  s.filter fun p => p j = j
private noncomputable def bad {n : ℕ} (s : Finset (Draw n)) (j : Fin n) :=
  s.filter fun p => fixed p j

private theorem splitBad {n : ℕ} (s t : Finset (Pm n)) (j : Fin n) :
    bad (s ×ˢ t) j = cut s j ×ˢ cut t j := by
  ext p
  rw [bad, Finset.mem_filter,Finset.mem_product,Finset.mem_product,cut,cut,
    Finset.mem_filter,Finset.mem_filter]
  simp only [fixed,and_assoc,and_left_comm]

private theorem loss {n : ℕ} (s : Finset (Draw n)) :
    (s.card : ℝ) ≤ ((s ∩ pool n).card : ℝ) + ∑ j, ((bad s j).card : ℝ) := by
  have sub : s ⊆ (s ∩ pool n) ∪ Finset.univ.biUnion (bad s) := by
    intro p hp
    by_cases h : clean p
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hp,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
    · unfold clean at h
      push Not at h
      obtain ⟨j,hj⟩ := h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hp,hj⟩⟩)
  have he := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_biUnion_le) _))
  exact_mod_cast he

private theorem cutLe {n : ℕ} (s : Finset (Pm n)) (j : Fin n) :
    ((cut s j).card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_filter_le s (fun p => p j = j)

private theorem cutFar {v e n : ℕ} {T : TG v e} (ht : correct T)
    (f : Fin v ↪ Fin n) (j : Fin n) (hn : 2*v < n)
    (c : Bool) (hj : j ∉ domainF T f c) :
    ((cut (fiber T f c) j).card : ℝ) * n ≤ 2 * (fiber T f c).card := by
  have ha := deg_le ht c
  have hm := trimCard ht f c j hj
  exact_mod_cast (show (cut (fiber T f c) j).card*n ≤ 2*(fiber T f c).card from by
    rw [eachCard ht]
    calc
      _ ≤ (n-deg T c-1).factorial*(2*(n-deg T c)) :=
        Nat.mul_le_mul hm (by omega)
      _ = 2*(n-deg T c).factorial := by
        have h : (n-deg T c-1).factorial * (n-deg T c) = (n-deg T c).factorial := by
          generalize h : n-deg T c = k
          cases k with
          | zero => omega
          | succ k => simp [Nat.factorial_succ,mul_comm]
        rw [mul_left_comm,h])

private def dual {v e : ℕ} (T : TG v e) := v = 1 ∧ deg T false = 1 ∧ deg T true = 1
private theorem badBound {v e n : ℕ} {T : TG v e} (ht : correct T)
    (hc : T.toPairedGraph.connected) (hd : ¬dual T)
    (f : Fin v ↪ Fin n) (hn : 2*v < n) (j : Fin n) :
    (((bad (hits T f) j).card : ℝ) * n) ≤
      (hits T f).card * (4/(n:ℝ) + (if j ∈ Finset.univ.map f then 2 else 0)) := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases ne : (bad (hits T f) j).Nonempty
  · obtain ⟨p,hp⟩ := ne
    have hj := Finset.mem_filter.mp hp
    have hh : follows T p f := (Finset.mem_filter.mp hj.1).2
    have dom (c) (h : j ∈ domainF T f c) :
        j ∈ Finset.univ.map f ∧ v = 1 ∧ deg T c = 1 := by
      obtain ⟨i,hi,hij⟩ := Finset.mem_image.mp h
      have hv := oneIf hc hh hj.2 ⟨T.source i,hij⟩
      have hdeg : 0 < deg T c := Finset.card_pos.mpr ⟨i,hi⟩
      have hu := deg_le ht c
      exact ⟨Finset.mem_map.mpr ⟨_,Finset.mem_univ _,hij⟩,hv,by omega⟩
    rw [hits_eq ht,splitBad,Finset.card_product,Finset.card_product,Nat.cast_mul,Nat.cast_mul]
    have a := cutLe (fiber T f false) j
    have b := cutLe (fiber T f true) j
    have a' := cutFar ht f j hn false
    have b' := cutFar ht f j hn true
    by_cases hin : j ∈ Finset.univ.map f
    · rw [ite_eq_left hin]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (by positivity : (0:ℝ) ≤ 4/n)) (by positivity))
      by_cases h0 : j ∈ domainF T f false
      · have h1 : j ∉ domainF T f true := fun h => hd ⟨(dom false h0).2.1,
          (dom false h0).2.2,(dom true h).2.2⟩
        have he := mul_le_mul a (b' h1) (by positivity) (by positivity)
        nlinarith only [he]
      · have he := mul_le_mul (a' h0) b (by positivity) (by positivity)
        nlinarith only [he]
    · have h0 : j ∉ domainF T f false := fun h => hin (dom false h).1
      have h1 : j ∉ domainF T f true := fun h => hin (dom true h).1
      rw [ite_eq_right hin,add_zero,← mul_div_assoc,le_div_iff₀ hpos]
      have he := mul_le_mul (a' h0) (b' h1) (by positivity) (by positivity)
      nlinarith only [he]
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty,Nat.cast_zero,zero_mul]
    split <;> positivity

private theorem fewer {v e n : ℕ} {T : TG v e} (ht : correct T)
    (hc : T.toPairedGraph.connected) (hd : ¬dual T)
    (f : Fin v ↪ Fin n) (hn : 2*v < n) :
    (hits T f).card * (n:ℝ) ≤ ((hits T f ∩ pool n).card : ℝ)*n +
      (hits T f).card * (4+2*(v:ℝ)) := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => badBound ht hc hd f hn j)
  rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_filter] at h
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
    nsmul_eq_mul,Finset.card_map, Finset.card_univ,Fintype.card_fin] at h
  rw [mul_div_cancel₀ _ hpos.ne',mul_comm (v:ℝ) 2] at h
  exact (mul_le_mul_of_nonneg_right (loss _) hpos.le).trans
    (by rw [add_mul]; exact add_le_add le_rfl h)

private abbrev Space (n : ℕ) := (↑(pool n) : Type) ⊕ Draw (n-1)
private def castDraw {n : ℕ} : Space n → Draw n := Sum.elim Subtype.val (fun _ => (1,1))
private noncomputable def allN (n : ℕ) : ℝ := (n.factorial : ℝ)^2
private noncomputable def denom (n : ℕ) : ℝ := Fintype.card (Space n)
private theorem all_card (n : ℕ) : (Fintype.card (Draw n) : ℝ) = allN n := by
  simp [Draw,Pm,Fintype.card_perm,allN,sq]
private theorem allN_pos (n : ℕ) : 0 < allN n := by unfold allN; positivity
private theorem allStep {n : ℕ} (hn : 0 < n) :
    allN (n-1)*(n:ℝ)^2 = allN n := by
  cases n with
  | zero => omega
  | succ n => simp [allN,Nat.factorial_succ,mul_pow,mul_comm]
private theorem den_eq (n : ℕ) : denom n = (pool n).card + allN (n-1) := by
  rw [denom,Fintype.card_sum,Fintype.card_coe,Nat.cast_add,all_card]
private theorem den_pos (n : ℕ) : 0 < denom n := by
  rw [den_eq]; exact add_pos_of_nonneg_of_pos (by positivity) (allN_pos _)

private theorem weightBound {n : ℕ} (hn : 0 < n) :
    |denom n - allN n| * n ≤ allN n := by
  have ha : 0 < (n:ℝ) := by positivity
  have hb : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he (j : Fin n) : ((bad Finset.univ j).card : ℝ) = allN (n-1) := by
    have eq : (Finset.univ : Finset (Draw n)) =
        (Finset.univ : Finset (Pm n)) ×ˢ Finset.univ := by ext x; simp
    have ec : (cut Finset.univ j).card = (n-1).factorial := by
      have h := countPermutationsAgree ({j} : Finset (Fin n)) (1 : Pm n)
      rw [Fintype.card_fin, Finset.card_singleton] at h
      refine Eq.trans ?_ h
      apply congrArg Finset.card
      ext p
      simp [cut]
    rw [eq, splitBad,Finset.card_product,ec,Nat.cast_mul,allN,sq]
  have elo := loss (n:=n) Finset.univ
  simp only [Finset.card_univ,all_card,Finset.univ_inter,he,
    Finset.sum_const,Fintype.card_fin,nsmul_eq_mul] at elo
  have eup : ((pool n).card : ℝ) ≤ allN n := by
    rw [← all_card];exact_mod_cast (pool n).card_le_univ
  have hp := (allN_pos (n-1)).le
  have st := allStep hn
  rw [← abs_of_pos ha,← abs_mul,abs_le,den_eq]
  constructor
  · nlinarith only [st,mul_le_mul_of_nonneg_right elo ha.le,mul_nonneg hp ha.le]
  · have hh : allN (n-1)*n ≤ allN n := by
      rw [← st]; exact mul_le_mul_of_nonneg_left (by nlinarith) hp
    nlinarith only [hh,mul_le_mul_of_nonneg_right eup ha.le]

private def idDraw (n : ℕ) : Draw n := (1,1)

private theorem trivialHit {v e n : ℕ} {T : TG v e} (hc : T.toPairedGraph.connected)
    (f : Fin v ↪ Fin n) : follows T (idDraw n) f ↔ v = 1 := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := hc
    exact oneIf ⟨r,hr⟩ h (j:=f r) ⟨rfl,rfl⟩ ⟨r,rfl⟩
  · rintro rfl i
    have e : T.target i = T.source i := Subsingleton.elim _ _
    rw [e]
    unfold dirMap permAt idDraw
    split <;> split <;> rfl

private theorem dualEmpty {v e n : ℕ} {T : TG v e} (hd : dual T)
    (f : Fin v ↪ Fin n) : hits T f ∩ pool n = ∅ := by
  rcases hd with ⟨rfl,h₀,h₁⟩
  refine Finset.eq_empty_iff_forall_notMem.mpr (fun p hp => ?_)
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hp
  have hh : follows T p f := (Finset.mem_filter.mp ha).2
  have he (c : Bool) (h : deg T c = 1) : permAt p c (f 0) = f 0 := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (sel T c).card by change 0 < deg T c; omega)
    have a := hh i
    rw [show T.label i = (c,true) from (Finset.mem_filter.mp hi).2,
      show T.source i = 0 from Subsingleton.elim _ _,show T.target i = 0 from Subsingleton.elim _ _] at a
    exact a
  exact (Finset.mem_filter.mp hb).2 (f 0) ⟨he false h₀,he true h₁⟩

private noncomputable def cnt {v e n : ℕ} (T : TG v e) (f : Fin v ↪ Fin n) : ℝ :=
  ∑ x : Space n, if follows T (castDraw x) f then (1:ℝ) else 0
private noncomputable def ways (n a b : ℕ) : ℝ :=
  ((n-a).factorial:ℝ) * (n-b).factorial
private theorem hitCount {v e n : ℕ} {T : TG v e} (ht : correct T) (f : Fin v ↪ Fin n) :
    ((hits T f).card : ℝ) = ways n (deg T false) (deg T true) := by
  rw [hits_eq ht, Finset.card_product,eachCard ht,eachCard ht,Nat.cast_mul,ways]

private theorem observed {v e n : ℕ} {T : TG v e} (hc : T.toPairedGraph.connected)
    (f : Fin v ↪ Fin n) :
    cnt T f = ((hits T f ∩ pool n).card : ℝ) + (if v = 1 then allN (n-1) else 0) := by
  rw [cnt,Fintype.sum_sum_type]
  congr 1
  · have e : hits T f ∩ pool n = (pool n).filter (fun p => follows T p f) := by
      ext p
      simp only [hits,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and,and_comm]
    rw [e,← Finset.sum_boole]
    exact Finset.sum_attach (pool n) (fun p => if follows T p f then (1:ℝ) else 0)
  · change (∑ _ : Draw (n-1), if follows T (idDraw n) f then (1:ℝ) else 0) = _
    simp only [trivialHit hc,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,all_card]
    split <;> simp

private theorem spread {v e n : ℕ} {T : TG v e} (ht : correct T)
    (hc : T.toPairedGraph.connected) (f : Fin v ↪ Fin n) (hn : 2*v < n) :
    |cnt T f - ways n (deg T false) (deg T true)| * n ≤
      ways n (deg T false) (deg T true)*(4+2*v) := by
  have hn' : 0 < n := by omega
  have ha : 0 < (n:ℝ) := by positivity
  rw [observed hc]
  by_cases hd : dual T
  · rw [dualEmpty hd,hd.2.1,hd.2.2,ite_eq_left hd.1,Finset.card_empty,Nat.cast_zero,zero_add]
    simp only [ways,allN,sq,sub_self,abs_zero,zero_mul]
    positivity
  have hup : ((hits T f ∩ pool n).card : ℝ) ≤ (hits T f).card := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  rw [← hitCount ht f,← abs_of_pos ha,← abs_mul,abs_le]
  constructor
  · have hl := fewer ht hc hd f hn
    split <;> nlinarith [allN_pos (n-1)]
  · have hm : (if v = 1 then allN (n-1) else 0) * (n:ℝ) ≤ (hits T f).card := by
      split
      · next hv =>
        rw [hitCount ht,ways]
        have ht0 := deg_le ht false
        have ht1 := deg_le ht true
        have h : deg T false = 0 ∧ deg T true ≤ 1 ∨ deg T true = 0 ∧ deg T false ≤ 1 := by
          unfold dual at hd;omega
        have hh (k : ℕ) (hk : k ≤ 1) : allN (n-1)*(n:ℝ) ≤ (n.factorial : ℝ)*(n-k).factorial := by
          have eq : (n-1).factorial * n = n.factorial := by
            cases n <;> simp [Nat.factorial_succ,mul_comm] <;> omega
          rw [allN,sq,mul_assoc,← Nat.cast_mul,eq,mul_comm]
          exact_mod_cast Nat.mul_le_mul_left _ (Nat.factorial_le (by omega : n-1 ≤ n-k))
        rcases h with h|h
        · rw [h.1,Nat.sub_zero]; exact hh _ h.2
        · rw [h.1,Nat.sub_zero,mul_comm ((n-deg T false).factorial:ℝ)]; exact hh _ h.2
      · simp
    nlinarith [mul_le_mul_of_nonneg_right hup ha.le,mul_nonneg
      (Nat.cast_nonneg (α:=ℝ) (hits T f).card) (Nat.cast_nonneg (α:=ℝ) v)]

local instance msV (n : ℕ) : MeasurableSpace (Obj n) := ⊤
local instance msD (n : ℕ) : MeasurableSingletonClass (Obj n) := ⟨fun _ => trivial⟩
private abbrev Samples (n : ℕ) := Space n × Pm n
private noncomputable def out {n : ℕ} (x : Samples n) : Obj n := obj (castDraw x.1) x.2
private theorem smp {n : ℕ} : 0 < Fintype.card (Samples n) := by
  have hd := den_pos n
  unfold denom at hd
  rw [Fintype.card_prod]
  exact Nat.mul_pos (by exact_mod_cast hd) Fintype.card_pos
private noncomputable def law (n : ℕ) : Measure (Obj n) :=
  ((Fintype.card (Samples n) : ℝ≥0∞)⁻¹) • ∑ x : Samples n, Measure.dirac (out x)

private theorem massAll (n : ℕ) (s : Set (Obj n)) :
    law n s = ((Fintype.card (Samples n) : ℝ≥0∞)⁻¹) *
      ∑ x : Samples n, if out x ∈ s then (1:ℝ≥0∞) else 0 := by
  rw [law, smul_apply,smul_eq_mul,sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  simp [Set.indicator]
private theorem allMass {n : ℕ} (s : Set (Obj n)) (h : ∀ x : Samples n, out x ∈ s) :
    law n s = 1 := by
  rw [massAll]
  simp only [h,ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (smp (n:=n)).ne') (by finiteness)
private theorem invLaw (n : ℕ) (π : Pm n) :
    Measure.map (relabelSample π) (law n) = law n := by
  have mf : Measurable (relabelSample (L:=Lab) π) := fun _ _ => trivial
  ext s hs
  rw [Measure.map_apply mf hs,massAll,massAll]
  congr 1
  let e := Equiv.prodCongr (Equiv.refl (Space n)) (Equiv.mulLeft π)
  exact Fintype.sum_equiv e _ _ (fun x => by
    have h : relabelSample π (out x) = out (e x) := rfl
    simp [Set.mem_preimage,h])

private theorem av {n : ℕ} (g : Obj n → ℝ) :
    (∫ a, g a ∂law n) = (∑ x : Samples n, g (out x)) / Fintype.card (Samples n) := by
  rw [law,integral_smul_measure,integral_finsetSum_measure (μ:=fun x : Samples n => Measure.dirac (out x)) (f:=g)
     (fun i _ => integrable_dirac (by finiteness))]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,div_eq_inv_mul,integral_dirac]

private theorem realized {v e : ℕ} (T : TG v e)
    (h : realizableInLaw T {n | 2 ≤ n} law) : correct T := by
  obtain ⟨_,n,_,hn⟩ := h
  by_contra hc
  have hzero (x : Samples n) : ¬Nonempty (GeneralInclusion T (out x).2) :=
    fun ⟨e⟩ => hc (shape e)
  rw [generalProbabilityContains,massAll] at hn
  simp [hzero] at hn

private theorem count_mean {v e n : ℕ} {T : TG v e} (ht : correct T) :
    generalExpectedCount T (law n) = (∑ f : Fin v ↪ Fin n, cnt T f) / denom n := by
  have elem (x : Space n) (π : Pm n) :
      (Nat.card (GeneralInclusion T (out (x,π)).2) : ℝ) =
        ∑ f : Fin v ↪ Fin n, if follows T (castDraw x) f then (1:ℝ) else 0 := by
    change (Nat.card (GeneralInclusion T (net (castDraw x) π)) : ℝ) = _
    rw [Nat.card_congr (codes ht _ _),Nat.card_eq_fintype_card,Fintype.card_subtype,
      Finset.sum_boole]
  rw [generalExpectedCount,av,Fintype.sum_prod_type]
  simp only [elem,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,
    Fintype.card_prod,Nat.cast_mul]
  rw [Finset.sum_comm,mul_comm,denom]
  exact mul_div_mul_right _ _ (by exact_mod_cast (Fintype.card_pos (α:=Pm n)).ne')

private noncomputable def nominal (n v a b : ℕ) : ℝ := n.descFactorial v * ways n a b

private theorem count_err {v e n : ℕ} {T : TG v e}
    (ht : correct T) (hc : T.toPairedGraph.connected) (hn : 2*v < n) :
    |(∑ f : Fin v ↪ Fin n, cnt T f) - nominal n v (deg T false) (deg T true)| * n ≤
      nominal n v (deg T false) (deg T true) * (4+2*v) := by
  let w := ways n (deg T false) (deg T true)
  have s : nominal n v (deg T false) (deg T true) = ∑ _ : Fin v ↪ Fin n, w := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_embedding_eq,Fintype.card_fin,
      Fintype.card_fin,nsmul_eq_mul];rfl
  rw [s,← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg n)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun f _ => spread ht hc f hn

private theorem realLaw (n : ℕ) (s : Set (Obj n)) :
    (law n s).toReal =
      (∑ x : Samples n, if out x ∈ s then (1:ℝ) else 0) / Fintype.card (Samples n) := by
  rw [massAll,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_sum (by intro i hi; split <;> simp),div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp

private theorem noClean {v e n : ℕ} {T : TG v e} (hd : dual T)
    (p : ↑(pool n)) (f : Fin v ↪ Fin n) : ¬ follows T p.1 f := by
  intro h
  have hh : p.1 ∈ hits T f ∩ pool n :=
    Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,p.2⟩
  rw [dualEmpty hd] at hh
  simp at hh
private theorem exactChance {v e n : ℕ} {T : TG v e}
    (ht : correct T) (hc : T.toPairedGraph.connected) (hd : dual T) (hn : 0 < n) :
    generalProbabilityContains T (law n) = allN (n-1) / denom n := by
  have hm (p : ↑(pool n)) (π : Pm n) :
      ¬Nonempty (GeneralInclusion T (out (Sum.inl p,π)).2) :=
    fun ⟨x⟩ => noClean hd p _ ((codes ht p.val π) x).2
  have hp (p : Draw (n-1)) (π : Pm n) :
      Nonempty (GeneralInclusion T (out (Sum.inr p,π)).2) := by
    have hv : v ≤ n := hd.1 ▸ hn
    let f : Fin v ↪ Fin n := Fin.castLEEmb hv
    exact ⟨(codes ht (idDraw n) π).symm ⟨f,(trivialHit hc f).mpr hd.1⟩⟩
  rw [generalProbabilityContains,realLaw,Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp only [Set.mem_ofPred_eq,hm,hp,ite_false,ite_true,Finset.sum_const_zero,
    zero_add,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rw [all_card,Fintype.card_prod (α:=Space n) (β:=Pm n),Nat.cast_mul,denom]
  exact mul_div_mul_right _ _ (by exact_mod_cast (Fintype.card_pos (α:=Pm n)).ne')

private def close (n x y C : ℝ) := |x-y| * n ≤ y*C
private theorem lower_close {n x y C : ℝ} (h : close n x y C) (hn : 0 < n)
    (hy : 0 ≤ y) (hc : 2*C ≤ n) : y ≤ 2*x := by
  unfold close at h
  apply le_of_mul_le_mul_right _ hn
  nlinarith only [h, mul_le_mul_of_nonneg_right (neg_le_abs (x-y)) hn.le,
    mul_le_mul_of_nonneg_left hc hy]
private theorem upper_close {n x y C : ℝ} (h : close n x y C) (hn : 0 < n)
    (hy : 0 ≤ y) (hc : C ≤ n) : x ≤ 2*y := by
  unfold close at h
  apply le_of_mul_le_mul_right _ hn
  nlinarith only [h, mul_le_mul_of_nonneg_right (le_abs_self (x-y)) hn.le,
    mul_le_mul_of_nonneg_left hc hy]
private theorem chain_close {n x y z C D : ℝ} (a : close n x y C) (b : close n y z D)
    (hn : 0 < n) (hz : 0 ≤ z) (hc : 0 ≤ C) (hd : D ≤ n) :
    close n x z (2*C+D) := by
  have h := upper_close b hn hz hd
  unfold close at *
  apply (mul_le_mul_of_nonneg_right (abs_sub_le x y z) hn.le).trans
  rw [add_mul]
  nlinarith only [a,b,mul_le_mul_of_nonneg_right h hc]

private theorem ratio_close {n x y u v C D : ℝ} (a : close n x y C) (b : close n u v D)
    (hn : 0 < n) (hy : 0 ≤ y) (hv : 0 < v) (hc : 0 ≤ C) (hd : 0 ≤ D) (hD : 2*D ≤ n) :
    close n (x/u) (y/v) (2*(C+D)) := by
  have l := lower_close b hn hv.le hD
  have hu : 0 < u := by linarith
  have hx : x*v-u*y = (x-y)*v + (v-u)*y := by ring
  unfold close at *
  rw [div_sub_div _ _ hu.ne' hv.ne', hx,abs_div,abs_of_pos (mul_pos hu hv),
    div_mul_eq_mul_div,div_le_iff₀ (mul_pos hu hv)]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) hn.le).trans
  rw [abs_mul,abs_mul,abs_of_pos hv,abs_of_nonneg hy,abs_sub_comm v,add_mul]
  calc
    _ ≤ y*C*v + v*D*y := by
      nlinarith only [mul_le_mul_of_nonneg_right a hv.le,mul_le_mul_of_nonneg_right b hy]
    _ = y*(C+D)*v := by ring
    _ ≤ y*(C+D)*(2*u) := mul_le_mul_of_nonneg_left l (by positivity)
    _ = _ := by field_simp

private theorem desc_le (n k : ℕ) : (n.descFactorial k:ℝ) ≤ (n:ℝ)^k :=
  by exact_mod_cast Nat.descFactorial_le_pow n k

private theorem desc_close (n k : ℕ) (h : k ≤ n) :
    close n (n.descFactorial k) ((n:ℝ)^k) ((k:ℝ)^2) := by
  induction k with
  | zero => simp [close]
  | succ k ih =>
    have hk : k ≤ n := by omega
    specialize ih hk
    unfold close at *
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (desc_le _ _))] at ih ⊢
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hk,Nat.cast_add,Nat.cast_one,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_right (desc_le n k) (show (0:ℝ) ≤ k*n by positivity),
      show (0:ℝ) ≤ ((n:ℝ)^k*n)*((k:ℝ)+1) by positivity]

private theorem prod_close (n a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
    close n ((n.descFactorial a:ℝ)*n.descFactorial b)
      ((n:ℝ)^a * n^b) ((a:ℝ)^2+(b:ℝ)^2) := by
  have h := desc_close n a ha
  have k := desc_close n b hb
  unfold close at *
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (desc_le _ _))] at h k
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    (mul_le_mul (desc_le n a) (desc_le n b) (by positivity) (by positivity)))]
  nlinarith only [mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ (n:ℝ)^b by positivity),
    mul_le_mul_of_nonneg_right k (show (0:ℝ) ≤ (n:ℝ)^a by positivity),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (desc_le n a))
      (sub_nonneg.mpr (desc_le n b))) (Nat.cast_nonneg (α:=ℝ) n)]

private theorem nom (n v a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
    nominal n v a b / allN n =
      (n.descFactorial v:ℝ) / ((n.descFactorial a:ℝ)*n.descFactorial b) := by
  have xa : 0 < (n.descFactorial a:ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr ha
  have xb : 0 < (n.descFactorial b:ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hb
  rw [div_eq_div_iff (allN_pos _).ne' (mul_pos xa xb).ne',nominal,ways,allN]
  have e (c : ℕ) (h : c ≤ n) :
      ((n-c).factorial:ℝ)*n.descFactorial c = n.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial h
  calc
    _ = (n.descFactorial v:ℝ) * (((n-a).factorial:ℝ)*n.descFactorial a) *
        (((n-b).factorial:ℝ)*n.descFactorial b) := by ring
    _ = _ := by rw [e a ha,e b hb];ring

private theorem meanApprox {v e n : ℕ} {T : TG v e} (ht : correct T)
    (hc : T.toPairedGraph.connected) (hn : 2*v < n) (hh : 2 ≤ n) :
    close n (generalExpectedCount T (law n))
      ((n.descFactorial v:ℝ) / ((n.descFactorial (deg T false):ℝ)*n.descFactorial (deg T true)))
      (2*(4+2*(v:ℝ)+1)) := by
  have hpos : 0 < n := by omega
  have hw : close n (denom n) (allN n) 1 :=
    by simpa only [close,mul_one] using weightBound hpos
  rw [count_mean ht,← nom n v _ _ (by have := deg_le ht false; omega) (by have := deg_le ht true;omega)]
  exact ratio_close (count_err ht hc hn) hw (by positivity)
    (by unfold nominal ways; positivity) (allN_pos _) (by positivity) (by positivity)
    (by norm_num;exact_mod_cast hh)

private theorem power_eq (n v a b : ℕ) (hn : 0 < n) :
    (n:ℝ)^v / ((n:ℝ)^a*n^b) = 1/(n:ℝ)^((a:ℤ)+b-v) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [zpow_sub₀ hn',zpow_add₀ hn',zpow_natCast,zpow_natCast,zpow_natCast,one_div,inv_div]

private theorem moments (v e : ℕ) (T : TG v e) (hr : realizableInLaw T {n | 2 ≤ n} law) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ∈ {n : ℕ | 2 ≤ n}, 0 < n → N ≤ n →
      |generalExpectedCount T (law n) - 1/(n : ℝ)^T.toPairedGraph.order| ≤
        C/(n : ℝ)^(T.toPairedGraph.order+1) := by
  have ht := realized T hr
  let a := deg T false
  let b := deg T true
  let D := (a:ℝ)^2+(b:ℝ)^2
  let E := 2*((v:ℝ)^2+D)
  have hd : 2*D ≤ E := by unfold E; nlinarith
  have hd' : 0 ≤ D := by unfold D; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt E
  refine ⟨2*(2*(4+2*(v:ℝ)+1))+E,by positivity,m+2*v+1,?_⟩
  intro n hh hn hn'
  have hnv : 2*v < n := by omega
  have hmn : E ≤ (n:ℝ) := hm.le.trans (by exact_mod_cast (show m ≤ n by omega))
  have ha : a ≤ n := (deg_le ht false).trans (by omega)
  have hb : b ≤ n := (deg_le ht true).trans (by omega)
  have hn' : 0 < (n:ℝ) := by positivity
  have he := ratio_close (desc_close n v (by omega)) (prod_close n a b ha hb)
    hn' (by positivity) (by positivity) (by positivity) hd' (hd.trans hmn)
  rw [power_eq n v a b hn, show (a:ℤ)+b-v = T.toPairedGraph.order from (posCard ht).symm] at he
  have hx := chain_close (meanApprox ht hr.1 hnv hh) he hn' (by positivity) (by positivity) hmn
  unfold close at hx
  rw [zpow_add₀ hn'.ne',zpow_one,← div_div]
  rw [le_div_iff₀ hn']
  convert hx using 1
  ring

private def petal : TG 1 4 where
  source _ := 0
  opposite := ![1,0,3,2]
  opposite_involutive := by intro i; fin_cases i <;> rfl
  label := ![(false,true),(false,false),(true,true),(true,false)]

private theorem petalColor : Function.Injective petal.label := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide
private theorem petalOk : correct petal :=
  ⟨by intro i; fin_cases i <;> rfl, fun _ _ h => petalColor (congrArg Prod.fst h)⟩
private theorem petalCon : petal.toPairedGraph.connected :=
  ⟨0,by intro i;fin_cases i;exact .refl⟩
private theorem petalTwo : dual petal := by
  unfold dual
  exact ⟨rfl,by decide,by decide⟩
private theorem petalOrder : petal.toPairedGraph.order = 1 := by
  rw [posCard petalOk,petalTwo.2.1,petalTwo.2.2];norm_num

private def initP : PruningState 1 4 := (Finset.univ,Finset.univ)
private theorem initOk : validPruningState petal.toPairedGraph initP :=
  fun _ _ => ⟨Finset.mem_univ _,Finset.mem_univ _⟩
private theorem untouched : fullyPruned petal.toPairedGraph initP := by
  refine ⟨.refl,?_⟩
  intro x _
  have eq : pruneOutgoing petal.toPairedGraph initP x = Finset.univ := by
    ext i
    simp [pruneOutgoing,initP,Subsingleton.elim (petal.source i) x]
  rw [eq,Finset.card_univ,Fintype.card_fin]
  decide

private theorem oneAuto :
    let H := generalPrunedGraph petal initP initOk
    Nat.card (GeneralInclusion H H) = 1 := by
  intro H
  let I : GeneralInclusion H H := ⟨Function.Embedding.refl _,
    Function.Embedding.refl _,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  have uniq (a : GeneralInclusion H H) : a = I := by
    have hv : a.vertices = I.vertices := Function.Embedding.ext (fun _ => Subsingleton.elim _ _)
    have he : a.arcs = I.arcs := by
      apply Function.Embedding.ext
      intro i
      exact Subtype.ext (petalColor (a.label_comm i).symm)
    cases a
    unfold I at *
    congr 1
  let eq : GeneralInclusion H H ≃ Fin 1 :=
    ⟨fun _ => 0, fun _ => I, fun a => (uniq a).symm, fun _ => Subsingleton.elim _ _⟩
  exact (Nat.card_congr eq).trans (Nat.card_fin 1)

private theorem before {n : ℕ} (h : 2 ≤ n) :
    generalProbabilityContains petal (law n) ≤ 2 / (n:ℝ)^2 := by
  have hp : 0 < n := by omega
  have lo : allN n ≤ 2*denom n := by
    refine lower_close (C:=1) ?_ (by positivity : 0 < (n:ℝ)) (allN_pos _).le ?_
    · simpa only [close,mul_one] using weightBound hp
    · norm_num; exact_mod_cast h
  rw [exactChance petalOk petalCon petalTwo hp,
    div_le_div_iff₀ (den_pos _) (by positivity),allStep hp]
  exact lo

private theorem possible : realizableInLaw petal {n | 2 ≤ n} law := by
  refine ⟨petalCon,2,(show 2 ≤ (2:ℕ) from le_rfl),?_⟩
  rw [exactChance petalOk petalCon petalTwo (by decide)]
  exact div_pos (allN_pos _) (den_pos _)

theorem solution : ¬ Audit.A9224.claim_33 := by
  intro h
  have supp (n : ℕ) (_ : n ∈ {n : ℕ | 2 ≤ n}) :
      IsProbabilityMeasure (law n) ∧
      law n {H | regular H.2.toPairedGraph 4 ∧ respectsOpposite flipL H.2} = 1 :=
    ⟨⟨allMass _ (fun _ => trivial)⟩,allMass _ (fun _ => regNet _ _)⟩
  have lawInv : ∀ n ∈ {n : ℕ | 2 ≤ n}, ∀ π : Pm n,
      Measure.map (relabelSample π) (law n) = law n := fun n _ => invLaw n
  have lower := h Lab flipL 4 {n | 2 ≤ n} law ff supp lawInv moments 1 4 petal
    possible (by rw [petalOrder];decide) initP initOk untouched
  dsimp only at lower
  obtain ⟨C,B,_,_,N,hN⟩ := lower
  obtain ⟨m,hm⟩ := exists_nat_gt (B+3)
  let n := m+N+2
  have hn : 2 ≤ n := by unfold n;omega
  have big : B+3 < (n:ℝ) := hm.trans_le (by exact_mod_cast (show m ≤ n by unfold n;omega))
  have hp : 0 < n := by omega
  have hx := (hN n hn hp (by unfold n;omega)).2.trans (before hn)
  have c : Nat.card (GeneralInclusion (generalPrunedGraph petal initP initOk)
      (generalPrunedGraph petal initP initOk)) = 1 := oneAuto
  rw [c,petalOrder] at hx
  have hn' : (n:ℝ) ≠ 0 := by positivity
  norm_num at hx
  field_simp at hx
  linarith

end Sub.S11023
