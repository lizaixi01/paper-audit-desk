import Mathlib
import Audit.A3234
import Audit.A3234s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3234s8

open SimpleGraph Finset Audit.A3234s8
open scoped Classical
universe u v
variable {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {r : ℕ}

private def event (G : SimpleGraph V) (b : Bool) (v : V) (I : Finset V) : Prop :=
  if b then v ∈ I else ∀ w ∈ I, ¬ G.Adj v w

private noncomputable def pV (G : SimpleGraph V) (z : ℝ) (b : Bool) (v : V) :=
  hcProb V G z (event G b v)

private noncomputable def joint (G : SimpleGraph V) (z : ℝ) (b : Bool) (u : Fin r → V) :=
  hcProb V G z (fun I => ∀ i, event G b (u i) I)

private def corr (G : SimpleGraph V) (u : Fin r → V) (z : ℝ) : Prop :=
  ∀ b : Bool, (∏ i, pV G z b (u i)) ≤ joint G z b u ∧
    (0 < z → (∃ i j, i ≠ j ∧ u i ≠ u j ∧ G.Reachable (u i) (u j)) →
      (∏ i, pV G z b (u i)) < joint G z b u)

private theorem hcbounds (G : SimpleGraph V) (z : ℝ) (hz : 0 ≤ z) (P : Finset V → Prop) :
    0 ≤ hcProb V G z P ∧ hcProb V G z P ≤ 1 := by
  have pos (s : Finset (Finset V)) : 0 ≤ ∑ I ∈ s, z ^ I.card :=
    sum_nonneg (fun i _ => pow_nonneg hz _)
  have m : 0 < indepPoly V G z := by
    apply sum_pos' (fun _ _ => pow_nonneg hz _)
    exact ⟨∅, by simp [indepFamily], by simp⟩
  refine ⟨div_nonneg (pos _) m.le, (div_le_one m).mpr ?_⟩
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => pow_nonneg hz _)

private theorem smaller {α : Type*} [DecidableEq α] (s : Finset α) (f : α → V) (p : V → ℝ)
    (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) :
    (∏ i ∈ s, p (f i)) ≤ ∏ x ∈ s.image f, p x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,image_insert]
    by_cases h : f a ∈ s.image f
    · rw [insert_eq_of_mem h]
      exact le_trans (mul_le_of_le_one_left (prod_nonneg (fun i _ => (hp _).1)) (hp _).2) ih
    · rw [prod_insert h]
      exact mul_le_mul_of_nonneg_left ih (hp _).1


private theorem sameFamily (e : G ≃g H) (I : Finset V) :
    I ∈ indepFamily V G ↔ e.toEquiv.finsetCongr I ∈ indepFamily W H := by
  simp only [indepFamily,mem_filter,mem_powerset,subset_univ,true_and,Set.Pairwise,
    mem_coe,Equiv.finsetCongr_apply]
  have he (x y : V) : H.Adj (e x) (e y) ↔ G.Adj x y := e.map_rel_iff
  constructor
  · intro h x hx y hy hne adj
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact h ha hb (fun d => hne (by rw [d])) ((he a b).mp adj)
  · intro h x hx y hy hne adj
    exact h (mem_map.mpr ⟨x,hx,rfl⟩) (mem_map.mpr ⟨y,hy,rfl⟩)
      (e.injective.ne hne) ((he x y).mpr adj)

private theorem sameEvent (e : G ≃g H) (I : Finset V) (b : Bool) (x : V) :
    event G b x I ↔ event H b (e x) (e.toEquiv.finsetCongr I) := by
  have he (y : V) : H.Adj (e x) (e y) ↔ G.Adj x y := e.map_rel_iff
  cases b
  · simp only [event,Bool.false_eq_true,if_false,Equiv.finsetCongr_apply]
    constructor
    · intro h y hy adj
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hy
      exact h a ha ((he a).mp adj)
    · exact fun h y hy adj => h _ (mem_map.mpr ⟨y,hy,rfl⟩) ((he y).mpr adj)
  · change x ∈ I ↔ e.toEquiv.toEmbedding x ∈ e.toEquiv.finsetCongr I
    rw [Equiv.finsetCongr_apply,mem_map']

private theorem sameProb (e : G ≃g H) (z : ℝ) (P : Finset V → Prop) (Q : Finset W → Prop)
    (h : ∀ I, P I ↔ Q (e.toEquiv.finsetCongr I)) : hcProb V G z P = hcProb W H z Q := by
  unfold hcProb indepPoly
  have m (I : Finset V) : z ^ I.card = z ^ (e.toEquiv.finsetCongr I).card := by
    rw [Equiv.finsetCongr_apply,card_map]
  refine congrArg₂ (· / ·) (sum_equiv e.toEquiv.finsetCongr ?_ (fun I _ => m I))
    (sum_equiv e.toEquiv.finsetCongr (sameFamily e) (fun I _ => m I))
  intro I
  simp only [mem_filter,sameFamily e,h I]

private theorem sameCorr (e : G ≃g H) (u : Fin r → V) (z : ℝ) :
    corr G u z ↔ corr H (fun i => e (u i)) z := by
  have h (b : Bool) (x : V) : pV G z b x = pV H z b (e x) :=
    sameProb e z _ _ (fun I => sameEvent e I b x)
  have j (b : Bool) : joint G z b u = joint H z b (fun i => e (u i)) :=
    sameProb e z _ _ (fun I => forall_congr' fun i => sameEvent e I b (u i))
  simp only [corr,h,j,Iso.reachable_iff,ne_eq,e.injective.eq_iff]

private def sameSide (G : SimpleGraph V) : Prop :=
  ∀ c : V → Bool, (∀ x y, G.Adj x y → c x ≠ c y) →
    ∀ n : ℕ, 2 ≤ n → ∀ u : Fin n → V, Function.Injective u → (∀ i, c (u i) = true) →
      ∀ z : ℝ, 0 ≤ z → corr G u z

private theorem move (e : G ≃g H) (h : sameSide H) : sameSide G := by
  intro c hc n hn u hu hcu z hz
  apply (sameCorr e u z).mpr
  have hcol (a b : W) (hab : H.Adj a b) : c (e.symm a) ≠ c (e.symm b) :=
    hc _ _ (e.symm.map_rel_iff.mpr hab)
  apply h (fun a => c (e.symm a)) hcol n hn _ (e.injective.comp hu) _ z hz
  intro i
  simpa using hcu i

private theorem extend (h : sameSide G) (c : V → Bool)
    (hc : ∀ x y, G.Adj x y → c x ≠ c y) (hr : 2 ≤ r)
    (u : Fin r → V) (hcu : ∀ i, c (u i) = true) (z : ℝ) (hz : 0 ≤ z) : corr G u z := by
  let S := univ.image u
  have incl (i : Fin r) : u i ∈ S := mem_image_of_mem u (mem_univ i)
  intro b
  have bound : (∏ i, pV G z b (u i)) ≤ ∏ x ∈ S, pV G z b x :=
    smaller univ u _ (fun t => hcbounds G z hz (event G b t))
  by_cases hs : S.card ≤ 1
  · let i : Fin r := ⟨0,by omega⟩
    have same (j : Fin r) : u j = u i := card_le_one.mp hs _ (incl j) _ (incl i)
    have eq : S = {u i} := by
      ext x
      rw [mem_singleton]
      exact ⟨fun hx => card_le_one.mp hs x hx _ (incl i),fun hx => hx.symm ▸ incl i⟩
    have ep : joint G z b u = pV G z b (u i) := by
      unfold joint pV
      congr 1
      funext I
      exact propext ⟨fun t => t i,fun t j => by rw [same j];exact t⟩
    rw [eq,prod_singleton] at bound
    rw [ep]
    refine ⟨bound,?_⟩
    rintro _ ⟨a,d,_,hneq,_⟩
    exact (hneq ((same a).trans (same d).symm)).elim
  let e := S.equivFin.symm
  let w : Fin S.card → V := fun i => (e i).val
  have hi : Function.Injective w := Subtype.val_injective.comp e.injective
  have co (x : V) : x ∈ S ↔ ∃ i, w i = x := by
    constructor
    · intro hx
      obtain ⟨i,hi'⟩ := e.surjective ⟨x,hx⟩
      exact ⟨i,congrArg Subtype.val hi'⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property
  have cw (i : Fin S.card) : c (w i) = true := by
    obtain ⟨a,_,ha⟩ := mem_image.mp (show w i ∈ S from (e i).property)
    rw [← ha]
    exact hcu a
  obtain ⟨le,lt⟩ := h c hc _ (by omega) w hi cw z hz b
  have prod_eq : (∏ x ∈ S, pV G z b x) = ∏ i, pV G z b (w i) := by
    have him : univ.image w = S := by ext x; simp only [mem_image,mem_univ,true_and,co]
    exact (congrArg (fun t => ∏ x ∈ t, pV G z b x) him.symm).trans (prod_image hi.injOn)
  rw [prod_eq] at bound
  have ep : joint G z b u = joint G z b w := by
    unfold joint
    congr 1
    funext I
    apply propext
    constructor
    · intro t i
      obtain ⟨a,_,ha⟩ := mem_image.mp (show w i ∈ S from (e i).property)
      rw [← ha]
      exact t a
    · intro t i
      obtain ⟨a,ha⟩ := (co _).mp (incl i)
      rw [← ha]
      exact t a
  rw [ep]
  refine ⟨bound.trans le,?_⟩
  rintro hpos ⟨i,j,_,hne,hreach⟩
  obtain ⟨a,ha⟩ := (co _).mp (incl i)
  obtain ⟨d,hd⟩ := (co _).mp (incl j)
  rw [← ha,← hd] at hne hreach
  exact bound.trans_lt (lt hpos ⟨a,d,fun k => hne (congrArg w k),hne,hreach⟩)

private theorem partA :
    Audit.A3234.claim_8 ↔ ∀ (X : Type) [Fintype X] [DecidableEq X]
      (A : SimpleGraph X), sameSide A := by
  have base {X : Type} [Fintype X] [DecidableEq X] (A : SimpleGraph X)
      [DecidableRel A.Adj] : Audit.A3234.indepSets A = indepFamily X A := by
    ext I
    simp only [Audit.A3234.indepSets,indepFamily,mem_filter,mem_univ,mem_powerset,
      subset_univ,true_and,Set.Pairwise,mem_coe,Audit.A3234.IsIndep]
    exact ⟨fun h {_} ha {_} hb _ => h _ ha _ hb,fun h _ ha _ hb a => h ha hb a.ne a⟩
  have bind {X : Type} [Fintype X] [DecidableEq X] (A : SimpleGraph X)
      [DecidableRel A.Adj] {n : ℕ} (u : Fin n → X) (z : ℝ) (hu : Function.Injective u) :
      (let S := univ.image u
       (∏ i, Audit.A3234.probIndepSub A z {u i} ≤ Audit.A3234.probIndepSub A z S ∧
        ∏ i, Audit.A3234.probUncovSub A z {u i} ≤ Audit.A3234.probUncovSub A z S) ∧
       (0 < z → (∃ i j, i ≠ j ∧ A.Reachable (u i) (u j)) →
        ∏ i, Audit.A3234.probIndepSub A z {u i} < Audit.A3234.probIndepSub A z S ∧
        ∏ i, Audit.A3234.probUncovSub A z {u i} < Audit.A3234.probUncovSub A z S)) ↔
      corr A u z := by
    have point (x : X) : Audit.A3234.probIndepSub A z {x} = pV A z true x := by
      simp [Audit.A3234.probIndepSub,Audit.A3234.indepPoly,pV,event,hcProb,indepPoly,base]
    have unc (x : X) : Audit.A3234.probUncovSub A z {x} = pV A z false x := by
      simp [Audit.A3234.probUncovSub,Audit.A3234.indepPoly,Audit.A3234.isUncovered,pV,event,
        hcProb,indepPoly,base]
    have jp : Audit.A3234.probIndepSub A z (univ.image u) = joint A z true u := by
      have ss (I : Finset X) : (univ.image u ⊆ I) ↔ ∀ i, u i ∈ I := by
        simp [Finset.subset_iff]
      simp only [Audit.A3234.probIndepSub,Audit.A3234.indepPoly,joint,event,hcProb,indepPoly,
        base,ss,if_true]
    have ju : Audit.A3234.probUncovSub A z (univ.image u) = joint A z false u := by
      simp [Audit.A3234.probUncovSub,Audit.A3234.indepPoly,Audit.A3234.isUncovered,joint,
        event,hcProb,indepPoly,base]
    simp only [point,unc,jp,ju]
    constructor
    · rintro ⟨⟨a,d⟩,h⟩ b
      cases b
      · refine ⟨d,?_⟩
        rintro hz ⟨i,j,hne,_,hr⟩
        exact (h hz ⟨i,j,hne,hr⟩).2
      · refine ⟨a,?_⟩
        rintro hz ⟨i,j,hne,_,hr⟩
        exact (h hz ⟨i,j,hne,hr⟩).1
    · intro h
      refine ⟨⟨(h true).1,(h false).1⟩,?_⟩
      rintro hz ⟨i,j,hn,hr⟩
      exact ⟨(h true).2 hz ⟨i,j,hn,hu.ne hn,hr⟩,(h false).2 hz ⟨i,j,hn,hu.ne hn,hr⟩⟩
  constructor
  · intro h X _ _ A c hc n hn u hu hcu z hz
    exact (bind A u z hu).mp (h X A c hc n hn u hu hcu z hz)
  · intro h X _ _ A _ c hc n hn u hu hcu z hz
    exact (bind A u z hu).mpr (h X A c hc n hn u hu hcu z hz)

private theorem getCorr (h : Audit.A3234s8.claim_1.{u}) (G : SimpleGraph V) : sameSide G := by
  intro c hc n hn u hu side z hz
  let E := univ.filter (fun x => c x = true)
  let O := univ.filter (fun x => c x = false)
  have ee (x : V) : x ∈ E ↔ c x = true := by simp [E]
  have oo (x : V) : x ∈ O ↔ c x = false := by simp [O]
  have dis : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro x he ho
    exact (by decide : true ≠ false) (((ee _).mp he).symm.trans ((oo _).mp ho))
  have env : E ∪ O = univ := by
    ext x
    simp only [mem_union,ee,oo,mem_univ,iff_true]
    cases c x <;> simp
  have a (x : V) (hx : x ∈ E) (y : V) (hy : y ∈ E) (adj : G.Adj x y) : False :=
    hc x y adj (((ee _).mp hx).trans ((ee _).mp hy).symm)
  have d (x : V) (hx : x ∈ O) (y : V) (hy : y ∈ O) (adj : G.Adj x y) : False :=
    hc x y adj (((oo _).mp hx).trans ((oo _).mp hy).symm)
  obtain ⟨ap,dp,lt⟩ := h V G E O dis env a d n hn u (fun i => (ee _).mpr (side i)) z hz
  intro b
  cases b
  · exact ⟨dp,fun hp he => (lt hp he).2⟩
  · exact ⟨ap,fun hp he => (lt hp he).1⟩

theorem solution : Audit.A3234.claim_8 ↔ Audit.A3234s8.claim_1.{u} := by
  rw [partA]
  constructor
  · intro h V _ _ G _ E O dis cov ee oo n hn u hu z hz
    have t : sameSide G := move (Iso.map (Fintype.equivFin V) G) (h _ _)
    let c := fun x => decide (x ∈ E)
    have oc (x : V) (hx : x ∉ E) : x ∈ O :=
      (mem_union.mp (show x ∈ E ∪ O by rw [cov];exact mem_univ _)).resolve_left hx
    have hc (x y : V) (adj : G.Adj x y) : c x ≠ c y := by
      by_cases hx : x ∈ E
      · have hy : y ∉ E := fun k => ee x hx y k adj
        simp [c,hx,hy]
      · have hy : y ∈ E := by
          by_contra k
          exact oo x (oc x hx) y (oc y k) adj
        simp [c,hx,hy]
    have q := extend t c hc hn u (fun i => by simp [c,hu i]) z hz
    exact ⟨(q true).1,(q false).1,fun hp he => ⟨(q true).2 hp he,(q false).2 hp he⟩⟩
  · intro h X _ _ G
    exact move (Iso.map (Equiv.ulift.{u,0} (α := X)).symm G) (getCorr h _)

end Sub.S3234s8
