import Mathlib
import Audit.A3450

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8326

open Audit.A3450

open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {a : ℝ} {k : ℕ} {P : Finpartition (univ : Finset V)}

private lemma balanced (hp : P.IsEquipartition) (hk : 0 < P.parts.card)
    (S : Finset V) (hs : S ∈ P.parts) :
    S.card = ⌊(Fintype.card V : ℝ) / (P.parts.card : ℝ)⌋₊ ∨
    S.card = ⌈(Fintype.card V : ℝ) / (P.parts.card : ℝ)⌉₊ := by
  let m := Fintype.card V / P.parts.card
  have h (T) (ht : T ∈ P.parts) : T.card = m ∨ T.card = m+1 := by
    simpa only [card_univ,m] using hp.card_parts_eq_average ht
  rw [Nat.floor_div_eq_div]
  rcases h S hs with he | he
  · exact .inl he
  have hlt : m*P.parts.card < Fintype.card V := by
    calc
      _ = ∑ _T ∈ P.parts, m := by rw [sum_const,smul_eq_mul,mul_comm]
      _ < ∑ T ∈ P.parts, T.card := by
        apply sum_lt_sum
        · intro T ht; have := h T ht; omega
        exact ⟨S,hs,by omega⟩
      _ = _ := P.sum_card_parts.trans card_univ
  right
  rw [he,eq_comm,Nat.ceil_eq_iff (Nat.succ_ne_zero m),Nat.succ_sub_one]
  have hk' : 0 < (P.parts.card:ℝ) := by exact_mod_cast hk
  constructor
  · exact (lt_div_iff₀ hk').mpr (by exact_mod_cast hlt)
  · have hu := Nat.lt_floor_add_one ((Fintype.card V : ℝ) / (P.parts.card : ℝ))
    rw [Nat.floor_div_eq_div] at hu
    push_cast
    exact hu.le

private def densePair (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) (U W : Finset V) :=
  U ≠ W ∧ G.IsUniform (a/32) U W ∧ a/2 ≤ (G.edgeDensity U W:ℝ)

omit [Fintype V] [DecidableEq V] in
private lemma pair_symm {U W : Finset V} (h : densePair G a U W) :
    densePair G a W U :=
  ⟨h.1.symm,h.2.1.symm,by rw [G.edgeDensity_comm]; exact h.2.2⟩

private noncomputable def badPairs (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ)
    (p : Fin k → Finset V) :=
  univ.filter (fun q : Fin k × Fin k => ¬densePair G a (p q.1) (p q.2))

private def thrown (G : SimpleGraph V) [DecidableRel G.Adj] (p : Fin k → Finset V)
    (I : Finset (Fin k × Fin k)) :=
  I.biUnion (fun q => edgesBetween G (p q.1) (p q.2))

private lemma between {U W : Finset V} {e : Sym2 V} :
    e ∈ edgesBetween G U W ↔ ∃ x ∈ U, ∃ y ∈ W, G.Adj x y ∧ e = s(x,y) := by
  rw [edgesBetween,mem_filter]
  constructor
  · rintro ⟨h,x,hx,y,hy,rfl⟩
    exact ⟨x,hx,y,hy,by simpa using h,rfl⟩
  · rintro ⟨x,hx,y,hy,h,rfl⟩
    exact ⟨by simpa using h,x,hx,y,hy,rfl⟩

-- Keep a large gap between the density cutoff and regularity parameter.
-- For graphs above the finite size cutoff the number of parts is at
-- most one eighth of the number of vertices.
private lemma discarded [Nonempty V] (ha : 0 < a) (hp : P.IsEquipartition)
    (hu : P.IsUniform G (a/32)) (hl : 4/(a/4) ≤ (P.parts.card:ℝ))
    (hk : 8*P.parts.card ≤ Fintype.card V)
    {p : Fin k → Finset V} (hm : ∀ i, p i ∈ P.parts) :
    ((thrown G p (badPairs G a p)).card:ℝ) ≤ a * (Fintype.card V:ℝ)^2 := by
  let A := (P.nonUniforms G (a/32)).biUnion (fun q => q.1 ×ˢ q.2)
  let B := P.parts.biUnion Finset.offDiag
  let C := (P.sparsePairs G (a/2)).biUnion (fun q => G.interedges q.1 q.2)
  let pack (q : V × V) := s(q.1,q.2)
  have hs : thrown G p (badPairs G a p) ⊆ (A ∪ B ∪ C).image pack := by
    intro e he
    obtain ⟨⟨i,j⟩,hij,h⟩ := mem_biUnion.mp he
    obtain ⟨x,hx,y,hy,hxy,rfl⟩ := between.mp h
    refine mem_image.mpr ⟨(x,y),?_,rfl⟩
    by_cases ht : p i = p j
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨p i,hm _,mem_offDiag.mpr ⟨hx,ht.symm ▸ hy,hxy.ne⟩⟩))
    by_cases hr : G.IsUniform (a/32) (p i) (p j)
    · have hd : (G.edgeDensity (p i) (p j):ℝ) < a/2 := lt_of_not_ge
        (fun h' => (mem_filter.mp hij).2 ⟨ht,hr,h'⟩)
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨(p i,p j),by simp [hm,ht,hd],mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hxy⟩⟩)
    exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
      ⟨(p i,p j),by simp [hm,ht,hr],mem_product.mpr ⟨hx,hy⟩⟩))
  have hA : (A.card:ℝ) < 4*(a/32)*(Fintype.card V:ℝ)^2 := by
    simpa only [card_univ] using hp.sum_nonUniforms_lt univ_nonempty (by positivity) hu
  have hB : (B.card:ℝ) ≤ a/4/2*(Fintype.card V:ℝ)^2 := by
    simpa only [card_univ] using hp.card_biUnion_offDiag_le (by positivity) hl
  have hC : (C.card:ℝ) ≤ a/2*((Fintype.card V:ℝ)+P.parts.card)^2 := by
    simpa only [card_univ] using hp.card_interedges_sparsePairs_le'
      (G := G) (show 0 ≤ a/2 by positivity)
  have hC' : (C.card:ℝ) ≤ a/2*((Fintype.card V:ℝ)+(Fintype.card V:ℝ)/8)^2 := by
    have hk' : (P.parts.card:ℝ) ≤ (Fintype.card V:ℝ)/8 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8),mul_comm]
      exact_mod_cast hk
    exact hC.trans (by gcongr)
  have hc : (thrown G p (badPairs G a p)).card ≤ A.card+B.card+C.card :=
    ((card_le_card hs).trans card_image_le).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hcr : ((thrown G p (badPairs G a p)).card:ℝ) ≤ (A.card:ℝ)+B.card+C.card :=
    by exact_mod_cast hc
  linarith [mul_nonneg ha.le (sq_nonneg (Fintype.card V:ℝ))]

private lemma surviving {p : Fin k → Finset V}
    (hp : ∀ v : V, ∃! i, v ∈ p i)
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (he : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u,v) ∉ thrown G p (badPairs G a p))
    {i j : Fin k} (h : (edgesBetween H (p i) (p j)).Nonempty) :
    densePair G a (p i) (p j) ∧
      ∀ u ∈ p i, ∀ v ∈ p j, G.Adj u v → H.Adj u v := by
  obtain ⟨e,hm⟩ := h
  obtain ⟨x,hx,y,hy,had,rfl⟩ := between.mp hm
  obtain ⟨hxy,hout⟩ := (he x y).mp had
  have gd : densePair G a (p i) (p j) := by
    by_contra hg
    exact hout (mem_biUnion.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hg⟩,
      between.mpr ⟨x,hx,y,hy,hxy,rfl⟩⟩)
  refine ⟨gd,?_⟩
  intro u hu v hv huv
  apply (he _ _).mpr
  refine ⟨huv,?_⟩
  intro hc
  obtain ⟨⟨r,s⟩,hrs,hb⟩ := mem_biUnion.mp hc
  have hno : ¬densePair G a (p r) (p s) := (mem_filter.mp hrs).2
  obtain ⟨w,hw,z,hz,_,eq⟩ := between.mp hb
  change w ∈ p r at hw
  change z ∈ p s at hz
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [(hp _).unique hw hu,(hp _).unique hz hv] at hno
    exact hno gd
  rw [(hp _).unique hw hv,(hp _).unique hz hu] at hno
  exact hno (pair_symm gd)

private lemma local_triangles (ha : 0 < a) (ha' : a ≤ 1) {p : Fin k → Finset V}
    (hp : ∀ v : V, ∃! i, v ∈ p i)
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (he : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u,v) ∉ thrown G p (badPairs G a p))
    {h i j : Fin k} (hi : (edgesBetween H (p h) (p i)).Nonempty)
    (ij : (edgesBetween H (p i) (p j)).Nonempty)
    (hj : (edgesBetween H (p h) (p j)).Nonempty) :
    a^3*((p h).card:ℝ)*(p i).card*(p j).card/128 ≤
      (((p h ×ˢ (p i ×ˢ p j)).filter
        (fun t => H.Adj t.1 t.2.1 ∧ H.Adj t.2.1 t.2.2 ∧ H.Adj t.1 t.2.2)).card:ℝ) := by
  obtain ⟨⟨_,u1,d1⟩,e1⟩ := surviving hp he hi
  obtain ⟨⟨_,u2,d2⟩,e2⟩ := surviving hp he hj
  obtain ⟨⟨_,u3,d3⟩,e3⟩ := surviving hp he ij
  have hw : a/32 ≤ a/4 := by linarith
  have hd : 2*(a/4) = a/2 := by ring
  have hcount := G.triangle_counting' (hd.le.trans d1) (u1.mono hw)
    (hd.le.trans d2) (u2.mono hw) (hd.le.trans d3) (u3.mono hw)
  have hlow : a^3/128 ≤ (1-2*(a/4))*(a/4)^3 := by
    linarith [mul_le_mul_of_nonneg_right ha' (show 0 ≤ a^3 by positivity)]
  calc
    _ = a^3/128 * (p h).card * (p i).card * (p j).card := by ring
    _ ≤ (1-2*(a/4))*(a/4)^3 * (p h).card * (p i).card * (p j).card := by gcongr
    _ ≤ _ := by
      refine hcount.trans (Nat.cast_le.mpr (card_le_card ?_))
      rintro ⟨x,y,z⟩ hm
      obtain ⟨hm,hxy,hxz,hyz⟩ := mem_filter.mp hm
      obtain ⟨hx,hw⟩ := mem_product.mp hm
      obtain ⟨hy,hz⟩ := mem_product.mp hw
      exact mem_filter.mpr ⟨hm,e1 _ hx _ hy hxy,e3 _ hy _ hz hyz,e2 _ hx _ hz hxz⟩

theorem prove_claim_34 : Audit.A3450.claim_34 := by
  intro a ha
  let L := ⌈4/(a/4)⌉₊
  let M := SzemerediRegularity.bound (a/32) L
  let K := max 1 (max L (8*M))
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K,hK,?_⟩
  intro V _ _ G _
  by_cases htriv : Fintype.card V = 0 ∨ 1 ≤ a
  · let p : Fin 1 → Finset V := fun _ => univ
    refine ⟨1,p,univ,by decide,hK,?_,?_,fun _ => mem_univ _,?_⟩
    · exact fun v => ⟨0,mem_univ _,fun _ _ => Subsingleton.elim _ _⟩
    · intro i
      left
      simp [p]
    let E := thrown G p univ
    have hs : E ⊆ G.edgeFinset := by
      intro e he
      obtain ⟨_,_,h⟩ := mem_biUnion.mp he
      exact (mem_filter.mp h).1
    constructor
    · have hu := (card_le_card hs).trans (G.card_edgeFinset_le_card_choose_two.trans
        (Nat.choose_le_pow _ _))
      have hb : (E.card:ℝ) ≤ (Fintype.card V:ℝ)^2 := by exact_mod_cast hu
      exact hb.trans (htriv.elim (fun h => by simp [h])
        (fun h => le_mul_of_one_le_left (by positivity) h))
    intro H _ he h i j hhi
    obtain ⟨e,hm⟩ := hhi
    obtain ⟨x,hx,y,hy,hxy,rfl⟩ := between.mp hm
    obtain ⟨hg,hn⟩ := (he x y).mp hxy
    exact (hn (mem_biUnion.mpr ⟨(h,i),mem_univ _,between.mpr ⟨x,hx,y,hy,hg,rfl⟩⟩)).elim
  have hn : 0 < Fintype.card V := Nat.pos_of_ne_zero fun h => htriv (.inl h)
  let _ : Nonempty V := Fintype.card_pos_iff.mp hn
  have ha' : a ≤ 1 := le_of_not_ge (fun h => htriv (.inr h))
  by_cases hsmall : Fintype.card V ≤ K
  · let e := Fintype.equivFin V
    let p := fun i => ({e.symm i} : Finset V)
    let I := univ.filter (fun q : Fin (Fintype.card V) × Fin (Fintype.card V) => q.1=q.2)
    refine ⟨Fintype.card V,p,I,hn,hsmall,?_,?_,?_,?_⟩
    · intro v
      refine ⟨e v,by simp [p],?_⟩
      intro i hi
      exact e.symm.injective ((mem_singleton.mp hi).symm.trans (e.symm_apply_apply _).symm)
    · intro i
      left
      have hp : 0 < (Fintype.card V:ℝ) := by exact_mod_cast hn
      rw [div_self hp.ne']
      simp [p]
    · exact fun i => mem_filter.mpr ⟨mem_univ _,rfl⟩
    have hempty : thrown G p I = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨⟨i,j⟩,hij,hg⟩ := mem_biUnion.mp hz
      have h : i=j := (mem_filter.mp hij).2
      subst j
      obtain ⟨x,hx,y,hy,hxy,_⟩ := between.mp hg
      exact hxy.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
    constructor
    · change ((thrown G p I).card:ℝ) ≤ _
      rw [hempty,card_empty,Nat.cast_zero]
      positivity
    intro H _ _ h i j hhi hij hhj
    have adj (u v) (h : (edgesBetween H (p u) (p v)).Nonempty) :
        H.Adj (e.symm u) (e.symm v) := by
      obtain ⟨w,hw⟩ := h
      obtain ⟨x,hx,y,hy,he,_⟩ := between.mp hw
      rwa [mem_singleton.mp hx,mem_singleton.mp hy] at he
    have h1 := adj h i hhi
    have h2 := adj i j hij
    have h3 := adj h j hhj
    simp [p]
    rw [filter_true_of_mem (by intro w hw; rw [mem_singleton.mp hw]; exact ⟨h1,h2,h3⟩),
      card_singleton,Nat.cast_one]
    linarith [pow_le_one₀ ha.le ha' (n := 3)]
  have hlo : L ≤ Fintype.card V := (le_trans (le_max_left _ _) (le_max_right 1 _)).trans
    (le_of_not_ge hsmall)
  obtain ⟨P,hp,hl,hm,hu⟩ := szemeredi_regularity G (show 0 < a/32 by positivity) hlo
  let k := P.parts.card
  let e : Fin k ≃ ↥P.parts := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let p := fun i => (e i).val
  have hpart (i) : p i ∈ P.parts := (e i).property
  have hex (v : V) : ∃! i, v ∈ p i := by
    obtain ⟨S,⟨hs,hv⟩,ht⟩ := P.existsUnique_mem (mem_univ v)
    obtain ⟨i,hi⟩ := e.surjective ⟨S,hs⟩
    refine ⟨i,by simp [p,hi,hv],?_⟩
    intro j hj
    exact e.injective ((Subtype.ext (ht _ ⟨hpart j,hj⟩)).trans hi.symm)
  have hpk : 0 < k := card_pos.mpr (P.parts_nonempty (univ_nonempty.ne_empty))
  have hm' : P.parts.card ≤ M := hm
  have hlarge : K < Fintype.card V := lt_of_not_ge hsmall
  have hK' : 8*M ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨k,p,badPairs G a p,hpk,by unfold k; omega,hex,
    fun i => balanced hp hpk _ (hpart i),?_,?_⟩
  · exact fun i => mem_filter.mpr ⟨mem_univ _,fun h => h.1 rfl⟩
  have hL : 4/(a/4) ≤ (P.parts.card:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hl)
  exact ⟨discarded ha hp hu hL (by omega) hpart,
    fun _ _ he _ _ _ => local_triangles ha ha' hex he⟩

open Real
variable {X : Type} [DecidableEq X] {p c μ : ℝ}

-- Expectation for independent sampling from T. Reveal individual
-- membership bits directly, leaving the sample size random.
private noncomputable def meanOn (p : ℝ) (T : Finset X) (f : Finset X → ℝ) :=
  ∑ U ∈ T.powerset, p^U.card * (1-p)^(T.card-U.card) * f U

private lemma split_bit (p : ℝ) (f : Finset X → ℝ) {T : Finset X} {x : X} (hx : x ∉ T) :
    meanOn p (insert x T) f =
      (1-p)*meanOn p T f + p*meanOn p T (fun U => f (insert x U)) := by
  unfold meanOn
  rw [sum_powerset_insert hx,card_insert_of_notMem hx,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro U hU
    have h := card_le_card (mem_powerset.mp hU)
    rw [show T.card+1-U.card = T.card-U.card+1 by omega,pow_succ (1-p)]
    ring
  apply sum_congr rfl
  intro U hU
  have hn : x ∉ U := fun h => hx (mem_powerset.mp hU h)
  rw [card_insert_of_notMem hn,Nat.add_sub_add_right,pow_succ]
  ring

omit [DecidableEq X] in
private lemma mean_between (hp : 0 ≤ p) (hp' : p ≤ 1) (T : Finset X)
    (f g : Finset X → ℝ) (h : ∀ U ∈ T.powerset, f U ≤ g U) :
    meanOn p T f ≤ meanOn p T g := by
  unfold meanOn
  apply sum_le_sum
  exact fun U hU => mul_le_mul_of_nonneg_left (h U hU)
    (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _))

private lemma mean_plus (T : Finset X) (p c : ℝ) (f : Finset X → ℝ) :
    meanOn p T (fun U => f U+c) = meanOn p T f + c := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp [meanOn]
  | @insert x T hx ih =>
    rw [split_bit _ _ hx,split_bit _ f hx,ih,ih (fun U => f (insert x U))]
    ring

private lemma mix_exp {A B L : ℝ} (hp : 0 ≤ p) (h : A ≤ B)
    (hd : B-A ≤ L) (hl : L ≤ 1) :
    (1-p)*exp A+p*exp B ≤ exp ((1-p)*A+p*B+p*L^2) := by
  have h1 := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le
    (show |B-A| ≤ 1 by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith))
  have h2 : exp (B-A) - 1 ≤ B-A + L^2 := by nlinarith
  rw [show (1-p)*A+p*B+p*L^2 = A + (p*(B-A) + p*L^2) by ring,exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos A).le)
  rw [show exp B = exp A*exp (B-A) by rw [←exp_add]; congr 1; ring]
  linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ exp A*p from mul_nonneg (exp_pos _).le hp)]

private lemma moment_bound (hp : 0 ≤ p) (hp' : p ≤ 1) (hμ : 0 ≤ μ) (hc : μ*c ≤ 1)
    (T : Finset X) (f : Finset X → ℝ)
    (h : ∀ U : Finset X, ∀ y ∉ U, f U ≤ f (insert y U) ∧ f (insert y U) ≤ f U + c) :
    meanOn p T (fun U => exp (μ*f U)) ≤ exp (μ*meanOn p T f + T.card*p*(μ*c)^2) := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp [meanOn]
  | @insert x T hx ih =>
    let g (U : Finset X) := f (insert x U)
    have hg (U : Finset X) (y : X) (hy : y ∉ U) :
        g U ≤ g (insert y U) ∧ g (insert y U) ≤ g U + c := by
      by_cases he : y=x
      · have h' := h U y hy
        subst y
        simp only [g,insert_idem,le_refl,true_and]
        linarith
      unfold g
      rw [insert_comm x y]
      exact h _ _ (by simp [he,hy])
    have hfU (U : Finset X) (hU : U ∈ T.powerset) :=
      h U x (fun h' => hx (mem_powerset.mp hU h'))
    have h1 := mean_between hp hp' T f g (fun U hu => (hfU U hu).1)
    have h2 := mean_between hp hp' T g (fun U => f U+c) (fun U hu => (hfU U hu).2)
    rw [mean_plus] at h2
    let R := (T.card:ℝ)*p*(μ*c)^2
    have he := mix_exp hp
      (show μ*meanOn p T f+R ≤ μ*meanOn p T g+R by gcongr)
      (show μ*meanOn p T g+R-(μ*meanOn p T f+R) ≤ μ*c by
        linarith [mul_le_mul_of_nonneg_left h2 hμ]) hc
    rw [split_bit _ _ hx,split_bit _ f hx,card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih f h) (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left (ih g hg) hp)).trans (he.trans ?_)
    exact le_of_eq (by congr 1; unfold R g; ring)

variable [Fintype X] [Nonempty X]

private lemma concentrate {η : ℝ} (hη : 0 < η) (hη' : η ≤ 28)
    (hp : 0 < p) (hp' : p ≤ 1) (f : Finset X → ℝ)
    (he : binomExpect p f ≤ η/2)
    (h : ∀ U : Finset X, ∀ y ∉ U,
      f U ≤ f (insert y U) ∧ f (insert y U) ≤ f U + 2/(p*Fintype.card X)) :
    binomProb p (fun U => η < f U) ≤ Real.exp (-(η^2*p*Fintype.card X/144)) := by
  let N : ℝ := Fintype.card X
  let μ := η*p*N/56
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hμ : 0 < μ := by unfold μ; positivity
  have hbit : μ * (2/(p*N)) = η/28 := by unfold μ; field_simp; ring
  have hmg := moment_bound hp.le hp' hμ.le (show μ*(2/(p*N)) ≤ 1 by rw [hbit]; linarith)
    univ f h
  have hmark : binomProb p (fun U => η < f U) * exp (μ*η) ≤
      meanOn p univ (fun U => exp (μ*f U)) := by
    rw [binomProb,meanOn,powerset_univ,card_univ,sum_mul]
    apply sum_le_sum
    intro U _
    have hw : 0 ≤ p^U.card*(1-p)^(Fintype.card X-U.card) :=
      mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (sub_nonneg.mpr hp') _)
    split
    next hh =>
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hh.le hμ.le)) hw
    next =>
      rw [zero_mul]
      exact mul_nonneg hw (exp_pos _).le
  have ha : meanOn p univ f = binomExpect p f := by rw [meanOn,powerset_univ,card_univ]; rfl
  rw [ha,card_univ,hbit] at hmg
  apply le_of_mul_le_mul_right _ (exp_pos (μ*η))
  apply le_trans (hmark.trans hmg)
  rw [←exp_add,exp_le_exp]
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left he hμ.le) _) ?_
  change μ*(η/2)+N*p*(η/28)^2 ≤ -(η^2*p*N/144)+μ*η
  unfold μ
  linarith [show 0 ≤ η^2*p*N by positivity]

omit [DecidableEq X] in
private lemma l1_bound {η : ℝ} {f : Finset X → X → ℝ}
    (h : ∀ U x, 0 ≤ f U x)
    (hmean : ∀ x, binomExpect p (fun U => f U x) ≤ η/2) :
    binomExpect p (fun U => L1Norm (f U)) ≤ η/2 := by
  have hN : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he (U : Finset X) : L1Norm (f U) = (Fintype.card X:ℝ)⁻¹ * ∑ x, f U x := by
    unfold L1Norm
    simp only [abs_of_nonneg (h U _)]
  have hsum : binomExpect p (fun U => L1Norm (f U)) =
      (Fintype.card X:ℝ)⁻¹ * ∑ x, binomExpect p (fun U => f U x) := by
    simp only [binomExpect,he]
    rw [sum_comm (f := fun x (U : Finset X) =>
      p^U.card*(1-p)^(Fintype.card X-U.card)*f U x),mul_sum]
    exact sum_congr rfl fun U _ => by rw [←mul_sum,mul_left_comm]
  rw [hsum,inv_mul_le_iff₀ hN]
  exact (sum_le_sum (s := univ) (fun x _ => hmean x)).trans
    (by rw [sum_const,card_univ,nsmul_eq_mul])

private def replaceAt (f : Fin k → X → ℝ) (j : Fin k) (g : X → ℝ) :=
  fun i => if i=j then g else f i

omit [Fintype X] [Nonempty X] in
private lemma same_conv (S : Finset (Fin k → X)) (j : Fin k)
    {f g : Fin k → X → ℝ} (h : ∀ i, i ≠ j → f i = g i) : conv S j f = conv S j g := by
  funext x
  unfold conv avg
  congr 1
  apply sum_congr rfl
  intro s _
  exact prod_congr rfl fun i hi => congrFun (h i (mem_erase.mp hi).1) _

private lemma transfer_sum {S : Finset (Fin k → X)} (hs : IsHomogeneous S)
    {j b : Fin k} (hjb : j ≠ b) (μ : Fin k → X → ℝ) (g : X → ℝ) :
    (Fintype.card X:ℝ)⁻¹ * (∑ x, conv S j (replaceAt μ b g) x) =
      innerProd g (conv S b (replaceAt μ j (fun _ => 1))) := by
  rcases eq_empty_or_nonempty S with rfl | hne
  · simp [innerProd,conv,avg,S_j]
  let w := replaceAt (replaceAt μ b g) j (fun _ => 1)
  have h1 : conv S j w = conv S j (replaceAt μ b g) :=
    same_conv S j fun i hi => by simp [w,replaceAt,hi]
  have h2 : conv S b w = conv S b (replaceAt μ j (fun _ => 1)) :=
    same_conv S b fun i hi => by simp [w,replaceAt,hi]
  have e := (avg_prod_eq_innerProd_conv S hne hs j w).symm.trans
    (avg_prod_eq_innerProd_conv S hne hs b w)
  rw [h1,h2,show w j = (fun _ => 1) by simp [w,replaceAt],
    show w b = g by simp [w,replaceAt,hjb.symm]] at e
  simpa only [innerProd,one_mul] using e

omit [Nonempty X] in
private lemma sum_weight (U : Finset X) (p : ℝ) (g : X → ℝ) :
    innerProd (assocMeas p U) g = (Fintype.card X:ℝ)⁻¹ * ∑ x ∈ U, p⁻¹*g x := by
  unfold innerProd
  simp only [assocMeas,ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter]

omit [Fintype X] [Nonempty X] in
private lemma prod_real {T : Finset (Fin k)} {f g : Fin k → ℝ} (h : ∀ i ∈ T, 0 ≤ f i)
    (h' : ∀ i ∈ T, f i ≤ g i) : T.prod f ≤ T.prod g := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [prod_insert hi,prod_insert hi]
    have hm : T ⊆ insert i T := subset_insert _ _
    exact mul_le_mul (h' i (mem_insert_self _ _))
      (ih (fun j hj => h j (hm hj)) (fun j hj => h' j (hm hj)))
      (prod_nonneg fun j hj => h j (hm hj))
      ((h i (mem_insert_self _ _)).trans (h' i (mem_insert_self _ _)))

omit [Fintype X] [Nonempty X] in
private lemma raw_mono (S : Finset (Fin k → X)) (j b : Fin k) (μ : Fin k → X → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hp : 0 < p) (U : Finset X) (y x : X) :
    conv S j (replaceAt μ b (assocMeas p U)) x ≤
      conv S j (replaceAt μ b (assocMeas p (insert y U))) x := by
  unfold conv avg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro s _
  apply prod_real
  · intro i _
    simp only [replaceAt]
    split
    next => unfold assocMeas; split <;> positivity
    exact hμ _ _
  intro i _
  by_cases hi : i=b
  · subst i
    simp only [replaceAt,ite_true,assocMeas,mem_insert]
    split_ifs <;> first | positivity | tauto
  simp [replaceAt,hi]

private noncomputable def lossAt (S : Finset (Fin k → X)) (j b : Fin k) (μ : Fin k → X → ℝ)
    (p : ℝ) (U : Finset X) (x : X) :=
  conv S j (replaceAt μ b (assocMeas p U)) x -
    cappedConv S j (replaceAt μ b (assocMeas p U)) x

omit [Fintype X] [Nonempty X] in
private lemma loss_nn (S : Finset (Fin k → X)) (j b : Fin k) (μ : Fin k → X → ℝ)
    (p : ℝ) (U : Finset X) (x : X) : 0 ≤ lossAt S j b μ p U x :=
  sub_nonneg.mpr (min_le_left _ _)

private lemma loss_step {S : Finset (Fin k → X)} (hs : IsHomogeneous S)
    {j b : Fin k} (hjb : j ≠ b) (μ : Fin k → X → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hp : 0 < p)
    (hconv : ∀ x, conv S b (replaceAt μ j (fun _ => 1)) x ≤ 3/2)
    (U : Finset X) (y : X) (hy : y ∉ U) :
    L1Norm (lossAt S j b μ p U) ≤ L1Norm (lossAt S j b μ p (insert y U)) ∧
    L1Norm (lossAt S j b μ p (insert y U)) ≤
      L1Norm (lossAt S j b μ p U) + 2/(p*Fintype.card X) := by
  let f (T : Finset X) := conv S j (replaceAt μ b (assocMeas p T))
  let g := conv S b (replaceAt μ j (fun _ => 1))
  let z := lossAt S j b μ p
  let N : ℝ := Fintype.card X
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl (T : Finset X) : L1Norm (z T) = N⁻¹ * ∑ x, z T x := by
    unfold L1Norm
    simp only [z,abs_of_nonneg (loss_nn _ _ _ _ _ _ _)]
    rfl
  have hle (x : X) :
      z U x ≤ z (insert y U) x ∧
      z (insert y U) x - z U x ≤ f (insert y U) x - f U x := by
    have h := raw_mono S j b μ hμ hp U y x
    unfold z lossAt cappedConv f
    constructor <;> simp only [min_def] <;> split_ifs <;> linarith
  have hb (T : Finset X) : N⁻¹ * (∑ x, f T x) = N⁻¹ * ∑ v ∈ T, p⁻¹ * g v :=
    (transfer_sum hs hjb μ (assocMeas p T)).trans (sum_weight T p g)
  rw [hl,hl]
  constructor
  · exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => (hle x).1) (by positivity)
  apply sub_le_iff_le_add'.mp
  rw [←mul_sub,←sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => (hle x).2)
    (by positivity : 0 ≤ N⁻¹)) ?_
  rw [sum_sub_distrib,mul_sub,hb,hb,sum_insert hy,mul_add,add_sub_cancel_right]
  have hgy : g y ≤ 3/2 := hconv y
  change N⁻¹ * (p⁻¹ * g y) ≤ 2/(p*N)
  field_simp
  linarith

private lemma clip_bound (bias : claim_27) : claim_29 := by
  intro X _ _ _ k hk S hs σ hσ hpair _ p α hp hp' ha ha' μ hμ hfirst hlast hw
  let η := 28 * α * Real.exp (-(1/(14*α)))
  let j : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨k-1,by omega⟩
  let f := lossAt S j b μ p
  have hjb : j ≠ b := fun h => by have he := congrArg Fin.val h; simp only [j,b] at he; omega
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 28 := by
    have he : Real.exp (-(1/(14*α))) ≤ 1 := Real.exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (by positivity))
    unfold η
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 28*α by positivity)]
  have hE : binomExpect p (fun U => L1Norm (f U)) ≤ η/2 := by
    apply l1_bound (f := f) (fun U x => loss_nn S j b μ p U x)
    intro x
    have h := bias X k hk S hs σ hσ hpair p α hp hp' ha ha' μ hμ hw hfirst x
    exact h.trans (le_of_eq (by unfold η; ring))
  have htail := concentrate hη hη' hp hp' _ hE (loss_step hs hjb μ hμ hp hlast)
  refine htail.trans ?_
  have hn : (1:ℝ) ≤ Fintype.card X := by exact_mod_cast (Fintype.card_pos (α := X))
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact le_mul_of_one_le_left (exp_pos _).le (by linarith)

theorem prove_claim_29 : Audit.A3450.claim_29 := clip_bound Audit.A3450.prove_claim_27

end Sub.S8326
