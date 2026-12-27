import Mathlib
import Audit.A8297

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10369

open Finset SimpleGraph Audit.A8297
open scoped Classical
variable {n : ℕ} {G H : Graph n} {v : Vtx n} {A : Finset (Edge n)}

-- Inclusion-exclusion indexed by exact partitions of the vertex set.
abbrev Rel9 (n : ℕ) := Finset (Vtx n × Vtx n)

noncomputable def ker9 (p : Vtx n → Vtx n) : Rel9 n :=
  univ.filter fun t => p t.1 = p t.2

noncomputable def rel9 (A : Finset (Edge n)) (σ : Perm n) : Rel9 n :=
  univ.filter fun t => (Audit.A8297.sub A).Reachable (σ t.1) (σ t.2)

theorem inKer9 {p : Vtx n → Vtx n} {x y : Vtx n} :
    (x,y) ∈ ker9 p ↔ p x = p y := by simp [ker9]

theorem inRel9 {σ : Perm n} {x y : Vtx n} :
    (x,y) ∈ rel9 A σ ↔ (Audit.A8297.sub A).Reachable (σ x) (σ y) := by simp [rel9]

theorem realized9 (A : Finset (Edge n)) (σ : Perm n) :
    ∃ p, ker9 p = rel9 A σ := by
  let M := Audit.A8297.sub A
  have surj : Function.Surjective M.connectedComponentMk :=
    fun c => ConnectedComponent.ind (G:=M) (fun x => ⟨x,rfl⟩) c
  obtain ⟨f,hf⟩ := surj.hasRightInverse
  refine ⟨fun x => f (M.connectedComponentMk (σ x)),?_⟩
  ext ⟨x,y⟩
  rw [inKer9,inRel9,hf.injective.eq_iff]
  exact ⟨ConnectedComponent.exact,ConnectedComponent.sound⟩

theorem below9 (A : Finset (Edge n)) (σ : Perm n) (p : Vtx n → Vtx n) :
    rel9 A σ ⊆ ker9 p ↔ constantOn (p ∘ σ.symm) A := by
  constructor
  · intro h e
    induction e using Sym2.inductionOn with
    | _ i j =>
      intro he
      apply (monoPair _).mpr
      change p (σ.symm i) = p (σ.symm j)
      apply inKer9.mp
      apply h
      apply inRel9.mpr
      rw [σ.apply_symm_apply,σ.apply_symm_apply]
      by_cases q : i=j
      · rw [q]
      exact ((fromEdgeSet_adj _).mpr ⟨he,q⟩).reachable
  intro h
  obtain ⟨f,hf⟩ := (byComponent _ _).mp h
  rintro ⟨i,j⟩ e
  have eq := ConnectedComponent.sound (inRel9.mp e)
  have a := hf (σ i)
  have b := hf (σ j)
  simp only [Function.comp_apply,σ.symm_apply_apply,eq] at a b
  exact inKer9.mpr (a.trans b.symm)

noncomputable def coeff9 (G : Graph n) (R : Rel9 n) : ℤ :=
  ∑ σ : Perm n, ∑ A ∈ G.edgeFinset.powerset,
    if rel9 A σ = R then (-1:ℤ)^A.card else 0

theorem coeff_sum9 (G : Graph n) (p : Vtx n → Vtx n) :
    ∑ R ∈ (ker9 p).powerset, coeff9 G R = indexed G p := by
  unfold coeff9 indexed
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [sum_comm,colorProduct]
  apply sum_congr rfl
  intro A _
  rw [sum_ite_eq _ _ (fun _ => (-1:ℤ)^A.card)]
  simp only [mem_powerset,below9]

theorem coeff_same9 (h : sameX G H) (R : Rel9 n) : coeff9 G R = coeff9 H R := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases r : ∃ p, ker9 p = R
    · obtain ⟨p,rfl⟩ := r
      let s := (ker9 p).powerset
      have mem : ker9 p ∈ s := mem_powerset.mpr (Subset.refl _)
      have eq : ∑ t ∈ s.erase (ker9 p), coeff9 G t = ∑ t ∈ s.erase (ker9 p), coeff9 H t := by
        refine sum_congr rfl fun t ht => ih t ?_
        exact lt_of_le_of_ne (mem_powerset.mp (mem_of_mem_erase ht)) (ne_of_mem_erase ht)
      have eq' := (coeff_sum9 G p).trans ((h p).trans (coeff_sum9 H p).symm)
      rw [← add_sum_erase _ _ mem,← add_sum_erase _ (coeff9 H) mem,eq] at eq'
      exact add_right_cancel eq'
    · have zero (M : Graph n) : coeff9 M R = 0 := by
        apply sum_eq_zero
        intro σ _
        apply sum_eq_zero
        intro A _
        exact ite_eq_right (fun q => r (by rw [← q]; exact realized9 _ _))
      rw [zero,zero]

noncomputable def pair9 (v : Vtx n) : Rel9 n :=
  univ.filter fun t => (t.1=v ↔ t.2=v)

def single9 (M : Graph n) (v : Vtx n) :=
  ∀ x y, M.Reachable x y ↔ (x=v ↔ y=v)

noncomputable def mass9 (G : Graph n) (v : Vtx n) : ℤ :=
  ∑ A ∈ G.edgeFinset.powerset, if single9 (Audit.A8297.sub A) v then (-1:ℤ)^A.card else 0

theorem rel_single9 (A : Finset (Edge n)) (σ : Perm n) (v : Vtx n) :
    rel9 A σ = pair9 v ↔ single9 (Audit.A8297.sub A) (σ v) := by
  constructor
  · intro h x y
    obtain ⟨i,rfl⟩ := σ.surjective x
    obtain ⟨j,rfl⟩ := σ.surjective y
    rw [← inRel9,h]
    simp [pair9]
  intro h
  ext ⟨x,y⟩
  rw [inRel9,h]
  simp [pair9]

theorem coeff_total9 (G : Graph n) :
    (∑ v, coeff9 G (pair9 v)) = (Fintype.card (Perm n):ℤ) * ∑ v, mass9 G v := by
  unfold coeff9
  rw [sum_comm]
  calc
    _ = ∑ _σ : Perm n, ∑ v, mass9 G v := by
      apply sum_congr rfl
      intro σ _
      rw [← Equiv.sum_comp σ (mass9 G)]
      simp only [mass9,rel_single9]
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem mass_same9 (h : sameX G H) : ∑ v, mass9 G v = ∑ v, mass9 H v := by
  apply mul_left_cancel₀ (show (Fintype.card (Perm n):ℤ) ≠ 0 by positivity)
  rw [← coeff_total9,← coeff_total9]
  exact sum_congr rfl (fun _ _ => coeff_same9 h _)

-- The edges left when all the edges incident to v are removed.
noncomputable def rest9 (G : Graph n) (v : Vtx n) : Finset (Edge n) :=
  G.edgeFinset \ G.incidenceFinset v

theorem inRest9 {e : Edge n} :
    e ∈ rest9 G v ↔ e ∈ G.edgeFinset ∧ v ∉ e := by
  simp only [rest9,mem_sdiff,mem_incidenceFinset,mem_edgeFinset,incidenceSet,Set.mem_ofPred_eq]
  tauto

theorem cardRest9 (G : Graph n) (v : Vtx n) :
    (rest9 G v).card + degreeN G v = G.edgeFinset.card := by
  have l := G.incidenceFinset_subset v
  rw [rest9,card_sdiff_of_subset l,degEq,← card_incidenceFinset_eq_degree]
  exact Nat.sub_add_cancel (card_le_card l)

theorem contained9 (s : A ⊆ G.edgeFinset) (h : single9 (Audit.A8297.sub A) v) :
    A ⊆ rest9 G v := by
  intro e he
  refine inRest9.mpr ⟨s he,?_⟩
  intro m
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp m
  have a := G.mem_edgeSet.mp (mem_edgeFinset.mp (s he))
  have b : (Audit.A8297.sub A).Adj v y := (fromEdgeSet_adj _).mpr ⟨he,a.ne⟩
  exact a.ne (((h _ _).mp b.reachable).mp rfl).symm

theorem lonely9 (s : A ⊆ rest9 G v) (x : Vtx n) :
    (Audit.A8297.sub A).Reachable v x ↔ v=x := by
  refine ⟨fun h => isolated ?_ h,fun e => by rw [e]⟩
  unfold degreeN
  apply card_eq_zero.mpr
  exact eq_empty_of_forall_notMem (fun y hy =>
    (inRest9.mp (s ((fromEdgeSet_adj _).mp (mem_filter.mp hy).2).1)).2 (by simp))

theorem component9 (two : 2 ≤ n) (s : A ⊆ rest9 G v) :
    single9 (Audit.A8297.sub A) v ↔ Nat.card (Audit.A8297.sub A).ConnectedComponent = 2 := by
  let M := Audit.A8297.sub A
  let : Fintype M.ConnectedComponent := Fintype.ofFinite _
  let f := M.connectedComponentMk
  have key (x : Vtx n) : f x = f v ↔ x=v := by
    rw [eq_comm,eq_comm (a:=x) (b:=v),← lonely9 s x]
    exact ⟨ConnectedComponent.exact,ConnectedComponent.sound⟩
  obtain ⟨x,hx⟩ : ∃ x, x ≠ v := by
    by_contra! e
    have le : (univ : Finset (Vtx n)).card ≤ 1 :=
      card_le_one.mpr (fun i _ j _ => (e i).trans (e j).symm)
    simp only [card_univ,Fintype.card_fin] at le
    omega
  have eq : ({f x,f v} : Finset M.ConnectedComponent).card = 2 := by
    simp [(key x).not.mpr hx]
  change single9 M v ↔ Nat.card M.ConnectedComponent = 2
  rw [Nat.card_eq_fintype_card,← card_univ]
  constructor
  · intro h
    have same : ({f x,f v} : Finset M.ConnectedComponent)=univ := by
      ext c
      refine ConnectedComponent.ind (G:=M) ?_ c
      intro y
      have a : f y=f x ∨ f y=f v := by
        by_cases e : y=v
        · right;rw [e]
        left
        exact ConnectedComponent.sound ((h y x).mpr (iff_of_false e hx))
      simpa only [mem_insert,mem_singleton,mem_univ,iff_true] using a
    rwa [← same]
  intro h
  have same : ({f x,f v} : Finset M.ConnectedComponent)=univ :=
    eq_of_subset_of_card_le (subset_univ _) (h.trans eq.symm).le
  have dec (y : Vtx n) : f y=f x ∨ f y=f v := by
    simpa only [mem_insert,mem_singleton] using
      (show f y ∈ ({f x,f v} : Finset M.ConnectedComponent) by rw [same];exact mem_univ _)
  intro a b
  constructor
  · intro p
    rw [← key a,← key b, show f a=f b from ConnectedComponent.sound p]
  intro e
  apply ConnectedComponent.exact
  change f a=f b
  rw [← key a,← key b] at e
  rcases dec a with ha|ha
  · rcases dec b with hb|hb
    · exact ha.trans hb.symm
    exact (e.mpr hb).trans hb.symm
  exact ha.trans (e.mp ha).symm

variable {p : ℕ} {u : Vtx n} {w : G.Walk u u} {e : Edge n}

theorem cycCount9 (hw : w.IsCycle) : w.edges.toFinset.card=w.length := by
  rw [List.toFinset_card_of_nodup hw.1.1.edges_nodup,Walk.length_edges]

theorem big9 (hg : unicyclic G p) : 3 ≤ p ∧ p ≤ n := by
  have ne : ¬ G.IsAcyclic := girth_eq_zero.not.mp (by rw [hg.2.2.1]; exact hg.2.2.2.ne')
  obtain ⟨i,c,h,hc⟩ := exists_girth_eq_length.mpr ne
  rw [← hg.2.2.1]
  refine ⟨three_le_girth ne,?_⟩
  rw [hc,← cycCount9 h]
  refine le_trans ?_ hg.2.1.le
  exact card_le_card (fun e he => mem_edgeFinset.mpr (c.edges_subset_edgeSet (List.mem_toFinset.mp he)))

theorem pos9 (hg : unicyclic G p) (v : Vtx n) : 0 < degreeN G v := by
  by_contra! h
  have a := Nat.eq_zero_of_le_zero h
  have le : (univ : Finset (Vtx n)).card ≤ 1 :=
    card_le_one.mpr (fun i _ j _ =>
      (isolated a (hg.1.preconnected v i)).symm.trans (isolated a (hg.1.preconnected v j)))
  simp only [card_univ,Fintype.card_fin] at le
  have k := big9 hg
  omega

theorem rotated9 (hw : w.IsCycle) (he : e ∈ w.edges) (hv : v ∈ e) :
    ∃ c : G.Walk v v, c.IsCycle := by
  have h := Walk.mem_support_of_mem_edges he hv
  exact ⟨w.rotate v h,hw.rotate h⟩

theorem cycDegree9 {c : G.Walk v v} (h : c.IsCycle) : 2 ≤ degreeN G v :=
  one_lt_card.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,c.adj_snd h.not_nil⟩,
    _,mem_filter.mpr ⟨mem_univ _,(c.adj_penultimate h.not_nil).symm⟩,h.snd_ne_penultimate⟩

theorem broken9 (hg : unicyclic G p) (hw : w.IsCycle) (he : e ∈ w.edges) :
    (G.deleteEdges {e}).IsTree := by
  have hem := w.edges_subset_edgeSet he
  have b : ¬ G.IsBridge e := fun b => (isBridge_iff_forall_cycle_notMem hem).mp b w hw he
  refine isTree_iff_connected_and_card.mpr
    ⟨hg.1.preconnected.connected_deleteEdges_of_not_isBridge b,?_⟩
  have ec : (G.deleteEdges {e}).edgeFinset=G.edgeFinset.erase e := by
    ext f
    simp only [mem_edgeFinset,edgeSet_deleteEdges,Set.mem_sdiff,Set.mem_singleton_iff,mem_erase]
    tauto
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,card_edgeSet,ec,card_erase_of_mem
    (mem_edgeFinset.mpr hem),hg.2.1,Fintype.card_fin]
  have k := big9 hg
  omega

theorem missing9 (hg : unicyclic G p) (hw : w.IsCycle) (he : e ∈ w.edges)
    (s : A ⊆ rest9 G v) (ha : e ∉ A) :
    single9 (Audit.A8297.sub A) v ↔ A.card+2=n := by
  have s' : A ⊆ G.edgeFinset := s.trans sdiff_subset
  have ac : (Audit.A8297.sub A).IsAcyclic := by
    apply (broken9 hg hw he).2.comap (f:=⟨id,?_⟩) Function.injective_id
    intro i j hij
    have h : s(i,j) ∈ A := ((fromEdgeSet_adj _).mp hij).1
    apply deleteEdges_adj.mpr
    exact ⟨G.mem_edgeSet.mp (mem_edgeFinset.mp (s' h)),fun eq =>
      ha ((show s(i,j)=e from eq) ▸ h)⟩
  have c := ac.ncard_edgeSet_add_card_connectedComponent
  rw [subExactly s',Set.ncard_coe_finset,Nat.card_eq_fintype_card (α:=Vtx n),Fintype.card_fin] at c
  have k := big9 hg
  rw [component9 (by omega) s]
  omega

-- Keeping every cycle edge adds exactly one redundant edge.
theorem cycleKept9 (hg : unicyclic G p) (hw : w.IsCycle)
    (s : A ⊆ rest9 G v) (incl : w.edges.toFinset ⊆ A) :
    single9 (Audit.A8297.sub A) v ↔ A.card+1=n := by
  let d := s(u,w.snd)
  have hd : d ∈ w.edges := w.mk_start_snd_mem_edges hw.not_nil
  have eg := incl (List.mem_toFinset.mpr hd)
  have sa : A ⊆ G.edgeFinset := s.trans sdiff_subset
  have h (e) (he : e ∈ w.edges) : e ∈ (Audit.A8297.sub A).edgeSet := by
    rw [subExactly sa]
    exact incl (List.mem_toFinset.mpr he)
  have nonbr : ¬ (Audit.A8297.sub A).IsBridge d := by
    intro hb
    exact (isBridge_iff_forall_cycle_notMem (h d hd)).mp hb
      (w.transfer (Audit.A8297.sub A) h) (hw.transfer h) (by rw [Walk.edges_transfer];exact hd)
  have se : Audit.A8297.sub (A.erase d)=(Audit.A8297.sub A).deleteEdges {d} := by
    apply edgeSet_inj.mp
    rw [subExactly ((erase_subset _ _).trans sa),edgeSet_deleteEdges,subExactly sa]
    ext z
    simp
  have reach (x y : Vtx n) :
      (Audit.A8297.sub (A.erase d)).Reachable x y ↔ (Audit.A8297.sub A).Reachable x y := by
    rw [se]
    exact ⟨Reachable.mono (deleteEdges_le _),Reachable.reachable_deleteEdges_of_not_isBridge nonbr⟩
  have eq : single9 (Audit.A8297.sub (A.erase d)) v ↔ single9 (Audit.A8297.sub A) v := by
    simp only [single9,reach]
  rw [← eq,missing9 hg hw hd ((erase_subset _ _).trans s) (notMem_erase _ _),
    card_erase_of_mem eg]
  have pos := card_pos.mpr (show A.Nonempty from ⟨_,eg⟩)
  omega

noncomputable def cuts9 (G : Graph n) (v : Vtx n) :=
  G.edgeFinset.powerset.filter fun A => single9 (Audit.A8297.sub A) v

theorem ok9 : A ∈ cuts9 G v ↔ A ⊆ rest9 G v ∧ single9 (Audit.A8297.sub A) v := by
  rw [cuts9,mem_filter,mem_powerset]
  exact ⟨fun ⟨s,h⟩ => ⟨contained9 s h,h⟩,fun ⟨s,h⟩ => ⟨s.trans sdiff_subset,h⟩⟩

theorem leafOff9 (hw : w.IsCycle) (d : degreeN G v=1) :
    w.edges.toFinset ⊆ rest9 G v := by
  intro e hu
  have he := List.mem_toFinset.mp hu
  refine inRest9.mpr ⟨mem_edgeFinset.mpr (w.edges_subset_edgeSet he),?_⟩
  intro m
  obtain ⟨c,hc⟩ := rotated9 hw he m
  have := cycDegree9 hc
  omega

theorem leafCuts9 (hg : unicyclic G p) (hw : w.IsCycle) (d : degreeN G v=1) :
    cuts9 G v = insert (rest9 G v) (w.edges.toFinset.image (rest9 G v).erase) := by
  have l := leafOff9 hw d
  have k : (rest9 G v).card+1=n := by rw [← d,cardRest9,hg.2.1]
  ext T
  rw [ok9,mem_insert,mem_image]
  constructor
  · rintro ⟨s,h⟩
    by_cases sub : w.edges.toFinset ⊆ T
    · have := (cycleKept9 hg hw s sub).mp h
      exact Or.inl (eq_of_subset_of_card_le s (by omega))
    obtain ⟨e,he,ne⟩ := not_subset.mp sub
    have := (missing9 hg hw (List.mem_toFinset.mp he) s ne).mp h
    refine Or.inr ⟨e,he,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
    · exact subset_erase.mpr ⟨s,ne⟩
    rw [card_erase_of_mem (l he)]
    omega
  rintro (rfl|⟨e,he,rfl⟩)
  · exact ⟨Subset.refl _,(cycleKept9 hg hw (Subset.refl _) l).mpr k⟩
  refine ⟨erase_subset _ _, (missing9 hg hw (List.mem_toFinset.mp he) (erase_subset _ _)
    (notMem_erase _ _)).mpr ?_⟩
  rw [card_erase_of_mem (l he)]
  have := card_pos.mpr (show (rest9 G v).Nonempty from ⟨_,l he⟩)
  omega

theorem otherCuts9 (hg : unicyclic G p) (hw : w.IsCycle) (d : degreeN G v≠1) :
    A ∈ cuts9 G v ↔ A = rest9 G v ∧ degreeN G v=2 ∧ ∃ c : G.Walk v v, c.IsCycle := by
  have l := cardRest9 G v
  have k := pos9 hg v
  have m := hg.2.1
  rw [ok9]
  constructor
  · rintro ⟨s,h⟩
    have cl := card_le_card s
    have miss : ¬ w.edges.toFinset ⊆ A := by
      intro incl
      have := (cycleKept9 hg hw s incl).mp h
      omega
    obtain ⟨e,he,ne⟩ := not_subset.mp miss
    have edge := List.mem_toFinset.mp he
    have := (missing9 hg hw edge s ne).mp h
    have eq := eq_of_subset_of_card_le s (by omega)
    refine ⟨eq,by omega, rotated9 hw edge ?_⟩
    by_contra h'
    exact ne (eq.symm ▸ (inRest9.mpr ⟨mem_edgeFinset.mpr (w.edges_subset_edgeSet edge),h'⟩))
  rintro ⟨rfl,h,c,hc⟩
  refine ⟨Subset.refl _,(missing9 hg hc (c.mk_start_snd_mem_edges hc.not_nil)
    (Subset.refl _) ?_).mpr (by omega)⟩
  exact fun t => (inRest9.mp t).2 (by simp)

theorem massCut9 (G : Graph n) (v : Vtx n) :
    mass9 G v = ∑ A ∈ cuts9 G v, (-1:ℤ)^A.card := by
  rw [mass9,cuts9,sum_filter]

theorem massLeaf9 (hg : unicyclic G p) (hw : w.IsCycle) (len : p=w.length)
    (d : degreeN G v=1) :
    mass9 G v = (-1:ℤ)^(n-2) * ((p-1:ℕ):ℤ) := by
  have l := leafOff9 hw d
  have k := big9 hg
  have hrest := cardRest9 G v
  rw [hg.2.1,d] at hrest
  have ne : rest9 G v ∉ w.edges.toFinset.image (rest9 G v).erase := by
    intro h
    obtain ⟨e,he,eq⟩ := mem_image.mp h
    exact notMem_erase e (rest9 G v) (eq.symm ▸ l he)
  have inj : Set.InjOn (rest9 G v).erase ↑w.edges.toFinset :=
    fun _ h _ _ e => ((rest9 G v).erase_inj (l h)).mp e
  rw [massCut9,leafCuts9 hg hw d,sum_insert ne,sum_image inj]
  have a (e) (he : e ∈ w.edges.toFinset) :
      (-1:ℤ)^((rest9 G v).erase e).card=(-1:ℤ)^(n-2) := by
    rw [card_erase_of_mem (l he),show (rest9 G v).card-1=n-2 by omega]
  rw [sum_congr rfl a,sum_const,nsmul_eq_mul,cycCount9 hw,← len,
    show (rest9 G v).card=n-2+1 by omega,pow_succ,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
  ring

theorem massOthers9 (hg : unicyclic G p) (hw : w.IsCycle) (d : degreeN G v ≠ 1) :
    mass9 G v = (-1:ℤ)^(n-2) *
      (if degreeN G v=2 ∧ ∃ c : G.Walk v v, c.IsCycle then 1 else 0) := by
  rw [massCut9]
  split_ifs with cv
  · have eq : cuts9 G v={rest9 G v} := by
      ext A
      rw [otherCuts9 hg hw d,mem_singleton,and_iff_left cv]
    have k := cardRest9 G v
    rw [hg.2.1,cv.1] at k
    rw [eq,sum_singleton,show (rest9 G v).card=n-2 by omega,mul_one]
  have eq : cuts9 G v=∅ := eq_empty_of_forall_notMem (fun A h => cv ((otherCuts9 hg hw d).mp h).2)
  rw [eq,sum_empty,mul_zero]

theorem total9 (hg : unicyclic G p) :
    (∑ v, mass9 G v)=(-1:ℤ)^(n-2) * (((p-1)*leaves G+innerTwo G:ℕ):ℤ) := by
  obtain ⟨u,w,hw,len⟩ := exists_girth_eq_length.mpr
    (show ¬ G.IsAcyclic from girth_eq_zero.not.mp (by rw [hg.2.2.1];exact hg.2.2.2.ne'))
  rw [hg.2.2.1] at len
  let F := fun v => degreeN G v=1
  let P := fun v => degreeN G v=2 ∧ ∃ c : G.Walk v v, c.IsCycle
  have e (v : Vtx n) (_ : v ∈ univ) :
      mass9 G v = (-1:ℤ)^(n-2) *
        ((if F v then ((p-1:ℕ):ℤ) else 0) + (if P v then 1 else 0)) := by
    by_cases h : F v
    · have ne : ¬P v := fun t => (by have a := t.1;unfold F at h;omega)
      rw [ite_eq_left h,ite_eq_right ne,add_zero]
      exact massLeaf9 hg hw len h
    rw [ite_eq_right h,zero_add]
    exact massOthers9 hg hw h
  rw [sum_congr rfl e,← mul_sum,sum_add_distrib,← sum_filter,← sum_filter,sum_const,
    sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_mul]
  rw [mul_comm _ ((p-1:ℕ):ℤ)]
  rfl

-- [REPAIR] L933-937: unicyclic explicitly requires 0 < p, automatic for the length of a simple cycle. Both graphs can use the same Fin n since equal nonzero homogeneous chromatic symmetric functions have equal degree. No graph or cycle length is excluded.
theorem prove_claim_9 : Audit.A8297.claim_9 := by
  intro n G H p hg hh h
  have eq := mass_same9 h
  rw [total9 hg,total9 hh] at eq
  exact_mod_cast mul_left_cancel₀ (show (-1:ℤ)^(n-2) ≠ 0 by simp) eq

end Sub.S10369
