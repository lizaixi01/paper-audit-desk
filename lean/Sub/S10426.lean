import Mathlib
import Audit.A7734

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10426

open SimpleGraph Finset Filter Audit.A7734
open scoped Classical

variable {n t h k : ℕ} {G : Gr n} {i j : Fin n}


theorem edge7 (U : G.Subgraph) (e : Complete t ≃g U.coe) (u v : Fin n) :
    U.Adj u v ↔ u ∈ U.verts ∧ v ∈ U.verts ∧ u≠v := by
  refine ⟨fun a => ⟨a.fst_mem,a.symm.fst_mem,a.ne⟩,?_⟩
  rintro ⟨hu,hv,ne⟩
  let x : U.verts := ⟨u,hu⟩
  let y : U.verts := ⟨v,hv⟩
  have hxy : x ≠ y := fun h => ne (congrArg Subtype.val h)
  have h : (Complete t).Adj (e.symm x) (e.symm y) := e.symm.injective.ne hxy
  exact e.symm.map_adj_iff.mp h

theorem verts7 (U : G.Subgraph) (e : Complete t ≃g U.coe) :
    G.IsNClique t U.verts.toFinset := by
  constructor
  · rw [Set.coe_toFinset]
    exact fun u hu v hv ne => U.adj_sub ((edge7 U e u v).mpr ⟨hu,hv,ne⟩)
  rw [Set.toFinset_card,←Fintype.card_congr e.toEquiv,Fintype.card_fin]

theorem copy7 {S : Finset (Fin n)} (cl : G.IsNClique t S) :
    ∃ U : G.Subgraph, Nonempty (Complete t ≃g U.coe) ∧ U.verts.toFinset = S := by
  let e : Fin t ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans cl.2)).symm
  let f : (Complete t).Copy G := {
    toHom := ⟨fun i => (e i).val,fun {i j} ne =>
      cl.1 (e i).property (e j).property (fun h => ne (e.injective (Subtype.ext h)))⟩
    injective' := fun _ _ h => e.injective (Subtype.ext h) }
  refine ⟨f.toSubgraph,⟨f.isoToSubgraph⟩,?_⟩
  ext u
  rw [Set.mem_toFinset,Copy.toSubgraph,Subgraph.map_verts]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (e i).property
  intro hu
  obtain ⟨i,hi⟩ := e.surjective ⟨u,hu⟩
  exact ⟨i,Set.mem_univ _,congrArg Subtype.val hi⟩


theorem inject7 (U V : G.Subgraph) (e : Complete t ≃g U.coe) (g : Complete t ≃g V.coe)
    (eq : U.verts.toFinset = V.verts.toFinset) : U=V := by
  have same := Set.toFinset_inj.mp eq
  apply Subgraph.ext same
  funext u v
  exact propext (by rw [edge7 U e,edge7 V g,same])

theorem countAux7 (G : Gr n) (t : ℕ) (D : Finset G.Subgraph)
    (ok : ∀ U, U ∈ D ↔ Nonempty (Complete t ≃g U.coe)) :
    D.card = (G.cliqueFinset t).card := by
  refine card_bij (fun U _ => U.verts.toFinset) ?_ ?_ ?_
  · intro U h
    obtain ⟨e⟩ := (ok U).mp h
    exact mem_cliqueFinset_iff.mpr (verts7 U e)
  · intro U h V q eq
    obtain ⟨e⟩ := (ok U).mp h
    obtain ⟨g⟩ := (ok V).mp q
    exact inject7 U V e g eq
  intro S h
  obtain ⟨U,e,eq⟩ := copy7 (mem_cliqueFinset_iff.mp h)
  exact ⟨U,(ok U).mpr e,eq⟩

theorem cliqueCount7 (G : Gr n) (t : ℕ) :
    G.copyCount (Complete t) = (G.cliqueFinset t).card := by
  unfold copyCount
  apply countAux7
  intro U
  simp only [mem_filter,mem_univ,true_and]



theorem upperEx6 (T : Gr t) (H : Gr h) (_ht : admissible T) (hh : admissible H)
    (C : ℝ) (bound : ∀ G : Gr n, H.Free G → (G.copyCount T : ℝ) ≤ C) :
    extremal T H n ≤ C := by
  let S := {m : ℕ | ∃ G : Gr n, H.Free G ∧ G.copyCount T = m}
  have no : H.Free (⊥ : Gr n) := by
    rintro ⟨f⟩
    let i : Fin h := ⟨0,hh.1⟩
    obtain ⟨j,a⟩ := hh.2 i
    exact f.toHom.map_adj a
  have ne : S.Nonempty := ⟨_,⊥,no,rfl⟩
  have nn : 0 ≤ C := (Nat.cast_nonneg _).trans (bound _ no)
  have top : sSup S ≤ ⌊C⌋₊ := by
    apply csSup_le ne
    rintro m ⟨G,hG,rfl⟩
    exact Nat.le_floor (bound _ hG)
  exact (Nat.cast_le.mpr top).trans (Nat.floor_le nn)






open SimpleGraph Finset Filter Audit.A7734
open scoped Classical

noncomputable def used2 {n : ℕ} (G : Gr n) :=
  univ.filter (fun e : Fin n × Fin n => G.Adj e.1 e.2 ∧ ∃ z, G.Adj e.1 z ∧ G.Adj e.2 z)


theorem pairsLower2 (A : Finset (Fin n × Fin n)) (B : Finset (Finset (Fin n)))
    (g : Fin n × Fin n → Finset (Fin n))
    (rep : ∀ U ∈ B, ∃ x y : Fin n, x ≠ y ∧ (x,y) ∈ A ∧ (y,x) ∈ A ∧
      g (x,y) = U ∧ g (y,x) = U) : 2 * B.card ≤ A.card := by
  have h : ∀ U ∈ B, 2 ≤ (A.filter fun e => g e = U).card := by
    intro U w
    obtain ⟨x,y,ne,p,q,e,f⟩ := rep U w
    have sub : {(x,y),(y,x)} ⊆ A.filter (fun e => g e = U) := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_filter.mpr ⟨p,e⟩
      exact mem_filter.mpr ⟨q,f⟩
    have sz : ({(x,y),(y,x)} : Finset (Fin n × Fin n)).card = 2 := by simp [ne]
    exact sz ▸ card_le_card sub
  have a := sum_le_sum h
  rw [sum_card_fiberwise_eq_card_filter,sum_const,smul_eq_mul,mul_comm] at a
  exact a.trans (card_filter_le _ _)

theorem edges2 (G : Gr n) :
    (univ.filter (fun e : Fin n × Fin n => G.Adj e.1 e.2)).card = 2 * G.copyCount (Complete 2) := by
  rw [cliqueCount7]
  let B := G.cliqueFinset 2
  let A := univ.filter (fun e : Fin n × Fin n => G.Adj e.1 e.2)
  let g := fun e : Fin n × Fin n => ({e.1,e.2} : Finset (Fin n))
  apply le_antisymm
  · have all : (A.filter fun e => g e ∈ B) = A := by
      apply filter_true_of_mem
      intro e he
      have z := (mem_filter.mp he).2
      apply mem_cliqueFinset_iff.mpr
      exact ⟨by simp [g,z], by simp [g,z.ne]⟩
    have up (U) (w : U ∈ B) : (A.filter fun e => g e = U).card ≤ 2 := by
      obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (mem_cliqueFinset_iff.mp w).2
      have sz : ({(x,y),(y,x)} : Finset (Fin n × Fin n)).card = 2 := by simp [ne]
      rw [←sz]
      apply card_le_card
      rintro ⟨i,j⟩ m
      obtain ⟨h,e⟩ := mem_filter.mp m
      have neq : i ≠ j := (mem_filter.mp h).2.ne
      have a : i = x ∨ i = y := by
        have u : i ∈ ({x,y} : Finset (Fin n)) := by rw [← e]; simp [g]
        simpa using u
      have b : j = x ∨ j = y := by
        have u : j ∈ ({x,y} : Finset (Fin n)) := by rw [← e]; simp [g]
        simpa using u
      simp
      grind
    have a := sum_le_sum up
    rw [sum_card_fiberwise_eq_card_filter,all,sum_const,smul_eq_mul,mul_comm] at a
    exact a
  apply pairsLower2 A B g
  intro U w
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (mem_cliqueFinset_iff.mp w).2
  have z : G.Adj x y := (mem_cliqueFinset_iff.mp w).1 (by simp) (by simp) ne
  exact ⟨x,y,ne,mem_filter.mpr ⟨mem_univ _,z⟩,mem_filter.mpr ⟨mem_univ _,z.symm⟩,
    rfl,by simp [g,pair_comm]⟩

noncomputable def links2 (G : Gr n) (x : Fin n) :=
  univ.filter fun y => (x,y) ∈ used2 G

theorem relation2 (G : Gr n) (x : Fin n) :
    2 * ((G.cliqueFinset 3).filter fun t => x ∈ t).card ≤
      (((links2 G x) ×ˢ (links2 G x)).filter (fun e => G.Adj e.1 e.2)).card := by
  apply pairsLower2 _ _ (fun e => {x,e.1,e.2})
  intro U w
  obtain ⟨cl,hx⟩ := mem_filter.mp w
  obtain ⟨c,sz⟩ := mem_cliqueFinset_iff.mp cl
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp
    (show (U.erase x).card = 2 by rw [card_erase_of_mem hx,sz])
  have ha : a ∈ U.erase x := by rw [eq];simp
  have hb : b ∈ U.erase x := by rw [eq];simp
  obtain ⟨ax,ua⟩ := mem_erase.mp ha
  obtain ⟨bx,ub⟩ := mem_erase.mp hb
  have xa := c hx ua ax.symm
  have xb := c hx ub bx.symm
  have ab := c ua ub ne
  have la : a ∈ links2 G x :=
    mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,xa,b,xb,ab⟩⟩
  have lb : b ∈ links2 G x :=
    mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,xb,a,xa,ab.symm⟩⟩
  refine ⟨a,b,ne,mem_filter.mpr ⟨mem_product.mpr ⟨la,lb⟩,ab⟩,
    mem_filter.mpr ⟨mem_product.mpr ⟨lb,la⟩,ab.symm⟩,?_,?_⟩
  · exact eq ▸ insert_erase hx
  · change insert x ({b,a} : Finset (Fin n)) = U
    rw [pair_comm,←eq,insert_erase hx]

theorem weighted2 (G : Gr n) (k : ℕ) (bound : ∀ x : Fin n, ∀ S : Finset (Fin n),
    (∀ y ∈ S, G.Adj x y) →
    ((S ×ˢ S).filter (fun e => G.Adj e.1 e.2)).card ≤ 2*(k-1)*S.card) :
    3 * (G.cliqueFinset 3).card ≤ (k-1) * (used2 G).card := by
  have all (x : Fin n) : ((G.cliqueFinset 3).filter (fun t => x ∈ t)).card ≤
      (k-1) * (links2 G x).card := by
    have a := bound x (links2 G x) fun y hy => (mem_filter.mp (mem_filter.mp hy).2).2.1
    rw [mul_assoc] at a
    exact Nat.le_of_mul_le_mul_left ((relation2 G x).trans a) (by decide)
  have eq : (∑ x, (links2 G x).card) = (used2 G).card := by
    have aux (x : Fin n) : (links2 G x).card =
        ((used2 G).filter fun e => e.1 = x).card := by
      refine card_bij (fun y _ => (x,y)) (fun y h =>
        mem_filter.mpr ⟨(mem_filter.mp h).2,rfl⟩) (fun _ _ _ _ e => (Prod.mk.inj e).2) ?_
      rintro ⟨u,v⟩ h
      obtain ⟨w,p⟩ := mem_filter.mp h
      change u=x at p
      subst u
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,w⟩,rfl⟩
    simp_rw [aux]
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  have sum : (∑ x : Fin n, ((G.cliqueFinset 3).filter (fun t => x ∈ t)).card) =
      3 * (G.cliqueFinset 3).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    have u (s : Finset (Fin n)) (w : s ∈ G.cliqueFinset 3) :
        (∑ x : Fin n, if x ∈ s then 1 else 0) = 3 := by
      rw [sum_boole]
      simpa using (mem_cliqueFinset_iff.mp w).2
    rw [sum_congr rfl u,sum_const,smul_eq_mul,mul_comm]
  have c := sum_le_sum (s:=univ) (fun x _ => all x)
  rw [sum,←mul_sum,eq] at c
  exact c




open SimpleGraph Finset Audit.A7734
open scoped Classical

variable {n k m : ℕ} {G : Gr n} {S : Finset (Fin n)} {f : ℕ → Fin n}

def seqPath2 (G : Gr n) (S : Finset (Fin n)) (m : ℕ) (f : ℕ → Fin n) :=
  (∀ i ≤ m, f i ∈ S) ∧
  (∀ i ≤ m, ∀ j ≤ m, f i = f j → i = j) ∧
  ∀ i < m, G.Adj (f i) (f (i+1))

theorem wrap2 (hk : 2 ≤ k) (free : (cycleGraph (2*k+1)).Free G)
    (x : Fin n) (s : ∀ y ∈ S, G.Adj x y) (p : seqPath2 G S m f) :
    m ≤ 2*(k-1) := by
  by_contra! long
  let c : Fin (2*k+1) → Fin n := fun j ↦ if j.val = 2*k then x else f j.val
  have spoke (j : Fin (2*k+1)) (ne : j.val ≠ 2*k) : G.Adj x (f j.val) :=
    s _ (p.1 _ (by omega))
  have inj : Function.Injective c := by
    intro i j e
    unfold c at e
    split at e <;> split at e
    · omega
    · exact ((spoke _ ‹_›).ne e).elim
    · exact ((spoke _ ‹_›).ne e.symm).elim
    · exact Fin.ext (p.2.1 _ (by omega) _ (by omega) e)
  have step (i j : Fin (2*k+1)) (d : (j-i).val = 1) : G.Adj (c i) (c j) := by
    have w := Fin.coe_int_sub_eq_ite j i
    rw [d] at w
    have order : j.val = i.val+1 ∨ (i.val = 2*k ∧ j.val = 0) := by split at w <;> omega
    unfold c
    split <;> split
    · omega
    · exact spoke _ ‹_›
    · exact (spoke _ ‹_›).symm
    · rw [show j.val = i.val+1 by omega]
      exact p.2.2 _ (by omega)
  apply free
  refine ⟨⟨⟨c,?_⟩,inj⟩⟩
  intro i j a
  rcases cycleGraph_adj'.mp a with b|b
  · exact (step j i b).symm
  · exact step i j b

def longest2 (G : Gr n) (S : Finset (Fin n)) (m : ℕ) :=
  ∀ l g, seqPath2 G S l g → l ≤ m

theorem start2 (p : seqPath2 G S m f) (top : longest2 G S m)
    (y : Fin n) (hy : y ∈ S) (a : G.Adj (f 0) y) : ∃ j ≤ m, f j = y := by
  by_contra! no
  let g := fun i : ℕ ↦ if i=0 then y else f (i-1)
  have zero : g 0 = y := rfl
  have succ (j) : g (j+1) = f j := by simp [g]
  apply Nat.not_succ_le_self m
  apply top _ g
  refine ⟨?_,?_,?_⟩
  · rintro (_|i) hi
    · exact hy
    · rw [succ]
      exact p.1 _ (by omega)
  · rintro (_|i) hi (_|j) hj h
    · rfl
    · rw [zero,succ] at h
      exact (no _ (by omega) h.symm).elim
    · rw [zero,succ] at h
      exact (no _ (by omega) h).elim
    · rw [succ,succ] at h
      exact congrArg Nat.succ (p.2.1 _ (by omega) _ (by omega) h)
  · rintro (_|i) hi
    · rw [zero,succ]
      exact a.symm
    · rw [succ,succ]
      exact p.2.2 _ (by omega)

theorem reverseSeq2 (p : seqPath2 G S m f) : seqPath2 G S m (fun i ↦ f (m-i)) := by
  refine ⟨fun i _ ↦ p.1 _ (Nat.sub_le _ _),?_,?_⟩
  · intro i hi j hj eq
    have := p.2.1 (m-i) (by omega) (m-j) (by omega) eq
    omega
  · intro i hi
    have a := p.2.2 (m-(i+1)) (by omega)
    rw [show m-(i+1)+1 = m-i by omega] at a
    exact a.symm

theorem overlap2 (p : seqPath2 G S m f) (top : longest2 G S m)
    (short : m ≤ 2*(k-1)) (hk : 2 ≤ k)
    (deg : ∀ y ∈ S, k ≤ (S.filter (G.Adj y)).card) :
    ∃ j < m, G.Adj (f 0) (f (j+1)) ∧ G.Adj (f m) (f j) := by
  let A := (range m).filter fun j ↦ G.Adj (f 0) (f (j+1))
  let B := (range m).filter fun j ↦ G.Adj (f m) (f j)
  have a : k ≤ A.card := by
    refine (deg _ (p.1 0 (by omega))).trans ((card_le_card ?_).trans
      (card_image_le (s:=A) (f:=fun j ↦ f (j+1))))
    intro y hy
    obtain ⟨mem,adj⟩ := mem_filter.mp hy
    obtain ⟨j,hj,rfl⟩ := start2 p top y mem adj
    have pos : 0 < j := by
      by_contra! h
      exact adj.ne (congrArg f (show 0 = j by omega))
    exact mem_image.mpr ⟨j-1,mem_filter.mpr ⟨mem_range.mpr (by omega),
      by rwa [Nat.sub_add_cancel pos]⟩,congrArg f (Nat.sub_add_cancel pos)⟩
  have b : k ≤ B.card := by
    refine (deg _ (p.1 m le_rfl)).trans ((card_le_card ?_).trans
      (card_image_le (s:=B) (f:=f)))
    intro y hy
    obtain ⟨mem,adj⟩ := mem_filter.mp hy
    obtain ⟨j,hj,e⟩ := start2 (reverseSeq2 p) top y mem (by simpa using adj)
    have lt : m-j < m := by
      by_contra! h
      exact adj.ne ((congrArg f (show m = m-j by omega)).trans e)
    exact mem_image.mpr ⟨m-j,mem_filter.mpr ⟨mem_range.mpr lt,by rwa [e]⟩,e⟩
  have small : (A ∪ B).card ≤ m := by
    rw [← card_range m]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have size := card_union_add_card_inter A B
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  obtain ⟨ja,jb⟩ := mem_inter.mp hj
  exact ⟨j,mem_range.mp (mem_filter.mp ja).1,(mem_filter.mp ja).2,(mem_filter.mp jb).2⟩

theorem loop2 (p : seqPath2 G S m f) (j : ℕ) (hj : j < m)
    (a : G.Adj (f 0) (f (j+1))) (b : G.Adj (f m) (f j)) :
    ∃ g, seqPath2 G S m g ∧ G.Adj (g m) (g 0) := by
  let q := fun i : ℕ ↦ if i ≤ j then i else m+j+1-i
  have le (i) (hi : i ≤ m) : q i ≤ m := by unfold q; split <;> omega
  refine ⟨f ∘ q,⟨fun i hi ↦ p.1 _ (le i hi),?_,?_⟩,?_⟩
  · intro i hi l hl eq
    have w := p.2.1 _ (le i hi) _ (le l hl) eq
    unfold q at w
    split_ifs at w <;> omega
  · intro i hi
    simp only [Function.comp_apply,q]
    rcases lt_trichotomy i j with h | h | h
    · rw [ite_eq_left h.le,ite_eq_left (by omega : i+1 ≤ j)]
      exact p.2.2 i hi
    · subst i
      rw [ite_eq_left le_rfl,ite_eq_right (by omega : ¬j+1 ≤ j),
        show m+j+1-(j+1) = m by omega]
      exact b.symm
    · rw [ite_eq_right (not_le.mpr h),ite_eq_right (by omega : ¬i+1 ≤ j)]
      have e := p.2.2 (m+j+1-(i+1)) (by omega)
      rw [show m+j+1-(i+1)+1 = m+j+1-i by omega] at e
      exact e.symm
  · simp only [Function.comp_apply,q,ite_eq_right (not_le.mpr hj),ite_eq_left (Nat.zero_le j)]
    rw [show m+j+1-m = j+1 by omega]
    exact a.symm

theorem rotate2 (p : seqPath2 G S m f) (back : G.Adj (f m) (f 0))
    (u : ℕ) (hu : u ≤ m) :
    ∃ g, seqPath2 G S m g ∧ g 0 = f u ∧ ∀ i ≤ m, ∃ j ≤ m, f j = g i := by
  let q := fun i : ℕ ↦ if i+u ≤ m then i+u else i+u-(m+1)
  have le (i) (hi : i ≤ m) : q i ≤ m := by unfold q; split <;> omega
  refine ⟨f ∘ q,⟨fun i hi ↦ p.1 _ (le i hi),?_,?_⟩,by simp [q,hu],
    fun i hi ↦ ⟨q i,le i hi,rfl⟩⟩
  · intro i hi j hj e
    have z := p.2.1 _ (le i hi) _ (le j hj) e
    unfold q at z
    split_ifs at z <;> omega
  · intro i hi
    simp only [Function.comp_apply,q]
    rcases lt_trichotomy (i+u) m with h | h | h
    · rw [ite_eq_left h.le,ite_eq_left (by omega : i+1+u ≤ m),
        show i+1+u = i+u+1 by omega]
      exact p.2.2 _ h
    · rw [ite_eq_left h.le,ite_eq_right (by omega : ¬i+1+u ≤ m),
        show i+1+u-(m+1) = 0 by omega,h]
      exact back
    · rw [ite_eq_right (not_le.mpr h),ite_eq_right (by omega : ¬i+1+u ≤ m),
        show i+1+u-(m+1) = i+u-(m+1)+1 by omega]
      exact p.2.2 _ (by omega)

theorem block2 (hk : 2 ≤ k) (free : (cycleGraph (2*k+1)).Free G)
    (x : Fin n) (s : ∀ y ∈ S, G.Adj x y) (ne : S.Nonempty)
    (deg : ∀ y ∈ S, k ≤ (S.filter (G.Adj y)).card) :
    ∃ A ⊆ S, A.Nonempty ∧ A.card ≤ 2*(k-1)+1 ∧
      ∀ u ∈ A, ∀ y ∈ S, G.Adj u y → y ∈ A := by
  let L := (range (2*(k-1)+1)).filter fun l ↦ ∃ g, seqPath2 G S l g
  have zero : 0 ∈ L := by
    obtain ⟨v,hv⟩ := ne
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),fun _ ↦ v,fun _ _ ↦ hv,
      fun i hi j hj _ ↦ by omega,fun i hi ↦ by omega⟩
  obtain ⟨m,hm,maxm⟩ := exists_max_image L id ⟨0,zero⟩
  obtain ⟨f,p⟩ := (mem_filter.mp hm).2
  have top : longest2 G S m := by
    intro l g q
    exact maxm l (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (wrap2 hk free x s q)),g,q⟩)
  have short := wrap2 hk free x s p
  obtain ⟨j,hj,a,b⟩ := overlap2 p top short hk deg
  obtain ⟨g,q,back⟩ := loop2 p j hj a b
  let A := (range (m+1)).image g
  refine ⟨A,?_,⟨g 0,mem_image_of_mem _ (mem_range.mpr (by omega))⟩,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact q.1 i (Nat.le_of_lt_succ (mem_range.mp hi))
  · exact card_image_le.trans (by rw [card_range]; omega)
  · intro v hv y hy adj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨r,pr,z,sub⟩ := rotate2 q back u (Nat.le_of_lt_succ (mem_range.mp hu))
    obtain ⟨i,hi,e⟩ := start2 pr top y hy (by rwa [z])
    obtain ⟨j,hj,w⟩ := sub i hi
    exact mem_image.mpr ⟨j,mem_range.mpr (by omega),w.trans e⟩

noncomputable def arcs2 (G : Gr n) (S : Finset (Fin n)) :=
  (S ×ˢ S).filter fun e ↦ G.Adj e.1 e.2

theorem peel2 {v : Fin n} (hv : v ∈ S) (low : (S.filter (G.Adj v)).card < k)
    (ih : (arcs2 G (S.erase v)).card ≤ 2*(k-1)*(S.erase v).card) :
    (arcs2 G S).card ≤ 2*(k-1)*S.card := by
  let L := S.filter (G.Adj v)
  have sub : arcs2 G S ⊆ arcs2 G (S.erase v) ∪ ({v} ×ˢ L) ∪ (L ×ˢ {v}) := by
    rintro ⟨i,j⟩ e
    obtain ⟨ij,a⟩ := mem_filter.mp e
    obtain ⟨hi,hj⟩ := mem_product.mp ij
    change G.Adj i j at a
    by_cases p : i = v
    · subst i
      exact mem_union_left _ (mem_union_right _ (mem_product.mpr
        ⟨mem_singleton_self _,mem_filter.mpr ⟨hj,a⟩⟩))
    by_cases q : j = v
    · subst j
      exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨hi,a.symm⟩,mem_singleton_self _⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_erase.mpr ⟨p,hi⟩,mem_erase.mpr ⟨q,hj⟩⟩,a⟩))
  have u := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  simp only [card_product,card_singleton,one_mul,mul_one,L] at u
  rw [← card_erase_add_one hv, mul_add,mul_one]
  omega

theorem peelBlock2 {A : Finset (Fin n)} (sub : A ⊆ S) (small : A.card ≤ 2*(k-1)+1)
    (closed : ∀ u ∈ A, ∀ y ∈ S, G.Adj u y → y ∈ A)
    (ih : (arcs2 G (S \ A)).card ≤ 2*(k-1)*(S \ A).card) :
    (arcs2 G S).card ≤ 2*(k-1)*S.card := by
  have incl : arcs2 G S ⊆ arcs2 G (S \ A) ∪ A.offDiag := by
    rintro ⟨i,j⟩ e
    obtain ⟨ij,a⟩ := mem_filter.mp e
    obtain ⟨hi,hj⟩ := mem_product.mp ij
    change G.Adj i j at a
    by_cases u : i ∈ A
    · exact mem_union_right _ (mem_offDiag.mpr ⟨u,closed i u j hj a,a.ne⟩)
    have v : j ∉ A := fun h ↦ u (closed j h i hi a.symm)
    exact mem_union_left _ (mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hi,u⟩,mem_sdiff.mpr ⟨hj,v⟩⟩,a⟩)
  have limit : A.offDiag.card ≤ 2*(k-1)*A.card := by
    rw [offDiag_card]
    have q := Nat.mul_le_mul_right A.card small
    rw [add_mul,one_mul] at q
    omega
  refine (((card_le_card incl).trans (card_union_le _ _)).trans
    (Nat.add_le_add ih limit)).trans_eq ?_
  rw [← mul_add,card_sdiff_add_card_eq_card sub]

theorem path2 {n k : ℕ} (G : Gr n) (hk : 2 ≤ k) (free : (cycleGraph (2*k+1)).Free G)
    (x : Fin n) (S : Finset (Fin n)) (s : ∀ y ∈ S, G.Adj x y) :
    ((S ×ˢ S).filter (fun e => G.Adj e.1 e.2)).card ≤ 2*(k-1)*S.card := by
  change (arcs2 G S).card ≤ 2*(k-1)*S.card
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp [arcs2]
  by_cases high : ∀ y ∈ S, k ≤ (S.filter (G.Adj y)).card
  · obtain ⟨A,sub,ane,small,closed⟩ := block2 hk free x s ne high
    have strict : S \ A ⊂ S := by
      obtain ⟨v,hv⟩ := ane
      exact ⟨sdiff_subset,fun h ↦ (mem_sdiff.mp (h (sub hv))).2 hv⟩
    exact peelBlock2 sub small closed (ih _ strict (fun y hy ↦ s _ (mem_sdiff.mp hy).1))
  · push Not at high
    obtain ⟨v,hv,low⟩ := high
    exact peel2 hv low (ih _ (erase_ssubset hv) (fun y hy ↦ s y (mem_erase.mp hy).2))


variable {n b m : ℕ} {G : Gr n} {A : Finset (Fin n)}

theorem cycleStep2E (hm : 2 ≤ m) (i j : Fin m) :
    (i-j).val = 1 ↔ i.val = j.val+1 ∨ (i.val=0 ∧ j.val+1=m) := by
  have h := Fin.coe_int_sub_eq_ite i j
  split at h <;> omega

def blue2E (G : Gr n) (A : Finset (Fin n)) (e : Fin b ≃ A) : Gr b where
  Adj i j := G.Adj (e i) (e j) ∧ ∃ z ∉ A, G.Adj (e i) z ∧ G.Adj (e j) z
  symm := ⟨by
    rintro i j ⟨a,z,out,u,v⟩
    exact ⟨a.symm,z,out,v,u⟩⟩
  loopless := ⟨fun i h => h.1.ne rfl⟩

theorem cycleFree2E (hm : 2 ≤ m) (free : (cycleGraph (m+1)).Free G)
    (e : Fin b ≃ A) : (cycleGraph m).Free (blue2E G A e) := by
  rintro ⟨c⟩
  let f (i : Fin m) := (e (c i)).val
  have mem (i) : f i ∈ A := (e (c i)).property
  have inj : Function.Injective f :=
    fun _ _ h => c.injective' (e.injective (Subtype.ext h))
  have ad (i j : Fin m) (a : (cycleGraph m).Adj i j) :
      G.Adj (f i) (f j) ∧ ∃ z ∉ A, G.Adj (f i) z ∧ G.Adj (f j) z :=
    c.toHom.map_adj a
  let p : Fin m := ⟨0,by omega⟩
  let l : Fin m := ⟨m-1,by omega⟩
  have wrap : (cycleGraph m).Adj p l := cycleGraph_adj'.mpr
    (.inl ((cycleStep2E hm p l).mpr (.inr ⟨rfl,by simp [l]; omega⟩)))
  obtain ⟨z,out,first,last⟩ := (ad p l wrap).2
  let g (i : Fin (m+1)) := if h : i.val < m then f ⟨i.val,h⟩ else z
  have different (i) : f i ≠ z := fun h => out (h ▸ mem i)
  have gi : Function.Injective g := by
    intro i j eq
    apply Fin.ext
    unfold g at eq
    split at eq <;> split at eq
    · exact congrArg (@Fin.val m) (inj eq)
    · exact (different _ eq).elim
    · exact (different _ eq.symm).elim
    · omega
  have step (i j : Fin (m+1)) (a : (i-j).val = 1) : G.Adj (g i) (g j) := by
    have h := (cycleStep2E (by omega : 2 ≤ m+1) i j).mp a
    unfold g
    split <;> split
    · apply (ad _ _ ?_).1
      rw [cycleGraph_adj',cycleStep2E hm]
      left; left
      dsimp
      omega
    · convert first using 2
      congr 1
      omega
    · convert last.symm using 2
      congr 1
      omega
    · omega
  apply free
  refine ⟨⟨⟨g,?_⟩,gi⟩⟩
  intro i j a
  exact (cycleGraph_adj'.mp a).elim (step i j) (fun v => (step j i v).symm)


def kept2E (G : Gr n) (A : Finset (Fin n)) (e : Fin n × Fin n) : Prop :=
  e.1 ∈ A ∧ e.2 ∈ A ∧ ∃ z ∉ A, G.Adj e.1 z ∧ G.Adj e.2 z

theorem inside2E (e : Fin b ≃ A) :
    ((used2 G).filter (kept2E G A)).card ≤ (univ.filter
      (fun p : Fin b × Fin b => (blue2E G A e).Adj p.1 p.2)).card := by
  let back (p : Fin b × Fin b) : Fin n × Fin n := ((e p.1).val,(e p.2).val)
  apply le_trans _ (card_image_le (f:=back))
  apply card_le_card
  rintro ⟨x,y⟩ h
  obtain ⟨m,u,v,z,out,zx,zy⟩ := mem_filter.mp h
  have a : G.Adj x y := (mem_filter.mp m).2.1
  obtain ⟨i,ei⟩ := e.surjective ⟨x,u⟩
  obtain ⟨j,ej⟩ := e.surjective ⟨y,v⟩
  apply mem_image.mpr
  refine ⟨(i,j),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · change G.Adj (e i) (e j) ∧ ∃ z ∉ A, G.Adj (e i) z ∧ G.Adj (e j) z
    rw [ei,ej]
    exact ⟨a,z,out,zx,zy⟩
  · simp [back,ei,ej]

theorem each2E (edges2 : ∀ {n : ℕ} (G : Gr n),
    (univ.filter (fun e : Fin n × Fin n => G.Adj e.1 e.2)).card =
      2 * G.copyCount (Complete 2)) (hm : 2 ≤ m)
    (free : (cycleGraph (m+1)).Free G) (c : A.card=b) :
    (∑ p ∈ used2 G, if kept2E G A p then (1:ℝ) else 0) ≤
      2 * extremal (Complete 2) (cycleGraph m) b := by
  let e : Fin b ≃ A := (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans c)).symm
  have cnt := inside2E (G:=G) e
  rw [edges2] at cnt
  let S := {v : ℕ | ∃ M : Gr b, (cycleGraph m).Free M ∧ M.copyCount (Complete 2) = v}
  have ub : BddAbove S := by
    have sub : S ⊆ Set.range (fun M : Gr b => M.copyCount (Complete 2)) := by
      rintro v ⟨M,_,rfl⟩
      exact ⟨M,rfl⟩
    exact ((Set.finite_range _).subset sub).bddAbove
  have k := le_csSup ub (show (blue2E G A e).copyCount (Complete 2) ∈ S from
    ⟨_,cycleFree2E hm free e,rfl⟩)
  rw [sum_boole]
  unfold extremal
  exact_mod_cast cnt.trans (Nat.mul_le_mul_left 2 k)


theorem chance2E (hb : 2 ≤ b) {p : Fin n × Fin n} (mem : p ∈ used2 G) :
    ((n-3).choose (b-2):ℝ) ≤ (∑ A ∈ (univ : Finset (Fin n)).powersetCard b,
      if kept2E G A p then (1:ℝ) else 0) := by
  rcases p with ⟨x,y⟩
  obtain ⟨xy,z,xz,yz⟩ := (mem_filter.mp mem).2
  change G.Adj x y at xy
  change G.Adj x z at xz
  change G.Adj y z at yz
  let R : Finset (Fin n) := {x,y,z}
  let W := univ \ R
  let chooseA (T : Finset (Fin n)) := insert x (insert y T)
  have cw : W.card = n-3 := by
    have c : R.card = 3 := card_eq_three.mpr ⟨x,y,z,xy.ne,xz.ne,yz.ne,rfl⟩
    rw [show W=univ \ R from rfl,card_sdiff_of_subset (subset_univ R),card_univ,Fintype.card_fin,c]
  have om (T : Finset (Fin n)) (mt : T ∈ W.powersetCard (b-2)) (u)
      (mu : u ∈ R) : u ∉ T := fun h =>
    (Finset.mem_sdiff.mp ((mem_powersetCard.mp mt).1 h)).2 mu
  have inv (T : Finset (Fin n)) (mt : T ∈ W.powersetCard (b-2)) :
      ((chooseA T).erase x).erase y = T := by
    have hx := om T mt x (by simp [R])
    have hy := om T mt y (by simp [R])
    rw [show chooseA T = insert x (insert y T) from rfl,
      erase_insert (by simp [xy.ne,hx]),erase_insert hy]
  rw [sum_boole]
  apply Nat.cast_le.mpr
  rw [←cw,←card_powersetCard]
  apply card_le_card_of_injOn chooseA
  · intro T mt
    have hx := om T mt x (by simp [R])
    have hy := om T mt y (by simp [R])
    have hz := om T mt z (by simp [R])
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
    · unfold chooseA
      rw [card_insert_of_notMem (by simp [xy.ne,hx]),card_insert_of_notMem hy,
        (mem_powersetCard.mp mt).2]
      omega
    · exact ⟨mem_insert_self ..,mem_insert_of_mem (mem_insert_self ..),
        z,by simp [chooseA,xz.ne.symm,yz.ne.symm,hz],xz,yz⟩
  intro T mt U mu eq
  rw [←inv T mt,←inv U mu,eq]


theorem hyper2E (hb : 2 ≤ b) (bn : b < n) :
    ((n-3).choose (b-2):ℝ) * n * ((n:ℝ)-1) * ((n:ℝ)-2) =
      (n.choose b:ℝ) * b * ((b:ℝ)-1) * ((n:ℝ)-b) := by
  have a : (n-2)*(n-3).choose (b-2) = (n-2).choose (b-2)*(n-b) := by
    have k := Nat.add_one_mul_choose_eq (n-3) ((n-3)-(b-2))
    rw [Nat.choose_symm (by omega : b-2 ≤ n-3),show n-3+1=n-2 by omega,
      show n-3-(b-2)+1=n-2-(b-2) by omega,Nat.choose_symm (by omega : b-2 ≤ n-2),
      show n-2-(b-2)=n-b by omega] at k
    exact k
  have d := Nat.add_one_mul_choose_eq (n-2) (b-2)
  rw [show n-2+1=n-1 by omega,show b-2+1=b-1 by omega] at d
  have e := Nat.add_one_mul_choose_eq (n-1) (b-1)
  rw [show n-1+1=n by omega,show b-1+1=b by omega] at e
  have t : (n-3).choose (b-2) * n * (n-1) * (n-2) =
      n.choose b * b * (b-1) * (n-b) := by
    calc
      _ = n * ((n-1)*((n-2)*(n-3).choose (b-2))) := by ring
      _ = n * (((n-1)*(n-2).choose (b-2))*(n-b)) := by rw [a,mul_assoc]
      _ = (n*(n-1).choose (b-1))*(b-1)*(n-b) := by rw [d]; ring
      _ = _ := by rw [e]
  rw [←Nat.cast_sub (by omega : b ≤ n),←Nat.cast_one (R:=ℝ),←Nat.cast_sub (by omega : 1 ≤ n),
    ←Nat.cast_sub (by omega : 1 ≤ b),←Nat.cast_ofNat (R:=ℝ) (n:=2),
    ←Nat.cast_sub (by omega : 2 ≤ n)]
  exact_mod_cast t


theorem sample2 (edges2 : ∀ {n : ℕ} (G : Gr n),
    (univ.filter (fun e : Fin n × Fin n => G.Adj e.1 e.2)).card =
      2 * G.copyCount (Complete 2)) {n k b : ℕ} (G : Gr n)
    (hk : 2 ≤ k) (free : (cycleGraph (2*k+1)).Free G) (hb : 2 ≤ b) (bn : b < n) :
    ((used2 G).card:ℝ)*b*((b:ℝ)-1)*((n:ℝ)-b) ≤
      2*extremal (Complete 2) (cycleGraph (2*k)) b*n*((n:ℝ)-1)*((n:ℝ)-2) := by
  let B := (univ : Finset (Fin n)).powersetCard b
  let E := extremal (Complete 2) (cycleGraph (2*k)) b
  have u : ((used2 G).card:ℝ) * ((n-3).choose (b-2):ℝ) ≤ (n.choose b:ℝ) * (2*E) := by
    have s := sum_le_sum (s:=used2 G) fun p hp => chance2E hb hp
    rw [sum_const,nsmul_eq_mul,sum_comm] at s
    apply s.trans
    have e : n.choose b = B.card := by simp [B]
    rw [e,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun _ m => each2E edges2 (by omega : 2 ≤ 2*k) free
      (mem_powersetCard.mp m).2
  have cp : (0:ℝ) < n.choose b := by exact_mod_cast Nat.choose_pos bn.le
  have big : (3:ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
  apply le_of_mul_le_mul_left _ cp
  calc
    _ = (used2 G).card * (((n-3).choose (b-2):ℝ) * n * ((n:ℝ)-1) * ((n:ℝ)-2)) := by
      rw [hyper2E hb bn]
      ring
    _ = ((used2 G).card * ((n-3).choose (b-2):ℝ)) *
        ((n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)) := by ring
    _ ≤ ((n.choose b:ℝ) * (2*E)) * ((n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)) :=
      mul_le_mul_of_nonneg_right u (by
        exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
    _ = _ := by unfold E; ring



open SimpleGraph Finset Audit.A7734
open scoped Classical

theorem uniqueMiddle2 {n : ℕ} {G : Gr n} (fr : (cycleGraph 4).Free G)
    {x y u v : Fin n} (xy : x ≠ y)
    (ux : G.Adj u x) (uy : G.Adj u y) (vx : G.Adj v x) (vy : G.Adj v y) :
    u = v := by
  by_contra uv
  change u ≠ v at uv
  let f : Fin 4 → Fin n := ![x,u,y,v]
  apply fr
  refine ⟨⟨⟨f,?_⟩,?_⟩⟩
  · intro i j e
    fin_cases i <;> fin_cases j <;>
      first | exact ux | exact uy | exact vx | exact vy | exact ux.symm | exact uy.symm
            | exact vx.symm | exact vy.symm | exact absurd e (by decide)
  · intro i j
    change f i = f j → i = j
    fin_cases i <;> fin_cases j <;>
      simp [f,xy,xy.symm,uv,uv.symm,ux.ne,uy.ne,vx.ne,vy.ne,
        ux.ne.symm,uy.ne.symm,vx.ne.symm,vy.ne.symm]

theorem c4Bound2 (edges2 : ∀ {n : ℕ} (G : Gr n),
    (univ.filter (fun e : Fin n × Fin n => G.Adj e.1 e.2)).card = 2 * G.copyCount (Complete 2))
    {n : ℕ} (G : Gr n) (fr : (cycleGraph 4).Free G) :
    2 * (G.copyCount (Complete 2):ℝ) ≤ n * (Real.sqrt n + 1) := by
  let a (z x : Fin n) : ℝ := if G.Adj z x then 1 else 0
  let d (z : Fin n) : ℝ := ∑ x, a z x
  have size : ∑ z, d z = 2 * (G.copyCount (Complete 2):ℝ) := by
    calc
      _ = ∑ e : Fin n × Fin n, a e.1 e.2 := by rw [Fintype.sum_prod_type]
      _ = _ := by simp only [a,sum_boole,edges2,Nat.cast_mul,Nat.cast_ofNat]
  have paths (x y : Fin n) :
      ∑ z, a z x * a z y ≤ 1 + (if x=y then ∑ z, a z x else 0) := by
    by_cases h : x=y
    · subst y
      rw [ite_eq_left rfl]
      have one (z : Fin n) : a z x * a z x = a z x := by
        unfold a
        split <;> simp
      simp_rw [one]
      linarith
    rw [ite_eq_right h,add_zero]
    have card : (univ.filter (fun z => G.Adj z x ∧ G.Adj z y)).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      obtain ⟨ux,uy⟩ := (mem_filter.mp hu).2
      obtain ⟨vx,vy⟩ := (mem_filter.mp hv).2
      exact uniqueMiddle2 fr h ux uy vx vy
    have one (z : Fin n) :
        a z x * a z y = if G.Adj z x ∧ G.Adj z y then (1:ℝ) else 0 := by
      by_cases u : G.Adj z x <;> by_cases v : G.Adj z y <;> simp [a,u,v]
    simp_rw [one,sum_boole]
    exact_mod_cast card
  have pathsSum : ∑ z, d z ^ 2 ≤ (n:ℝ)^2 + ∑ z, d z := by
    calc
      _ = ∑ z, ∑ x, ∑ y, a z x * a z y := by simp_rw [d,pow_two,sum_mul,mul_sum]
      _ = ∑ x, ∑ y, ∑ z, a z x * a z y := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ x, ∑ y, (1 + (if x=y then ∑ z, a z x else 0)) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => paths x y
      _ = _ := by
        simp [sum_add_distrib,pow_two,d]
        exact sum_comm
  have sq : (∑ z, d z)^2 ≤ (n:ℝ)*((n:ℝ)^2 + ∑ z, d z) := by
    apply le_trans (sq_sum_le_card_mul_sum_sq (s := univ) (f := d))
    rw [card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left pathsSum (by positivity)
  rw [← size]
  by_contra! h
  have g : (n:ℝ)*Real.sqrt n < (∑ z, d z) - n := by linarith
  have t := mul_self_lt_mul_self (by positivity) g
  have u : (n:ℝ) * Real.sqrt n * ((n:ℝ)*Real.sqrt n) = (n:ℝ)^3 := by
    rw [← pow_two,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  rw [u] at t
  have v := mul_nonneg (show 0 ≤ (n:ℝ) by positivity)
    (show 0 ≤ (∑ z, d z) - n by exact (show 0 ≤ (n:ℝ)*Real.sqrt n by positivity).trans g.le)
  linarith only [t,v,sq]



open Finset Filter

theorem half2 {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) {T E B : ℝ}
    (_en : 0 ≤ E) (bn : 0 ≤ B) (te : 3*T ≤ ((k:ℝ)-1)*E)
    (eb : E*((((n+1)/2:ℕ):ℝ))*((((n+1)/2:ℕ):ℝ)-1)*((n:ℝ)-(((n+1)/2:ℕ):ℝ))
      ≤ 2*B*n*((n:ℝ)-1)*((n:ℝ)-2)) :
    T ≤ (16*((k:ℝ)-1)/3)*B := by
  set m : ℝ := (((n+1)/2:ℕ):ℝ)
  have lo : (n:ℝ) ≤ 2*m := by unfold m; norm_cast; omega
  have hi : 2*m ≤ (n:ℝ)+1 := by unfold m; norm_cast; omega
  have p : (3:ℝ) ≤ n := by exact_mod_cast hn
  have q : (2:ℝ) ≤ k := by exact_mod_cast hk
  have mp : 0 < m := by linarith
  have mu : 0 < m-1 := by linarith
  have mv : 0 < (n:ℝ)-m := by linarith
  have u : 2*B*n*((n:ℝ)-2)*((n:ℝ)-1) ≤ 2*B*(2*m)*(2*(m-1))*(2*((n:ℝ)-m)) := by
    gcongr <;> linarith
  have le : E ≤ 16*B := by
    apply le_of_mul_le_mul_right _ (show 0 < m*(m-1)*((n:ℝ)-m) by positivity)
    linarith only [eb,u]
  linarith only [te,mul_le_mul_of_nonneg_left le (show 0 ≤ (k:ℝ)-1 by linarith)]

theorem roundThird2 {N m : ℝ} (p : 6 ≤ N) (lo : N ≤ 3*m) (hi : 3*m ≤ N+2) :
    3*(Real.sqrt m+1)*(N-2) ≤ (Real.sqrt 3*Real.sqrt N+12)*(N-3) := by
  have np : 0 < N := by linarith
  have mp : 0 < m := by linarith
  have z : (Real.sqrt 3 * Real.sqrt N)^2 = 3*N := by
    rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt np.le]
  have a : 3*Real.sqrt m ≤ Real.sqrt 3*Real.sqrt N+3 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [z,hi,Real.sq_sqrt mp.le,show 0 ≤ Real.sqrt 3*Real.sqrt N by positivity]
  have b : Real.sqrt 3*Real.sqrt N ≤ 2*N := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [z,p]
  linarith only [b,p,mul_le_mul_of_nonneg_right a (show 0 ≤ N-2 by linarith)]

theorem finiteThird2 {N m T E B : ℝ} (p : 6 ≤ N) (lo : N ≤ 3*m) (hi : 3*m ≤ N+2)
    (_en : 0 ≤ E) (_bn : 0 ≤ B) (te : 3*T ≤ E)
    (eb : E*m*(m-1)*(N-m) ≤ 2*B*N*(N-1)*(N-2))
    (bb : 2*B ≤ m*(Real.sqrt m+1)) :
    T ≤ (Real.sqrt 3*Real.sqrt N / 2 + 6)*N := by
  have np : 0 < N := by linarith
  have nu : 0 < N-1 := by linarith
  have nv : 0 < N-2 := by linarith
  have mp : 0 < m := by linarith
  have mu : 0 < m-1 := by linarith
  have mv : 0 < N-m := by linarith
  have den : 2*(N-3)*(N-1) ≤ 9*(m-1)*(N-m) := by
    have u : (N-3)*(2*(N-1)) ≤ (3*(m-1))*(3*(N-m)) := by
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    linarith only [u]
  apply le_of_mul_le_mul_right _ (show 0 < 3*m*(m-1)*(N-m) by positivity)
  calc
    _ ≤ E*m*(m-1)*(N-m) := by
      linarith only [mul_le_mul_of_nonneg_right te (show 0 ≤ m*(m-1)*(N-m) by positivity)]
    _ ≤ 2*B*N*(N-1)*(N-2) := eb
    _ ≤ m*(Real.sqrt m+1)*N*(N-1)*(N-2) := by
      linarith only [mul_le_mul_of_nonneg_right bb (show 0 ≤ N*(N-1)*(N-2) by positivity)]
    _ ≤ _ := by
      have u := mul_le_mul_of_nonneg_left (roundThird2 p lo hi)
        (show 0 ≤ m*N*(N-1) by positivity)
      have v := mul_le_mul_of_nonneg_left den
        (show 0 ≤ (Real.sqrt 3*Real.sqrt N+12)*N*m by positivity)
      linarith only [u,v]

theorem third2 (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ ∃ b : ℕ, 2 ≤ b ∧ b < n ∧
      ∀ T E B : ℝ, 0 ≤ E → 0 ≤ B → 3*T ≤ E →
        E*b*((b:ℝ)-1)*((n:ℝ)-b) ≤ 2*B*n*((n:ℝ)-1)*((n:ℝ)-2) →
        2*B ≤ b*(Real.sqrt b+1) → T ≤ (Real.sqrt 3 / 2 + ε) * (n:ℝ)^(3/2:ℝ) := by
  filter_upwards [eventually_ge_atTop 6,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((6/ε)^2))] with n hn hnε
  let b := (n+2)/3
  refine ⟨by omega,b,by unfold b; omega,by unfold b; omega,?_⟩
  intro T E B en bn te eb bb
  have p : (6:ℝ) ≤ n := by exact_mod_cast hn
  have lo : (n:ℝ) ≤ 3*b := by unfold b; norm_cast; omega
  have hi : 3*(b:ℝ) ≤ (n:ℝ)+2 := by unfold b; norm_cast; omega
  have q : 6/ε ≤ Real.sqrt n := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    exact hnε
  have u : 6 ≤ Real.sqrt n * ε := (div_le_iff₀ ep).mp q
  refine (finiteThird2 p lo hi en bn te eb bb).trans ?_
  rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add (by linarith : 0 < (n:ℝ)),
    Real.rpow_one,← Real.sqrt_eq_rpow]
  linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ (n:ℝ) by positivity)]



theorem yesCycle2 {m : ℕ} (mm : 2 ≤ m) : admissible (cycleGraph m) := by
  refine ⟨by omega,fun x => ?_⟩
  match m with
  | 0 | 1 => omega
  | j+2 =>
    refine ⟨x+1,?_⟩
    rw [cycleGraph_adj]
    exact Or.inr (by abel)

theorem yesComplete2 {m : ℕ} (mm : 2 ≤ m) : admissible (Complete m) := by
  refine ⟨by omega,fun x => ?_⟩
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  by_cases eq : x=i
  · exact ⟨j,show x ≠ j by rw [eq]; exact fun e => absurd (congrArg Fin.val e) (by decide : (0:ℕ) ≠ 1)⟩
  exact ⟨i,eq⟩

theorem near2 (G : Gr n) (hk : 2 ≤ k) (free : (cycleGraph (2*k+1)).Free G) :
    3 * (G.copyCount (Complete 3):ℝ) ≤ ((k:ℝ)-1)*(used2 G).card := by
  rw [cliqueCount7]
  have h := weighted2 G k (path2 G hk free)
  have z := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at z
  exact z

-- [REPAIR] DOMAIN_CLARIFICATION L151-157,L503-541,L546-600: the first bound is asymptotic while the second is an exact inequality for each order, including orders below three where the left side vanishes.
-- [REPAIR] PROOF_COMPLETION L519-541,L554-600: sample a fixed number of vertices uniformly. Count each edge with a third vertex outside the sample, using a hypergeometric probability in place of the paired colouring or concentration argument.
theorem prove_claim_2 : Audit.A7734.claim_2 := by
  constructor
  · intro ε ep
    filter_upwards [third2 ε ep] with n h
    obtain ⟨_,b,hb,bn,estimate⟩ := h
    have four : 2*extremal (Complete 2) (cycleGraph 4) b ≤ b*(Real.sqrt b+1) := by
      rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      apply upperEx6 _ _ (yesComplete2 (by decide)) (yesCycle2 (by decide))
      intro G fr
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
      exact c4Bound2 edges2 G fr
    apply upperEx6 _ _ (yesComplete2 (by decide)) (yesCycle2 (by decide))
    intro G fr
    have a := near2 (k:=2) G le_rfl fr
    norm_num at a
    exact estimate _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) a
      (sample2 edges2 G le_rfl fr hb bn) four
  intro k hk n
  apply upperEx6 _ _ (yesComplete2 (by decide)) (yesCycle2 (by omega))
  intro G fr
  by_cases h : 3 ≤ n
  · exact half2 h hk (Nat.cast_nonneg _) (Nat.cast_nonneg _) (near2 G hk fr)
      (sample2 edges2 G hk fr (by omega) (by omega))
  have e : G.cliqueFinset 3 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro T m
    have w := (mem_cliqueFinset_iff.mp m).2
    have t := card_le_univ T
    rw [Fintype.card_fin] at t
    omega
  rw [cliqueCount7,e,card_empty,Nat.cast_zero]
  exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ k by omega)))) (by norm_num)) (Nat.cast_nonneg _)

end Sub.S10426
