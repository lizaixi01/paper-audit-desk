import Audit.A4292
import Audit.A4292s32

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4503

open Audit.A4292s32
open Audit.A4292.Friedman0405020GraphReadback (Graph order includes proper connected realized Adj)
open Relation Set
open scoped Classical

variable {V W A B : Type} {d : ℕ}

theorem count_classes {ι α β : Type} (f : ι → α) (g : ι → β)
    (h : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ e : Set.range f ≃ Set.range g, ∀ i, e ⟨f i,i,rfl⟩ = ⟨g i,i,rfl⟩ := by
  choose idx hx using (show ∀ u : Set.range f, ∃ i, f i = u.val from fun u => u.property)
  let T : Set.range f → Set.range g := fun u => ⟨g (idx u),idx u,rfl⟩
  have app (i) : T ⟨f i,i,rfl⟩ = ⟨g i,i,rfl⟩ :=
    Subtype.ext ((h _ _).mp (hx _))
  have hj : Function.Injective T := by
    intro u v eq
    exact Subtype.ext ((hx _).symm.trans (((h _ _).mpr (congrArg Subtype.val eq)).trans (hx _)))
  have hs : Function.Surjective T := by
    rintro ⟨_,i,rfl⟩
    exact ⟨_,app i⟩
  exact ⟨Equiv.ofBijective T ⟨hj,hs⟩,app⟩

theorem extend_matching {I : Type} {N : Type} [Finite N] (f g : I → N)
    (h : ∀ i j, f i = f j ↔ g i = g j) : ∃ p : Equiv.Perm N, ∀ i, p (f i) = g i := by
  obtain ⟨e,he⟩ := count_classes f g h
  refine ⟨Equiv.extendSubtype e,fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ (show f i ∈ Set.range f from ⟨i,rfl⟩),he]
 

def Feasible (G : Colored d V A) :=
  ∀ a b, G.color a = G.color b → (G.start a = G.start b ↔ G.stop a = G.stop b)

def SimpleSource (G : Colored d V A) :=
  ∀ a b, G.start a = G.start b → G.color a = G.color b → a = b

theorem realize [Finite V] (G : Colored d V A) (h : Feasible G) :
    ∃ σ : Fin (d/2) → Equiv.Perm V, ∀ a, σ (G.color a) (G.start a) = G.stop a := by
  have aux (j : Fin (d/2)) : ∃ p : Equiv.Perm V, ∀ a : {a // G.color a = j},
      p (G.start a.val) = G.stop a.val :=
    extend_matching (I:={a // G.color a = j}) (fun a => G.start a.val) (fun a => G.stop a.val) fun a b =>
      h _ _ (a.property.trans b.property.symm)
  choose σ hσ using aux
  exact ⟨σ,fun a => hσ (G.color a) ⟨a,rfl⟩⟩

theorem tame_of [Finite V] (G : Colored d V A) (hc : joins G)
    (hs : SimpleSource G) (hf : Feasible G) : tame G := by
  obtain ⟨σ,hσ⟩ := realize G hf
  let e := Finite.equivFin V
  refine ⟨hc,hs,Nat.card V,fun j => e.permCongr (σ j),e.toEmbedding,?_⟩
  intro a
  simp only [Equiv.permCongr_apply,Equiv.coe_toEmbedding,Equiv.symm_apply_apply,hσ]

theorem feasible_of (G : Colored d V A) (h : tame G) : Feasible G := by
  obtain ⟨_,_,_,σ,u,e⟩ := h
  intro a b he
  have hx := e a
  rw [he] at hx
  rw [←u.injective.eq_iff (a:=G.stop a) (b:=G.stop b),←hx,←e b,(σ _).injective.eq_iff,u.injective.eq_iff]

def bi : Bool ≃ Fin (4/2) where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv := by decide
  right_inv := by decide

def both {α β : Type} (p r : α ↪ β) := ∀ v, v ∈ Set.range p ∪ Set.range r

abbrev edgeStep (G : Colored d V A) (x y : V) :=
  ∃ a, G.start a = x ∧ G.stop a = y ∨ G.start a = y ∧ G.stop a = x

theorem step_symm {G : Colored d V A} {x y : V} (h : edgeStep G x y) : edgeStep G y x := by
  obtain ⟨a,e⟩ := h
  exact ⟨a,e.symm⟩

theorem step_all (G : Colored d V A) (x : V) (h : ∀ v, ReflTransGen (edgeStep G) x v) :
    joins G := by
  refine ⟨⟨x⟩,fun v w => ?_⟩
  have rev {u} (e : ReflTransGen (edgeStep G) x u) : ReflTransGen (edgeStep G) u x := by
    induction e with
    | refl => exact .refl
    | tail _ b ih => exact .head (step_symm b) ih
  exact (rev (h v)).trans (h w)

noncomputable def num [Finite V] [Finite A] (G : Colored 4 V A) :
    Graph (Nat.card V) (Nat.card A) where
  src i := Finite.equivFin V (G.start ((Finite.equivFin A).symm i))
  dst i := Finite.equivFin V (G.stop ((Finite.equivFin A).symm i))
  label i := bi.symm (G.color ((Finite.equivFin A).symm i))

noncomputable def numbered [Finite V] [Finite W] (p : V ↪ W) : Fin (Nat.card V) ↪ Fin (Nat.card W) :=
  (Finite.equivFin V).symm.toEmbedding.trans (p.trans (Finite.equivFin W).toEmbedding)

theorem num_connected [Finite V] [Finite A] (G : Colored 4 V A) (hc : joins G) : connected (num G) := by
  obtain ⟨⟨x⟩,h⟩ := hc
  refine ⟨Finite.equivFin V x,?_⟩
  intro v
  obtain ⟨y,rfl⟩ := (Finite.equivFin V).surjective v
  refine ReflTransGen.lift (r:=edgeStep G) (p:=Adj (num G)) (Finite.equivFin V) ?_ _ _ (h x y)
  rintro u v ⟨a,e⟩
  refine ⟨Finite.equivFin A a,?_⟩
  simpa [num] using e

theorem num_realized [Finite V] [Finite A] (G : Colored 4 V A) (hf : Feasible G) :
    realized (num G) := by
  obtain ⟨p,hp⟩ := realize G hf
  let e := Finite.equivFin V
  refine ⟨e.permCongr (p (bi false)),e.permCongr (p (bi true)),?_⟩
  intro a
  have t' (c) : (if bi.symm c then e.permCongr (p (bi true)) else e.permCongr (p (bi false))) =
      e.permCongr (p c) := by
    obtain ⟨b,rfl⟩ := bi.surjective c
    cases b <;> simp
  unfold num
  dsimp only
  rw [t']
  simp [e,Equiv.permCongr_apply,hp]

theorem preserves_num [Finite V] [Finite W] [Finite A] [Finite B]
    {G : Colored 4 V A} {H : Colored 4 W B} {p : V ↪ W} {q : A ↪ B} (h : preserves G H p q) :
    includes (num G) (num H) (numbered p) (numbered q) := by
  intro e
  obtain ⟨a,rfl⟩ := (Finite.equivFin A).surjective e
  obtain ⟨u,v,l⟩ := h a
  simp [num,numbered,u,v,l]

theorem both_num [Finite V] [Finite W] {p r : V ↪ W} (h : both p r) (w : Fin (Nat.card W)) :
    (∃ x, numbered p x = w) ∨ (∃ x, numbered r x = w) := by
  obtain ⟨y,rfl⟩ := (Finite.equivFin W).surjective w
  rcases h y with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact .inl ⟨Finite.equivFin V x,by simp [numbered]⟩
  · exact .inr ⟨Finite.equivFin V x,by simp [numbered]⟩

theorem no_num [Finite V] [Finite W] {p : V ↪ W} (h : ¬Function.Surjective p) :
    ¬ Function.Surjective (numbered p) := by
  intro e
  apply h
  intro w
  obtain ⟨i,hi⟩ := e (Finite.equivFin W w)
  exact ⟨_,(Finite.equivFin W).injective hi⟩

theorem on_two (h : Audit.A4292.claim_32) [Finite V] [Finite W] [Finite A] [Finite B]
    {G : Colored 4 V A} {H : Colored 4 W B} (hf : Feasible G) (hg : joins G) (hh : joins H)
    {p r : V ↪ W} {q s : A ↪ B} (h1 : preserves G H p q) (h2 : preserves G H r s)
    (hv : both p r) (he : both q s) (hn : ¬ Function.Surjective p ∨ ¬ Function.Surjective q) :
    (Nat.card A : ℤ) - Nat.card V < (Nat.card B : ℤ) - Nat.card W :=
  h _ _ _ _ (num G) (num H) (numbered p) (numbered r) (numbered q) (numbered s)
    (num_realized G hf) (num_connected G hg) (num_connected H hh)
    (preserves_num h1) (preserves_num h2) (both_num hv) (both_num he) (hn.imp no_num no_num)

abbrev ports (d : ℕ) (V : Type) := V × Fin (d/2+1)
abbrev wires (d : ℕ) (V A : Type) := A ⊕ (V × Fin (d/2))

def expand (G : Colored d V A) : Colored 4 (ports d V) (wires d V A) where
  start
    | .inl a => (G.start a,(G.color a).castSucc)
    | .inr (v,i) => (v,i.castSucc)
  stop
    | .inl a => (G.stop a,(G.color a).castSucc)
    | .inr (v,i) => (v,i.succ)
  color
    | .inl _ => bi true
    | .inr _ => bi false

theorem expand_realisable (G : Colored d V A) (h : Feasible G) : Feasible (expand G) := by
  rintro (a|⟨v,i⟩) (b|⟨w,j⟩) hc <;> simp [expand] at hc ⊢
  exact h a b

def vertexMap (d : ℕ) (p : V ↪ W) : ports d V ↪ ports d W :=
  p.prodMap (Function.Embedding.refl _)

def wireMap (d : ℕ) (p : V ↪ W) (q : A ↪ B) : wires d V A ↪ wires d W B :=
  q.sumMap (p.prodMap (Function.Embedding.refl _))

theorem expanded_pres {G : Colored d V A} {H : Colored d W B}
    {p : V ↪ W} {q : A ↪ B} (h : preserves G H p q) :
    preserves (expand G) (expand H) (vertexMap d p) (wireMap d p q) := by
  rintro (a|⟨v,i⟩)
  · obtain ⟨u,v,e⟩ := h a
    change (H.start (q a),(H.color (q a)).castSucc) = (p (G.start a),(G.color a).castSucc) ∧
      (H.stop (q a),(H.color (q a)).castSucc) = (p (G.stop a),(G.color a).castSucc) ∧ bi true = bi true
    rw [u,v,e];exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩

theorem port_up (G : Colored d V A) (v : V) (i : Fin (d/2+1)) :
    ReflTransGen (edgeStep (expand G)) (v,0) (v,i) := by
  induction i using Fin.induction with
  | zero => exact .refl
  | succ j ih => exact ih.tail ⟨.inr (v,j),.inl ⟨rfl,rfl⟩⟩

theorem port_move (G : Colored d V A) (v : V) (i j : Fin (d/2+1)) :
    ReflTransGen (edgeStep (expand G)) (v,i) (v,j) := by
  have rev {a b} (e : ReflTransGen (edgeStep (expand G)) a b) :
      ReflTransGen (edgeStep (expand G)) b a := by
    induction e with
    | refl => exact .refl
    | tail _ h ih => exact .head (step_symm h) ih
  exact (rev (port_up G v i)).trans (port_up G v j)

theorem expanded_joins (G : Colored d V A) (hc : joins G) : joins (expand G) := by
  obtain ⟨⟨v⟩,h⟩ := hc
  apply step_all _ (v,0)
  have reach {u : V} (p : ReflTransGen (edgeStep G) v u) :
      ReflTransGen (edgeStep (expand G)) (v,0) (u,0) := by
    induction p with
    | refl => exact .refl
    | @tail i j _ e ih =>
      obtain ⟨a,ha⟩ := e
      let t := (G.color a).castSucc
      refine ((ih.trans (port_move G i _ t)).tail ?_).trans (port_move G j t 0)
      refine ⟨.inl a,?_⟩
      rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨rfl,rfl⟩
  rintro ⟨u,i⟩
  exact (reach (h v u)).trans (port_move G u _ _)

theorem ports_both {p r : V ↪ W} (hv : both p r) (d : ℕ) :
    both (vertexMap d p) (vertexMap d r) := by
  rintro ⟨w,i⟩
  rcases hv w with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact .inl ⟨(x,i),rfl⟩
  · exact .inr ⟨(x,i),rfl⟩

theorem wires_both {p r : V ↪ W} {q s : A ↪ B} (hv : both p r) (he : both q s) (d : ℕ) :
    both (wireMap d p q) (wireMap d r s) := by
  rintro (b|⟨w,i⟩)
  · rcases he b with ⟨a,rfl⟩|⟨a,rfl⟩
    · exact .inl ⟨.inl a,rfl⟩
    · exact .inr ⟨.inl a,rfl⟩
  · rcases hv w with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact .inl ⟨.inr (x,i),rfl⟩
    · exact .inr ⟨.inr (x,i),rfl⟩

theorem strict_expanded {p : V ↪ W} {q : A ↪ B} (d : ℕ)
    (h : ¬ Function.Surjective p ∨ ¬ Function.Surjective q) :
    ¬ Function.Surjective (vertexMap d p) ∨ ¬ Function.Surjective (wireMap d p q) := by
  rcases h with h|h
  · left
    intro f
    apply h
    intro w
    obtain ⟨⟨v,i⟩,e⟩ := f (w,0)
    exact ⟨v,congrArg Prod.fst e⟩
  · right
    intro f
    apply h
    intro b
    obtain ⟨a|⟨v,i⟩,e⟩ := f (.inl b)
    · exact ⟨a,Sum.inl.inj e⟩
    · change Sum.inr (p v,i) = (Sum.inl b : wires d W B) at e
      contradiction

theorem keeps_order (d : ℕ) (V A : Type) [Finite V] [Finite A] :
    (Nat.card (wires d V A) : ℤ) - Nat.card (ports d V) = (Nat.card A : ℤ) - Nat.card V := by
  simp only [ports,wires,Nat.card_sum,Nat.card_prod,Nat.card_fin]
  push_cast
  ring

theorem all_colors (h : Audit.A4292.claim_32) : Audit.A4292s32.claim_1 := by
  intro d _ _ X A Y B _ _ _ _ G H hg hh p r q s h1 h2 hv he hn
  have result := on_two h (expand_realisable _ (feasible_of G hg))
    (expanded_joins _ hg.1) (expanded_joins _ hh)
    (expanded_pres h1) (expanded_pres h2) (ports_both hv d) (wires_both hv he d)
    (strict_expanded d hn)
  rw [keeps_order,keeps_order] at result
  exact result

def keyEdge (G : Colored d V A) (a : A) : V × V × Fin (d/2) :=
  (G.start a,G.stop a,G.color a)

abbrev Images (G : Colored d V A) := Set.range (keyEdge G)

def mark (G : Colored d V A) (a : A) : Images G := ⟨_,a,rfl⟩

def contract (G : Colored d V A) : Colored d V (Images G) :=
  ⟨fun a => a.val.1,fun a => a.val.2.1,fun a => a.val.2.2⟩

theorem mark_onto (G : Colored d V A) : Function.Surjective (mark G) := by
  rintro ⟨_,a,rfl⟩
  exact ⟨a,rfl⟩

theorem contract_joins (G : Colored d V A) (hc : joins G) : joins (contract G) := by
  refine ⟨hc.1,fun x y => ReflTransGen.mono (r:=edgeStep G) (p:=edgeStep (contract G)) ?_ x y (hc.2 x y)⟩
  rintro u v ⟨a,ha⟩
  exact ⟨mark G a,ha⟩

theorem contract_tame (G : Colored d V A) [Finite V] (hg : Feasible G) (hc : joins G) :
    tame (contract G) := by
  apply tame_of _ (contract_joins G hc)
  · rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ hs he
    change G.start a = G.start b at hs
    change G.color a = G.color b at he
    exact Subtype.ext (Prod.ext hs (Prod.ext ((hg a b he).mp hs) he))
  · rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ he
    exact hg a b he

def projectMap {G : Colored d V A} {H : Colored d W B} {p : V ↪ W} {q : A ↪ B}
    (h : preserves G H p q) : Images G ↪ Images H where
  toFun a := ⟨(p a.val.1,p a.val.2.1,a.val.2.2),by
    obtain ⟨_,x,rfl⟩ := a
    exact ⟨q x,Prod.ext (h x).1 (Prod.ext (h x).2.1 (h x).2.2)⟩⟩
  inj' := by
    intro u v e
    have hx := congrArg Subtype.val e
    simp only [Prod.mk.injEq,p.injective.eq_iff] at hx
    exact Subtype.ext (Prod.ext hx.1 (Prod.ext hx.2.1 hx.2.2))

theorem project_mark {G : Colored d V A} {H : Colored d W B} {p : V ↪ W} {q : A ↪ B}
    (h : preserves G H p q) (a : A) : projectMap h (mark G a) = mark H (q a) :=
  Subtype.ext (Prod.ext (h a).1.symm (Prod.ext (h a).2.1.symm (h a).2.2.symm))

theorem project_pres {G : Colored d V A} {H : Colored d W B} {p : V ↪ W} {q : A ↪ B}
    (h : preserves G H p q) : preserves (contract G) (contract H) p (projectMap h) :=
  fun _ => ⟨rfl,rfl,rfl⟩

theorem project_both {G : Colored d V A} {H : Colored d W B} {p r : V ↪ W} {q s : A ↪ B}
    (h1 : preserves G H p q) (h2 : preserves G H r s) (he : both q s) :
    both (projectMap h1) (projectMap h2) := by
  intro b
  obtain ⟨y,rfl⟩ := mark_onto H b
  rcases he y with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact .inl ⟨_,project_mark h1 x⟩
  · exact .inr ⟨_,project_mark h2 x⟩

theorem difference [Finite V] [Finite W] (p : V ↪ W) :
    Nat.card ↥((Set.range p)ᶜ) + Nat.card V = Nat.card W := by
  let _ := Fintype.ofFinite W
  have le := Nat.card_le_card_of_injective p p.injective
  have eq : Nat.card ↥((Set.range p)ᶜ) = Nat.card W - Nat.card (Set.range p) := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_compl_set]
  rw [eq,Nat.card_range_of_injective p.injective,Nat.sub_add_cancel le]

theorem excess [Finite V] [Finite W] [Finite A] [Finite B]
    {G : Colored d V A} {H : Colored d W B} {p : V ↪ W} {q : A ↪ B} (h : preserves G H p q) :
    Nat.card (Images H) + Nat.card A ≤ Nat.card B + Nat.card (Images G) := by
  choose back inv using mark_onto H
  let lift : ↥((Set.range (projectMap h))ᶜ) → ↥((Set.range q)ᶜ) := fun y =>
    ⟨back y.val,by
      rintro ⟨x,hx⟩
      exact y.property ⟨_,(project_mark h x).trans (by rw [hx,inv])⟩⟩
  have inj : Function.Injective lift := by
    intro u v e
    have he : back u.val = back v.val := congrArg Subtype.val e
    exact Subtype.ext ((inv _).symm.trans ((congrArg (mark H) he).trans (inv _)))
  have l := Nat.card_le_card_of_injective lift inj
  have a := difference q
  have b := difference (projectMap h)
  omega

theorem original_colors (h : Audit.A4292s32.claim_1) [Finite V] [Finite W] [Finite A] [Finite B]
    {G : Colored 4 V A} {H : Colored 4 W B} (hf : Feasible G) (hg : joins G) (hh : joins H)
    {p r : V ↪ W} {q s : A ↪ B} (h1 : preserves G H p q) (h2 : preserves G H r s)
    (hv : both p r) (he : both q s) (hn : ¬ Function.Surjective p ∨ ¬ Function.Surjective q) :
    (Nat.card A : ℤ) - Nat.card V < (Nat.card B : ℤ) - Nat.card W := by
  by_cases vp : Function.Surjective p
  · have e := Nat.card_congr (Equiv.ofBijective p ⟨p.injective,vp⟩)
    let _ := Fintype.ofFinite A
    let _ := Fintype.ofFinite B
    have l : Nat.card A < Nat.card B := by
      rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_injective_not_surjective q q.injective (hn.resolve_left (not_not.mpr vp))
    omega
  · have hh' := h 4 (by decide) (by decide) _ _ _ _ (contract G) (contract H)
      (contract_tame G hf hg) (contract_joins H hh) p r (projectMap h1) (projectMap h2)
      (project_pres h1) (project_pres h2) hv (project_both h1 h2 he) (.inl vp)
    have b := excess h1
    omega

variable {m n k l : ℕ}

def colored (G : Graph n m) : Colored 4 (Fin n) (Fin m) :=
  ⟨G.src,G.dst,bi ∘ G.label⟩

theorem feasible_back (G : Graph n m) (h : realized G) : Feasible (colored G) := by
  obtain ⟨p,q,h⟩ := h
  intro a b e
  have ee : G.label a = G.label b := bi.injective e
  have hh := h a
  rw [ee] at hh
  change G.src a = G.src b ↔ G.dst a = G.dst b
  rw [←hh,←h b,(if G.label b then q else p).injective.eq_iff]

theorem joins_back (G : Graph n m) (h : connected G) : joins (colored G) := by
  obtain ⟨v,hv⟩ := h
  exact step_all (colored G) v hv

theorem map_back {G : Graph n m} {H : Graph k l} {p : Fin n ↪ Fin k} {q : Fin m ↪ Fin l}
    (h : includes G H p q) : preserves (colored G) (colored H) p q :=
  fun a => ⟨(h a).1.symm,(h a).2.1.symm,congrArg bi (h a).2.2.symm⟩

theorem solution : Audit.A4292.claim_32 ↔ Audit.A4292s32.claim_1 := by
  refine ⟨all_colors,?_⟩
  intro h n m k l G H p r q s hf hg hh h1 h2 hv he hn
  have z := original_colors h (feasible_back G hf) (joins_back G hg) (joins_back H hh)
    (map_back h1) (map_back h2) hv he hn
  simpa only [order,Nat.card_fin] using z

end Sub.S4503
