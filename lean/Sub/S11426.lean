import Mathlib
import Audit.A8970

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11426

open scoped Classical
open Audit.A8970

variable {V E : Type} {g : E → V × V} {S T H : Set E} {x y z u v : V}
  {a b c : E × Bool} {p q r : List (E × Bool)} {e f : E} {w k l n : ℕ} {t : ℕ} {C : Finset E}

abbrev src (g : E → V × V) (a : E × Bool) := auditTailV g a
abbrev dst (g : E → V × V) (a : E × Bool) := auditHeadV g a
def flipD (a : E × Bool) : E × Bool := (a.1,!a.2)

@[simp] theorem src_flip (g : E → V × V) (a : E × Bool) :
    src g (flipD a) = dst g a := by cases a with
  | mk e b => cases b <;> rfl

@[simp] theorem dst_flip (g : E → V × V) (a : E × Bool) :
    dst g (flipD a) = src g a := by cases a with
  | mk e b => cases b <;> rfl

theorem ends_unordered (g : E → V × V) (a : E × Bool) :
    (src g a = (g a.1).1 ∧ dst g a = (g a.1).2) ∨
    (src g a = (g a.1).2 ∧ dst g a = (g a.1).1) := by
  rcases a with ⟨e,_|_⟩
  · exact .inr ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩

def Uses (S : Set E) (p : List (E × Bool)) := ∀ a ∈ p, a.1 ∈ S

def On (g : E → V × V) (S : Set E) (x y : V) (p : List (E × Bool)) :=
  auditRoute g x y p ∧ Uses S p

def Join (g : E → V × V) (S : Set E) (x y : V) := ∃ p, On g S x y p

theorem Uses.mono (hp : Uses S p) (hst : S ⊆ T) : Uses T p :=
  fun a ha => hst (hp a ha)

@[simp] theorem uses_nil : Uses S ([] : List (E × Bool)) := by simp [Uses]

@[simp] theorem uses_cons : Uses S (a :: p) ↔ a.1 ∈ S ∧ Uses S p := by
  simp [Uses]

@[simp] theorem uses_app : Uses S (p ++ q) ↔ Uses S p ∧ Uses S q := by
  simp [Uses,or_imp,forall_and]

@[simp] theorem on_nil : On g S x y [] ↔ x = y := by simp [On,auditRoute]

@[simp] theorem route_cons : auditRoute g x y (a::p) ↔
    x = src g a ∧ auditRoute g (dst g a) y p := by
  simp only [auditRoute,List.map_cons,List.cons_append,List.cons.injEq]

theorem on_cons : On g S x y (a::p) ↔
    x = src g a ∧ a.1 ∈ S ∧ On g S (dst g a) y p := by
  simp only [On,route_cons,uses_cons];tauto

theorem On.mono (hp : On g S x y p) (hst : S ⊆ T) : On g T x y p :=
  ⟨hp.1,hp.2.mono hst⟩

theorem On.append (hp : On g S x y p) (hq : On g S y z q) : On g S x z (p++q) := by
  induction p generalizing x with
  | nil => rw [on_nil] at hp;subst x; exact hq
  | cons a p ih =>
    obtain ⟨ha,hs,hr⟩ := on_cons.mp hp
    exact on_cons.mpr ⟨ha,hs,ih hr⟩

theorem On.split (h : On g S x z (p++q)) : ∃ y, On g S x y p ∧ On g S y z q := by
  induction p generalizing x with
  | nil => exact ⟨x,on_nil.mpr rfl,h⟩
  | cons a p ih =>
    obtain ⟨ha,hs,hr⟩ := on_cons.mp h
    obtain ⟨y,hy,hy'⟩ := ih hr
    exact ⟨y,on_cons.mpr ⟨ha,hs,hy⟩,hy'⟩

theorem On.splitEdge (h : On g S x z (p++a::q)) :
    On g S x (src g a) p ∧ a.1 ∈ S ∧ On g S (dst g a) z q := by
  obtain ⟨y,hp,hq⟩ := h.split
  obtain ⟨rfl,he,ht⟩ := on_cons.mp hq
  exact ⟨hp,he,ht⟩

theorem oneStep (g : E → V × V) (ha : a.1 ∈ S) :
    On g S (src g a) (dst g a) [a] := on_cons.mpr ⟨rfl,ha,on_nil.mpr rfl⟩

theorem On.rev (hp : On g S x y p) : On g S y x (p.reverse.map flipD) := by
  induction p generalizing x with
  | nil => simp_all
  | cons a p ih =>
    obtain ⟨rfl,hs,h⟩ := on_cons.mp hp
    rw [List.reverse_cons,List.map_append,List.map_singleton]
    apply (ih h).append
    simpa only [src_flip,dst_flip] using
      oneStep g (a := flipD a) (show (flipD a).1 ∈ S from hs)

theorem On.join (hp : On g S x y p) : Join g S x y := ⟨p,hp⟩
theorem Join.refl (g : E → V × V) (S : Set E) (x : V) : Join g S x x :=
  ⟨[],on_nil.mpr rfl⟩
theorem Join.symm (h : Join g S x y) : Join g S y x := h.choose_spec.rev.join
theorem Join.trans (h : Join g S x y) (h' : Join g S y z) : Join g S x z :=
  (h.choose_spec.append h'.choose_spec).join
theorem Join.mono (h : Join g S x y) (hst : S ⊆ T) : Join g T x y :=
  (h.choose_spec.mono hst).join

theorem edgeJoin (g : E → V × V) (he : e ∈ S) : Join g S (g e).1 (g e).2 :=
  (oneStep g (a := (e,true)) he).join

theorem firstOutside (T : Set E) (h : ¬Uses T p) :
    ∃ u a v, p = u ++ a :: v ∧ Uses T u ∧ a.1 ∉ T := by
  induction p with
  | nil => exact (h uses_nil).elim
  | cons a p ih =>
    by_cases ha : a.1 ∈ T
    · obtain ⟨u,b,v,he,hu,hb⟩ := ih (fun hp => h (uses_cons.mpr ⟨ha,hp⟩))
      exact ⟨a::u,b,v,by rw [he];rfl,uses_cons.mpr ⟨ha,hu⟩,hb⟩
    · exact ⟨[],a,p,rfl,uses_nil,ha⟩

def Thin (g : E → V × V) (S : Set E) : Prop :=
  ∀ e ∈ S, ¬ Join g (S \ {e}) (g e).1 (g e).2

def Budget (g : E → V × V) (S : Set E) (w : ℕ) : Prop :=
  ∃ C : Finset E, C.card ≤ w ∧ Thin g (S \ (C : Set E))

theorem originalBudget (h : auditExcessAtMost g w) : Budget g Set.univ w := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C,hc,?_⟩
  rintro e he ⟨p,hp⟩
  exact h e he.2 ⟨p,hp.1,fun a ha => ⟨(hp.2 a ha).2,(hp.2 a ha).1.2⟩⟩

theorem Thin.mono (h : Thin g T) (hs : S ⊆ T) : Thin g S :=
  fun e he hq => h e (hs he) (hq.mono (fun _ hf => ⟨hs hf.1,hf.2⟩))

theorem Join.lift (h : Join g S x y)
    (hT : ∀ e ∈ S, Join g T (g e).1 (g e).2) : Join g T x y := by
  obtain ⟨p,hp⟩ := h
  induction p generalizing x with
  | nil => rw [on_nil] at hp;subst x; exact Join.refl .. 
  | cons a p ih =>
    obtain ⟨rfl,ha,hp⟩ := on_cons.mp hp
    apply Join.trans _ (ih hp)
    rcases ends_unordered g a with ⟨hu,hv⟩|⟨hu,hv⟩ <;> rw [hu,hv]
    · exact hT _ ha
    · exact (hT _ ha).symm

theorem Join.afterInsert (h : Join g (insert e S) x y) :
    Join g S x y ∨ (Join g S x (g e).1 ∧ Join g S (g e).2 y) ∨
      (Join g S x (g e).2 ∧ Join g S (g e).1 y) := by
  obtain ⟨p,hp⟩ := h
  induction p generalizing x with
  | nil =>
    rw [on_nil] at hp
    subst x
    exact Or.inl (Join.refl ..)
  | cons a p ih =>
    obtain ⟨rfl,ha,hp⟩ := on_cons.mp hp
    have hq := ih hp
    rcases ha with he|ha
    · have ht : Join g S (g e).1 y ∨ Join g S (g e).2 y := by
        rcases hq with h'|h'|h'
        · rcases ends_unordered g a with ⟨_,hy⟩|⟨_,hy⟩ <;> rw [hy,he] at h' <;> tauto
        · exact Or.inr h'.2
        · exact Or.inl h'.2
      rcases ends_unordered g a with ⟨hu,_⟩|⟨hu,_⟩ <;> rw [hu,he]
      · exact ht.elim Or.inl (fun h' => Or.inr (Or.inl ⟨Join.refl ..,h'⟩))
      · exact ht.elim (fun h' => Or.inr (Or.inr ⟨Join.refl ..,h'⟩)) Or.inl
    · have h' := (oneStep g (a:=a) ha).join
      rcases hq with hq|⟨hx,hy⟩|⟨hx,hy⟩
      · exact .inl (h'.trans hq)
      · exact .inr (.inl ⟨h'.trans hx,hy⟩)
      · exact .inr (.inr ⟨h'.trans hx,hy⟩)

theorem Thin.addEdge (h : Thin g S) (he : ¬ Join g S (g e).1 (g e).2) :
    Thin g (insert e S) := by
  intro f hf hj
  rcases hf with rfl | hf
  · exact he (hj.mono (by intro a ha; exact ha.1.resolve_left ha.2))
  · have h' : Join g (insert e (S \ {f})) (g f).1 (g f).2 := hj.mono (by
      intro a ha
      exact ha.1.imp_right (fun h => ⟨h,ha.2⟩))
    have hi : S \ {f} ⊆ S := Set.sdiff_subset
    rcases h'.afterInsert with h'|⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact h f hf h'
    · exact he (((h₁.mono hi).symm.trans (edgeJoin g hf)).trans (h₂.mono hi).symm)
    · exact he (((h₂.mono hi).trans (edgeJoin g hf).symm).trans (h₁.mono hi))

/-- Exchange a cut edge across a separating cut. Deleting a non-bridge decreases the excess bound by one. No finiteness of the vertex set is needed. -/
theorem Budget.cut (hw : Budget g S w) (he : e ∈ S)
    (hc : Join g (S \ {e}) (g e).1 (g e).2) :
    0 < w ∧ Budget g (S \ {e}) (w-1) := by
  obtain ⟨C,hc',ht⟩ := hw
  by_cases h : e ∈ C
  · refine ⟨(Finset.card_pos.mpr ⟨e,h⟩).trans_le hc',C.erase e,?_,ht.mono ?_⟩
    · rw [Finset.card_erase_of_mem h];omega
    · intro a ha
      exact ⟨ha.1.1,fun ha' => ha.2 (Finset.mem_erase.mpr ⟨ha.1.2,ha'⟩)⟩
  · let T := (S \ (C : Set E)) \ {e}
    have hT : ¬Join g T (g e).1 (g e).2 := ht e ⟨he,h⟩
    obtain ⟨f,hf,hf'⟩ : ∃ f ∈ S \ {e}, ¬Join g T (g f).1 (g f).2 := by
      by_contra! hn
      exact hT (hc.lift hn)
    have hm : f ∈ C := by
      by_contra hn
      exact hf' (edgeJoin g (S := T) ⟨⟨hf.1,hn⟩,hf.2⟩)
    have ht' : Thin g T := ht.mono Set.sdiff_subset
    refine ⟨(Finset.card_pos.mpr ⟨f,hm⟩).trans_le hc',C.erase f,?_,(ht'.addEdge hf').mono ?_⟩
    · rw [Finset.card_erase_of_mem hm];omega
    · intro a ha
      by_cases heq : a = f
      · exact .inl heq
      · exact .inr ⟨⟨ha.1.1,fun ha' => ha.2 (Finset.mem_erase.mpr ⟨heq,ha'⟩)⟩,ha.1.2⟩

def Bridges (g : E → V × V) (S H : Set E) :=
  ∀ e ∈ S, e ∉ H → ¬ Join g (S \ {e}) (g e).1 (g e).2

/-- Keep deleting non-bridges outside a prescribed core. The cut has at most w edges and the remaining graph has the reduced excess bound. -/
theorem Budget.trim (hw : Budget g S w) (H : Set E) :
    ∃ C : Finset E, C.card ≤ w ∧ (∀ e ∈ C, e ∈ S ∧ e ∉ H) ∧
      Budget g (S \ (C : Set E)) (w-C.card) ∧ Bridges g (S \ (C : Set E)) H := by
  induction w using Nat.strong_induction_on generalizing S with
  | ind w ih =>
    by_cases h : Bridges g S H
    · exact ⟨∅, by simp, by simp, by simpa using hw, by simpa using h⟩
    unfold Bridges at h
    push Not at h
    obtain ⟨e,he,hne,hpath⟩ := h
    obtain ⟨hw',hr⟩ := hw.cut he hpath
    obtain ⟨C,hc,hsub,hb,ht⟩ := ih (w-1) (by omega) hr
    have hx : e ∉ C := fun ha => (hsub e ha).1.2 rfl
    have hs : S \ (↑(insert e C) : Set E) = (S \ {e}) \ (C : Set E) := by
      ext a; simp only [Set.mem_sdiff,Finset.mem_coe,Finset.mem_insert,Set.mem_singleton_iff]
      tauto
    refine ⟨insert e C,?_,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hx];omega
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl|hf
      · exact ⟨he,hne⟩
      · exact ⟨(hsub f hf).1.1,(hsub f hf).2⟩
    · rw [hs,Finset.card_insert_of_notMem hx,show w-(C.card+1)=w-1-C.card by omega]
      exact hb
    · exact hs.symm ▸ ht

def Straight (g : E → V × V) (p : List (E × Bool)) :=
  ∀ l r a b, p = l ++ a :: b :: r → src g a ≠ dst g b

theorem Straight.left (h : Straight g (p++q)) : Straight g p := by
  intro l r a b he
  apply h l (r++q) a b
  rw [he,List.append_assoc]
  rfl

theorem Straight.right (h : Straight g (p++q)) : Straight g q := by
  intro l r a b he
  apply h (p++l) r a b
  rw [he,List.append_assoc]

theorem Straight.tail (h : Straight g (a::p)) : Straight g p :=
  Straight.right (p:=[a]) h

theorem Straight.first (h : Straight g (a::b::p)) : src g a ≠ dst g b :=
  h [] p a b rfl

theorem Straight.distinct (h : Straight g (a::b::p)) (hp : On g S x y (a::b::p)) :
    a.1 ≠ b.1 := by
  have hab := (on_cons.mp (on_cons.mp hp).2.2).1
  have hne := h.first
  rcases ends_unordered g a with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    rcases ends_unordered g b with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;> grind

theorem on_all : On g Set.univ x y p ↔ auditRoute g x y p := by simp [On,Uses]
theorem asStraight : auditNonBacktracking g x y p ↔ On g Set.univ x y p ∧ Straight g p := by
  rw [on_all]
  rfl

def IsBridge (g : E → V × V) (S : Set E) (e : E) :=
  ¬ Join g (S \ {e}) (g e).1 (g e).2

theorem IsBridge.separates (h : IsBridge g S a.1) :
    ¬ Join g (S \ {a.1}) (src g a) (dst g a) := by
  intro he
  rcases ends_unordered g a with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] at he
  · exact h he
  · exact h he.symm

theorem bridgeReturn (ha : IsBridge g S a.1) (hp : On g S (dst g a) y p)
    (hj : Join g (S \ {a.1}) (src g a) y) :
    ∃ u b v, p = u ++ b :: v ∧ dst g b = src g a ∧
      On g (S \ {a.1}) (dst g a) (dst g a) u := by
  have hh : ¬Uses (S \ {a.1}) p := by
    intro h
    have hq : On g (S \ {a.1}) (dst g a) y p := ⟨hp.1,h⟩
    exact ha.separates (hj.trans hq.join.symm)
  obtain ⟨u,b,v,rfl,hu,hb⟩ := firstOutside _ hh
  obtain ⟨ht,he,_⟩ := hp.splitEdge
  have heq : b.1 = a.1 := by
    by_contra hn
    exact hb ⟨he,hn⟩
  have hne : src g b ≠ src g a := by
    intro hx
    have h₀ : On g (S \ {a.1}) (dst g a) (src g b) u := ⟨ht.1,hu⟩
    exact ha.separates (hx ▸ h₀.join.symm)
  have hd : dst g b = src g a ∧ src g b = dst g a := by
    rcases ends_unordered g a with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
      rcases ends_unordered g b with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;> grind
  rw [hd.2] at ht
  exact ⟨u,b,v,rfl,hd.1,ht.1,hu⟩

theorem noBridgeCircuit (hp : On g S x x p) (hs : Straight g p)
    (hb : ∀ a ∈ p, IsBridge g S a.1) : p = [] := by
  induction hn : p.length using Nat.strong_induction_on generalizing p x with
  | ind n ih =>
    cases p with
    | nil => rfl
    | cons a p =>
      obtain ⟨rfl,_,hp'⟩ := on_cons.mp hp
      obtain ⟨u,b,v,rfl,hd,hq⟩ := bridgeReturn (hb a (by simp)) hp' (Join.refl ..)
      have he := ih u.length (by simp at hn;omega) (hq.mono Set.sdiff_subset) hs.tail.left
        (fun c hc => hb c (by simp [hc])) rfl
      subst u
      exact (hs.first hd.symm).elim

def core (g : E → V × V) (H : Set E) (x : V) : Set E :=
  {e ∈ H | Join g H x (g e).1}

theorem coreJoin (h : Join g H x y) : Join g (core g H x) x y := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p,hp.1,?_⟩
  intro a ha
  obtain ⟨l,r,rfl⟩ := List.append_of_mem ha
  obtain ⟨hl,he,_⟩ := hp.splitEdge
  refine ⟨he,?_⟩
  rcases ends_unordered g a with ⟨h₁,_⟩|⟨h₁,_⟩ <;> rw [h₁] at hl
  · exact hl.join
  · exact hl.join.trans (edgeJoin g he).symm

/-- An excursion leaving the core through bridges would have to return along a bridge. The intervening non-backtracking circuit of bridges is impossible. -/
theorem staysInside (hb : Bridges g S (core g H x)) (hsub : core g H x ⊆ S)
    (hj : Join g H x y) (hp : On g S x y p) (hs : Straight g p) : Uses H p := by
  by_contra h
  obtain ⟨u,a,v,rfl,hu,hout⟩ := firstOutside H h
  obtain ⟨hl,he,hr⟩ := hp.splitEdge
  have hmove := coreJoin (show Join g H x (src g a) from ⟨u,hl.1,hu⟩)
  have hno : a.1 ∉ core g H x := fun hm => hout hm.1
  have ha : IsBridge g S a.1 := hb _ he hno
  have hsafe : core g H x ⊆ S \ {a.1} := by
    intro f hf
    exact ⟨hsub hf,fun h' => hno ((show f = a.1 from h') ▸ hf)⟩
  have hwalk := (hmove.symm.trans (coreJoin hj)).mono hsafe
  obtain ⟨r,b,q,rfl,hd,hq⟩ := bridgeReturn ha hr hwalk
  have hu' : ∀ c ∈ r, IsBridge g S c.1 := by
    intro c hc
    obtain ⟨s,t,rfl⟩ := List.append_of_mem hc
    obtain ⟨hl',hc',_⟩ := hq.splitEdge
    apply hb _ hc'.1
    intro hcin
    have h0 := (coreJoin hcin.2).mono hsafe
    have h1 : Join g (S \ {a.1}) x (src g c) := by
      rcases ends_unordered g c with ⟨h₁,_⟩|⟨h₁,_⟩ <;> rw [h₁]
      · exact h0
      · exact h0.trans (edgeJoin g hc')
    exact ha.separates (((hmove.mono hsafe).symm.trans h1).trans hl'.join.symm)
  have hrs : Straight g (a::(r++b::q)) := hs.right
  have hr0 := noBridgeCircuit (hq.mono Set.sdiff_subset) hrs.tail.left hu'
  subst r
  exact hrs.first hd.symm

noncomputable def dist (g : E → V × V) (S : Set E) (x y : V) : ℕ :=
  sInf {m : ℕ | ∃ p, On g S x y p ∧ p.length = m}

theorem On.lower (hp : On g S x y p) : dist g S x y ≤ p.length :=
  Nat.sInf_le (show p.length ∈ {m : ℕ | ∃ p, On g S x y p ∧ p.length = m}
    from ⟨p,hp,rfl⟩)

theorem Join.shortest (h : Join g S x y) :
    ∃ p, On g S x y p ∧ p.length = dist g S x y := by
  obtain ⟨p,hp⟩ := h
  exact Nat.sInf_mem (show {m : ℕ | ∃ p, On g S x y p ∧ p.length = m}.Nonempty
    from ⟨p.length,p,hp,rfl⟩)

theorem On.bound (hp : On g S x y p) (hy : Join g S y z) :
    dist g S x z ≤ p.length + dist g S y z := by
  obtain ⟨q,hq,he⟩ := hy.shortest
  simpa only [List.length_append,he] using (hp.append hq).lower

theorem Join.eq_of_zero (h : Join g S x y) (he : dist g S x y = 0) : x = y := by
  obtain ⟨p,hp,hp'⟩ := h.shortest
  have := List.eq_nil_of_length_eq_zero (hp'.trans he)
  subst p
  exact on_nil.mp hp

theorem selfDist (g : E → V × V) (S : Set E) (x : V) : dist g S x x = 0 :=
  Nat.eq_zero_of_le_zero (show On g S x x [] from on_nil.mpr rfl).lower

def Desc (g : E → V × V) (S : Set E) (z : V) (a : E × Bool) : Prop :=
  dist g S (src g a) z = dist g S (dst g a) z + 1

def Asc (g : E → V × V) (S : Set E) (z : V) (a : E × Bool) : Prop :=
  dist g S (dst g a) z = dist g S (src g a) z + 1

theorem stepBounds (he : a.1 ∈ S) (hr : Join g S (dst g a) z) :
    dist g S (src g a) z ≤ dist g S (dst g a) z + 1 ∧
    dist g S (dst g a) z ≤ dist g S (src g a) z + 1 := by
  have hp := oneStep g he
  have hq := hp.bound hr
  have hq' := hp.rev.bound (hp.join.trans hr)
  simp only [List.length_cons,List.length_nil,List.length_map,List.length_reverse] at hq hq'
  omega

def ParentDart (g : E → V × V) (S : Set E) (z x : V) (a : E × Bool) :=
  src g a = x ∧ a.1 ∈ S ∧ Desc g S z a ∧ Join g S (dst g a) z

theorem Join.parent (hx : Join g S x z) (hn : x ≠ z) :
    ∃ a, ParentDart g S z x a := by
  obtain ⟨p,hp,hk⟩ := hx.shortest
  cases p with
  | nil => exact (hn (on_nil.mp hp)).elim
  | cons a p =>
    obtain ⟨rfl,he,hq⟩ := on_cons.mp hp
    refine ⟨a,rfl,he,?_,hq.join⟩
    have hs := (stepBounds (a:=a) he hq.join).1
    have ht := hq.lower
    unfold Desc
    rw [List.length_cons] at hk
    omega

def Selected (g : E → V × V) (S : Set E) (z : V) : Set E :=
  {e | ∃ x : V, ∃ h : Join g S x z, ∃ hn : x ≠ z, (h.parent hn).choose.1 = e}

theorem selectedSub : Selected g S z ⊆ S := by
  rintro _ ⟨x,h,hn,rfl⟩
  exact (h.parent hn).choose_spec.2.1

theorem toRoot {x : V} (hx : Join g S x z) : Join g (Selected g S z) x z := by
  by_cases hn : x = z
  · subst x;exact Join.refl ..
  let a := (hx.parent hn).choose
  have ha : ParentDart g S z x a := (hx.parent hn).choose_spec
  have hlt : dist g S (dst g a) z < dist g S x z := by
    have hd := ha.2.2.1
    unfold Desc at hd
    rw [ha.1] at hd
    omega
  have hnext := toRoot ha.2.2.2
  have hm : a.1 ∈ Selected g S z := ⟨x,hx,hn,rfl⟩
  have hs := (oneStep g hm).join
  rw [ha.1] at hs
  exact hs.trans hnext
termination_by dist g S x z
decreasing_by exact hlt

/-- Compress the graph by distance layers as in Appendix A. Keep one descending edge at each reachable vertex. At most w remaining edge identities are needed to recover the route. -/
theorem forkCut (hw : Budget g S w) (z : V) :
    ∃ C : Finset E, C.card ≤ w ∧ ∀ a : E × Bool, a.1 ∈ S →
        Join g S (dst g a) z → a.1 ∉ C → a.1 ∈ Selected g S z := by
  obtain ⟨C,hc,hsub,_,hb⟩ := hw.trim (Selected g S z)
  refine ⟨C,hc,?_⟩
  intro a he hz hn
  by_contra h
  have hp : IsBridge g (S \ (C : Set E)) a.1 := hb a.1 ⟨he,hn⟩ h
  have hleft := toRoot ((oneStep g he).join.trans hz)
  have hright := toRoot hz
  apply hp.separates
  refine (hleft.trans hright.symm).mono ?_
  intro f hf
  exact ⟨⟨selectedSub hf,fun hfc => (hsub _ hfc).2 hf⟩,
    fun heq => h ((show f = a.1 from heq) ▸ hf)⟩

@[simp] theorem flip_flip (a : E × Bool) : flipD (flipD a) = a := by
  cases a; simp [flipD]

theorem dirs (he : a.1 = b.1) : a = b ∨ a = flipD b := by
  rcases a with ⟨f,_|_⟩ <;> rcases b with ⟨e,_|_⟩ <;> simp_all [flipD]

theorem orientSel (ha : a.1 ∈ Selected g S z) : Desc g S z a ∨ Asc g S z a := by
  obtain ⟨x,hx,hn,he⟩ := ha
  have hd := (hx.parent hn).choose_spec.2.2.1
  rcases dirs he.symm with h|h
  · exact Or.inl (h.symm ▸ hd)
  · rw [h]
    exact Or.inr (by simpa only [Asc,Desc,src_flip,dst_flip] using hd)

theorem canonSel (ha : a.1 ∈ Selected g S z) (hd : Desc g S z a) :
    ∃ h : Join g S (src g a) z, ∃ hn : src g a ≠ z, a = (h.parent hn).choose := by
  obtain ⟨x,hx,hn,he⟩ := ha
  have hb := (hx.parent hn).choose_spec
  rcases dirs he.symm with h|h
  · have hh : src g a = x := by rw [h];exact hb.1
    subst x
    exact ⟨hx,hn,h⟩
  · have hl := hb.2.2.1
    rw [h] at hd
    simp only [Desc,src_flip,dst_flip] at hd hl
    omega

theorem descUnique (ha : a.1 ∈ Selected g S z) (hb : b.1 ∈ Selected g S z)
    (h₁ : Desc g S z a) (h₂ : Desc g S z b) (he : src g a = src g b) : a = b := by
  obtain ⟨h,hn,ha'⟩ := canonSel ha h₁
  obtain ⟨k,kn,hb'⟩ := canonSel hb h₂
  have hv : ∀ (x y : V) (h : Join g S x z) (k : Join g S y z) (hx : x ≠ z) (hy : y ≠ z),
      x = y → (h.parent hx).choose = (k.parent hy).choose := by
    rintro x y h k hx hy rfl
    rfl
  exact ha'.trans ((hv _ _ h k hn kn he).trans hb'.symm)

def AllD (g : E → V × V) (S : Set E) (z : V) (p : List (E × Bool)) :=
  ∀ a ∈ p, Desc g S z a

def AllU (g : E → V × V) (S : Set E) (z : V) (p : List (E × Bool)) :=
  ∀ a ∈ p, Asc g S z a

theorem climbs (hp : On g (Selected g S z) x y (a::p))
    (hs : Straight g (a::p)) (ha : Asc g S z a) : AllU g S z (a::p) := by
  induction p generalizing x a with
  | nil => simp [AllU,ha]
  | cons b p ih =>
    obtain ⟨rfl,he,ht⟩ := on_cons.mp hp
    obtain ⟨hx,hb,_⟩ := on_cons.mp ht
    have h₁ : Desc g S z (flipD a) := by simpa only [Asc,Desc,src_flip,dst_flip] using ha
    have h₂ : Asc g S z b := (orientSel (a:=b) hb).resolve_left (by
      intro h
      have h' := descUnique (show (flipD a).1 ∈ Selected g S z from he) hb
        h₁ h (by rw [src_flip,hx])
      exact hs.first (by rw [←h',dst_flip]))
    have hr := ih ht hs.tail h₂
    exact fun c hc => (List.mem_cons.mp hc).elim (fun h => h.symm ▸ ha) (hr c)

theorem splitClimb (hp : On g (Selected g S z) x y p) (hs : Straight g p) :
    ∃ l r, p = l ++ r ∧ AllD g S z l ∧ AllU g S z r := by
  induction p generalizing x with
  | nil => exact ⟨[],[],rfl,by simp [AllD],by simp [AllU]⟩
  | cons a p ih =>
    obtain ⟨_,he,hr⟩ := on_cons.mp hp
    rcases orientSel (a:=a) he with h|h
    · obtain ⟨l,r,hp',hl,hu⟩ := ih hr hs.tail
      exact ⟨a::l,r,by rw [hp'];rfl,
        fun b hb => (List.mem_cons.mp hb).elim (fun ht => ht.symm ▸ h) (hl b),hu⟩
    · exact ⟨[],a::p,rfl,by simp [AllD],climbs hp hs h⟩

theorem downLength (hp : On g (Selected g S z) x y p) (hd : AllD g S z p) :
    dist g S x z = dist g S y z + p.length := by
  induction p generalizing x with
  | nil => rw [on_nil] at hp;subst x;simp
  | cons a p ih =>
    obtain ⟨rfl,_,ht⟩ := on_cons.mp hp
    have hn := ih ht (fun b hb => hd b (List.mem_cons_of_mem a hb))
    have h := hd a (by simp)
    unfold Desc at h
    rw [List.length_cons];omega

theorem reverseUp (hu : AllU g S z p) : AllD g S z (p.reverse.map flipD) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  simpa only [Asc,Desc,src_flip,dst_flip] using hu b (List.mem_reverse.mp hb)

theorem downEqual (hp : On g (Selected g S z) x y p)
    (hq : On g (Selected g S z) x u q)
    (ha : AllD g S z p) (hb : AllD g S z q) (he : p.length = q.length) : p = q := by
  induction p generalizing q x with
  | nil => exact (List.eq_nil_of_length_eq_zero he.symm).symm
  | cons a p ih =>
    cases q with
    | nil => simp at he
    | cons b q =>
      obtain ⟨rfl,he₁,ht⟩ := on_cons.mp hp
      obtain ⟨h,he₂,ht'⟩ := on_cons.mp hq
      have h' := descUnique he₁ he₂ (ha a (by simp)) (hb b (by simp)) h
      subst b
      rw [ih ht ht' (fun c hc => ha c (by simp [hc])) (fun c hc => hb c (by simp [hc]))
        (by simpa using he)]

/-- Between marked edges the route first descends and then ascends. The two heights and the length determine the turn. -/
theorem treeProfile (hp : On g (Selected g S z) x y p) (hs : Straight g p) :
    ∃ l r, p = l ++ r ∧ AllD g S z l ∧ AllU g S z r ∧
      dist g S y z + 2*l.length = dist g S x z + p.length := by
  obtain ⟨l,r,rfl,hd,hu⟩ := splitClimb hp hs
  obtain ⟨_,hl,hr⟩ := hp.split
  have h₁ := downLength hl hd
  have h₂ := downLength hr.rev (reverseUp hu)
  simp only [List.length_map,List.length_reverse] at h₂
  exact ⟨l,r,rfl,hd,hu,by rw [List.length_append];omega⟩

theorem uniqueTree (hp : On g (Selected g S z) x y p)
    (hq : On g (Selected g S z) x y q) (hs : Straight g p)
    (ht : Straight g q) (he : p.length = q.length) : p = q := by
  obtain ⟨l,r,rfl,hl,hr,hlr⟩ := treeProfile hp hs
  obtain ⟨u,v,rfl,hu,hv,huv⟩ := treeProfile hq ht
  obtain ⟨_,hlp,hrp⟩ := hp.split
  obtain ⟨_,huq,hvq⟩ := hq.split
  simp only [List.length_append] at he hlr huv
  have h₁ := downEqual hlp huq hl hu (by omega)
  have h₂ := downEqual hrp.rev hvq.rev (reverseUp hr) (reverseUp hv)
    (by simp only [List.length_map,List.length_reverse]; omega)
  have h₃ := congrArg (fun t : List (E × Bool) => (t.map flipD).reverse) h₂
  simp [List.map_map,Function.comp_def] at h₃
  rw [h₁,h₃]

/-- A crossing of e is marked by the number of steps remaining, including
    this step. At equal levels the next place is free for the orientation. -/
def Flat (g : E → V × V) (S : Set E) (z : V) (e : E) :=
  dist g S (g e).1 z = dist g S (g e).2 z

noncomputable def topLevel (g : E → V × V) (S : Set E) (z : V) (e : E) :=
  max (dist g S (g e).1 z) (dist g S (g e).2 z)

def Mark (g : E → V × V) (S : Set E) (z : V)
    (p : List (E × Bool)) (e : E) (t : ℕ) :=
  ∃ l a r, p = l ++ a::r ∧ a.1 = e ∧
    (t = r.length+1 ∨ Flat g S z e ∧ a.2 = true ∧ t = r.length)

theorem Mark.le (h : Mark g S z p e t) : t ≤ p.length := by
  obtain ⟨l,a,r,rfl,_,h⟩ := h
  rw [List.length_append,List.length_cons]
  omega

theorem Mark.top (h : Mark g S z p e p.length) : ∃ a r, p = a :: r ∧ a.1 = e := by
  obtain ⟨l,a,r,rfl,he,h⟩ := h
  rw [List.length_append,List.length_cons] at h
  have he' : l = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst l
  exact ⟨a,r,rfl,he⟩

theorem markCons :
    Mark g S z (a::p) e t ↔
      (a.1 = e ∧ (t = p.length+1 ∨ Flat g S z e ∧ a.2 = true ∧ t = p.length)) ∨
        Mark g S z p e t := by
  constructor
  · rintro ⟨l,b,r,hh,he,h⟩
    cases l with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at hh
      obtain ⟨rfl,rfl⟩ := hh
      exact .inl ⟨he,h⟩
    | cons x l =>
      simp only [List.cons_append,List.cons.injEq] at hh
      exact .inr ⟨l,b,r,hh.2,he,h⟩
  · rintro (⟨he,h⟩|⟨l,b,r,hr,he,h⟩)
    · exact ⟨[],a,p,rfl,he,h⟩
    · exact ⟨a::l,b,r,by rw [hr];rfl,he,h⟩

theorem markSkip (hp : Uses ((C : Set E)ᶜ) p) (he : e ∈ C) :
    Mark g S z (p ++ q) e t ↔ Mark g S z q e t := by
  induction p with
  | nil => simp
  | cons a p ih =>
    obtain ⟨ha,hp⟩ := uses_cons.mp hp
    have hne : a.1 ≠ e := by rintro rfl; exact ha he
    rw [List.cons_append,markCons]
    simp only [hne,false_and,false_or,ih hp]

/-- With fewer than k extra steps, the mark of each edge lies among k consecutive possible positions above its fixed level. -/
theorem Mark.range (hp : On g S x z p) (hs : p.length < dist g S x z + k)
    (hm : Mark g S z p e t) :
    topLevel g S z e ≤ t ∧ t < topLevel g S z e + k := by
  obtain ⟨l,a,r,rfl,rfl,hm⟩ := hm
  obtain ⟨hl,he,hr⟩ := hp.splitEdge
  have h₁ := hl.bound ((oneStep g (a:=a) he).join.trans hr.join)
  have h₂ := hr.lower
  have h₃ := (stepBounds (a:=a) he hr.join).1
  rw [List.length_append,List.length_cons] at hs
  unfold Flat at hm
  unfold topLevel
  rcases ends_unordered g a with ⟨hu,hv⟩|⟨hu,hv⟩ <;>
    rw [hu] at h₁ <;> rw [hv] at h₂ <;> rw [hu,hv] at h₃ <;> omega

noncomputable def record (g : E → V × V) (S : Set E) (z : V) (C : Finset E)
    (k : ℕ) (p : List (E × Bool)) (e : C) (i : Fin k) : Bool :=
  decide (Mark g S z p e.val (topLevel g S z e.val + i.val))

def SameMarks (g : E → V × V) (S : Set E) (z : V) (C : Finset E)
    (p q : List (E × Bool)) :=
  ∀ e ∈ C, ∀ t, Mark g S z p e t ↔ Mark g S z q e t

theorem recordEq (hp : On g S x z p) (hq : On g S x z q)
    (hs : p.length < dist g S x z + k) (ht : q.length < dist g S x z + k)
    (he : record g S z C k p = record g S z C k q) : SameMarks g S z C p q := by
  intro e he' t
  by_cases h : topLevel g S z e ≤ t ∧ t < topLevel g S z e + k
  · let i : Fin k := ⟨t-topLevel g S z e,by omega⟩
    have hi : topLevel g S z e + i.val = t := Nat.add_sub_of_le h.1
    have m := congrFun (congrFun he ⟨e,he'⟩) i
    simpa only [record,hi,decide_eq_decide] using m
  · exact ⟨fun h' => (h (h'.range hp hs)).elim,fun h' => (h (h'.range hq ht)).elim⟩

theorem Straight.noTop (hs : Straight g (a::p)) (hp : On g S x y (a::p)) :
    ¬ Mark g S z p a.1 p.length := by
  intro h
  obtain ⟨b,r,rfl,he⟩ := h.top
  exact hs.distinct hp he.symm

theorem SameMarks.symm (h : SameMarks g S z C p q) : SameMarks g S z C q p :=
  fun _ he _ => (h _ he _).symm

theorem SameMarks.drop (hp : Uses ((C : Set E)ᶜ) p) (hq : Uses ((C : Set E)ᶜ) q)
    {r' : List (E × Bool)} (hm : SameMarks g S z C (p++r) (q++r')) :
    SameMarks g S z C r r' := by
  intro e he t
  simpa only [markSkip hp he,markSkip hq he] using hm _ he t

theorem SameMarks.head (hm : SameMarks g S z C (a::p) (b::q))
    (ha : a.1 ∈ C) (hb : b.1 ∈ C) : p.length = q.length ∧ a.1 = b.1 := by
  have h₁ := (hm _ ha (p.length+1)).mp (markCons.mpr (.inl ⟨rfl,.inl rfl⟩))
  have h₂ := (hm _ hb (q.length+1)).mpr (markCons.mpr (.inl ⟨rfl,.inl rfl⟩))
  have hh := h₁.le
  have hh' := h₂.le
  simp only [List.length_cons] at hh hh'
  have he : p.length = q.length := by omega
  rw [he,← List.length_cons (a := b)] at h₁
  obtain ⟨c,r,h,hc⟩ := h₁.top
  exact ⟨he,by rw [(List.cons.inj h).1];exact hc.symm⟩

theorem SameMarks.tail (hm : SameMarks g S z C (a::p) (a::q))
    (hp : On g S x z (a::p)) (hq : On g S x z (a::q))
    (hs : Straight g (a::p)) (ht : Straight g (a::q)) (hl : p.length = q.length) :
    SameMarks g S z C p q := by
  intro e he t
  have h := hm e he t
  rw [markCons,markCons] at h
  by_cases he' : a.1 = e
  · subst e
    have hn := hs.noTop (z:=z) hp
    have hn' := ht.noTop (z:=z) hq
    by_cases htop : t = p.length
    · rw [htop]
      rw [←hl] at hn'
      exact iff_of_false hn hn'
    have hq' : t ≠ q.length := hl ▸ htop
    constructor
    · intro h'
      rcases h.mp (.inr h') with ⟨_,h₀|⟨_,_,h₀⟩⟩|h''
      · have := h'.le;omega
      · exact (hq' h₀).elim
      · exact h''
    · intro h'
      rcases h.mpr (.inr h') with ⟨_,h₀|⟨_,_,h₀⟩⟩|h''
      · have := h'.le;omega
      · exact (htop h₀).elim
      · exact h''
  · simpa only [he',false_and,false_or] using h

/-- For distinct levels parity fixes the orientation. At equal levels the second bit is available since a non-backtracking walk cannot use that edge again immediately. -/
theorem SameMarks.orient (hm : SameMarks g S z C (a::p) (b::q))
    (ha : a.1 ∈ C) (hb : b.1 ∈ C)
    (hp : On g S (src g a) z (a::p)) (hq : On g S (src g b) z (b::q))
    (hs : Straight g (a::p)) (ht : Straight g (b::q))
    {m r : ℕ} (hl : dist g S (src g a) z + 2*m = dist g S (src g b) z + 2*r) :
    a = b := by
  obtain ⟨hlen,he⟩ := hm.head ha hb
  rcases dirs he with heq|heq
  · exact heq
  have hrev : b = flipD a := by rw [heq,flip_flip]
  have had := stepBounds (a:=a) (on_cons.mp hp).2.1 (on_cons.mp hp).2.2.join
  rw [hrev,src_flip] at hl
  have hd : dist g S (src g a) z = dist g S (dst g a) z := by omega
  have hf : Flat g S z a.1 := by
    unfold Flat
    rcases ends_unordered g a with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] at hd
    · exact hd
    · exact hd.symm
  have hh := hm _ ha p.length
  have hn := hs.noTop (z:=z) hp
  have hn' := ht.noTop (z:=z) hq
  rw [←hlen,←he] at hn'
  rw [markCons,markCons,←hlen,←he] at hh
  have he' : a.2 = true ↔ b.2 = true := by simpa [hn,hn',hf,he.symm] using hh
  rw [hrev] at he'
  cases ha' : a.2 <;> simp [flipD,ha'] at he'

def Covers (g : E → V × V) (S : Set E) (z : V) (C : Finset E) :=
  ∀ a : E × Bool, a.1 ∈ S → Join g S (dst g a) z → a.1 ∉ C → a.1 ∈ Selected g S z

theorem Covers.unmarked (h : Covers g S z C) (hp : On g S x y p)
    (hr : Join g S y z) (hu : Uses ((C : Set E)ᶜ) p) : On g (Selected g S z) x y p := by
  refine ⟨hp.1,?_⟩
  intro a ha
  obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
  exact h a (hp.2 _ ha) (hp.splitEdge.2.2.join.trans hr) (hu _ ha)

theorem Uses.noMarks (hp : Uses ((C : Set E)ᶜ) p) (hm : SameMarks g S z C p q) :
    Uses ((C : Set E)ᶜ) q := by
  intro a ha
  obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
  intro hac
  have hh := (hm a.1 hac (v.length+1)).mpr ⟨u,a,v,rfl,rfl,.inl rfl⟩
  obtain ⟨l,b,r,rfl,hb,_⟩ := hh
  exact hp b (by simp) (hb.symm ▸ hac)

/-- Recover the first marked edge and the unique tree segment preceding it. Repeat on the remaining suffix. -/
theorem recover (hc : Covers g S z C) (hp : On g S x z p) (hs : Straight g p)
    (hq : On g S x z q) (ht : Straight g q)
    (he : p.length = q.length) (hm : SameMarks g S z C p q) :
    p = q := by
  induction hn : p.length using Nat.strong_induction_on generalizing p q x with
  | ind n ih =>
    by_cases hu : Uses ((C : Set E)ᶜ) p
    · have hv := hu.noMarks hm
      exact uniqueTree (hc.unmarked hp (Join.refl ..) hu)
        (hc.unmarked hq (Join.refl ..) hv) hs ht he
    have hv : ¬Uses ((C : Set E)ᶜ) q := fun h => hu (h.noMarks hm.symm)
    obtain ⟨l,a,r,rfl,hl,ha⟩ := firstOutside _ hu
    obtain ⟨u,b,v,rfl,hu',hb⟩ := firstOutside _ hv
    have ha' : a.1 ∈ C := by simpa using ha
    have hb' : b.1 ∈ C := by simpa using hb
    have hm' := SameMarks.drop hl hu' hm
    have hlen := (hm'.head ha' hb').1
    simp only [List.length_append,List.length_cons] at he
    have haon := hp.splitEdge
    have hbon := hq.splitEdge
    have htail : On g S (src g a) z (a::r) := on_cons.mpr ⟨rfl,haon.2⟩
    have htail' : On g S (src g b) z (b::v) := on_cons.mpr ⟨rfl,hbon.2⟩
    have h₁ := hc.unmarked haon.1 htail.join hl
    have h₂ := hc.unmarked hbon.1 htail'.join hu'
    obtain ⟨m,_,_,_,_,hm₁⟩ := treeProfile h₁ hs.left
    obtain ⟨n,_,_,_,_,hm₂⟩ := treeProfile h₂ ht.left
    have hab := hm'.orient ha' hb' htail htail' hs.right ht.right
      (m:=m.length) (r:=n.length) (by omega)
    subst b
    have hfront := uniqueTree h₁ h₂ hs.left ht.left (by omega)
    have hrem := hm'.tail htail htail' hs.right ht.right hlen
    have hback := ih r.length (by simp at hn;omega) haon.2.2 hs.right.tail hbon.2.2 ht.right.tail hlen hrem rfl
    rw [hfront,hback]

abbrev Paths (g : E → V × V) (S : Set E) (x y : V) (n : ℕ) :=
  {p : List (E × Bool) // On g S x y p ∧ Straight g p ∧ p.length = n}

/-- There are k bits for each of at most w edges. This gives the first displayed bound without a restriction on the size of w. -/
theorem encodeShort (hw : Budget g S w) (x y : V) (n k : ℕ)
    (hn : n < dist g S x y + k) :
    Nonempty (Paths g S x y n ↪ Fin (2^(w*k))) := by
  obtain ⟨C,hC,hcov⟩ := forkCut hw y
  let f : Paths g S x y n → (C → Fin k → Bool) := fun p => record g S y C k p.val
  have hi : Function.Injective f := by
    rintro ⟨p,hp,hs,hl⟩ ⟨q,hq,ht,hl'⟩ h
    apply Subtype.ext
    exact recover hcov hp hs hq ht (hl.trans hl'.symm)
      (recordEq hp hq (hl ▸ hn) (hl' ▸ hn) h)
  have hsize : Fintype.card (C → Fin k → Bool) ≤ 2^(w*k) := by
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by rw [mul_comm k]; exact Nat.mul_le_mul_right k hC)
  exact ⟨(Function.Embedding.mk f hi).trans
    ((Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hsize))⟩

theorem mainFirst (hw : Budget g Set.univ w) (x y : V) (L k : ℕ) (hk : 1 ≤ k)
    (he : ∃ p, auditRoute g x y p ∧ p.length = L)
    (hl : ∀ p, auditRoute g x y p → L ≤ p.length) :
    auditAtMost (fun p => auditNonBacktracking g x y p ∧ p.length = L + k - 1)
      (2 ^ (w * k)) := by
  obtain ⟨p,hp,_⟩ := he
  obtain ⟨q,hq,hq'⟩ := (on_all.mpr hp).join.shortest
  have hd := hl _ hq.1
  obtain ⟨f⟩ := encodeShort hw x y (L+k-1) k (by omega)
  refine ⟨⟨fun p => f ⟨p.val,(asStraight.mp p.property.1).1,
    (asStraight.mp p.property.1).2,p.property.2⟩,?_⟩⟩
  intro a b h
  have heq := f.injective h
  exact Subtype.ext (congrArg (fun t : Paths g Set.univ x y (L+k-1) => t.val) heq)

/-- The geometric series in the final count, without real division.
    Here m is the number of cut edges outside the chosen component. -/
theorem series (w m k : ℕ) (hm : m ≤ w) :
    m * (∑ i : Fin k, 2^((w-m)*(i.val+1)) * 2^(w*(k-i.val))) ≤
      (2:ℕ)^(w*(k+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let a : ℕ := 2^(w-m)
    let b : ℕ := 2^(w*(k+1))
    let R := ∑ i : Fin k, (2:ℕ)^((w-m)*(i.val+1)) * 2^(w*(k-i.val))
    have ha : (m+1) * a ≤ 2^w := by
      apply (Nat.mul_le_mul_right a (show m+1 ≤ 2^m from Nat.lt_two_pow_self)).trans
      unfold a
      rw [←pow_add,Nat.add_sub_of_le hm]
    have ht : (∑ i : Fin (k+1), (2:ℕ)^((w-m)*(i.val+1)) * 2^(w*(k+1-i.val))) =
        a*b + a*R := by
      rw [Fin.sum_univ_succ]
      congr 1
      · simp only [Fin.val_zero,zero_add,mul_one,Nat.sub_zero,a,b]
      · unfold a R
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Fin.val_succ,Nat.add_sub_add_right,←mul_assoc,←pow_add]
        ring
    rw [ht]
    calc
      _ = m*a*b + a*(m*R) := by ring
      _ ≤ m*a*b + a*b := Nat.add_le_add_left (Nat.mul_le_mul_left a ih) _
      _ = (m+1)*a*b := by ring
      _ ≤ 2^w * b := Nat.mul_le_mul_right _ ha
      _ = _ := by unfold b; rw [←pow_add];congr 1;ring

theorem byClasses {A I : Type} (P : I → A → Prop) (F : I → Type)
    (cover : ∀ a, ∃ i, P i a) (small : ∀ i, Nonempty ({a // P i a} ↪ F i)) :
    Nonempty (A ↪ Σ i : I, F i) := by
  choose t ht using cover
  let h : ∀ i, {a // t a = i} ↪ F i := fun i =>
    (Function.Embedding.mk (fun a : {a // t a = i} =>
      (⟨a.val, Eq.mp (congrArg (fun j => P j a.val) a.property) (ht a.val)⟩ : {a // P i a}))
        (fun _ _ h => Subtype.ext (Subtype.mk.inj h))).trans (small i).some
  have hi : (Σ i : I, {a // t a = i}) ↪ Σ i : I, F i :=
    Function.Embedding.sigmaMap (Function.Embedding.refl I) h
  exact ⟨(Equiv.sigmaFiberEquiv t).symm.toEmbedding.trans hi⟩

abbrev Label (C : Finset E) (k : ℕ) := (C × Bool) × Fin k

abbrev PieceCode (w m k t : ℕ) :=
  Fin (2^((w-m)*(t+1))) × Fin (2^(w*(k-t)))

abbrev Codes (C : Finset E) (w k : ℕ) :=
  (i : Label C k) × PieceCode w C.card k i.2.val

theorem codeSize (C : Finset E) (hw : C.card ≤ w) (k : ℕ) :
    Fintype.card (Codes C w k) ≤ 2^(w*(k+1)+1) := by
  unfold Codes Label PieceCode
  rw [Fintype.card_sigma,Fintype.sum_prod_type]
  simp only [Fintype.card_prod,Fintype.card_fin,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,Fintype.card_bool,smul_eq_mul]
  rw [pow_succ,mul_right_comm]
  exact Nat.mul_le_mul_right 2 (series w C.card k hw)

abbrev Leaving (g : E → V × V) (H : Set E) (x y : V) (l k : ℕ) :=
  {p // auditNonBacktracking g x y p ∧ p.length = l+k ∧ ∃ a ∈ p, a.1 ∉ H}

def ContainsShort (g : E → V × V) (H : Set E) (x y : V) (l : ℕ) :=
  ∀ p, auditRoute g x y p → p.length ≤ l → Uses H p

def without (C : Finset E) := (Set.univ : Set E) \ (C : Set E)

def chosenDart (i : Label C k) : E × Bool := (i.1.1.val,i.1.2)

def ClassOf (C : Finset E) (i : Label C k) (p : Leaving g H x y l k) :=
  ∃ u v, p.val = u ++ chosenDart i :: v ∧ Uses (without C) u ∧
    u.length = dist g (without C) x (src g (chosenDart i)) + i.2.val

theorem ContainsShort.coreBound (h : ContainsShort g H x y l)
    (hp : On g Set.univ x y p) (hl : p.length ≤ l) : Uses (core g H x) p := by
  have hu := h p hp.1 hl
  have hH : On g H x y p := ⟨hp.1,hu⟩
  intro a ha
  obtain ⟨m,r,rfl⟩ := List.append_of_mem ha
  obtain ⟨ht,he,_⟩ := hH.splitEdge
  refine ⟨he,?_⟩
  rcases ends_unordered g a with ⟨h₁,_⟩|⟨h₁,_⟩ <;> rw [h₁] at ht
  · exact ht.join
  · exact ht.join.trans (edgeJoin g he).symm

theorem crossedLength (h : ContainsShort g H x y l)
    (hne : a.1 ∉ core g H x)
    (h₁ : Join g (without C) x (src g a)) (h₂ : Join g Set.univ (dst g a) y) :
    l < dist g (without C) x (src g a) + 1 + dist g Set.univ (dst g a) y := by
  obtain ⟨u,hu,hdu⟩ := h₁.shortest
  obtain ⟨v,hv,hdv⟩ := h₂.shortest
  have hm : On g Set.univ x y (u++a::v) :=
    (hu.mono (Set.subset_univ _)).append (on_cons.mpr ⟨rfl,Set.mem_univ _,hv⟩)
  by_contra! hle
  have hb : (u++a::v).length ≤ l := by
    rw [List.length_append,List.length_cons,hdu,hdv]
    omega
  exact hne (h.coreBound hm hb a (by simp))

/-- Follow the first-exit decomposition with the component of the starting vertex. The first deleted edge certifies departure, and the offset of the initial segment from its minimum length is less than k. -/
theorem coverLeaving (h : ContainsShort g H x y l) (hj : Join g H x y)
    (hc : ∀ e ∈ C, e ∈ (Set.univ : Set E) ∧ e ∉ core g H x)
    (hb : Bridges g (without C) (core g H x))
    (p : Leaving g H x y l k) : ∃ i : Label C k, ClassOf C i p := by
  have hp := (asStraight.mp p.property.1).1
  have hs := (asStraight.mp p.property.1).2
  have hlen := p.property.2.1
  have hv : ¬Uses (without C) p.val := by
    intro hu
    have hsub : core g H x ⊆ without C :=
      fun e he => ⟨Set.mem_univ _,fun he' => (hc _ he').2 he⟩
    have hl := staysInside hb hsub hj (show On g (without C) x y p.val from ⟨hp.1,hu⟩) hs
    obtain ⟨a,ha,hne⟩ := p.property.2.2
    exact hne (hl a ha)
  obtain ⟨u,a,v,hp',hu,ha⟩ := firstOutside _ hv
  have hmem : a.1 ∈ C := by simpa [without] using ha
  rw [hp'] at hp hlen
  obtain ⟨hl,_,hr⟩ := hp.splitEdge
  have hlu : On g (without C) x (src g a) u := ⟨hl.1,hu⟩
  have ht := crossedLength h (hc a.1 hmem).2 hlu.join hr.join
  have hh := hlu.lower
  have hh' := hr.lower
  rw [List.length_append,List.length_cons] at hlen
  let t := u.length - dist g (without C) x (src g a)
  have htk : t < k := by unfold t;omega
  let i : Label C k := ((⟨a.1,hmem⟩,a.2),⟨t,htk⟩)
  refine ⟨i,u,v,hp',hu,?_⟩
  exact (Nat.add_sub_of_le hh).symm

noncomputable def lenLeft (g : E → V × V) (C : Finset E) (x : V) (i : Label C k) :=
  dist g (without C) x (src g (chosenDart i)) + i.2.val

theorem classParts (h : ContainsShort g H x y l)
    (hc : ∀ e ∈ C, e ∈ (Set.univ : Set E) ∧ e ∉ core g H x)
    (i : Label C k) (p : Leaving g H x y l k) (hcl : ClassOf C i p) :
    let L := lenLeft g C x i
    let R := l+k-(L+1)
    R < dist g Set.univ (dst g (chosenDart i)) y + (k-i.2.val) ∧
    ∃ u : Paths g (without C) x (src g (chosenDart i)) L,
    ∃ v : Paths g Set.univ (dst g (chosenDart i)) y R,
      p.val = u.val ++ chosenDart i :: v.val := by
  obtain ⟨u,v,hp,hu,hdu⟩ := hcl
  obtain ⟨hr,hs⟩ := asStraight.mp p.property.1
  have hlen := p.property.2.1
  rw [hp] at hr hs hlen
  rw [List.length_append,List.length_cons] at hlen
  obtain ⟨hl,_,ht⟩ := hr.splitEdge
  have hlu : On g (without C) x (src g (chosenDart i)) u := ⟨hl.1,hu⟩
  have hw := crossedLength h (hc _ i.1.1.property).2 hlu.join ht.join
  dsimp only [lenLeft]
  exact ⟨by omega,⟨u,hlu,hs.left,hdu⟩,⟨v,ht,hs.right.tail,by omega⟩,hp⟩

theorem classSmall (hw : Budget g Set.univ w)
    (h : ContainsShort g H x y l)
    (hc : ∀ e ∈ C, e ∈ (Set.univ : Set E) ∧ e ∉ core g H x)
    (hr : Budget g (without C) (w-C.card)) (i : Label C k) :
    Nonempty ({p : Leaving g H x y l k // ClassOf C i p} ↪
      PieceCode w C.card k i.2.val) := by
  let X := {p : Leaving g H x y l k // ClassOf C i p}
  by_cases hx : Nonempty X
  · let a := chosenDart i
    let L := lenLeft g C x i
    let R := l + k - (L+1)
    have hleft : L < dist g (without C) x (src g a) + (i.2.val+1) := by
      dsimp only [L,lenLeft,a]
      omega
    have hright : R < dist g Set.univ (dst g a) y + (k-i.2.val) :=
      (classParts h hc i hx.some.val hx.some.property).1
    obtain ⟨f⟩ := encodeShort hr _ _ _ _ hleft
    obtain ⟨g'⟩ := encodeShort hw _ _ _ _ hright
    have decompose : ∀ p : X, ∃ u : Paths g (without C) x (src g a) L,
        ∃ v : Paths g Set.univ (dst g a) y R, p.val.val = u.val ++ a :: v.val :=
      fun p => (classParts h hc i p.val p.property).2
    choose u v he using decompose
    refine ⟨⟨fun p : X => (f (u p),g' (v p)),?_⟩⟩
    intro p q hpq
    obtain ⟨hu,hv⟩ := Prod.mk.inj hpq
    have hu' := f.injective hu
    have hv' := g'.injective hv
    apply Subtype.ext
    apply Subtype.ext
    exact (he p).trans (by rw [hu',hv'];exact (he q).symm)
  · exact ⟨⟨fun p : X => (hx ⟨p⟩).elim,fun p => (hx ⟨p⟩).elim⟩⟩

/-- Count the initial segment in the lower-excess graph and the suffix in the full graph, then sum over the two orientations and all offsets. -/
theorem outsideCount (hw : Budget g Set.univ w) (h : ContainsShort g H x y l) (k : ℕ) :
    Nonempty (Leaving g H x y l k ↪ Fin (2^(w*(k+1)+1))) := by
  by_cases hj : Join g H x y
  · obtain ⟨C,hcard,hc,hr,hb⟩ := hw.trim (core g H x)
    have hunion : Nonempty (Leaving g H x y l k ↪ Codes C w k) :=
      byClasses (fun i p => ClassOf C i p)
        (fun i : Label C k => PieceCode w C.card k i.2.val)
        (coverLeaving h hj hc hb) (classSmall hw h hc hr)
    obtain ⟨f⟩ := hunion
    exact ⟨f.trans ((Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (codeSize C hcard k)))⟩
  · by_cases hx : Nonempty (Leaving g H x y l k)
    · have hp := (asStraight.mp hx.some.property.1).1
      obtain ⟨p,hp',hl⟩ := hp.join.shortest
      have hFar : l < dist g Set.univ x y := by
        by_contra! hn
        exact hj ⟨p,hp'.1,h p hp'.1 (hl.trans_le hn)⟩
      have hh : l+k < dist g Set.univ x y + (k+1) := by omega
      obtain ⟨f⟩ := encodeShort hw x y (l+k) (k+1) hh
      have hsize : 2^(w*(k+1)) ≤ 2^(w*(k+1)+1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      let b : Leaving g H x y l k ↪ Paths g Set.univ x y (l+k) :=
        ⟨fun t => ⟨t.val, (asStraight.mp t.property.1).1, (asStraight.mp t.property.1).2,
          t.property.2.1⟩, fun _ _ he => Subtype.ext (Subtype.mk.inj he)⟩
      exact ⟨(b.trans f).trans (Fin.castLEEmb hsize)⟩
    · exact ⟨⟨fun p => (hx ⟨p⟩).elim,fun p => (hx ⟨p⟩).elim⟩⟩

/-- Proposition 4.2. Both estimates for non-backtracking walks. -/
-- [REPAIR] GENERALIZATION: The two bounds hold for every natural excess limit w, including the standing range and the small values left out of the estimate at L6951.
-- [REPAIR] COUNTING: Retain parallel-edge identities and both directions of loops. Distinct directed records can only increase a vertex-sequence count. Immediate reversal is still forbidden by vertices as at L1692-1694.
-- [REPAIR] DOMAIN: L denotes a realized minimum for connected endpoints. There are no walks for disconnected endpoints. The paper uses positive radii (L1036) and positive k. The auxiliary exit count even allows zero.
theorem prove_claim_1 : Audit.A8970.claim_1 := by
  intro V E g w h x y
  have hw := originalBudget h
  refine ⟨mainFirst hw x y,?_⟩
  intro U H l k _ _ _ _ _ hH
  exact outsideCount hw (H:=H) (x:=x) (y:=y) (l:=l) hH k

end Sub.S11426
