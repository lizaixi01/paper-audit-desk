import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5463

open Set
open scoped Classical

structure Res (L : Type) [CompleteLattice L] where
  mul : L → L → L
  imp : L → L → L
  comm : ∀ a b, mul a b = mul b a
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  unit : ∀ a, mul a ⊤ = a
  adj : ∀ {a b c}, mul a b ≤ c ↔ a ≤ imp b c

variable {L X Y : Type} [CompleteLattice L]

def LOrd (r : Res L) (h : X → X → L) : Prop :=
  (∀ x, h x x = ⊤) ∧ (∀ x y z, r.mul (h x y) (h y z) ≤ h x z) ∧
  ∀ x y, h x y = ⊤ → h y x = ⊤ → x = y

def LMono (h : X → X → L) (k : Y → Y → L) (f : X → Y) : Prop :=
  ∀ x y, h x y ≤ k (f x) (f y)

def LIso (h : X → X → L) (k : Y → Y → L) (f : X → Y) : Prop :=
  Function.Bijective f ∧ ∀ x y, h x y = k (f x) (f y)

def HasSups (r : Res L) (h : X → X → L) : Prop :=
  ∀ w : X → L, ∃ a : X, ∀ x, h a x = ⨅ y, r.imp (w y) (h y x)

def HasInfs (r : Res L) (h : X → X → L) : Prop :=
  ∀ w : X → L, ∃ a : X, ∀ x, h x a = ⨅ y, r.imp (w y) (h x y)

def ClosedMap (h : X → X → L) (c : X → X) : Prop :=
  LMono h h c ∧ (∀ x, h x (c x) = ⊤) ∧ (∀ x, c (c x) = c x)

abbrev Fixed (c : X → X) := {x : X // c x = x}

def inclOrd (h : X → X → L) (c : X → X) (x y : Fixed c) := h x.val y.val

noncomputable def subL (r : Res L) (p q : X → L) : L := ⨅ x, r.imp (p x) (q x)

def negL (r : Res L) (a : L) := r.imp a ⊥
def DoubleNeg (r : Res L) := ∀ a, negL r (negL r a) = a

noncomputable def toF (r : Res L) (p : X → Y → L) (m : X → L) (y : Y) :=
  ⨅ x, r.imp (m x) (p x y)
noncomputable def backF (r : Res L) (p : X → Y → L) (l : Y → L) (x : X) :=
  ⨅ y, r.imp (l y) (p x y)
noncomputable def toK (r : Res L) (p : X → Y → L) (m : X → L) (y : Y) :=
  ⨆ x, r.mul (m x) (p x y)
noncomputable def backK (r : Res L) (p : X → Y → L) (l : Y → L) (x : X) :=
  ⨅ y, r.imp (p x y) (l y)
noncomputable def clF (r : Res L) (p : X → Y → L) := backF r p ∘ toF r p
noncomputable def clK (r : Res L) (p : X → Y → L) := backK r p ∘ toK r p

theorem res_mono (r : Res L) {a b c d : L} (h : a ≤ b) (g : c ≤ d) : r.mul a c ≤ r.mul b d := by
  have h' : r.mul a c ≤ r.mul b c := r.adj.mpr (h.trans (r.adj.mp le_rfl))
  exact h'.trans (by rw [r.comm b c, r.comm b d]; exact r.adj.mpr (g.trans (r.adj.mp le_rfl)))

theorem res_eval (r : Res L) (a b : L) : r.mul (r.imp a b) a ≤ b := r.adj.mpr le_rfl

theorem res_top (r : Res L) (a b : L) : r.imp a b = ⊤ ↔ a ≤ b := by
  rw [eq_top_iff, ← r.adj, r.comm, r.unit]

theorem res_unit (r : Res L) (a : L) : r.imp ⊤ a = a := by
  apply le_antisymm
  · simpa only [r.unit] using res_eval r ⊤ a
  · exact r.adj.mp (r.unit a).le

theorem res_inc (r : Res L) {a b c : L} (h : b ≤ c) : r.imp a b ≤ r.imp a c :=
  r.adj.mp ((res_eval r a b).trans h)

theorem res_ant (r : Res L) {a b c : L} (h : a ≤ b) : r.imp b c ≤ r.imp a c :=
  r.adj.mp ((res_mono r le_rfl h).trans (res_eval r b c))

theorem res_zero (r : Res L) (a : L) : r.mul ⊥ a = ⊥ :=
  le_bot_iff.mp (r.adj.mpr bot_le)

theorem res_curry (r : Res L) (a b c : L) : r.imp (r.mul a b) c = r.imp a (r.imp b c) := by
  apply eq_of_forall_le_iff
  intro z
  rw [← r.adj, ← r.adj, ← r.adj, r.assoc]

theorem res_comm (r : Res L) (a b c : L) : r.imp a (r.imp b c) = r.imp b (r.imp a c) := by
  rw [← res_curry, ← res_curry, r.comm]

theorem res_inf (r : Res L) {J : Type} (a : L) (f : J → L) :
    r.imp a (⨅ i, f i) = ⨅ i, r.imp a (f i) := by
  apply eq_of_forall_le_iff
  intro z
  simp only [← r.adj, le_iInf_iff]

theorem res_sup (r : Res L) {J : Type} (f : J → L) (a : L) :
    r.imp (⨆ i, f i) a = ⨅ i, r.imp (f i) a := by
  apply eq_of_forall_le_iff
  intro z
  rw [← r.adj, r.comm, r.adj, iSup_le_iff, le_iInf_iff]
  exact forall_congr' fun i => by rw [← r.adj, r.comm, r.adj]

theorem sub_top (r : Res L) (a b : X → L) : subL r a b = ⊤ ↔ a ≤ b := by
  rw [subL, iInf_eq_top]
  exact forall_congr' fun i => res_top r (a i) (b i)

theorem sub_ord (r : Res L) (X : Type) : LOrd r (subL (X:=X) r) := by
  refine ⟨fun a => (sub_top r a a).mpr le_rfl, ?_, fun a b h k =>
    le_antisymm ((sub_top r _ _).mp h) ((sub_top r _ _).mp k)⟩
  intro a b c
  apply le_iInf
  intro i
  have f (u v : X → L) : r.mul (subL r u v) (u i) ≤ v i :=
    r.adj.mpr (iInf_le (fun j => r.imp (u j) (v j)) i)
  rw [← r.adj, r.comm (subL r a b), r.assoc]
  exact (res_mono r le_rfl (f a b)).trans (f b c)

theorem sub_sups (r : Res L) (X : Type) : HasSups r (subL (X:=X) r) := by
  intro w
  refine ⟨fun i => ⨆ u, r.mul (w u) (u i), fun x => ?_⟩
  unfold subL
  simp only [res_sup, res_curry, res_inf]
  exact iInf_comm

theorem sub_adjF (r : Res L) (p : X → Y → L) (m : X → L) (l : Y → L) :
    subL r l (toF r p m) = subL r m (backF r p l) := by
  unfold subL toF backF
  simp only [res_inf]
  rw [iInf_comm]
  exact iInf_congr fun x => iInf_congr fun y => res_comm r _ _ _

theorem sub_adjK (r : Res L) (p : X → Y → L) (m : X → L) (l : Y → L) :
    subL r (toK r p m) l = subL r m (backK r p l) := by
  unfold subL toK backK
  simp only [res_sup, res_curry, res_inf]
  exact iInf_comm

theorem fx_ord_dual (r : Res L) (h : X → X → L) (ho : LOrd r h) :
    LOrd r (fun x y => h y x) :=
  ⟨ho.1, fun x y z => by rw [r.comm]; exact ho.2.1 z y x, fun x y hyx hxy => ho.2.2 x y hxy hyx⟩

theorem fx_sups_to_infs (r : Res L) (h : X → X → L) (ho : LOrd r h) (hs : HasSups r h) :
    HasInfs r h := by
  intro w
  let v : X → L := fun z => ⨅ y, r.imp (w y) (h z y)
  rcases hs v with ⟨a, ha⟩
  refine ⟨a, fun x => le_antisymm ?_ ?_⟩
  · refine le_iInf fun y => ?_
    have hwy : w y ≤ h a y := by
      rw [ha y]
      refine le_iInf fun z => ?_
      rw [← r.adj, r.comm, r.adj]
      exact iInf_le (fun u => r.imp (w u) (h z u)) y
    rw [← r.adj]
    exact le_trans (res_mono r (le_refl (h x a)) hwy) (ho.2.1 x a y)
  · have htop : (⊤ : L) ≤ r.imp (v x) (h x a) := by
      rw [← ho.1 a, ha a]
      exact iInf_le (fun z => r.imp (v z) (h z a)) x
    rw [← r.adj, r.comm, r.unit] at htop
    exact htop

theorem sup_iff_inf (r : Res L) (h : X → X → L) (ho : LOrd r h) : HasSups r h ↔ HasInfs r h := by
  exact ⟨fx_sups_to_infs r h ho, fun hi => fx_sups_to_infs r (fun x y => h y x) (fx_ord_dual r h ho) hi⟩

theorem fixed_adj (r : Res L) (h : X → X → L) (ho : LOrd r h)
    (c : X → X) (hc : ClosedMap h c) (x : X) (u : Fixed c) : h (c x) u.val = h x u.val := by
  refine le_antisymm ?_ ?_
  · have h1 := ho.2.1 x (c x) u.val
    rw [hc.2.1 x, r.comm, r.unit] at h1
    exact h1
  · have h2 := hc.1 x u.val
    rw [u.property] at h2
    exact h2

theorem fixed_sups (r : Res L) (h : X → X → L) (ho : LOrd r h)
    (c : X → X) (hc : ClosedMap h c) (hs : HasSups r h) : HasSups r (inclOrd h c) := by
  intro w
  rcases hs (fun y => w ⟨c y, hc.2.2 y⟩) with ⟨b, hb⟩
  refine ⟨⟨c b, hc.2.2 b⟩, fun u => ?_⟩
  change h (c b) u.val = ⨅ v : Fixed c, r.imp (w v) (h v.val u.val)
  rw [fixed_adj r h ho c hc b u, hb u.val]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun v => ?_
    have hwv : w ⟨c v.val, hc.2.2 v.val⟩ = w v := congrArg w (Subtype.ext v.property)
    rw [← hwv]
    exact iInf_le (fun y => r.imp (w ⟨c y, hc.2.2 y⟩) (h y u.val)) v.val
  · refine le_iInf fun y => ?_
    rw [← fixed_adj r h ho c hc y u]
    exact iInf_le (fun v : Fixed c => r.imp (w v) (h v.val u.val)) ⟨c y, hc.2.2 y⟩

theorem rp_imp_mono_right (r : Res L) {a b c : L} (h : b ≤ c) : r.imp a b ≤ r.imp a c := by
  rw [← r.adj]
  exact le_trans (res_eval r a b) h

theorem rp_le_dn (r : Res L) (a : L) : a ≤ negL r (negL r a) := by
  change a ≤ r.imp (r.imp a ⊥) ⊥
  rw [← r.adj, r.comm]
  exact res_eval r a ⊥

theorem rp_backK_fixed (r : Res L) (p : X → Y → L) (l : Y → L) :
    clK r p (backK r p l) = backK r p l := by
  have h1 : backK r p l ≤ clK r p (backK r p l) := by
    rw [← sub_top r]
    change subL r (backK r p l) (backK r p (toK r p (backK r p l))) = ⊤
    rw [← sub_adjK, sub_top]
  have h2 : clK r p (backK r p l) ≤ backK r p l := by
    have hle : toK r p (backK r p l) ≤ l := by
      rw [← sub_top r, sub_adjK, sub_top]
    intro x
    change (⨅ y, r.imp (p x y) (toK r p (backK r p l) y)) ≤ ⨅ y, r.imp (p x y) (l y)
    exact iInf_mono fun y => rp_imp_mono_right r (hle y)
  exact le_antisymm h2 h1

theorem rp_toK_inj (r : Res L) (p : X → Y → L)
    (e : L → Fixed (clK r p))
    (he : LIso (fun a b => r.imp b a) (inclOrd (subL r) (clK r p)) e)
    {a b : L} (h : toK r p (e a).val = toK r p (e b).val) : a = b := by
  apply he.1.1
  apply Subtype.ext
  have ha : clK r p (e a).val = (e a).val := (e a).property
  have hb : clK r p (e b).val = (e b).val := (e b).property
  rw [← ha, ← hb]
  exact congrArg (backK r p) h

theorem rp_toK_imp (r : Res L) (p : X → Y → L)
    (e : L → Fixed (clK r p))
    (he : LIso (fun a b => r.imp b a) (inclOrd (subL r) (clK r p)) e)
    (a b : L) :
    toK r p (e (r.imp b a)).val = fun y => r.mul b (toK r p (e a).val y) := by
  have hsub : ∀ l : Y → L,
      subL r (toK r p (e (r.imp b a)).val) l =
      subL r (fun y => r.mul b (toK r p (e a).val y)) l := by
    intro l
    obtain ⟨c, hc⟩ := he.1.2 ⟨backK r p l, rp_backK_fixed r p l⟩
    have hval : (e c).val = backK r p l := congrArg Subtype.val hc
    have h1 : subL r (toK r p (e (r.imp b a)).val) l = r.imp c (r.imp b a) := by
      rw [sub_adjK, ← hval]
      exact (he.2 (r.imp b a) c).symm
    have h2 : subL r (toK r p (e a).val) l = r.imp c a := by
      rw [sub_adjK, ← hval]
      exact (he.2 a c).symm
    rw [h1, res_comm r c b a, ← h2]
    change r.imp b (⨅ y, r.imp (toK r p (e a).val y) (l y)) =
      ⨅ y, r.imp (r.mul b (toK r p (e a).val y)) (l y)
    exact (res_inf r b (fun y => r.imp (toK r p (e a).val y) (l y))).trans
      (congrArg (iInf : (Y → L) → L)
        (funext fun y => (res_curry r b (toK r p (e a).val y) (l y)).symm))
  apply le_antisymm
  · rw [← sub_top r, hsub, sub_top]
  · rw [← sub_top r, ← hsub, sub_top]

theorem rp_toK_top (r : Res L) (p : X → Y → L)
    (e : L → Fixed (clK r p))
    (he : LIso (fun a b => r.imp b a) (inclOrd (subL r) (clK r p)) e) :
    toK r p (e ⊤).val = fun _ => ⊥ := by
  have hle : toK r p (e ⊤).val ≤ fun _ => ⊥ := by
    let z : Y → L := fun _ => ⊥
    change toK r p (e ⊤).val ≤ z
    rw [← sub_top r]
    obtain ⟨c, hc⟩ := he.1.2 ⟨backK r p z, rp_backK_fixed r p z⟩
    have hval : (e c).val = backK r p z := congrArg Subtype.val hc
    rw [sub_adjK, ← hval]
    exact (he.2 ⊤ c).symm.trans ((res_top r c ⊤).mpr le_top)
  exact le_antisymm hle (fun _ => bot_le)

theorem op_complete (r : Res L) : LOrd r (fun a b => r.imp b a) ∧ HasSups r (fun a b => r.imp b a) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    exact (res_top r x x).mpr le_rfl
  · intro x y z
    rw [← r.adj, r.assoc]
    exact le_trans (res_mono r (le_refl (r.imp y x)) (res_eval r z y)) (res_eval r y x)
  · intro x y h1 h2
    exact le_antisymm ((res_top r x y).mp h2) ((res_top r y x).mp h1)
  · intro w
    refine ⟨⨅ y, r.imp (w y) y, fun x => ?_⟩
    exact (res_inf r x (fun y => r.imp (w y) y)).trans
      (congrArg (iInf : (L → L) → L) (funext fun y => res_comm r x (w y) y))

theorem rep_forces_dn (r : Res L) (p : X → Y → L)
    (e : L → Fixed (clK r p))
    (he : LIso (fun a b => r.imp b a) (inclOrd (subL r) (clK r p)) e) :
    DoubleNeg r := by
  intro a
  refine le_antisymm ?_ (rp_le_dn r a)
  apply (res_top r (negL r (negL r a)) a).mp
  apply rp_toK_inj r p e he
  rw [rp_toK_imp r p e he a (negL r (negL r a)), rp_toK_top r p e he]
  have htop : toK r p (e (r.imp a a)).val = fun _ => ⊥ := by
    rw [(res_top r a a).mpr le_rfl]
    exact rp_toK_top r p e he
  funext y
  have hle : toK r p (e a).val y ≤ negL r a := by
    change toK r p (e a).val y ≤ r.imp a ⊥
    rw [← r.adj, r.comm]
    have hmul : r.mul a (toK r p (e a).val y) = ⊥ := by
      have h1 := congrFun (rp_toK_imp r p e he a a) y
      have h2 := congrFun htop y
      exact h1.symm.trans h2
    exact le_of_eq hmul
  refine le_antisymm ?_ bot_le
  exact le_trans
    (res_mono r (le_refl (negL r (negL r a))) hle)
    (res_eval r (negL r a) ⊥)

variable {U V W : Type}

structure EAdj (r : Res L) (h : U → U → L) (k : V → V → L) (f : U → V) (g : V → U) : Prop where
  left : LOrd r h
  right : LOrd r k
  law : ∀ x y, k (f x) y = h x (g y)

variable {r : Res L} {h : U → U → L} {k : V → V → L} {f : U → V} {g : V → U}

theorem EAdj.unit (a : EAdj r h k f g) (x : U) : h x (g (f x)) = ⊤ :=
  (a.law x (f x)).symm.trans (a.right.1 _)

theorem EAdj.counit (a : EAdj r h k f g) (y : V) : k (f (g y)) y = ⊤ :=
  (a.law (g y) y).trans (a.left.1 _)

theorem EAdj.forward (a : EAdj r h k f g) : LMono h k f := by
  intro x y
  rw [a.law]
  have t := a.left.2.1 x y (g (f y))
  rwa [a.unit, r.unit] at t

theorem EAdj.backward (a : EAdj r h k f g) : LMono k h g := by
  intro x y
  rw [← a.law]
  have t := a.right.2.1 (f (g x)) x y
  rwa [a.counit, r.comm, r.unit] at t

theorem EAdj.fgf (a : EAdj r h k f g) (x : U) : f (g (f x)) = f x :=
  a.right.2.2 _ _ (a.counit _) (eq_top_iff.mpr ((a.unit x).symm.le.trans (a.forward _ _)))

theorem EAdj.gfg (a : EAdj r h k f g) (y : V) : g (f (g y)) = g y :=
  a.left.2.2 _ _ (eq_top_iff.mpr ((a.counit y).symm.le.trans (a.backward _ _))) (a.unit _)

theorem EAdj.closed (a : EAdj r h k f g) : ClosedMap h (g ∘ f) :=
  ⟨fun x y => (a.forward x y).trans (a.backward _ _), a.unit, fun x => a.gfg (f x)⟩

theorem adjF (r : Res L) (p : X → Y → L) :
    EAdj r (subL r) (fun a b => subL r b a) (toF r p) (backF r p) :=
  ⟨sub_ord r X, fx_ord_dual r _ (sub_ord r Y), sub_adjF r p⟩

theorem adjK (r : Res L) (p : X → Y → L) :
    EAdj r (subL r) (subL r) (toK r p) (backK r p) :=
  ⟨sub_ord r X, sub_ord r Y, sub_adjK r p⟩

theorem clF_closed (r : Res L) (p : X → Y → L) : ClosedMap (subL r) (clF r p) :=
  (adjF r p).closed

theorem clK_closed (r : Res L) (p : X → Y → L) : ClosedMap (subL r) (clK r p) :=
  (adjK r p).closed

theorem incl_ord (r : Res L) (h : U → U → L) (ho : LOrd r h) (c : U → U) :
    LOrd r (inclOrd h c) :=
  ⟨fun x => ho.1 x.val, fun x y z => ho.2.1 x.val y.val z.val,
    fun x y hx hy => Subtype.ext (ho.2.2 x.val y.val hx hy)⟩

def CompleteLOrd (r : Res L) (h : U → U → L) := LOrd r h ∧ HasSups r h ∧ HasInfs r h

def corestrict (h : U → U → L) (c : U → U) (hc : ClosedMap h c) (x : U) : Fixed c :=
  ⟨c x, hc.2.2 x⟩

def claim_1 : Prop := ∀ {L U : Type} [CompleteLattice L] (r : Res L) (h : U → U → L),
  LOrd r h → ∀ (c : U → U) (hc : ClosedMap h c),
    {x | c x = x} = Set.range c ∧
    EAdj r h (inclOrd h c) (corestrict h c hc) Subtype.val ∧
    (CompleteLOrd r h → CompleteLOrd r (inclOrd h c))

theorem prove_claim_1 : claim_1 := by
  intro L U _ r h ho c hc
  refine ⟨?_, ⟨ho, incl_ord r h ho c, fixed_adj r h ho c hc⟩, ?_⟩
  · ext x
    exact ⟨fun t => ⟨x,t⟩, by rintro ⟨z,rfl⟩; exact hc.2.2 z⟩
  · have oi := incl_ord r h ho c
    intro s
    have su := fixed_sups r h ho c hc s.2.1
    exact ⟨oi, su, (sup_iff_inf r _ oi).mp su⟩

noncomputable def directL (u : X → Y) (m : X → L) (y : Y) :=
  ⨆ x : {x // u x = y}, m x.val

theorem direct_adj (r : Res L) (u : X → Y) (m : X → L) (l : Y → L) :
    subL r (directL u m) l = subL r m (l ∘ u) := by
  unfold subL directL
  simp only [res_sup, Function.comp_apply]
  apply le_antisymm
  · refine le_iInf fun x => ?_
    exact (iInf_le (fun y => ⨅ a : {a // u a = y}, r.imp (m a.val) (l y)) (u x)).trans
      (iInf_le (fun a : {a // u a = u x} => r.imp (m a.val) (l (u x))) ⟨x,rfl⟩)
  · refine le_iInf fun y => le_iInf fun x => ?_
    obtain ⟨a,rfl⟩ := x
    exact iInf_le (fun z => r.imp (m z) (l (u z))) a

def CtsL (u : X → Y) (c : (X → L) → X → L) (d : (Y → L) → Y → L) : Prop :=
  ∀ l : Fixed d, c (l.val ∘ u) = l.val ∘ u

def claim_2 : Prop := ∀ {L X Y : Type} [CompleteLattice L] (r : Res L)
    (u : X → Y) (c : (X → L) → X → L) (d : (Y → L) → Y → L),
    ClosedMap (subL r) c → ∀ (_hd : ClosedMap (subL r) d) (_hc : CtsL u c d),
    EAdj r (inclOrd (subL r) c) (inclOrd (subL r) d)
      (fun m => corestrict _ d _hd (directL u m.val)) (fun l => ⟨l.val ∘ u, _hc l⟩)

theorem prove_claim_2 : claim_2 := by
  intro L X Y _ r u c d _ hd hc
  refine ⟨incl_ord r _ (sub_ord r X) c, incl_ord r _ (sub_ord r Y) d, fun m l => ?_⟩
  exact (fixed_adj r _ (sub_ord r Y) d hd (directL u m.val) l).trans (direct_adj r u m.val l.val)

theorem ct_adj_swap (r : Res L) {a b c : L} (h : a ≤ r.imp b c) : b ≤ r.imp a c :=
  Iff.mp r.adj (le_trans (le_of_eq (r.comm b a)) (Iff.mpr r.adj h))

theorem ct_clF_col (r : Res L) (p : X → Y → L) (y : Y) :
    clF r p (fun x => p x y) = (fun x => p x y) := by
  apply le_antisymm
  · intro x
    have htop : ⊤ ≤ toF r p (fun x' => p x' y) y :=
      le_iInf fun x' => le_of_eq ((res_top r (p x' y) (p x' y)).mpr le_rfl).symm
    calc
      clF r p (fun x => p x y) x
        ≤ r.imp (toF r p (fun x' => p x' y) y) (p x y) :=
          iInf_le (fun y' : Y => r.imp (toF r p (fun x' => p x' y) y') (p x y')) y
      _ ≤ r.imp ⊤ (p x y) := res_ant r htop
      _ ≤ p x y := le_of_eq (res_unit r (p x y))
  · exact (sub_top r (fun x => p x y) (clF r p (fun x => p x y))).mp
      ((clF_closed r p).2.1 (fun x => p x y))

theorem ct_clF_le (r : Res L) (p : X → Y → L) (B : Set Y) (m : X → L) :
    clF r p m ≤ clF r (fun x (y : B) => p x y.val) m := by
  intro x
  exact le_iInf fun y : B =>
    iInf_le (fun y' : Y => r.imp (toF r p m y') (p x y')) y.val

theorem ct_F (r : Res L) (p : X → Y → L) (B : Set Y) :
  let q := fun x (y : B) => p x y.val
  clF r p = clF r q ↔ ∀ y : Y, clF r q (fun x => p x y) = (fun x => p x y) := by
  intro q
  constructor
  · intro h y
    rw [← h]
    exact ct_clF_col r p y
  · intro h
    funext m
    apply le_antisymm
    · exact ct_clF_le r p B m
    · intro x
      refine le_iInf fun y => ?_
      have h1 : subL r m (fun x' => p x' y) ≤
          subL r (clF r q m) (clF r q (fun x' => p x' y)) :=
        (clF_closed r q).1 m (fun x' => p x' y)
      rw [h y] at h1
      have h2 : toF r p m y ≤ r.imp (clF r q m x) (p x y) :=
        le_trans h1 (iInf_le (fun x' : X => r.imp (clF r q m x') (p x' y)) x)
      exact ct_adj_swap r h2

theorem ct_clK_col (r : Res L) (p : X → Y → L) (y : Y) (t : L) :
    clK r p (fun x => r.imp (p x y) t) = (fun x => r.imp (p x y) t) := by
  apply le_antisymm
  · intro x
    have hle : toK r p (fun x' => r.imp (p x' y) t) y ≤ t :=
      iSup_le fun x' => res_eval r (p x' y) t
    calc
      clK r p (fun x => r.imp (p x y) t) x
        ≤ r.imp (p x y) (toK r p (fun x' => r.imp (p x' y) t) y) :=
          iInf_le (fun y' : Y => r.imp (p x y') (toK r p (fun x' => r.imp (p x' y) t) y')) y
      _ ≤ r.imp (p x y) t := res_inc r hle
  · exact (sub_top r (fun x => r.imp (p x y) t) (clK r p (fun x => r.imp (p x y) t))).mp
      ((clK_closed r p).2.1 (fun x => r.imp (p x y) t))

theorem ct_clK_le (r : Res L) (p : X → Y → L) (B : Set Y) (m : X → L) :
    clK r p m ≤ clK r (fun x (y : B) => p x y.val) m := by
  intro x
  exact le_iInf fun y : B =>
    iInf_le (fun y' : Y => r.imp (p x y') (toK r p m y')) y.val

theorem ct_K (r : Res L) (p : X → Y → L) (B : Set Y) :
  let q := fun x (y : B) => p x y.val
  clK r p = clK r q ↔ ∀ (y : Y) (t : L),
    clK r q (fun x => r.imp (p x y) t) = (fun x => r.imp (p x y) t) := by
  intro q
  constructor
  · intro h y t
    rw [← h]
    exact ct_clK_col r p y t
  · intro h
    funext m
    apply le_antisymm
    · exact ct_clK_le r p B m
    · intro x
      refine le_iInf fun y => ?_
      have h1 : ⊤ ≤ subL r m (fun x' => r.imp (p x' y) (toK r p m y)) :=
        le_iInf fun x' =>
          le_of_eq ((res_top r (m x') (r.imp (p x' y) (toK r p m y))).mpr
            (Iff.mp r.adj (le_iSup (fun x'' : X => r.mul (m x'') (p x'' y)) x'))).symm
      have h2 : ⊤ ≤ subL r (clK r q m) (clK r q (fun x' => r.imp (p x' y) (toK r p m y))) :=
        le_trans h1 ((clK_closed r q).1 m (fun x' => r.imp (p x' y) (toK r p m y)))
      rw [h y (toK r p m y)] at h2
      have h3 : ⊤ ≤ r.imp (clK r q m x) (r.imp (p x y) (toK r p m y)) :=
        le_trans h2
          (iInf_le (fun x' : X => r.imp (clK r q m x') (r.imp (p x' y) (toK r p m y))) x)
      exact (res_top r (clK r q m x) (r.imp (p x y) (toK r p m y))).mp (le_antisymm le_top h3)

def XRedF (r : Res L) (p : X → Y → L) (A : Set X) :=
  ∀ μ : X → L, ∃ μ' : A → L, toF r p μ = toF r (fun x : A => p x.val) μ'
def YRedF (r : Res L) (p : X → Y → L) (B : Set Y) :=
  ∀ l₀ : Y → L, ∃ l : B → L, backF r p l₀ = backF r (fun x (y : B) => p x y.val) l
def XRedK (r : Res L) (p : X → Y → L) (A : Set X) :=
  ∀ μ : X → L, ∃ μ' : A → L, toK r p μ = toK r (fun x : A => p x.val) μ'
def YRedK (r : Res L) (p : X → Y → L) (B : Set Y) :=
  ∀ l₀ : Y → L, ∃ l : B → L, backK r p l₀ = backK r (fun x (y : B) => p x y.val) l

def cutL (A : Set X) (m : X → L) : A → L := fun x => m x.val

noncomputable def padL (A : Set X) (m : A → L) (x : X) : L :=
  if hx : x ∈ A then m ⟨x, hx⟩ else ⊥

theorem cut_pad (A : Set X) (m : A → L) : cutL A (padL A m) = m := by
  funext x
  simp [cutL, padL, x.property]

theorem pad_cut (A : Set X) (m : X → L) : padL A (cutL A m) ≤ m := by
  intro x
  by_cases hx : x ∈ A <;> simp [padL,cutL,hx]

theorem lmcut (r : Res L) (A : Set X) : LMono (subL r) (subL r) (cutL A) := by
  intro m n
  exact le_iInf fun x => iInf_le (fun z => r.imp (m z) (n z)) x.val

theorem lmpad (r : Res L) (A : Set X) : LMono (subL r) (subL r) (padL A) := by
  intro m n
  apply le_iInf
  intro x
  by_cases hx : x ∈ A
  · simp only [padL,dite_eq_left hx]
    exact iInf_le (fun z => r.imp (m z) (n z)) ⟨x,hx⟩
  · simp only [padL,dite_eq_right hx, (res_top r ⊥ ⊥).mpr le_rfl,le_top]

theorem toF_pad (r : Res L) (p : X → Y → L) (A : Set X) (m : A → L) :
    toF r (fun x : A => p x.val) m = toF r p (padL A m) := by
  funext y
  apply le_antisymm
  · refine le_iInf fun x => ?_
    by_cases hx : x ∈ A
    · simp only [padL,dite_eq_left hx]
      exact iInf_le (fun z : A => r.imp (m z) (p z.val y)) ⟨x,hx⟩
    · simp only [padL,dite_eq_right hx,(res_top r ⊥ (p x y)).mpr bot_le,le_top]
  · refine le_iInf fun x => ?_
    have u := iInf_le (fun z => r.imp (padL A m z) (p z y)) x.val
    simpa only [padL,dite_eq_left x.property] using! u

theorem toK_pad (r : Res L) (p : X → Y → L) (A : Set X) (m : A → L) :
    toK r (fun x : A => p x.val) m = toK r p (padL A m) := by
  funext y
  apply le_antisymm
  · refine iSup_le fun x => ?_
    have u := le_iSup (fun z => r.mul (padL A m z) (p z y)) x.val
    simpa only [padL,dite_eq_left x.property] using! u
  · refine iSup_le fun x => ?_
    by_cases hx : x ∈ A
    · simp only [padL,dite_eq_left hx]
      exact le_iSup (fun z : A => r.mul (m z) (p z.val y)) ⟨x,hx⟩
    · simp only [padL,dite_eq_right hx,res_zero,bot_le]

theorem clF_pad (r : Res L) (p : X → Y → L) (A : Set X) (m : A → L) :
    clF r (fun x : A => p x.val) m = cutL A (clF r p (padL A m)) := by
  simp only [clF,Function.comp_apply,toF_pad]
  rfl

theorem clK_pad (r : Res L) (p : X → Y → L) (A : Set X) (m : A → L) :
    clK r (fun x : A => p x.val) m = cutL A (clK r p (padL A m)) := by
  simp only [clK,Function.comp_apply,toK_pad]
  rfl

variable {c d : (X → L) → X → L} {A : Set X} {e : (A → L) → A → L}

theorem ClosedMap.mono (hc : ClosedMap (subL r) c) : Monotone c :=
  fun m n hmn => (sub_top r _ _).mp (eq_top_iff.mpr
    (((sub_top r _ _).mpr hmn).symm.le.trans (hc.1 m n)))

theorem ClosedMap.extensive (hc : ClosedMap (subL r) c) (m : X → L) : m ≤ c m :=
  (sub_top r _ _).mp (hc.2.1 m)

theorem sub_mono {Z : Type} (F : (X → L) → (Z → L)) (q : LMono (subL r) (subL r) F) :
    Monotone F := fun m n hmn => (sub_top r _ _).mp (eq_top_iff.mpr
    (((sub_top r _ _).mpr hmn).symm.le.trans (q m n)))

theorem cl_dominates (hc : ClosedMap (subL r) c) (hd : ClosedMap (subL r) d) (le : c ≤ d)
    (x : X → L) : c (d x) = d x ∧ d (c x) = d x := by
  refine ⟨le_antisymm ((le _).trans (hd.2.2 x).le) (hc.extensive _), ?_⟩
  exact le_antisymm ((hd.mono (le x)).trans (hd.2.2 x).le) (hd.mono (hc.extensive x))

theorem pad_section (hc : ClosedMap (subL r) c) (A : Set X) (x : X → L) (hx : c x = x) :
    cutL A (c (padL A (cutL A x))) = cutL A x := by
  have u := sub_mono _ (lmcut r A) ((hc.mono (pad_cut A x)).trans hx.le)
  have v := sub_mono _ (lmcut r A) (hc.extensive (padL A (cutL A x)))
  rw [cut_pad] at v
  exact le_antisymm u v

theorem rev_neg_bot (r : Res L) : negL r ⊥ = ⊤ :=
  (res_top r ⊥ ⊥).mpr le_rfl

theorem rev_le_neg_neg (r : Res L) (a : L) : a ≤ negL r (negL r a) :=
  r.adj.mp (le_trans (le_of_eq (r.comm a (r.imp a ⊥))) (res_eval r a ⊥))

theorem rev_neg_anti (r : Res L) {a b : L} (h : a ≤ b) : negL r b ≤ negL r a :=
  r.adj.mp (le_trans (res_mono r (le_refl (r.imp b ⊥)) h) (res_eval r b ⊥))

theorem rev_neg_neg_neg (r : Res L) (a : L) : negL r (negL r (negL r a)) = negL r a :=
  le_antisymm (rev_neg_anti r (rev_le_neg_neg r a)) (rev_le_neg_neg r (negL r a))

theorem rev_yredK_univ (r : Res L) (p : X → Y → L) : YRedK r p Set.univ := by
  intro l₀
  let U : Set Y := Set.univ
  refine ⟨fun y : U => l₀ y.val, ?_⟩
  funext x
  change (⨅ y : Y, r.imp (p x y) (l₀ y)) =
    ⨅ y : U, r.imp (p x y.val) (l₀ y.val)
  exact le_antisymm
    (le_iInf fun y => iInf_le (fun z : Y => r.imp (p x z) (l₀ z)) y.val)
    (le_iInf fun y =>
      iInf_le (fun z : U => r.imp (p x z.val) (l₀ z.val)) ⟨y, Set.mem_univ y⟩)

theorem rev59 (r : Res L)
  (h : ∀ (X Y : Type) (p : X → Y → L) (A : Set X) (B : Set Y),
   (XRedK r (fun x y => negL r (p x y)) A ∧ YRedK r (fun x y => negL r (p x y)) B) →
   XRedF r p A ∧ YRedF r p B) : DoubleNeg r := by
  intro a
  let p : Bool → Unit → L := fun b _ => match b with | false => ⊥ | true => a
  let q : Bool → Unit → L := fun x y => negL r (p x y)
  let A : Set Bool := {false}
  let x0 : A := ⟨false, Set.mem_singleton false⟩
  have hq_false : q false () = ⊤ := rev_neg_bot r
  have hXK : XRedK r q A := by
    intro μ
    refine ⟨fun _ => toK r q μ (), ?_⟩
    funext y
    cases y
    change toK r q μ () =
      ⨆ x : A, r.mul (toK r q μ ()) (q x.val ())
    have hval : ∀ x : A,
        r.mul (toK r q μ ()) (q x.val ()) = toK r q μ () := by
      intro x
      have hx : x.val = false :=
        Set.mem_singleton_iff.mp (show x.val ∈ ({false} : Set Bool) from x.property)
      rw [hx, hq_false, r.unit]
    exact le_antisymm
      (le_trans (le_of_eq (hval x0).symm)
        (le_iSup (fun x : A => r.mul (toK r q μ ()) (q x.val ())) x0))
      (iSup_le fun x => le_of_eq (hval x))
  have hXF : XRedF r p A :=
    (h Bool Unit p A Set.univ ⟨hXK, rev_yredK_univ r q⟩).1
  let μ : Bool → L := fun b => match b with | false => ⊥ | true => ⊤
  have hμ : toF r p μ () = a := by
    change (⨅ x : Bool, r.imp (μ x) (p x ())) = a
    refine le_antisymm
      (le_trans (iInf_le (fun x : Bool => r.imp (μ x) (p x ())) true)
        (le_of_eq (res_unit r a)))
      (le_iInf fun x => ?_)
    cases x with
    | false =>
      change a ≤ negL r ⊥
      rw [rev_neg_bot r]
      exact le_top
    | true =>
      exact le_of_eq (res_unit r a).symm
  rcases hXF μ with ⟨μ', hμ'⟩
  have hμ'_eq : toF r p μ () = toF r (fun x : A => p x.val) μ' () :=
    congrFun hμ' ()
  have hrhs : toF r (fun x : A => p x.val) μ' () = negL r (μ' x0) := by
    change (⨅ x : A, r.imp (μ' x) (p x.val ())) = r.imp (μ' x0) ⊥
    have hval : ∀ x : A,
        r.imp (μ' x) (p x.val ()) = r.imp (μ' x0) ⊥ := by
      intro x
      have hx : x = x0 :=
        Subtype.ext (Set.mem_singleton_iff.mp (show x.val ∈ ({false} : Set Bool) from x.property))
      exact congrArg (fun z : A => r.imp (μ' z) (p z.val ())) hx
    exact le_antisymm
      (iInf_le (fun x : A => r.imp (μ' x) (p x.val ())) x0)
      (le_iInf fun x => le_of_eq (hval x).symm)
  have ha : a = negL r (μ' x0) := hμ.symm.trans (hμ'_eq.trans hrhs)
  rw [ha]
  exact rev_neg_neg_neg r (μ' x0)

theorem yf_backF_up_apply (r : Res L) (h : X → X → L) (o : LOrd r h) (a x : X) :
    backF r h (h a) x = h x a := by
  change (⨅ y, r.imp (h a y) (h x y)) = h x a
  apply le_antisymm
  · calc
      (⨅ y, r.imp (h a y) (h x y)) ≤ r.imp (h a a) (h x a) :=
        iInf_le (fun y => r.imp (h a y) (h x y)) a
      _ = h x a := by rw [o.1 a, res_unit r (h x a)]
  · apply le_iInf
    intro y
    rw [← r.adj]
    exact o.2.1 x a y

theorem yf_backF_up (r : Res L) (h : X → X → L) (o : LOrd r h) (a : X) :
    backF r h (h a) = fun x => h x a :=
  funext fun x => yf_backF_up_apply r h o a x

theorem yf_toF_down_apply (r : Res L) (h : X → X → L) (o : LOrd r h) (a y : X) :
    toF r h (fun x => h x a) y = h a y := by
  change (⨅ x, r.imp (h x a) (h x y)) = h a y
  apply le_antisymm
  · calc
      (⨅ x, r.imp (h x a) (h x y)) ≤ r.imp (h a a) (h a y) :=
        iInf_le (fun x => r.imp (h x a) (h x y)) a
      _ = h a y := by rw [o.1 a, res_unit r (h a y)]
  · apply le_iInf
    intro x
    rw [← r.adj, r.comm]
    exact o.2.1 x a y

theorem yf_toF_down (r : Res L) (h : X → X → L) (o : LOrd r h) (a : X) :
    toF r h (fun x => h x a) = h a :=
  funext fun y => yf_toF_down_apply r h o a y

theorem yf_clF_down (r : Res L) (h : X → X → L) (o : LOrd r h) (a : X) :
    clF r h (fun x => h x a) = fun x => h x a := by
  change backF r h (toF r h (fun x => h x a)) = fun x => h x a
  rw [yf_toF_down r h o a, yf_backF_up r h o a]

theorem yf_subL_down (r : Res L) (h : X → X → L) (o : LOrd r h) (a b : X) :
    subL r (fun x => h x a) (fun x => h x b) = h a b :=
  yf_toF_down_apply r h o a b

theorem yf_down_inj (r : Res L) (h : X → X → L) (o : LOrd r h) {a b : X}
    (hab : (fun x => h x a) = (fun x => h x b)) : a = b := by
  have h1 : h a a = h a b := congrFun hab a
  have h2 : h b a = h b b := congrFun hab b
  exact o.2.2 a b (h1.symm.trans (o.1 a)) (h2.trans (o.1 b))

theorem yf_toF_sup (r : Res L) (h : X → X → L) {μ : X → L} {a : X}
    (ha : ∀ x, h a x = ⨅ y, r.imp (μ y) (h y x)) :
    toF r h μ = h a :=
  funext fun x => (ha x).symm

theorem yf_clF_sup (r : Res L) (h : X → X → L) (o : LOrd r h) {μ : X → L} {a : X}
    (ha : ∀ x, h a x = ⨅ y, r.imp (μ y) (h y x)) :
    clF r h μ = fun x => h x a := by
  change backF r h (toF r h μ) = fun x => h x a
  rw [yf_toF_sup r h ha, yf_backF_up r h o a]

theorem yf_sup_unique (r : Res L) (h : X → X → L) (o : LOrd r h) {μ : X → L} {a b : X}
    (ha : ∀ x, h a x = ⨅ y, r.imp (μ y) (h y x))
    (hb : ∀ x, h b x = ⨅ y, r.imp (μ y) (h y x)) : a = b := by
  have h1 : h a a = h b a := (ha a).trans (hb a).symm
  have h2 : h a b = h b b := (ha b).trans (hb b).symm
  exact o.2.2 a b (h2.trans (o.1 b)) (h1.symm.trans (o.1 a))

theorem yf_down_sup (r : Res L) (h : X → X → L) (o : LOrd r h) (a : X) :
    ∀ x, h a x = ⨅ y, r.imp (h y a) (h y x) :=
  fun x => (yf_toF_down_apply r h o a x).symm

noncomputable def yf_sup (r : Res L) (h : X → X → L) (s : HasSups r h) (μ : X → L) : X :=
  Classical.choose (s μ)

theorem yf_sup_spec (r : Res L) (h : X → X → L) (s : HasSups r h) (μ : X → L) :
    ∀ x, h (yf_sup r h s μ) x = ⨅ y, r.imp (μ y) (h y x) :=
  Classical.choose_spec (s μ)

theorem yf_sup_down (r : Res L) (h : X → X → L) (o : LOrd r h) (s : HasSups r h) (a : X) :
    yf_sup r h s (fun x => h x a) = a :=
  yf_sup_unique r h o (μ := fun x => h x a)
    (yf_sup_spec r h s (fun x => h x a)) (yf_down_sup r h o a)

theorem yf_clF_sup_eq (r : Res L) (h : X → X → L) (o : LOrd r h) (s : HasSups r h) (μ : X → L) :
    clF r h μ = fun x => h x (yf_sup r h s μ) :=
  yf_clF_sup r h o (yf_sup_spec r h s μ)

noncomputable def yf_emb (r : Res L) (h : X → X → L) (o : LOrd r h) (a : X) :
    Fixed (clF r h) :=
  ⟨fun x => h x a, yf_clF_down r h o a⟩

theorem yf_emb_val (r : Res L) (h : X → X → L) (o : LOrd r h) (a x : X) :
    (yf_emb r h o a).val x = h x a :=
  rfl

theorem yf_emb_sup_fixed (r : Res L) (h : X → X → L) (o : LOrd r h) (s : HasSups r h)
    (u : Fixed (clF r h)) :
    yf_emb r h o (yf_sup r h s u.val) = u :=
  Subtype.ext ((yf_clF_sup_eq r h o s u.val).symm.trans u.property)

theorem yf_emb_injective (r : Res L) (h : X → X → L) (o : LOrd r h) :
    Function.Injective (yf_emb r h o) := by
  intro a b hab
  have hval : (fun x => h x a) = (fun x => h x b) := congrArg Subtype.val hab
  exact yf_down_inj r h o hval

theorem yf_emb_surjective (r : Res L) (h : X → X → L) (o : LOrd r h) (s : HasSups r h) :
    Function.Surjective (yf_emb r h o) :=
  fun u => ⟨yf_sup r h s u.val, yf_emb_sup_fixed r h o s u⟩

theorem yf_emb_ord (r : Res L) (h : X → X → L) (o : LOrd r h) (a b : X) :
    h a b = inclOrd (subL r) (clF r h) (yf_emb r h o a) (yf_emb r h o b) :=
  (yf_subL_down r h o a b).symm

theorem yf_emb_iso (r : Res L) (h : X → X → L) (o : LOrd r h) (s : HasSups r h) :
    LIso h (inclOrd (subL r) (clF r h)) (yf_emb r h o) :=
  ⟨⟨yf_emb_injective r h o, yf_emb_surjective r h o s⟩, yf_emb_ord r h o⟩

theorem yf_rep (r : Res L) (h : X → X → L) (o : LOrd r h) (s : HasSups r h) :
    ∃ e : X → Fixed (clF r h), LIso h (inclOrd (subL r) (clF r h)) e ∧
      ∀ a x, (e a).val x = h x a := by
  exact ⟨yf_emb r h o, yf_emb_iso r h o s, yf_emb_val r h o⟩

structure Square (r : Res L) (A : Set X)
    (c d : (X → L) → X → L) (e : (A → L) → A → L) : Prop where
  full : ClosedMap (subL r) c
  cols : ClosedMap (subL r) d
  both : ClosedMap (subL r) e
  bounds : c ≤ d
  eqn : ∀ z, e z = cutL A (d (padL A z))

theorem squareF (r : Res L) (p : X → Y → L) (A : Set X) (B : Set Y) :
    Square r A (clF r p) (clF r (fun x (y : B) => p x y.val))
      (clF r (fun (x : A) (y : B) => p x.val y.val)) :=
  ⟨clF_closed r _, clF_closed r _, clF_closed r _, ct_clF_le r p B,
    clF_pad r (fun x (y : B) => p x y.val) A⟩

theorem squareK (r : Res L) (p : X → Y → L) (A : Set X) (B : Set Y) :
    Square r A (clK r p) (clK r (fun x (y : B) => p x y.val))
      (clK r (fun (x : A) (y : B) => p x.val y.val)) :=
  ⟨clK_closed r _, clK_closed r _, clK_closed r _, ct_clK_le r p B,
    clK_pad r (fun x (y : B) => p x y.val) A⟩

noncomputable def ordFix (r : Res L) (c : (X → L) → X → L) := inclOrd (subL r) c

def Recover (A : Set X) (c : (X → L) → X → L) : Prop :=
  ∀ x : Fixed c, c (padL A (cutL A x.val)) = x.val


noncomputable def Square.lower1 (s : Square r A c d e) (x : Fixed c) : Fixed e :=
  ⟨e (cutL A x.val), s.both.2.2 _⟩
noncomputable def Square.lower2 (s : Square r A c d e) (x : Fixed c) : Fixed e :=
  ⟨cutL A (d x.val), (s.eqn _).trans (pad_section s.cols A _ (s.cols.2.2 _))⟩
noncomputable def Square.upper1 (s : Square r A c d e) (x : Fixed e) : Fixed c :=
  ⟨c (padL A x.val), s.full.2.2 _⟩
noncomputable def Square.upper2 (s : Square r A c d e) (x : Fixed e) : Fixed c :=
  ⟨d (padL A x.val), (cl_dominates s.full s.cols s.bounds _).1⟩

theorem Square.rest2 (s : Square r A c d e) (x : Fixed e) : cutL A (s.upper2 x).val = x.val :=
  (s.eqn _).symm.trans x.property

theorem Square.rest1 (s : Square r A c d e) (x : Fixed e) : cutL A (s.upper1 x).val = x.val := by
  have u := sub_mono _ (lmcut r A) (s.full.extensive (padL A x.val))
  rw [cut_pad] at u
  exact le_antisymm ((sub_mono _ (lmcut r A) (s.bounds _)).trans (s.rest2 x).le) u

theorem Square.lo11 (s : Square r A c d e) (x : Fixed e) : s.lower1 (s.upper1 x) = x :=
  Subtype.ext ((congrArg e (s.rest1 x)).trans x.property)

theorem Square.lo12 (s : Square r A c d e) (x : Fixed e) : s.lower1 (s.upper2 x) = x :=
  Subtype.ext ((congrArg e (s.rest2 x)).trans x.property)

theorem Square.lo21 (s : Square r A c d e) (x : Fixed e) : s.lower2 (s.upper1 x) = x :=
  Subtype.ext ((congrArg (cutL A) (cl_dominates s.full s.cols s.bounds (padL A x.val)).2).trans
    (s.rest2 x))

theorem Square.lo22 (s : Square r A c d e) (x : Fixed e) : s.lower2 (s.upper2 x) = x :=
  Subtype.ext ((congrArg (cutL A) (s.cols.2.2 (padL A x.val))).trans (s.rest2 x))

theorem Square.ml1 (s : Square r A c d e) : LMono (ordFix r c) (ordFix r e) s.lower1 :=
  fun x y => (lmcut r A x.val y.val).trans (s.both.1 _ _)
theorem Square.ml2 (s : Square r A c d e) : LMono (ordFix r c) (ordFix r e) s.lower2 :=
  fun x y => (s.cols.1 x.val y.val).trans (lmcut r A _ _)
theorem Square.mu1 (s : Square r A c d e) : LMono (ordFix r e) (ordFix r c) s.upper1 :=
  fun x y => (lmpad r A x.val y.val).trans (s.full.1 _ _)
theorem Square.mu2 (s : Square r A c d e) : LMono (ordFix r e) (ordFix r c) s.upper2 :=
  fun x y => (lmpad r A x.val y.val).trans (s.cols.1 _ _)

theorem Square.recover_of_inj (s : Square r A c d e) (a : Function.Injective s.lower1) : Recover A c ∧ c = d := by
  have z (x : Fixed c) : s.upper1 (s.lower1 x) = x := a (s.lo11 _)
  have w (x : Fixed c) : s.upper2 (s.lower1 x) = x := a (s.lo12 _)
  have v (x : Fixed c) : d x.val = x.val := by
    exact (congrArg d (congrArg Subtype.val (w x).symm)).trans
      ((s.cols.2.2 _).trans (congrArg Subtype.val (w x)))
  refine ⟨fun x => ?_, funext fun x => ?_⟩
  · have t : (s.lower1 x).val = cutL A x.val :=
      (s.eqn _).trans (pad_section s.cols A x.val (v x))
    rw [← t]
    exact congrArg Subtype.val (z x)
  · exact (v ⟨c x,s.full.2.2 x⟩).symm.trans (cl_dominates s.full s.cols s.bounds x).2

theorem Square.inj_of_recover (s : Square r A c d e) (p : Recover A c ∧ c = d) : Function.Injective s.lower1 := by
  have t (x : Fixed c) : s.upper1 (s.lower1 x) = x := by
    have v : d x.val = x.val := by rw [← p.2]; exact x.property
    have w : (s.lower1 x).val = cutL A x.val :=
      (s.eqn _).trans (pad_section s.cols A x.val v)
    apply Subtype.ext
    change c (padL A (s.lower1 x).val) = x.val
    rw [w]
    exact p.1 x
  exact Function.LeftInverse.injective t


theorem iso_pair (h : U → U → L) (k : V → V → L) (f : U → V) (g : V → U)
    (u : LMono h k f) (v : LMono k h g) (a : Function.LeftInverse f g) :
    (LIso h k f ↔ Function.Injective f) ∧
    (LIso k h g ↔ Function.Injective f) := by
  have b (i : Function.Injective f) : Function.LeftInverse g f := fun x => i (a (f x))
  refine ⟨⟨fun e => e.1.1, fun i => ⟨⟨i,a.surjective⟩,fun x y => ?_⟩⟩,
    ⟨fun e => ?_,fun i => ⟨⟨a.injective,(b i).surjective⟩,fun x y => ?_⟩⟩⟩
  · exact le_antisymm (u x y) ((v (f x) (f y)).trans_eq (congrArg₂ h (b i x) (b i y)))
  · have z : Function.LeftInverse g f := by
      intro x
      obtain ⟨y,rfl⟩ := e.1.2 x
      exact congrArg g (a y)
    exact z.injective
  · exact le_antisymm (v x y) ((u (g x) (g y)).trans_eq (congrArg₂ k (a x) (a y)))

def Reduct (s : Square r A c d e) := LIso (ordFix r e) (ordFix r c) s.upper1

def FourIso (s : Square r A c d e) : Prop :=
  (Reduct s ↔ LIso (ordFix r c) (ordFix r e) s.lower1) ∧
  (Reduct s ↔ LIso (ordFix r c) (ordFix r e) s.lower2) ∧
  (Reduct s ↔ LIso (ordFix r e) (ordFix r c) s.upper2)

theorem four_iso (s : Square r A c d e) : FourIso s := by
  have a := iso_pair _ _ _ _ s.ml1 s.mu1 s.lo11
  have b := iso_pair _ _ _ _ s.ml2 s.mu1 s.lo21
  have t := iso_pair _ _ _ _ s.ml1 s.mu2 s.lo12
  exact ⟨a.2.trans a.1.symm,b.2.trans b.1.symm,a.2.trans t.2.symm⟩

theorem reduct_iff (s : Square r A c d e) : Reduct s ↔ Recover A c ∧ c = d :=
  (iso_pair _ _ _ _ s.ml1 s.mu1 s.lo11).2.trans
    ⟨s.recover_of_inj,s.inj_of_recover⟩

def crispRes : Res Prop where
  mul := And
  imp := fun a b => a → b
  comm _ _ := propext ⟨fun ⟨ha, hb⟩ => ⟨hb, ha⟩, fun ⟨hb, ha⟩ => ⟨ha, hb⟩⟩
  assoc _ _ _ := propext ⟨fun ⟨⟨ha, hb⟩, hc⟩ => ⟨ha, hb, hc⟩, fun ⟨ha, hb, hc⟩ => ⟨⟨ha, hb⟩, hc⟩⟩
  unit a := propext ⟨fun h => h.1, fun h => ⟨h, (le_top : a ≤ ⊤) h⟩⟩
  adj := ⟨fun h ha hb => h ⟨ha, hb⟩, fun h ⟨ha, hb⟩ => h ha hb⟩

theorem cr_dn : DoubleNeg crispRes := fun _ =>
  propext ⟨fun h => Classical.byContradiction fun ha =>
      (bot_le : (⊥ : Prop) ≤ False) (h fun x => False.elim (ha x)),
    fun ha hna => hna ha⟩

theorem cr_iInf_iff {ι : Type} (f : ι → Prop) : (⨅ i, f i) ↔ ∀ i, f i :=
  ⟨fun h i => iInf_le f i h,
   fun h => (le_iInf fun i (_ : True) => h i : True ≤ ⨅ i, f i) True.intro⟩

theorem cr_toF_iff {α β : Type} (p : α → β → Prop) (m : α → Prop) (y : β) :
    toF crispRes p m y ↔ ∀ x, m x → p x y :=
  cr_iInf_iff (fun x => m x → p x y)

theorem cr_backF_iff {α β : Type} (p : α → β → Prop) (l : β → Prop) (x : α) :
    backF crispRes p l x ↔ ∀ y, l y → p x y :=
  cr_iInf_iff (fun y => l y → p x y)

theorem cr_toF_eq_iff {α β : Type} (p : α → β → Prop) (A : Set α) (μ : α → Prop) (μ' : A → Prop) :
    toF crispRes p μ = toF crispRes (fun x : A => p x.val) μ' ↔
      ∀ y, (∀ x, μ x → p x y) ↔ (∀ x : A, μ' x → p x.val y) :=
  ⟨fun h y => (cr_toF_iff p μ y).symm.trans
      ((Iff.intro (congrFun h y).mp (congrFun h y).mpr).trans
        (cr_toF_iff (fun x : A => p x.val) μ' y)),
   fun h => funext fun y => propext
      ((cr_toF_iff p μ y).trans ((h y).trans (cr_toF_iff (fun x : A => p x.val) μ' y).symm))⟩

theorem cr_backF_eq_iff {α β : Type} (p : α → β → Prop) (B : Set β) (l₀ : β → Prop) (l : B → Prop) :
    backF crispRes p l₀ = backF crispRes (fun x (y : B) => p x y.val) l ↔
      ∀ x, (∀ y, l₀ y → p x y) ↔ (∀ y : B, l y → p x y.val) :=
  ⟨fun h x => (cr_backF_iff p l₀ x).symm.trans
      ((Iff.intro (congrFun h x).mp (congrFun h x).mpr).trans
        (cr_backF_iff (fun x (y : B) => p x y.val) l x)),
   fun h => funext fun x => propext
      ((cr_backF_iff p l₀ x).trans ((h x).trans (cr_backF_iff (fun x (y : B) => p x y.val) l x).symm))⟩

theorem cr_dense_iff_btwn (A : Set ℚ) :
    Dense A ↔ ∀ a b : ℚ, a < b → ∃ x ∈ A, a < x ∧ x < b := by
  constructor
  · intro hA a b hab
    have hε : (0 : ℝ) < ((b : ℝ) - (a : ℝ)) / 2 := by
      have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
      linarith
    rcases Metric.mem_closure_iff.mp (hA ((a + b) / 2)) (((b : ℝ) - (a : ℝ)) / 2) hε with
      ⟨x, hxA, hdist⟩
    rw [Rat.dist_eq, abs_lt] at hdist
    rcases hdist with ⟨hdist1, hdist2⟩
    have hc : (((a + b) / 2 : ℚ) : ℝ) = ((a : ℝ) + (b : ℝ)) / 2 := by
      push_cast; ring
    have hax : (a : ℝ) < (x : ℝ) := by linarith
    have hxb : (x : ℝ) < (b : ℝ) := by linarith
    exact ⟨x, hxA, by exact_mod_cast hax, by exact_mod_cast hxb⟩
  · intro h x
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases exists_rat_btwn hε with ⟨δ, hδ0, hδε⟩
    have hδ : (0 : ℚ) < δ := by exact_mod_cast hδ0
    rcases h x (x + δ) (by linarith) with ⟨y, hyA, hxy, hyxd⟩
    refine ⟨y, hyA, ?_⟩
    rw [Rat.dist_eq, abs_lt]
    have h1 : (x : ℝ) < (y : ℝ) := by exact_mod_cast hxy
    have h2 : (y : ℝ) < (x : ℝ) + (δ : ℝ) := by exact_mod_cast hyxd
    exact ⟨by linarith, by linarith⟩

theorem cr_dense_left (A : Set ℚ) :
    XRedF crispRes ((· ≤ ·) : ℚ → ℚ → Prop) A ↔ Dense A := by
  rw [cr_dense_iff_btwn]
  constructor
  · intro hRed a b hab
    let c : ℚ := (a + b) / 2
    have hac : a < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    rcases hRed (fun x => x = c) with ⟨μ', hμ'⟩
    have hEq := (cr_toF_eq_iff ((· ≤ ·) : ℚ → ℚ → Prop) A (fun x => x = c) μ').mp hμ'
    have hc : ∀ x : A, μ' x → x.val ≤ c :=
      (hEq c).mp (fun _ hx => le_of_eq hx)
    have hna : ¬ (∀ x : A, μ' x → x.val ≤ a) := by
      intro h
      have hca : c ≤ a := ((hEq a).mpr h) c rfl
      linarith
    have hex : ∃ x : A, μ' x ∧ a < x.val := by
      by_contra h
      apply hna
      intro x hμx
      by_contra hlt
      exact h ⟨x, hμx, not_le.mp hlt⟩
    rcases hex with ⟨x, hμx, hax⟩
    exact ⟨x.val, x.property, hax, lt_of_le_of_lt (hc x hμx) hcb⟩
  · intro hbtwn μ
    refine ⟨fun x : A => ∃ z : ℚ, μ z ∧ x.val ≤ z, ?_⟩
    apply (cr_toF_eq_iff ((· ≤ ·) : ℚ → ℚ → Prop) A μ _).mpr
    intro y
    constructor
    · rintro h x ⟨z, hμz, hxz⟩
      exact le_trans hxz (h z hμz)
    · intro h z hμz
      by_contra hzy
      rcases hbtwn y z (not_le.mp hzy) with ⟨a, haA, hya, haz⟩
      have hay : a ≤ y := h ⟨a, haA⟩ ⟨z, hμz, le_of_lt haz⟩
      linarith

theorem cr_dense_right (B : Set ℚ) :
    YRedF crispRes ((· ≤ ·) : ℚ → ℚ → Prop) B ↔ Dense B := by
  rw [cr_dense_iff_btwn]
  constructor
  · intro hRed a b hab
    let c : ℚ := (a + b) / 2
    have hac : a < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    rcases hRed (fun y => y = c) with ⟨l, hl⟩
    have hEq := (cr_backF_eq_iff ((· ≤ ·) : ℚ → ℚ → Prop) B (fun y => y = c) l).mp hl
    have hc : ∀ y : B, l y → c ≤ y.val :=
      (hEq c).mp (fun _ hy => le_of_eq hy.symm)
    have hnb : ¬ (∀ y : B, l y → b ≤ y.val) := by
      intro h
      have hbc : b ≤ c := ((hEq b).mpr h) c rfl
      linarith
    have hex : ∃ y : B, l y ∧ y.val < b := by
      by_contra h
      apply hnb
      intro y hly
      by_contra hlt
      exact h ⟨y, hly, not_le.mp hlt⟩
    rcases hex with ⟨y, hly, hyb⟩
    exact ⟨y.val, y.property, lt_of_lt_of_le hac (hc y hly), hyb⟩
  · intro hbtwn l₀
    refine ⟨fun y : B => ∃ z : ℚ, l₀ z ∧ z ≤ y.val, ?_⟩
    apply (cr_backF_eq_iff ((· ≤ ·) : ℚ → ℚ → Prop) B l₀ _).mpr
    intro x
    constructor
    · rintro h y ⟨z, hlz, hzy⟩
      exact le_trans (h z hlz) hzy
    · intro h z hlz
      by_contra hxz
      rcases hbtwn z x (not_le.mp hxz) with ⟨b, hbB, hzb, hbx⟩
      have hxb : x ≤ b := h ⟨b, hbB⟩ ⟨z, hlz, le_of_lt hzb⟩
      linarith

theorem cr_dense (A B : Set ℚ) :
  (XRedF crispRes ((· ≤ ·) : ℚ → ℚ → Prop) A ∧ YRedF crispRes ((· ≤ ·) : ℚ → ℚ → Prop) B) ↔
  Dense A ∧ Dense B :=
  ⟨fun ⟨hA, hB⟩ => ⟨(cr_dense_left A).mp hA, (cr_dense_right B).mp hB⟩,
   fun ⟨hA, hB⟩ => ⟨(cr_dense_left A).mpr hA, (cr_dense_right B).mpr hB⟩⟩

theorem cr_base (X : Type) [TopologicalSpace X] (A : Set {s : Set X // IsClosed s}) :
  YRedF crispRes (fun x (s : {s : Set X // IsClosed s}) => x ∈ s.val) A ↔
  ∀ s : {s : Set X // IsClosed s}, ∃ g : Set {s : Set X // IsClosed s},
    g ⊆ A ∧ s.val = ⋂ t ∈ g, t.val := by
  constructor
  · intro hRed s
    rcases hRed (fun t => t = s) with ⟨l, hl⟩
    have hl' := (cr_backF_eq_iff (fun x (t : {s : Set X // IsClosed s}) => x ∈ t.val) A
      (fun t => t = s) l).mp hl
    refine ⟨{t | ∃ ht : t ∈ A, l ⟨t, ht⟩}, ?_, ?_⟩
    · rintro _ ⟨ht, _⟩
      exact ht
    · ext x
      simp only [Set.mem_iInter]
      constructor
      · rintro hxs t ⟨ht, hlt⟩
        exact ((hl' x).mp (fun u hu => by rw [hu]; exact hxs)) ⟨t, ht⟩ hlt
      · intro hx
        exact ((hl' x).mpr (fun y hly => hx y.val ⟨y.property, hly⟩)) s rfl
  · intro hbase l₀
    refine ⟨fun y => ∀ z, (∀ u, l₀ u → z ∈ u.val) → z ∈ y.val.val, ?_⟩
    apply (cr_backF_eq_iff (fun x (s : {s : Set X // IsClosed s}) => x ∈ s.val) A l₀ _).mpr
    intro x
    constructor
    · intro hx y hly
      exact hly x hx
    · intro hx s hls
      rcases hbase s with ⟨g, hgA, hsg⟩
      rw [hsg]
      simp only [Set.mem_iInter]
      intro t htg
      apply hx ⟨t, hgA htg⟩
      intro z hz
      have hzs : z ∈ s.val := hz s hls
      rw [hsg] at hzs
      simp only [Set.mem_iInter] at hzs
      exact hzs t htg

theorem image_below {j : W → W → L} {f' : W → V} {g' : V → W}
    (a : EAdj r h k f g) (b : EAdj r j k f' g')
    (z : ∀ x, ∃ w, f x = f' w) (y : V) : k (f (g y)) (f' (g' y)) = ⊤ := by
  obtain ⟨w,hw⟩ := z (g y)
  have s : j w (g' y) = ⊤ := by rw [← b.law, ← hw, a.counit]
  exact eq_top_iff.mpr (by rw [hw]; exact s.symm.le.trans (b.forward _ _))

theorem image_iff {j : W → W → L} {f' : W → V} {g' : V → W}
    (a : EAdj r h k f g) (b : EAdj r j k f' g')
    (u : ∀ w, ∃ x, f' w = f x) :
    (∀ x, ∃ w, f x = f' w) ↔ f ∘ g = f' ∘ g' := by
  constructor
  · intro z
    exact funext fun y => a.right.2.2 _ _ (image_below a b z y) (image_below b a u y)
  · intro p x
    exact ⟨g' (f x),(a.fgf x).symm.trans (congrFun p (f x))⟩

theorem image_point {j : W → W → L} {f' : W → V} {g' : V → W} (b : EAdj r j k f' g') :
    (∀ x, ∃ w, f x = f' w) ↔ ∀ x, f x = f' (g' (f x)) := by
  refine ⟨fun p x => ?_,fun p x => ⟨_,p x⟩⟩
  obtain ⟨w,hw⟩ := p x
  rw [hw, b.fgf]

theorem image_recover {f : (X → L) → V} {g : V → X → L} {f' : (A → L) → V}
    (a : EAdj r (subL r) k f g)
    (b : EAdj r (subL r) k f' (fun l => cutL A (g l)))
    (q : ∀ m, f' m = f (padL A m)) :
    (∀ x, ∃ w, f x = f' w) ↔ Recover A (g ∘ f) := by
  rw [image_point b]
  constructor
  · intro t x
    have u := t x.val
    change f x.val = f' (cutL A ((g ∘ f) x.val)) at u
    rw [x.property,q] at u
    exact (congrArg g u.symm).trans x.property
  · intro t x
    have z : g (f (padL A (cutL A (g (f x))))) = g (f x) :=
      t ⟨g (f x),a.gfg (f x)⟩
    rw [q]
    exact (a.fgf x).symm.trans ((congrArg f z.symm).trans (a.fgf _))

theorem xF_iff (r : Res L) (p : X → Y → L) (A : Set X) :
    XRedF r p A ↔ toF r p ∘ backF r p =
      toF r (fun x : A => p x.val) ∘ backF r (fun x : A => p x.val) :=
  image_iff (adjF r p) (adjF r (fun x : A => p x.val)) (fun m => ⟨_,toF_pad r p A m⟩)

theorem xK_iff (r : Res L) (p : X → Y → L) (A : Set X) :
    XRedK r p A ↔ toK r p ∘ backK r p =
      toK r (fun x : A => p x.val) ∘ backK r (fun x : A => p x.val) :=
  image_iff (adjK r p) (adjK r (fun x : A => p x.val)) (fun m => ⟨_,toK_pad r p A m⟩)

theorem xF_rec (r : Res L) (p : X → Y → L) (A : Set X) :
    XRedF r p A ↔ Recover A (clF r p) :=
  image_recover (adjF r p) (A:=A) (adjF r (fun x : A => p x.val)) (toF_pad r p A)

theorem xK_rec (r : Res L) (p : X → Y → L) (A : Set X) :
    XRedK r p A ↔ Recover A (clK r p) :=
  image_recover (adjK r p) (A:=A) (adjK r (fun x : A => p x.val)) (toK_pad r p A)

theorem EAdj.dual (a : EAdj r h k f g) :
    EAdj r (fun x y => k y x) (fun x y => h y x) g f :=
  ⟨fx_ord_dual r k a.right,fx_ord_dual r h a.left,fun x y => (a.law y x).symm⟩

theorem y_image {j : W → W → L} {f' : U → W} {g' : W → U}
    (a : EAdj r h k f g) (b : EAdj r h j f' g') (p : ∀ w, g (f (g' w)) = g' w) :
    (∀ y, ∃ w, g y = g' w) ↔ g ∘ f = g' ∘ f' :=
  image_iff a.dual b.dual (fun w => ⟨_,(p w).symm⟩)

theorem yF_iff (r : Res L) (p : X → Y → L) (B : Set Y) :
    YRedF r p B ↔ clF r p = clF r (fun x (y : B) => p x y.val) := by
  let q := fun x (y : B) => p x y.val
  apply y_image (adjF r p) (adjF r q)
  intro w
  have a := (cl_dominates (clF_closed r p) (clF_closed r q) (ct_clF_le r p B) (backF r q w)).1
  have z : clF r q (backF r q w) = backF r q w := (adjF r q).gfg w
  rw [z] at a
  exact a

theorem yK_iff (r : Res L) (p : X → Y → L) (B : Set Y) :
    YRedK r p B ↔ clK r p = clK r (fun x (y : B) => p x y.val) := by
  let q := fun x (y : B) => p x y.val
  apply y_image (adjK r p) (adjK r q)
  intro w
  have a := (cl_dominates (clK_closed r p) (clK_closed r q) (ct_clK_le r p B) (backK r q w)).1
  have z : clK r q (backK r q w) = backK r q w := (adjK r q).gfg w
  rw [z] at a
  exact a

def claim_3 : Prop := ∀ {L X Y : Type} [CompleteLattice L] (r : Res L)
  (p : X → Y → L) (A : Set X) (B : Set Y), FourIso (squareF r p A B)

theorem prove_claim_3 : claim_3 := fun {_ _ _} _ _ _ _ _ => four_iso _

def claim_4 : Prop := ∀ {L X Y : Type} [CompleteLattice L] (r : Res L)
  (p : X → Y → L) (A : Set X) (B : Set Y),
  (XRedF r p A ↔ toF r p ∘ backF r p =
    toF r (fun x : A => p x.val) ∘ backF r (fun x : A => p x.val)) ∧
  (YRedF r p B ↔ clF r p = clF r (fun x (y : B) => p x y.val))

theorem prove_claim_4 : claim_4 := by
  intro L X Y _ r p A B
  exact ⟨xF_iff r p A, yF_iff r p B⟩

def claim_5 : Prop := ∀ {L X Y : Type} [CompleteLattice L] (r : Res L)
  (p : X → Y → L) (A : Set X) (B : Set Y),
  Reduct (squareF r p A B) ↔ XRedF r p A ∧ YRedF r p B

theorem prove_claim_5 : claim_5 := by
  intro L X Y _ r p A B
  rw [reduct_iff, xF_rec, yF_iff]

def claim_6 : Prop := ∀ {L X Y : Type} [CompleteLattice L] (r : Res L)
  (p : X → Y → L) (A : Set X) (B : Set Y),
  (∀ m, toK r (fun x (y : B) => p x y.val) m = cutL B (toK r p m)) ∧
  (∀ l, cutL A (backK r p l) = backK r (fun x : A => p x.val) l) ∧
  ∀ z, toK r (fun x : A => p x.val) z = toK r p (padL A z)

theorem prove_claim_6 : claim_6 := by
  intro L X Y _ r p A B
  exact ⟨fun _ => rfl,fun _ => rfl,toK_pad r p A⟩

theorem direct_pad (A : Set X) (m : A → L) : directL Subtype.val m = padL A m := by
  funext x
  refine le_antisymm (iSup_le fun z => ?_) ?_
  · obtain ⟨z,rfl⟩ := z
    exact (congrFun (cut_pad A m) z).symm.le
  · by_cases h : x ∈ A
    · simp only [padL,dite_eq_left h]
      exact le_iSup (fun z : {z : A // z.val = x} => m z.val) ⟨⟨x,h⟩,rfl⟩
    · simp [padL,h]

theorem direct_id (m : X → L) : directL id m = m := by
  funext x
  exact le_antisymm (iSup_le fun z => (congrArg m z.property).le)
    (le_iSup (fun z : {z // id z = x} => m z.val) ⟨x,rfl⟩)

def fcols (p : X → Y → L) (B : Set Y) := fun x (y : B) => p x y.val
def frows (p : X → Y → L) (A : Set X) := fun x : A => p x.val

def inclCols (r : Res L) (p : X → Y → L) (B : Set Y)
    (z : Fixed (clK r (fcols p B))) : Fixed (clK r p) :=
  ⟨z.val, by
    have t := (cl_dominates (clK_closed r p) (clK_closed r (fcols p B)) (ct_clK_le r p B) z.val).1
    rw [z.property] at t
    exact t⟩

noncomputable def projectCols (r : Res L) (p : X → Y → L) (B : Set Y)
    (z : Fixed (clK r p)) : Fixed (clK r (fcols p B)) :=
  corestrict _ _ (clK_closed r _) z.val

noncomputable def inclRows (r : Res L) (p : X → Y → L) (A : Set X)
    (z : Fixed (clK r (frows p A))) : Fixed (clK r p) :=
  corestrict _ _ (clK_closed r _) (padL A z.val)

def projectRows (r : Res L) (p : X → Y → L) (A : Set X)
    (z : Fixed (clK r p)) : Fixed (clK r (frows p A)) :=
  ⟨cutL A z.val,(clK_pad r p A _).trans (pad_section (clK_closed r p) A z.val z.property)⟩

theorem rows_section (r : Res L) (p : X → Y → L) (A : Set X) (z : Fixed (clK r (frows p A))) :
    projectRows r p A (inclRows r p A z) = z :=
  Subtype.ext ((clK_pad r p A _).symm.trans z.property)

theorem rows_iso (r : Res L) (p : X → Y → L) (A : Set X) (x y : Fixed (clK r (frows p A))) :
    subL r x.val y.val = subL r (inclRows r p A x).val (inclRows r p A y).val := by
  apply le_antisymm
  · exact (lmpad r A x.val y.val).trans ((clK_closed r p).1 _ _)
  · have z := lmcut r A (inclRows r p A x).val (inclRows r p A y).val
    change _ ≤ subL r (projectRows r p A (inclRows r p A x)).val
      (projectRows r p A (inclRows r p A y)).val at z
    rwa [rows_section,rows_section] at z

def claim_7 : Prop := ∀ {L X Y : Type} [CompleteLattice L] (r : Res L)
  (p : X → Y → L) (A : Set X) (B : Set Y),
  (∀ m, clK r (fcols p B) m = m → clK r p m = m) ∧
  (∀ z, (inclCols r p B z).val = z.val) ∧
  (∀ z, (inclRows r p A z).val = clK r p (directL Subtype.val z.val)) ∧
  (∀ x y, subL r x.val y.val = subL r (inclRows r p A x).val (inclRows r p A y).val) ∧
  (∀ z, (projectRows r p A z).val = cutL A z.val) ∧
  EAdj r (ordFix r (clK r p)) (ordFix r (clK r (fcols p B)))
    (projectCols r p B) (inclCols r p B) ∧
  EAdj r (ordFix r (clK r (frows p A))) (ordFix r (clK r p))
    (inclRows r p A) (projectRows r p A)

theorem prove_claim_7 : claim_7 := by
  intro L X Y _ r p A B
  refine ⟨fun m h => (inclCols r p B ⟨m,h⟩).property, fun _ => rfl, fun z => ?_,
    rows_iso r p A,fun _ => rfl,?_,?_⟩
  · rw [direct_pad]; rfl
  · exact ⟨incl_ord r _ (sub_ord r _) _,incl_ord r _ (sub_ord r _) _,
      fun x y => fixed_adj r _ (sub_ord r _) _ (clK_closed r _) x.val y⟩
  · refine ⟨incl_ord r _ (sub_ord r _) _,incl_ord r _ (sub_ord r _) _,fun x y => ?_⟩
    have z := direct_adj r (Subtype.val : A → X) x.val y.val
    rw [direct_pad] at z
    exact (fixed_adj r _ (sub_ord r _) _ (clK_closed r p) (padL A x.val) y).trans z

def claim_8 : Prop := ∀ {L X Y : Type} [CompleteLattice L] (r : Res L)
  (p : X → Y → L) (A : Set X) (B : Set Y),
  let s := squareK r p A B
  ∀ x, (cutL A (s.upper1 x).val = cutL A (s.upper2 x).val ∧
    cutL A (s.upper2 x).val = x.val) ∧ s.lower1 (s.upper1 x) = x ∧
    s.lower1 (s.upper2 x) = x ∧ s.lower2 (s.upper1 x) = x ∧ s.lower2 (s.upper2 x) = x

theorem prove_claim_8 : claim_8 := by
  intro L X Y _ r p A B s x
  exact ⟨⟨(s.rest1 x).trans (s.rest2 x).symm,s.rest2 x⟩,s.lo11 x,s.lo12 x,s.lo21 x,s.lo22 x⟩

def claim_9 : Prop := ∀ {L X Y : Type} [CompleteLattice L] (r : Res L)
  (p : X → Y → L) (A : Set X) (B : Set Y), FourIso (squareK r p A B)

theorem prove_claim_9 : claim_9 := by
  intro L X Y _ r p A B
  exact four_iso _

theorem rows_onto (r : Res L) (p : X → Y → L) (A : Set X) :
    Function.Surjective (inclRows r p A) ↔ Recover A (clK r p) := by
  constructor
  · intro h z
    obtain ⟨m,rfl⟩ := h z
    exact congrArg Subtype.val (congrArg (inclRows r p A) (rows_section r p A m))
  · exact fun h z => ⟨projectRows r p A z,Subtype.ext (h z)⟩

theorem cols_id (r : Res L) (p : X → Y → L) (B : Set Y) :
    (∀ x, (projectCols r p B x).val = x.val) ↔ clK r p = clK r (fcols p B) := by
  constructor
  · intro h
    funext m
    have a := h ⟨clK r p m,(clK_closed r p).2.2 m⟩
    exact a.symm.trans
      (cl_dominates (clK_closed r p) (clK_closed r (fcols p B)) (ct_clK_le r p B) m).2
  · intro h x
    change clK r (fcols p B) x.val = x.val
    rw [← h]
    exact x.property

def claim_10 : Prop := ∀ {L X Y : Type} [CompleteLattice L] (r : Res L)
  (p : X → Y → L) (A : Set X),
  (XRedK r p A ↔ ∀ m, toK r p m = toK r (frows p A) (cutL A (clK r p m))) ∧
  (XRedK r p A ↔ toK r p ∘ backK r p = toK r (frows p A) ∘ backK r (frows p A)) ∧
  (XRedK r p A ↔ Function.Surjective (inclRows r p A)) ∧
  (XRedK r p A ↔ LIso (ordFix r (clK r (frows p A))) (ordFix r (clK r p)) (inclRows r p A))

theorem prove_claim_10 : claim_10 := by
  intro L X Y _ r p A
  have t := (xK_rec r p A).trans (rows_onto r p A).symm
  have li : Function.LeftInverse (projectRows r p A) (inclRows r p A) := rows_section r p A
  exact ⟨image_point (f:=toK r p) (adjK r (frows p A)),xK_iff r p A,t,
    t.trans ⟨fun h => ⟨⟨li.injective,h⟩,rows_iso r p A⟩,fun h => h.1.2⟩⟩

def claim_11 : Prop := ∀ {L X Y : Type} [CompleteLattice L] (r : Res L)
  (p : X → Y → L) (B : Set Y),
  (YRedK r p B ↔ ∀ l, backK r p l = backK r (fcols p B) (cutL B (toK r p (backK r p l)))) ∧
  (YRedK r p B ↔ clK r p = clK r (fcols p B)) ∧
  (YRedK r p B ↔ ∀ x, (projectCols r p B x).val = x.val) ∧
  (YRedK r p B ↔ {x | clK r p x = x} = {x | clK r (fcols p B) x = x})

theorem prove_claim_11 : claim_11 := by
  intro L X Y _ r p B
  have a := (yK_iff r p B).trans (cols_id r p B).symm
  refine ⟨image_point (f:=backK r p) (adjK r (fcols p B)).dual,yK_iff r p B,a,?_⟩
  constructor
  · intro h
    have t : clK r p = clK r (fcols p B) := (yK_iff _ _ _).mp h
    rw [t]
  · intro h
    apply a.mpr
    intro x
    have t : x.val ∈ {x | clK r p x = x} := x.property
    rw [h] at t
    exact t

def claim_12 : Prop := ∀ {L X Y : Type} [CompleteLattice L] (r : Res L)
  (p : X → Y → L) (A : Set X) (B : Set Y),
  Reduct (squareK r p A B) ↔ XRedK r p A ∧ YRedK r p B

theorem prove_claim_12 : claim_12 := by
  intro L X Y _ r p A B
  rw [reduct_iff, xK_rec, yK_iff]

def negP (r : Res L) (p : X → Y → L) (x : X) (y : Y) := negL r (p x y)

theorem neg_to (r : Res L) (dn : DoubleNeg r) (p : X → Y → L) (m : X → L) (y : Y) :
    toK r (negP r p) m y = negL r (toF r p m y) := by
  suffices h : negL r (toK r (negP r p) m y) = toF r p m y by
    rw [← h,dn]
  unfold negL toK toF negP
  rw [res_sup]
  exact iInf_congr fun x => by rw [res_curry]; exact congrArg (r.imp (m x)) (dn _)

theorem neg_back (r : Res L) (dn : DoubleNeg r) (p : X → Y → L) (l : Y → L) :
    backK r (negP r p) l = backF r p (fun y => negL r (l y)) := by
  funext x
  apply iInf_congr
  intro y
  change r.imp (negL r (p x y)) (l y) = r.imp (negL r (l y)) (p x y)
  exact (congrArg (r.imp (negL r (p x y))) (dn (l y)).symm).trans
    ((res_comm r _ _ ⊥).trans (congrArg (r.imp (negL r (l y))) (dn (p x y))))

theorem neg_cl (r : Res L) (dn : DoubleNeg r) (p : X → Y → L) :
    clK r (negP r p) = clF r p := by
  funext m
  change backK r _ _ = backF r _ _
  rw [neg_back r dn]
  exact congrArg (backF r p) (funext fun y => by rw [neg_to r dn,dn])

def AllRep (r : Res L) := ∀ (U : Type) (h : U → U → L), CompleteLOrd r h →
  ∃ (X Y : Type) (p : X → Y → L) (e : U → Fixed (clK r p)),
    LIso h (ordFix r (clK r p)) e

def claim_13 : Prop := ∀ {L : Type} [CompleteLattice L] (r : Res L), AllRep r ↔ DoubleNeg r

theorem prove_claim_13 : claim_13 := by
  intro L _ r
  constructor
  · intro w
    have a := op_complete r
    obtain ⟨X,Y,p,e,t⟩ := w L _ ⟨a.1,a.2,(sup_iff_inf r _ a.1).mp a.2⟩
    exact rep_forces_dn r p e t
  · intro d U h s
    refine ⟨U,U,negP r h,?_⟩
    rw [neg_cl r d]
    obtain ⟨e,t,_⟩ := yf_rep r h s.1 s.2.1
    exact ⟨e,t⟩

def KImpliesF (r : Res L) := ∀ (X Y : Type) (p : X → Y → L) (A : Set X) (B : Set Y),
    Reduct (squareK r (negP r p) A B) → Reduct (squareF r p A B)
def KEquivF (r : Res L) := ∀ (X Y : Type) (p : X → Y → L) (A : Set X) (B : Set Y),
    Reduct (squareK r (negP r p) A B) ↔ Reduct (squareF r p A B)

def claim_14 : Prop := ∀ {L : Type} [CompleteLattice L] (r : Res L),
  (DoubleNeg r ↔ KEquivF r) ∧ (KEquivF r ↔ KImpliesF r) ∧ (KImpliesF r ↔ DoubleNeg r)

theorem prove_claim_14 : claim_14 := by
  intro L _ r
  have f : DoubleNeg r → KEquivF r := by
    intro h X Y p A B
    rw [reduct_iff,reduct_iff,neg_cl r h]
    change (_ ∧ _ = clK r (negP r (fcols p B))) ↔ _
    rw [neg_cl r h]
    rfl
  have g : KEquivF r → KImpliesF r := fun t X Y p A B => (t X Y p A B).mp
  have j : KImpliesF r → DoubleNeg r := by
    intro t
    apply rev59 r
    intro X Y p A B v
    exact (prove_claim_5 r p A B).mp
      (t X Y p A B ((prove_claim_12 r (negP r p) A B).mpr v))
  exact ⟨⟨f,j ∘ g⟩,⟨g,f ∘ j⟩,⟨j,g ∘ f⟩⟩

noncomputable def compareAll {U V : Type} (f g : U → V) (xs : List U) : Bool :=
  xs.all fun x => decide (f x = g x)

theorem compareAll_iff {U V : Type} (f g : U → V) (xs : List U) (h : ∀ x, x ∈ xs) :
    compareAll f g xs = true ↔ f = g := by
  simp only [compareAll,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun a => funext fun x => a x (h x), fun a x _ => congrFun a x⟩

noncomputable def algF (r : Res L) (p : X → Y → L) (A : Set X) (B : Set Y)
    (ms : List (X → L)) (ls : List (Y → L)) : Bool :=
  compareAll (clF r p) (clF r (fcols p B)) ms &&
  compareAll (toF r p ∘ backF r p) (toF r (frows p A) ∘ backF r (frows p A)) ls

noncomputable def algK (r : Res L) (p : X → Y → L) (A : Set X) (B : Set Y)
    (ms : List (X → L)) (ls : List (Y → L)) : Bool :=
  compareAll (clK r p) (clK r (fcols p B)) ms &&
  compareAll (toK r p ∘ backK r p) (toK r (frows p A) ∘ backK r (frows p A)) ls

def claim_15 : Prop := ∀ {L X Y : Type} [CompleteLattice L] (r : Res L) (p : X → Y → L)
  (A : Set X) (B : Set Y),
  (((∀ m, clF r p m = clF r (fcols p B) m) ∧
    (∀ l, toF r p (backF r p l) = toF r (frows p A) (backF r (frows p A) l))) ↔
    Reduct (squareF r p A B)) ∧
  ∀ ms ls, (∀ m, m ∈ ms) → (∀ l, l ∈ ls) →
    (algF r p A B ms ls = true ↔ Reduct (squareF r p A B))

theorem prove_claim_15 : claim_15 := by
  intro L X Y _ r p A B
  have z := (prove_claim_5 r p A B).trans
    (and_comm.trans (and_congr (yF_iff r p B) (xF_iff r p A)))
  constructor
  · exact (and_congr (funext_iff.symm) (funext_iff.symm)).trans z.symm
  · intro ms ls hm hl
    rw [algF,Bool.and_eq_true,compareAll_iff _ _ _ hm,compareAll_iff _ _ _ hl]
    exact z.symm

def claim_16 : Prop := ∀ {L X Y : Type} [CompleteLattice L] (r : Res L) (p : X → Y → L)
  (A : Set X) (B : Set Y),
  (((∀ m, clK r p m = clK r (fcols p B) m) ∧
    (∀ l, toK r p (backK r p l) = toK r (frows p A) (backK r (frows p A) l))) ↔
    Reduct (squareK r p A B)) ∧
  ∀ ms ls, (∀ m, m ∈ ms) → (∀ l, l ∈ ls) →
    (algK r p A B ms ls = true ↔ Reduct (squareK r p A B))

theorem prove_claim_16 : claim_16 := by
  intro L X Y _ r p A B
  have z := (prove_claim_12 r p A B).trans
    (and_comm.trans (and_congr (yK_iff r p B) (xK_iff r p A)))
  constructor
  · exact (and_congr (funext_iff.symm) (funext_iff.symm)).trans z.symm
  · intro ms ls hm hl
    rw [algK,Bool.and_eq_true,compareAll_iff _ _ _ hm,compareAll_iff _ _ _ hl]
    exact z.symm

theorem ex7_top : (⊤ : Fin 3) = 2 := by
  apply le_antisymm
  · exact Nat.le_of_lt_succ (⊤ : Fin 3).isLt
  · exact le_top

theorem ex7_iInf_bool {β : Type} [CompleteLattice β] (f : Bool → β) :
    (⨅ b : Bool, f b) = f false ⊓ f true := by
  apply le_antisymm
  · exact le_inf (iInf_le f false) (iInf_le f true)
  · apply le_iInf
    intro b
    cases b with
    | false => exact inf_le_left
    | true => exact inf_le_right

theorem ex7_iInf_singleton {α β : Type} [CompleteLattice β] (a : α) (f : ({a} : Set α) → β) :
    (⨅ x : ({a} : Set α), f x) = f ⟨a, Set.mem_singleton a⟩ := by
  apply le_antisymm
  · exact iInf_le f ⟨a, Set.mem_singleton a⟩
  · apply le_iInf
    rintro ⟨x, hx⟩
    have hxa : x = a := Set.mem_singleton_iff.mp hx
    subst hxa
    exact le_rfl

def ex7Mul (a b : Fin 3) : Fin 3 :=
  ⟨a.val + b.val - 2, by
    have ha := a.isLt
    have hb := b.isLt
    omega⟩

def ex7Imp (a b : Fin 3) : Fin 3 :=
  ⟨min 2 (2 - a.val + b.val), Nat.lt_succ_of_le (min_le_left 2 (2 - a.val + b.val))⟩

noncomputable def ex7Res : Res (Fin 3) where
  mul := ex7Mul
  imp := ex7Imp
  comm := by
    intro a b
    apply Fin.ext
    change a.val + b.val - 2 = b.val + a.val - 2
    omega
  assoc := by
    intro a b c
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    change (a.val + b.val - 2) + c.val - 2 = a.val + (b.val + c.val - 2) - 2
    omega
  unit := by
    intro a
    rw [ex7_top]
    apply Fin.ext
    change a.val + 2 - 2 = a.val
    omega
  adj := by
    intro a b c
    have ha := a.isLt
    have hb := b.isLt
    change a.val + b.val - 2 ≤ c.val ↔ a.val ≤ min 2 (2 - b.val + c.val)
    rw [le_min_iff]
    constructor
    · intro h
      exact ⟨by omega, by omega⟩
    · rintro ⟨_, h⟩
      omega

theorem ex7_inf_of_le {a b : Fin 3} (h : a ≤ b) : a ⊓ b = a :=
  le_antisymm inf_le_left (le_inf le_rfl h)

theorem ex7_inf_of_ge {a b : Fin 3} (h : b ≤ a) : a ⊓ b = b :=
  le_antisymm inf_le_right (le_inf h le_rfl)

theorem ex7_inf_2_2 : (2 : Fin 3) ⊓ 2 = 2 := ex7_inf_of_le le_rfl
theorem ex7_inf_1_2 : (1 : Fin 3) ⊓ 2 = 1 := ex7_inf_of_le (Nat.le_succ 1)
theorem ex7_inf_2_1 : (2 : Fin 3) ⊓ 1 = 1 := ex7_inf_of_ge (Nat.le_succ 1)

theorem ex7_imp_eq_two {a b : Fin 3} (h : a ≤ b) : ex7Res.imp a b = 2 := by
  apply Fin.ext
  have ha := a.isLt
  have hab : a.val ≤ b.val := h
  change min 2 (2 - a.val + b.val) = 2
  exact le_antisymm (min_le_left 2 (2 - a.val + b.val)) (le_min_iff.mpr ⟨le_rfl, by omega⟩)

theorem ex7_imp_two (a : Fin 3) : ex7Res.imp a 2 = 2 :=
  ex7_imp_eq_two (Nat.le_of_lt_succ a.isLt)

theorem ex7_imp_2_2 : ex7Res.imp 2 2 = 2 := ex7_imp_eq_two le_rfl
theorem ex7_imp_0_1 : ex7Res.imp 0 1 = 2 := ex7_imp_eq_two (Nat.zero_le 1)
theorem ex7_imp_0_2 : ex7Res.imp 0 2 = 2 := ex7_imp_eq_two (Nat.zero_le 2)
theorem ex7_imp_1_1 : ex7Res.imp 1 1 = 2 := ex7_imp_eq_two le_rfl
theorem ex7_imp_1_2 : ex7Res.imp 1 2 = 2 := ex7_imp_eq_two (Nat.le_succ 1)

theorem ex7_imp_2_1 : ex7Res.imp 2 1 = 1 := by
  apply Fin.ext
  change min 2 1 = 1
  exact le_antisymm (min_le_right 2 1) (le_min_iff.mpr ⟨Nat.le_succ 1, le_rfl⟩)

def ex7Phi : Bool → Bool → Fin 3
  | false, false => 2
  | false, true  => 1
  | true,  false => 1
  | true,  true  => 2

def ex7Y1 : Set Bool := {false}

def ex7y1 : ex7Y1 := ⟨false, Set.mem_singleton false⟩

def ex7PhiY1 (x : Bool) (y : ex7Y1) : Fin 3 := ex7Phi x y.val

def ex7Vec (a b : Fin 3) : Bool → Fin 3
  | false => a
  | true  => b

def ex7Vec1 (a : Fin 3) : ex7Y1 → Fin 3 := fun _ => a

def ex7Mu : Bool → Fin 3 := ex7Vec 2 0
def ex7Mu2 : Bool → Fin 3 := ex7Vec 0 2

theorem ex7_iInf_y1 {β : Type} [CompleteLattice β] (f : ex7Y1 → β) :
    (⨅ y : ex7Y1, f y) = f ex7y1 :=
  ex7_iInf_singleton false f

theorem ex7_funext_bool {f g : Bool → Fin 3} (h0 : f false = g false) (h1 : f true = g true) :
    f = g := by
  funext b
  cases b with
  | false => exact h0
  | true => exact h1

theorem ex7_funext_y1 {f g : ex7Y1 → Fin 3} (h0 : f ex7y1 = g ex7y1) :
    f = g := by
  funext ⟨y, hy⟩
  have hy0 : y = false := Set.mem_singleton_iff.mp hy
  subst hy0
  exact h0

theorem ex7_toF_eq (m : Bool → Fin 3) (y : Bool) :
    toF ex7Res ex7Phi m y =
      ex7Res.imp (m false) (ex7Phi false y) ⊓ ex7Res.imp (m true) (ex7Phi true y) :=
  ex7_iInf_bool (fun x => ex7Res.imp (m x) (ex7Phi x y))

theorem ex7_backF_eq (l : Bool → Fin 3) (x : Bool) :
    backF ex7Res ex7Phi l x =
      ex7Res.imp (l false) (ex7Phi x false) ⊓ ex7Res.imp (l true) (ex7Phi x true) :=
  ex7_iInf_bool (fun y => ex7Res.imp (l y) (ex7Phi x y))

theorem ex7_toF_y1_eq (m : Bool → Fin 3) (y : ex7Y1) :
    toF ex7Res ex7PhiY1 m y =
      ex7Res.imp (m false) (ex7PhiY1 false y) ⊓ ex7Res.imp (m true) (ex7PhiY1 true y) :=
  ex7_iInf_bool (fun x => ex7Res.imp (m x) (ex7PhiY1 x y))

theorem ex7_backF_y1_eq (l : ex7Y1 → Fin 3) (x : Bool) :
    backF ex7Res ex7PhiY1 l x = ex7Res.imp (l ex7y1) (ex7PhiY1 x ex7y1) :=
  ex7_iInf_y1 (fun y => ex7Res.imp (l y) (ex7PhiY1 x y))

theorem ex7_toF_mu_y1_step :
    toF ex7Res ex7Phi ex7Mu false = ex7Res.imp 2 2 ⊓ ex7Res.imp 0 1 :=
  ex7_toF_eq ex7Mu false

theorem ex7_toF_mu_y1 : toF ex7Res ex7Phi ex7Mu false = 2 := by
  calc
    toF ex7Res ex7Phi ex7Mu false = ex7Res.imp 2 2 ⊓ ex7Res.imp 0 1 := ex7_toF_mu_y1_step
    _ = (2 : Fin 3) ⊓ 2 := by rw [ex7_imp_2_2, ex7_imp_0_1]
    _ = 2 := ex7_inf_2_2

theorem ex7_toF_mu_y2_step :
    toF ex7Res ex7Phi ex7Mu true = ex7Res.imp 2 1 ⊓ ex7Res.imp 0 2 :=
  ex7_toF_eq ex7Mu true

theorem ex7_toF_mu_y2 : toF ex7Res ex7Phi ex7Mu true = 1 := by
  calc
    toF ex7Res ex7Phi ex7Mu true = ex7Res.imp 2 1 ⊓ ex7Res.imp 0 2 := ex7_toF_mu_y2_step
    _ = (1 : Fin 3) ⊓ 2 := by rw [ex7_imp_2_1, ex7_imp_0_2]
    _ = 1 := ex7_inf_1_2

theorem ex7_toF_mu : toF ex7Res ex7Phi ex7Mu = ex7Vec 2 1 :=
  ex7_funext_bool ex7_toF_mu_y1 ex7_toF_mu_y2

theorem ex7_backF_mu_x1_step :
    backF ex7Res ex7Phi (ex7Vec 2 1) false = ex7Res.imp 2 2 ⊓ ex7Res.imp 1 1 :=
  ex7_backF_eq (ex7Vec 2 1) false

theorem ex7_backF_mu_x1 : backF ex7Res ex7Phi (ex7Vec 2 1) false = 2 := by
  calc
    backF ex7Res ex7Phi (ex7Vec 2 1) false = ex7Res.imp 2 2 ⊓ ex7Res.imp 1 1 :=
      ex7_backF_mu_x1_step
    _ = (2 : Fin 3) ⊓ 2 := by rw [ex7_imp_2_2, ex7_imp_1_1]
    _ = 2 := ex7_inf_2_2

theorem ex7_backF_mu_x2_step :
    backF ex7Res ex7Phi (ex7Vec 2 1) true = ex7Res.imp 2 1 ⊓ ex7Res.imp 1 2 :=
  ex7_backF_eq (ex7Vec 2 1) true

theorem ex7_backF_mu_x2 : backF ex7Res ex7Phi (ex7Vec 2 1) true = 1 := by
  calc
    backF ex7Res ex7Phi (ex7Vec 2 1) true = ex7Res.imp 2 1 ⊓ ex7Res.imp 1 2 :=
      ex7_backF_mu_x2_step
    _ = (1 : Fin 3) ⊓ 2 := by rw [ex7_imp_2_1, ex7_imp_1_2]
    _ = 1 := ex7_inf_1_2

theorem ex7_backF_mu : backF ex7Res ex7Phi (ex7Vec 2 1) = ex7Vec 2 1 :=
  ex7_funext_bool ex7_backF_mu_x1 ex7_backF_mu_x2

theorem ex7_clF_mu : clF ex7Res ex7Phi ex7Mu = ex7Vec 2 1 := by
  calc
    clF ex7Res ex7Phi ex7Mu = backF ex7Res ex7Phi (toF ex7Res ex7Phi ex7Mu) := rfl
    _ = backF ex7Res ex7Phi (ex7Vec 2 1) := by rw [ex7_toF_mu]
    _ = ex7Vec 2 1 := ex7_backF_mu

theorem ex7_phiY1_x1 : ex7PhiY1 false ex7y1 = 2 := rfl
theorem ex7_phiY1_x2 : ex7PhiY1 true ex7y1 = 1 := rfl

theorem ex7_toF_y1_mu_step :
    toF ex7Res ex7PhiY1 ex7Mu ex7y1 = ex7Res.imp 2 2 ⊓ ex7Res.imp 0 1 :=
  ex7_toF_y1_eq ex7Mu ex7y1

theorem ex7_toF_y1_mu_y1 : toF ex7Res ex7PhiY1 ex7Mu ex7y1 = 2 := by
  calc
    toF ex7Res ex7PhiY1 ex7Mu ex7y1 = ex7Res.imp 2 2 ⊓ ex7Res.imp 0 1 := ex7_toF_y1_mu_step
    _ = (2 : Fin 3) ⊓ 2 := by rw [ex7_imp_2_2, ex7_imp_0_1]
    _ = 2 := ex7_inf_2_2

theorem ex7_toF_y1_mu : toF ex7Res ex7PhiY1 ex7Mu = ex7Vec1 2 :=
  ex7_funext_y1 ex7_toF_y1_mu_y1

theorem ex7_backF_y1_mu_x1 : backF ex7Res ex7PhiY1 (ex7Vec1 2) false = 2 := by
  calc
    backF ex7Res ex7PhiY1 (ex7Vec1 2) false = ex7Res.imp 2 2 := ex7_backF_y1_eq (ex7Vec1 2) false
    _ = 2 := ex7_imp_2_2

theorem ex7_backF_y1_mu_x2 : backF ex7Res ex7PhiY1 (ex7Vec1 2) true = 1 := by
  calc
    backF ex7Res ex7PhiY1 (ex7Vec1 2) true = ex7Res.imp 2 1 := ex7_backF_y1_eq (ex7Vec1 2) true
    _ = 1 := ex7_imp_2_1

theorem ex7_backF_y1_mu : backF ex7Res ex7PhiY1 (ex7Vec1 2) = ex7Vec 2 1 :=
  ex7_funext_bool ex7_backF_y1_mu_x1 ex7_backF_y1_mu_x2

theorem ex7_clF_y1_mu : clF ex7Res ex7PhiY1 ex7Mu = ex7Vec 2 1 := by
  calc
    clF ex7Res ex7PhiY1 ex7Mu = backF ex7Res ex7PhiY1 (toF ex7Res ex7PhiY1 ex7Mu) := rfl
    _ = backF ex7Res ex7PhiY1 (ex7Vec1 2) := by rw [ex7_toF_y1_mu]
    _ = ex7Vec 2 1 := ex7_backF_y1_mu

theorem ex7_clF_eq_mu : clF ex7Res ex7Phi ex7Mu = clF ex7Res ex7PhiY1 ex7Mu := by
  rw [ex7_clF_mu, ex7_clF_y1_mu]

theorem ex7_toF_mu2_y1 : toF ex7Res ex7Phi ex7Mu2 false = 1 := by
  calc
    toF ex7Res ex7Phi ex7Mu2 false = ex7Res.imp 0 2 ⊓ ex7Res.imp 2 1 := ex7_toF_eq ex7Mu2 false
    _ = (2 : Fin 3) ⊓ 1 := by rw [ex7_imp_0_2, ex7_imp_2_1]
    _ = 1 := ex7_inf_2_1

theorem ex7_toF_mu2_y2 : toF ex7Res ex7Phi ex7Mu2 true = 2 := by
  calc
    toF ex7Res ex7Phi ex7Mu2 true = ex7Res.imp 0 1 ⊓ ex7Res.imp 2 2 := ex7_toF_eq ex7Mu2 true
    _ = (2 : Fin 3) ⊓ 2 := by rw [ex7_imp_0_1, ex7_imp_2_2]
    _ = 2 := ex7_inf_2_2

theorem ex7_toF_mu2 : toF ex7Res ex7Phi ex7Mu2 = ex7Vec 1 2 :=
  ex7_funext_bool ex7_toF_mu2_y1 ex7_toF_mu2_y2

theorem ex7_backF_mu2_x1 : backF ex7Res ex7Phi (ex7Vec 1 2) false = 1 := by
  calc
    backF ex7Res ex7Phi (ex7Vec 1 2) false = ex7Res.imp 1 2 ⊓ ex7Res.imp 2 1 :=
      ex7_backF_eq (ex7Vec 1 2) false
    _ = (2 : Fin 3) ⊓ 1 := by rw [ex7_imp_1_2, ex7_imp_2_1]
    _ = 1 := ex7_inf_2_1

theorem ex7_backF_mu2_x2 : backF ex7Res ex7Phi (ex7Vec 1 2) true = 2 := by
  calc
    backF ex7Res ex7Phi (ex7Vec 1 2) true = ex7Res.imp 1 1 ⊓ ex7Res.imp 2 2 :=
      ex7_backF_eq (ex7Vec 1 2) true
    _ = (2 : Fin 3) ⊓ 2 := by rw [ex7_imp_1_1, ex7_imp_2_2]
    _ = 2 := ex7_inf_2_2

theorem ex7_backF_mu2 : backF ex7Res ex7Phi (ex7Vec 1 2) = ex7Vec 1 2 :=
  ex7_funext_bool ex7_backF_mu2_x1 ex7_backF_mu2_x2

theorem ex7_clF_mu2 : clF ex7Res ex7Phi ex7Mu2 = ex7Vec 1 2 := by
  calc
    clF ex7Res ex7Phi ex7Mu2 = backF ex7Res ex7Phi (toF ex7Res ex7Phi ex7Mu2) := rfl
    _ = backF ex7Res ex7Phi (ex7Vec 1 2) := by rw [ex7_toF_mu2]
    _ = ex7Vec 1 2 := ex7_backF_mu2

theorem ex7_toF_y1_mu2_y1 : toF ex7Res ex7PhiY1 ex7Mu2 ex7y1 = 1 := by
  calc
    toF ex7Res ex7PhiY1 ex7Mu2 ex7y1 = ex7Res.imp 0 2 ⊓ ex7Res.imp 2 1 :=
      ex7_toF_y1_eq ex7Mu2 ex7y1
    _ = (2 : Fin 3) ⊓ 1 := by rw [ex7_imp_0_2, ex7_imp_2_1]
    _ = 1 := ex7_inf_2_1

theorem ex7_toF_y1_mu2 : toF ex7Res ex7PhiY1 ex7Mu2 = ex7Vec1 1 :=
  ex7_funext_y1 ex7_toF_y1_mu2_y1

theorem ex7_backF_y1_mu2_x1 : backF ex7Res ex7PhiY1 (ex7Vec1 1) false = 2 := by
  calc
    backF ex7Res ex7PhiY1 (ex7Vec1 1) false = ex7Res.imp 1 2 :=
      ex7_backF_y1_eq (ex7Vec1 1) false
    _ = 2 := ex7_imp_1_2

theorem ex7_backF_y1_mu2_x2 : backF ex7Res ex7PhiY1 (ex7Vec1 1) true = 2 := by
  calc
    backF ex7Res ex7PhiY1 (ex7Vec1 1) true = ex7Res.imp 1 1 :=
      ex7_backF_y1_eq (ex7Vec1 1) true
    _ = 2 := ex7_imp_1_1

theorem ex7_backF_y1_mu2 : backF ex7Res ex7PhiY1 (ex7Vec1 1) = ex7Vec 2 2 :=
  ex7_funext_bool ex7_backF_y1_mu2_x1 ex7_backF_y1_mu2_x2

theorem ex7_clF_y1_mu2 : clF ex7Res ex7PhiY1 ex7Mu2 = ex7Vec 2 2 := by
  calc
    clF ex7Res ex7PhiY1 ex7Mu2 = backF ex7Res ex7PhiY1 (toF ex7Res ex7PhiY1 ex7Mu2) := rfl
    _ = backF ex7Res ex7PhiY1 (ex7Vec1 1) := by rw [ex7_toF_y1_mu2]
    _ = ex7Vec 2 2 := ex7_backF_y1_mu2

theorem ex7_clF_mu2_ne : clF ex7Res ex7Phi ex7Mu2 ≠ clF ex7Res ex7PhiY1 ex7Mu2 := by
  intro h
  rw [ex7_clF_mu2, ex7_clF_y1_mu2] at h
  have h0 : (1 : Fin 3) = 2 := congrFun h false
  have hval : (1 : Nat) = 2 := congrArg Fin.val h0
  omega

theorem ex7_not_forall_clF :
    ¬ ∀ μ : Bool → Fin 3, clF ex7Res ex7Phi μ = clF ex7Res ex7PhiY1 μ := by
  intro h
  exact ex7_clF_mu2_ne (h ex7Mu2)

theorem ex7_clF_ne :
    clF ex7Res ex7Phi ≠ clF ex7Res (fun x (y : ex7Y1) => ex7Phi x y.val) := by
  intro h
  exact ex7_clF_mu2_ne (congrFun h ex7Mu2)

theorem ex7_not_YRedF : ¬ YRedF ex7Res ex7Phi ex7Y1 := by
  intro h
  rcases h (toF ex7Res ex7Phi ex7Mu2) with ⟨l, hl⟩
  have hfalse := congrFun hl false
  have hlhs : backF ex7Res ex7Phi (toF ex7Res ex7Phi ex7Mu2) false = 1 := by
    change clF ex7Res ex7Phi ex7Mu2 false = 1
    rw [ex7_clF_mu2]
    rfl
  have hrhs : backF ex7Res (fun x (y : ex7Y1) => ex7Phi x y.val) l false = 2 := by
    change backF ex7Res ex7PhiY1 l false = 2
    rw [ex7_backF_y1_eq]
    exact ex7_imp_two (l ex7y1)
  rw [hlhs, hrhs] at hfalse
  have hval : (1 : Nat) = 2 := congrArg Fin.val hfalse
  omega

def claim_17 : Prop := ∀ {L : Type} [CompleteLattice L] (m : L → L → L),
    (∀ x y, m x y = m y x) → (∀ x y z, m (m x y) z = m x (m y z)) → (∀ x, m x ⊤ = x) →
    ((∀ (I : Type) (f : I → L) (a : L), m a (⨆ i, f i) = ⨆ i, m a (f i)) ↔
      ∃ r : Res L, r.mul = m ∧ ∀ b c, r.imp b c = sSup {x | m x b ≤ c})

theorem prove_claim_17 : claim_17 := by
  intro L _ m cm ass ru
  constructor
  · intro j
    let v := fun b c => sSup {x | m x b ≤ c}
    have mon (b : L) {x y : L} (h : x ≤ y) : m x b ≤ m y b := by
      have t := j Bool (fun i => if i then y else x) b
      simp only [iSup_bool_eq, Bool.false_eq_true,ite_false,ite_true] at t
      rw [cm x b, cm y b]
      simpa [sup_eq_left.mpr h] using t
    have law {a b c : L} : m a b ≤ c ↔ a ≤ v b c := by
      refine ⟨fun h => le_sSup h, fun h => le_trans (mon b h) ?_⟩
      dsimp [v]
      rw [cm, sSup_eq_iSup', j]
      exact iSup_le fun i => (cm _ _).le.trans i.property
    exact ⟨⟨m,v,cm,ass,ru,law⟩,rfl,fun _ _ => rfl⟩
  · rintro ⟨r,rfl,_⟩ I f a
    apply eq_of_forall_ge_iff
    intro c
    rw [r.comm,r.adj,iSup_le_iff,iSup_le_iff]
    exact forall_congr' fun i => by rw [r.comm, r.adj]

def claim_18 : Prop := ∀ {L X : Type} [CompleteLattice L] (r : Res L),
    (∀ h : X → X → L, LOrd r h → LOrd r (fun x y => h y x) ∧
      (HasSups r h ↔ HasInfs r h)) ∧ CompleteLOrd r (subL (X:=X) r) ∧
    ∀ m n : X → L, subL r m n = ⊤ ↔ m ≤ n

theorem prove_claim_18 : claim_18 := by
  intro L X _ r
  exact ⟨fun h a => ⟨fx_ord_dual r h a,sup_iff_inf r h a⟩,
    ⟨sub_ord r X,sub_sups r X,fx_sups_to_infs r _ (sub_ord r X) (sub_sups r X)⟩,sub_top r⟩

def claim_19 : Prop := ∀ {L U V : Type} [CompleteLattice L] (r : Res L)
  (h : U → U → L) (k : V → V → L) (f : U → V) (g : V → U), EAdj r h k f g →
    LMono h k f ∧ LMono k h g ∧ (f ∘ g ∘ f = f) ∧ (g ∘ f ∘ g = g) ∧ ClosedMap h (g ∘ f)

theorem prove_claim_19 : claim_19 := by
  intro L U V _ r h k f g a
  exact ⟨a.forward,a.backward,funext a.fgf,funext a.gfg,a.closed⟩

def claim_20 : Prop := ∀ {L X Y : Type} [CompleteLattice L] (r : Res L) (f : X → Y),
  EAdj r (subL r) (subL r) (directL f) (fun n => n ∘ f)

theorem prove_claim_20 : claim_20 := by
  intro L X Y _ r f
  exact ⟨sub_ord r X,sub_ord r Y,direct_adj r f⟩

def claim_21 : Prop := ∀ {L X Y : Type} [CompleteLattice L] (r : Res L) (p : X → Y → L),
  EAdj r (subL r) (fun l m => subL r m l) (toF r p) (backF r p) ∧
  EAdj r (subL r) (subL r) (toK r p) (backK r p) ∧
  CompleteLOrd r (ordFix r (clF r p)) ∧ CompleteLOrd r (ordFix r (clK r p))

theorem prove_claim_21 : claim_21 := by
  intro L X Y _ r p
  have v := (prove_claim_1 r _ (sub_ord r X))
  have t := (prove_claim_18 (X:=X) r).2.1
  exact ⟨adjF r p,adjK r p,(v _ (clF_closed r p)).2.2 t,(v _ (clK_closed r p)).2.2 t⟩

def claim_22 : Prop := ∀ {L U : Type} [CompleteLattice L] (r : Res L) (h : U → U → L),
   CompleteLOrd r h → ∃ e : U → Fixed (clF r h), LIso h (ordFix r (clF r h)) e ∧
      ∀ a x, (e a).val x = h x a

theorem prove_claim_22 : claim_22 := by
  intro L U _ r h w
  exact yf_rep r h w.1 w.2.1

def claim_23 : Prop := ∀ {L X Y : Type} [CompleteLattice L] (r : Res L), DoubleNeg r →
  ∀ (p : X → Y → L),
  (∀ m y, toK r (negP r p) m y = negL r (toF r p m y)) ∧
  (∀ l, backK r (negP r p) l = backF r p (fun y => negL r (l y))) ∧
  clK r (negP r p) = clF r p ∧ {m | clK r (negP r p) m = m} = {m | clF r p m = m}

theorem prove_claim_23 : claim_23 := by
  intro L X Y _ r h p
  exact ⟨neg_to r h p,neg_back r h p,neg_cl r h p,by rw [neg_cl r h]⟩

def claim_24 : Prop := ∀ {L X Y : Type} [CompleteLattice L] (r : Res L)
  (p : X → Y → L) (A : Set X) (B : Set Y),
  let s := squareK r p A B
  (s.lower1 = projectCols r (frows p A) B ∘ projectRows r p A) ∧
  (s.lower2 = projectRows r (fcols p B) A ∘ projectCols r p B) ∧
  (s.upper1 = inclRows r p A ∘ inclCols r (frows p A) B) ∧
  (s.upper2 = inclCols r p B ∘ inclRows r (fcols p B) A)

theorem prove_claim_24 : claim_24 := by
  intro L X Y _ r p A B
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem dm59_clF_iff {A : Type} [LinearOrder A] (μ : A → Prop) (x : A) :
    clF crispRes (fun u v : A => u ≤ v) μ x ↔
      ∀ y : A, (∀ z : A, μ z → z ≤ y) → x ≤ y := by
  change backF crispRes (fun u v : A => u ≤ v)
      (toF crispRes (fun u v : A => u ≤ v) μ) x ↔ _
  rw [cr_backF_iff]
  constructor
  · intro h y hy
    exact h y ((cr_toF_iff (fun u v : A => u ≤ v) μ y).2 hy)
  · intro h y hy
    exact h y ((cr_toF_iff (fun u v : A => u ≤ v) μ y).1 hy)

theorem dm59_cut_fixed {A M : Type} [LinearOrder A] [LinearOrder M] (e : A ↪o M)
    (dens : ∀ u v : M, u < v → ∃ a : A, u < e a ∧ e a < v) (t : M) :
    clF crispRes (fun x y : A => x ≤ y) (fun a : A => e a ≤ t) = (fun a : A => e a ≤ t) := by
  funext a
  apply propext
  rw [dm59_clF_iff]
  constructor
  · intro h
    rcases lt_trichotomy (e a) t with hlt | heq | hgt
    · exact le_of_lt hlt
    · exact heq.le
    · exfalso
      rcases dens t (e a) hgt with ⟨y, hty, hya⟩
      have hay : a ≤ y := h y (fun z hz => e.le_iff_le.1 (le_of_lt (lt_of_le_of_lt hz hty)))
      exact lt_irrefl (e a) (lt_of_le_of_lt (e.le_iff_le.2 hay) hya)
  · intro h y hy
    exact hy a h

theorem dm59_aux {A M : Type} [LinearOrder A] [LinearOrder M] (e : A ↪o M)
    (dens : ∀ u v : M, u < v → ∃ a : A, u < e a ∧ e a < v)
    (sup : Set M → M)
    (h_le_sup : ∀ (s : Set M) (x : M), x ∈ s → x ≤ sup s)
    (h_sup_le : ∀ (s : Set M) (b : M), (∀ x ∈ s, x ≤ b) → sup s ≤ b) :
    ∃ F : M ≃o Fixed (clF crispRes (fun x y : A => x ≤ y)),
      ∀ t a, (F t).val a ↔ e a ≤ t := by
  let toF_iso : M → Fixed (clF crispRes (fun x y : A => x ≤ y)) :=
    fun t => ⟨fun a => e a ≤ t, dm59_cut_fixed e dens t⟩
  let invF_iso : Fixed (clF crispRes (fun x y : A => x ≤ y)) → M :=
    fun μ => sup {m : M | ∃ a : A, μ.val a ∧ e a = m}
  have hleft : Function.LeftInverse invF_iso toF_iso := by
    intro t
    apply le_antisymm
    · apply h_sup_le
      intro m hm
      rcases hm with ⟨a, ha, rfl⟩
      exact ha
    · rcases lt_trichotomy t (invF_iso (toF_iso t)) with hlt | heq | hgt
      · exact le_of_lt hlt
      · exact heq.le
      · exfalso
        rcases dens (invF_iso (toF_iso t)) t hgt with ⟨a, ha1, ha2⟩
        have hle : e a ≤ invF_iso (toF_iso t) :=
          h_le_sup {m : M | ∃ b : A, (toF_iso t).val b ∧ e b = m} (e a) ⟨a, le_of_lt ha2, rfl⟩
        exact lt_irrefl (e a) (lt_of_le_of_lt hle ha1)
  have hright : Function.RightInverse invF_iso toF_iso := by
    intro μ
    apply Subtype.ext
    funext a
    apply propext
    change e a ≤ invF_iso μ ↔ μ.val a
    constructor
    · intro h
      have hcl : clF crispRes (fun x y : A => x ≤ y) μ.val a := by
        rw [dm59_clF_iff]
        intro y hy
        apply e.le_iff_le.1
        apply le_trans h
        apply h_sup_le
        intro m hm
        rcases hm with ⟨z, hz, rfl⟩
        exact e.le_iff_le.2 (hy z hz)
      rw [μ.property] at hcl
      exact hcl
    · intro ha
      exact h_le_sup {m : M | ∃ b : A, μ.val b ∧ e b = m} (e a) ⟨a, ha, rfl⟩
  have hmap : ∀ u v : M, toF_iso u ≤ toF_iso v ↔ u ≤ v := by
    intro u v
    constructor
    · intro h
      have h' : ∀ a : A, e a ≤ u → e a ≤ v := h
      rcases lt_trichotomy u v with hlt | heq | hgt
      · exact le_of_lt hlt
      · exact heq.le
      · exfalso
        rcases dens v u hgt with ⟨a, hva, hau⟩
        have hav : e a ≤ v := h' a (le_of_lt hau)
        exact lt_irrefl (e a) (lt_of_le_of_lt hav hva)
    · intro huv
      change ∀ a : A, e a ≤ u → e a ≤ v
      intro a ha
      exact le_trans ha huv
  refine ⟨{
    toFun := toF_iso
    invFun := invF_iso
    left_inv := hleft
    right_inv := hright
    map_rel_iff' := fun {u v} => hmap u v
  }, fun t a => Iff.rfl⟩

theorem dm59 {A M : Type} [LinearOrder A] [CompleteLinearOrder M] (e : A ↪o M)
    (dens : ∀ u v : M, u < v → ∃ a, u < e a ∧ e a < v) :
    ∃ F : M ≃o Fixed (clF crispRes (fun x y : A => x ≤ y)),
      ∀ t a, (F t).val a ↔ e a ≤ t := by
  exact dm59_aux e dens sSup (fun _ _ h => le_sSup h) (fun _ _ h => sSup_le h)

theorem dm59_ereal_coe_toReal (x : EReal) (htop : x ≠ ⊤) (hbot : x ≠ ⊥) :
    (x.toReal : EReal) = x := by
  apply EReal.coe_toReal
  · exact htop
  · exact hbot

noncomputable def dm59_rat_ereal_emb : ℚ ↪o EReal where
  toFun q := ((q : ℝ) : EReal)
  inj' := by
    intro a b h
    dsimp only at h
    have he1 : ((a : ℝ) : EReal) ≤ ((b : ℝ) : EReal) := by
      rw [h]
    have he2 : ((b : ℝ) : EReal) ≤ ((a : ℝ) : EReal) := by
      rw [h]
    exact le_antisymm (Rat.cast_le.1 (EReal.coe_le_coe_iff.1 he1))
      (Rat.cast_le.1 (EReal.coe_le_coe_iff.1 he2))
  map_rel_iff' := by
    intro a b
    change ((a : ℝ) : EReal) ≤ ((b : ℝ) : EReal) ↔ a ≤ b
    exact EReal.coe_le_coe_iff.trans Rat.cast_le

theorem dm59_rat_ereal_dens :
    ∀ u v : EReal, u < v →
      ∃ a : ℚ, u < dm59_rat_ereal_emb a ∧ dm59_rat_ereal_emb a < v := by
  intro u v huv
  have hu_top : u ≠ ⊤ := by
    intro h
    rw [h] at huv
    exact lt_irrefl v (lt_of_le_of_lt le_top huv)
  have hv_bot : v ≠ ⊥ := by
    intro h
    rw [h] at huv
    exact lt_irrefl u (lt_of_lt_of_le huv bot_le)
  by_cases hu_bot : u = ⊥
  · by_cases hv_top : v = ⊤
    · refine ⟨0, ?_, ?_⟩
      · rw [hu_bot]
        change (⊥ : EReal) < (((0 : ℚ) : ℝ) : EReal)
        simp only [EReal.bot_lt_coe]
      · rw [hv_top]
        change (((0 : ℚ) : ℝ) : EReal) < (⊤ : EReal)
        simp only [EReal.coe_lt_top]
    · have hv_eq : (v.toReal : EReal) = v := dm59_ereal_coe_toReal v hv_top hv_bot
      have hlt : v.toReal - 1 < v.toReal := by linarith
      rcases exists_rat_btwn hlt with ⟨a, _, ha2⟩
      refine ⟨a, ?_, ?_⟩
      · rw [hu_bot]
        change (⊥ : EReal) < ((a : ℝ) : EReal)
        simp only [EReal.bot_lt_coe]
      · change ((a : ℝ) : EReal) < v
        rw [← hv_eq]
        exact EReal.coe_lt_coe_iff.2 ha2
  · by_cases hv_top : v = ⊤
    · have hu_eq : (u.toReal : EReal) = u := dm59_ereal_coe_toReal u hu_top hu_bot
      have hlt : u.toReal < u.toReal + 1 := by linarith
      rcases exists_rat_btwn hlt with ⟨a, ha1, _⟩
      refine ⟨a, ?_, ?_⟩
      · change u < ((a : ℝ) : EReal)
        rw [← hu_eq]
        exact EReal.coe_lt_coe_iff.2 ha1
      · rw [hv_top]
        change ((a : ℝ) : EReal) < (⊤ : EReal)
        simp only [EReal.coe_lt_top]
    · have hu_eq : (u.toReal : EReal) = u := dm59_ereal_coe_toReal u hu_top hu_bot
      have hv_eq : (v.toReal : EReal) = v := dm59_ereal_coe_toReal v hv_top hv_bot
      have hlt_e : (u.toReal : EReal) < (v.toReal : EReal) := by
        rw [hu_eq, hv_eq]
        exact huv
      have hlt : u.toReal < v.toReal := EReal.coe_lt_coe_iff.1 hlt_e
      rcases exists_rat_btwn hlt with ⟨a, ha1, ha2⟩
      refine ⟨a, ?_, ?_⟩
      · change u < ((a : ℝ) : EReal)
        rw [← hu_eq]
        exact EReal.coe_lt_coe_iff.2 ha1
      · change ((a : ℝ) : EReal) < v
        rw [← hv_eq]
        exact EReal.coe_lt_coe_iff.2 ha2

theorem dm59_rat_ereal :
    ∃ F : EReal ≃o Fixed (clF crispRes (fun x y : ℚ => x ≤ y)),
      ∀ t a, (F t).val a ↔ dm59_rat_ereal_emb a ≤ t :=
  dm59 dm59_rat_ereal_emb dm59_rat_ereal_dens

noncomputable def dm59_qIcc_unit_emb : ↥(Set.Icc (0 : ℚ) 1) ↪o ↥unitInterval where
  toFun q :=
    ⟨(q.val : ℝ),
      ⟨by
        have h : ((0 : ℚ) : ℝ) ≤ (q.val : ℝ) := Rat.cast_le.2 q.2.1
        rwa [Rat.cast_zero] at h,
       by
        have h : (q.val : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.2 q.2.2
        rwa [Rat.cast_one] at h⟩⟩
  inj' := by
    intro a b h
    have hval : (a.val : ℝ) = (b.val : ℝ) := congrArg Subtype.val h
    have hr1 : (a.val : ℝ) ≤ (b.val : ℝ) := by
      rw [hval]
    have hr2 : (b.val : ℝ) ≤ (a.val : ℝ) := by
      rw [hval]
    exact Subtype.ext (le_antisymm (Rat.cast_le.1 hr1) (Rat.cast_le.1 hr2))
  map_rel_iff' := by
    intro a b
    change (a.val : ℝ) ≤ (b.val : ℝ) ↔ a.val ≤ b.val
    exact Rat.cast_le

theorem dm59_qIcc_unit_dens :
    ∀ u v : ↥unitInterval, u < v →
      ∃ a : ↥(Set.Icc (0 : ℚ) 1), u < dm59_qIcc_unit_emb a ∧ dm59_qIcc_unit_emb a < v := by
  intro u v huv
  have huv_r : u.val < v.val := huv
  rcases exists_rat_btwn huv_r with ⟨q, huq, hqv⟩
  have h0r : ((0 : ℚ) : ℝ) ≤ (q : ℝ) := by
    rw [Rat.cast_zero]
    exact le_of_lt (lt_of_le_of_lt u.2.1 huq)
  have h1r : (q : ℝ) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]
    exact le_of_lt (lt_of_lt_of_le hqv v.2.2)
  exact ⟨⟨q, ⟨Rat.cast_le.1 h0r, Rat.cast_le.1 h1r⟩⟩, huq, hqv⟩

theorem dm59_qIcc_unit :
    ∃ F : ↥unitInterval ≃o Fixed (clF crispRes (fun x y : ↥(Set.Icc (0 : ℚ) 1) => x ≤ y)),
      ∀ t a, (F t).val a ↔ dm59_qIcc_unit_emb a ≤ t :=
  dm59 dm59_qIcc_unit_emb dm59_qIcc_unit_dens

def cr_gen (p : X → Y → Prop) (x : X) (A : Set X) : Prop :=
  ∃ C : Set X, C ⊆ A ∧ ∀ y, p x y ↔ ∀ a ∈ C, p a y

theorem cr_rows (p : X → Y → Prop) (A : Set X) :
    XRedF crispRes p A ↔ ∀ x ∉ A, cr_gen p x A := by
  constructor
  · intro h x _
    obtain ⟨m,hm⟩ := h (fun z => z = x)
    refine ⟨Subtype.val '' {z : A | m z}, ?_, ?_⟩
    · rintro _ ⟨a,_,rfl⟩
      exact a.property
    · intro y
      rw [show p x y ↔ ∀ z, z = x → p z y from by simp, (cr_toF_eq_iff p A _ _).mp hm y]
      constructor
      · rintro h _ ⟨a,ha,rfl⟩
        exact h a ha
      · exact fun h a ha => h a.val ⟨a,ha,rfl⟩
  · intro h m
    have g (x : X) : cr_gen p x A := by
      by_cases hx : x ∈ A
      · exact ⟨{x}, singleton_subset_iff.mpr hx, by simp⟩
      · exact h x hx
    unfold cr_gen at g
    choose C sub eq using g
    refine ⟨fun a => ∃ x, m x ∧ a.val ∈ C x, (cr_toF_eq_iff p A _ _).mpr ?_⟩
    intro y
    constructor
    · rintro v a ⟨x,hx,ha⟩
      exact (eq x y).mp (v x hx) _ ha
    · exact fun v x hx => (eq x y).mpr fun a ha => v ⟨a,sub x ha⟩ ⟨x,hx,ha⟩

def claim_25 : Prop := ∀ {X Y : Type} (p : X → Y → Prop) (A : Set X),
  XRedF crispRes p A ↔ ∀ x ∉ A, cr_gen p x {z | z ≠ x}

theorem cr_dup : (∀ x : Bool, cr_gen (fun (_ : Bool) (_ : Unit) => False) x {z | z ≠ x}) ∧
    ¬ XRedF crispRes (fun (_ : Bool) (_ : Unit) => False) ∅ := by
  constructor
  · intro x
    exact ⟨{!x},singleton_subset_iff.mpr (by cases x <;> decide),by simp⟩
  · intro h
    obtain ⟨C,sub,e⟩ := (cr_rows _ _).mp h true (by simp)
    exact (e ()).mpr (fun a ha => (sub ha).elim)

theorem refute_claim_25 : ¬ claim_25 := by
  intro h
  exact cr_dup.2 ((h _ ∅).mpr fun x _ => cr_dup.1 x)

def claim_26 : Prop := ∀ {X Y : Type} (p : X → Y → Prop) (B : Set Y),
  YRedF crispRes p B ↔ ∀ y ∉ B, cr_gen (fun b a => p a b) y {z | z ≠ y}

theorem refute_claim_26 : ¬ claim_26 := by
  intro h
  exact cr_dup.2 ((h (fun (_ : Unit) (_ : Bool) => False) ∅).mpr fun y _ => cr_dup.1 y)

def claim_27 : Prop := ∀ {X Y : Type} (p : X → Y → Prop) (A : Set X) (B : Set Y),
  (XRedF crispRes p A ↔ ∀ x ∉ A, cr_gen p x A) ∧
  (YRedF crispRes p B ↔ ∀ y ∉ B, cr_gen (fun b a => p a b) y B) ∧
  (XRedF crispRes p A → ∀ x ∉ A, cr_gen p x {z | z ≠ x}) ∧
  (YRedF crispRes p B → ∀ y ∉ B, cr_gen (fun b a => p a b) y {z | z ≠ y})

theorem cr_indiv (p : X → Y → Prop) (A : Set X) (h : XRedF crispRes p A) :
    ∀ x ∉ A, cr_gen p x {z | z ≠ x} := by
  intro x hx
  obtain ⟨C,sub,v⟩ := (cr_rows p A).mp h x hx
  exact ⟨C,fun z hz e => hx (e ▸ sub hz),v⟩

theorem prove_claim_27 : claim_27 := by
  intro X Y p A B
  exact ⟨cr_rows p A,cr_rows (fun b a => p a b) B,cr_indiv p A,cr_indiv (fun b a => p a b) B⟩

def claim_28 : Prop := ∀ A B : Set ℚ,
  let p := (fun x y : ℚ => x ≤ y)
  (Reduct (squareF crispRes p A B) ↔ Dense A ∧ Dense B) ∧
  (Reduct (squareK crispRes (fun x y => ¬ p x y) A B) ↔ Dense A ∧ Dense B) ∧
  (XRedF crispRes p A ↔ ∀ x ∉ A, ∃ C ⊆ A, IsLUB C x) ∧
  (YRedF crispRes p B ↔ ∀ y ∉ B, ∃ C ⊆ B, IsGLB C y)

theorem prove_claim_28 : claim_28 := by
  intro A B p
  have u := (prove_claim_5 crispRes p A B).trans (cr_dense A B)
  refine ⟨u,(((prove_claim_14 crispRes).1.mp cr_dn) ℚ ℚ p A B).trans u,?_,?_⟩
  · rw [cr_rows]
    exact forall_congr' fun x => forall_congr' fun _ => exists_congr fun C =>
      and_congr_right fun _ => ⟨fun v => ⟨(v x).mp le_rfl,fun y h => (v y).mpr h⟩,
        fun v y => ⟨fun h _ hz => (v.1 hz).trans h,fun h => v.2 h⟩⟩
  · rw [(prove_claim_27 p A B).2.1]
    exact forall_congr' fun x => forall_congr' fun _ => exists_congr fun C =>
      and_congr_right fun _ => ⟨fun v => ⟨(v x).mp le_rfl,fun y h => (v y).mpr h⟩,
        fun v y => ⟨fun h _ hz => h.trans (v.1 hz),fun h => v.2 h⟩⟩

theorem all_rowsF (r : Res L) (p : X → Y → L) : XRedF r p univ := by
  intro m
  refine ⟨fun a => m a.val,funext fun y => le_antisymm ?_ ?_⟩
  · exact le_iInf fun z => iInf_le (fun x => r.imp (m x) (p x y)) z.val
  · exact le_iInf fun x => iInf_le (fun z : (univ : Set X) => r.imp (m z.val) (p z.val y)) ⟨x,mem_univ x⟩

def claim_29 : Prop := ∀ (X : Type) [TopologicalSpace X] (A : Set {s : Set X // IsClosed s}),
  let p := fun x (s : {s : Set X // IsClosed s}) => x ∈ s.val
  let base := ∀ s : {s : Set X // IsClosed s}, ∃ g : Set {s : Set X // IsClosed s},
    g ⊆ A ∧ s.val = ⋂ t ∈ g, t.val
  (Reduct (squareF crispRes p univ A) ↔ base) ∧
  (Reduct (squareK crispRes (fun x s => ¬ p x s) univ A) ↔ base) ∧
  ∀ g : Set {s : Set X // IsClosed s}, {x | backF crispRes p (fun t => t ∈ g) x} = ⋂ t ∈ g, t.val

theorem prove_claim_29 : claim_29 := by
  intro X _ A p base
  have u := (prove_claim_5 crispRes p univ A).trans ((and_iff_right (all_rowsF crispRes p)).trans (cr_base X A))
  refine ⟨u,(((prove_claim_14 crispRes).1.mp cr_dn) _ _ p univ A).trans u,?_⟩
  intro g
  ext x
  simp only [mem_ofPred_eq,cr_backF_iff,mem_iInter,p]

def claim_30 : Prop :=
  toF ex7Res ex7Phi ex7Mu = ex7Vec 2 1 ∧
  clF ex7Res ex7Phi ex7Mu = ex7Vec 2 1 ∧
  toF ex7Res ex7PhiY1 ex7Mu = ex7Vec1 2 ∧
  clF ex7Res ex7PhiY1 ex7Mu = ex7Vec 2 1 ∧
  clF ex7Res ex7Phi ex7Mu = clF ex7Res ex7PhiY1 ex7Mu ∧
  toF ex7Res ex7Phi ex7Mu2 = ex7Vec 1 2 ∧
  clF ex7Res ex7Phi ex7Mu2 = ex7Vec 1 2 ∧
  toF ex7Res ex7PhiY1 ex7Mu2 = ex7Vec1 1 ∧
  clF ex7Res ex7PhiY1 ex7Mu2 = ex7Vec 2 2 ∧
  clF ex7Res ex7Phi ex7Mu2 ≠ clF ex7Res ex7PhiY1 ex7Mu2 ∧
  ¬ YRedF ex7Res ex7Phi ex7Y1 ∧ ¬ Reduct (squareF ex7Res ex7Phi univ ex7Y1)

theorem prove_claim_30 : claim_30 :=
  ⟨ex7_toF_mu,ex7_clF_mu,ex7_toF_y1_mu,ex7_clF_y1_mu,ex7_clF_eq_mu,
   ex7_toF_mu2,ex7_clF_mu2,ex7_toF_y1_mu2,ex7_clF_y1_mu2,ex7_clF_mu2_ne,
   ex7_not_YRedF,fun h => ex7_not_YRedF ((prove_claim_5 _ _ _ _).mp h).2⟩

def claim_31 : Prop := ∀ {L X Y : Type} [CompleteLattice L] (r : Res L)
    (p : X → Y → L) (B : Set Y),
  (YRedF r p B ↔ ∀ y : Y, clF r (fcols p B) (fun x => p x y) = (fun x => p x y)) ∧
  (YRedK r p B ↔ ∀ (y : Y) (t : L),
    clK r (fcols p B) (fun x => r.imp (p x y) t) = (fun x => r.imp (p x y) t))

theorem prove_claim_31 : claim_31 := by
  intro L X Y _ r p B
  exact ⟨(prove_claim_4 r p univ B).2.trans (ct_F r p B),
    (prove_claim_11 r p B).2.1.trans (ct_K r p B)⟩

noncomputable def dm59_toI : EReal ≃o ↥unitInterval :=
  ENNReal.logOrderIso.symm.trans ENNReal.orderIsoUnitIntervalBirational

abbrev DMRat (A : Type) [LinearOrder A] := Fixed (clF crispRes (fun x y : A => x ≤ y))
abbrev DMRough (A : Type) [LinearOrder A] := Fixed (clK crispRes (fun x y : A => ¬ x ≤ y))
abbrev DMInt := ↥(Icc (0 : ℚ) 1)

theorem dm59_neg (A : Type) [LinearOrder A] :
    clK crispRes (fun x y : A => ¬ x ≤ y) = clF crispRes (fun x y : A => x ≤ y) :=
  neg_cl crispRes cr_dn (fun x y : A => x ≤ y)

theorem dm59_tr (A : Type) [LinearOrder A] (h : Nonempty (EReal ≃o DMRat A)) :
    Nonempty (EReal ≃o DMRough A) := by
  unfold DMRough
  rw [dm59_neg]
  exact h

def claim_32 : Prop :=
  Nonempty (EReal ≃o DMRat ℚ) ∧ Nonempty (EReal ≃o DMRough ℚ) ∧
  Nonempty (EReal ≃o DMRat DMInt) ∧ Nonempty (EReal ≃o DMRough DMInt) ∧
  ¬ Reduct (squareF crispRes (fun x y : ℚ => x ≤ y) (Icc 0 1) (Icc 0 1)) ∧
  ¬ Reduct (squareK crispRes (fun x y : ℚ => ¬ x ≤ y) (Icc 0 1) (Icc 0 1))

theorem prove_claim_32 : claim_32 := by
  obtain ⟨e,_⟩ := dm59_rat_ereal
  obtain ⟨h,_⟩ := dm59_qIcc_unit
  have v : ¬ (Dense (Icc (0 : ℚ) 1) ∧ Dense (Icc (0 : ℚ) 1)) := by
    intro q
    obtain ⟨x,hx,a,_⟩ := (cr_dense_iff_btwn _).mp q.1 1 2 (by norm_num)
    exact not_lt_of_ge hx.2 a
  have t := prove_claim_28 (Icc 0 1) (Icc 0 1)
  have s : Nonempty (EReal ≃o DMRat DMInt) := ⟨dm59_toI.trans h⟩
  exact ⟨⟨e⟩,dm59_tr _ ⟨e⟩,s,dm59_tr _ s,fun u => v (t.1.mp u),fun u => v (t.2.1.mp u)⟩

def Infom {A B : Type} (p : X → Y → L) (q : A → B → L) (f : X → A) (g : B → Y) :=
  ∀ x b, p x (g b) = q (f x) b

noncomputable def rightL (g : X → Y) (l : X → L) (y : Y) := ⨅ b : {b // g b = y}, l b.val

theorem infoF {A B : Type} (r : Res L) (p : X → Y → L) (q : A → B → L) (f : X → A) (g : B → Y)
    (a : Infom p q f g) (l : B → L) : backF r q l ∘ f = backF r p (directL g l) := by
  funext x
  change subL r l (q (f x)) = subL r (directL g l) (p x)
  rw [direct_adj,show q (f x) = p x ∘ g from funext fun b => (a x b).symm]

theorem infoK {A B : Type} (r : Res L) (p : X → Y → L) (q : A → B → L) (f : X → A) (g : B → Y)
    (a : Infom p q f g) (l : B → L) : backK r q l ∘ f = backK r p (rightL g l) := by
  funext x
  simp only [Function.comp_apply,backK,rightL,res_inf]
  refine le_antisymm (le_iInf fun y => le_iInf fun b => ?_) (le_iInf fun b => ?_)
  · obtain ⟨b,rfl⟩ := b
    rw [a x b]
    exact iInf_le _ b
  · rw [← a x b]
    apply iInf_le_of_le (g b)
    exact iInf_le (fun z : {z // g z = g b} => r.imp (p x (g b)) (l z.val)) ⟨b,rfl⟩

theorem info_cts {A B : Type} (r : Res L) (p : X → Y → L) (q : A → B → L) (f : X → A) (g : B → Y)
    (a : Infom p q f g) : CtsL f (clF r p) (clF r q) ∧ CtsL f (clK r p) (clK r q) := by
  constructor
  · intro l
    change clF r p (l.val ∘ f) = l.val ∘ f
    rw [← l.property]
    change clF r p (backF r q (toF r q l.val) ∘ f) = backF r q (toF r q l.val) ∘ f
    rw [infoF r p q f g a]
    exact (adjF r p).gfg _
  · intro l
    change clK r p (l.val ∘ f) = l.val ∘ f
    rw [← l.property]
    change clK r p (backK r q (toK r q l.val) ∘ f) = backK r q (toK r q l.val) ∘ f
    rw [infoK r p q f g a]
    exact (adjK r p).gfg _

noncomputable def clsPush (r : Res L) {c : (X → L) → X → L}
    {d : (Y → L) → Y → L} (f : X → Y) (hd : ClosedMap (subL r) d) (m : Fixed c) :
    Fixed d := corestrict (subL r) d hd (directL f m.val)

def clsPull {c : (X → L) → X → L} {d : (Y → L) → Y → L}
    (f : X → Y) (t : CtsL f c d) (l : Fixed d) : Fixed c :=
  ⟨l.val ∘ f,t l⟩

def claim_33 : Prop := ∀ {L X Y A B : Type} [CompleteLattice L] (r : Res L)
    (p : X → Y → L) (q : A → B → L) (f : X → A) (g : B → Y), Infom p q f g →
  (∀ l, backF r q l ∘ f = backF r p (directL g l)) ∧
  (∀ l, backK r q l ∘ f = backK r p (rightL g l)) ∧
  (∃ t : CtsL f (clF r p) (clF r q), EAdj r (ordFix r (clF r p)) (ordFix r (clF r q))
    (clsPush r f (clF_closed r q)) (clsPull f t)) ∧
  ∃ t : CtsL f (clK r p) (clK r q), EAdj r (ordFix r (clK r p)) (ordFix r (clK r q))
    (clsPush r f (clK_closed r q)) (clsPull f t)

theorem prove_claim_33 : claim_33 := by
  intro L X Y A B _ r p q f g h
  obtain ⟨tf,tk⟩ := info_cts r p q f g h
  exact ⟨infoF r p q f g h,infoK r p q f g h,
    ⟨tf,prove_claim_2 r f _ _ (clF_closed r p) (clF_closed r q) tf⟩,
    ⟨tk,prove_claim_2 r f _ _ (clK_closed r p) (clK_closed r q) tk⟩⟩

def claim_34 : Prop := ∀ {L X Y Z : Type} [CompleteLattice L] (r : Res L)
    (c : (X → L) → X → L) (d : (Y → L) → Y → L) (e : (Z → L) → Z → L)
    (hc : ClosedMap (subL r) c) (hd : ClosedMap (subL r) d) (he : ClosedMap (subL r) e)
    (f : X → Y) (g : Y → Z), CtsL f c d → CtsL g d e →
  CtsL id c c ∧ CtsL (g ∘ f) c e ∧
  (clsPush (c:=c) r id hc = id) ∧
  clsPush (c:=c) r (g ∘ f) he = clsPush (c:=d) r g he ∘ clsPush r f hd

theorem prove_claim_34 : claim_34 := by
  intro L X Y Z _ r c d e hc hd he f g tf tg
  have t : CtsL (g ∘ f) c e := fun l => tf (clsPull g tg l)
  refine ⟨fun l => l.property,t,?_,?_⟩
  · funext l
    apply Subtype.ext
    change c (directL id l.val) = l.val
    rw [direct_id,l.property]
  · funext m
    have a := prove_claim_2 r f c d hc hd tf
    have b := prove_claim_2 r g d e hd he tg
    have z := prove_claim_2 r (g ∘ f) c e hc he t
    have pair (l : Fixed e) :
        inclOrd (subL r) e (clsPush r (g ∘ f) he m) l =
        inclOrd (subL r) e (clsPush r g he (clsPush r f hd m)) l :=
      (z.law m l).trans ((b.law (clsPush r f hd m) l).trans
        (a.law m (clsPull g tg l))).symm
    apply z.right.2.2
    · rw [pair]
      exact z.right.1 _
    · change inclOrd _ _ (clsPush r g he (clsPush r f hd m)) _ = _
      rw [← pair]
      exact z.right.1 _

theorem ng59_le_imp {D : Type} [CompleteLinearOrder D] (u : Res D)
    (minlaw : ∀ a b, u.mul a b = min a b) (a b : D) :
    b ≤ u.imp a b := by
  apply u.adj.mp
  rw [minlaw]
  exact min_le_left b a

theorem ng59_imp_eq_of_lt {D : Type} [CompleteLinearOrder D] (u : Res D)
    (minlaw : ∀ a b, u.mul a b = min a b) {a b : D} (h : b < a) :
    u.imp a b = b := by
  apply le_antisymm
  · have h1 : min (u.imp a b) a ≤ b := by
      rw [← minlaw]
      exact res_eval u a b
    rcases le_total (u.imp a b) a with h2 | h2
    · rw [min_eq_left h2] at h1
      exact h1
    · rw [min_eq_right h2] at h1
      exact False.elim (ne_of_lt (lt_of_lt_of_le h h1) rfl)
  · exact ng59_le_imp u minlaw a b

theorem ng59_negL_bot {D : Type} [CompleteLinearOrder D] (u : Res D) :
    negL u ⊥ = ⊤ :=
  (res_top u ⊥ ⊥).mpr le_rfl

theorem ng59_negL_of_ne_bot {D : Type} [CompleteLinearOrder D] (u : Res D)
    (minlaw : ∀ a b, u.mul a b = min a b) {a : D} (ha : a ≠ ⊥) :
    negL u a = ⊥ :=
  ng59_imp_eq_of_lt u minlaw (lt_of_le_of_ne bot_le (Ne.symm ha))

theorem ng59_imp_negL_of_eq_bot {D : Type} [CompleteLinearOrder D] (u : Res D)
    {a : D} (ha : a = ⊥) (t : D) :
    u.imp (negL u a) t = t := by
  rw [ha, ng59_negL_bot u, res_unit u]

theorem ng59_imp_negL_of_ne_bot {D : Type} [CompleteLinearOrder D] (u : Res D)
    (minlaw : ∀ a b, u.mul a b = min a b) {a : D} (ha : a ≠ ⊥) (t : D) :
    u.imp (negL u a) t = ⊤ := by
  rw [ng59_negL_of_ne_bot u minlaw ha]
  exact (res_top u ⊥ t).mpr bot_le

theorem ng59_backF_single {D S T : Type} [CompleteLinearOrder D] (u : Res D)
    (p : S → T → D) (y₀ : T) (x : S) :
    backF u p (fun y => if y = y₀ then ⊤ else ⊥) x = p x y₀ := by
  change (⨅ y : T, u.imp (if y = y₀ then ⊤ else ⊥) (p x y)) = p x y₀
  apply le_antisymm
  · have h1 : (⨅ y : T, u.imp (if y = y₀ then ⊤ else ⊥) (p x y)) ≤
        u.imp (if y₀ = y₀ then ⊤ else ⊥) (p x y₀) :=
      iInf_le (fun y : T => u.imp (if y = y₀ then ⊤ else ⊥) (p x y)) y₀
    have h2 : u.imp (if y₀ = y₀ then ⊤ else ⊥) (p x y₀) = p x y₀ := by
      rw [ite_eq_left (rfl : y₀ = y₀), res_unit u]
    exact le_trans h1 (le_of_eq h2)
  · apply le_iInf
    intro y
    by_cases hy : y = y₀
    · have h : u.imp (if y = y₀ then ⊤ else ⊥) (p x y) = p x y₀ := by
        rw [ite_eq_left hy, hy, res_unit u]
      exact le_of_eq h.symm
    · have h : u.imp (if y = y₀ then ⊤ else ⊥) (p x y) = ⊤ := by
        rw [ite_eq_right hy]
        exact (res_top u ⊥ (p x y)).mpr bot_le
      exact le_trans le_top (le_of_eq h.symm)

theorem ng59_yRedF_col_rep {D S T : Type} [CompleteLinearOrder D]
    (u : Res D) (p : S → T → D) (B : Set T) (hRed : YRedF u p B) (y₀ : T) :
    ∃ l : B → D, ∀ x : S, p x y₀ = ⨅ b : B, u.imp (l b) (p x b.val) := by
  obtain ⟨l, hl⟩ := hRed (fun y => if y = y₀ then ⊤ else ⊥)
  refine ⟨l, fun x => ?_⟩
  have hx := congrFun hl x
  rw [ng59_backF_single u p y₀ x] at hx
  exact hx

theorem ng59_bot_lt_iInf_fin {D : Type} [CompleteLinearOrder D]
    (hbot : (⊥ : D) < ⊤) :
    ∀ (n : ℕ) (g : Fin n → D), (∀ i : Fin n, ⊥ < g i) → ⊥ < ⨅ i : Fin n, g i := by
  intro n
  induction n with
  | zero =>
    intro g _
    have htop : (⊤ : D) ≤ ⨅ i : Fin 0, g i := le_iInf fun i => Fin.elim0 i
    exact lt_of_lt_of_le hbot htop
  | succ n ih =>
    intro g hg
    let g0 : D := g ⟨0, Nat.zero_lt_succ n⟩
    let gtail : Fin n → D := fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    have hih : ⊥ < ⨅ j : Fin n, gtail j :=
      ih gtail (fun j => hg ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    have hmin : ⊥ < min g0 (⨅ j : Fin n, gtail j) := by
      rcases le_total g0 (⨅ j : Fin n, gtail j) with h | h
      · rw [min_eq_left h]
        exact hg ⟨0, Nat.zero_lt_succ n⟩
      · rw [min_eq_right h]
        exact hih
    have hle : min g0 (⨅ j : Fin n, gtail j) ≤ ⨅ i : Fin (n + 1), g i := by
      apply le_iInf
      intro i
      cases i with
      | mk k hk =>
        cases k with
        | zero => exact min_le_left _ _
        | succ m =>
          have hm : m < n := Nat.lt_of_succ_lt_succ hk
          exact le_trans (min_le_right _ _) (iInf_le gtail ⟨m, hm⟩)
    exact lt_of_lt_of_le hmin hle

theorem ng59_bot_lt_iInf_of_finite {D T : Type} [CompleteLinearOrder D] [Finite T]
    (hbot : (⊥ : D) < ⊤) {g : T → D} (hg : ∀ y : T, ⊥ < g y) :
    ⊥ < ⨅ y : T, g y := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  have hfin : ⊥ < ⨅ k : Fin n, g (e.symm k) :=
    ng59_bot_lt_iInf_fin hbot n (fun k => g (e.symm k)) (fun k => hg (e.symm k))
  have hle : (⨅ k : Fin n, g (e.symm k)) ≤ ⨅ y : T, g y := by
    apply le_iInf
    intro y
    have h1 : (⨅ k : Fin n, g (e.symm k)) ≤ g (e.symm (e y)) :=
      iInf_le (fun k : Fin n => g (e.symm k)) (e y)
    exact le_trans h1 (le_of_eq (congrArg g (e.symm_apply_apply y)))
  exact lt_of_lt_of_le hfin hle

theorem ng59_col_eq_bot_iff {D S T : Type} [CompleteLinearOrder D] [Finite T]
    (u : Res D) (minlaw : ∀ a b, u.mul a b = min a b)
    (hbot : (⊥ : D) < ⊤)
    (p : S → T → D) (B : Set T) (y₀ : T) (l : B → D)
    (hl : ∀ x : S, p x y₀ = ⨅ b : B, u.imp (l b) (p x b.val)) (x : S) :
    p x y₀ = ⊥ ↔ ∃ b : B, l b ≠ ⊥ ∧ p x b.val = ⊥ := by
  constructor
  · intro hpx
    by_contra hno
    have hpos : ∀ b : B, (⊥ : D) < u.imp (l b) (p x b.val) := by
      intro b
      by_cases hlb : l b = ⊥
      · rw [hlb, (res_top u ⊥ (p x b.val)).mpr bot_le]
        exact hbot
      · have hpb : p x b.val ≠ ⊥ := fun h => hno ⟨b, hlb, h⟩
        have hlt : (⊥ : D) < p x b.val := lt_of_le_of_ne bot_le (Ne.symm hpb)
        exact lt_of_lt_of_le hlt (ng59_le_imp u minlaw (l b) (p x b.val))
    let g' : T → D := fun y => if hy : y ∈ B then u.imp (l ⟨y, hy⟩) (p x y) else ⊤
    have hg' : ∀ y : T, (⊥ : D) < g' y := by
      intro y
      by_cases hy : y ∈ B
      · have h2 : g' y = u.imp (l ⟨y, hy⟩) (p x y) := by
          dsimp only [g']
          exact dite_eq_left hy
        rw [h2]
        exact hpos ⟨y, hy⟩
      · have h2 : g' y = ⊤ := by
          dsimp only [g']
          exact dite_eq_right hy
        rw [h2]
        exact hbot
    have hinf_pos : (⊥ : D) < ⨅ y : T, g' y :=
      ng59_bot_lt_iInf_of_finite hbot hg'
    have hle : (⨅ y : T, g' y) ≤ ⨅ b : B, u.imp (l b) (p x b.val) := by
      apply le_iInf
      intro b
      have h1 : (⨅ y : T, g' y) ≤ g' b.val := iInf_le g' b.val
      have h2 : g' b.val = u.imp (l b) (p x b.val) := by
        dsimp only [g']
        exact dite_eq_left b.property
      exact le_trans h1 (le_of_eq h2)
    have hpx_pos : (⊥ : D) < p x y₀ := by
      rw [hl x]
      exact lt_of_lt_of_le hinf_pos hle
    exact ne_of_lt hpx_pos hpx.symm
  · rintro ⟨b, hlb, hpb⟩
    have hlt : p x b.val < l b := by
      rw [hpb]
      exact lt_of_le_of_ne bot_le (Ne.symm hlb)
    have himp : u.imp (l b) (p x b.val) = ⊥ :=
      Eq.trans (ng59_imp_eq_of_lt u minlaw hlt) hpb
    have hle : p x y₀ ≤ ⊥ := by
      rw [hl x]
      exact le_trans (iInf_le (fun b' : B => u.imp (l b') (p x b'.val)) b) (le_of_eq himp)
    exact le_antisymm hle bot_le

theorem ng59_yRedF_imp_yRedK_negP {D S T : Type} [CompleteLinearOrder D] [Finite T]
    (u : Res D) (minlaw : ∀ a b, u.mul a b = min a b)
    (p : S → T → D) (B : Set T) (hRed : YRedF u p B) :
    YRedK u (negP u p) B := by
  intro l₀
  by_cases hbot_eq : (⊥ : D) = ⊤
  · refine ⟨fun _ => ⊥, ?_⟩
    have hall : ∀ a : D, a = ⊥ := fun a =>
      le_antisymm (le_trans le_top (le_of_eq hbot_eq.symm)) bot_le
    funext x
    exact Eq.trans (hall _) (hall _).symm
  · have hbot : (⊥ : D) < ⊤ := lt_of_le_of_ne bot_le hbot_eq
    let f : T → B → D := fun y => Classical.choose (ng59_yRedF_col_rep u p B hRed y)
    have hf : ∀ (y : T) (x : S), p x y = ⨅ b : B, u.imp (f y b) (p x b.val) :=
      fun y => Classical.choose_spec (ng59_yRedF_col_rep u p B hRed y)
    have hiff : ∀ (y : T) (x : S), p x y = ⊥ ↔ ∃ b : B, f y b ≠ ⊥ ∧ p x b.val = ⊥ :=
      fun y x => ng59_col_eq_bot_iff u minlaw hbot p B y (f y) (hf y) x
    let l : B → D := fun b => ⨅ y : T, if f y b ≠ ⊥ then l₀ y else ⊤
    refine ⟨l, ?_⟩
    funext x
    change (⨅ y : T, u.imp (negL u (p x y)) (l₀ y)) =
      (⨅ b : B, u.imp (negL u (p x b.val)) (l b))
    apply le_antisymm
    · apply le_iInf
      intro b
      by_cases hpb : p x b.val = ⊥
      · rw [ng59_imp_negL_of_eq_bot u hpb (l b)]
        dsimp only [l]
        apply le_iInf
        intro y
        by_cases hfyb : f y b ≠ ⊥
        · rw [ite_eq_left hfyb]
          have hpy : p x y = ⊥ := (hiff y x).mpr ⟨b, hfyb, hpb⟩
          have h1 : (⨅ y' : T, u.imp (negL u (p x y')) (l₀ y')) ≤
              u.imp (negL u (p x y)) (l₀ y) :=
            iInf_le (fun y' : T => u.imp (negL u (p x y')) (l₀ y')) y
          exact le_trans h1 (le_of_eq (ng59_imp_negL_of_eq_bot u hpy (l₀ y)))
        · rw [ite_eq_right hfyb]
          exact le_top
      · rw [ng59_imp_negL_of_ne_bot u minlaw hpb (l b)]
        exact le_top
    · apply le_iInf
      intro y
      by_cases hpy : p x y = ⊥
      · rw [ng59_imp_negL_of_eq_bot u hpy (l₀ y)]
        obtain ⟨b, hfyb, hpb⟩ := (hiff y x).mp hpy
        have h1 : (⨅ b' : B, u.imp (negL u (p x b'.val)) (l b')) ≤
            u.imp (negL u (p x b.val)) (l b) :=
          iInf_le (fun b' : B => u.imp (negL u (p x b'.val)) (l b')) b
        have h1' : (⨅ b' : B, u.imp (negL u (p x b'.val)) (l b')) ≤ l b :=
          le_trans h1 (le_of_eq (ng59_imp_negL_of_eq_bot u hpb (l b)))
        have h2 : l b ≤ if f y b ≠ ⊥ then l₀ y else ⊤ :=
          iInf_le (fun y' : T => if f y' b ≠ ⊥ then l₀ y' else ⊤) y
        have h2' : l b ≤ l₀ y :=
          le_trans h2 (le_of_eq (ite_eq_left hfyb))
        exact le_trans h1' h2'
      · rw [ng59_imp_negL_of_ne_bot u minlaw hpy (l₀ y)]
        exact le_top

def claim_35 : Prop := ∀ {D S T : Type} [CompleteLinearOrder D] [Finite T]
    (u : Res D), (∀ a b, u.mul a b = min a b) →
    ∀ (p : S → T → D) (B : Set T), YRedF u p B → YRedK u (negP u p) B

theorem prove_claim_35 : claim_35 :=
  fun u m p B h => ng59_yRedF_imp_yRedK_negP u m p B h

def wineTop : Fin 5 := ⟨4, Nat.lt_succ_self 4⟩

def wineBot : Fin 5 := ⟨0, Nat.zero_lt_succ 4⟩

def wineLeNat : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => wineLeNat a b

def wineEqNat : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => wineEqNat a b

def wineMin (a b : Fin 5) : Fin 5 :=
  match wineLeNat a.val b.val with
  | true => a
  | false => b

def wineMax (a b : Fin 5) : Fin 5 :=
  match wineLeNat a.val b.val with
  | true => b
  | false => a

def wineEq (a b : Fin 5) : Bool :=
  wineEqNat a.val b.val

theorem wineTop_eq : wineTop = (⊤ : Fin 5) :=
  le_antisymm le_top (show (⊤ : Fin 5).val ≤ 4 from Nat.le_of_succ_le_succ (⊤ : Fin 5).isLt)

theorem wineBot_eq : wineBot = (⊥ : Fin 5) :=
  le_antisymm (show 0 ≤ (⊥ : Fin 5).val from Nat.zero_le (⊥ : Fin 5).val) bot_le

theorem wineLeNat_eq_true : ∀ a b : Nat, wineLeNat a b = true ↔ a ≤ b
  | 0, _ => ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  | _ + 1, 0 => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | a + 1, b + 1 =>
    (wineLeNat_eq_true a b).trans ⟨Nat.succ_le_succ, Nat.le_of_succ_le_succ⟩

theorem wineEqNat_eq_true : ∀ a b : Nat, wineEqNat a b = true ↔ a = b
  | 0, 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | 0, _ + 1 => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | _ + 1, 0 => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | a + 1, b + 1 =>
    (wineEqNat_eq_true a b).trans ⟨congrArg Nat.succ, Nat.succ.inj⟩

theorem wineEq_eq_true (a b : Fin 5) : wineEq a b = true ↔ a = b :=
  (wineEqNat_eq_true a.val b.val).trans ⟨Fin.ext, congrArg Fin.val⟩

theorem wineMin_eq (a b : Fin 5) : wineMin a b = a ⊓ b := by
  unfold wineMin
  cases h : wineLeNat a.val b.val with
  | true =>
    have hle : a ≤ b := (wineLeNat_eq_true a.val b.val).mp h
    exact le_antisymm (le_inf le_rfl hle) inf_le_left
  | false =>
    have hnot : ¬ a ≤ b := fun hle => by
      have ht : wineLeNat a.val b.val = true := (wineLeNat_eq_true a.val b.val).mpr hle
      rw [h] at ht
      cases ht
    have hba : b ≤ a := (le_total a b).resolve_left hnot
    exact le_antisymm (le_inf hba le_rfl) inf_le_right

theorem wineMax_eq (a b : Fin 5) : wineMax a b = a ⊔ b := by
  unfold wineMax
  cases h : wineLeNat a.val b.val with
  | true =>
    have hle : a ≤ b := (wineLeNat_eq_true a.val b.val).mp h
    exact le_antisymm le_sup_right (sup_le hle le_rfl)
  | false =>
    have hnot : ¬ a ≤ b := fun hle => by
      have ht : wineLeNat a.val b.val = true := (wineLeNat_eq_true a.val b.val).mpr hle
      rw [h] at ht
      cases ht
    have hba : b ≤ a := (le_total a b).resolve_left hnot
    exact le_antisymm le_sup_left (sup_le le_rfl hba)

theorem wineMin_top_left (a : Fin 5) : wineMin wineTop a = a := by
  rw [wineMin_eq, wineTop_eq]
  exact le_antisymm inf_le_right (le_inf le_top le_rfl)

def wineAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | a :: l =>
    match p a with
    | true => wineAll p l
    | false => false

theorem wineAll_eq_true {α : Type} (p : α → Bool) (l : List α) :
    wineAll p l = true ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil =>
    constructor
    · intro _ x hx
      simp at hx
    · intro _
      rfl
  | cons a l ih =>
    constructor
    · intro h x hx
      cases ha : p a with
      | false =>
        simp only [wineAll, ha] at h
        cases h
      | true =>
        simp only [wineAll, ha] at h
        rcases List.mem_cons.mp hx with rfl | htl
        · exact ha
        · exact ih.mp h x htl
    · intro h
      have ha : p a = true := h a (List.mem_cons.mpr (Or.inl rfl))
      have htl : wineAll p l = true :=
        ih.mpr (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))
      simp only [wineAll, ha, htl]

def wineFoldInf {α : Type} (l : List α) (f : α → Fin 5) : Fin 5 :=
  List.foldr (fun a acc => wineMin (f a) acc) wineTop l

def wineFoldSup {α : Type} (l : List α) (f : α → Fin 5) : Fin 5 :=
  List.foldr (fun a acc => wineMax (f a) acc) wineBot l

theorem wineFoldInf_le {α : Type} (l : List α) (f : α → Fin 5) :
    ∀ a ∈ l, wineFoldInf l f ≤ f a := by
  induction l with
  | nil =>
    intro a ha
    simp at ha
  | cons hd tl ih =>
    intro a ha
    change wineMin (f hd) (wineFoldInf tl f) ≤ f a
    rw [wineMin_eq]
    rcases List.mem_cons.mp ha with rfl | htl
    · exact inf_le_left
    · exact le_trans inf_le_right (ih a htl)

theorem wineLe_foldInf {α : Type} (l : List α) (f : α → Fin 5) (b : Fin 5) :
    (∀ a ∈ l, b ≤ f a) → b ≤ wineFoldInf l f := by
  induction l with
  | nil =>
    intro _
    change b ≤ wineTop
    rw [wineTop_eq]
    exact le_top
  | cons hd tl ih =>
    intro h
    change b ≤ wineMin (f hd) (wineFoldInf tl f)
    rw [wineMin_eq]
    exact le_inf (h hd (List.mem_cons.mpr (Or.inl rfl)))
      (ih (fun a ha => h a (List.mem_cons.mpr (Or.inr ha))))

theorem wineLe_foldSup {α : Type} (l : List α) (f : α → Fin 5) :
    ∀ a ∈ l, f a ≤ wineFoldSup l f := by
  induction l with
  | nil =>
    intro a ha
    simp at ha
  | cons hd tl ih =>
    intro a ha
    change f a ≤ wineMax (f hd) (wineFoldSup tl f)
    rw [wineMax_eq]
    rcases List.mem_cons.mp ha with rfl | htl
    · exact le_sup_left
    · exact le_trans (ih a htl) le_sup_right

theorem wineFoldSup_le {α : Type} (l : List α) (f : α → Fin 5) (b : Fin 5) :
    (∀ a ∈ l, f a ≤ b) → wineFoldSup l f ≤ b := by
  induction l with
  | nil =>
    intro _
    change wineBot ≤ b
    rw [wineBot_eq]
    exact bot_le
  | cons hd tl ih =>
    intro h
    change wineMax (f hd) (wineFoldSup tl f) ≤ b
    rw [wineMax_eq]
    exact sup_le (h hd (List.mem_cons.mpr (Or.inl rfl)))
      (ih (fun a ha => h a (List.mem_cons.mpr (Or.inr ha))))

theorem wineInfFin_eq {n : Nat} (f : Fin n → Fin 5) :
    wineFoldInf (List.finRange n) f = ⨅ a : Fin n, f a :=
  le_antisymm
    (le_iInf fun a => wineFoldInf_le (List.finRange n) f a (by simp))
    (wineLe_foldInf (List.finRange n) f (⨅ a : Fin n, f a) fun a _ => iInf_le f a)

theorem wineSupFin_eq {n : Nat} (f : Fin n → Fin 5) :
    wineFoldSup (List.finRange n) f = ⨆ a : Fin n, f a :=
  le_antisymm
    (wineFoldSup_le (List.finRange n) f (⨆ a : Fin n, f a) fun a _ => le_iSup f a)
    (iSup_le fun a => wineLe_foldSup (List.finRange n) f a (by simp))

theorem wineAllFin_eq_true {n : Nat} (p : Fin n → Bool) :
    wineAll p (List.finRange n) = true ↔ ∀ a : Fin n, p a = true :=
  (wineAll_eq_true p (List.finRange n)).trans
    ⟨fun h a => h a (by simp), fun h a _ => h a⟩

theorem wineInfKeep_eq (keep : Fin 7 → Bool) (f : Fin 7 → Fin 5) :
    (⨅ y : {j : Fin 7 // keep j = true}, f y.val) =
      ⨅ j : Fin 7, match keep j with | true => f j | false => wineTop := by
  apply le_antisymm
  · apply le_iInf
    intro j
    cases hj : keep j with
    | true =>
      exact iInf_le (fun y : {j : Fin 7 // keep j = true} => f y.val) ⟨j, hj⟩
    | false =>
      change (⨅ y : {j : Fin 7 // keep j = true}, f y.val) ≤ wineTop
      rw [wineTop_eq]
      exact le_top
  · apply le_iInf
    intro y
    have h1 := iInf_le (fun j : Fin 7 =>
      match keep j with | true => f j | false => wineTop) y.val
    rw [y.property] at h1
    exact h1

def wineBuildCols (keep : Fin 7 → Bool) (f : Fin 7 → Fin 5) :
    List (Fin 7) → List (Fin 7 × Fin 5)
  | [] => []
  | j :: js =>
    match keep j with
    | true => (j, f j) :: wineBuildCols keep f js
    | false => wineBuildCols keep f js

def wineFoldCols (g : Fin 7 → Fin 5 → Fin 5) (cols : List (Fin 7 × Fin 5)) : Fin 5 :=
  List.foldr (fun jl acc => wineMin (g jl.1 jl.2) acc) wineTop cols

theorem wineFoldCols_build (keep : Fin 7 → Bool) (f : Fin 7 → Fin 5)
    (g : Fin 7 → Fin 5 → Fin 5) (js : List (Fin 7)) :
    wineFoldCols g (wineBuildCols keep f js) =
      wineFoldInf js (fun j' =>
        match keep j' with
        | true => g j' (f j')
        | false => wineTop) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change wineFoldCols g
        (match keep j with
        | true => (j, f j) :: wineBuildCols keep f js
        | false => wineBuildCols keep f js) =
      wineMin
        (match keep j with
        | true => g j (f j)
        | false => wineTop)
        (wineFoldInf js (fun j' =>
          match keep j' with
          | true => g j' (f j')
          | false => wineTop))
    cases keep j with
    | true =>
      change wineMin (g j (f j)) (wineFoldCols g (wineBuildCols keep f js)) =
        wineMin (g j (f j))
          (wineFoldInf js (fun j' =>
            match keep j' with
            | true => g j' (f j')
            | false => wineTop))
      rw [ih]
    | false =>
      change wineFoldCols g (wineBuildCols keep f js) =
        wineMin wineTop
          (wineFoldInf js (fun j' =>
            match keep j' with
            | true => g j' (f j')
            | false => wineTop))
      rw [ih, wineMin_top_left]

theorem wineFoldCols_eq_iInf (keep : Fin 7 → Bool) (f : Fin 7 → Fin 5)
    (g : Fin 7 → Fin 5 → Fin 5) :
    wineFoldCols g (wineBuildCols keep f (List.finRange 7)) =
      ⨅ y : {j : Fin 7 // keep j = true}, g y.val (f y.val) := by
  rw [wineFoldCols_build, wineInfFin_eq]
  exact (wineInfKeep_eq keep (fun j => g j (f j))).symm

def wineToF (imp : Fin 5 → Fin 5 → Fin 5) (p : Fin 5 → Fin 7 → Fin 5)
    (m : Fin 5 → Fin 5) (j : Fin 7) : Fin 5 :=
  wineFoldInf (List.finRange 5) (fun x => imp (m x) (p x j))

def wineToK (mul : Fin 5 → Fin 5 → Fin 5) (p : Fin 5 → Fin 7 → Fin 5)
    (m : Fin 5 → Fin 5) (j : Fin 7) : Fin 5 :=
  wineFoldSup (List.finRange 5) (fun x => mul (m x) (p x j))

theorem wineClF_eval (r : Res (Fin 5)) (p : Fin 5 → Fin 7 → Fin 5) (keep : Fin 7 → Bool)
    (m : Fin 5 → Fin 5) (x : Fin 5) :
    wineFoldCols (fun j l => r.imp l (p x j))
      (wineBuildCols keep (fun j => wineToF r.imp p m j) (List.finRange 7)) =
      clF r (fun x' (y : {j : Fin 7 // keep j = true}) => p x' y.val) m x := by
  rw [wineFoldCols_eq_iInf]
  change (⨅ y : {j : Fin 7 // keep j = true}, r.imp (wineToF r.imp p m y.val) (p x y.val)) =
    ⨅ y : {j : Fin 7 // keep j = true}, r.imp (⨅ x' : Fin 5, r.imp (m x') (p x' y.val)) (p x y.val)
  exact congrArg (fun f : {j : Fin 7 // keep j = true} → Fin 5 => ⨅ y, f y) (funext fun y => by
    unfold wineToF
    rw [wineInfFin_eq])

theorem wineClK_eval (r : Res (Fin 5)) (p : Fin 5 → Fin 7 → Fin 5) (keep : Fin 7 → Bool)
    (m : Fin 5 → Fin 5) (x : Fin 5) :
    wineFoldCols (fun j l => r.imp (p x j) l)
      (wineBuildCols keep (fun j => wineToK r.mul p m j) (List.finRange 7)) =
      clK r (fun x' (y : {j : Fin 7 // keep j = true}) => p x' y.val) m x := by
  rw [wineFoldCols_eq_iInf]
  change (⨅ y : {j : Fin 7 // keep j = true}, r.imp (p x y.val) (wineToK r.mul p m y.val)) =
    ⨅ y : {j : Fin 7 // keep j = true}, r.imp (p x y.val) (⨆ x' : Fin 5, r.mul (m x') (p x' y.val))
  exact congrArg (fun f : {j : Fin 7 // keep j = true} → Fin 5 => ⨅ y, f y) (funext fun y => by
    unfold wineToK
    rw [wineSupFin_eq])

theorem wineClF_kept (r : Res (Fin 5)) (p : Fin 5 → Fin 7 → Fin 5) (keep : Fin 7 → Bool)
    (y : Fin 7) (hy : keep y = true) :
    clF r (fun x' (j : {j : Fin 7 // keep j = true}) => p x' j.val) (fun x => p x y) =
      (fun x => p x y) := by
  funext x
  let q : Fin 5 → {j : Fin 7 // keep j = true} → Fin 5 := fun x' j => p x' j.val
  let y0 : {j : Fin 7 // keep j = true} := ⟨y, hy⟩
  apply le_antisymm
  · have h1 : clF r q (fun x' => p x' y) x ≤ r.imp (toF r q (fun x' => p x' y) y0) (p x y) :=
      iInf_le (fun j : {j : Fin 7 // keep j = true} =>
        r.imp (toF r q (fun x' => p x' y) j) (q x j)) y0
    have htop : toF r q (fun x' => p x' y) y0 = ⊤ :=
      le_antisymm le_top
        (le_iInf fun x' => le_of_eq ((res_top r (p x' y) (p x' y)).mpr le_rfl).symm)
    rw [htop, res_unit] at h1
    exact h1
  · change p x y ≤ ⨅ j : {j : Fin 7 // keep j = true}, r.imp (toF r q (fun x' => p x' y) j) (p x j.val)
    apply le_iInf
    intro j
    apply r.adj.mp
    rw [r.comm]
    exact le_trans
      (res_mono r (iInf_le (fun x' : Fin 5 => r.imp (p x' y) (p x' j.val)) x) le_rfl)
      (res_eval r (p x y) (p x j.val))

theorem wineClK_kept (r : Res (Fin 5)) (p : Fin 5 → Fin 7 → Fin 5) (keep : Fin 7 → Bool)
    (y : Fin 7) (hy : keep y = true) (t : Fin 5) :
    clK r (fun x' (j : {j : Fin 7 // keep j = true}) => p x' j.val)
        (fun x => r.imp (p x y) t) =
      (fun x => r.imp (p x y) t) := by
  funext x
  let q : Fin 5 → {j : Fin 7 // keep j = true} → Fin 5 := fun x' j => p x' j.val
  let m : Fin 5 → Fin 5 := fun x' => r.imp (p x' y) t
  let y0 : {j : Fin 7 // keep j = true} := ⟨y, hy⟩
  apply le_antisymm
  · have h1 : clK r q m x ≤ r.imp (p x y) (toK r q m y0) :=
      iInf_le (fun j : {j : Fin 7 // keep j = true} =>
        r.imp (q x j) (toK r q m j)) y0
    have h2 : toK r q m y0 ≤ t :=
      iSup_le fun x' => res_eval r (p x' y) t
    have h3 : r.imp (p x y) (toK r q m y0) ≤ r.imp (p x y) t :=
      r.adj.mp (le_trans (res_eval r (p x y) (toK r q m y0)) h2)
    exact le_trans h1 h3
  · change m x ≤ ⨅ j : {j : Fin 7 // keep j = true}, r.imp (p x j.val) (toK r q m j)
    apply le_iInf
    intro j
    apply r.adj.mp
    exact le_iSup (fun x' : Fin 5 => r.mul (m x') (p x' j.val)) x

def wineCheckColF (imp : Fin 5 → Fin 5 → Fin 5) (p : Fin 5 → Fin 7 → Fin 5)
    (keep : Fin 7 → Bool) (y : Fin 7) : Bool :=
  match keep y with
  | true => true
  | false =>
    let cols := wineBuildCols keep (fun j => wineToF imp p (fun x => p x y) j) (List.finRange 7)
    wineAll (fun x =>
      wineEq (wineFoldCols (fun j l => imp l (p x j)) cols) (p x y)) (List.finRange 5)

def wineCheckColK (mul imp : Fin 5 → Fin 5 → Fin 5) (p : Fin 5 → Fin 7 → Fin 5)
    (keep : Fin 7 → Bool) (y : Fin 7) (t : Fin 5) : Bool :=
  let m : Fin 5 → Fin 5 := fun x => imp (p x y) t
  let cols := wineBuildCols keep (fun j => wineToK mul p m j) (List.finRange 7)
  wineAll (fun x =>
    wineEq (wineFoldCols (fun j l => imp (p x j) l) cols) (m x)) (List.finRange 5)

def wineBoolF (r : Res (Fin 5)) (p : Fin 5 → Fin 7 → Fin 5) (keep : Fin 7 → Bool) : Bool :=
  wineAll (wineCheckColF r.imp p keep) (List.finRange 7)

def wineBoolK (r : Res (Fin 5)) (p : Fin 5 → Fin 7 → Fin 5) (keep : Fin 7 → Bool) : Bool :=
  wineAll (fun y =>
    match keep y with
    | true => true
    | false => wineAll (wineCheckColK r.mul r.imp p keep y) (List.finRange 5))
    (List.finRange 7)

theorem wineCheckColF_eq_true (r : Res (Fin 5)) (p : Fin 5 → Fin 7 → Fin 5)
    (keep : Fin 7 → Bool) (y : Fin 7) :
    wineCheckColF r.imp p keep y = true ↔
      clF r (fun x (j : {j : Fin 7 // keep j = true}) => p x j.val) (fun x => p x y) =
        (fun x => p x y) := by
  unfold wineCheckColF
  cases hk : keep y with
  | true =>
    constructor
    · intro _
      exact wineClF_kept r p keep y hk
    · intro _
      rfl
  | false =>
    change wineAll (fun x =>
      wineEq
        (wineFoldCols (fun j l => r.imp l (p x j))
          (wineBuildCols keep (fun j => wineToF r.imp p (fun x' => p x' y) j) (List.finRange 7)))
        (p x y)) (List.finRange 5) = true ↔
      clF r (fun x (j : {j : Fin 7 // keep j = true}) => p x j.val) (fun x => p x y) =
        (fun x => p x y)
    rw [wineAllFin_eq_true]
    constructor
    · intro h
      funext x
      have hx := (wineEq_eq_true _ _).mp (h x)
      rw [wineClF_eval r p keep (fun x' => p x' y) x] at hx
      exact hx
    · intro h x
      apply (wineEq_eq_true _ _).mpr
      rw [wineClF_eval r p keep (fun x' => p x' y) x]
      exact congrFun h x

theorem wineCheckColK_eq_true (r : Res (Fin 5)) (p : Fin 5 → Fin 7 → Fin 5)
    (keep : Fin 7 → Bool) (y : Fin 7) (t : Fin 5) :
    wineCheckColK r.mul r.imp p keep y t = true ↔
      clK r (fun x (j : {j : Fin 7 // keep j = true}) => p x j.val)
          (fun x => r.imp (p x y) t) =
        (fun x => r.imp (p x y) t) := by
  change wineAll (fun x =>
    wineEq
      (wineFoldCols (fun j l => r.imp (p x j) l)
        (wineBuildCols keep
          (fun j => wineToK r.mul p (fun x' => r.imp (p x' y) t) j) (List.finRange 7)))
      (r.imp (p x y) t)) (List.finRange 5) = true ↔
    clK r (fun x (j : {j : Fin 7 // keep j = true}) => p x j.val)
        (fun x => r.imp (p x y) t) =
      (fun x => r.imp (p x y) t)
  rw [wineAllFin_eq_true]
  constructor
  · intro h
    funext x
    have hx := (wineEq_eq_true _ _).mp (h x)
    rw [wineClK_eval r p keep (fun x' => r.imp (p x' y) t) x] at hx
    exact hx
  · intro h x
    apply (wineEq_eq_true _ _).mpr
    rw [wineClK_eval r p keep (fun x' => r.imp (p x' y) t) x]
    exact congrFun h x

theorem wineF_spec (r : Res (Fin 5)) (p : Fin 5 → Fin 7 → Fin 5) (keep : Fin 7 → Bool) :
    wineBoolF r p keep = true ↔ clF r p = clF r (fun x (y : {j // keep j = true}) => p x y.val) := by
  have hct :
      clF r p = clF r (fun x (y : {j // keep j = true}) => p x y.val) ↔
        ∀ y : Fin 7,
          clF r (fun x (j : {j : Fin 7 // keep j = true}) => p x j.val) (fun x => p x y) =
            (fun x => p x y) :=
    ct_F r p {j : Fin 7 | keep j = true}
  rw [hct]
  unfold wineBoolF
  rw [wineAllFin_eq_true]
  constructor
  · intro h y
    exact (wineCheckColF_eq_true r p keep y).mp (h y)
  · intro h y
    exact (wineCheckColF_eq_true r p keep y).mpr (h y)

theorem wineK_spec (r : Res (Fin 5)) (p : Fin 5 → Fin 7 → Fin 5) (keep : Fin 7 → Bool) :
    wineBoolK r p keep = true ↔ clK r p = clK r (fun x (y : {j // keep j = true}) => p x y.val) := by
  have hct :
      clK r p = clK r (fun x (y : {j // keep j = true}) => p x y.val) ↔
        ∀ (y : Fin 7) (t : Fin 5),
          clK r (fun x (j : {j : Fin 7 // keep j = true}) => p x j.val)
              (fun x => r.imp (p x y) t) =
            (fun x => r.imp (p x y) t) :=
    ct_K r p {j : Fin 7 | keep j = true}
  rw [hct]
  unfold wineBoolK
  rw [wineAllFin_eq_true]
  constructor
  · intro h y t
    cases hk : keep y with
    | true =>
      exact wineClK_kept r p keep y hk t
    | false =>
      have hy := h y
      rw [hk] at hy
      change wineAll (wineCheckColK r.mul r.imp p keep y) (List.finRange 5) = true at hy
      rw [wineAllFin_eq_true] at hy
      exact (wineCheckColK_eq_true r p keep y t).mp (hy t)
  · intro h y
    cases keep y with
    | true =>
      rfl
    | false =>
      change wineAll (wineCheckColK r.mul r.imp p keep y) (List.finRange 5) = true
      rw [wineAllFin_eq_true]
      intro t
      exact (wineCheckColK_eq_true r p keep y t).mpr (h y t)

def wineGimp (a b : Fin 5) : Fin 5 :=
  match wineLeNat a.val b.val with
  | true => wineTop
  | false => b

noncomputable def wineG : Res (Fin 5) where
  mul := wineMin
  imp := wineGimp
  comm := fun a b => by rw [wineMin_eq,wineMin_eq,inf_comm]
  assoc := fun a b c => by simp only [wineMin_eq,inf_assoc]
  unit := fun a => by rw [wineMin_eq,inf_top_eq]
  adj := by
    intro a b c
    rw [wineMin_eq, inf_le_iff]
    unfold wineGimp
    cases h : wineLeNat b.val c.val with
    | true =>
      have e : b ≤ c := (wineLeNat_eq_true _ _).mp h
      simp [wineTop_eq,e]
    | false =>
      have e : ¬ b ≤ c := fun u => Bool.false_ne_true (h.symm.trans ((wineLeNat_eq_true _ _).mpr u))
      simp [e]

def wineLmul (a b : Fin 5) : Fin 5 :=
  ⟨a.val + b.val - 4,by omega⟩

def wineLimp (a b : Fin 5) : Fin 5 :=
  ⟨min 4 (4 - a.val + b.val),Nat.lt_succ_of_le (min_le_left _ _)⟩

noncomputable def wineL : Res (Fin 5) where
  mul := wineLmul
  imp := wineLimp
  comm := fun a b => by apply Fin.ext; change a.val + b.val - 4 = b.val + a.val - 4; omega
  assoc := by
    intro a b c
    apply Fin.ext
    change (a.val + b.val - 4) + c.val - 4 = a.val + (b.val + c.val - 4) - 4
    omega
  unit := by
    intro a
    rw [← wineTop_eq]
    apply Fin.ext
    change a.val + 4 - 4 = a.val
    omega
  adj := by
    intro a b c
    change a.val + b.val - 4 ≤ c.val ↔ a.val ≤ min 4 (4 - b.val + c.val)
    omega

def wineRaw : Fin 5 → Fin 7 → ℕ :=
  ![![1383,157,262,2000,11500,295,340],
    ![1264,136,202,1680,10000,202,141],
    ![1334,94,236,1700,11000,253,130],
    ![1281,231,240,2400,9800,115,109],
    ![1323,330,228,1850,9800,180,83]]

def wineMatrix : Fin 5 → Fin 7 → Fin 5 :=
  ![![4,1,4,2,4,4,4],
    ![0,1,0,0,0,2,1],
    ![2,0,2,0,3,3,1],
    ![1,2,3,4,0,0,0],
    ![2,4,2,1,0,1,0]]

def wineLow : Fin 7 → ℕ := ![1264,94,202,1680,9800,115,83]
def wineHigh : Fin 7 → ℕ := ![1383,330,262,2400,11500,295,340]

def wineQuant (x a b : ℕ) : ℕ := (8*(x-a)+(b-a))/(2*(b-a))

def claim_36 : Prop := (∀ j, wineLow j < wineHigh j ∧
    (∃ i, wineRaw i j = wineLow j) ∧ (∃ i, wineRaw i j = wineHigh j)) ∧
  ∀ i j, wineLow j ≤ wineRaw i j ∧ wineRaw i j ≤ wineHigh j ∧
    (wineMatrix i j).val = wineQuant (wineRaw i j) (wineLow j) (wineHigh j)

theorem prove_claim_36 : claim_36 := by
  unfold claim_36
  decide +kernel

def wineDel (i j : Fin 7) := !(wineEqNat j.val i.val)

def wineOnly (i j : Fin 7) := wineEqNat j.val i.val

noncomputable def wineRun (r : Res (Fin 5)) (k : Fin 7 → Fin 7 → Bool) (i : Fin 7) :
    Bool × Bool × Bool :=
  (wineBoolF r wineMatrix (k i),wineBoolK r wineMatrix (k i),
    wineBoolK r (negP r wineMatrix) (k i))

def wineExpectG : Fin 7 → Bool × Bool × Bool :=
  ![(false,false,true),(false,false,false),(false,true,true),(false,false,true),
    (true,false,true),(false,false,false),(false,false,false)]

def wineExpectL : Fin 7 → Bool × Bool × Bool :=
  ![(true,false,true),(false,false,false),(false,true,false),(false,false,false),
    (false,false,false),(false,false,false),(false,false,false)]

def wineProps (r : Res (Fin 5)) (B : Set (Fin 7)) (w : Bool × Bool × Bool) :=
  (YRedF r wineMatrix B ↔ w.1 = true) ∧
  (YRedK r wineMatrix B ↔ w.2.1 = true) ∧
  (YRedK r (negP r wineMatrix) B ↔ w.2.2 = true)

theorem wineCorrect (r : Res (Fin 5)) (k : Fin 7 → Fin 7 → Bool) (i : Fin 7) :
    wineProps r {j | k i j = true} (wineRun r k i) :=
  ⟨(yF_iff r wineMatrix _).trans (wineF_spec r wineMatrix (k i)).symm,
   (yK_iff r wineMatrix _).trans (wineK_spec r wineMatrix (k i)).symm,
   (yK_iff r (negP r wineMatrix) _).trans (wineK_spec r (negP r wineMatrix) (k i)).symm⟩

theorem wineKeepDel (i : Fin 7) : {j | wineDel i j = true} = ({i} : Set (Fin 7))ᶜ := by
  ext j
  simp only [wineDel,mem_ofPred_eq,mem_compl_iff,mem_singleton_iff]
  rw [Fin.ext_iff,← wineEqNat_eq_true]
  cases wineEqNat j.val i.val <;> decide

theorem wineKeepOnly (i : Fin 7) : {j | wineOnly i j = true} = ({i} : Set (Fin 7)) := by
  ext j
  simp [wineOnly,wineEqNat_eq_true,← Fin.ext_iff]

theorem wineGdel : ∀ i, wineRun wineG wineDel i = wineExpectG i := by decide +kernel

theorem wineLdel : ∀ i, wineRun wineL wineDel i = wineExpectL i := by decide +kernel

theorem wineGonly : ∀ i, wineRun wineG wineOnly i = (false,false,false) := by decide +kernel

theorem wineLonly : ∀ i, wineRun wineL wineOnly i = (false,false,false) := by decide +kernel

def wineCounts (v : Fin 7 → Bool × Bool × Bool) :=
  let rows := (List.finRange 7).map v
  (rows.countP (fun a => a.1),rows.countP (fun a => a.2.1),rows.countP (fun a => a.2.2))

def claim_37 : Prop :=
  (∀ i : Fin 7, wineProps wineG ({i} : Set (Fin 7))ᶜ (wineExpectG i) ∧
    wineProps wineL ({i} : Set (Fin 7))ᶜ (wineExpectL i)) ∧
  wineCounts (wineRun wineG wineDel) = (1,1,4) ∧ wineCounts (wineRun wineL wineDel) = (1,1,1)

theorem prove_claim_37 : claim_37 := by
  refine ⟨fun i => ?_,?_,?_⟩
  · rw [← wineKeepDel,← wineGdel,← wineLdel]
    exact ⟨wineCorrect _ _ _,wineCorrect _ _ _⟩
  · rw [funext wineGdel]
    decide +kernel
  · rw [funext wineLdel]
    decide +kernel

def claim_38 : Prop := ∀ i : Fin 7,
    wineProps wineG {i} (false,false,false) ∧ wineProps wineL {i} (false,false,false)

theorem prove_claim_38 : claim_38 := by
  intro i
  have g := wineCorrect wineG wineOnly i
  have l := wineCorrect wineL wineOnly i
  rw [wineKeepOnly,wineGonly] at g
  rw [wineKeepOnly,wineLonly] at l
  exact ⟨g,l⟩

def wineFset (r : Res (Fin 5)) : Set (Fin 7) :=
  {i | YRedF r wineMatrix ({i} : Set (Fin 7))ᶜ}

def wineKset (r : Res (Fin 5)) : Set (Fin 7) :=
  {i | YRedK r wineMatrix ({i} : Set (Fin 7))ᶜ}

def wineNset (r : Res (Fin 5)) : Set (Fin 7) :=
  {i | YRedK r (negP r wineMatrix) ({i} : Set (Fin 7))ᶜ}

def claim_39 : Prop :=
  (2 : Fin 7) ∈ wineNset wineG ∧ (2 : Fin 7) ∉ wineFset wineG ∧
  (4 : Fin 7) ∈ wineFset wineG ∧ (4 : Fin 7) ∉ wineKset wineG ∧
  wineFset wineL = wineNset wineL ∧ DoubleNeg wineL ∧ ¬ DoubleNeg wineG ∧
  wineFset wineG ⊂ wineNset wineG ∧ wineKset wineG ⊂ wineNset wineG ∧
  ¬ wineFset wineG ⊆ wineKset wineG ∧ ¬ wineKset wineG ⊆ wineFset wineG

theorem prove_claim_39 : claim_39 := by
  have e (i : Fin 7) := (prove_claim_37.1 i).1
  have a : (2 : Fin 7) ∈ wineNset wineG := (e 2).2.2.mpr rfl
  have b : (2 : Fin 7) ∉ wineFset wineG := fun h => Bool.false_ne_true ((e 2).1.mp h)
  have c : (4 : Fin 7) ∈ wineFset wineG := (e 4).1.mpr rfl
  have d : (4 : Fin 7) ∉ wineKset wineG := fun h => Bool.false_ne_true ((e 4).2.1.mp h)
  have f : (2 : Fin 7) ∈ wineKset wineG := (e 2).2.1.mpr rfl
  have g : (4 : Fin 7) ∈ wineNset wineG := (e 4).2.2.mpr rfl
  have j : ∀ i, (wineExpectG i).2.1 = true → (wineExpectG i).2.2 = true := by decide +kernel
  refine ⟨a,b,c,d,?_,?_,?_,⟨?_,fun v => b (v a)⟩,⟨?_,fun v => d (v g)⟩,
    fun v => d (v c),fun v => b (v f)⟩
  · ext i
    have h := (prove_claim_37.1 i).2
    have w : ∀ i, (wineExpectL i).1 = (wineExpectL i).2.2 := by decide +kernel
    exact h.1.trans (by rw [w]; exact h.2.2.symm)
  · unfold DoubleNeg
    decide +kernel
  · intro h
    have t := h 1
    exact (by decide +kernel : negL wineG (negL wineG 1) ≠ 1) t
  · intro i hi
    exact prove_claim_35 wineG (fun s t => wineMin_eq s t) wineMatrix _ hi
  · exact fun i h => (e i).2.2.mpr (j i ((e i).2.1.mp h))

def claim_40 : Prop := (¬ wineFset wineG ⊆ wineNset wineG) ∧
    (¬ wineNset wineG ⊆ wineFset wineG) ∧ (¬ wineKset wineG ⊆ wineNset wineG) ∧
    (¬ wineNset wineG ⊆ wineKset wineG) ∧ (¬ wineFset wineG ⊆ wineKset wineG) ∧
    (¬ wineKset wineG ⊆ wineFset wineG)

theorem refute_claim_40 : ¬ claim_40 :=
  fun h => h.1 (prove_claim_39.2.2.2.2.2.2.2.1.1)

abbrev exr_frameHeyting (L : Type) [Order.Frame L] : HeytingAlgebra L where
  himp a b := sSup {c : L | c ⊓ a ≤ b}
  le_himp_iff := by
    intro a b c
    constructor
    · intro h
      calc a ⊓ b ≤ sSup {d : L | d ⊓ b ≤ c} ⊓ b := inf_le_inf h le_rfl
        _ = ⨆ d ∈ {d : L | d ⊓ b ≤ c}, d ⊓ b := by rw [sSup_inf_eq]
        _ ≤ c := iSup₂_le fun _ hd => hd
    · intro h
      exact le_sSup h
  compl a := sSup {c : L | c ⊓ a ≤ ⊥}
  himp_bot := by
    intro _
    rfl

def frameRes (L : Type) [Order.Frame L] : Res L where
  mul := (· ⊓ ·)
  imp := (exr_frameHeyting L).himp
  comm := inf_comm
  assoc := inf_assoc
  unit := inf_top_eq
  adj := by
    intro a b c
    exact ((exr_frameHeyting L).le_himp_iff a b c).symm

theorem exr_frameRes_doubleNeg (L : Type) [Order.Frame L] :
    DoubleNeg (frameRes L) ↔ ∀ x : L, x ⊔ (frameRes L).imp x ⊥ = ⊤ := by
  constructor
  · intro h x
    have hneg : negL (frameRes L) (x ⊔ negL (frameRes L) x) = ⊥ := by
      apply le_bot_iff.mp
      have h1 : negL (frameRes L) (x ⊔ negL (frameRes L) x) ≤ negL (frameRes L) x := by
        apply ((frameRes L).adj).mp
        calc negL (frameRes L) (x ⊔ negL (frameRes L) x) ⊓ x
            ≤ negL (frameRes L) (x ⊔ negL (frameRes L) x) ⊓ (x ⊔ negL (frameRes L) x) :=
              inf_le_inf le_rfl le_sup_left
          _ ≤ ⊥ := res_eval (frameRes L) (x ⊔ negL (frameRes L) x) ⊥
      calc negL (frameRes L) (x ⊔ negL (frameRes L) x)
          = negL (frameRes L) (x ⊔ negL (frameRes L) x) ⊓
              negL (frameRes L) (x ⊔ negL (frameRes L) x) := (inf_idem _).symm
        _ ≤ negL (frameRes L) (x ⊔ negL (frameRes L) x) ⊓ negL (frameRes L) x :=
            inf_le_inf le_rfl h1
        _ ≤ negL (frameRes L) (x ⊔ negL (frameRes L) x) ⊓ (x ⊔ negL (frameRes L) x) :=
            inf_le_inf le_rfl le_sup_right
        _ ≤ ⊥ := res_eval (frameRes L) (x ⊔ negL (frameRes L) x) ⊥
    have hbot : negL (frameRes L) ⊥ = ⊤ := (res_top (frameRes L) ⊥ ⊥).mpr le_rfl
    calc x ⊔ (frameRes L).imp x ⊥
        = negL (frameRes L) (negL (frameRes L) (x ⊔ negL (frameRes L) x)) := (h _).symm
      _ = negL (frameRes L) ⊥ := by rw [hneg]
      _ = ⊤ := hbot
  · intro h a
    apply le_antisymm
    · calc negL (frameRes L) (negL (frameRes L) a)
          = negL (frameRes L) (negL (frameRes L) a) ⊓ ⊤ := (inf_top_eq _).symm
        _ ≤ negL (frameRes L) (negL (frameRes L) a) ⊓ sSup {a, negL (frameRes L) a} := by
            rw [← h a]
            exact inf_le_inf le_rfl (sup_le (le_sSup (by simp)) (le_sSup (by simp [negL])))
        _ = ⨆ b ∈ ({a, negL (frameRes L) a} : Set L),
              negL (frameRes L) (negL (frameRes L) a) ⊓ b := by rw [inf_sSup_eq]
        _ ≤ a := by
            refine iSup₂_le fun b hb => ?_
            simp only [mem_insert_iff, mem_singleton_iff] at hb
            rcases hb with rfl | rfl
            · exact inf_le_right
            · exact le_trans (res_eval (frameRes L) (negL (frameRes L) a) ⊥) bot_le
    · apply ((frameRes L).adj).mp
      change a ⊓ negL (frameRes L) a ≤ ⊥
      rw [inf_comm]
      exact res_eval (frameRes L) a ⊥

theorem exr_frameRes_doubleNeg_himp (L : Type) [Order.Frame L] :
    letI _inst : HeytingAlgebra L := exr_frameHeyting L;
    DoubleNeg (frameRes L) ↔ ∀ x : L, x ⊔ (x ⇨ ⊥) = ⊤ := by
  exact exr_frameRes_doubleNeg L

theorem exr_completeBooleanAlgebra_doubleNeg (L : Type) [CompleteBooleanAlgebra L] :
    DoubleNeg (frameRes L) := by
  rw [exr_frameRes_doubleNeg]
  intro x
  have hcx : xᶜ ≤ (frameRes L).imp x ⊥ :=
    ((frameRes L).adj).mp (le_of_eq compl_inf_eq_bot)
  exact top_le_iff.mp (by
    calc (⊤ : L) = x ⊔ xᶜ := sup_compl_eq_top.symm
      _ ≤ x ⊔ (frameRes L).imp x ⊥ := sup_le_sup le_rfl hcx)

noncomputable def lawRes : Res (OrderDual ENNReal) where
  mul a b := OrderDual.toDual (OrderDual.ofDual a + OrderDual.ofDual b)
  imp a b := OrderDual.toDual (OrderDual.ofDual b - OrderDual.ofDual a)
  comm a b := congrArg OrderDual.toDual (add_comm (OrderDual.ofDual a) (OrderDual.ofDual b))
  assoc a b c := by
    simp only [OrderDual.ofDual_toDual, add_assoc]
  unit a := by
    rw [OrderDual.ofDual_top, ENNReal.bot_eq_zero, add_zero, OrderDual.toDual_ofDual]
  adj := by
    intro a b c
    have h1 : OrderDual.toDual (OrderDual.ofDual a + OrderDual.ofDual b) ≤ c ↔
        OrderDual.ofDual c ≤ OrderDual.ofDual a + OrderDual.ofDual b := by
      rw [← OrderDual.ofDual_le_ofDual, OrderDual.ofDual_toDual]
    have h2 : a ≤ OrderDual.toDual (OrderDual.ofDual c - OrderDual.ofDual b) ↔
        OrderDual.ofDual c - OrderDual.ofDual b ≤ OrderDual.ofDual a := by
      rw [← OrderDual.ofDual_le_ofDual, OrderDual.ofDual_toDual]
    rw [h1, h2]
    exact tsub_le_iff_right.symm

theorem exr_lawRes_mul_bot (a : OrderDual ENNReal) : lawRes.mul a ⊥ = ⊥ := by
  change OrderDual.toDual (OrderDual.ofDual a + OrderDual.ofDual (⊥ : OrderDual ENNReal)) = ⊥
  rw [OrderDual.ofDual_bot]
  have htop : OrderDual.ofDual a + (⊤ : ENNReal) = ⊤ := ENNReal.add_eq_top.mpr (Or.inr rfl)
  rw [htop, OrderDual.toDual_top]

theorem exr_lawRes_bot_mul (a : OrderDual ENNReal) : lawRes.mul ⊥ a = ⊥ := by
  rw [lawRes.comm, exr_lawRes_mul_bot]

theorem exr_lawRes_imp_toDual (p q : ENNReal) :
    lawRes.imp (OrderDual.toDual p) (OrderDual.toDual q) = OrderDual.toDual (q - p) := by
  change OrderDual.toDual (OrderDual.ofDual (OrderDual.toDual q) -
    OrderDual.ofDual (OrderDual.toDual p)) = OrderDual.toDual (q - p)
  simp only [OrderDual.ofDual_toDual]

theorem exr_ennreal_top_sub (p : ENNReal) :
    (⊤ : ENNReal) - p = if p < ⊤ then ⊤ else 0 := by
  split_ifs with hp
  · have htop : (⊤ : ENNReal) - p + p = ⊤ := top_le_iff.mp (tsub_le_iff_right.mp le_rfl)
    rcases ENNReal.add_eq_top.mp htop with h | h
    · exact h
    · exact absurd h (ne_of_lt hp)
  · have hpeq : p = ⊤ := top_le_iff.mp (not_lt.mp hp)
    rw [hpeq]
    exact le_antisymm (tsub_le_iff_right.mpr (le_of_eq (zero_add _).symm)) zero_le

theorem exr_lawRes_imp_eq (p q : ENNReal) :
    lawRes.imp (OrderDual.toDual p) (OrderDual.toDual q) =
      OrderDual.toDual (if p < q then q - p else 0) := by
  rw [exr_lawRes_imp_toDual]
  split_ifs with h
  · rfl
  · congr 1
    exact le_antisymm
      (tsub_le_iff_right.mpr (by rw [zero_add]; exact not_lt.mp h)) zero_le

theorem exr_lawRes_imp_top (p : ENNReal) :
    lawRes.imp (OrderDual.toDual p) (OrderDual.toDual (⊤ : ENNReal)) =
      OrderDual.toDual (if p < ⊤ then (⊤ : ENNReal) else 0) := by
  rw [exr_lawRes_imp_toDual, exr_ennreal_top_sub]

theorem exr_lawRes_imp_from_top (q : ENNReal) :
    lawRes.imp (OrderDual.toDual (⊤ : ENNReal)) (OrderDual.toDual q) = OrderDual.toDual 0 := by
  rw [exr_lawRes_imp_eq, ite_eq_right (not_lt_of_ge le_top)]

theorem exr_lawRes_neg (p : ENNReal) :
    negL lawRes (OrderDual.toDual p) =
      OrderDual.toDual (if p < ⊤ then (⊤ : ENNReal) else 0) := by
  change lawRes.imp (OrderDual.toDual p) (⊥ : OrderDual ENNReal) = _
  rw [← OrderDual.toDual_top, exr_lawRes_imp_top]

theorem exr_lawRes_not_doubleNeg : ¬ DoubleNeg lawRes := by
  intro h
  have h1 : (1 : ENNReal) < ⊤ := lt_top_iff_ne_top.mpr ENNReal.one_ne_top
  have hdn := h (OrderDual.toDual (1 : ENNReal))
  rw [exr_lawRes_neg, ite_eq_left h1, exr_lawRes_neg, ite_eq_right (lt_irrefl _)] at hdn
  exact zero_ne_one (OrderDual.toDual.injective hdn)

theorem exr_ennreal_sub_sub_cancel {u a : ENNReal} (hua : u ≤ a) (ha : a < ⊤) :
    a - (a - u) = u := by
  have hu : u < ⊤ := lt_of_le_of_lt hua ha
  set x : NNReal := a.toNNReal
  set y : NNReal := u.toNNReal
  have hx : (x : ENNReal) = a := ENNReal.coe_toNNReal (ne_of_lt ha)
  have hy : (y : ENNReal) = u := ENNReal.coe_toNNReal (ne_of_lt hu)
  rw [← hx, ← hy] at hua ⊢
  have hyx : y ≤ x := ENNReal.coe_le_coe.mp hua
  rw [← ENNReal.coe_sub, ← ENNReal.coe_sub]
  congr 1
  apply NNReal.coe_injective
  rw [NNReal.coe_sub (tsub_le_iff_right.mpr (le_add_of_nonneg_right zero_le)),
    NNReal.coe_sub hyx]
  exact sub_sub_cancel (x : ℝ) (y : ℝ)

theorem exr_lawRes_doubleImp_bot {u a : ENNReal} (hua : u ≤ a) (ha : a < ⊤) :
    lawRes.imp (lawRes.imp (OrderDual.toDual u) ⊥) ⊥ = ⊤ := by
  have hu : u < ⊤ := lt_of_le_of_lt hua ha
  change negL lawRes (negL lawRes (OrderDual.toDual u)) = ⊤
  rw [exr_lawRes_neg, ite_eq_left hu, exr_lawRes_neg, ite_eq_right (lt_irrefl _)]
  rw [← ENNReal.bot_eq_zero, OrderDual.toDual_bot]

theorem exr_lawRes_doubleImp_val {u a : ENNReal} (hua : u ≤ a) (ha : a < ⊤) :
    lawRes.imp (lawRes.imp (OrderDual.toDual u) (OrderDual.toDual a)) (OrderDual.toDual a) =
      OrderDual.toDual u := by
  rw [exr_lawRes_imp_toDual, exr_lawRes_imp_toDual, exr_ennreal_sub_sub_cancel hua ha]

theorem exr_lawRes_doubleImp_inf {u a : ENNReal} (hua : u ≤ a) (ha : a < ⊤) :
    lawRes.imp (lawRes.imp (OrderDual.toDual u) ⊥) ⊥ ⊓
      lawRes.imp (lawRes.imp (OrderDual.toDual u) (OrderDual.toDual a)) (OrderDual.toDual a) =
      OrderDual.toDual u := by
  rw [exr_lawRes_doubleImp_bot hua ha, exr_lawRes_doubleImp_val hua ha, top_inf_eq]

theorem exr_lawRes_doubleImp_ne {u a : ENNReal} (hu0 : 0 < u) (hua : u ≤ a) (ha : a < ⊤) :
    lawRes.imp (lawRes.imp (OrderDual.toDual u) ⊥) ⊥ ⊓
      lawRes.imp (lawRes.imp (OrderDual.toDual u) (OrderDual.toDual a)) (OrderDual.toDual a) ≠
      lawRes.imp (lawRes.imp (OrderDual.toDual u) ⊥) ⊥ := by
  rw [exr_lawRes_doubleImp_inf hua ha, exr_lawRes_doubleImp_bot hua ha]
  intro h
  have h0 : u = 0 := by
    have hof := congrArg OrderDual.ofDual h
    rw [OrderDual.ofDual_toDual, OrderDual.ofDual_top, ENNReal.bot_eq_zero] at hof
    exact hof
  exact ne_of_gt hu0 h0

theorem exr_zero_val : ((0 : unitInterval) : ℝ) = 0 := rfl

theorem exr_one_val : ((1 : unitInterval) : ℝ) = 1 := rfl

theorem exr_unit_bot_eq_zero : (⊥ : unitInterval) = 0 :=
  le_antisymm bot_le (by
    change ((0 : unitInterval) : ℝ) ≤ (⊥ : unitInterval).val
    rw [exr_zero_val]
    exact (⊥ : unitInterval).2.1)

theorem exr_unit_top_eq_one : (⊤ : unitInterval) = 1 :=
  le_antisymm (by
    change (⊤ : unitInterval).val ≤ ((1 : unitInterval) : ℝ)
    rw [exr_one_val]
    exact (⊤ : unitInterval).2.2) le_top

noncomputable def gdRes : Res unitInterval where
  mul p q := p ⊓ q
  imp p q := if p ≤ q then 1 else q
  comm := inf_comm
  assoc := inf_assoc
  unit := inf_top_eq
  adj := by
    intro a b c
    split_ifs with hbc
    · refine ⟨fun _ => ?_, fun _ => le_trans inf_le_right hbc⟩
      rw [← exr_unit_top_eq_one]
      exact le_top
    · constructor
      · intro h
        rcases le_total a b with hab | hba
        · rwa [inf_eq_left.mpr hab] at h
        · rw [inf_eq_right.mpr hba] at h
          exact absurd h hbc
      · intro h
        exact le_trans inf_le_left h

theorem exr_gdRes_doubleImp_zero {u : unitInterval} (hu0 : 0 < u) :
    gdRes.imp (gdRes.imp u 0) 0 = 1 := by
  change (if (if u ≤ 0 then (1 : unitInterval) else 0) ≤ 0 then 1 else 0) = 1
  rw [ite_eq_right (not_le_of_gt hu0), ite_eq_left le_rfl]

theorem exr_gdRes_doubleImp_val {u a : unitInterval} (hua : u ≤ a) (ha1 : a < 1) :
    gdRes.imp (gdRes.imp u a) a = a := by
  change (if (if u ≤ a then (1 : unitInterval) else a) ≤ a then 1 else a) = a
  rw [ite_eq_left hua, ite_eq_right (not_le_of_gt ha1)]

theorem exr_gdRes_doubleImp_inf {u a : unitInterval} (hu0 : 0 < u) (hua : u ≤ a) (ha1 : a < 1) :
    gdRes.imp (gdRes.imp u 0) 0 ⊓ gdRes.imp (gdRes.imp u a) a = a := by
  rw [exr_gdRes_doubleImp_zero hu0, exr_gdRes_doubleImp_val hua ha1, ← exr_unit_top_eq_one,
    top_inf_eq]

theorem exr_gdRes_doubleImp_ne {u a : unitInterval} (hu0 : 0 < u) (hua : u ≤ a) (ha1 : a < 1) :
    gdRes.imp (gdRes.imp u 0) 0 ⊓ gdRes.imp (gdRes.imp u a) a ≠
      gdRes.imp (gdRes.imp u 0) 0 := by
  rw [exr_gdRes_doubleImp_inf hu0 hua ha1, exr_gdRes_doubleImp_zero hu0]
  exact ne_of_lt ha1

theorem exr_gdRes_not_doubleNeg : ¬ DoubleNeg gdRes := by
  intro h
  let u : unitInterval := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
  have hu0 : (0 : unitInterval) < u := by
    change ((0 : unitInterval) : ℝ) < u.val
    rw [exr_zero_val]
    change (0 : ℝ) < (1 : ℝ) / 2
    norm_num
  have hdn : gdRes.imp (gdRes.imp u 0) 0 = u := by
    simpa [negL, exr_unit_bot_eq_zero] using h u
  rw [exr_gdRes_doubleImp_zero hu0] at hdn
  have hval : ((1 : unitInterval) : ℝ) = u.val := congrArg Subtype.val hdn
  rw [exr_one_val] at hval
  change (1 : ℝ) = (1 : ℝ) / 2 at hval
  norm_num at hval

noncomputable def exr_prMul (p q : unitInterval) : unitInterval :=
  ⟨p.val * q.val, mul_nonneg p.2.1 q.2.1,
    calc p.val * q.val ≤ 1 * 1 := mul_le_mul p.2.2 q.2.2 q.2.1 zero_le_one
      _ = 1 := one_mul 1⟩

noncomputable def exr_prImp (p q : unitInterval) : unitInterval :=
  if h : p ≤ q then 1
  else
    have hqp : q.val < p.val := lt_of_not_ge h
    have hp0 : 0 < p.val := lt_of_le_of_lt q.2.1 hqp
    have hle1 : q.val / p.val ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ hp0
      rw [div_mul_cancel₀ q.val (ne_of_gt hp0), one_mul]
      exact le_of_lt hqp
    ⟨q.val / p.val, div_nonneg q.2.1 (le_of_lt hp0), hle1⟩

theorem exr_prImp_val (p q : unitInterval) :
    (exr_prImp p q).val = if p ≤ q then 1 else q.val / p.val := by
  by_cases h : p ≤ q
  · unfold exr_prImp
    rw [dite_eq_left h, ite_eq_left h, exr_one_val]
  · unfold exr_prImp
    rw [dite_eq_right h, ite_eq_right h]

noncomputable def prRes : Res unitInterval where
  mul := exr_prMul
  imp := exr_prImp
  comm a b := Subtype.ext (mul_comm a.val b.val)
  assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  unit a := by
    apply Subtype.ext
    change a.val * (⊤ : unitInterval).val = a.val
    rw [exr_unit_top_eq_one, exr_one_val, mul_one]
  adj := by
    intro a b c
    change a.val * b.val ≤ c.val ↔ a.val ≤ (exr_prImp b c).val
    rw [exr_prImp_val]
    by_cases hbc : b ≤ c
    · rw [ite_eq_left hbc]
      refine ⟨fun _ => a.2.2, fun _ => ?_⟩
      calc a.val * b.val ≤ 1 * b.val := mul_le_mul_of_nonneg_right a.2.2 b.2.1
        _ = b.val := one_mul b.val
        _ ≤ c.val := hbc
    · rw [ite_eq_right hbc]
      have hcb : c.val < b.val := lt_of_not_ge hbc
      have hb0 : 0 < b.val := lt_of_le_of_lt c.2.1 hcb
      constructor
      · intro h
        exact le_of_mul_le_mul_right (by rwa [div_mul_cancel₀ c.val (ne_of_gt hb0)]) hb0
      · intro h
        have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hb0)
        rwa [div_mul_cancel₀ c.val (ne_of_gt hb0)] at hmul

theorem exr_prRes_imp_zero {u : unitInterval} (hu0 : 0 < u) :
    prRes.imp u 0 = 0 := by
  apply Subtype.ext
  change (exr_prImp u 0).val = (0 : unitInterval).val
  rw [exr_prImp_val, ite_eq_right (not_le_of_gt hu0), exr_zero_val, zero_div]

theorem exr_prRes_doubleImp_zero {u : unitInterval} (hu0 : 0 < u) :
    prRes.imp (prRes.imp u 0) 0 = 1 := by
  rw [exr_prRes_imp_zero hu0]
  change exr_prImp 0 0 = 1
  unfold exr_prImp
  exact dite_eq_left le_rfl

theorem exr_prRes_doubleImp_val {u a : unitInterval} (hua : u ≤ a) (ha1 : a < 1) :
    prRes.imp (prRes.imp u a) a = a := by
  have h1 : prRes.imp u a = 1 := by
    change exr_prImp u a = 1
    unfold exr_prImp
    exact dite_eq_left hua
  rw [h1]
  apply Subtype.ext
  change (exr_prImp 1 a).val = a.val
  rw [exr_prImp_val, ite_eq_right (not_le_of_gt ha1), exr_one_val, div_one]

theorem exr_prRes_doubleImp_inf {u a : unitInterval} (hu0 : 0 < u) (hua : u ≤ a) (ha1 : a < 1) :
    prRes.imp (prRes.imp u 0) 0 ⊓ prRes.imp (prRes.imp u a) a = a := by
  rw [exr_prRes_doubleImp_zero hu0, exr_prRes_doubleImp_val hua ha1, ← exr_unit_top_eq_one,
    top_inf_eq]

theorem exr_prRes_doubleImp_ne {u a : unitInterval} (hu0 : 0 < u) (hua : u ≤ a) (ha1 : a < 1) :
    prRes.imp (prRes.imp u 0) 0 ⊓ prRes.imp (prRes.imp u a) a ≠
      prRes.imp (prRes.imp u 0) 0 := by
  rw [exr_prRes_doubleImp_inf hu0 hua ha1, exr_prRes_doubleImp_zero hu0]
  exact ne_of_lt ha1

theorem exr_prRes_not_doubleNeg : ¬ DoubleNeg prRes := by
  intro h
  let u : unitInterval := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
  have hu0 : (0 : unitInterval) < u := by
    change ((0 : unitInterval) : ℝ) < u.val
    rw [exr_zero_val]
    change (0 : ℝ) < (1 : ℝ) / 2
    norm_num
  have hdn : prRes.imp (prRes.imp u 0) 0 = u := by
    simpa [negL, exr_unit_bot_eq_zero] using h u
  rw [exr_prRes_doubleImp_zero hu0] at hdn
  have hval : ((1 : unitInterval) : ℝ) = u.val := congrArg Subtype.val hdn
  rw [exr_one_val] at hval
  change (1 : ℝ) = (1 : ℝ) / 2 at hval
  norm_num at hval

open Filter Topology

theorem ltN_nonneg (x : ↥unitInterval) : (0 : ℝ) ≤ (x : ℝ) :=
  (x.2 : (0 : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1).1

theorem ltN_le_one_real (x : ↥unitInterval) : (x : ℝ) ≤ 1 :=
  (x.2 : (0 : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1).2

theorem ltN_coe_one : ((1 : ↥unitInterval) : ℝ) = 1 := by
  simp

theorem ltN_coe_zero : ((0 : ↥unitInterval) : ℝ) = 0 := by
  simp

theorem ltN_top_eq_one : (⊤ : ↥unitInterval) = 1 :=
  le_antisymm (Subtype.coe_le_coe.mp (by rw [ltN_coe_one]; exact ltN_le_one_real ⊤)) le_top

theorem ltN_bot_eq_zero : (⊥ : ↥unitInterval) = 0 :=
  le_antisymm bot_le (Subtype.coe_le_coe.mp (by rw [ltN_coe_zero]; exact ltN_nonneg ⊥))

theorem ltN_isLUB_val {S : Set ↥unitInterval} {a : ↥unitInterval}
    (ha : IsLUB S a) (hS : S.Nonempty) :
    IsLUB (Subtype.val '' S) (a : ℝ) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact Subtype.coe_le_coe.mpr (ha.1 hx)
  · intro c hc
    by_cases h1 : (1 : ℝ) ≤ c
    · exact le_trans (ltN_le_one_real a) h1
    · have hc1 : c ≤ 1 := le_of_lt (not_le.mp h1)
      rcases hS with ⟨x₀, hx₀⟩
      have hc0 : (0 : ℝ) ≤ c := le_trans (ltN_nonneg x₀) (hc ⟨x₀, hx₀, rfl⟩)
      have hmem : c ∈ unitInterval := ⟨hc0, hc1⟩
      have hub : (⟨c, hmem⟩ : ↥unitInterval) ∈ upperBounds S := by
        intro x hx
        exact Subtype.coe_le_coe.mp (hc ⟨x, hx, rfl⟩)
      exact Subtype.coe_le_coe.mpr (ha.2 hub)

theorem ltN_mem_closure_of_isLUB {S : Set ↥unitInterval} {a : ↥unitInterval}
    (ha : IsLUB S a) (hS : S.Nonempty) :
    a ∈ closure S := by
  have hcl : (a : ℝ) ∈ closure (Subtype.val '' S) :=
    (ltN_isLUB_val ha hS).mem_closure (hS.image Subtype.val)
  rw [mem_closure_iff]
  intro o ho hao
  have ho' : ∃ t : Set ℝ, IsOpen t ∧ Subtype.val ⁻¹' t = o := isOpen_induced_iff.mp ho
  rcases ho' with ⟨t, ht, rfl⟩
  rcases mem_closure_iff.mp hcl t ht hao with ⟨y, hyt, x, hxS, rfl⟩
  exact ⟨x, hyt, hxS⟩

theorem ltN_map_sSup_of_leftContinuous
    (f : ↥unitInterval → ↥unitInterval)
    (hf : Monotone f)
    (hlc : ∀ a, ContinuousWithinAt f (Set.Iic a) a)
    (S : Set ↥unitInterval) (hS : S.Nonempty) :
    f (sSup S) = sSup (f '' S) := by
  apply le_antisymm
  · have hsub : S ⊆ Set.Iic (sSup S) := fun x hx => le_sSup hx
    have hcl : sSup S ∈ closure S := ltN_mem_closure_of_isLUB (isLUB_sSup S) hS
    have : Filter.NeBot (nhdsWithin (sSup S) S) := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have htend : Filter.Tendsto (fun x => (f x : ℝ)) (nhdsWithin (sSup S) S)
        (nhds (f (sSup S) : ℝ)) :=
      (continuous_subtype_val.tendsto (f (sSup S))).comp ((hlc (sSup S)).mono hsub)
    have hev : Filter.Eventually (fun x => (f x : ℝ) ≤ ((sSup (f '' S) : ↥unitInterval) : ℝ))
        (nhdsWithin (sSup S) S) :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
        (show f x ≤ sSup (f '' S) from le_sSup ⟨x,hx,rfl⟩)
    exact Subtype.coe_le_coe.mp (le_of_tendsto htend hev)
  · apply sSup_le
    rintro _ ⟨x, hx, rfl⟩
    exact hf (le_sSup hx)

theorem ltN_map_iSup_of_leftContinuous
    (f : ↥unitInterval → ↥unitInterval)
    (hf : Monotone f)
    (hlc : ∀ a, ContinuousWithinAt f (Set.Iic a) a)
    {ι : Type} [Nonempty ι] (g : ι → ↥unitInterval) :
    f (⨆ i, g i) = ⨆ i, f (g i) := by
  calc
    f (⨆ i, g i) = f (sSup (Set.range g)) := by rw [sSup_range]
    _ = sSup (f '' Set.range g) :=
      ltN_map_sSup_of_leftContinuous f hf hlc (Set.range g) (Set.range_nonempty g)
    _ = sSup (Set.range (fun i => f (g i))) := by rw [← Set.range_comp]; rfl
    _ = ⨆ i, f (g i) := sSup_range

theorem ltN_iSup_Iio (a : ↥unitInterval) :
    (⨆ x : ↥(Set.Iio a), x.1) = a := by
  apply le_antisymm
  · exact iSup_le fun x => le_of_lt x.2
  · set s : ↥unitInterval := ⨆ x : ↥(Set.Iio a), x.1
    by_contra hlt
    have hsa : (s : ℝ) < (a : ℝ) := Subtype.coe_lt_coe.mpr (not_le.mp hlt)
    have hm0 : (0 : ℝ) ≤ ((s : ℝ) + (a : ℝ)) / 2 := by
      have hs0 := ltN_nonneg s
      have ha0 := ltN_nonneg a
      linarith
    have hm1 : ((s : ℝ) + (a : ℝ)) / 2 ≤ 1 := by
      have hs1 := ltN_le_one_real s
      have ha1 := ltN_le_one_real a
      linarith
    let m : ↥unitInterval := ⟨((s : ℝ) + (a : ℝ)) / 2, hm0, hm1⟩
    have hsm : s < m :=
      Subtype.coe_lt_coe.mp (by change (s : ℝ) < ((s : ℝ) + (a : ℝ)) / 2; linarith)
    have hma : m < a :=
      Subtype.coe_lt_coe.mp (by change ((s : ℝ) + (a : ℝ)) / 2 < (a : ℝ); linarith)
    have hms : m ≤ s := le_iSup (fun x : ↥(Set.Iio a) => x.1) ⟨m, hma⟩
    exact lt_irrefl s (lt_of_lt_of_le hsm hms)

theorem ltN_leftContinuous_of_iSup_directed
    (f : ↥unitInterval → ↥unitInterval)
    (hf : Monotone f)
    (hnet : ∀ (ι : Type) [Preorder ι] [Nonempty ι],
      (∀ i j : ι, ∃ k : ι, i ≤ k ∧ j ≤ k) →
      ∀ g : ι → ↥unitInterval, Monotone g → f (⨆ i, g i) = ⨆ i, f (g i)) :
    ∀ a, ContinuousWithinAt f (Set.Iic a) a := by
  intro a
  rw [ContinuousWithinAt, Filter.tendsto_def]
  intro s hs
  by_cases ha0 : a = ⊥
  · have hfa : f a ∈ s := mem_of_mem_nhds hs
    refine Filter.mem_of_superset self_mem_nhdsWithin ?_
    intro t ht
    have hta : t = a := le_antisymm ht (by rw [ha0]; exact bot_le)
    change f t ∈ s
    rw [hta]
    exact hfa
  · have hpos : (⊥ : ↥unitInterval) < a := lt_of_le_of_ne bot_le (Ne.symm ha0)
    have : Nonempty ↥(Set.Iio a) := ⟨⟨⊥, hpos⟩⟩
    have hdir : ∀ i j : ↥(Set.Iio a), ∃ k : ↥(Set.Iio a), i ≤ k ∧ j ≤ k := by
      intro i j
      rcases le_total i j with hij | hji
      · exact ⟨j, hij, le_rfl⟩
      · exact ⟨i, le_rfl, hji⟩
    have hsup : f a = ⨆ x : ↥(Set.Iio a), f x.1 := by
      have h1 := hnet ↥(Set.Iio a) hdir (fun x : ↥(Set.Iio a) => x.1) (fun _ _ h => h)
      rw [ltN_iSup_Iio a] at h1
      exact h1
    rcases mem_nhds_iff.mp hs with ⟨o, hos, ho, hfao⟩
    have ho' : ∃ U : Set ℝ, IsOpen U ∧ Subtype.val ⁻¹' U = o := isOpen_induced_iff.mp ho
    rcases ho' with ⟨U, hU, rfl⟩
    rcases Metric.isOpen_iff.mp hU (f a : ℝ) hfao with ⟨ε, hε, hball⟩
    by_cases hneg : (f a : ℝ) - ε < 0
    · refine Filter.mem_of_superset self_mem_nhdsWithin ?_
      intro t ht
      suffices (f t : ℝ) ∈ Metric.ball (f a : ℝ) ε from hos (hball this)
      rw [Metric.mem_ball, Real.dist_eq]
      have hle : (f t : ℝ) ≤ (f a : ℝ) := Subtype.coe_le_coe.mpr (hf ht)
      have h0 : (0 : ℝ) ≤ (f t : ℝ) := ltN_nonneg (f t)
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith
    · have hb0 : (0 : ℝ) ≤ (f a : ℝ) - ε := not_lt.mp hneg
      have hb1 : (f a : ℝ) - ε ≤ 1 := by
        have := ltN_le_one_real (f a)
        linarith
      let b : ↥unitInterval := ⟨(f a : ℝ) - ε, hb0, hb1⟩
      have hba : b < f a :=
        Subtype.coe_lt_coe.mp (by change (f a : ℝ) - ε < (f a : ℝ); linarith)
      have hex : ∃ x₀ : ↥(Set.Iio a), b < f x₀.1 := by
        by_contra hall
        have hle : f a ≤ b := by
          rw [hsup]
          exact iSup_le fun x => not_lt.mp fun hlt => hall ⟨x, hlt⟩
        exact lt_irrefl b (lt_of_lt_of_le hba hle)
      rcases hex with ⟨x₀, hx₀⟩
      let V : Set ↥unitInterval := Subtype.val ⁻¹' Set.Ioi (x₀.1 : ℝ)
      have hV_open : IsOpen V :=
        continuous_subtype_val.isOpen_preimage (Set.Ioi (x₀.1 : ℝ)) isOpen_Ioi
      have haV : a ∈ V := x₀.property
      have hV_mem : V ∩ Set.Iic a ∈ nhdsWithin a (Set.Iic a) :=
        Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hV_open.mem_nhds haV)) self_mem_nhdsWithin
      refine Filter.mem_of_superset hV_mem ?_
      rintro t ⟨htV, htIic⟩
      suffices (f t : ℝ) ∈ Metric.ball (f a : ℝ) ε from hos (hball this)
      rw [Metric.mem_ball, Real.dist_eq]
      have hxt_lt : (x₀.1 : ℝ) < (t : ℝ) := htV
      have hxt : x₀.1 ≤ t := le_of_lt (Subtype.coe_lt_coe.mp hxt_lt)
      have h1 : b < f t := lt_of_lt_of_le hx₀ (hf hxt)
      have h1' : (f a : ℝ) - ε < (f t : ℝ) := Subtype.coe_lt_coe.mpr h1
      have h2 : (f t : ℝ) ≤ (f a : ℝ) := Subtype.coe_le_coe.mpr (hf htIic)
      rw [abs_of_nonpos (sub_nonpos.mpr h2)]
      linarith

theorem ltN_leftContinuous_iff_iSup_directed
    (f : ↥unitInterval → ↥unitInterval) (hf : Monotone f) :
    (∀ a, ContinuousWithinAt f (Set.Iic a) a) ↔
    (∀ (ι : Type) [Preorder ι] [Nonempty ι],
      (∀ i j : ι, ∃ k : ι, i ≤ k ∧ j ≤ k) →
      ∀ g : ι → ↥unitInterval, Monotone g → f (⨆ i, g i) = ⨆ i, f (g i)) := by
  constructor
  · intro hlc ι _ hne _ g _
    exact @ltN_map_iSup_of_leftContinuous f hf hlc ι hne g
  · exact ltN_leftContinuous_of_iSup_directed f hf

theorem ltN_tnorm_leftContinuous_iff
    (u : ↥unitInterval → ↥unitInterval → ↥unitInterval)
    (hmono : ∀ a b c d, a ≤ b → c ≤ d → u a c ≤ u b d) :
    (∀ x a, ContinuousWithinAt (fun t => u t x) (Set.Iic a) a) ↔
    (∀ x (ι : Type) [Preorder ι] [Nonempty ι],
      (∀ i j : ι, ∃ k : ι, i ≤ k ∧ j ≤ k) →
      ∀ g : ι → ↥unitInterval, Monotone g → u (⨆ i, g i) x = ⨆ i, u (g i) x) := by
  constructor
  · intro hlc x
    exact (ltN_leftContinuous_iff_iSup_directed (fun t => u t x)
      (fun _ _ h => hmono _ _ _ _ h le_rfl)).mp (hlc x)
  · intro hnet x
    exact (ltN_leftContinuous_iff_iSup_directed (fun t => u t x)
      (fun _ _ h => hmono _ _ _ _ h le_rfl)).mpr (hnet x)

theorem ltN_leftContinuous_of_continuous_left
    (u : ↥unitInterval → ↥unitInterval → ↥unitInterval)
    (hcont : ∀ x, Continuous (fun t => u t x)) :
    ∀ x a, ContinuousWithinAt (fun t => u t x) (Set.Iic a) a :=
  fun x _ => (hcont x).continuousWithinAt

theorem ltN_leftContinuous_of_continuous
    (u : ↥unitInterval → ↥unitInterval → ↥unitInterval)
    (hcont : Continuous (fun p : ↥unitInterval × ↥unitInterval => u p.1 p.2)) :
    ∀ x a, ContinuousWithinAt (fun t => u t x) (Set.Iic a) a := by
  refine ltN_leftContinuous_of_continuous_left u fun x => ?_
  have hpair : Continuous (fun t : ↥unitInterval => (t, x)) :=
    continuous_id.prodMk continuous_const
  exact hcont.comp hpair

noncomputable def ltN_imp
    (u : ↥unitInterval → ↥unitInterval → ↥unitInterval)
    (a b : ↥unitInterval) : ↥unitInterval :=
  sSup {z : ↥unitInterval | u z a ≤ b}

theorem ltN_bot_mul
    (u : ↥unitInterval → ↥unitInterval → ↥unitInterval)
    (hunit : ∀ a, u a 1 = a)
    (hmono : ∀ a b c d, a ≤ b → c ≤ d → u a c ≤ u b d)
    (b : ↥unitInterval) : u ⊥ b = ⊥ := by
  apply le_antisymm _ bot_le
  have hb1 : b ≤ 1 := by
    rw [← ltN_top_eq_one]
    exact le_top
  calc
    u ⊥ b ≤ u ⊥ 1 := hmono ⊥ ⊥ b 1 le_rfl hb1
    _ = ⊥ := hunit ⊥

theorem ltN_sSup_mem_impSet
    (u : ↥unitInterval → ↥unitInterval → ↥unitInterval)
    (hunit : ∀ a, u a 1 = a)
    (hmono : ∀ a b c d, a ≤ b → c ≤ d → u a c ≤ u b d)
    (hlc : ∀ x a, ContinuousWithinAt (fun t => u t x) (Set.Iic a) a)
    (b c : ↥unitInterval) :
    sSup {z : ↥unitInterval | u z b ≤ c} ∈ {z : ↥unitInterval | u z b ≤ c} := by
  set S : Set ↥unitInterval := {z : ↥unitInterval | u z b ≤ c}
  have hS : S.Nonempty := ⟨⊥, by
    change u ⊥ b ≤ c
    rw [ltN_bot_mul u hunit hmono b]
    exact bot_le⟩
  have hsub : S ⊆ Set.Iic (sSup S) := fun z hz => le_sSup hz
  have hcl : sSup S ∈ closure S := ltN_mem_closure_of_isLUB (isLUB_sSup S) hS
  have : Filter.NeBot (nhdsWithin (sSup S) S) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have htend : Filter.Tendsto (fun t => (u t b : ℝ)) (nhdsWithin (sSup S) S)
      (nhds (u (sSup S) b : ℝ)) :=
    (continuous_subtype_val.tendsto (u (sSup S) b)).comp ((hlc b (sSup S)).mono hsub)
  have hev : Filter.Eventually (fun t => (u t b : ℝ) ≤ (c : ℝ)) (nhdsWithin (sSup S) S) :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun z hz => Subtype.coe_le_coe.mpr hz
  change u (sSup S) b ≤ c
  exact Subtype.coe_le_coe.mp (le_of_tendsto htend hev)

theorem ltN_adj
    (u : ↥unitInterval → ↥unitInterval → ↥unitInterval)
    (hunit : ∀ a, u a 1 = a)
    (hmono : ∀ a b c d, a ≤ b → c ≤ d → u a c ≤ u b d)
    (hlc : ∀ x a, ContinuousWithinAt (fun t => u t x) (Set.Iic a) a)
    (a b c : ↥unitInterval) :
    u a b ≤ c ↔ a ≤ ltN_imp u b c := by
  constructor
  · intro hab
    exact le_sSup (s := {z : ↥unitInterval | u z b ≤ c}) hab
  · intro h
    exact le_trans (hmono a (ltN_imp u b c) b b h le_rfl)
      (ltN_sSup_mem_impSet u hunit hmono hlc b c)

theorem ltN_exists_res
    (u : ↥unitInterval → ↥unitInterval → ↥unitInterval)
    (hcomm : ∀ a b, u a b = u b a)
    (hassoc : ∀ a b c, u (u a b) c = u a (u b c))
    (hunit : ∀ a, u a 1 = a)
    (hmono : ∀ a b c d, a ≤ b → c ≤ d → u a c ≤ u b d)
    (hlc : ∀ x a, ContinuousWithinAt (fun t => u t x) (Set.Iic a) a) :
    ∃ r : Res ↥unitInterval, r.mul = u ∧ ∀ a b, r.imp a b = sSup {z | u z a ≤ b} := by
  refine ⟨⟨u, ltN_imp u, hcomm, hassoc, ?_, ?_⟩, rfl, fun a b => rfl⟩
  · intro a
    rw [ltN_top_eq_one]
    exact hunit a
  · intro a b c
    exact ltN_adj u hunit hmono hlc a b c

def mv_Prelinear {L : Type} [CompleteLattice L] (r : Res L) : Prop :=
  ∀ a b : L, r.imp a b ⊔ r.imp b a = ⊤

def mv_Divisible {L : Type} [CompleteLattice L] (r : Res L) : Prop :=
  ∀ a b : L, r.mul a (r.imp a b) = a ⊓ b

def mv_IsBL {L : Type} [CompleteLattice L] (r : Res L) : Prop :=
  mv_Prelinear r ∧ mv_Divisible r

structure mv_CompleteBL (L : Type) [CompleteLattice L] where
  toRes : Res L
  prelinear : mv_Prelinear toRes
  divisible : mv_Divisible toRes

theorem mv_completeBL_isBL {L : Type} [CompleteLattice L] (B : mv_CompleteBL L) :
    mv_IsBL B.toRes :=
  ⟨B.prelinear, B.divisible⟩

def mv_Wajsberg {L : Type} [CompleteLattice L] (r : Res L) : Prop :=
  ∀ a b : L, r.imp (r.imp a b) b = r.imp (r.imp b a) a

structure mv_ChangMV (A : Type) where
  add : A → A → A
  neg : A → A
  zero : A
  add_assoc : ∀ x y z : A, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : A, add x y = add y x
  add_zero : ∀ x : A, add x zero = x
  neg_neg : ∀ x : A, neg (neg x) = x
  add_neg_zero : ∀ x : A, add x (neg zero) = neg zero
  mv_eq : ∀ x y : A, add (neg (add (neg x) y)) y = add (neg (add (neg y) x)) x

def mv_one {A : Type} (M : mv_ChangMV A) : A :=
  M.neg M.zero

def mv_mul {A : Type} (M : mv_ChangMV A) (x y : A) : A :=
  M.neg (M.add (M.neg x) (M.neg y))

def mv_imp {A : Type} (M : mv_ChangMV A) (x y : A) : A :=
  M.add (M.neg x) y

def mv_le {A : Type} (M : mv_ChangMV A) (x y : A) : Prop :=
  M.add (M.neg x) y = M.neg M.zero

def mv_sup {A : Type} (M : mv_ChangMV A) (x y : A) : A :=
  M.add (M.neg (M.add (M.neg x) y)) y

def mv_inf {A : Type} (M : mv_ChangMV A) (x y : A) : A :=
  M.neg (mv_sup M (M.neg x) (M.neg y))

structure mv_CompleteMV (L : Type) [CompleteLattice L] where
  toChang : mv_ChangMV L
  le_iff : ∀ x y : L, mv_le toChang x y ↔ x ≤ y

def mv_oplus {L : Type} [CompleteLattice L] (r : Res L) (x y : L) : L :=
  r.imp (negL r x) y

theorem mv_mul_le_left {L : Type} [CompleteLattice L] (r : Res L) (a b : L) :
    r.mul a b ≤ a := by
  calc
    r.mul a b ≤ r.mul a ⊤ := res_mono r le_rfl le_top
    _ = a := r.unit a

theorem mv_mul_le_right {L : Type} [CompleteLattice L] (r : Res L) (a b : L) :
    r.mul a b ≤ b := by
  rw [r.comm a b]
  exact mv_mul_le_left r b a

theorem mv_imp_refl {L : Type} [CompleteLattice L] (r : Res L) (a : L) :
    r.imp a a = ⊤ :=
  (res_top r a a).mpr le_rfl

theorem mv_imp_top {L : Type} [CompleteLattice L] (r : Res L) (a : L) :
    r.imp a ⊤ = ⊤ :=
  (res_top r a ⊤).mpr le_top

theorem mv_bot_imp {L : Type} [CompleteLattice L] (r : Res L) (a : L) :
    r.imp ⊥ a = ⊤ :=
  (res_top r ⊥ a).mpr bot_le

theorem mv_le_imp {L : Type} [CompleteLattice L] (r : Res L) (a b : L) :
    b ≤ r.imp a b :=
  (r.adj).mp (mv_mul_le_left r b a)

theorem mv_le_imp_imp {L : Type} [CompleteLattice L] (r : Res L) (a b : L) :
    a ≤ r.imp (r.imp a b) b := by
  apply (r.adj).mp
  rw [r.comm a (r.imp a b)]
  exact res_eval r a b

theorem mv_imp_antitone_left {L : Type} [CompleteLattice L] (r : Res L)
    {a a' b : L} (h : a ≤ a') : r.imp a' b ≤ r.imp a b := by
  apply (r.adj).mp
  exact le_trans (res_mono r le_rfl h) (res_eval r a' b)

theorem mv_imp_monotone_right {L : Type} [CompleteLattice L] (r : Res L)
    {a b b' : L} (h : b ≤ b') : r.imp a b ≤ r.imp a b' := by
  apply (r.adj).mp
  exact le_trans (res_eval r a b) h

theorem mv_neg_bot {L : Type} [CompleteLattice L] (r : Res L) :
    negL r ⊥ = ⊤ :=
  mv_bot_imp r ⊥

theorem mv_neg_top {L : Type} [CompleteLattice L] (r : Res L) :
    negL r ⊤ = ⊥ :=
  res_unit r ⊥

theorem mv_neg_antitone {L : Type} [CompleteLattice L] (r : Res L)
    {a b : L} (h : a ≤ b) : negL r b ≤ negL r a :=
  mv_imp_antitone_left r h

theorem mv_imp_inf {L : Type} [CompleteLattice L] (r : Res L) (a b c : L) :
    r.imp a (b ⊓ c) = r.imp a b ⊓ r.imp a c := by
  apply le_antisymm
  · exact le_inf (mv_imp_monotone_right r inf_le_left) (mv_imp_monotone_right r inf_le_right)
  · apply (r.adj).mp
    apply le_inf
    · exact le_trans (res_mono r inf_le_left le_rfl) (res_eval r a b)
    · exact le_trans (res_mono r inf_le_right le_rfl) (res_eval r a c)

theorem mv_sup_imp {L : Type} [CompleteLattice L] (r : Res L) (a b c : L) :
    r.imp (a ⊔ b) c = r.imp a c ⊓ r.imp b c := by
  apply le_antisymm
  · exact le_inf (mv_imp_antitone_left r le_sup_left) (mv_imp_antitone_left r le_sup_right)
  · apply (r.adj).mp
    rw [r.comm (r.imp a c ⊓ r.imp b c) (a ⊔ b)]
    apply (r.adj).mpr
    apply sup_le
    · apply (r.adj).mp
      rw [r.comm a (r.imp a c ⊓ r.imp b c)]
      apply (r.adj).mpr
      exact inf_le_left
    · apply (r.adj).mp
      rw [r.comm b (r.imp a c ⊓ r.imp b c)]
      apply (r.adj).mpr
      exact inf_le_right

theorem mv_neg_sup {L : Type} [CompleteLattice L] (r : Res L) (a b : L) :
    negL r (a ⊔ b) = negL r a ⊓ negL r b :=
  mv_sup_imp r a b ⊥

theorem mv_mul_sup {L : Type} [CompleteLattice L] (r : Res L) (a b c : L) :
    r.mul a (b ⊔ c) = r.mul a b ⊔ r.mul a c := by
  apply le_antisymm
  · rw [r.comm a (b ⊔ c)]
    apply (r.adj).mpr
    apply sup_le
    · apply (r.adj).mp
      rw [r.comm b a]
      exact le_sup_left
    · apply (r.adj).mp
      rw [r.comm c a]
      exact le_sup_right
  · exact sup_le (res_mono r le_rfl le_sup_left) (res_mono r le_rfl le_sup_right)

theorem mv_contrapose {L : Type} [CompleteLattice L] (r : Res L)
    (hdn : DoubleNeg r) (a b : L) :
    r.imp (negL r b) (negL r a) = r.imp a b := by
  calc
    r.imp (negL r b) (negL r a) = r.imp (negL r b) (r.imp a ⊥) := rfl
    _ = r.imp a (r.imp (negL r b) ⊥) := res_comm r (negL r b) a ⊥
    _ = r.imp a (negL r (negL r b)) := rfl
    _ = r.imp a b := by rw [hdn b]

theorem mv_mul_eq_neg_imp_neg {L : Type} [CompleteLattice L] (r : Res L)
    (hdn : DoubleNeg r) (a b : L) :
    r.mul a b = negL r (r.imp a (negL r b)) := by
  calc
    r.mul a b = negL r (negL r (r.mul a b)) := (hdn (r.mul a b)).symm
    _ = negL r (r.imp (r.mul a b) ⊥) := rfl
    _ = negL r (r.imp a (r.imp b ⊥)) := by rw [res_curry r a b ⊥]
    _ = negL r (r.imp a (negL r b)) := rfl

theorem mv_imp_eq_neg_mul_neg {L : Type} [CompleteLattice L] (r : Res L)
    (hdn : DoubleNeg r) (a b : L) :
    r.imp a b = negL r (r.mul a (negL r b)) := by
  calc
    r.imp a b = r.imp a (negL r (negL r b)) := by rw [hdn b]
    _ = r.imp a (r.imp (negL r b) ⊥) := rfl
    _ = r.imp (r.mul a (negL r b)) ⊥ := (res_curry r a (negL r b) ⊥).symm
    _ = negL r (r.mul a (negL r b)) := rfl

theorem mv_neg_imp_eq_mul_neg {L : Type} [CompleteLattice L] (r : Res L)
    (hdn : DoubleNeg r) (a b : L) :
    negL r (r.imp a b) = r.mul a (negL r b) := by
  rw [mv_imp_eq_neg_mul_neg r hdn a b, hdn]

theorem mv_neg_inf {L : Type} [CompleteLattice L] (r : Res L)
    (hdn : DoubleNeg r) (a b : L) :
    negL r (a ⊓ b) = negL r a ⊔ negL r b := by
  have h : negL r (negL r a ⊔ negL r b) = a ⊓ b := by
    rw [mv_neg_sup r (negL r a) (negL r b), hdn a, hdn b]
  calc
    negL r (a ⊓ b) = negL r (negL r (negL r a ⊔ negL r b)) := by rw [h]
    _ = negL r a ⊔ negL r b := hdn (negL r a ⊔ negL r b)

theorem mv_wajsberg_doubleNeg {L : Type} [CompleteLattice L] (r : Res L)
    (hw : mv_Wajsberg r) : DoubleNeg r := by
  intro a
  calc
    negL r (negL r a) = r.imp (r.imp a ⊥) ⊥ := rfl
    _ = r.imp (r.imp ⊥ a) a := hw a ⊥
    _ = r.imp ⊤ a := by rw [mv_bot_imp r a]
    _ = a := res_unit r a

theorem mv_wajsberg_imp_imp_eq_sup {L : Type} [CompleteLattice L] (r : Res L)
    (hw : mv_Wajsberg r) (a b : L) :
    r.imp (r.imp a b) b = a ⊔ b := by
  apply le_antisymm
  · have h1 : r.imp (a ⊔ b) b ≤ r.imp a b := mv_imp_antitone_left r le_sup_left
    have h2 : r.imp (r.imp a b) b ≤ r.imp (r.imp (a ⊔ b) b) b := mv_imp_antitone_left r h1
    have h3 : r.imp (r.imp (a ⊔ b) b) b = a ⊔ b := by
      calc
        r.imp (r.imp (a ⊔ b) b) b = r.imp (r.imp b (a ⊔ b)) (a ⊔ b) := hw (a ⊔ b) b
        _ = r.imp ⊤ (a ⊔ b) := by rw [(res_top r b (a ⊔ b)).mpr le_sup_right]
        _ = a ⊔ b := res_unit r (a ⊔ b)
    rw [h3] at h2
    exact h2
  · exact sup_le (mv_le_imp_imp r a b) (mv_le_imp r (r.imp a b) b)

theorem mv_divisible_imp_imp_eq_sup {L : Type} [CompleteLattice L] (r : Res L)
    (hdiv : mv_Divisible r) (hdn : DoubleNeg r) (a b : L) :
    r.imp (r.imp a b) b = a ⊔ b := by
  have hmul : r.mul (r.imp a b) (negL r b) = negL r (a ⊔ b) := by
    calc
      r.mul (r.imp a b) (negL r b) = r.mul (negL r b) (r.imp a b) := r.comm (r.imp a b) (negL r b)
      _ = r.mul (negL r b) (r.imp (negL r b) (negL r a)) := by rw [mv_contrapose r hdn a b]
      _ = negL r b ⊓ negL r a := hdiv (negL r b) (negL r a)
      _ = negL r a ⊓ negL r b := le_antisymm (le_inf inf_le_right inf_le_left) (le_inf inf_le_right inf_le_left)
      _ = negL r (a ⊔ b) := (mv_neg_sup r a b).symm
  calc
    r.imp (r.imp a b) b = r.imp (r.imp a b) (negL r (negL r b)) := by rw [hdn b]
    _ = r.imp (r.imp a b) (r.imp (negL r b) ⊥) := rfl
    _ = r.imp (r.mul (r.imp a b) (negL r b)) ⊥ := (res_curry r (r.imp a b) (negL r b) ⊥).symm
    _ = negL r (r.mul (r.imp a b) (negL r b)) := rfl
    _ = negL r (negL r (a ⊔ b)) := by rw [hmul]
    _ = a ⊔ b := hdn (a ⊔ b)

theorem mv_divisible_doubleNeg_wajsberg {L : Type} [CompleteLattice L] (r : Res L)
    (hdiv : mv_Divisible r) (hdn : DoubleNeg r) : mv_Wajsberg r := by
  intro a b
  calc
    r.imp (r.imp a b) b = a ⊔ b := mv_divisible_imp_imp_eq_sup r hdiv hdn a b
    _ = b ⊔ a := le_antisymm (sup_le le_sup_right le_sup_left) (sup_le le_sup_right le_sup_left)
    _ = r.imp (r.imp b a) a := (mv_divisible_imp_imp_eq_sup r hdiv hdn b a).symm

theorem mv_wajsberg_divisible {L : Type} [CompleteLattice L] (r : Res L)
    (hw : mv_Wajsberg r) : mv_Divisible r := by
  have hdn : DoubleNeg r := mv_wajsberg_doubleNeg r hw
  intro a b
  have hneg : negL r (r.mul a (r.imp a b)) = negL r a ⊔ negL r b := by
    calc
      negL r (r.mul a (r.imp a b)) = negL r (r.mul (r.imp a b) a) := by rw [r.comm a (r.imp a b)]
      _ = r.imp (r.mul (r.imp a b) a) ⊥ := rfl
      _ = r.imp (r.imp a b) (r.imp a ⊥) := res_curry r (r.imp a b) a ⊥
      _ = r.imp (r.imp a b) (negL r a) := rfl
      _ = r.imp (r.imp (negL r b) (negL r a)) (negL r a) := by rw [mv_contrapose r hdn a b]
      _ = negL r b ⊔ negL r a := mv_wajsberg_imp_imp_eq_sup r hw (negL r b) (negL r a)
      _ = negL r a ⊔ negL r b := le_antisymm (sup_le le_sup_right le_sup_left) (sup_le le_sup_right le_sup_left)
  calc
    r.mul a (r.imp a b) = negL r (negL r (r.mul a (r.imp a b))) := (hdn (r.mul a (r.imp a b))).symm
    _ = negL r (negL r a ⊔ negL r b) := by rw [hneg]
    _ = negL r (negL r a) ⊓ negL r (negL r b) := mv_neg_sup r (negL r a) (negL r b)
    _ = a ⊓ b := by rw [hdn a, hdn b]

theorem mv_wajsberg_prelinear {L : Type} [CompleteLattice L] (r : Res L)
    (hw : mv_Wajsberg r) : mv_Prelinear r := by
  have hdn : DoubleNeg r := mv_wajsberg_doubleNeg r hw
  have hdiv : mv_Divisible r := mv_wajsberg_divisible r hw
  intro a b
  let d : L := a ⊓ b
  let u : L := negL r (r.imp a b)
  let v : L := negL r (r.imp b a)
  let w : L := u ⊓ v
  have had : r.imp a d = r.imp a b := by
    calc
      r.imp a d = r.imp a a ⊓ r.imp a b := mv_imp_inf r a a b
      _ = ⊤ ⊓ r.imp a b := by rw [mv_imp_refl r a]
      _ = r.imp a b := le_antisymm inf_le_right (le_inf le_top le_rfl)
  have hbd : r.imp b d = r.imp b a := by
    calc
      r.imp b d = r.imp b a ⊓ r.imp b b := mv_imp_inf r b a b
      _ = r.imp b a ⊓ ⊤ := by rw [mv_imp_refl r b]
      _ = r.imp b a := le_antisymm inf_le_left (le_inf le_rfl le_top)
  have hu : r.imp (negL r d) u = a := by
    calc
      r.imp (negL r d) u = r.imp (negL r d) (negL r (r.imp a b)) := rfl
      _ = r.imp (r.imp a b) d := mv_contrapose r hdn (r.imp a b) d
      _ = r.imp (r.imp a d) d := by rw [had]
      _ = a ⊔ d := mv_wajsberg_imp_imp_eq_sup r hw a d
      _ = a := le_antisymm (sup_le le_rfl (inf_le_left : a ⊓ b ≤ a)) le_sup_left
  have hv : r.imp (negL r d) v = b := by
    calc
      r.imp (negL r d) v = r.imp (negL r d) (negL r (r.imp b a)) := rfl
      _ = r.imp (r.imp b a) d := mv_contrapose r hdn (r.imp b a) d
      _ = r.imp (r.imp b d) d := by rw [hbd]
      _ = b ⊔ d := mv_wajsberg_imp_imp_eq_sup r hw b d
      _ = b := le_antisymm (sup_le le_rfl (inf_le_right : a ⊓ b ≤ b)) le_sup_left
  have hw_imp : r.imp (negL r d) w = d := by
    calc
      r.imp (negL r d) w = r.imp (negL r d) u ⊓ r.imp (negL r d) v := mv_imp_inf r (negL r d) u v
      _ = a ⊓ b := by rw [hu, hv]
      _ = d := rfl
  have hw_le : w ≤ negL r d := by
    have hd_le : d ≤ r.imp a b := le_trans (inf_le_right : a ⊓ b ≤ b) (mv_le_imp r a b)
    exact le_trans (inf_le_left : u ⊓ v ≤ u) (mv_neg_antitone r hd_le)
  have hw_le_bot : w ≤ ⊥ := by
    calc
      w = negL r d ⊓ w := le_antisymm (le_inf hw_le le_rfl) inf_le_right
      _ = r.mul (negL r d) (r.imp (negL r d) w) := (hdiv (negL r d) w).symm
      _ = r.mul (negL r d) d := by rw [hw_imp]
      _ = r.mul (r.imp d ⊥) d := rfl
      _ ≤ ⊥ := res_eval r d ⊥
  have hw_bot : w = ⊥ := le_antisymm hw_le_bot bot_le
  calc
    r.imp a b ⊔ r.imp b a = negL r (negL r (r.imp a b ⊔ r.imp b a)) := (hdn (r.imp a b ⊔ r.imp b a)).symm
    _ = negL r w := by rw [mv_neg_sup r (r.imp a b) (r.imp b a)]
    _ = negL r ⊥ := by rw [hw_bot]
    _ = ⊤ := mv_neg_bot r

theorem mv_wajsberg_isBL {L : Type} [CompleteLattice L] (r : Res L)
    (hw : mv_Wajsberg r) : mv_IsBL r :=
  ⟨mv_wajsberg_prelinear r hw, mv_wajsberg_divisible r hw⟩

theorem mv_bl_doubleNeg_iff_wajsberg {L : Type} [CompleteLattice L] (r : Res L)
    (hbl : mv_IsBL r) : DoubleNeg r ↔ mv_Wajsberg r :=
  ⟨fun hdn => mv_divisible_doubleNeg_wajsberg r hbl.2 hdn, mv_wajsberg_doubleNeg r⟩

theorem mv_completeBL_doubleNeg_iff_wajsberg {L : Type} [CompleteLattice L]
    (B : mv_CompleteBL L) : DoubleNeg B.toRes ↔ mv_Wajsberg B.toRes :=
  mv_bl_doubleNeg_iff_wajsberg B.toRes (mv_completeBL_isBL B)

theorem mv_wajsberg_iff_bl_and_doubleNeg {L : Type} [CompleteLattice L] (r : Res L) :
    mv_Wajsberg r ↔ mv_IsBL r ∧ DoubleNeg r :=
  ⟨fun hw => ⟨mv_wajsberg_isBL r hw, mv_wajsberg_doubleNeg r hw⟩,
   fun h => mv_divisible_doubleNeg_wajsberg r h.1.2 h.2⟩

theorem mv_oplus_comm {L : Type} [CompleteLattice L] (r : Res L)
    (hdn : DoubleNeg r) (x y : L) :
    mv_oplus r x y = mv_oplus r y x := by
  calc
    mv_oplus r x y = r.imp (negL r x) y := rfl
    _ = r.imp (negL r y) (negL r (negL r x)) := (mv_contrapose r hdn (negL r x) y).symm
    _ = r.imp (negL r y) x := by rw [hdn x]
    _ = mv_oplus r y x := rfl

theorem mv_neg_oplus {L : Type} [CompleteLattice L] (r : Res L)
    (hdn : DoubleNeg r) (x y : L) :
    negL r (mv_oplus r x y) = r.mul (negL r x) (negL r y) :=
  mv_neg_imp_eq_mul_neg r hdn (negL r x) y

theorem mv_oplus_assoc {L : Type} [CompleteLattice L] (r : Res L)
    (hdn : DoubleNeg r) (x y z : L) :
    mv_oplus r (mv_oplus r x y) z = mv_oplus r x (mv_oplus r y z) := by
  calc
    mv_oplus r (mv_oplus r x y) z = r.imp (negL r (mv_oplus r x y)) z := rfl
    _ = r.imp (r.mul (negL r x) (negL r y)) z := by rw [mv_neg_oplus r hdn x y]
    _ = r.imp (negL r x) (r.imp (negL r y) z) := res_curry r (negL r x) (negL r y) z
    _ = mv_oplus r x (mv_oplus r y z) := rfl

theorem mv_oplus_zero {L : Type} [CompleteLattice L] (r : Res L)
    (hdn : DoubleNeg r) (x : L) :
    mv_oplus r x ⊥ = x :=
  hdn x

theorem mv_oplus_neg_zero {L : Type} [CompleteLattice L] (r : Res L) (x : L) :
    mv_oplus r x (negL r ⊥) = negL r ⊥ := by
  calc
    mv_oplus r x (negL r ⊥) = r.imp (negL r x) (negL r ⊥) := rfl
    _ = r.imp (negL r x) ⊤ := by rw [mv_neg_bot r]
    _ = ⊤ := mv_imp_top r (negL r x)
    _ = negL r ⊥ := (mv_neg_bot r).symm

theorem mv_oplus_mv_eq {L : Type} [CompleteLattice L] (r : Res L)
    (hw : mv_Wajsberg r) (x y : L) :
    mv_oplus r (negL r (mv_oplus r (negL r x) y)) y =
    mv_oplus r (negL r (mv_oplus r (negL r y) x)) x := by
  have hdn : DoubleNeg r := mv_wajsberg_doubleNeg r hw
  calc
    mv_oplus r (negL r (mv_oplus r (negL r x) y)) y
        = r.imp (negL r (negL r (r.imp (negL r (negL r x)) y))) y := rfl
    _ = r.imp (r.imp x y) y := by rw [hdn x, hdn (r.imp x y)]
    _ = r.imp (r.imp y x) x := hw x y
    _ = r.imp (negL r (negL r (r.imp (negL r (negL r y)) x))) x := by rw [hdn y, hdn (r.imp y x)]
    _ = mv_oplus r (negL r (mv_oplus r (negL r y) x)) x := rfl

theorem mv_oplus_neg_self {L : Type} [CompleteLattice L] (r : Res L) (x : L) :
    mv_oplus r x (negL r x) = negL r ⊥ := by
  calc
    mv_oplus r x (negL r x) = r.imp (negL r x) (negL r x) := rfl
    _ = ⊤ := mv_imp_refl r (negL r x)
    _ = negL r ⊥ := (mv_neg_bot r).symm

theorem mv_oplus_inf {L : Type} [CompleteLattice L] (r : Res L) (x y z : L) :
    mv_oplus r x (y ⊓ z) = mv_oplus r x y ⊓ mv_oplus r x z :=
  mv_imp_inf r (negL r x) y z

def mv_toChangMV {L : Type} [CompleteLattice L] (r : Res L)
    (hw : mv_Wajsberg r) : mv_ChangMV L where
  add := mv_oplus r
  neg := negL r
  zero := ⊥
  add_assoc := mv_oplus_assoc r (mv_wajsberg_doubleNeg r hw)
  add_comm := mv_oplus_comm r (mv_wajsberg_doubleNeg r hw)
  add_zero := mv_oplus_zero r (mv_wajsberg_doubleNeg r hw)
  neg_neg := mv_wajsberg_doubleNeg r hw
  add_neg_zero := mv_oplus_neg_zero r
  mv_eq := mv_oplus_mv_eq r hw

theorem mv_toChangMV_one {L : Type} [CompleteLattice L] (r : Res L)
    (hw : mv_Wajsberg r) :
    mv_one (mv_toChangMV r hw) = ⊤ :=
  mv_neg_bot r

theorem mv_toChangMV_mul {L : Type} [CompleteLattice L] (r : Res L)
    (hw : mv_Wajsberg r) (x y : L) :
    mv_mul (mv_toChangMV r hw) x y = r.mul x y := by
  have hdn : DoubleNeg r := mv_wajsberg_doubleNeg r hw
  calc
    mv_mul (mv_toChangMV r hw) x y
        = negL r (r.imp (negL r (negL r x)) (negL r y)) := rfl
    _ = negL r (r.imp x (negL r y)) := by rw [hdn x]
    _ = r.mul x y := (mv_mul_eq_neg_imp_neg r hdn x y).symm

theorem mv_toChangMV_imp {L : Type} [CompleteLattice L] (r : Res L)
    (hw : mv_Wajsberg r) (x y : L) :
    mv_imp (mv_toChangMV r hw) x y = r.imp x y := by
  have hdn : DoubleNeg r := mv_wajsberg_doubleNeg r hw
  calc
    mv_imp (mv_toChangMV r hw) x y = r.imp (negL r (negL r x)) y := rfl
    _ = r.imp x y := by rw [hdn x]

theorem mv_toChangMV_le {L : Type} [CompleteLattice L] (r : Res L)
    (hw : mv_Wajsberg r) (x y : L) :
    mv_le (mv_toChangMV r hw) x y ↔ x ≤ y := by
  change mv_imp (mv_toChangMV r hw) x y = mv_one (mv_toChangMV r hw) ↔ x ≤ y
  rw [mv_toChangMV_imp r hw x y, mv_toChangMV_one r hw]
  exact res_top r x y

theorem mv_toChangMV_sup {L : Type} [CompleteLattice L] (r : Res L)
    (hw : mv_Wajsberg r) (x y : L) :
    mv_sup (mv_toChangMV r hw) x y = x ⊔ y := by
  have hdn : DoubleNeg r := mv_wajsberg_doubleNeg r hw
  calc
    mv_sup (mv_toChangMV r hw) x y
        = r.imp (negL r (negL r (r.imp (negL r (negL r x)) y))) y := rfl
    _ = r.imp (r.imp x y) y := by rw [hdn x, hdn (r.imp x y)]
    _ = x ⊔ y := mv_wajsberg_imp_imp_eq_sup r hw x y

theorem mv_toChangMV_inf {L : Type} [CompleteLattice L] (r : Res L)
    (hw : mv_Wajsberg r) (x y : L) :
    mv_inf (mv_toChangMV r hw) x y = x ⊓ y := by
  have hdn : DoubleNeg r := mv_wajsberg_doubleNeg r hw
  calc
    mv_inf (mv_toChangMV r hw) x y
        = negL r (mv_sup (mv_toChangMV r hw) (negL r x) (negL r y)) := rfl
    _ = negL r (negL r x ⊔ negL r y) := by rw [mv_toChangMV_sup r hw (negL r x) (negL r y)]
    _ = negL r (negL r x) ⊓ negL r (negL r y) := mv_neg_sup r (negL r x) (negL r y)
    _ = x ⊓ y := by rw [hdn x, hdn y]

theorem mv_toChangMV_sup_alt {L : Type} [CompleteLattice L] (r : Res L)
    (hw : mv_Wajsberg r) (x y : L) :
    (mv_toChangMV r hw).add (mv_mul (mv_toChangMV r hw) x ((mv_toChangMV r hw).neg y)) y = x ⊔ y := by
  have hdn : DoubleNeg r := mv_wajsberg_doubleNeg r hw
  calc
    (mv_toChangMV r hw).add (mv_mul (mv_toChangMV r hw) x ((mv_toChangMV r hw).neg y)) y
        = r.imp (negL r (mv_mul (mv_toChangMV r hw) x (negL r y))) y := rfl
    _ = r.imp (negL r (r.mul x (negL r y))) y := by rw [mv_toChangMV_mul r hw x (negL r y)]
    _ = r.imp (r.imp x y) y := by rw [← mv_imp_eq_neg_mul_neg r hdn x y]
    _ = x ⊔ y := mv_wajsberg_imp_imp_eq_sup r hw x y

theorem mv_toChangMV_inf_alt {L : Type} [CompleteLattice L] (r : Res L)
    (hw : mv_Wajsberg r) (x y : L) :
    mv_mul (mv_toChangMV r hw) ((mv_toChangMV r hw).add x ((mv_toChangMV r hw).neg y)) y = x ⊓ y := by
  have hdiv : mv_Divisible r := mv_wajsberg_divisible r hw
  calc
    mv_mul (mv_toChangMV r hw) ((mv_toChangMV r hw).add x ((mv_toChangMV r hw).neg y)) y
        = r.mul ((mv_toChangMV r hw).add x ((mv_toChangMV r hw).neg y)) y :=
          mv_toChangMV_mul r hw ((mv_toChangMV r hw).add x ((mv_toChangMV r hw).neg y)) y
    _ = r.mul ((mv_toChangMV r hw).add ((mv_toChangMV r hw).neg y) x) y := by
          rw [(mv_toChangMV r hw).add_comm x ((mv_toChangMV r hw).neg y)]
    _ = r.mul (mv_imp (mv_toChangMV r hw) y x) y := rfl
    _ = r.mul (r.imp y x) y := by rw [mv_toChangMV_imp r hw y x]
    _ = r.mul y (r.imp y x) := r.comm (r.imp y x) y
    _ = y ⊓ x := hdiv y x
    _ = x ⊓ y := le_antisymm (le_inf inf_le_right inf_le_left) (le_inf inf_le_right inf_le_left)

def mv_toCompleteMV {L : Type} [CompleteLattice L] (r : Res L)
    (hw : mv_Wajsberg r) : mv_CompleteMV L where
  toChang := mv_toChangMV r hw
  le_iff := mv_toChangMV_le r hw

theorem mv_completeMV_one_eq_top {L : Type} [CompleteLattice L] (C : mv_CompleteMV L) :
    mv_one C.toChang = ⊤ := by
  have hle : ⊤ ≤ mv_one C.toChang :=
    (C.le_iff ⊤ (mv_one C.toChang)).mp (C.toChang.add_neg_zero (C.toChang.neg ⊤))
  exact le_antisymm le_top hle

theorem mv_completeMV_zero_eq_bot {L : Type} [CompleteLattice L] (C : mv_CompleteMV L) :
    C.toChang.zero = ⊥ := by
  have hle : C.toChang.zero ≤ ⊥ := by
    apply (C.le_iff C.toChang.zero ⊥).mp
    calc
      C.toChang.add (C.toChang.neg C.toChang.zero) ⊥
          = C.toChang.add ⊥ (C.toChang.neg C.toChang.zero) :=
            C.toChang.add_comm (C.toChang.neg C.toChang.zero) ⊥
      _ = C.toChang.neg C.toChang.zero := C.toChang.add_neg_zero ⊥
  exact le_antisymm hle bot_le

def mv_ofCompleteMV {L : Type} [CompleteLattice L] (C : mv_CompleteMV L) : Res L where
  mul := mv_mul C.toChang
  imp := mv_imp C.toChang
  comm := by
    intro a b
    calc
      mv_mul C.toChang a b = C.toChang.neg (C.toChang.add (C.toChang.neg a) (C.toChang.neg b)) := rfl
      _ = C.toChang.neg (C.toChang.add (C.toChang.neg b) (C.toChang.neg a)) := by
            rw [C.toChang.add_comm (C.toChang.neg a) (C.toChang.neg b)]
      _ = mv_mul C.toChang b a := rfl
  assoc := by
    intro a b c
    calc
      mv_mul C.toChang (mv_mul C.toChang a b) c
          = C.toChang.neg (C.toChang.add (C.toChang.neg (C.toChang.neg (C.toChang.add (C.toChang.neg a) (C.toChang.neg b)))) (C.toChang.neg c)) := rfl
      _ = C.toChang.neg (C.toChang.add (C.toChang.add (C.toChang.neg a) (C.toChang.neg b)) (C.toChang.neg c)) := by
            rw [C.toChang.neg_neg (C.toChang.add (C.toChang.neg a) (C.toChang.neg b))]
      _ = C.toChang.neg (C.toChang.add (C.toChang.neg a) (C.toChang.add (C.toChang.neg b) (C.toChang.neg c))) := by
            rw [C.toChang.add_assoc (C.toChang.neg a) (C.toChang.neg b) (C.toChang.neg c)]
      _ = C.toChang.neg (C.toChang.add (C.toChang.neg a) (C.toChang.neg (C.toChang.neg (C.toChang.add (C.toChang.neg b) (C.toChang.neg c))))) := by
            rw [C.toChang.neg_neg (C.toChang.add (C.toChang.neg b) (C.toChang.neg c))]
      _ = mv_mul C.toChang a (mv_mul C.toChang b c) := rfl
  unit := by
    intro a
    calc
      mv_mul C.toChang a ⊤ = C.toChang.neg (C.toChang.add (C.toChang.neg a) (C.toChang.neg ⊤)) := rfl
      _ = C.toChang.neg (C.toChang.add (C.toChang.neg a) (C.toChang.neg (mv_one C.toChang))) := by
            rw [mv_completeMV_one_eq_top C]
      _ = C.toChang.neg (C.toChang.add (C.toChang.neg a) (C.toChang.neg (C.toChang.neg C.toChang.zero))) := rfl
      _ = C.toChang.neg (C.toChang.add (C.toChang.neg a) C.toChang.zero) := by
            rw [C.toChang.neg_neg C.toChang.zero]
      _ = C.toChang.neg (C.toChang.neg a) := by
            rw [C.toChang.add_zero (C.toChang.neg a)]
      _ = a := C.toChang.neg_neg a
  adj := by
    intro a b c
    have heq :
        C.toChang.add (C.toChang.neg (mv_mul C.toChang a b)) c =
        C.toChang.add (C.toChang.neg a) (mv_imp C.toChang b c) := by
      calc
        C.toChang.add (C.toChang.neg (mv_mul C.toChang a b)) c
            = C.toChang.add (C.toChang.neg (C.toChang.neg (C.toChang.add (C.toChang.neg a) (C.toChang.neg b)))) c := rfl
        _ = C.toChang.add (C.toChang.add (C.toChang.neg a) (C.toChang.neg b)) c := by
              rw [C.toChang.neg_neg (C.toChang.add (C.toChang.neg a) (C.toChang.neg b))]
        _ = C.toChang.add (C.toChang.neg a) (C.toChang.add (C.toChang.neg b) c) :=
              C.toChang.add_assoc (C.toChang.neg a) (C.toChang.neg b) c
        _ = C.toChang.add (C.toChang.neg a) (mv_imp C.toChang b c) := rfl
    exact ⟨fun h => (C.le_iff a (mv_imp C.toChang b c)).mp (heq.symm.trans ((C.le_iff (mv_mul C.toChang a b) c).mpr h)),
           fun h => (C.le_iff (mv_mul C.toChang a b) c).mp (heq.trans ((C.le_iff a (mv_imp C.toChang b c)).mpr h))⟩

theorem mv_ofCompleteMV_wajsberg {L : Type} [CompleteLattice L] (C : mv_CompleteMV L) :
    mv_Wajsberg (mv_ofCompleteMV C) :=
  fun a b => C.toChang.mv_eq a b

theorem mv_ofCompleteMV_isBL {L : Type} [CompleteLattice L] (C : mv_CompleteMV L) :
    mv_IsBL (mv_ofCompleteMV C) :=
  mv_wajsberg_isBL (mv_ofCompleteMV C) (mv_ofCompleteMV_wajsberg C)

theorem mv_ofCompleteMV_doubleNeg {L : Type} [CompleteLattice L] (C : mv_CompleteMV L) :
    DoubleNeg (mv_ofCompleteMV C) :=
  mv_wajsberg_doubleNeg (mv_ofCompleteMV C) (mv_ofCompleteMV_wajsberg C)

def mv_completeMV_toCompleteBL {L : Type} [CompleteLattice L]
    (C : mv_CompleteMV L) : mv_CompleteBL L where
  toRes := mv_ofCompleteMV C
  prelinear := (mv_ofCompleteMV_isBL C).1
  divisible := (mv_ofCompleteMV_isBL C).2

theorem mv_ofCompleteMV_negL {L : Type} [CompleteLattice L] (C : mv_CompleteMV L) (x : L) :
    negL (mv_ofCompleteMV C) x = C.toChang.neg x := by
  calc
    negL (mv_ofCompleteMV C) x = C.toChang.add (C.toChang.neg x) ⊥ := rfl
    _ = C.toChang.add (C.toChang.neg x) C.toChang.zero := by rw [mv_completeMV_zero_eq_bot C]
    _ = C.toChang.neg x := C.toChang.add_zero (C.toChang.neg x)

theorem mv_ofCompleteMV_oplus {L : Type} [CompleteLattice L] (C : mv_CompleteMV L) (x y : L) :
    mv_oplus (mv_ofCompleteMV C) x y = C.toChang.add x y := by
  calc
    mv_oplus (mv_ofCompleteMV C) x y
        = C.toChang.add (C.toChang.neg (negL (mv_ofCompleteMV C) x)) y := rfl
    _ = C.toChang.add (C.toChang.neg (C.toChang.neg x)) y := by rw [mv_ofCompleteMV_negL C x]
    _ = C.toChang.add x y := by rw [C.toChang.neg_neg x]

theorem mv_res_ext {L : Type} [CompleteLattice L] {r1 r2 : Res L}
    (hmul : ∀ a b : L, r1.mul a b = r2.mul a b)
    (himp : ∀ a b : L, r1.imp a b = r2.imp a b) : r1 = r2 := by
  cases r1 with
  | mk mul1 imp1 comm1 assoc1 unit1 adj1 =>
    cases r2 with
    | mk mul2 imp2 comm2 assoc2 unit2 adj2 =>
      have hm : mul1 = mul2 := funext fun a => funext fun b => hmul a b
      have hi : imp1 = imp2 := funext fun a => funext fun b => himp a b
      subst hm
      subst hi
      rfl

theorem mv_changMV_ext {A : Type} {M1 M2 : mv_ChangMV A}
    (hadd : ∀ x y : A, M1.add x y = M2.add x y)
    (hneg : ∀ x : A, M1.neg x = M2.neg x)
    (hzero : M1.zero = M2.zero) : M1 = M2 := by
  cases M1 with
  | mk add1 neg1 zero1 a1 c1 z1 nn1 anz1 eq1 =>
    cases M2 with
    | mk add2 neg2 zero2 a2 c2 z2 nn2 anz2 eq2 =>
      have ha : add1 = add2 := funext fun x => funext fun y => hadd x y
      have hn : neg1 = neg2 := funext fun x => hneg x
      subst ha
      subst hn
      subst hzero
      rfl

theorem mv_completeMV_ext {L : Type} [CompleteLattice L] {C1 C2 : mv_CompleteMV L}
    (h : C1.toChang = C2.toChang) : C1 = C2 := by
  cases C1 with
  | mk M1 le1 =>
    cases C2 with
    | mk M2 le2 =>
      subst h
      rfl

theorem mv_ofCompleteMV_toCompleteMV {L : Type} [CompleteLattice L] (r : Res L)
    (hw : mv_Wajsberg r) :
    mv_ofCompleteMV (mv_toCompleteMV r hw) = r :=
  mv_res_ext (mv_toChangMV_mul r hw) (mv_toChangMV_imp r hw)

theorem mv_toCompleteMV_ofCompleteMV {L : Type} [CompleteLattice L] (C : mv_CompleteMV L) :
    mv_toCompleteMV (mv_ofCompleteMV C) (mv_ofCompleteMV_wajsberg C) = C :=
  mv_completeMV_ext
    (mv_changMV_ext
      (mv_ofCompleteMV_oplus C)
      (mv_ofCompleteMV_negL C)
      (mv_completeMV_zero_eq_bot C).symm)

theorem mv_bl_doubleNeg_iff_exists_completeMV {L : Type} [CompleteLattice L]
    (r : Res L) (hbl : mv_IsBL r) :
    DoubleNeg r ↔ ∃ C : mv_CompleteMV L, mv_ofCompleteMV C = r := by
  constructor
  · intro hdn
    have hw : mv_Wajsberg r := mv_divisible_doubleNeg_wajsberg r hbl.2 hdn
    exact ⟨mv_toCompleteMV r hw, mv_ofCompleteMV_toCompleteMV r hw⟩
  · intro h
    rcases h with ⟨C, hC⟩
    rw [← hC]
    exact mv_ofCompleteMV_doubleNeg C

theorem mv_completeBL_doubleNeg_iff_exists_completeMV {L : Type} [CompleteLattice L]
    (B : mv_CompleteBL L) :
    DoubleNeg B.toRes ↔ ∃ C : mv_CompleteMV L, mv_ofCompleteMV C = B.toRes :=
  mv_bl_doubleNeg_iff_exists_completeMV B.toRes (mv_completeBL_isBL B)

theorem mv_res_exists_completeMV_iff_bl_and_doubleNeg {L : Type} [CompleteLattice L]
    (r : Res L) :
    (∃ C : mv_CompleteMV L, mv_ofCompleteMV C = r) ↔ mv_IsBL r ∧ DoubleNeg r := by
  constructor
  · intro h
    rcases h with ⟨C, hC⟩
    rw [← hC]
    exact ⟨mv_ofCompleteMV_isBL C, mv_ofCompleteMV_doubleNeg C⟩
  · intro h
    have hw : mv_Wajsberg r := mv_divisible_doubleNeg_wajsberg r h.1.2 h.2
    exact ⟨mv_toCompleteMV r hw, mv_ofCompleteMV_toCompleteMV r hw⟩

theorem mv_bl_doubleNeg_iff_changMV_ops {L : Type} [CompleteLattice L]
    (r : Res L) (hbl : mv_IsBL r) :
    DoubleNeg r ↔
      ∃ M : mv_ChangMV L,
        (∀ x y : L, M.add x y = r.imp (negL r x) y) ∧
        (∀ x : L, M.neg x = negL r x) ∧
        M.zero = ⊥ ∧
        mv_one M = ⊤ ∧
        (∀ x y : L, mv_mul M x y = r.mul x y) ∧
        (∀ x y : L, mv_imp M x y = r.imp x y) ∧
        (∀ x y : L, mv_le M x y ↔ x ≤ y) ∧
        (∀ x y : L, mv_sup M x y = x ⊔ y) ∧
        (∀ x y : L, mv_inf M x y = x ⊓ y) := by
  constructor
  · intro hdn
    have hw : mv_Wajsberg r := mv_divisible_doubleNeg_wajsberg r hbl.2 hdn
    refine ⟨mv_toChangMV r hw, fun _ _ => rfl, fun _ => rfl, rfl,
      mv_toChangMV_one r hw,
      mv_toChangMV_mul r hw,
      mv_toChangMV_imp r hw,
      mv_toChangMV_le r hw,
      mv_toChangMV_sup r hw,
      mv_toChangMV_inf r hw⟩
  · intro h
    rcases h with ⟨M, _, _, _, _, _, himp, _, _, _⟩
    have hw : mv_Wajsberg r := by
      intro a b
      calc
        r.imp (r.imp a b) b = mv_imp M (mv_imp M a b) b := by rw [himp a b, himp (r.imp a b) b]
        _ = M.add (M.neg (M.add (M.neg a) b)) b := rfl
        _ = M.add (M.neg (M.add (M.neg b) a)) a := M.mv_eq a b
        _ = mv_imp M (mv_imp M b a) a := rfl
        _ = r.imp (r.imp b a) a := by rw [himp b a, himp (r.imp b a) a]
    exact mv_wajsberg_doubleNeg r hw

def claim_41 : Prop :=
  (∀ (D : Type) [Order.Frame D],
    (∀ a b : D, (frameRes D).mul a b = a ⊓ b) ∧
    (DoubleNeg (frameRes D) ↔ ∀ a, a ⊔ negL (frameRes D) a = ⊤) ∧
    (DoubleNeg (frameRes D) ↔ ∀ a : D, ∃ b : D, IsCompl a b)) ∧
  ∀ (D : Type) [CompleteBooleanAlgebra D], DoubleNeg (frameRes D)

theorem prove_claim_41 : claim_41 := by
  refine ⟨?_,exr_completeBooleanAlgebra_doubleNeg⟩
  intro D _
  have c := exr_frameRes_doubleNeg D
  refine ⟨fun _ _ => rfl,c,c.trans ⟨?_,?_⟩⟩
  · intro h a
    refine ⟨negL (frameRes D) a,disjoint_iff.mpr ?_,codisjoint_iff.mpr (h a)⟩
    rw [inf_comm]
    exact le_bot_iff.mp (res_eval (frameRes D) a ⊥)
  · intro h a
    obtain ⟨b,u,v⟩ := h a
    have w : b ≤ (frameRes D).imp a ⊥ :=
      (frameRes D).adj.mp (show b ⊓ a ≤ ⊥ by rw [inf_comm,disjoint_iff.mp u])
    exact top_le_iff.mp ((codisjoint_iff.mp v).symm.le.trans (sup_le_sup_left w a))

def claim_42 : Prop := (¬ DoubleNeg lawRes) ∧
  (∀ a b : ENNReal, lawRes.mul (OrderDual.toDual a) (OrderDual.toDual b) = OrderDual.toDual (a+b) ∧
    lawRes.imp (OrderDual.toDual a) (OrderDual.toDual b) = OrderDual.toDual (if a < b then b-a else 0)) ∧
  ∀ a : ENNReal, a + ⊤ = ⊤ ∧ ⊤ + a = ⊤ ∧ ⊤ - a = if a < ⊤ then ⊤ else 0

theorem prove_claim_42 : claim_42 :=
  ⟨exr_lawRes_not_doubleNeg,fun a b => ⟨rfl,exr_lawRes_imp_eq a b⟩,
    fun a => ⟨by simp,by simp,exr_ennreal_top_sub a⟩⟩

def claim_43 : Prop := ∀ {D : Type} [CompleteLattice D] (B : mv_CompleteBL D),
  let r := B.toRes
  (∀ a b c, r.mul a b ≤ c ↔ a ≤ r.imp b c) ∧
  (DoubleNeg r ↔ mv_Wajsberg r) ∧
  (DoubleNeg r ↔ ∃ C : mv_CompleteMV D, mv_ofCompleteMV C = r)

theorem prove_claim_43 : claim_43 := by
  intro D _ B
  exact ⟨fun _ _ _ => B.toRes.adj,mv_completeBL_doubleNeg_iff_wajsberg B,
    mv_completeBL_doubleNeg_iff_exists_completeMV B⟩

abbrev UI60 := ↥unitInterval

def claim_44 : Prop := ∀ u : UI60 → UI60 → UI60,
  (∀ a b, u a b = u b a) → (∀ a b c, u (u a b) c = u a (u b c)) → (∀ a, u a 1 = a) →
  (∀ a b c d, a ≤ b → c ≤ d → u a c ≤ u b d) →
  let lc := ∀ x a, ContinuousWithinAt (fun t => u t x) (Iic a) a
  (Continuous (Function.uncurry u) → lc) ∧
  (lc → ∃ r : Res UI60, r.mul = u ∧ ∀ a b, r.imp a b = sSup {z | u z a ≤ b}) ∧
  (lc ↔ ∀ x (ι : Type) [Preorder ι] [Nonempty ι], (∀ i j : ι, ∃ k : ι, i ≤ k ∧ j ≤ k) →
      ∀ g : ι → UI60, Monotone g → u (⨆ i, g i) x = ⨆ i, u (g i) x)

theorem prove_claim_44 : claim_44 := by
  intro u c a e m
  exact ⟨ltN_leftContinuous_of_continuous u,ltN_exists_res u c a e m,ltN_tnorm_leftContinuous_iff u m⟩

theorem nil60_coe_bot : ((⊥ : ↥unitInterval) : ℝ) = 0 := by
  apply le_antisymm
  · have h0 : (⊥ : ↥unitInterval) ≤ ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := bot_le
    exact Subtype.coe_le_coe.mpr h0
  · exact (⊥ : ↥unitInterval).2.1

theorem nil60_coe_top : ((⊤ : ↥unitInterval) : ℝ) = 1 := by
  apply le_antisymm
  · exact (⊤ : ↥unitInterval).2.2
  · have h1 : (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : ↥unitInterval) ≤ ⊤ := le_top
    exact Subtype.coe_le_coe.mpr h1

theorem nil60_mul_bot {M : Type} [CompleteLattice M] (r : Res M) (a : M) :
    r.mul a ⊥ = ⊥ := by
  apply le_antisymm _ bot_le
  rw [r.adj, (res_top r ⊥ ⊥).mpr le_rfl]
  exact le_top

theorem nil60_mul_le_left {M : Type} [CompleteLattice M] (r : Res M) (a b : M) :
    r.mul a b ≤ a := by
  calc r.mul a b ≤ r.mul a ⊤ := res_mono r le_rfl le_top
    _ = a := r.unit a

theorem nil60_neg_bot {M : Type} [CompleteLattice M] (r : Res M) :
    negL r ⊥ = ⊤ :=
  (res_top r ⊥ ⊥).mpr le_rfl

theorem nil60_divisible (r : Res ↥unitInterval) (hc : Continuous (Function.uncurry r.mul))
    {a b : ↥unitInterval} (hab : a ≤ b) :
    ∃ z : ↥unitInterval, r.mul b z = a := by
  let g : ↥unitInterval → ↥unitInterval := fun z => r.mul b z
  have hg_cont : Continuous (fun z : ↥unitInterval => (g z : ℝ)) :=
    (continuous_subtype_val : Continuous (fun x : ↥unitInterval => (x : ℝ))).comp
      (hc.comp ((continuous_const : Continuous (fun _ : ↥unitInterval => b)).prodMk
        (continuous_id : Continuous (fun z : ↥unitInterval => z))))
  let S : Set ↥unitInterval := {z | g z ≤ a}
  let z₀ : ↥unitInterval := sSup S
  refine ⟨z₀, le_antisymm ?_ ?_⟩
  · by_contra hle
    have hgt : a < g z₀ := lt_of_not_ge hle
    have hz0_pos : (0 : ℝ) < (z₀ : ℝ) := by
      by_contra h0
      have hz0_eq : z₀ = ⊥ := by
        apply Subtype.ext
        rw [nil60_coe_bot]
        exact le_antisymm (not_lt.mp h0) z₀.2.1
      have hbot : g z₀ = ⊥ := by
        change r.mul b z₀ = ⊥
        rw [hz0_eq, nil60_mul_bot]
      rw [hbot] at hgt
      exact not_lt_of_ge bot_le hgt
    have hopen : IsOpen ((fun z : ↥unitInterval => (g z : ℝ)) ⁻¹' Set.Ioi (a : ℝ)) :=
      hg_cont.isOpen_preimage (Set.Ioi (a : ℝ)) isOpen_Ioi
    have hz0_mem : z₀ ∈ (fun z : ↥unitInterval => (g z : ℝ)) ⁻¹' Set.Ioi (a : ℝ) :=
      Subtype.coe_lt_coe.mpr hgt
    rcases Metric.isOpen_iff.mp hopen z₀ hz0_mem with ⟨ε, hε, hball⟩
    let uval : ℝ := max 0 ((z₀ : ℝ) - ε / 2)
    have hu_mem : uval ∈ unitInterval := by
      refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
      have hz0_le1 : (z₀ : ℝ) ≤ 1 := z₀.2.2
      linarith
    let u : ↥unitInterval := ⟨uval, hu_mem⟩
    have hu_lt : u < z₀ := Subtype.coe_lt_coe.mp (max_lt hz0_pos (by linarith))
    have hz0_le_u : z₀ ≤ u := by
      apply sSup_le
      intro z hz
      by_contra hzu
      have huz : u < z := lt_of_not_ge hzu
      have hz_le : z ≤ z₀ := le_sSup hz
      have hdist : dist z z₀ < ε := by
        change dist (z : ℝ) (z₀ : ℝ) < ε
        rw [Real.dist_eq, abs_lt]
        have h1 : uval < (z : ℝ) := Subtype.coe_lt_coe.mpr huz
        have h2 : (z : ℝ) ≤ (z₀ : ℝ) := Subtype.coe_le_coe.mpr hz_le
        have h3 : (z₀ : ℝ) - ε / 2 ≤ uval := le_max_right _ _
        constructor <;> linarith
      have hz_gt : a < g z := Subtype.coe_lt_coe.mp (hball (Metric.mem_ball.mpr hdist))
      exact not_lt_of_ge (hz : g z ≤ a) hz_gt
    exact not_lt_of_ge hz0_le_u hu_lt
  · by_contra hle
    have hlt : g z₀ < a := lt_of_not_ge hle
    have hz0_lt1 : (z₀ : ℝ) < 1 := by
      by_contra h1
      have hz0_eq : z₀ = ⊤ := by
        apply Subtype.ext
        rw [nil60_coe_top]
        exact le_antisymm z₀.2.2 (not_lt.mp h1)
      have htop : g z₀ = b := by
        change r.mul b z₀ = b
        rw [hz0_eq, r.unit]
      rw [htop] at hlt
      exact not_lt_of_ge hab hlt
    have hopen : IsOpen ((fun z : ↥unitInterval => (g z : ℝ)) ⁻¹' Set.Iio (a : ℝ)) :=
      hg_cont.isOpen_preimage (Set.Iio (a : ℝ)) isOpen_Iio
    have hz0_mem : z₀ ∈ (fun z : ↥unitInterval => (g z : ℝ)) ⁻¹' Set.Iio (a : ℝ) :=
      Subtype.coe_lt_coe.mpr hlt
    rcases Metric.isOpen_iff.mp hopen z₀ hz0_mem with ⟨ε, hε, hball⟩
    let vval : ℝ := min 1 ((z₀ : ℝ) + ε / 2)
    have hv_mem : vval ∈ unitInterval := by
      refine ⟨le_min zero_le_one ?_, min_le_left _ _⟩
      have hz0_nonneg : (0 : ℝ) ≤ (z₀ : ℝ) := z₀.2.1
      linarith
    let v : ↥unitInterval := ⟨vval, hv_mem⟩
    have hv_gt : z₀ < v := Subtype.coe_lt_coe.mp (lt_min hz0_lt1 (by linarith))
    have hdist : dist v z₀ < ε := by
      change dist vval (z₀ : ℝ) < ε
      rw [Real.dist_eq, abs_lt]
      have h1 : (z₀ : ℝ) < vval := Subtype.coe_lt_coe.mpr hv_gt
      have h2 : vval ≤ (z₀ : ℝ) + ε / 2 := min_le_right _ _
      constructor <;> linarith
    have hv_lt_a : g v < a := Subtype.coe_lt_coe.mp (hball (Metric.mem_ball.mpr hdist))
    have hv_le_z0 : v ≤ z₀ := le_sSup (show v ∈ S from le_of_lt hv_lt_a)
    exact not_lt_of_ge hv_le_z0 hv_gt

theorem nil60_idemp_mul_eq (r : Res ↥unitInterval) (hc : Continuous (Function.uncurry r.mul))
    {b c : ↥unitInterval} (hb : r.mul b b = b) (hcb : c ≤ b) :
    r.mul b c = c := by
  rcases nil60_divisible r hc hcb with ⟨z, rfl⟩
  rw [← r.assoc, hb]

theorem nil60_idemp_eq_bot_or_top (r : Res ↥unitInterval) (h : DoubleNeg r)
    (hc : Continuous (Function.uncurry r.mul)) {b : ↥unitInterval} (hb : r.mul b b = b) :
    b = ⊥ ∨ b = ⊤ := by
  rcases le_total (negL r b) b with h1 | h2
  · right
    have hnb : negL r b = ⊥ := by
      apply le_antisymm _ bot_le
      calc negL r b = r.mul b (negL r b) := (nil60_idemp_mul_eq r hc hb h1).symm
        _ = r.mul (negL r b) b := r.comm b (negL r b)
        _ ≤ ⊥ := res_eval r b ⊥
    calc b = negL r (negL r b) := (h b).symm
      _ = negL r ⊥ := by rw [hnb]
      _ = ⊤ := nil60_neg_bot r
  · left
    apply le_antisymm _ bot_le
    calc b = r.mul b b := hb.symm
      _ ≤ r.mul (negL r b) b := res_mono r h2 le_rfl
      _ ≤ ⊥ := res_eval r b ⊥

def pow60 {M : Type} [CompleteLattice M] (r : Res M) (x : M) : ℕ → M
  | 0 => ⊤
  | n + 1 => r.mul (pow60 r x n) x

theorem nil60_pow60_one {M : Type} [CompleteLattice M] (r : Res M) (x : M) :
    pow60 r x 1 = x := by
  calc pow60 r x 1 = r.mul ⊤ x := rfl
    _ = r.mul x ⊤ := r.comm ⊤ x
    _ = x := r.unit x

theorem nil60_pow60_add {M : Type} [CompleteLattice M] (r : Res M) (x : M) (m n : ℕ) :
    pow60 r x (m + n) = r.mul (pow60 r x m) (pow60 r x n) := by
  induction n with
  | zero =>
    change pow60 r x m = r.mul (pow60 r x m) ⊤
    exact (r.unit (pow60 r x m)).symm
  | succ n ih =>
    calc pow60 r x (m + (n + 1))
        = r.mul (pow60 r x (m + n)) x := rfl
      _ = r.mul (r.mul (pow60 r x m) (pow60 r x n)) x := by rw [ih]
      _ = r.mul (pow60 r x m) (r.mul (pow60 r x n) x) := r.assoc _ _ _
      _ = r.mul (pow60 r x m) (pow60 r x (n + 1)) := rfl

theorem nil60_pow60_two_mul {M : Type} [CompleteLattice M] (r : Res M) (x : M) (n : ℕ) :
    pow60 r x (2 * n) = r.mul (pow60 r x n) (pow60 r x n) := by
  have h2 : 2 * n = n + n := by omega
  rw [h2, nil60_pow60_add]

theorem nil60_pow60_anti {M : Type} [CompleteLattice M] (r : Res M) (x : M) :
    Antitone (pow60 r x) := by
  intro m n hmn
  induction n with
  | zero =>
    cases m with
    | zero => exact le_rfl
    | succ _ => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · exact (nil60_mul_le_left r (pow60 r x n) x).trans (ih (by omega))

theorem nil60_pow60_eq_bot (r : Res ↥unitInterval) (h : DoubleNeg r)
    (hc : Continuous (Function.uncurry r.mul)) {x : ↥unitInterval} (hx : x < ⊤) :
    ∃ n : ℕ, pow60 r x n = ⊥ := by
  let a : ℕ → ↥unitInterval := pow60 r x
  let L₀ : ↥unitInterval := ⨅ n, a n
  have hlim : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → dist (a n) L₀ < ε := by
    intro ε hε
    by_cases htop : 1 ≤ (L₀ : ℝ) + ε / 2
    · refine ⟨0, fun n _ => ?_⟩
      change dist (a n : ℝ) (L₀ : ℝ) < ε
      rw [Real.dist_eq, abs_lt]
      have h1 : (L₀ : ℝ) ≤ (a n : ℝ) := Subtype.coe_le_coe.mpr (iInf_le a n)
      have h2 : (a n : ℝ) ≤ 1 := (a n).2.2
      constructor <;> linarith
    · have hlt1 : (L₀ : ℝ) + ε / 2 < 1 := lt_of_not_ge htop
      have hv_mem : (L₀ : ℝ) + ε / 2 ∈ unitInterval := by
        refine ⟨?_, le_of_lt hlt1⟩
        have hL0_nonneg : (0 : ℝ) ≤ (L₀ : ℝ) := L₀.2.1
        linarith
      let v : ↥unitInterval := ⟨(L₀ : ℝ) + ε / 2, hv_mem⟩
      have hL0_lt_v : L₀ < v :=
        Subtype.coe_lt_coe.mp (show (L₀ : ℝ) < (L₀ : ℝ) + ε / 2 by linarith)
      have hex : ∃ N : ℕ, a N < v := by
        by_contra hall
        have hle : ∀ N : ℕ, v ≤ a N := fun N => not_lt.mp (fun hlt => hall ⟨N, hlt⟩)
        exact not_lt_of_ge (le_iInf hle) hL0_lt_v
      rcases hex with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      change dist (a n : ℝ) (L₀ : ℝ) < ε
      rw [Real.dist_eq, abs_lt]
      have h1 : (L₀ : ℝ) ≤ (a n : ℝ) := Subtype.coe_le_coe.mpr (iInf_le a n)
      have h2 : (a n : ℝ) ≤ (a N : ℝ) := Subtype.coe_le_coe.mpr (nil60_pow60_anti r x hn)
      have h3 : (a N : ℝ) < (L₀ : ℝ) + ε / 2 := Subtype.coe_lt_coe.mpr hN
      constructor <;> linarith
  have hL0_idemp : r.mul L₀ L₀ = L₀ := by
    let sq : ↥unitInterval → ↥unitInterval := fun y => r.mul y y
    have hsq_cont : Continuous sq :=
      hc.comp ((continuous_id : Continuous (fun y : ↥unitInterval => y)).prodMk
        (continuous_id : Continuous (fun y : ↥unitInterval => y)))
    by_contra hne
    have hdist_pos : 0 < dist (sq L₀) L₀ := dist_pos.mpr hne
    let δ : ℝ := dist (sq L₀) L₀ / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hopen : IsOpen (sq ⁻¹' Metric.ball (sq L₀) δ) :=
      hsq_cont.isOpen_preimage (Metric.ball (sq L₀) δ) Metric.isOpen_ball
    have hmem : L₀ ∈ sq ⁻¹' Metric.ball (sq L₀) δ := (show sq L₀ ∈ Metric.ball (sq L₀) δ from Metric.mem_ball_self hδ)
    rcases Metric.isOpen_iff.mp hopen L₀ hmem with ⟨ε, hε, hball⟩
    let η : ℝ := min ε δ
    have hη : 0 < η := lt_min hε hδ
    rcases hlim η hη with ⟨N, hN⟩
    have h1 : dist (a N) L₀ < ε := lt_of_lt_of_le (hN N le_rfl) (min_le_left _ _)
    have h2 : dist (sq (a N)) (sq L₀) < δ :=
      Metric.mem_ball.mp (hball (Metric.mem_ball.mpr h1))
    have h2N : N ≤ 2 * N := by omega
    have h3 : dist (a (2 * N)) L₀ < δ := lt_of_lt_of_le (hN (2 * N) h2N) (min_le_right _ _)
    have hsq_eq : sq (a N) = a (2 * N) := (nil60_pow60_two_mul r x N).symm
    rw [hsq_eq] at h2
    have htri : dist (sq L₀) L₀ ≤ dist (sq L₀) (a (2 * N)) + dist (a (2 * N)) L₀ :=
      dist_triangle (sq L₀) (a (2 * N)) L₀
    rw [dist_comm (sq L₀) (a (2 * N))] at htri
    dsimp only [δ] at h2 h3
    linarith
  have hL0_bot : L₀ = ⊥ := by
    rcases nil60_idemp_eq_bot_or_top r h hc hL0_idemp with hbot | htop
    · exact hbot
    · exfalso
      have hL0_le_x : L₀ ≤ x := by
        calc L₀ ≤ a 1 := iInf_le a 1
          _ = x := nil60_pow60_one r x
      rw [htop] at hL0_le_x
      exact not_lt_of_ge hL0_le_x hx
  have hneg_pos : (0 : ℝ) < (negL r x).val := by
    by_contra hle
    have hneg_bot : negL r x = ⊥ := by
      apply Subtype.ext
      rw [nil60_coe_bot]
      exact le_antisymm (not_lt.mp hle) (negL r x).2.1
    have hx_top : x = ⊤ := by
      calc x = negL r (negL r x) := (h x).symm
        _ = negL r ⊥ := by rw [hneg_bot]
        _ = ⊤ := nil60_neg_bot r
    exact ne_of_lt hx hx_top
  rcases hlim (negL r x).val hneg_pos with ⟨N, hN⟩
  have hdist : dist (a N) ⊥ < (negL r x).val := by
    have hdist0 : dist (a N) L₀ < (negL r x).val := hN N le_rfl
    rwa [hL0_bot] at hdist0
  have haN_le : a N ≤ negL r x := by
    apply Subtype.coe_le_coe.mp
    apply le_of_lt
    have hcoe : dist (a N) ⊥ = (a N : ℝ) := by
      change dist (a N : ℝ) ((⊥ : ↥unitInterval) : ℝ) = (a N : ℝ)
      rw [nil60_coe_bot, Real.dist_eq, sub_zero, abs_of_nonneg (a N).2.1]
    rwa [hcoe] at hdist
  refine ⟨N + 1, le_antisymm ?_ bot_le⟩
  calc pow60 r x (N + 1) = r.mul (a N) x := rfl
    _ ≤ r.mul (negL r x) x := res_mono r haN_le le_rfl
    _ ≤ ⊥ := res_eval r x ⊥

theorem nil60_cancel_right_of_le (r : Res ↥unitInterval) (h : DoubleNeg r)
    (hc : Continuous (Function.uncurry r.mul)) {a b c : ↥unitInterval}
    (hab : a ≤ b) (heq : r.mul a c = r.mul b c) (hpos : ⊥ < r.mul b c) :
    a = b := by
  rcases nil60_divisible r hc hab with ⟨z, hz⟩
  have hz_top : z = ⊤ := by
    by_contra hne
    have hz_lt : z < ⊤ := lt_of_le_of_ne le_top hne
    let d : ↥unitInterval := r.mul b c
    have hdz : r.mul d z = d := by
      calc r.mul d z = r.mul (r.mul b c) z := rfl
        _ = r.mul b (r.mul c z) := r.assoc b c z
        _ = r.mul b (r.mul z c) := by rw [r.comm c z]
        _ = r.mul (r.mul b z) c := (r.assoc b z c).symm
        _ = r.mul a c := by rw [hz]
        _ = d := heq
    have hpow : ∀ n : ℕ, r.mul d (pow60 r z n) = d := by
      intro n
      induction n with
      | zero => exact r.unit d
      | succ n ih =>
        calc r.mul d (pow60 r z (n + 1))
            = r.mul d (r.mul (pow60 r z n) z) := rfl
          _ = r.mul (r.mul d (pow60 r z n)) z := (r.assoc d (pow60 r z n) z).symm
          _ = r.mul d z := by rw [ih]
          _ = d := hdz
    rcases nil60_pow60_eq_bot r h hc hz_lt with ⟨n, hn⟩
    have hd_bot : d = ⊥ := by
      calc d = r.mul d (pow60 r z n) := (hpow n).symm
        _ = r.mul d ⊥ := by rw [hn]
        _ = ⊥ := nil60_mul_bot r d
    have hd_pos : ⊥ < d := hpos
    rw [hd_bot] at hd_pos
    exact lt_irrefl ⊥ hd_pos
  calc a = r.mul b z := hz.symm
    _ = r.mul b ⊤ := by rw [hz_top]
    _ = b := r.unit b

theorem nil60_cancel_right (r : Res ↥unitInterval) (h : DoubleNeg r)
    (hc : Continuous (Function.uncurry r.mul)) {a b c : ↥unitInterval}
    (heq : r.mul a c = r.mul b c) (hpos : ⊥ < r.mul b c) :
    a = b := by
  rcases le_total a b with hab | hba
  · exact nil60_cancel_right_of_le r h hc hab heq hpos
  · have hpos' : ⊥ < r.mul a c := by rwa [heq]
    exact (nil60_cancel_right_of_le r h hc hba heq.symm hpos').symm

theorem grid60_coe_lt_coe {a b : ↥unitInterval} : (a : ℝ) < (b : ℝ) ↔ a < b := by
  rw [← not_le, ← not_le, Subtype.coe_le_coe]

theorem grid60_bot_lt_top : (⊥ : ↥unitInterval) < ⊤ := by
  rw [← grid60_coe_lt_coe, nil60_coe_bot, nil60_coe_top]
  exact zero_lt_one

theorem grid60_exists_between {a b : ↥unitInterval} (hab : a < b) :
    ∃ m : ↥unitInterval, a < m ∧ m < b := by
  have habR : (a : ℝ) < (b : ℝ) := grid60_coe_lt_coe.mpr hab
  let m : ↥unitInterval :=
    ⟨((a : ℝ) + (b : ℝ)) / 2, ⟨by linarith [a.2.1, b.2.1], by linarith [a.2.2, b.2.2]⟩⟩
  have hmR : (m : ℝ) = ((a : ℝ) + (b : ℝ)) / 2 := rfl
  refine ⟨m, ?_, ?_⟩
  · rw [← grid60_coe_lt_coe, hmR]
    linarith
  · rw [← grid60_coe_lt_coe, hmR]
    linarith

theorem grid60_mul_eq_bot_iff {M : Type} [CompleteLattice M] (r : Res M)
    (a b : M) : r.mul a b = ⊥ ↔ a ≤ negL r b :=
  le_bot_iff.symm.trans r.adj

theorem grid60_le_neg_comm {M : Type} [CompleteLattice M] (r : Res M)
    {a b : M} : a ≤ negL r b ↔ b ≤ negL r a := by
  rw [← grid60_mul_eq_bot_iff, ← grid60_mul_eq_bot_iff, r.comm]

theorem grid60_neg_anti {M : Type} [CompleteLattice M] (r : Res M)
    {a b : M} (hab : a ≤ b) : negL r b ≤ negL r a := by
  rw [← grid60_mul_eq_bot_iff, ← le_bot_iff]
  exact le_trans (res_mono r (le_refl (negL r b)) hab) (res_eval r b ⊥)

theorem grid60_neg_le_neg_iff {M : Type} [CompleteLattice M] (r : Res M)
    (h : DoubleNeg r) {a b : M} : negL r b ≤ negL r a ↔ a ≤ b := by
  constructor
  · intro hle
    have h1 := grid60_neg_anti r hle
    rwa [h a, h b] at h1
  · exact grid60_neg_anti r

theorem grid60_neg_lt_neg_iff (r : Res ↥unitInterval)
    (h : DoubleNeg r) {a b : ↥unitInterval} : negL r b < negL r a ↔ a < b := by
  rw [← not_le, ← not_le, grid60_neg_le_neg_iff r h]

theorem grid60_neg_top {M : Type} [CompleteLattice M] (r : Res M) :
    negL r ⊤ = ⊥ :=
  res_unit r ⊥

theorem grid60_exists_neg_fix (r : Res ↥unitInterval) (h : DoubleNeg r) :
    ∃ a : ↥unitInterval, negL r a = a ∧ ⊥ < a ∧ a < ⊤ := by
  let S : Set ↥unitInterval := {x | x ≤ negL r x}
  let a : ↥unitInterval := sSup S
  have ha_le : a ≤ negL r a := by
    refine sSup_le fun y hy => ?_
    rw [grid60_le_neg_comm]
    refine sSup_le fun x hx => ?_
    rcases le_total x y with hxy | hyx
    · exact le_trans hxy hy
    · exact le_trans hx (grid60_neg_anti r hyx)
  have hneg_le : negL r a ≤ a := by
    by_contra hnot
    have halt : a < negL r a := not_le.mp hnot
    rcases grid60_exists_between halt with ⟨m, ham, hma⟩
    rcases le_total m (negL r m) with hm | hm
    · have hmS : m ∈ S := hm
      have hma' : m ≤ a := le_sSup hmS
      exact (not_le.mpr ham) hma'
    · have hnmS : negL r m ∈ S := by
        change negL r m ≤ negL r (negL r m)
        rwa [h m]
      have hnma : negL r m ≤ a := le_sSup hnmS
      have hanm : a < negL r m := by
        have h1 : negL r (negL r a) < negL r m := (grid60_neg_lt_neg_iff r h).mpr hma
        rwa [h a] at h1
      exact (not_le.mpr hanm) hnma
  have ha_fix : negL r a = a := le_antisymm hneg_le ha_le
  have ha_bot : ⊥ < a := by
    refine lt_of_le_of_ne bot_le ?_
    intro hba
    have htop : (⊥ : ↥unitInterval) = ⊤ := by
      calc
        (⊥ : ↥unitInterval) = a := hba
        _ = negL r a := ha_fix.symm
        _ = negL r ⊥ := by rw [← hba]
        _ = ⊤ := nil60_neg_bot r
    exact (ne_of_lt grid60_bot_lt_top) htop
  have ha_top : a < ⊤ := by
    refine lt_of_le_of_ne le_top ?_
    intro hat
    have htop : (⊤ : ↥unitInterval) = ⊥ := by
      calc
        (⊤ : ↥unitInterval) = a := hat.symm
        _ = negL r a := ha_fix.symm
        _ = negL r ⊤ := by rw [hat]
        _ = ⊥ := grid60_neg_top r
    exact (ne_of_lt grid60_bot_lt_top) htop.symm
  exact ⟨a, ha_fix, ha_bot, ha_top⟩

theorem grid60_continuous_sq (r : Res ↥unitInterval)
    (hc : Continuous (Function.uncurry r.mul)) :
    Continuous (fun x : ↥unitInterval => r.mul x x) := by
  have hdiag : Continuous (fun x : ↥unitInterval => (x, x)) := by
    rw [Metric.continuous_iff]
    intro b ε hε
    refine ⟨ε, hε, ?_⟩
    intro a ha
    rw [Prod.dist_eq]
    dsimp only
    rw [max_self]
    exact ha
  exact hc.comp hdiag

theorem grid60_exists_sqrt (r : Res ↥unitInterval)
    (hc : Continuous (Function.uncurry r.mul)) (c : ↥unitInterval) :
    ∃ x : ↥unitInterval, r.mul x x = c := by
  let S : Set ↥unitInterval := {x | r.mul x x ≤ c}
  let x₀ : ↥unitInterval := sSup S
  have hsq : Continuous (fun x : ↥unitInterval => r.mul x x) := grid60_continuous_sq r hc
  have hle : r.mul x₀ x₀ ≤ c := by
    by_contra hnot
    have hgt : c < r.mul x₀ x₀ := not_le.mp hnot
    have hx0_ne_bot : x₀ ≠ ⊥ := by
      intro hbot
      have hbot_le : r.mul x₀ x₀ ≤ c := by
        rw [hbot, nil60_mul_bot]
        exact bot_le
      exact hnot hbot_le
    have hx0_pos : (0 : ℝ) < (x₀ : ℝ) := by
      rw [← nil60_coe_bot]
      exact grid60_coe_lt_coe.mpr (lt_of_le_of_ne bot_le hx0_ne_bot.symm)
    have hgtR : (c : ℝ) < (r.mul x₀ x₀ : ℝ) := grid60_coe_lt_coe.mpr hgt
    have hε : (0 : ℝ) < (r.mul x₀ x₀ : ℝ) - (c : ℝ) := sub_pos.mpr hgtR
    rcases Metric.continuous_iff.mp hsq x₀ ((r.mul x₀ x₀ : ℝ) - (c : ℝ)) hε with ⟨δ, hδ, hball⟩
    let d : ℝ := min (δ / 2) ((x₀ : ℝ) / 2)
    have hd_pos : 0 < d := lt_min (half_pos hδ) (half_pos hx0_pos)
    have hd_le_δ : d ≤ δ / 2 := min_le_left _ _
    have hd_le_x0 : d ≤ (x₀ : ℝ) / 2 := min_le_right _ _
    let y : ↥unitInterval := ⟨(x₀ : ℝ) - d, ⟨by linarith [x₀.2.1], by linarith [x₀.2.2]⟩⟩
    have hyR : (y : ℝ) = (x₀ : ℝ) - d := rfl
    have hy_lt : y < x₀ := by
      rw [← grid60_coe_lt_coe, hyR]
      linarith
    have hEx : ∃ s ∈ S, y < s := by
      by_contra hall
      refine (not_le.mpr hy_lt) (sSup_le fun s hs => ?_)
      by_contra hns
      exact hall ⟨s, hs, not_le.mp hns⟩
    rcases hEx with ⟨s, hsS, hys⟩
    have hs_le : s ≤ x₀ := le_sSup hsS
    have hysR : (y : ℝ) < (s : ℝ) := grid60_coe_lt_coe.mpr hys
    rw [hyR] at hysR
    have hsxR : (s : ℝ) ≤ (x₀ : ℝ) := Subtype.coe_le_coe.mpr hs_le
    have hdist : dist (r.mul s s) (r.mul x₀ x₀) < (r.mul x₀ x₀ : ℝ) - (c : ℝ) := by
      apply hball
      change dist (s : ℝ) (x₀ : ℝ) < δ
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    change dist ((r.mul s s : ↥unitInterval) : ℝ) ((r.mul x₀ x₀ : ↥unitInterval) : ℝ) <
      (r.mul x₀ x₀ : ℝ) - (c : ℝ) at hdist
    rw [Real.dist_eq, abs_lt] at hdist
    have hcs : c < r.mul s s := by
      rw [← grid60_coe_lt_coe]
      linarith [hdist.1]
    exact (not_le.mpr hcs) hsS
  have hge : c ≤ r.mul x₀ x₀ := by
    by_contra hnot
    have hlt : r.mul x₀ x₀ < c := not_le.mp hnot
    have hx0_ne_top : x₀ ≠ ⊤ := by
      intro htop
      have htop_ge : c ≤ r.mul x₀ x₀ := by
        rw [htop, r.unit]
        exact le_top
      exact hnot htop_ge
    have hx0_lt1 : (x₀ : ℝ) < 1 := by
      rw [← nil60_coe_top]
      exact grid60_coe_lt_coe.mpr (lt_of_le_of_ne le_top hx0_ne_top)
    have hltR : (r.mul x₀ x₀ : ℝ) < (c : ℝ) := grid60_coe_lt_coe.mpr hlt
    have hε : (0 : ℝ) < (c : ℝ) - (r.mul x₀ x₀ : ℝ) := sub_pos.mpr hltR
    rcases Metric.continuous_iff.mp hsq x₀ ((c : ℝ) - (r.mul x₀ x₀ : ℝ)) hε with ⟨δ, hδ, hball⟩
    let d : ℝ := min (δ / 2) ((1 - (x₀ : ℝ)) / 2)
    have hd_pos : 0 < d := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hx0_lt1))
    have hd_le_δ : d ≤ δ / 2 := min_le_left _ _
    have hd_le_rem : d ≤ (1 - (x₀ : ℝ)) / 2 := min_le_right _ _
    let z : ↥unitInterval := ⟨(x₀ : ℝ) + d, ⟨by linarith [x₀.2.1], by linarith [x₀.2.2]⟩⟩
    have hzR : (z : ℝ) = (x₀ : ℝ) + d := rfl
    have hz_gt : x₀ < z := by
      rw [← grid60_coe_lt_coe, hzR]
      linarith
    have hdist : dist (r.mul z z) (r.mul x₀ x₀) < (c : ℝ) - (r.mul x₀ x₀ : ℝ) := by
      apply hball
      change dist (z : ℝ) (x₀ : ℝ) < δ
      rw [Real.dist_eq, abs_lt, hzR]
      constructor <;> linarith
    change dist ((r.mul z z : ↥unitInterval) : ℝ) ((r.mul x₀ x₀ : ↥unitInterval) : ℝ) <
      (c : ℝ) - (r.mul x₀ x₀ : ℝ) at hdist
    rw [Real.dist_eq, abs_lt] at hdist
    have hzS : z ∈ S := by
      change r.mul z z ≤ c
      rw [← Subtype.coe_le_coe]
      linarith [hdist.2]
    have hz_le : z ≤ x₀ := le_sSup hzS
    exact (not_le.mpr hz_gt) hz_le
  exact ⟨x₀, le_antisymm hle hge⟩

noncomputable def grid60_sqrt (r : Res ↥unitInterval)
    (hc : Continuous (Function.uncurry r.mul)) (c : ↥unitInterval) : ↥unitInterval :=
  Classical.choose (grid60_exists_sqrt r hc c)

theorem grid60_sqrt_spec (r : Res ↥unitInterval)
    (hc : Continuous (Function.uncurry r.mul)) (c : ↥unitInterval) :
    r.mul (grid60_sqrt r hc c) (grid60_sqrt r hc c) = c :=
  Classical.choose_spec (grid60_exists_sqrt r hc c)

noncomputable def grid60_seq (r : Res ↥unitInterval)
    (hc : Continuous (Function.uncurry r.mul)) (a : ↥unitInterval) : ℕ → ↥unitInterval
  | 0 => a
  | n + 1 => grid60_sqrt r hc (grid60_seq r hc a n)

theorem grid60_pow60_two_mul_of_sq {M : Type} [CompleteLattice M] (r : Res M)
    {x y : M} (hsq : r.mul y y = x) (k : ℕ) :
    pow60 r y (2 * k) = pow60 r x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hmul : 2 * (k + 1) = 2 * k + 2 := by omega
    have h2 : pow60 r y 2 = x := by
      change r.mul (pow60 r y 1) y = x
      rw [nil60_pow60_one, hsq]
    calc
      pow60 r y (2 * (k + 1)) = pow60 r y (2 * k + 2) := by rw [hmul]
      _ = r.mul (pow60 r y (2 * k)) (pow60 r y 2) := nil60_pow60_add r y (2 * k) 2
      _ = r.mul (pow60 r x k) x := by rw [ih, h2]
      _ = pow60 r x (k + 1) := rfl

theorem grid60_one_le_two_pow (n : ℕ) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

theorem grid60_two_pow_succ (n : ℕ) : 2 ^ (n + 1) = 2 * 2 ^ n :=
  (pow_succ 2 n).trans (mul_comm (2 ^ n) 2)

theorem grid60_tendsto_iSup (u : ℕ → ↥unitInterval)
    (hmono : ∀ n, u n ≤ u (n + 1)) :
    Filter.Tendsto u Filter.atTop (nhds (⨆ n, u n)) := by
  have hu_mono : Monotone u := monotone_nat_of_le_succ hmono
  let L : ↥unitInterval := ⨆ n, u n
  change Filter.Tendsto u Filter.atTop (nhds L)
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hL0 : (L : ℝ) = 0
  · refine ⟨0, ?_⟩
    intro n _
    have hun_le : (u n : ℝ) ≤ (L : ℝ) := Subtype.coe_le_coe.mpr (le_iSup u n)
    have hun_ge : (0 : ℝ) ≤ (u n : ℝ) := (u n).2.1
    change dist (u n : ℝ) (L : ℝ) < ε
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_le_of_ne L.2.1 (Ne.symm hL0)
    let d : ℝ := min (ε / 2) ((L : ℝ) / 2)
    have hd_pos : 0 < d := lt_min (half_pos hε) (half_pos hL_pos)
    have hd_le_ε : d ≤ ε / 2 := min_le_left _ _
    have hd_le_L : d ≤ (L : ℝ) / 2 := min_le_right _ _
    let y : ↥unitInterval := ⟨(L : ℝ) - d, ⟨by linarith [L.2.1], by linarith [L.2.2]⟩⟩
    have hyR : (y : ℝ) = (L : ℝ) - d := rfl
    have hy_lt : y < L := by
      rw [← grid60_coe_lt_coe, hyR]
      linarith
    have hEx : ∃ N : ℕ, y < u N := by
      by_contra hall
      refine (not_le.mpr hy_lt) (iSup_le fun n => ?_)
      by_contra hnu
      exact hall ⟨n, not_le.mp hnu⟩
    rcases hEx with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hn
    have hy_lt_un : y < u n := lt_of_lt_of_le hN (hu_mono hn)
    have hy_lt_unR : (y : ℝ) < (u n : ℝ) := grid60_coe_lt_coe.mpr hy_lt_un
    rw [hyR] at hy_lt_unR
    have hun_le_LR : (u n : ℝ) ≤ (L : ℝ) := Subtype.coe_le_coe.mpr (le_iSup u n)
    change dist (u n : ℝ) (L : ℝ) < ε
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

theorem grid60 (r : Res ↥unitInterval) (h : DoubleNeg r) (hc : Continuous (Function.uncurry r.mul)) :
    ∃ u : ℕ → ↥unitInterval, (∀ n, u n < ⊤) ∧
       (∀ n, r.mul (u (n+1)) (u (n+1)) = u n) ∧
       (∀ n k : ℕ, pow60 r (u n) k = ⊥ ↔ 2^(n+1) ≤ k) ∧
       Filter.Tendsto u Filter.atTop (nhds ⊤) := by
  rcases grid60_exists_neg_fix r h with ⟨a, ha_fix, ha_bot, ha_top⟩
  let u : ℕ → ↥unitInterval := grid60_seq r hc a
  have hu0 : u 0 = a := rfl
  have hsq_u : ∀ n, r.mul (u (n + 1)) (u (n + 1)) = u n := fun n =>
    grid60_sqrt_spec r hc (u n)
  have hu_lt_top : ∀ n, u n < ⊤ := by
    intro n
    induction n with
    | zero => exact ha_top
    | succ n ih =>
      refine lt_of_le_of_ne le_top ?_
      intro htop
      have hun_top : u n = ⊤ := by
        calc
          u n = r.mul (u (n + 1)) (u (n + 1)) := (hsq_u n).symm
          _ = r.mul ⊤ ⊤ := by rw [htop]
          _ = ⊤ := r.unit ⊤
      exact (ne_of_lt ih) hun_top
  have hpow_half : ∀ n, pow60 r (u n) (2 ^ n) = a := by
    intro n
    induction n with
    | zero =>
      change pow60 r a 1 = a
      exact nil60_pow60_one r a
    | succ n ih =>
      rw [grid60_two_pow_succ n, grid60_pow60_two_mul_of_sq r (hsq_u n) (2 ^ n)]
      exact ih
  have ha_sq : r.mul a a = ⊥ :=
    (grid60_mul_eq_bot_iff r a a).mpr (le_of_eq ha_fix.symm)
  have hpow_bot : ∀ n, pow60 r (u n) (2 ^ (n + 1)) = ⊥ := by
    intro n
    rw [grid60_two_pow_succ n, nil60_pow60_two_mul, hpow_half n, ha_sq]
  have hpow_pred_pos : ∀ n, ⊥ < pow60 r (u n) (2 ^ (n + 1) - 1) := by
    intro n
    have hpow1 : 1 ≤ 2 ^ n := grid60_one_le_two_pow n
    have hpow2 : 2 ^ (n + 1) = 2 * 2 ^ n := grid60_two_pow_succ n
    have hsplit : 2 ^ (n + 1) - 1 = (2 ^ n - 1) + 2 ^ n := by omega
    have hstep : (2 ^ n - 1) + 1 = 2 ^ n := by omega
    have ha_le : a ≤ pow60 r (u n) (2 ^ n - 1) := by
      rw [← hpow_half n]
      exact nil60_pow60_anti r (u n) (by omega)
    have ha_lt : a < pow60 r (u n) (2 ^ n - 1) := by
      refine lt_of_le_of_ne ha_le ?_
      intro heq
      have hmul_eq : r.mul (u n) a = a := by
        calc
          r.mul (u n) a = r.mul a (u n) := r.comm (u n) a
          _ = r.mul (pow60 r (u n) (2 ^ n - 1)) (u n) := by rw [heq]
          _ = pow60 r (u n) ((2 ^ n - 1) + 1) := rfl
          _ = pow60 r (u n) (2 ^ n) := by rw [hstep]
          _ = a := hpow_half n
      have htop_mul : r.mul ⊤ a = a := by
        rw [r.comm, r.unit]
      have hun_top : u n = ⊤ :=
        nil60_cancel_right_of_le r h hc le_top (hmul_eq.trans htop_mul.symm)
          (by rwa [htop_mul])
      exact (ne_of_lt (hu_lt_top n)) hun_top
    rw [hsplit, nil60_pow60_add, hpow_half n]
    refine lt_of_le_of_ne bot_le ?_
    intro hzero
    have hle_a : pow60 r (u n) (2 ^ n - 1) ≤ a := by
      rw [← ha_fix, ← grid60_mul_eq_bot_iff]
      exact hzero.symm
    exact (not_le.mpr ha_lt) hle_a
  have hpow_iff : ∀ n k : ℕ, pow60 r (u n) k = ⊥ ↔ 2 ^ (n + 1) ≤ k := by
    intro n k
    constructor
    · intro hk
      by_contra hlt
      have hk_le : k ≤ 2 ^ (n + 1) - 1 := by omega
      have hpos : ⊥ < pow60 r (u n) k :=
        lt_of_lt_of_le (hpow_pred_pos n) (nil60_pow60_anti r (u n) hk_le)
      exact (ne_of_lt hpos) hk.symm
    · intro hle
      have hle_bot : pow60 r (u n) k ≤ ⊥ := by
        rw [← hpow_bot n]
        exact nil60_pow60_anti r (u n) hle
      exact le_bot_iff.mp hle_bot
  have hu_mono : ∀ n, u n ≤ u (n + 1) := by
    intro n
    rw [← hsq_u n]
    exact nil60_mul_le_left r (u (n + 1)) (u (n + 1))
  have htend : Filter.Tendsto u Filter.atTop (nhds ⊤) := by
    let L : ↥unitInterval := ⨆ n, u n
    have hu_L : Filter.Tendsto u Filter.atTop (nhds L) := grid60_tendsto_iSup u hu_mono
    have hu_succ : Filter.Tendsto (fun n => u (n + 1)) Filter.atTop (nhds L) := by
      rw [Metric.tendsto_atTop] at hu_L ⊢
      intro ε hε
      rcases hu_L ε hε with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro n hn
      exact hN (n + 1) (Nat.le_succ_of_le hn)
    have hsq_cont : Continuous (fun x : ↥unitInterval => r.mul x x) := grid60_continuous_sq r hc
    have hcomp : Filter.Tendsto (fun n => r.mul (u (n + 1)) (u (n + 1)))
        Filter.atTop (nhds (r.mul L L)) :=
      (hsq_cont.tendsto L).comp hu_succ
    have hfun : (fun n => r.mul (u (n + 1)) (u (n + 1))) = u := funext hsq_u
    rw [hfun] at hcomp
    have hL_idemp : r.mul L L = L := tendsto_nhds_unique hcomp hu_L
    have hL_ne_bot : L ≠ ⊥ := by
      have ha_le_L : a ≤ L := by
        rw [← hu0]
        exact le_iSup u 0
      exact (ne_of_lt (lt_of_lt_of_le ha_bot ha_le_L)).symm
    have hL_top : L = ⊤ := by
      rcases nil60_idemp_eq_bot_or_top r h hc hL_idemp with hbot | htop
      · exact False.elim (hL_ne_bot hbot)
      · exact htop
    rwa [hL_top] at hu_L
  exact ⟨u, hu_lt_top, hsq_u, hpow_iff, htend⟩

structure Dy60 (r : Res UI60) where
  u : ℕ → UI60
  lt1 : ∀ n, u n < ⊤
  step : ∀ n, r.mul (u (n+1)) (u (n+1)) = u n
  threshold : ∀ n k : ℕ, pow60 r (u n) k = ⊥ ↔ 2^(n+1) ≤ k
  lim : Filter.Tendsto u Filter.atTop (nhds ⊤)

def den60 (n : ℕ) : ℕ := 2^(n+1)
noncomputable def tick60 {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :=
  Nat.find (show ∃ k, pow60 r (d.u n) k ≤ x from
    ⟨den60 n, ((d.threshold n _).mpr le_rfl).le.trans bot_le⟩)
noncomputable def rate60 {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) : ℝ :=
  (tick60 d x n : ℝ) / den60 n
noncomputable def len60 {r : Res UI60} (d : Dy60 r) (x : UI60) : ℝ :=
  ⨅ n : ℕ, rate60 d x n

theorem tick_le60 {r : Res UI60} (d : Dy60 r) (x : UI60) (n k : ℕ) :
    tick60 d x n ≤ k ↔ pow60 r (d.u n) k ≤ x := by
  have hEx : ∃ m, pow60 r (d.u n) m ≤ x :=
    ⟨den60 n, ((d.threshold n (den60 n)).mpr le_rfl).le.trans bot_le⟩
  constructor
  · intro h
    exact (nil60_pow60_anti r (d.u n) h).trans (Nat.find_spec hEx)
  · intro h
    exact Nat.find_min' hEx h

theorem rt60_pow_two_mul {r : Res UI60} (d : Dy60 r) (n k : ℕ) :
    pow60 r (d.u (n + 1)) (2 * k) = pow60 r (d.u n) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2 : pow60 r (d.u (n + 1)) 2 = d.u n := by
      change r.mul (pow60 r (d.u (n + 1)) 1) (d.u (n + 1)) = d.u n
      rw [nil60_pow60_one, d.step n]
    rw [Nat.mul_succ, nil60_pow60_add, ih, h2]
    rfl

theorem rt60_tick_succ_le {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :
    tick60 d x (n + 1) ≤ 2 * tick60 d x n := by
  rw [tick_le60, rt60_pow_two_mul]
  exact (tick_le60 d x n (tick60 d x n)).mp le_rfl

theorem rt60_two_mul_tick_le {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :
    2 * tick60 d x n ≤ tick60 d x (n + 1) + 1 := by
  have h1 : tick60 d x (n + 1) ≤ 2 * ((tick60 d x (n + 1) + 1) / 2) := by omega
  have h2 : pow60 r (d.u n) ((tick60 d x (n + 1) + 1) / 2) ≤ x := by
    rw [← rt60_pow_two_mul d n]
    exact (tick_le60 d x (n + 1) _).mp h1
  have h3 : tick60 d x n ≤ (tick60 d x (n + 1) + 1) / 2 :=
    (tick_le60 d x n _).mpr h2
  omega

theorem rt60_lt_den (n : ℕ) : n < den60 n := by
  unfold den60
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

theorem rt60_den_pos (n : ℕ) : (0 : ℝ) < (den60 n : ℝ) := by
  have h : 0 < den60 n := lt_of_le_of_lt (Nat.zero_le n) (rt60_lt_den n)
  exact Nat.cast_pos.mpr h

theorem rt60_den_succ (n : ℕ) : (den60 (n + 1) : ℝ) = 2 * (den60 n : ℝ) := by
  have h : den60 (n + 1) = 2 * den60 n := by
    unfold den60
    rw [pow_succ]
    exact mul_comm _ _
  rw [h, Nat.cast_mul, Nat.cast_ofNat]

theorem rt60_div_mul_cancel (a : ℝ) {b : ℝ} (hb : b ≠ 0) : a / b * b = a := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hb, mul_one]

theorem rt60_le_of_mul_le_mul_right {a b c : ℝ} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  by_contra hlt
  have hlt' : b < a := not_le.mp hlt
  have h1 : b * c < a * c := mul_lt_mul_of_pos_right hlt' hc
  linarith

theorem rt60_rate_succ_le {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :
    rate60 d x (n + 1) ≤ rate60 d x n := by
  unfold rate60
  rw [rt60_den_succ]
  have hpos : (0 : ℝ) < (den60 n : ℝ) := rt60_den_pos n
  have h2pos : (0 : ℝ) < 2 * (den60 n : ℝ) := by linarith
  have ht : (tick60 d x (n + 1) : ℝ) ≤ 2 * (tick60 d x n : ℝ) := by
    have h : ((tick60 d x (n + 1) : ℕ) : ℝ) ≤ ((2 * tick60 d x n : ℕ) : ℝ) :=
      Nat.cast_le.mpr (rt60_tick_succ_le d x n)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h
    exact h
  apply rt60_le_of_mul_le_mul_right h2pos
  have h1 : (tick60 d x (n + 1) : ℝ) / (2 * (den60 n : ℝ)) * (2 * (den60 n : ℝ)) =
      (tick60 d x (n + 1) : ℝ) :=
    rt60_div_mul_cancel _ (ne_of_gt h2pos)
  have h2 : (tick60 d x n : ℝ) / (den60 n : ℝ) * (2 * (den60 n : ℝ)) =
      2 * (tick60 d x n : ℝ) := by
    have hmul : (tick60 d x n : ℝ) / (den60 n : ℝ) * (2 * (den60 n : ℝ)) =
        2 * ((tick60 d x n : ℝ) / (den60 n : ℝ) * (den60 n : ℝ)) := by ring
    rw [hmul, rt60_div_mul_cancel _ (ne_of_gt hpos)]
  linarith

theorem rt60_rate_anti {r : Res UI60} (d : Dy60 r) (x : UI60) :
    Antitone (rate60 d x) :=
  antitone_nat_of_succ_le (rt60_rate_succ_le d x)

theorem rt60_low_le_succ {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :
    rate60 d x n - 1 / (den60 n : ℝ) ≤ rate60 d x (n + 1) - 1 / (den60 (n + 1) : ℝ) := by
  unfold rate60
  rw [rt60_den_succ]
  have hpos : (0 : ℝ) < (den60 n : ℝ) := rt60_den_pos n
  have h2pos : (0 : ℝ) < 2 * (den60 n : ℝ) := by linarith
  have ht : 2 * (tick60 d x n : ℝ) ≤ (tick60 d x (n + 1) : ℝ) + 1 := by
    have h : ((2 * tick60 d x n : ℕ) : ℝ) ≤ ((tick60 d x (n + 1) + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (rt60_two_mul_tick_le d x n)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
    exact h
  apply rt60_le_of_mul_le_mul_right h2pos
  have hlhs : ((tick60 d x n : ℝ) / (den60 n : ℝ) - 1 / (den60 n : ℝ)) * (2 * (den60 n : ℝ)) =
      2 * (tick60 d x n : ℝ) - 2 := by
    have hmul : ((tick60 d x n : ℝ) / (den60 n : ℝ) - 1 / (den60 n : ℝ)) * (2 * (den60 n : ℝ)) =
        2 * ((tick60 d x n : ℝ) / (den60 n : ℝ) * (den60 n : ℝ)) -
          2 * (1 / (den60 n : ℝ) * (den60 n : ℝ)) := by ring
    rw [hmul, rt60_div_mul_cancel _ (ne_of_gt hpos), rt60_div_mul_cancel _ (ne_of_gt hpos)]
    ring
  have hrhs : ((tick60 d x (n + 1) : ℝ) / (2 * (den60 n : ℝ)) - 1 / (2 * (den60 n : ℝ))) *
      (2 * (den60 n : ℝ)) = (tick60 d x (n + 1) : ℝ) - 1 := by
    have hmul : ((tick60 d x (n + 1) : ℝ) / (2 * (den60 n : ℝ)) - 1 / (2 * (den60 n : ℝ))) *
        (2 * (den60 n : ℝ)) =
        (tick60 d x (n + 1) : ℝ) / (2 * (den60 n : ℝ)) * (2 * (den60 n : ℝ)) -
          1 / (2 * (den60 n : ℝ)) * (2 * (den60 n : ℝ)) := by ring
    rw [hmul, rt60_div_mul_cancel _ (ne_of_gt h2pos), rt60_div_mul_cancel _ (ne_of_gt h2pos)]
  linarith

theorem rt60_low_mono {r : Res UI60} (d : Dy60 r) (x : UI60) :
    Monotone (fun n => rate60 d x n - 1 / (den60 n : ℝ)) :=
  monotone_nat_of_le_succ (rt60_low_le_succ d x)

theorem rt60_rate_nonneg {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :
    (0 : ℝ) ≤ rate60 d x n := by
  unfold rate60
  exact div_nonneg (Nat.cast_nonneg _) (le_of_lt (rt60_den_pos n))

theorem rt60_rate_le_one {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :
    rate60 d x n ≤ 1 := by
  unfold rate60
  have hpos : (0 : ℝ) < (den60 n : ℝ) := rt60_den_pos n
  have ht : (tick60 d x n : ℝ) ≤ (den60 n : ℝ) :=
    Nat.cast_le.mpr
      ((tick_le60 d x n (den60 n)).mpr (((d.threshold n (den60 n)).mpr le_rfl).le.trans bot_le))
  apply rt60_le_of_mul_le_mul_right hpos
  rw [rt60_div_mul_cancel _ (ne_of_gt hpos), one_mul]
  exact ht

theorem rt60_rate_bddBelow {r : Res UI60} (d : Dy60 r) (x : UI60) :
    BddBelow (Set.range (rate60 d x)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact rt60_rate_nonneg d x n

theorem rt60_len_err {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :
    rate60 d x n - 1 / (den60 n : ℝ) ≤ len60 d x ∧ len60 d x ≤ rate60 d x n := by
  unfold len60
  constructor
  · apply le_ciInf
    intro m
    have h1 : rate60 d x n - 1 / (den60 n : ℝ) ≤
        rate60 d x (max n m) - 1 / (den60 (max n m) : ℝ) :=
      rt60_low_mono d x (le_max_left n m)
    have h2 : (0 : ℝ) ≤ 1 / (den60 (max n m) : ℝ) :=
      div_nonneg zero_le_one (le_of_lt (rt60_den_pos (max n m)))
    have h3 : rate60 d x (max n m) ≤ rate60 d x m :=
      rt60_rate_anti d x (le_max_right n m)
    linarith
  · exact ciInf_le (rt60_rate_bddBelow d x) n

theorem lim_rate60 {r : Res UI60} (d : Dy60 r) (x : UI60) :
    Filter.Tendsto (rate60 d x) Filter.atTop (nhds (len60 d x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  obtain ⟨herr_lo, herr_hi⟩ := rt60_len_err d x n
  have hdiff_nonneg : (0 : ℝ) ≤ rate60 d x n - len60 d x := by linarith
  have hdiff_le : rate60 d x n - len60 d x ≤ 1 / (den60 n : ℝ) := by linarith
  rw [abs_of_nonneg hdiff_nonneg]
  have hN_le_n : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hn_lt_den : (n : ℝ) < (den60 n : ℝ) := Nat.cast_lt.mpr (rt60_lt_den n)
  have hlt : 1 / ε < (den60 n : ℝ) := lt_trans hN (lt_of_le_of_lt hN_le_n hn_lt_den)
  have hden_pos : (0 : ℝ) < (den60 n : ℝ) := rt60_den_pos n
  have h1 : 1 < (den60 n : ℝ) * ε := by
    have hmul : 1 / ε * ε < (den60 n : ℝ) * ε := mul_lt_mul_of_pos_right hlt hε
    have hcan : 1 / ε * ε = 1 := rt60_div_mul_cancel 1 (ne_of_gt hε)
    linarith
  have h2 : 1 / (den60 n : ℝ) * (den60 n : ℝ) < ε * (den60 n : ℝ) := by
    rw [rt60_div_mul_cancel 1 (ne_of_gt hden_pos), mul_comm]
    exact h1
  have hinv : 1 / (den60 n : ℝ) < ε := by
    by_contra hle
    have hle' : ε ≤ 1 / (den60 n : ℝ) := not_lt.mp hle
    have h3 : ε * (den60 n : ℝ) ≤ 1 / (den60 n : ℝ) * (den60 n : ℝ) :=
      mul_le_mul_of_nonneg_right hle' (le_of_lt hden_pos)
    linarith
  exact lt_of_le_of_lt hdiff_le hinv

theorem len_bound60 {r : Res UI60} (d : Dy60 r) (x : UI60) : len60 d x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold len60
  exact Set.mem_Icc.mpr
    ⟨le_ciInf (rt60_rate_nonneg d x),
     le_trans (ciInf_le (rt60_rate_bddBelow d x) 0) (rt60_rate_le_one d x 0)⟩

theorem len_err60 {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :
    rate60 d x n - 1 / (den60 n : ℝ) ≤ len60 d x ∧ len60 d x ≤ rate60 d x n :=
  rt60_len_err d x n

theorem tick_bounds60 {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :
    tick60 d x n ≤ den60 n :=
  (tick_le60 d x n (den60 n)).mpr (((d.threshold n (den60 n)).mpr le_rfl).le.trans bot_le)

theorem rtprod60_pow_not_le {r : Res UI60} (d : Dy60 r) (n a b : ℕ)
    (ha : a < den60 n) (hab : a < b) :
    ¬ pow60 r (d.u n) a ≤ pow60 r (d.u n) b := by
  intro hle
  have hab1 : a + 1 ≤ b := by omega
  have h1 : pow60 r (d.u n) a ≤ pow60 r (d.u n) (a + 1) :=
    hle.trans (nil60_pow60_anti r (d.u n) hab1)
  obtain ⟨q, hq⟩ : ∃ q : ℕ, a + 1 + q = den60 n := ⟨den60 n - (a + 1), by omega⟩
  have hmul : pow60 r (d.u n) (a + q) ≤ pow60 r (d.u n) (den60 n) := by
    rw [← hq, nil60_pow60_add r (d.u n) a q, nil60_pow60_add r (d.u n) (a + 1) q]
    exact res_mono r h1 le_rfl
  have hden : pow60 r (d.u n) (den60 n) = ⊥ := (d.threshold n (den60 n)).mpr le_rfl
  have hbot : pow60 r (d.u n) (a + q) = ⊥ := le_antisymm (hmul.trans hden.le) bot_le
  have hge : 2 ^ (n + 1) ≤ a + q := (d.threshold n (a + q)).mp hbot
  have hq' : a + 1 + q = 2 ^ (n + 1) := hq
  omega

theorem rtprod60_le_tick_of_le_pow {r : Res UI60} (d : Dy60 r) (z : UI60) (n s : ℕ)
    (hz : z ≤ pow60 r (d.u n) s) :
    min (den60 n) s ≤ tick60 d z n := by
  by_contra h
  have hlt : tick60 d z n < min (den60 n) s := not_le.mp h
  have h1 : tick60 d z n < den60 n := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 : tick60 d z n < s := lt_of_lt_of_le hlt (min_le_right _ _)
  have hle : pow60 r (d.u n) (tick60 d z n) ≤ pow60 r (d.u n) s :=
    ((tick_le60 d z n (tick60 d z n)).mp le_rfl).trans hz
  exact rtprod60_pow_not_le d n (tick60 d z n) s h1 h2 hle

theorem rtprod60_le_pow_pred_tick {r : Res UI60} (d : Dy60 r) (x : UI60) (n : ℕ) :
    x ≤ pow60 r (d.u n) (tick60 d x n - 1) := by
  by_cases h0 : tick60 d x n = 0
  · rw [h0, Nat.zero_sub]
    change x ≤ ⊤
    exact le_top
  · have hnot : ¬ tick60 d x n ≤ tick60 d x n - 1 := by omega
    have hnotpow : ¬ pow60 r (d.u n) (tick60 d x n - 1) ≤ x := fun hle =>
      hnot ((tick_le60 d x n (tick60 d x n - 1)).mpr hle)
    exact le_of_lt (not_le.mp hnotpow)

theorem rtprod60_tick_mul_le {r : Res UI60} (d : Dy60 r) (x y : UI60) (n : ℕ) :
    tick60 d (r.mul x y) n ≤ min (den60 n) (tick60 d x n + tick60 d y n) := by
  refine le_min (tick_bounds60 d (r.mul x y) n) ?_
  rw [tick_le60, nil60_pow60_add]
  exact res_mono r ((tick_le60 d x n (tick60 d x n)).mp le_rfl)
    ((tick_le60 d y n (tick60 d y n)).mp le_rfl)

theorem rtprod60_le_tick_mul_add {r : Res UI60} (d : Dy60 r) (x y : UI60) (n : ℕ) :
    min (den60 n) (tick60 d x n + tick60 d y n) ≤ tick60 d (r.mul x y) n + 2 := by
  have hmul : r.mul x y ≤ pow60 r (d.u n) ((tick60 d x n - 1) + (tick60 d y n - 1)) := by
    rw [nil60_pow60_add]
    exact res_mono r (rtprod60_le_pow_pred_tick d x n) (rtprod60_le_pow_pred_tick d y n)
  have hmin : min (den60 n) ((tick60 d x n - 1) + (tick60 d y n - 1)) ≤ tick60 d (r.mul x y) n :=
    rtprod60_le_tick_of_le_pow d (r.mul x y) n ((tick60 d x n - 1) + (tick60 d y n - 1)) hmul
  have hstep : min (den60 n) (tick60 d x n + tick60 d y n) ≤
      min (den60 n) ((tick60 d x n - 1) + (tick60 d y n - 1)) + 2 := by
    by_cases h : den60 n ≤ (tick60 d x n - 1) + (tick60 d y n - 1)
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (Nat.le_add_right _ _)
    · rw [min_eq_right (le_of_lt (not_le.mp h))]
      exact (min_le_right _ _).trans (by omega)
  exact hstep.trans (Nat.add_le_add_right hmin 2)

theorem rtprod60_lt_den (n : ℕ) : n < den60 n := by
  dsimp [den60]
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem rtprod60_den_pos (n : ℕ) : (0 : ℝ) < (den60 n : ℝ) := by
  have h : 0 < den60 n := lt_of_le_of_lt (Nat.zero_le n) (rtprod60_lt_den n)
  exact Nat.cast_pos.mpr h

theorem rtprod60_rate_mul_le {r : Res UI60} (d : Dy60 r) (x y : UI60) (n : ℕ) :
    rate60 d (r.mul x y) n ≤ min 1 (rate60 d x n + rate60 d y n) := by
  have hden : (0 : ℝ) < (den60 n : ℝ) := rtprod60_den_pos n
  have htick := rtprod60_tick_mul_le d x y n
  refine le_min ?_ ?_
  · have h1 : (tick60 d (r.mul x y) n : ℝ) ≤ (den60 n : ℝ) :=
      Nat.cast_le.mpr (htick.trans (min_le_left _ _))
    dsimp [rate60]
    calc
      (tick60 d (r.mul x y) n : ℝ) / (den60 n : ℝ)
          ≤ (den60 n : ℝ) / (den60 n : ℝ) := div_le_div_of_nonneg_right h1 hden.le
      _ = 1 := div_self (ne_of_gt hden)
  · have h2 : (tick60 d (r.mul x y) n : ℝ) ≤ (tick60 d x n : ℝ) + (tick60 d y n : ℝ) := by
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr (htick.trans (min_le_right _ _))
    dsimp [rate60]
    rw [← add_div]
    exact div_le_div_of_nonneg_right h2 hden.le

theorem rtprod60_le_rate_mul_add {r : Res UI60} (d : Dy60 r) (x y : UI60) (n : ℕ) :
    min 1 (rate60 d x n + rate60 d y n) ≤ rate60 d (r.mul x y) n + 2 / (den60 n : ℝ) := by
  have hden : (0 : ℝ) < (den60 n : ℝ) := rtprod60_den_pos n
  have htick := rtprod60_le_tick_mul_add d x y n
  have hcast : ((min (den60 n) (tick60 d x n + tick60 d y n) : ℕ) : ℝ) ≤
      (tick60 d (r.mul x y) n : ℝ) + 2 := by
    have h2 : ((tick60 d (r.mul x y) n + 2 : ℕ) : ℝ) = (tick60 d (r.mul x y) n : ℝ) + 2 := by
      rw [Nat.cast_add]
      norm_num
    rw [← h2]
    exact Nat.cast_le.mpr htick
  have hdiv : ((min (den60 n) (tick60 d x n + tick60 d y n) : ℕ) : ℝ) / (den60 n : ℝ) ≤
      rate60 d (r.mul x y) n + 2 / (den60 n : ℝ) := by
    dsimp [rate60]
    rw [← add_div]
    exact div_le_div_of_nonneg_right hcast hden.le
  refine le_trans ?_ hdiv
  by_cases h : den60 n ≤ tick60 d x n + tick60 d y n
  · rw [min_eq_left h, div_self (ne_of_gt hden)]
    exact min_le_left _ _
  · rw [min_eq_right (le_of_lt (not_le.mp h)), Nat.cast_add, add_div]
    dsimp [rate60]
    exact min_le_right _ _

theorem rtprod60_le_of_le_add_div {a b c : ℝ}
    (h : ∀ n : ℕ, a ≤ b + c / (den60 n : ℝ)) : a ≤ b := by
  by_contra hlt
  have hpos : 0 < a - b := sub_pos.mpr (not_le.mp hlt)
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  have hlt_den : (n : ℝ) < (den60 n : ℝ) := Nat.cast_lt.mpr (rtprod60_lt_den n)
  have hcd : c / (a - b) < (den60 n : ℝ) := hn.trans hlt_den
  have hden : (0 : ℝ) < (den60 n : ℝ) := rtprod60_den_pos n
  have h1 : c < (den60 n : ℝ) * (a - b) := by
    have hm := mul_lt_mul_of_pos_right hcd hpos
    rwa [div_mul_cancel₀ c (ne_of_gt hpos)] at hm
  have h2 : (a - b) * (den60 n : ℝ) ≤ c := by
    have hsub : a - b ≤ c / (den60 n : ℝ) := by linarith [h n]
    have hm := mul_le_mul_of_nonneg_right hsub hden.le
    rwa [div_mul_cancel₀ c (ne_of_gt hden)] at hm
  rw [mul_comm] at h2
  linarith

theorem len_mul60 {r : Res UI60} (d : Dy60 r) (x y : UI60) :
    len60 d (r.mul x y) = min 1 (len60 d x + len60 d y) := by
  apply le_antisymm
  · refine rtprod60_le_of_le_add_div (c := 2) fun n => ?_
    have hden : (0 : ℝ) < (den60 n : ℝ) := rtprod60_den_pos n
    have hxy : len60 d (r.mul x y) ≤ rate60 d (r.mul x y) n := (len_err60 d (r.mul x y) n).2
    have hrate : rate60 d (r.mul x y) n ≤ min 1 (rate60 d x n + rate60 d y n) :=
      rtprod60_rate_mul_le d x y n
    have hx : rate60 d x n - 1 / (den60 n : ℝ) ≤ len60 d x := (len_err60 d x n).1
    have hy : rate60 d y n - 1 / (den60 n : ℝ) ≤ len60 d y := (len_err60 d y n).1
    refine hxy.trans (hrate.trans ?_)
    by_cases h : (1 : ℝ) ≤ len60 d x + len60 d y
    · rw [min_eq_left h]
      have h1 : min 1 (rate60 d x n + rate60 d y n) ≤ 1 := min_le_left _ _
      have hpos : (0 : ℝ) ≤ 2 / (den60 n : ℝ) := div_nonneg (by norm_num) hden.le
      linarith
    · rw [min_eq_right (le_of_lt (not_le.mp h))]
      have h2 : min 1 (rate60 d x n + rate60 d y n) ≤ rate60 d x n + rate60 d y n :=
        min_le_right _ _
      have htwo : 1 / (den60 n : ℝ) + 1 / (den60 n : ℝ) = 2 / (den60 n : ℝ) := by
        rw [← add_div]
        norm_num
      linarith
  · refine rtprod60_le_of_le_add_div (c := 3) fun n => ?_
    have hxy : rate60 d (r.mul x y) n - 1 / (den60 n : ℝ) ≤ len60 d (r.mul x y) :=
      (len_err60 d (r.mul x y) n).1
    have hrate : min 1 (rate60 d x n + rate60 d y n) ≤
        rate60 d (r.mul x y) n + 2 / (den60 n : ℝ) :=
      rtprod60_le_rate_mul_add d x y n
    have hx : len60 d x ≤ rate60 d x n := (len_err60 d x n).2
    have hy : len60 d y ≤ rate60 d y n := (len_err60 d y n).2
    have hmin : min 1 (len60 d x + len60 d y) ≤ min 1 (rate60 d x n + rate60 d y n) :=
      le_min (min_le_left _ _) ((min_le_right _ _).trans (add_le_add hx hy))
    have hthree : 2 / (den60 n : ℝ) + 1 / (den60 n : ℝ) = 3 / (den60 n : ℝ) := by
      rw [← add_div]
      norm_num
    linarith

theorem rtiso60_lt_den (n : ℕ) : n < den60 n := by
  unfold den60
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

theorem rtiso60_den_pos (n : ℕ) : (0 : ℝ) < (den60 n : ℝ) := by
  have h : 0 < den60 n := by
    have := rtiso60_lt_den n
    omega
  exact Nat.cast_pos.mpr h

theorem rtiso60_mul_div_cancel (a b : ℝ) (ha : a ≠ 0) : a * b / a = b := by
  rw [mul_comm, mul_div_assoc, div_self ha, mul_one]

theorem rtiso60_cont_prod {f g : UI60 → UI60} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z : UI60 => (f z, g z)) := by
  fun_prop

theorem rtiso60_cont_mul_sq {r : Res UI60} (hc : Continuous (Function.uncurry r.mul)) (x : UI60) :
    Continuous (fun z : UI60 => r.mul (r.mul x z) z) := by
  have h1 : Continuous (fun z : UI60 => r.mul x z) :=
    hc.comp (rtiso60_cont_prod (f := fun _ : UI60 => x) continuous_const continuous_id)
  exact hc.comp (rtiso60_cont_prod h1 continuous_id)

theorem len_strict60 {r : Res UI60} (d : Dy60 r) (hc : Continuous (Function.uncurry r.mul)) :
    StrictAnti (len60 d) := by
  intro y x hyx
  have hval : Continuous (fun z : UI60 => ((r.mul (r.mul x z) z : UI60) : ℝ)) :=
    continuous_subtype_val.comp (rtiso60_cont_mul_sq hc x)
  have hlim : Filter.Tendsto (fun n => ((r.mul (r.mul x (d.u n)) (d.u n) : UI60) : ℝ))
      Filter.atTop (nhds (x : ℝ)) := by
    have htop : ((r.mul (r.mul x ⊤) ⊤ : UI60) : ℝ) = (x : ℝ) := by
      rw [r.unit, r.unit]
    rw [← htop]
    exact (hval.tendsto ⊤).comp d.lim
  have hyxR : (y : ℝ) < (x : ℝ) := Subtype.coe_lt_coe.mpr hyx
  have hmem : Set.Ioi (y : ℝ) ∈ nhds (x : ℝ) := isOpen_Ioi.mem_nhds hyxR
  have hev : ∀ᶠ n in Filter.atTop,
      (y : ℝ) < ((r.mul (r.mul x (d.u n)) (d.u n) : UI60) : ℝ) :=
    hlim.eventually hmem
  rcases Filter.eventually_atTop.mp hev with ⟨n, hn⟩
  have hyn : y < r.mul (r.mul x (d.u n)) (d.u n) :=
    Subtype.coe_lt_coe.mp (hn n le_rfl)
  have hxle : x ≤ pow60 r (d.u n) (tick60 d x n - 1) := by
    by_cases h0 : tick60 d x n = 0
    · rw [h0]
      exact le_top
    · rcases le_total x (pow60 r (d.u n) (tick60 d x n - 1)) with h | h
      · exact h
      · have hle' : tick60 d x n ≤ tick60 d x n - 1 :=
          (tick_le60 d x n (tick60 d x n - 1)).mpr h
        omega
  have hpow_le : r.mul (r.mul x (d.u n)) (d.u n) ≤ pow60 r (d.u n) (tick60 d x n + 1) := by
    have hstep1 : r.mul x (d.u n) ≤ pow60 r (d.u n) (tick60 d x n - 1 + 1) :=
      res_mono r hxle le_rfl
    have hstep2 : r.mul (r.mul x (d.u n)) (d.u n) ≤
        pow60 r (d.u n) (tick60 d x n - 1 + 1 + 1) :=
      res_mono r hstep1 le_rfl
    have hanti : pow60 r (d.u n) (tick60 d x n - 1 + 1 + 1) ≤
        pow60 r (d.u n) (tick60 d x n + 1) :=
      nil60_pow60_anti r (d.u n) (by omega)
    exact hstep2.trans hanti
  have hy_lt_pow : y < pow60 r (d.u n) (tick60 d x n + 1) := lt_of_lt_of_le hyn hpow_le
  have htick : tick60 d x n + 2 ≤ tick60 d y n := by
    have hnot : ¬ tick60 d y n ≤ tick60 d x n + 1 := by
      intro hle
      exact lt_irrefl y (lt_of_lt_of_le hy_lt_pow ((tick_le60 d y n (tick60 d x n + 1)).mp hle))
    omega
  have hx_err : len60 d x ≤ rate60 d x n := (len_err60 d x n).2
  have hy_err : rate60 d y n - 1 / (den60 n : ℝ) ≤ len60 d y := (len_err60 d y n).1
  have hden_pos : (0 : ℝ) < (den60 n : ℝ) := rtiso60_den_pos n
  have htickR : (tick60 d x n : ℝ) + 2 ≤ (tick60 d y n : ℝ) := by
    exact_mod_cast htick
  have hgap : (0 : ℝ) < ((tick60 d y n : ℝ) - 1 - (tick60 d x n : ℝ)) / (den60 n : ℝ) :=
    div_pos (by linarith) hden_pos
  have hsplit : ((tick60 d y n : ℝ) - 1 - (tick60 d x n : ℝ)) / (den60 n : ℝ) =
      rate60 d y n - 1 / (den60 n : ℝ) - rate60 d x n := by
    unfold rate60
    rw [sub_div, sub_div]
  linarith

theorem rtiso60_len_top {r : Res UI60} (d : Dy60 r) : len60 d ⊤ = 0 := by
  have ht0 : tick60 d ⊤ 0 = 0 := by
    have hle : tick60 d ⊤ 0 ≤ 0 := (tick_le60 d ⊤ 0 0).mpr le_top
    omega
  have hle0 : len60 d ⊤ ≤ 0 := by
    have h1 : len60 d ⊤ ≤ rate60 d ⊤ 0 := (len_err60 d ⊤ 0).2
    unfold rate60 at h1
    rw [ht0] at h1
    simpa using h1
  have hge0 : 0 ≤ len60 d ⊤ := (len_bound60 d ⊤).1
  linarith

theorem rtiso60_len_bot {r : Res UI60} (d : Dy60 r) : len60 d ⊥ = 1 := by
  have hrate : rate60 d ⊥ = fun _ => (1 : ℝ) := by
    funext n
    have htick_ge : den60 n ≤ tick60 d ⊥ n := by
      have hpow : pow60 r (d.u n) (tick60 d ⊥ n) ≤ ⊥ :=
        (tick_le60 d ⊥ n (tick60 d ⊥ n)).mp le_rfl
      have hbot : pow60 r (d.u n) (tick60 d ⊥ n) = ⊥ := le_bot_iff.mp hpow
      exact (d.threshold n (tick60 d ⊥ n)).mp hbot
    have htick_eq : tick60 d ⊥ n = den60 n :=
      le_antisymm (tick_bounds60 d ⊥ n) htick_ge
    unfold rate60
    rw [htick_eq]
    exact div_self (rtiso60_den_pos n).ne'
  have hconst : Filter.Tendsto (rate60 d ⊥) Filter.atTop (nhds (1 : ℝ)) := by
    rw [hrate]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (lim_rate60 d ⊥) hconst

theorem rtiso60_len_pow {r : Res UI60} (d : Dy60 r) (x : UI60) (k : ℕ) :
    len60 d (pow60 r x k) = min 1 ((k : ℝ) * len60 d x) := by
  induction k with
  | zero =>
    change len60 d ⊤ = min 1 (((0 : ℕ) : ℝ) * len60 d x)
    rw [rtiso60_len_top d, Nat.cast_zero, zero_mul, min_eq_right zero_le_one]
  | succ k ih =>
    change len60 d (r.mul (pow60 r x k) x) = min 1 (((k + 1 : ℕ) : ℝ) * len60 d x)
    rw [len_mul60 d (pow60 r x k) x, ih]
    have hx0 : 0 ≤ len60 d x := (len_bound60 d x).1
    have hcast : ((k + 1 : ℕ) : ℝ) * len60 d x = (k : ℝ) * len60 d x + len60 d x := by
      push_cast
      ring
    rw [hcast]
    rcases le_total ((k : ℝ) * len60 d x) 1 with hle | hge
    · rw [min_eq_right hle]
    · rw [min_eq_left hge]
      have h1 : 1 ≤ 1 + len60 d x := by linarith
      have h2 : 1 ≤ (k : ℝ) * len60 d x + len60 d x := by linarith
      rw [min_eq_left h1, min_eq_left h2]

theorem rtiso60_len_u {r : Res UI60} (d : Dy60 r) (n : ℕ) :
    len60 d (d.u n) = 1 / (den60 n : ℝ) := by
  have hden_pos : (0 : ℝ) < (den60 n : ℝ) := rtiso60_den_pos n
  have hle : len60 d (d.u n) ≤ 1 / (den60 n : ℝ) := by
    have htick : tick60 d (d.u n) n ≤ 1 :=
      (tick_le60 d (d.u n) n 1).mpr (nil60_pow60_one r (d.u n)).le
    have htickR : (tick60 d (d.u n) n : ℝ) ≤ 1 := by exact_mod_cast htick
    have herr : len60 d (d.u n) ≤ rate60 d (d.u n) n := (len_err60 d (d.u n) n).2
    have hdiff : (0 : ℝ) ≤ (1 - (tick60 d (d.u n) n : ℝ)) / (den60 n : ℝ) :=
      div_nonneg (by linarith) hden_pos.le
    rw [sub_div] at hdiff
    unfold rate60 at herr
    linarith
  have hge : 1 / (den60 n : ℝ) ≤ len60 d (d.u n) := by
    have hbot : pow60 r (d.u n) (den60 n) = ⊥ :=
      (d.threshold n (den60 n)).mpr le_rfl
    have h1 : (1 : ℝ) = min 1 ((den60 n : ℝ) * len60 d (d.u n)) := by
      calc
        (1 : ℝ) = len60 d ⊥ := (rtiso60_len_bot d).symm
        _ = len60 d (pow60 r (d.u n) (den60 n)) := by rw [hbot]
        _ = _ := rtiso60_len_pow d (d.u n) (den60 n)
    have hmul : (1 : ℝ) ≤ (den60 n : ℝ) * len60 d (d.u n) :=
      h1.le.trans (min_le_right _ _)
    have hdiff : (0 : ℝ) ≤ ((den60 n : ℝ) * len60 d (d.u n) - 1) / (den60 n : ℝ) :=
      div_nonneg (by linarith) hden_pos.le
    rw [sub_div, rtiso60_mul_div_cancel _ _ hden_pos.ne'] at hdiff
    linarith
  exact le_antisymm hle hge

theorem rtiso60_len_pow_u {r : Res UI60} (d : Dy60 r) (n k : ℕ) (hk : k ≤ den60 n) :
    len60 d (pow60 r (d.u n) k) = (k : ℝ) / (den60 n : ℝ) := by
  have hden_pos : (0 : ℝ) < (den60 n : ℝ) := rtiso60_den_pos n
  rw [rtiso60_len_pow d (d.u n) k, rtiso60_len_u d n, ← mul_div_assoc, mul_one]
  have hkR : (k : ℝ) ≤ (den60 n : ℝ) := by exact_mod_cast hk
  have hdiff : (0 : ℝ) ≤ ((den60 n : ℝ) - (k : ℝ)) / (den60 n : ℝ) :=
    div_nonneg (by linarith) hden_pos.le
  rw [sub_div, div_self hden_pos.ne'] at hdiff
  have hle1 : (k : ℝ) / (den60 n : ℝ) ≤ 1 := by linarith
  exact min_eq_right hle1

theorem rtiso60_exists_dyadic {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ n k : ℕ, k ≤ den60 n ∧ a < (k : ℝ) / (den60 n : ℝ) ∧ (k : ℝ) / (den60 n : ℝ) < b := by
  have hba : 0 < b - a := by linarith
  rcases exists_nat_gt (1 / (b - a)) with ⟨n, hn⟩
  have hden_pos : (0 : ℝ) < (den60 n : ℝ) := rtiso60_den_pos n
  have hnd : (n : ℝ) < (den60 n : ℝ) := by exact_mod_cast rtiso60_lt_den n
  have hinv_lt : 1 / (b - a) < (den60 n : ℝ) := lt_trans hn hnd
  have h1_lt : (1 : ℝ) < (den60 n : ℝ) * b - (den60 n : ℝ) * a := by
    have hpos : (0 : ℝ) < ((den60 n : ℝ) - 1 / (b - a)) * (b - a) :=
      mul_pos (by linarith) hba
    rw [sub_mul, mul_comm (1 / (b - a)) (b - a), ← mul_div_assoc, mul_one,
        div_self hba.ne', mul_sub] at hpos
    linarith
  let k : ℕ := Nat.floor ((den60 n : ℝ) * a) + 1
  have hk_eq : (k : ℝ) = (Nat.floor ((den60 n : ℝ) * a) : ℝ) + 1 := by
    change ((Nat.floor ((den60 n : ℝ) * a) + 1 : ℕ) : ℝ) = _
    rw [Nat.cast_add, Nat.cast_one]
  have hka : (den60 n : ℝ) * a < (k : ℝ) := by
    have hlt : (den60 n : ℝ) * a < (Nat.floor ((den60 n : ℝ) * a) : ℝ) + 1 :=
      Nat.lt_floor_add_one ((den60 n : ℝ) * a)
    linarith
  have hkb : (k : ℝ) < (den60 n : ℝ) * b := by
    have hfl : (Nat.floor ((den60 n : ℝ) * a) : ℝ) ≤ (den60 n : ℝ) * a :=
      Nat.floor_le (mul_nonneg hden_pos.le ha)
    linarith
  have hk_le : k ≤ den60 n := by
    have hdb : (0 : ℝ) ≤ (den60 n : ℝ) * (1 - b) :=
      mul_nonneg hden_pos.le (by linarith)
    rw [mul_sub, mul_one] at hdb
    have hk_ltR : (k : ℝ) < (den60 n : ℝ) := by linarith
    have hk_lt : k < den60 n := by exact_mod_cast hk_ltR
    omega
  have ha_lt : a < (k : ℝ) / (den60 n : ℝ) := by
    have hpos : (0 : ℝ) < ((k : ℝ) - (den60 n : ℝ) * a) / (den60 n : ℝ) :=
      div_pos (by linarith) hden_pos
    rw [sub_div, rtiso60_mul_div_cancel _ _ hden_pos.ne'] at hpos
    linarith
  have hb_gt : (k : ℝ) / (den60 n : ℝ) < b := by
    have hpos : (0 : ℝ) < ((den60 n : ℝ) * b - (k : ℝ)) / (den60 n : ℝ) :=
      div_pos (by linarith) hden_pos
    rw [sub_div, rtiso60_mul_div_cancel _ _ hden_pos.ne'] at hpos
    linarith
  exact ⟨n, k, hk_le, ha_lt, hb_gt⟩

theorem len_surj60 {r : Res UI60} (d : Dy60 r) (hc : Continuous (Function.uncurry r.mul)) :
    ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 → ∃ x : UI60, len60 d x = t := by
  intro t ht
  have hstrict : StrictAnti (len60 d) := len_strict60 d hc
  let S : Set UI60 := {y : UI60 | t ≤ len60 d y}
  let x : UI60 := sSup S
  refine ⟨x, ?_⟩
  rcases lt_trichotomy (len60 d x) t with hlt | heq | hgt
  · exfalso
    rcases rtiso60_exists_dyadic (len_bound60 d x).1 hlt ht.2 with ⟨n, k, hk, h1, h2⟩
    let z : UI60 := pow60 r (d.u n) k
    have hz : len60 d z = (k : ℝ) / (den60 n : ℝ) := rtiso60_len_pow_u d n k hk
    have hxz : x ≤ z := sSup_le fun y hy => by
      have hty : t ≤ len60 d y := hy
      rcases le_total y z with h | h
      · exact h
      · have hle : len60 d y ≤ len60 d z := hstrict.antitone h
        linarith
    have hle : len60 d z ≤ len60 d x := hstrict.antitone hxz
    linarith
  · exact heq
  · exfalso
    rcases rtiso60_exists_dyadic ht.1 hgt (len_bound60 d x).2 with ⟨n, k, hk, h1, h2⟩
    let z : UI60 := pow60 r (d.u n) k
    have hz : len60 d z = (k : ℝ) / (den60 n : ℝ) := rtiso60_len_pow_u d n k hk
    have hzS : z ∈ S := by
      change t ≤ len60 d z
      linarith
    have hzx : z ≤ x := le_sSup hzS
    have hle : len60 d x ≤ len60 d z := hstrict.antitone hzx
    linarith

def LukIso60 (r : Res UI60) (e : UI60 ≃o UI60) :=
  ∀ x y : UI60, (e (r.mul x y)).val = max 0 ((e x).val + (e y).val - 1)

theorem lukNeg60 (r : Res UI60) (e : UI60 ≃o UI60) (he : LukIso60 r e) (x : UI60) :
    (e (negL r x)).val = 1 - (e x).val := by
  have law (y : UI60) : y ≤ negL r x ↔ (e y).val ≤ 1 - (e x).val := by
    rw [negL,← r.adj,← e.le_iff_le,e.map_bot]
    change (e (r.mul y x)).val ≤ (⊥ : UI60).val ↔ _
    rw [he,nil60_coe_bot,max_le_iff,and_iff_right le_rfl,sub_nonpos,le_sub_iff_add_le]
  refine le_antisymm ((law _).mp le_rfl) ?_
  let c : UI60 := ⟨1 - (e x).val,sub_nonneg.mpr (e x).property.2,sub_le_self _ (e x).property.1⟩
  have z := (law (e.symm c)).mpr (by rw [e.apply_symm_apply])
  have w := e.monotone z
  rw [e.apply_symm_apply] at w
  exact w

theorem lukIso60_of_dn (r : Res UI60) (hc : Continuous (Function.uncurry r.mul)) (h : DoubleNeg r) :
    ∃ e, LukIso60 r e := by
  obtain ⟨u,a,b,c,f⟩ := grid60 r h hc
  let d : Dy60 r := ⟨u,a,b,c,f⟩
  let t : UI60 → UI60 := fun x =>
    ⟨1 - len60 d x,sub_nonneg.mpr (len_bound60 d x).2,sub_le_self _ (len_bound60 d x).1⟩
  have strict : StrictMono t := fun _ _ z => sub_lt_sub_left (len_strict60 d hc z) 1
  have onto : Function.Surjective t := by
    intro v
    obtain ⟨x,hx⟩ := len_surj60 d hc (1-v.val)
      ⟨sub_nonneg.mpr v.property.2,sub_le_self _ v.property.1⟩
    refine ⟨x,Subtype.ext ?_⟩
    change 1 - len60 d x = v.val
    rw [hx,sub_sub_cancel]
  let e : UI60 ≃o UI60 := { toEquiv := Equiv.ofBijective t ⟨strict.injective,onto⟩
                            map_rel_iff' := strict.le_iff_le }
  refine ⟨e,fun x y => ?_⟩
  change 1 - len60 d (r.mul x y) = max 0 ((1 - len60 d x) + (1 - len60 d y) - 1)
  rw [len_mul60,min_def,max_def]
  split_ifs <;> linarith

def claim_45 : Prop := ∀ r : Res UI60, Continuous (Function.uncurry r.mul) →
  (DoubleNeg r ↔ ∃ e : UI60 ≃o UI60, LukIso60 r e)

theorem prove_claim_45 : claim_45 := by
  intro r hc
  refine ⟨lukIso60_of_dn r hc,?_⟩
  rintro ⟨e,he⟩ x
  apply e.injective
  apply Subtype.ext
  rw [lukNeg60 r e he,lukNeg60 r e he,sub_sub_cancel]

def exPair (a : L) : Bool → Unit → L := fun b _ => if b then a else ⊥

def keepFirst : Set Bool := {false}

theorem exCompK (r : Res L) (p : X → Unit → L) (x : X) (h : p x () = ⊤) (l : Unit → L) :
    toK r p (backK r p l) = l := by
  refine le_antisymm ((sub_top r _ _).mp ((adjK r p).counit l)) ?_
  intro y
  cases y
  apply le_iSup_of_le x
  rw [h,r.unit]
  simp only [backK,iInf_unique, h,res_unit]
  exact le_rfl

theorem exGoodK (r : Res L) (a : L) :
    let q := negP r (exPair a)
    (∀ l, toK r q (backK r q l) = l ∧ toK r (frows q keepFirst) (backK r (frows q keepFirst) l) = l) ∧
    Reduct (squareK r q keepFirst univ) := by
  intro q
  have w (l : Unit → L) : toK r q (backK r q l) = l ∧
      toK r (frows q keepFirst) (backK r (frows q keepFirst) l) = l :=
    ⟨exCompK r q false (rev_neg_bot r) l,exCompK r _ ⟨false,rfl⟩ (rev_neg_bot r) l⟩
  exact ⟨w,(prove_claim_12 _ _ _ _).mpr
    ⟨(xK_iff r q keepFirst).mpr (funext fun l => (w l).1.trans (w l).2.symm),rev_yredK_univ _ _⟩⟩

noncomputable def fEntry (r : Res L) (p : X → Unit → L) (u : L) :=
  toF r p (backF r p (fun _ => u)) ()

theorem exCompF (r : Res L) (a u : L) :
    fEntry r (exPair a) u = r.imp (r.imp u ⊥) ⊥ ⊓ r.imp (r.imp u a) a ∧
    fEntry r (frows (exPair a) keepFirst) u = r.imp (r.imp u ⊥) ⊥ := by
  constructor
  · unfold fEntry toF
    rw [ex7_iInf_bool]
    simp [backF,exPair]
  · unfold fEntry toF keepFirst
    rw [ex7_iInf_singleton]
    simp [backF,frows,exPair]

def distinguishes (r : Res L) (a u v : L) :=
  let p := exPair a
  (fEntry r p u = v) ∧ (fEntry r (frows p keepFirst) u = ⊤) ∧
  v ≠ ⊤ ∧ ¬ Reduct (squareF r p keepFirst univ)

theorem exDist (r : Res L) (a u v : L) (h : r.imp (r.imp u ⊥) ⊥ = ⊤)
    (g : r.imp (r.imp u a) a = v) (b : v ≠ ⊤) : distinguishes r a u v := by
  obtain ⟨h1,h2⟩ := exCompF r a u
  rw [h,g,top_inf_eq] at h1
  have h3 := h2.trans h
  refine ⟨h1,h3,b,fun z => b ?_⟩
  have y := (xF_iff r (exPair a) keepFirst).mp ((prove_claim_5 _ _ _ _).mp z).1
  exact h1.symm.trans ((congrFun (congrFun y (fun _ => u)) ()).trans h3)

noncomputable def tinyG : Res (Fin 3) where
  mul := min
  imp a b := if a ≤ b then ⊤ else b
  comm := min_comm
  assoc := min_assoc
  unit a := min_eq_left le_top
  adj := by
    intro a b c
    rw [min_le_iff]
    split_ifs with h <;> simp [h]

def claim_46 : Prop :=
  let a : Fin 3 := 1
  negL tinyG (negL tinyG a) = ⊤ ∧ a ≠ ⊤ ∧ ¬ DoubleNeg tinyG ∧
  let q := negP tinyG (exPair a)
  q false () = ⊤ ∧ q true () = ⊥ ∧
  (∀ l, toK tinyG q (backK tinyG q l) = l ∧
    toK tinyG (frows q keepFirst) (backK tinyG (frows q keepFirst) l) = l) ∧
  Reduct (squareK tinyG q keepFirst univ) ∧ distinguishes tinyG a a a

theorem prove_claim_46 : claim_46 := by
  have h : negL tinyG (negL tinyG 1) = ⊤ := by decide +kernel
  have t : (1 : Fin 3) ≠ ⊤ := by decide +kernel
  have z := exGoodK tinyG 1
  exact ⟨h,t,fun n => t ((n 1).symm.trans h),rev_neg_bot _,by decide +kernel,z.1,z.2,
    exDist tinyG 1 1 1 h (by decide +kernel) t⟩

def claim_47 : Prop := ∀ a : ENNReal, 0 < a → a < ⊤ →
  let v := OrderDual.toDual a
  Reduct (squareK lawRes (negP lawRes (exPair v)) keepFirst univ) ∧
    ∀ u : ENNReal, 0 < u → u ≤ a → distinguishes lawRes v (OrderDual.toDual u) (OrderDual.toDual u)

theorem prove_claim_47 : claim_47 := by
  intro a _ ha v
  refine ⟨(exGoodK lawRes v).2,fun u h hu => ?_⟩
  exact exDist _ _ _ _ (exr_lawRes_doubleImp_bot hu ha) (exr_lawRes_doubleImp_val hu ha)
    (show u ≠ 0 from ne_of_gt h)

def claim_48 : Prop := ¬ DoubleNeg gdRes ∧ ∀ a : UI60, 0 < a → a < 1 →
  Reduct (squareK gdRes (negP gdRes (exPair a)) keepFirst univ) ∧
  ∀ u : UI60, 0 < u → u ≤ a → distinguishes gdRes a u a

theorem prove_claim_48 : claim_48 := by
  refine ⟨exr_gdRes_not_doubleNeg,fun a _ h => ⟨(exGoodK gdRes a).2,fun u k w => ?_⟩⟩
  exact exDist _ _ _ _ (by rw [exr_unit_bot_eq_zero,exr_gdRes_doubleImp_zero k,exr_unit_top_eq_one])
    (exr_gdRes_doubleImp_val w h) (by rw [exr_unit_top_eq_one]; exact ne_of_lt h)

def claim_49 : Prop := ¬ DoubleNeg prRes ∧ ∀ a : UI60, 0 < a → a < 1 →
  Reduct (squareK prRes (negP prRes (exPair a)) keepFirst univ) ∧
  ∀ u : UI60, 0 < u → u ≤ a → distinguishes prRes a u a

theorem prove_claim_49 : claim_49 := by
  refine ⟨exr_prRes_not_doubleNeg,fun a _ h => ⟨(exGoodK prRes a).2,fun u k w => ?_⟩⟩
  exact exDist _ _ _ _ (by rw [exr_unit_bot_eq_zero,exr_prRes_doubleImp_zero k,exr_unit_top_eq_one])
    (exr_prRes_doubleImp_val w h) (by rw [exr_unit_top_eq_one]; exact ne_of_lt h)

def claim_50 : Prop := ∀ a : UI60, 0 < a → a < 1 →
  Reduct (squareK prRes (negP prRes (exPair a)) {true} univ)

theorem pr_other_row (a : UI60) (h : 0 < a) :
    ¬ Reduct (squareK prRes (negP prRes (exPair a)) {true} univ) := by
  intro v
  let q := negP prRes (exPair a)
  let B : Set Bool := {true}
  have f := (xK_iff prRes q B).mp ((prove_claim_12 _ _ _ _).mp v).1
  let l : Unit → UI60 := fun _ => ⊤
  have w := ((exCompK prRes q false (rev_neg_bot _) l).symm.trans (congrFun f l))
  have c : (⊤ : UI60) ≤ ⊥ := by
    change l () ≤ ⊥
    rw [w]
    apply iSup_le
    intro y
    have hy : y.val = true := mem_singleton_iff.mp y.property
    have ht : q y.val () = ⊥ := by
      rw [hy]
      change prRes.imp a ⊥ = ⊥
      rw [exr_unit_bot_eq_zero,exr_prRes_imp_zero h]
    dsimp only
    rw [ht,nil60_mul_bot]
  exact not_le.mpr grid60_bot_lt_top c

theorem refute_claim_50 : ¬ claim_50 := by
  let v : UI60 := ⟨1/2,by constructor <;> norm_num⟩
  have h : (0 : UI60) < v := by change (0 : ℝ) < 1/2; norm_num
  have t : v < (1 : UI60) := by change (1/2 : ℝ) < 1; norm_num
  exact fun u => pr_other_row v h (u v h t)

def costRun {U : Type} (test : U → Bool) (n : ℕ) : List U → Bool × ℕ
  | [] => (true,0)
  | a :: as =>
    if test a then ((costRun test n as).1,n + (costRun test n as).2) else (false,n)

theorem costRun_spec {U : Type} (test : U → Bool) (n : ℕ) (xs : List U) :
    (costRun test n xs).1 = xs.all test ∧
    (costRun test n xs).2 ≤ xs.length * n ∧
    (xs.all test = true → (costRun test n xs).2 = xs.length * n) := by
  induction xs with
  | nil => simp [costRun]
  | cons a xs ih =>
    cases h : test a with
    | true =>
      simp only [costRun,h,ite_true,List.all_cons,Bool.true_and,List.length_cons,Nat.succ_mul]
      exact ⟨ih.1,by rw [add_comm n];exact Nat.add_le_add_right ih.2.1 n,
        fun t => by rw [ih.2.2 t,add_comm]⟩
    | false => simp [costRun,h,Nat.succ_mul]

noncomputable def loopWork (X Y : Type) [Fintype X] [Fintype Y] (B : Set Y) :=
  2 * Fintype.card ((X × Y) ⊕ (Y × X)) +
  2 * Fintype.card ((X × B) ⊕ (B × X)) + Fintype.card X

noncomputable def enumWeights (X L : Type) [Fintype X] [Fintype L] : List (X → L) :=
  (Finset.univ : Finset (X → L)).toList

theorem workOne (X Y L : Type) [Fintype X] [Fintype Y] [Fintype L]
    (B : Set Y) (t : (X → L) → Bool) :
    (costRun t (loopWork X Y B) (enumWeights X L)).2 ≤
      Fintype.card L ^ Fintype.card X * (8 * (Fintype.card X * Fintype.card Y) + Fintype.card X) := by
  apply (costRun_spec _ _ _).2.1.trans
  unfold enumWeights loopWork
  rw [Finset.length_toList,Finset.card_univ,Fintype.card_fun]
  apply Nat.mul_le_mul_left
  have h : Fintype.card B ≤ Fintype.card Y := Fintype.card_le_of_injective (fun y : B => y.val) Subtype.val_injective
  simp only [Fintype.card_sum,Fintype.card_prod]
  have w := Nat.mul_le_mul_left (Fintype.card X) h
  nlinarith

def claim_51 : Prop := ∀ {L X Y : Type} [Fintype L] [Fintype X] [Fintype Y]
    (A : Set X) (B : Set Y) (t : (X → L) → Bool) (s : (Y → L) → Bool),
  let m := Fintype.card X
  let n := Fintype.card Y
  let l := Fintype.card L
  let f := costRun t (loopWork X Y B) (enumWeights X L)
  let g := costRun s (loopWork Y X A) (enumWeights Y L)
  (enumWeights X L).length = l^m ∧ (enumWeights Y L).length = l^n ∧
  (∀ x, x ∈ enumWeights X L) ∧ (∀ y, y ∈ enumWeights Y L) ∧
  f.1 = (enumWeights X L).all t ∧ g.1 = (enumWeights Y L).all s ∧
  (f.1 = true → f.2 = l^m * loopWork X Y B) ∧ (g.1 = true → g.2 = l^n * loopWork Y X A) ∧
  f.2 + g.2 ≤ l^m * (8*(m*n) + m) + l^n * (8*(n*m) + n) ∧
  (0 < m → 0 < n → f.2 + g.2 ≤ 9 * (l^m * m * n + l^n * m * n))

theorem prove_claim_51 : claim_51 := by
  intro L X Y _ _ _ A B t s m n l f g
  have u : (enumWeights X L).length = l^m := by simp [enumWeights,l,m]
  have v : (enumWeights Y L).length = l^n := by simp [enumWeights,l,n]
  have a := costRun_spec t (loopWork X Y B) (enumWeights X L)
  have b := costRun_spec s (loopWork Y X A) (enumWeights Y L)
  have h := Nat.add_le_add (workOne X Y L B t) (workOne Y X L A s)
  refine ⟨u,v,by simp [enumWeights],by simp [enumWeights],a.1,b.1,
    fun z => (a.2.2 (a.1 ▸ z)).trans (by rw [u]),fun z => (b.2.2 (b.1 ▸ z)).trans (by rw [v]),h,?_⟩
  intro hm hn
  have a1 : 8*(m*n) + m ≤ 9*(m*n) := by nlinarith [Nat.le_mul_of_pos_right m hn]
  have b1 : 8*(n*m) + n ≤ 9*(n*m) := by nlinarith [Nat.le_mul_of_pos_right n hm]
  exact h.trans ((Nat.add_le_add (Nat.mul_le_mul_left (l^m) a1) (Nat.mul_le_mul_left (l^n) b1)).trans
    (le_of_eq (by ring)))

theorem ctRowF (r : Res L) (p : X → Y → L) (A : Set X) :
    CtsL (@Subtype.val X (fun x => x ∈ A)) (clF r (frows p A)) (clF r p) :=
  (info_cts r (frows p A) p Subtype.val id (fun _ _ => rfl)).1

theorem ctColF (r : Res L) (p : X → Y → L) (B : Set Y) :
    CtsL id (clF r p) (clF r (fcols p B)) :=
  (info_cts r p (fcols p B) id Subtype.val (fun _ _ => rfl)).1

noncomputable def pRowF (r : Res L) (p : X → Y → L) (A : Set X) :
    Fixed (clF r p) → Fixed (clF r (frows p A)) := clsPull Subtype.val (ctRowF r p A)
noncomputable def iRowF (r : Res L) (p : X → Y → L) (A : Set X) :
    Fixed (clF r (frows p A)) → Fixed (clF r p) := clsPush r Subtype.val (clF_closed r p)
noncomputable def pColF (r : Res L) (p : X → Y → L) (B : Set Y) :
    Fixed (clF r p) → Fixed (clF r (fcols p B)) := clsPush r id (clF_closed r _)
noncomputable def iColF (r : Res L) (p : X → Y → L) (B : Set Y) :
    Fixed (clF r (fcols p B)) → Fixed (clF r p) := clsPull id (ctColF r p B)

def claim_52 : Prop := ∀ {L X Y : Type} [CompleteLattice L] (r : Res L)
    (p : X → Y → L) (A : Set X) (B : Set Y),
  let s := squareF r p A B
  Infom (frows p A) p Subtype.val id ∧ Infom p (fcols p B) id Subtype.val ∧
  EAdj r (ordFix r (clF r (frows p A))) (ordFix r (clF r p)) (iRowF r p A) (pRowF r p A) ∧
  EAdj r (ordFix r (clF r p)) (ordFix r (clF r (fcols p B))) (pColF r p B) (iColF r p B) ∧
  s.lower1 = pColF r (frows p A) B ∘ pRowF r p A ∧
  s.lower2 = pRowF r (fcols p B) A ∘ pColF r p B ∧
  s.upper1 = iRowF r p A ∘ iColF r (frows p A) B ∧
  s.upper2 = iColF r p B ∘ iRowF r (fcols p B) A

theorem prove_claim_52 : claim_52 := by
  intro L X Y _ r p A B s
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,
    prove_claim_2 r _ _ _ (clF_closed r _) (clF_closed r _) (ctRowF r p A),
    prove_claim_2 r _ _ _ (clF_closed r _) (clF_closed r _) (ctColF r p B),?_,?_,?_,?_⟩
  · funext x
    apply Subtype.ext
    exact congrArg (clF r (fcols (frows p A) B)) (direct_id (cutL A x.val)).symm
  · funext x
    apply Subtype.ext
    exact congrArg (cutL A ∘ clF r (fcols p B)) (direct_id x.val).symm
  · funext x
    apply Subtype.ext
    exact congrArg (clF r p) (direct_pad A x.val).symm
  · funext x
    apply Subtype.ext
    exact congrArg (clF r (fcols p B)) (direct_pad A x.val).symm

def claim_53 : Prop := ∀ {L X Y : Type} [CompleteLattice L] (r : Res L), DoubleNeg r →
    ∀ (p : X → Y → L) (A : Set X) (B : Set Y) (m : A → L),
      clF r p (padL A m) = clK r (negP r p) (padL A m) ∧
      clF r (fcols (frows p A) B) m = clK r (fcols (frows (negP r p) A) B) m

theorem prove_claim_53 : claim_53 := by
  intro L X Y _ r h p A B m
  exact ⟨congrFun (neg_cl r h p).symm _,congrFun (neg_cl r h (fcols (frows p A) B)).symm _⟩

def claim_54 : Prop := ∀ {L : Type} [CompleteLattice L] (r : Res L), ¬ DoubleNeg r →
    ∃ (a : L), Reduct (squareK r (negP r (exPair a)) keepFirst univ) ∧
      ¬ Reduct (squareF r (exPair a) keepFirst univ)

theorem prove_claim_54 : claim_54 := by
  intro L _ r h
  obtain ⟨a,w⟩ := not_forall.mp h
  refine ⟨a,(exGoodK r a).2,fun y => w ?_⟩
  have z := (xF_iff r (exPair a) keepFirst).mp ((prove_claim_5 _ _ _ _).mp y).1
  have t : fEntry r (exPair a) a = fEntry r (frows (exPair a) keepFirst) a :=
    congrFun (congrFun z (fun _ => a)) ()
  rw [(exCompF r a a).1,(exCompF r a a).2,(res_top r a a).mpr le_rfl,res_unit] at t
  exact le_antisymm (t.symm.le.trans inf_le_right) (rev_le_neg_neg r a)

end Audit.A5463
