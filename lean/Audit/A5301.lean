import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5301

open Set Filter Topology

abbrev U := ↥unitInterval

noncomputable def rr (f : U → U) (x : U) := ⨆ t, ⨆ (_ : x < t), f t

noncomputable def ll (f : U → U) (x : U) := ⨅ t, ⨅ (_ : t < x), f t

def ICond (f : U → U) : Prop := ∀ A : Set U, f (sInf A) = ⨆ t ∈ A, f t

def Fuz := { f : U → U // ICond f }

theorem ranti (f : U → U) : Antitone (rr f) := by
  intro x y h
  exact iSup_le fun t => iSup_le fun p => le_iSup₂_of_le t (h.trans_lt p) le_rfl

theorem lanti (f : U → U) : Antitone (ll f) := by
  intro x y h
  exact le_iInf fun t => le_iInf fun p => iInf₂_le_of_le t (p.trans_le h) le_rfl

theorem rcond (f : U → U) : ICond (rr f) := by
  intro A
  apply le_antisymm
  · refine iSup_le fun t => iSup_le fun p => ?_
    obtain ⟨s, hs, st⟩ := sInf_lt_iff.mp p
    exact le_iSup₂_of_le s hs (le_iSup₂_of_le t st le_rfl)
  · exact iSup_le fun t => iSup_le fun p => ranti f (sInf_le p)

theorem inf_above (x : U) : sInf (Ioi x) = x := by
  refine le_antisymm ?_ (le_sInf fun _ ht => ht.le)
  by_contra! h
  obtain ⟨s, hs, st⟩ := exists_between h
  exact st.not_ge (sInf_le (s := Ioi x) hs)

theorem cond_eq (f : U → U) : ICond f ↔ rr f = f := by
  refine ⟨fun h => ?_, fun h => h ▸ rcond f⟩
  funext x
  change (⨆ t ∈ Ioi x, f t) = _
  rw [← h, inf_above]

theorem cond_iff (f : U → U) :
    ICond f ↔ Antitone f ∧ f ⊤ = ⊥ ∧ ∀ x, ContinuousWithinAt f (Ici x) x := by
  rw [cond_eq]
  constructor
  · intro h
    have am : Antitone f := h ▸ ranti f
    refine ⟨am, ?_, fun x => tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩⟩
    · have v := congrFun h ⊤
      simpa [rr] using v.symm
    · rw [← congrFun h x, rr, lt_iSup_iff] at hb
      obtain ⟨y, hy⟩ := hb
      obtain ⟨xy, hy⟩ := lt_iSup_iff.mp hy
      filter_upwards [Ico_mem_nhdsGE xy] with z hz
      exact hy.trans_le (am hz.2.le)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (am hy).trans_lt hb
  · rintro ⟨am, ft, c⟩
    funext x
    refine le_antisymm (iSup_le fun t => iSup_le fun p => am p.le) ?_
    rcases eq_or_lt_of_le (le_top : x ≤ ⊤) with rfl | h
    · rw [ft]
      exact bot_le
    · have := nhdsGT_neBot_of_exists_gt ⟨_, h⟩
      apply le_of_tendsto (continuousWithinAt_Ioi_iff_Ici.mpr (c x))
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact le_iSup₂_of_le y (mem_Ioi.mp hy) le_rfl

instance : CoeFun Fuz (fun _ => U → U) := ⟨fun x => x.val⟩

theorem fext {f g : Fuz} (h : ∀ x, f x = g x) : f = g :=
  Subtype.ext (funext h)

instance : PartialOrder Fuz := PartialOrder.lift (fun f : Fuz => f.val) Subtype.val_injective

theorem Fuz.right (f : Fuz) (x : U) : rr f x = f x :=
  congrFun ((cond_eq _).mp f.property) x

theorem Fuz.anti (f : Fuz) : Antitone f := ((cond_iff _).mp f.property).1
theorem Fuz.last (f : Fuz) : f ⊤ = ⊥ := ((cond_iff _).mp f.property).2.1

theorem Fuz.lt_val {f : Fuz} {x b : U} : b < f x ↔ ∃ t, x < t ∧ b < f t := by
  rw [← f.right x, rr, lt_iSup_iff]
  simp only [lt_iSup_iff, exists_prop]

noncomputable instance : SupSet Fuz where
  sSup A := ⟨fun x => ⨆ f ∈ A, f x, by
    intro s
    simp only [show ∀ f : Fuz, f (sInf s) = ⨆ t ∈ s, f t from fun f => f.property s]
    apply le_antisymm
    · exact iSup_le fun f => iSup_le fun hf => iSup_le fun t => iSup_le fun ht =>
        le_iSup₂_of_le t ht (le_iSup₂_of_le f hf le_rfl)
    · exact iSup_le fun t => iSup_le fun ht => iSup_le fun f => iSup_le fun hf =>
        le_iSup₂_of_le f hf (le_iSup₂_of_le t ht le_rfl)⟩

noncomputable instance : CompleteLattice Fuz := completeLatticeOfSup Fuz fun _ =>
  ⟨fun f hf _ => le_iSup₂_of_le f hf le_rfl, fun _ h x => iSup_le fun _ =>
    iSup_le fun hf => h hf x⟩

theorem sup_eval (A : Set Fuz) (x : U) : (sSup A) x = ⨆ f ∈ A, f x := rfl

theorem join_eval (f g : Fuz) (x : U) : (f ⊔ g) x = max (f x) (g x) := by
  rw [← sSup_pair, sup_eval, iSup_pair]

theorem big_eval {ι : Sort*} (p : ι → Fuz) (x : U) :
    (⨆ i, p i) x = ⨆ i, p i x := by
  rw [← sSup_range, sup_eval, iSup_range]

theorem bot_eval (x : U) : (⊥ : Fuz) x = ⊥ := by
  rw [← sSup_empty, sup_eval]
  simp

def Raw := {f : U → U // Antitone f ∧ f ⊥ = ⊤ ∧ f ⊤ = ⊥}

noncomputable instance : Setoid Raw := Setoid.ker (fun f => (ll f.val, rr f.val))

noncomputable def rawMap : Quotient (inferInstance : Setoid Raw) → Fuz :=
  Quotient.lift (fun f => ⟨rr f.val, rcond f.val⟩)
    (fun _ _ h => Subtype.ext (congrArg Prod.snd h))

theorem recover_left {f : U → U} (h : Antitone f) : ll (rr f) = ll f := by
  funext x
  refine le_antisymm (le_iInf fun t => le_iInf fun p => iInf₂_le_of_le t p ?_) ?_
  · exact iSup_le fun y => iSup_le fun q => h q.le
  · refine le_iInf fun t => le_iInf fun p => ?_
    obtain ⟨z, tz, zx⟩ := exists_between p
    exact iInf₂_le_of_le z zx (le_iSup₂_of_le z tz le_rfl)

noncomputable def represent (f : Fuz) : Raw :=
  ⟨fun x => if x = ⊥ then ⊤ else f x, by
    refine ⟨?_, by simp, by simp [f.last]⟩
    intro x y h
    by_cases hx : x = ⊥
    · simp [hx]
    · have hy : y ≠ ⊥ := fun e => hx (eq_bot_iff.mpr (h.trans e.le))
      simpa [hx, hy] using f.anti h⟩

theorem represented (f : Fuz) : rr (represent f).val = f.val := by
  funext x
  have h := f.right x
  refine Eq.trans ?_ h
  exact iSup_congr fun y => iSup_congr fun xy => ite_eq_right (ne_bot_of_gt xy)

def claim_1 : Prop := Function.Bijective rawMap

theorem prove_claim_1 : claim_1 := by
  refine ⟨fun a b => ?_, fun f => ⟨⟦represent f⟧, Subtype.ext (represented f)⟩⟩
  induction a, b using Quotient.inductionOn₂ with
  | _ a b =>
    intro h
    have he : rr a.val = rr b.val := congrArg Subtype.val h
    apply Quotient.sound
    exact Prod.ext (by
      change ll a.val = ll b.val
      rw [← recover_left a.property.1, ← recover_left b.property.1, he]) he

noncomputable def cut (f : Fuz) (y : U) : U := sInf {x | f x ≤ y}

theorem adj_le (f : Fuz) (y x : U) : cut f y ≤ x ↔ f x ≤ y := by
  refine ⟨fun h => (f.anti h).trans ?_, fun h => sInf_le (s := {z | f z ≤ y}) h⟩
  unfold cut
  rw [f.property]
  exact iSup_le fun _ => iSup_le fun hz => hz

noncomputable def adj (f : Fuz) : Fuz :=
  ⟨cut f, by
    intro s
    exact eq_of_forall_ge_iff fun x => by
      simp only [adj_le, iSup_le_iff, le_sInf_iff]⟩

theorem adj_gc (f : Fuz) (y x : U) : adj f y ≤ x ↔ f x ≤ y := adj_le f y x

theorem adj_inv (f : Fuz) : adj (adj f) = f :=
  fext fun x => eq_of_forall_ge_iff fun y => (adj_gc (adj f) x y).trans (adj_gc f y x)

theorem adj_mono : Monotone adj := by
  intro f g h y
  rw [adj_gc]
  exact (h _).trans ((adj_gc _ _ _).mp le_rfl)

theorem adj_order (f g : Fuz) : adj f ≤ adj g ↔ f ≤ g :=
  ⟨fun h => by simpa only [adj_inv] using adj_mono h, fun h => adj_mono h⟩

noncomputable def swapF : Fuz ≃o Fuz :=
  ⟨⟨adj, adj, adj_inv, adj_inv⟩, adj_order _ _⟩

def claim_2 : Prop := ∀ f : Fuz,
    (∀ x y, f x ≤ y ↔ adj f y ≤ x) ∧
    (∀ g : U → U, (∀ x y, f x ≤ y ↔ g y ≤ x) → g = (adj f).val) ∧
    adj (adj f) = f ∧ ∀ g : Fuz, f ≤ g ↔ adj f ≤ adj g

theorem prove_claim_2 : claim_2 := by
  intro f
  refine ⟨fun _ _ => (adj_gc _ _ _).symm, fun g h => ?_, adj_inv f, fun g => (adj_order f g).symm⟩
  exact funext fun y => eq_of_forall_ge_iff fun x => (h x y).symm.trans (adj_gc f y x).symm

noncomputable def rect (r a : U) : Fuz :=
  ⟨fun x => if x < r then a else ⊥, by
    intro s
    by_cases h : sInf s < r
    · obtain ⟨x, hx, xr⟩ := sInf_lt_iff.mp h
      simp only [h, ↓reduceIte]
      apply le_antisymm
      · exact le_iSup₂_of_le x hx (by simp [xr])
      · exact iSup_le fun t => iSup_le fun _ => by split <;> simp
    · simp only [h, ↓reduceIte]
      exact bot_unique (iSup_le fun t => iSup_le fun ht =>
        (ite_eq_right (not_lt_of_ge ((le_of_not_gt h).trans (sInf_le ht)))).le) |>.symm⟩

theorem rect_eval (r a x : U) : rect r a x = if x < r then a else ⊥ := rfl

theorem rect_le (r a : U) (f : Fuz) : rect r a ≤ f ↔ a ≤ ll f r := by
  refine ⟨fun h => le_iInf fun t => le_iInf fun ht => ?_, fun h x => ?_⟩
  · simpa only [rect_eval, ht, ↓reduceIte] using h t
  · change rect r a x ≤ f x
    rw [rect_eval]
    split
    next h' => exact h.trans (iInf₂_le_of_le x h' le_rfl)
    next => exact bot_le

theorem lbound (f : Fuz) (s : U) : f s ≤ ll f s :=
  le_iInf fun _ => le_iInf fun ht => f.anti ht.le

theorem rect_self (f : Fuz) (s : U) : rect s (f s) ≤ f :=
  (rect_le _ _ _).mpr (lbound f s)

theorem rect_lim (f : Fuz) (s : U) : rect s (ll f s) ≤ f := (rect_le _ _ _).mpr le_rfl

theorem rect_mono {s t a b : U} (h : s ≤ t) (k : a ≤ b) : rect s a ≤ rect t b := by
  intro x
  simp only [rect_eval]
  by_cases p : x < s
  · simpa [p, p.trans_le h] using k
  · simp [p]

theorem rect_bot_left (a : U) : rect ⊥ a = ⊥ :=
  fext fun x => by simp [rect_eval, bot_eval]

theorem rect_bot_right (r : U) : rect r ⊥ = ⊥ :=
  fext fun x => by simp [rect_eval, bot_eval]

theorem rect_top : rect ⊤ ⊤ = ⊤ := by
  refine top_unique (fun x => ?_)
  change (⊤ : Fuz) x ≤ rect ⊤ ⊤ x
  rcases eq_or_lt_of_le (le_top : x ≤ ⊤) with rfl | hx
  · simp only [Fuz.last, le_refl]
  · simp [rect_eval, hx]

theorem rect_order (r a s b : U) :
    rect r a ≤ rect s b ↔ r = ⊥ ∨ a = ⊥ ∨ (r ≤ s ∧ a ≤ b) := by
  constructor
  · intro h
    by_cases hr : r = ⊥
    · exact Or.inl hr
    by_cases ha : a = ⊥
    · exact Or.inr (Or.inl ha)
    right; right
    have hs : r ≤ s := by
      by_contra! p
      exact ha (by simpa [rect_eval, p] using h s)
    have pr := bot_lt_iff_ne_bot.mpr hr
    exact ⟨hs, by simpa [rect_eval, pr, pr.trans_le hs] using h ⊥⟩
  · rintro (rfl | rfl | ⟨h, k⟩)
    · rw [rect_bot_left]; exact bot_le
    · rw [rect_bot_right]; exact bot_le
    · exact rect_mono h k

theorem adj_rect (r a : U) : adj (rect r a) = rect a r := by
  apply fext
  intro y
  apply eq_of_forall_ge_iff
  intro x
  rw [adj_gc, rect_eval, rect_eval]
  split_ifs <;> constructor <;> intro <;> order

theorem step_dense (f : Fuz) : f = ⨆ r, rect r (f r) := by
  refine le_antisymm (fun x => ?_) (iSup_le (rect_self f))
  change f x ≤ (⨆ r, rect r (f r)) x
  rw [big_eval, ← f.right x, rr]
  exact iSup_le fun t => iSup_le fun ht => le_iSup_of_le t (by simp [rect_eval, ht])

theorem step_dense' (f : Fuz) : f = ⨆ r, ⨆ (_ : ⊥ < r), rect r (ll f r) := by
  refine le_antisymm ?_ (iSup_le fun r => iSup_le fun _ => rect_lim f r)
  conv_lhs => rw [step_dense f]
  apply iSup_le
  intro r
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ r) with h | h
  · rw [← h, rect_bot_left]
    exact bot_le
  · exact le_iSup₂_of_le r h (rect_mono le_rfl (lbound f r))

theorem point_dense (f : Fuz) (x : U) : f x = ⨆ r, ⨆ (_ : x < r), ll f r := by
  refine le_antisymm ?_ (iSup_le fun _ => iSup_le fun p => iInf₂_le_of_le x p le_rfl)
  rw [← f.right x, rr]
  exact iSup_le fun t => iSup_le fun ht => le_iSup₂_of_le t ht (lbound f t)

def claim_3 : Prop := ∀ f : Fuz,
    (∀ s a, rect s a ≤ f ↔ a ≤ ll f s) ∧
    f = (⨆ r, rect r (f r)) ∧ f = (⨆ r, ⨆ (_ : ⊥ < r), rect r (ll f r)) ∧
    ∀ x, f x = ⨆ r, ⨆ (_ : x < r), ll f r

theorem prove_claim_3 : claim_3 :=
  fun f => ⟨fun s a => rect_le s a f, step_dense f, step_dense' f, point_dense f⟩

structure PreT {X : Type} [PartialOrder X] [OrderTop X] (T : X → X → X) : Prop where
  one : ∀ x, T x ⊤ = x
  comm : ∀ x y, T x y = T y x
  mono : ∀ {x y z w}, x ≤ z → y ≤ w → T x y ≤ T z w

structure Tri {X : Type} [PartialOrder X] [OrderTop X] (T : X → X → X) : Prop
    extends PreT T where
  assoc : ∀ x y z, T (T x y) z = T x (T y z)

theorem PreT.unit {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (h : PreT T) (x : X) : T ⊤ x = x := (h.comm _ _).trans (h.one _)

theorem PreT.fst {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (h : PreT T) (x y : X) : T x y ≤ x := (h.mono le_rfl le_top).trans (h.one _).le

theorem PreT.snd {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (h : PreT T) (x y : X) : T x y ≤ y := (h.comm _ _).le.trans (h.fst _ _)

theorem PreT.zero {X : Type} [PartialOrder X] [BoundedOrder X] {T : X → X → X}
    (h : PreT T) (x : X) : T ⊥ x = ⊥ := bot_unique (h.fst _ _)

theorem PreT.zero' {X : Type} [PartialOrder X] [BoundedOrder X] {T : X → X → X}
    (h : PreT T) (x : X) : T x ⊥ = ⊥ := bot_unique (h.snd _ _)

abbrev Op := U → U → U

noncomputable def starF (T S : Op) (f g : Fuz) : Fuz :=
  ⨆ r, ⨆ a, ⨆ s, ⨆ b, ⨆ (_ : rect r a ≤ f), ⨆ (_ : rect s b ≤ g), rect (T r s) (S a b)

theorem star_le {T S : Op} {f g h : Fuz} :
    starF T S f g ≤ h ↔
    ∀ r a s b, rect r a ≤ f → rect s b ≤ g → rect (T r s) (S a b) ≤ h := by
  simp only [starF, iSup_le_iff]

theorem term_le {T S : Op} {f g : Fuz} {r a s b : U} (hf : rect r a ≤ f)
    (hg : rect s b ≤ g) : rect (T r s) (S a b) ≤ starF T S f g :=
  star_le.mp le_rfl _ _ _ _ hf hg

theorem star_mono (T S : Op) {f g h k : Fuz} (p : f ≤ h) (q : g ≤ k) :
    starF T S f g ≤ starF T S h k :=
  star_le.mpr fun _ _ _ _ h₁ h₂ => term_le (h₁.trans p) (h₂.trans q)

theorem star_comm {T S : Op} (t : Tri T) (s : Tri S) (f g : Fuz) :
    starF T S f g = starF T S g f := by
  have h : ∀ x y, starF T S x y ≤ starF T S y x := by
    intro x y
    apply star_le.mpr
    intro u a v b p q
    rw [t.comm, s.comm]
    exact term_le q p
  exact le_antisymm (h _ _) (h _ _)

theorem star_rect {T S : Op} (t : Tri T) (s : Tri S) (u a v b : U) :
    starF T S (rect u a) (rect v b) = rect (T u v) (S a b) := by
  refine le_antisymm (star_le.mpr ?_) (term_le le_rfl le_rfl)
  intro w c z d p q
  rcases (rect_order _ _ _ _).mp p with rfl | rfl | ⟨wu, ca⟩
  · rw [t.zero, rect_bot_left]; exact bot_le
  · rw [s.zero, rect_bot_right]; exact bot_le
  rcases (rect_order _ _ _ _).mp q with rfl | rfl | ⟨zv, db⟩
  · rw [t.zero', rect_bot_left]; exact bot_le
  · rw [s.zero', rect_bot_right]; exact bot_le
  exact rect_mono (t.mono wu zv) (s.mono ca db)

theorem star_pre {T S : Op} (t : Tri T) (s : Tri S) : PreT (starF T S) := by
  refine ⟨fun f => ?_, star_comm t s, star_mono T S⟩
  refine le_antisymm (star_le.mpr (fun _ _ _ _ h _ =>
    (rect_mono (t.fst _ _) (s.fst _ _)).trans h)) ?_
  conv_lhs => rw [step_dense f]
  apply iSup_le
  intro u
  have h : rect (T u ⊤) (S (f u) ⊤) ≤ starF T S f ⊤ := term_le (rect_self f u) le_top
  rwa [t.one, s.one] at h

def claim_4 : Prop := ∀ T S : Op, Tri T → Tri S →
    (∀ f g, starF T S f g = starF T S g f) ∧
    (∀ f g h k, f ≤ h → g ≤ k → starF T S f g ≤ starF T S h k) ∧
    ∀ f, starF T S f (rect ⊤ ⊤) = f

theorem prove_claim_4 : claim_4 := by
  intro T S t s
  rw [rect_top]
  exact ⟨star_comm t s, fun _ _ _ _ => star_mono T S, (star_pre t s).one⟩

theorem swap_le (f g : Fuz) : adj f ≤ g ↔ f ≤ adj g := by
  rw [← adj_order (adj f) g, adj_inv]

theorem adj_under {u a : U} {f : Fuz} (h : rect u a ≤ f) : rect a u ≤ adj f :=
  (adj_rect u a) ▸ adj_mono h

theorem swap_star (T S : Op) (f g : Fuz) : adj (starF T S f g) = starF S T (adj f) (adj g) := by
  refine le_antisymm ((swap_le _ _).mpr (star_le.mpr ?_)) (star_le.mpr ?_)
  · intro r a v b p q
    exact adj_under (term_le (adj_under p) (adj_under q))
  · intro r a v b p q
    have p' : rect a r ≤ f := by simpa only [adj_inv] using adj_under p
    have q' : rect b v ≤ g := by simpa only [adj_inv] using adj_under q
    exact adj_under (term_le p' q')

def claim_5 : Prop := ∀ T S : Op, Tri T → Tri S →
    (∀ f g, adj (starF T S f g) = starF S T (adj f) (adj g)) ∧
    ∃ e : Fuz ≃o Fuz, (∀ f, e f = adj f) ∧
      ∀ f g, e (starF T S f g) = starF S T (e f) (e g)

theorem prove_claim_5 : claim_5 :=
  fun T S _ _ => ⟨swap_star T S, swapF, fun _ => rfl, swap_star T S⟩

theorem mul_under {T S : Op} {f g : Fuz} (u v : U) :
    rect (T u v) (S (ll f u) (ll g v)) ≤ starF T S f g :=
  term_le (rect_lim f u) (rect_lim g v)

theorem star_lim {T S : Op} (s : Tri S) (f g : Fuz) :
    starF T S f g = ⨆ u, ⨆ v, rect (T u v) (S (ll f u) (ll g v)) := by
  refine le_antisymm (star_le.mpr fun r a v b p q => ?_)
    (iSup_le fun u => iSup_le fun v => mul_under u v)
  exact le_iSup₂_of_le r v (rect_mono le_rfl (s.mono ((rect_le _ _ _).mp p) ((rect_le _ _ _).mp q)))

theorem eval_rect_sup (T P : Op) (x : U) :
    (⨆ u, ⨆ v, rect (T u v) (P u v)) x = ⨆ u, ⨆ v, ⨆ (_ : x < T u v), P u v := by
  simp only [big_eval, rect_eval]
  refine iSup_congr fun u => iSup_congr fun v => ?_
  by_cases h : x < T u v <;> simp [h]

theorem star_eval {T S : Op} (s : Tri S) (f g : Fuz) (x : U) :
    starF T S f g x = ⨆ u, ⨆ v, ⨆ (_ : x < T u v), S (ll f u) (ll g v) := by
  rw [star_lim s]
  exact eval_rect_sup T (fun u v => S (ll f u) (ll g v)) x

theorem val_under {x r a : U} {f : Fuz} (h : rect r a ≤ f) (p : x < r) : a ≤ f x := by
  simpa only [rect_eval, p, ↓reduceIte] using h x

theorem star_gt {T S : Op} (s : Tri S) (f g : Fuz) (x c : U) :
    c < starF T S f g x ↔ ∃ u v, x < T u v ∧ c < S (ll f u) (ll g v) := by
  simp only [star_eval s, lt_iSup_iff, exists_prop]

def claim_6 : Prop := ∀ T S : Op, Tri T → Tri S → ∀ (f g : Fuz) (x : U),
    starF T S f g x = ⨆ u, ⨆ v, ⨆ (_ : x < T u v), S (ll f u) (ll g v)

theorem prove_claim_6 : claim_6 := fun _ _ _ s => star_eval s

def LC (T : Op) : Prop := ∀ x y, ContinuousWithinAt (fun r => T r y) (Iic x) x
def Cont (T : Op) : Prop := Continuous (Function.uncurry T)

theorem Cont.left {T : Op} (h : Cont T) : LC T := by
  intro x y
  exact (h.comp (continuous_id.prodMk (continuous_const (y := y)))).continuousWithinAt

theorem down {T : Op} (t : Tri T) (c : LC T) {x u v : U} (h : x < T u v) :
    ∃ a < u, x < T a v := by
  have up : ⊥ < u := bot_lt_of_lt (h.trans_le (t.fst _ _))
  have := nhdsLT_neBot_of_exists_lt ⟨_, up⟩
  have hy := (continuousWithinAt_Iio_iff_Iic.mpr (c u v)).tendsto.eventually (eventually_gt_nhds h)
  exact (eventually_mem_nhdsWithin.and hy).exists

theorem down_both {T : Op} (t : Tri T) (c : LC T) {x u v : U} (h : x < T u v) :
    ∃ a b, a < u ∧ b < v ∧ x < T a b := by
  obtain ⟨a, au, xa⟩ := down t c h
  rw [t.comm] at xa
  obtain ⟨b, bv, xb⟩ := down t c xa
  exact ⟨a, b, au, bv, by rwa [t.comm]⟩

theorem lc_of_down {T : Op} (t : Tri T)
    (d : ∀ {x u v : U}, x < T u v → ∃ a < u, x < T a v) : LC T := by
  intro u v
  refine tendsto_order.mpr ⟨fun x h => ?_, fun x h => ?_⟩
  · obtain ⟨a, au, xa⟩ := d h
    filter_upwards [Ioc_mem_nhdsLE au] with z hz
    exact xa.trans_le (t.mono hz.1.le le_rfl)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (t.mono hz le_rfl).trans_lt h

theorem lc_sup {T : Op} (t : Tri T) (c : LC T) {ι : Sort*} (p : ι → U) (v : U) :
    T (⨆ i, p i) v = ⨆ i, T (p i) v := by
  refine le_antisymm ?_ (iSup_le fun i => t.mono (le_iSup p i) le_rfl)
  by_contra! h
  obtain ⟨a, ha, xa⟩ := down t c h
  obtain ⟨i, hi⟩ := lt_iSup_iff.mp ha
  exact xa.not_ge (le_iSup_of_le i (t.mono hi.le le_rfl))

noncomputable def tensorF (T S : Op) (f g : Fuz) : Fuz :=
  ⨆ u, ⨆ v, rect (T u v) (S (f u) (g v))

theorem tensor_eval (T S : Op) (f g : Fuz) (x : U) :
    tensorF T S f g x = ⨆ u, ⨆ v, ⨆ (_ : x < T u v), S (f u) (g v) :=
  eval_rect_sup T (fun u v => S (f u) (g v)) x

theorem star_tensor {T S : Op} (t : Tri T) (s : Tri S) (c : LC T) :
    starF T S = tensorF T S := by
  funext f g
  refine le_antisymm ?_ (iSup_le fun u => iSup_le fun v => term_le (rect_self f u) (rect_self g v))
  intro x
  change starF T S f g x ≤ tensorF T S f g x
  rw [star_eval s]
  refine iSup_le fun u => iSup_le fun v => iSup_le fun p => ?_
  obtain ⟨a, b, au, bv, xab⟩ := down_both t c p
  rw [tensor_eval]
  exact le_iSup₂_of_le a b (le_iSup_of_le xab (s.mono
    (iInf₂_le_of_le a au le_rfl) (iInf₂_le_of_le b bv le_rfl)))

def claim_7 : Prop := ∀ T S : Op, Tri T → Tri S → LC T → LC S → starF T S = tensorF T S

theorem prove_claim_7 : claim_7 := fun _ _ t s c _ => star_tensor t s c

def series {X : Type} (T : X → X → X) (x : X) : ℕ → X
  | 0 => x
  | n + 1 => T (series T x n) x

def Arch {X : Type} [PartialOrder X] [BoundedOrder X] (T : X → X → X) : Prop :=
  ∀ x y, (∀ n, y ≤ series T x n) → x = ⊤ ∨ y = ⊥

theorem arch_iff {X : Type} [CompleteLattice X] (T : X → X → X) :
    Arch T ↔ ∀ x, x ≠ ⊤ → (⨅ n, series T x n) = ⊥ := by
  refine ⟨fun h x hx => (h x _ (fun n => iInf_le _ n)).resolve_left hx, ?_⟩
  intro h x y p
  by_cases e : x = ⊤
  · exact Or.inl e
  right
  exact bot_unique ((le_iInf p).trans_eq (h x e))

def claim_8 : Prop := ∀ (X : Type) [CompleteLattice X] [Nontrivial X] (T : X → X → X),
    Tri T → (Arch T ↔ ∀ x, x ≠ ⊤ → (⨅ n, series T x n) = ⊥)

theorem prove_claim_8 : claim_8 := fun _ _ _ T _ => arch_iff T

theorem lim_join (f g : Fuz) (r : U) :
    ll (f ⊔ g : Fuz) r = max (ll f r) (ll g r) := by
  simp only [ll, join_eval]
  refine le_antisymm ?_ (max_le (iInf₂_mono fun _ _ => le_max_left _ _)
    (iInf₂_mono fun _ _ => le_max_right _ _))
  by_contra! h
  obtain ⟨ha, hb⟩ := max_lt_iff.mp h
  obtain ⟨x, hx⟩ := iInf_lt_iff.mp ha
  obtain ⟨y, hy⟩ := iInf_lt_iff.mp hb
  obtain ⟨xr, hx⟩ := iInf_lt_iff.mp hx
  obtain ⟨yr, hy⟩ := iInf_lt_iff.mp hy
  have v := max_lt (lt_of_le_of_lt (f.anti (le_max_left x y)) hx)
    (lt_of_le_of_lt (g.anti (le_max_right x y)) hy)
  exact v.not_ge (iInf₂_le_of_le (max x y) (max_lt xr yr) le_rfl)

theorem prime_step (u a : U) (f g : Fuz) :
    rect u a ≤ f ⊔ g ↔ rect u a ≤ f ∨ rect u a ≤ g := by
  simp only [rect_le, lim_join, le_max_iff]

theorem star_join {T S : Op} (f g h : Fuz) :
    starF T S (f ⊔ g) h = starF T S f h ⊔ starF T S g h := by
  refine le_antisymm (star_le.mpr ?_) (sup_le (star_mono _ _ le_sup_left le_rfl)
    (star_mono _ _ le_sup_right le_rfl))
  intro r a v b p q
  rcases (prime_step _ _ _ _).mp p with hp | hp
  · exact le_sup_of_le_left (term_le hp q)
  · exact le_sup_of_le_right (term_le hp q)

theorem join_star {T S : Op} (t : Tri T) (s : Tri S) (h f g : Fuz) :
    starF T S h (f ⊔ g) = starF T S h f ⊔ starF T S h g := by
  rw [star_comm t s, star_join, star_comm t s f, star_comm t s g]

theorem star_fin {T S : Op} (t : Tri T) (s : Tri S) {ι : Type} (a : Finset ι)
    (p : ι → Fuz) (h : Fuz) : starF T S (a.sup p) h = a.sup (fun i => starF T S (p i) h) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp only [Finset.sup_empty, (star_pre t s).zero]
  | @insert i a _ ih => rw [Finset.sup_insert, star_join, ih, Finset.sup_insert]

def claim_9 : Prop := ∀ T S : Op, Tri T → Tri S →
    (∀ f g h, starF T S (f ⊔ g) h = starF T S f h ⊔ starF T S g h) ∧
    ∀ (ι : Type) (a : Finset ι) (p : ι → Fuz) (h : Fuz),
      starF T S (a.sup p) h = a.sup (fun i => starF T S (p i) h) ∧
      starF T S h (a.sup p) = a.sup (fun i => starF T S h (p i))

theorem prove_claim_9 : claim_9 := by
  intro T S t s
  refine ⟨star_join, fun ι a p h => ⟨star_fin t s a p h, ?_⟩⟩
  rw [star_comm t s, star_fin t s]
  exact Finset.sup_congr rfl fun i _ => star_comm t s (p i) h

def iterT {X : Type} [Top X] (T : X → X → X) (x : X) : ℕ → X
  | 0 => ⊤
  | n+1 => series T x n

theorem iter_succ {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (t : PreT T) (x : X) (n : ℕ) : iterT T x (n+1) = T (iterT T x n) x := by
  cases n with
  | zero => exact (t.unit _).symm
  | succ _ => rfl

theorem iter_anti {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (t : PreT T) (x : X) : Antitone (iterT T x) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [iter_succ t]
  exact t.fst _ _

theorem iter_mono {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (t : PreT T) {x y : X} (h : x ≤ y) (n : ℕ) : iterT T x n ≤ iterT T y n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [iter_succ t, iter_succ t]; exact t.mono ih h

noncomputable def fence (r a : U) : Fuz := rect r ⊤ ⊔ rect ⊤ a

theorem fence_bound {f : Fuz} (h : f ≠ ⊤) :
    ∃ r a : U, ⊥ < r ∧ r < ⊤ ∧ ⊥ < a ∧ a < ⊤ ∧ f r ≤ a ∧ f ≤ fence r a := by
  have hr : ¬ rect ⊤ ⊤ ≤ f := by rw [rect_top]; exact fun e => h (top_unique e)
  rw [rect_le, ll] at hr
  obtain ⟨x, hx⟩ := iInf_lt_iff.mp (lt_of_not_ge hr)
  obtain ⟨xt, hx⟩ := iInf_lt_iff.mp hx
  obtain ⟨r, xr, rt⟩ := exists_between xt
  obtain ⟨a, xa, at'⟩ := exists_between hx
  have ra := (f.anti xr.le).trans xa.le
  refine ⟨r, a, bot_lt_of_lt xr, rt, bot_lt_of_lt xa, at', ra, fun y => ?_⟩
  change f y ≤ fence r a y
  rcases eq_or_lt_of_le (le_top : y ≤ ⊤) with rfl | yt
  · rw [f.last]; exact bot_le
  rw [fence, join_eval, rect_eval, rect_eval, ite_eq_left yt]
  by_cases yr : y < r
  · simp [yr]
  · exact le_max_of_le_right ((f.anti (le_of_not_gt yr)).trans ra)

noncomputable def rowF (T S : Op) (r a : U) (n : ℕ) : Fuz :=
  (Finset.range (n+1)).sup fun j => rect (iterT T r j) (iterT S a (n-j))

theorem row_le {T S : Op} {r a : U} {n : ℕ} {f : Fuz} :
    rowF T S r a n ≤ f ↔
      ∀ j k : ℕ, j + k = n → rect (iterT T r j) (iterT S a k) ≤ f := by
  rw [rowF, Finset.sup_le_iff]
  constructor
  · intro h j k e
    have h' := h (b := j) (Finset.mem_range.mpr (by omega))
    rwa [show n-j=k by omega] at h'
  · intro h j hj
    rw [Finset.mem_range] at hj
    exact h _ _ (by omega)

theorem in_row {T S : Op} {r a : U} {n j k : ℕ} (p : j+k=n) :
    rect (iterT T r j) (iterT S a k) ≤ rowF T S r a n :=
  row_le.mp le_rfl _ _ p

theorem fence_step {T S : Op} (t : Tri T) (s : Tri S) (r a : U) (j k : ℕ) :
    starF T S (rect (iterT T r j) (iterT S a k)) (fence r a) =
      rect (iterT T r (j+1)) (iterT S a k) ⊔ rect (iterT T r j) (iterT S a (k+1)) := by
  rw [fence, join_star t s, star_rect t s, star_rect t s, s.one, t.one,
    iter_succ t.toPreT, iter_succ s.toPreT]

theorem row_power {T S : Op} (t : Tri T) (s : Tri S) (r a : U) (n : ℕ) :
    iterT (starF T S) (fence r a) n = rowF T S r a n := by
  induction n with
  | zero =>
    apply le_antisymm
    · rw [iterT, ← rect_top]; exact in_row (j:=0) (k:=0) rfl
    · exact le_top
  | succ n ih =>
    rw [iter_succ (star_pre t s), ih]
    apply le_antisymm
    · rw [rowF, star_fin t s, Finset.sup_le_iff]
      intro j hj
      rw [Finset.mem_range] at hj
      rw [fence_step t s]
      exact sup_le (in_row (by omega)) (in_row (by omega))
    · refine row_le.mpr fun j k e => ?_
      cases j with
      | zero =>
        have ek : k = n+1 := by omega
        rw [ek]
        have h := star_mono T S (in_row (r:=r) (a:=a) (T:=T) (S:=S) (j:=0) (k:=n)
          (n:=n) (by omega)) (le_refl (fence r a))
        rw [fence_step t s] at h
        exact le_sup_right.trans h
      | succ j =>
        have h := star_mono T S (in_row (r:=r) (a:=a) (T:=T) (S:=S) (j:=j) (k:=k)
          (n:=n) (by omega)) (le_refl (fence r a))
        rw [fence_step t s] at h
        exact le_sup_left.trans h

theorem even_bound {T S : Op} (t : Tri T) (s : Tri S) (r a : U) (n : ℕ) :
    iterT (starF T S) (fence r a) (2*n) ≤ fence (iterT T r n) (iterT S a n) := by
  rw [row_power t s, row_le]
  intro j k e
  by_cases h : n ≤ j
  · exact le_sup_of_le_left (rect_mono (iter_anti t.toPreT _ h) le_top)
  · exact le_sup_of_le_right (rect_mono le_top (iter_anti s.toPreT _ (by omega)))

theorem positive_rect {f : Fuz} (h : f ≠ ⊥) :
    ∃ u v : U, ⊥ < u ∧ ⊥ < v ∧ rect u v ≤ f := by
  by_contra! p
  apply h
  apply bot_unique
  rw [step_dense' f]
  refine iSup_le fun r => iSup_le fun hr => ?_
  by_cases e : ll f r = ⊥
  · rw [e, rect_bot_right]
  exact (p r _ hr (bot_lt_iff_ne_bot.mpr e) (rect_lim f r)).elim

theorem small_power {T : Op} (a : Arch T) {x y : U} (hx : x ≠ ⊤) (hy : ⊥ < y) :
    ∃ n, series T x n < y :=
  iInf_eq_bot.mp ((arch_iff T).mp a x hx) y hy

theorem arch_star {T S : Op} (t : Tri T) (s : Tri S) (a : Arch T) (b : Arch S) :
    Arch (starF T S) := by
  intro f g h
  by_cases hf : f = ⊤
  · exact Or.inl hf
  right
  by_contra hg
  obtain ⟨r, z, _, rt, _, zt, _, fz⟩ := fence_bound hf
  obtain ⟨u, v, hu, hv, gu⟩ := positive_rect hg
  obtain ⟨i, hi⟩ := small_power a rt.ne hu
  obtain ⟨j, hj⟩ := small_power b zt.ne hv
  let n := i+j+1
  have un : iterT T r n < u :=
    (iter_anti t.toPreT r (show i+1 ≤ n by unfold n; omega)).trans_lt hi
  have vn : iterT S z n < v :=
    (iter_anti s.toPreT z (show j+1 ≤ n by unfold n; omega)).trans_lt hj
  have hf' : g ≤ iterT (starF T S) f (2*n) := by
    rw [show 2*n = (2*n-1)+1 by unfold n; omega]
    exact h _
  have q := gu.trans (hf'.trans ((iter_mono (star_pre t s) fz (2*n)).trans (even_bound t s r z n)))
  rcases (prime_step _ _ _ _).mp q with l | l
  · rcases (rect_order _ _ _ _).mp l with e | e | ⟨w, _⟩
    · exact hu.ne' e
    · exact hv.ne' e
    · exact un.not_ge w
  · rcases (rect_order _ _ _ _).mp l with e | e | ⟨_, w⟩
    · exact hu.ne' e
    · exact hv.ne' e
    · exact vn.not_ge w

def AssocF {X : Type} (T : X → X → X) : Prop := ∀ x y z, T (T x y) z = T x (T y z)

def claim_10 : Prop := ∀ T S : Op, Tri T → Tri S → Arch T → Arch S →
    (∀ f : Fuz, f < ⊤ → (⨅ n, series (starF T S) f n) = ⊥) ∧
    (AssocF (starF T S) → Tri (starF T S) ∧ Arch (starF T S))

theorem prove_claim_10 : claim_10 := by
  intro T S t s a b
  have h := arch_star t s a b
  exact ⟨fun f p => (arch_iff _).mp h f p.ne, fun q => ⟨⟨star_pre t s, q⟩, h⟩⟩


def Window (x k : U) (T P : Op) : Set (U × U) :=
  {p | ∃ a b, x < T a b ∧ P a b ≤ k ∧ a < p.1 ∧ b < p.2}

theorem window_open (x k : U) (T P : Op) : IsOpen (Window x k T P) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro p ⟨a,b,h,l,u,v⟩
  refine ⟨{q | a < q.1 ∧ b < q.2}, fun _ q => ⟨a,b,h,l,q⟩, ?_, u, v⟩
  exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

theorem window_mono (x : U) (T P : Op) {i j : U} (h : i ≤ j) :
    Window x i T P ⊆ Window x j T P := by
  rintro p ⟨a,b,p,l,u,v⟩
  exact ⟨a,b,p,l.trans h,u,v⟩

theorem uniform_window {T : Op} (t : Tri T) (c : Cont T) (P : Op)
    {x y z : U} (xy : x < y) (bad : ∀ a b, x < T a b → P a b < z) :
    ∃ k < z, {p : U × U | y ≤ T p.1 p.2} ⊆ Window x k T P := by
  have high : x < T ⊤ ⊤ := by rw [t.one]; exact lt_top_of_lt xy
  have : Nonempty (Iio z) := ⟨⟨_, bad ⊤ ⊤ high⟩⟩
  have kp : IsCompact {p : U × U | y ≤ T p.1 p.2} :=
    (isClosed_le (continuous_const (y := y)) (show Continuous (Function.uncurry T) from c)).isCompact
  let W : Iio z → Set (U × U) := fun k => Window x k.val T P
  have cov : {p : U × U | y ≤ T p.1 p.2} ⊆ ⋃ k, W k := by
    intro p hp
    obtain ⟨a,b,ha,hb,h⟩ := down_both t c.left (xy.trans_le (show y ≤ T p.1 p.2 from hp))
    exact mem_iUnion.mpr ⟨⟨_, bad a b h⟩, a,b,h,le_rfl,ha,hb⟩
  have dir : Directed (· ⊆ ·) W := by
    intro i j
    refine ⟨⟨max i.val j.val, mem_Iio.mpr (max_lt (mem_Iio.mp i.property) (mem_Iio.mp j.property))⟩, ?_, ?_⟩
    · exact window_mono _ _ _ (le_max_left i.val j.val)
    · exact window_mono _ _ _ (le_max_right i.val j.val)
  obtain ⟨k, hk⟩ := kp.elim_directed_cover W (fun i => window_open x i.val T P) cov dir
  exact ⟨k.val, k.property, hk⟩

theorem approx_star {T S : Op} (t : Tri T) (s : Tri S) (c : Cont T)
    (f g : Fuz) {x y : U} (xy : x < y) :
    ∃ a b, x < T a b ∧ starF T S f g y ≤ S (ll f a) (ll g b) := by
  by_contra! bad
  obtain ⟨k, h, hk⟩ := uniform_window t c (fun a b => S (ll f a) (ll g b))
    (z := starF T S f g y) xy bad
  apply h.not_ge
  rw [star_eval s]
  refine iSup_le fun u => iSup_le fun v => iSup_le fun p => ?_
  obtain ⟨a,b,_,l,au,bv⟩ := hk (a := (u,v)) p.le
  exact (s.mono (lanti f au.le) (lanti g bv.le)).trans l

def claim_11 : Prop := ∀ T S : Op, Tri T → Tri S → Cont T →
    ∀ (f g : Fuz) (x y : U), x < y →
      ∃ u v, ⊥ < u ∧ ⊥ < v ∧ x < T u v ∧ starF T S f g y ≤ S (ll f u) (ll g v)

theorem prove_claim_11 : claim_11 := by
  intro T S t s c f g x y xy
  obtain ⟨u,v,h,p⟩ := approx_star t s c f g xy
  exact ⟨u,v,bot_lt_of_lt (h.trans_le (t.fst _ _)),bot_lt_of_lt (h.trans_le (t.snd _ _)),h,p⟩

theorem lower_nested {T S : Op} (t : Tri T) (s : Tri S) (tc : LC T) (d : Cont T ∨ LC S)
    (f g : Fuz) {x r w z b : U} (hx : x < T r w) (hz : z < S (ll (starF T S f g) r) b) :
    ∃ u v, x < T (T u v) w ∧ z < S (S (ll f u) (ll g v)) b := by
  obtain ⟨p, pr, xp⟩ := down t tc hx
  obtain ⟨q, pq, qr⟩ := exists_between pr
  have m : ll (starF T S f g) r ≤ starF T S f g q := iInf₂_le_of_le q qr le_rfl
  rcases d with c | c
  · obtain ⟨u,v,h,e⟩ := approx_star t s c f g pq
    exact ⟨u,v,xp.trans_le (t.mono h.le le_rfl),hz.trans_le (s.mono (m.trans e) le_rfl)⟩
  · obtain ⟨k,ka,zk⟩ := down s c hz
    obtain ⟨u,v,h,e⟩ := (star_gt s f g q k).mp (ka.trans_le m)
    exact ⟨u,v,xp.trans_le (t.mono (pq.trans h).le le_rfl), zk.trans_le (s.mono e.le le_rfl)⟩

theorem flat_gt {T S : Op} (t : Tri T) (s : Tri S) (tc : LC T) (d : Cont T ∨ LC S)
    (f g h : Fuz) (x z : U) :
    z < starF T S (starF T S f g) h x ↔
    ∃ u v w, x < T (T u v) w ∧ z < S (S (ll f u) (ll g v)) (ll h w) := by
  constructor
  · intro e
    obtain ⟨r,w,p,q⟩ := (star_gt s _ _ _ _).mp e
    obtain ⟨u,v,p',q'⟩ := lower_nested t s tc d f g p q
    exact ⟨u,v,w,p',q'⟩
  · rintro ⟨u,v,w,p,q⟩
    exact q.trans_le (val_under (term_le (mul_under u v) (rect_lim h w)) p)

theorem rotate_star {T S : Op} (t : Tri T) (s : Tri S) (tc : LC T) (d : Cont T ∨ LC S)
    (f g h : Fuz) : starF T S (starF T S f g) h ≤ starF T S f (starF T S g h) := by
  intro x
  change starF T S (starF T S f g) h x ≤ starF T S f (starF T S g h) x
  by_contra! e
  obtain ⟨u,v,w,p,q⟩ := (flat_gt t s tc d f g h x _).mp e
  rw [t.assoc] at p
  rw [s.assoc] at q
  exact q.not_ge (val_under (term_le (rect_lim f u) (mul_under v w)) p)

theorem assoc_left {T S : Op} (t : Tri T) (s : Tri S) (tc : LC T) (d : Cont T ∨ LC S) :
    Tri (starF T S) := by
  refine ⟨star_pre t s, fun f g h => le_antisymm (rotate_star t s tc d f g h) ?_⟩
  rw [star_comm t s f, star_comm t s g h, star_comm t s (starF T S f g), star_comm t s f g]
  exact rotate_star t s tc d h g f

theorem assoc_swap {T S : Op} (t : Tri T) (s : Tri S) (h : Tri (starF S T)) :
    Tri (starF T S) := by
  refine ⟨star_pre t s, fun f g k => swapF.injective ?_⟩
  change adj _ = adj _
  simp only [swap_star, h.assoc]

def claim_12 : Prop := ∀ T S : Op, Tri T → Tri S → (Cont T ∨ Cont S) → Tri (starF T S)

theorem prove_claim_12 : claim_12 := by
  intro T S t s c
  rcases c with c | c
  · exact assoc_left t s c.left (Or.inl c)
  · exact assoc_swap t s (assoc_left s t c.left (Or.inl c))

noncomputable def drastic (x y : U) : U :=
  if x = ⊤ then y else if y = ⊤ then x else ⊥

theorem dr_pair (x y : U) : drastic x y = if max x y = ⊤ then min x y else ⊥ := by
  by_cases h : x = ⊤
  · simp [drastic, h]
  by_cases k : y = ⊤
  · simp [drastic, k, h]
  · simp [drastic, h, k, (max_lt (lt_top_iff_ne_top.mpr h) (lt_top_iff_ne_top.mpr k)).ne]

theorem dr_one (x : U) : drastic x ⊤ = x := by
  by_cases h : x = ⊤ <;> simp [drastic, h]

theorem dr_tri : Tri drastic := by
  refine ⟨⟨dr_one, fun x y => ?_, ?_⟩, fun x y z => ?_⟩
  · rw [dr_pair, dr_pair y, max_comm, min_comm]
  · intro x y z w p q
    by_cases a : x = ⊤
    · have b := top_unique (a.ge.trans p)
      simpa [drastic,a,b] using q
    by_cases a' : y = ⊤
    · have b := top_unique (a'.ge.trans q)
      rwa [a',b,dr_one,dr_one]
    · simp [drastic,a,a']
  · by_cases a : x = ⊤
    · simp [drastic, a]
    by_cases b : y = ⊤
    · simp [drastic, b, a]
    by_cases c : z = ⊤ <;> simp [drastic, a, b, c]

noncomputable def edge (f : Fuz) : U := ll f ⊤

theorem low_edge {f : Fuz} (h : f ≠ ⊤) : edge f < ⊤ := by
  by_contra! p
  exact h (top_unique (rect_top.ge.trans ((rect_le _ _ _).mpr p)))

theorem low_swap {f : Fuz} (h : f ≠ ⊤) : adj f ≠ ⊤ := by
  intro e
  exact h (swapF.injective (e.trans swapF.map_top.symm))

theorem below_edge (f : Fuz) : rect (edge (adj f)) ⊤ ≤ f := by
  simpa only [adj_inv, edge] using adj_under (rect_lim (adj f) ⊤)

theorem dr_cross (f g : Fuz) :
    rect (edge (adj f)) (edge g) ≤ starF drastic drastic f g := by
  have w : rect (drastic (edge (adj f)) ⊤) (drastic ⊤ (edge g)) ≤ starF drastic drastic f g :=
    term_le (below_edge f) (rect_lim g ⊤)
  rwa [dr_tri.one, dr_tri.unit] at w

theorem dr_formula {f g : Fuz} (hf : f ≠ ⊤) (hg : g ≠ ⊤) :
    starF drastic drastic f g =
      rect (edge (adj f)) (edge g) ⊔ rect (edge (adj g)) (edge f) := by
  refine le_antisymm (star_le.mpr ?_)
    (sup_le (dr_cross _ _) ((dr_cross g f).trans_eq (star_comm dr_tri dr_tri _ _)))
  intro u a v b p q
  by_cases hu : u = ⊤
  · subst u
    have pa := (rect_le _ _ _).mp p
    have ha := (pa.trans_lt (low_edge hf)).ne
    by_cases hb : b = ⊤
    · subst b
      rw [dr_tri.unit, dr_tri.one]
      exact le_sup_of_le_right (rect_mono ((rect_le _ _ _).mp (adj_under q)) pa)
    · rw [show drastic a b = ⊥ by simp [drastic, ha, hb], rect_bot_right]
      exact bot_le
  by_cases hv : v = ⊤
  · subst v
    have qb := (rect_le _ _ _).mp q
    have hb := (qb.trans_lt (low_edge hg)).ne
    by_cases ha : a = ⊤
    · subst a
      rw [dr_tri.one, dr_tri.unit]
      exact le_sup_of_le_left (rect_mono ((rect_le _ _ _).mp (adj_under p)) qb)
    · rw [show drastic a b = ⊥ by simp [drastic, ha, hb], rect_bot_right]
      exact bot_le
  rw [show drastic u v = ⊥ by simp [drastic, hu, hv], rect_bot_left]
  exact bot_le

theorem dr_bound {f g : Fuz} (hf : f ≠ ⊤) (hg : g ≠ ⊤) :
    starF drastic drastic f g ≤
      rect (max (edge (adj f)) (edge (adj g))) (max (edge f) (edge g)) := by
  rw [dr_formula hf hg]
  exact sup_le (rect_mono (le_max_left _ _) (le_max_right _ _))
    (rect_mono (le_max_right _ _) (le_max_left _ _))

theorem dr_annihilate {u a : U} (hu : u < ⊤) (ha : a < ⊤) {h : Fuz} (hh : h ≠ ⊤) :
    starF drastic drastic (rect u a) h = ⊥ := by
  apply bot_unique
  refine star_le.mpr fun r c v b p q => ?_
  have e : ¬ (v = ⊤ ∧ b = ⊤) := by
    rintro ⟨rfl,rfl⟩
    exact hh (top_unique (rect_top.ge.trans q))
  have w : rect (drastic u v) (drastic a b) = ⊥ := by
    by_cases hv : v = ⊤
    · have hb : b ≠ ⊤ := fun hb => e ⟨hv,hb⟩
      rw [show drastic a b = ⊥ by simp [drastic, ha.ne, hb], rect_bot_right]
    · rw [show drastic u v = ⊥ by simp [drastic, hu.ne, hv], rect_bot_left]
  rw [← w, ← star_rect dr_tri dr_tri u a v b]
  exact term_le p le_rfl

theorem dr_three {f g h : Fuz} (hf : f ≠ ⊤) (hg : g ≠ ⊤) (hh : h ≠ ⊤) :
    starF drastic drastic (starF drastic drastic f g) h = ⊥ := by
  apply bot_unique
  exact (star_mono _ _ (dr_bound hf hg) le_rfl).trans_eq
    (dr_annihilate (max_lt (low_edge (low_swap hf)) (low_edge (low_swap hg)))
      (max_lt (low_edge hf) (low_edge hg)) hh)

def claim_13 : Prop := Tri (starF drastic drastic)

theorem prove_claim_13 : claim_13 := by
  have t := star_pre dr_tri dr_tri
  refine ⟨t, fun f g h => ?_⟩
  by_cases p : f = ⊤
  · rw [p, t.unit, t.unit]
  by_cases q : g = ⊤
  · rw [q, t.one, t.unit]
  by_cases l : h = ⊤
  · rw [l, t.one, t.one]
  rw [dr_three p q l, t.comm f, dr_three q l p]

def claim_14 : Prop := ∀ f : U → U,
    (Antitone f ∧ f ⊤ = ⊥ ∧ ∀ x, ContinuousWithinAt f (Ici x) x) ↔
      ∀ A : Set U, f (sInf A) = sSup (f '' A)

theorem prove_claim_14 : claim_14 := by
  intro f
  rw [← cond_iff]
  simp only [ICond, sSup_image]

def claim_15 : Prop := (∀ f : Raw, ICond (rr f.val)) ∧
    (∀ f g : Raw, (f ≈ g) ↔ rr f.val = rr g.val) ∧
    (∀ f : Fuz, rr (represent f).val = f.val) ∧
    (∀ f : U → U, ll f ⊥ = ⊤ ∧ rr f ⊤ = ⊥)

theorem prove_claim_15 : claim_15 := by
  refine ⟨fun f => rcond f.val, fun f g => ⟨fun h => congrArg Prod.snd h, fun h => ?_⟩,
    represented, fun _ => by simp [ll, rr]⟩
  exact Prod.ext (by
    change ll f.val = ll g.val
    rw [← recover_left f.property.1, ← recover_left g.property.1, h]) h

def claim_16 : Prop := (∀ (f : Fuz) (y : U), {x | f x ≤ y}.Nonempty) ∧
    (∀ (f : Fuz) y, f (adj f y) ≤ y) ∧
    ∀ A : Set Fuz, adj (sSup A) = sSup (adj '' A) ∧ adj (sInf A) = sInf (adj '' A)

theorem prove_claim_16 : claim_16 :=
  ⟨fun f _ => ⟨⊤, by simp [f.last]⟩, fun f y => (adj_gc f y _).mp le_rfl,
    fun A => by rw [sSup_image, sInf_image]; exact ⟨swapF.map_sSup A, swapF.map_sInf A⟩⟩

def claim_17 : Prop := rect ⊤ ⊤ = ⊤ ∧ rect ⊥ ⊥ = ⊥ ∧
    (∀ (A : Set Fuz) x, (sSup A) x = ⨆ f ∈ A, f x) ∧
    (∀ (ι : Type) (p : ι → Fuz) x, (⨆ i, p i) x = ⨆ i, p i x) ∧
    ∀ (f g : Fuz), f ≤ g ↔ ∀ x, f x ≤ g x

theorem prove_claim_17 : claim_17 :=
  ⟨rect_top, rect_bot_left _, sup_eval, fun _ => big_eval, fun _ _ => Iff.rfl⟩

def KeepsSup {X Y : Type} [CompleteLattice X] [CompleteLattice Y] (p : X → Y) : Prop :=
  ∀ (ι : Type) (f : ι → X), p (⨆ i, f i) = ⨆ i, p (f i)

def Bimor {X Y Z : Type} [CompleteLattice X] [CompleteLattice Y] [CompleteLattice Z]
    (p : X → Y → Z) : Prop :=
  (∀ y, KeepsSup (fun x => p x y)) ∧ (∀ x, KeepsSup (p x))

theorem rect_bimor : Bimor rect := by
  constructor
  · intro a ι p
    apply fext
    intro x
    simp only [big_eval, rect_eval]
    by_cases e : x < ⨆ i, p i
    · rw [ite_eq_left e]
      obtain ⟨i,hi⟩ := lt_iSup_iff.mp e
      refine le_antisymm (le_iSup_of_le i (by simp [hi])) ?_
      exact iSup_le fun j => by split <;> simp
    · rw [ite_eq_right e]
      exact (bot_unique (iSup_le fun i => (ite_eq_right (show ¬ x < p i from
        fun h => e (h.trans_le (le_iSup p i)))).le)).symm
  · intro r ι p
    apply fext
    intro x
    by_cases h : x < r <;> simp [big_eval, rect_eval, h]

theorem rect_above (f : Fuz) (r : U) : f ≤ rect r ⊤ ↔ adj f ⊥ ≤ r := by
  rw [adj_gc]
  constructor
  · intro h
    simpa only [rect_eval, lt_self_iff_false, ↓reduceIte] using h r
  · intro h x
    change f x ≤ rect r ⊤ x
    by_cases hx : x < r
    · simp [rect_eval, hx]
    · rw [rect_eval, ite_eq_right hx]
      exact (f.anti (le_of_not_gt hx)).trans h

def claim_18 : Prop := Function.Injective (fun r : U => rect r ⊤) ∧
    (∀ r s : U, rect r ⊤ ≤ rect s ⊤ ↔ r ≤ s) ∧
    ∀ (ι : Type) (p : ι → U),
      rect (⨆ i, p i) ⊤ = (⨆ i, rect (p i) ⊤) ∧ rect (⨅ i, p i) ⊤ = (⨅ i, rect (p i) ⊤)

theorem prove_claim_18 : claim_18 := by
  have ord : ∀ r s : U, rect r ⊤ ≤ rect s ⊤ ↔ r ≤ s := by
    intro r s
    rw [rect_order]
    exact ⟨fun h => h.elim (fun p => p.le.trans bot_le) fun p =>
      p.elim (fun p => (top_ne_bot p).elim) And.left, fun h => Or.inr (Or.inr ⟨h, le_rfl⟩)⟩
  refine ⟨fun r s h => le_antisymm ((ord _ _).mp h.le) ((ord _ _).mp h.ge), ord,
    fun ι p => ⟨rect_bimor.1 _ ι p, eq_of_forall_le_iff fun f => ?_⟩⟩
  simp only [rect_above, le_iInf_iff]

theorem KeepsSup.zero {X Y : Type} [CompleteLattice X] [CompleteLattice Y] {p : X → Y}
    (h : KeepsSup p) : p ⊥ = ⊥ := by
  simpa using h Empty (fun _ => ⊥)

theorem KeepsSup.mono {X Y : Type} [CompleteLattice X] [CompleteLattice Y] {p : X → Y}
    (h : KeepsSup p) : Monotone p := by
  intro x y xy
  let q : Bool → X := fun b => if b then x else y
  have e : (⨆ i, q i) = y := by
    refine le_antisymm (iSup_le fun i => ?_) (le_iSup q false)
    cases i
    · exact le_rfl
    · exact xy
  have k := h Bool q
  rw [e] at k
  exact (le_iSup (fun i => p (q i)) true).trans_eq k.symm

theorem KeepsSup.chain {X Y Z : Type} [CompleteLattice X] [CompleteLattice Y] [CompleteLattice Z]
    {f : X → Y} {g : Y → Z} (hg : KeepsSup g) (hf : KeepsSup f) : KeepsSup (g ∘ f) := by
  intro ι p
  simp only [Function.comp_apply, hf ι p, hg ι]

noncomputable def extendF {L : Type} [CompleteLattice L] (p : U → U → L) (f : Fuz) : L :=
  ⨆ r, p r (f r)

theorem sup_below (r : U) : (⨆ x : Iio r, x.val) = r := by
  refine le_antisymm (iSup_le fun x => (mem_Iio.mp x.property).le) ?_
  by_contra! h
  obtain ⟨a,ha,ar⟩ := exists_between h
  exact ha.not_ge (le_iSup (fun x : Iio r => x.val) ⟨a, ar⟩)

theorem extend_sup {L : Type} [CompleteLattice L] {p : U → U → L}
    (h : Bimor p) : KeepsSup (extendF p) := by
  intro ι q
  simp only [extendF, big_eval, h.2 _ ι]
  exact iSup_comm

theorem extend_step {L : Type} [CompleteLattice L] {p : U → U → L}
    (h : Bimor p) (s a : U) : extendF p (rect s a) = p s a := by
  have e : p s a = ⨆ r : Iio s, p r.val a := by
    have k := h.1 a (Iio s) (fun x => x.val)
    rwa [sup_below] at k
  apply le_antisymm
  · apply iSup_le
    intro r
    by_cases q : r < s
    · rw [rect_eval, ite_eq_left q]
      exact (h.1 a).mono q.le
    · rw [rect_eval, ite_eq_right q, (h.2 r).zero]
      exact bot_le
  · rw [e]
    exact iSup_le fun r => le_iSup_of_le r.val (by rw [rect_eval, ite_eq_left (mem_Iio.mp r.property)])

def Universal {X : Type} [CompleteLattice X] (b : U → U → X) : Prop :=
  Bimor b ∧ ∀ (L : Type) [CompleteLattice L] (p : U → U → L), Bimor p →
    ∃! F : X → L, KeepsSup F ∧ ∀ r a, F (b r a) = p r a

theorem universal_rect : Universal rect := by
  refine ⟨rect_bimor, fun L _ p h => ⟨extendF p, ⟨extend_sup h, extend_step h⟩, ?_⟩⟩
  rintro f ⟨hf, he⟩
  funext g
  calc
    f g = f (⨆ r, rect r (g r)) := congrArg f (step_dense g)
    _ = ⨆ r, f (rect r (g r)) := hf _ _
    _ = extendF p g := iSup_congr fun r => he r _

def claim_19 : Prop := Universal rect ∧
    ∀ (L : Type) [CompleteLattice L] (p : U → U → L), Bimor p →
      KeepsSup (extendF p) ∧ ∀ r a, extendF p (rect r a) = p r a

theorem prove_claim_19 : claim_19 :=
  ⟨universal_rect, fun _ _ _ h => ⟨extend_sup h, extend_step h⟩⟩

theorem univ_fix {X : Type} [CompleteLattice X] {b : U → U → X}
    (h : Universal b) {f : X → X} (m : KeepsSup f) (e : ∀ r a, f (b r a) = b r a) :
    ∀ x, f x = x := by
  have p : f = id := (h.2 X b h.1).unique ⟨m, e⟩ ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  intro x
  rw [p]; rfl

def claim_20 : Prop := ∀ (X : Type) [CompleteLattice X] (b : U → U → X), Universal b →
    ∃! e : X ≃o Fuz, ∀ r a, e (b r a) = rect r a

theorem prove_claim_20 : claim_20 := by
  intro X _ b hb
  obtain ⟨f, ⟨mf,hf⟩, un⟩ := hb.2 Fuz rect rect_bimor
  let g := extendF b
  have mg : KeepsSup g := extend_sup hb.1
  have gl : Function.LeftInverse g f := univ_fix hb (mg.chain mf)
    (fun r a => by rw [hf]; exact extend_step hb.1 _ _)
  have gr : Function.RightInverse g f := univ_fix universal_rect (mf.chain mg)
    (fun r a => by rw [show g (rect r a) = b r a from extend_step hb.1 _ _, hf])
  let e : X ≃o Fuz := ⟨⟨f, g, gl, gr⟩, by
    intro x y
    refine ⟨fun h => ?_, fun h => mf.mono h⟩
    exact (gl x).ge.trans ((mg.mono h).trans_eq (gl y))⟩
  exact ⟨e, hf, fun e' he => OrderIso.ext (un e' ⟨fun _ p => e'.map_iSup p, he⟩)⟩

def claim_21 : Prop := (∀ r a : U, rect r ⊥ = ⊥ ∧ rect ⊥ a = ⊥) ∧
    ¬ Function.Injective (Function.uncurry rect)

theorem prove_claim_21 : claim_21 := by
  refine ⟨fun r a => ⟨rect_bot_right r, rect_bot_left a⟩, fun h => ?_⟩
  have e : ((⊤,⊥) : U × U) = (⊥,⊥) := h ((rect_bot_right ⊤).trans (rect_bot_right ⊥).symm)
  exact top_ne_bot (congrArg Prod.fst e)

noncomputable def convU (T : Op) (f g : U → U) (x : U) : U :=
  ⨆ u, ⨆ v, ⨆ (_ : T u v = x), min (f u) (g v)

def MeetRel (f g : U → U) : Prop := convU min f g = f
def JoinRel (f g : U → U) : Prop := convU max f g = g

theorem conv_meet (f g : Fuz) (x : U) : convU min f g x = min (f x) (g x) := by
  refine le_antisymm (iSup_le fun u => iSup_le fun v => iSup_le fun p => ?_)
    (le_iSup₂_of_le x x (le_iSup_of_le (min_self x) le_rfl))
  subst x
  exact min_le_min (f.anti (min_le_left _ _)) (g.anti (min_le_right _ _))

theorem conv_join (f g : Fuz) (x : U) :
    convU max f g x = max (min (f x) (g ⊥)) (min (f ⊥) (g x)) := by
  refine le_antisymm (iSup_le fun u => iSup_le fun v => iSup_le fun p => ?_) ?_
  · subst x
    rcases le_total u v with h | h
    · rw [max_eq_right h]
      exact le_max_of_le_right (min_le_min (f.anti bot_le) le_rfl)
    · rw [max_eq_left h]
      exact le_max_of_le_left (min_le_min le_rfl (g.anti bot_le))
  · exact max_le (le_iSup₂_of_le x ⊥ (le_iSup_of_le (max_eq_left bot_le) le_rfl))
      (le_iSup₂_of_le ⊥ x (le_iSup_of_le (max_eq_right bot_le) le_rfl))

def claim_22 : Prop := Function.Injective (fun f : Fuz => f.val) ∧
    (∀ f g : Fuz, f ≤ g ↔ f.val ≤ g.val) ∧
    ∀ f g : Fuz, f ≤ g ↔ MeetRel f g

theorem prove_claim_22 : claim_22 := by
  refine ⟨Subtype.val_injective, fun _ _ => Iff.rfl, fun f g => ⟨fun h => ?_, fun h x => ?_⟩⟩
  · exact funext fun x => (conv_meet f g x).trans (min_eq_left (h x))
  · exact min_eq_left_iff.mp ((conv_meet f g x).symm.trans (congrFun h x))

def claim_23 : Prop := ∀ f g : Fuz, f ≤ g ↔ JoinRel f g

theorem refute_claim_23 : ¬ claim_23 := by
  intro h
  have e := (h ⊥ (rect ⊤ ⊤)).mp bot_le
  have k := congrFun e ⊥
  rw [conv_join, bot_eval, rect_eval] at k
  simp at k


theorem min_tri : Tri (min : Op) := by
  refine ⟨⟨fun x => min_eq_left le_top, min_comm, min_le_min⟩, min_assoc⟩

theorem min_cont : Cont (min : Op) := continuous_fst.min continuous_snd

noncomputable def prodU : Op := fun x y => x * y

theorem prod_tri : Tri prodU := by
  refine ⟨⟨mul_one, mul_comm, ?_⟩, mul_assoc⟩
  intro x y u v h k
  exact mul_le_mul (show x.val ≤ u.val from h) (show y.val ≤ v.val from k)
    y.property.1 u.property.1

theorem prod_cont : Cont prodU := by
  change Continuous (fun p : U × U => p.1 * p.2)
  exact continuous_fst.mul continuous_snd

noncomputable def luka : Op := fun x y => ⟨max 0 (x.val + y.val - 1), le_max_left _ _,
  max_le zero_le_one (by linarith [x.property.2, y.property.2])⟩

theorem luka_val (x y : U) : (luka x y).val = max 0 (x.val + y.val - 1) := rfl

theorem luka_tri : Tri luka := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    apply Subtype.ext
    change max 0 (x.val + 1 - 1) = x.val
    rw [add_sub_cancel_right, max_eq_right x.property.1]
  · intro x y
    apply Subtype.ext
    rw [luka_val, luka_val, add_comm]
  · intro x y u v h k
    change (luka x y).val ≤ (luka u v).val
    rw [luka_val, luka_val]
    exact max_le_max le_rfl (sub_le_sub_right (add_le_add
      (show x.val ≤ u.val from h) (show y.val ≤ v.val from k)) _)
  intro x y z
  apply Subtype.ext
  simp only [luka_val, max_def]
  split_ifs <;> linarith [x.property.2, z.property.2]

theorem luka_cont : Cont luka := by
  unfold Cont Function.uncurry luka
  exact Continuous.subtype_mk (by fun_prop) _

noncomputable def halfU : U := ⟨1/2, by norm_num, by norm_num⟩
noncomputable def loU : U := ⟨1/10, by norm_num, by norm_num⟩
noncomputable def hiU : U := ⟨9/10, by norm_num, by norm_num⟩

theorem half_lt : halfU < ⊤ := show (1:ℝ)/2 < 1 by norm_num
theorem half_pos : ⊥ < halfU := show (0:ℝ) < 1/2 by norm_num
theorem lo_pos : ⊥ < loU := show (0:ℝ) < 1/10 by norm_num
theorem lo_hi : loU < hiU := show (1:ℝ)/10 < 9/10 by norm_num
theorem hi_lt : hiU < ⊤ := show (9:ℝ)/10 < 1 by norm_num

theorem dr_no_lc : ¬ LC drastic := by
  intro c
  obtain ⟨a,ha,p⟩ := down dr_tri c (show ⊥ < drastic ⊤ halfU by rw [dr_tri.unit]; exact half_pos)
  simp [drastic, ha.ne, half_lt.ne] at p

noncomputable def negU (x : U) : U :=
  ⟨1 - x.val, sub_nonneg.mpr x.property.2, sub_le_self _ x.property.1⟩

noncomputable def nilmin (x y : U) : U :=
  if 1 < x.val + y.val then min x y else ⊥

theorem nm_hi {x y : U} (h : 1 < x.val + y.val) : nilmin x y = min x y := ite_eq_left h
theorem nm_lo {x y : U} (h : x.val + y.val ≤ 1) : nilmin x y = ⊥ := ite_eq_right (not_lt.mpr h)

theorem nm_comm (x y : U) : nilmin x y = nilmin y x := by
  simp only [nilmin, add_comm x.val, min_comm x]

theorem nm_three (x y z : U) :
    nilmin (nilmin x y) z = if 1 < x.val+y.val ∧ 1 < x.val+z.val ∧ 1 < y.val+z.val
      then min (min x y) z else ⊥ := by
  by_cases h : 1 < x.val+y.val
  · rw [nm_hi h]
    rcases le_total x y with q | q
    · rw [min_eq_left q]
      have k : 1 < x.val+z.val → 1 < y.val+z.val :=
        fun v => v.trans_le (add_le_add_left (show x.val ≤ y.val from q) _)
      by_cases l : 1 < x.val + z.val
      · simp [nilmin, h, l, k l]
      · simp [nilmin, h, l]
    · rw [min_eq_right q]
      have k : 1 < y.val+z.val → 1 < x.val+z.val :=
        fun v => v.trans_le (add_le_add_left (show y.val ≤ x.val from q) _)
      by_cases l : 1 < y.val + z.val
      · simp [nilmin, h, l, k l]
      · simp [nilmin, h, l]
  · rw [nm_lo (le_of_not_gt h), nm_lo (show (0:ℝ) + z.val ≤ 1 by simpa using z.property.2)]
    simp [h]

theorem nm_tri : Tri nilmin := by
  refine ⟨⟨?_, nm_comm, ?_⟩, ?_⟩
  · intro x
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ x) with p | p
    · rw [← p]; exact nm_lo (by change (0:ℝ)+1 ≤ 1; norm_num)
    · have xp : 0 < x.val := p
      rw [nm_hi (show 1 < x.val + (⊤ : U).val by change 1 < x.val + 1; linarith), min_eq_left le_top]
  · intro x y z w h k
    by_cases p : 1 < x.val+y.val
    · have q := p.trans_le (add_le_add (show x.val ≤ z.val from h) (show y.val ≤ w.val from k))
      rw [nm_hi p, nm_hi q]; exact min_le_min h k
    · rw [nm_lo (le_of_not_gt p)]; exact bot_le
  · intro x y z
    rw [nm_comm x (nilmin y z), nm_three, nm_three, min_assoc, min_comm x (min y z),
      add_comm y.val x.val, add_comm z.val x.val]
    exact if_congr (by tauto) rfl rfl

theorem nm_lc : LC nilmin := by
  apply lc_of_down nm_tri
  intro x u v h
  by_cases k : 1 < u.val + v.val
  · have n : negU v < u := show 1 - v.val < u.val by linarith
    rw [nm_hi k, lt_min_iff] at h
    obtain ⟨a, p, au⟩ := exists_between (max_lt h.1 n)
    obtain ⟨xa,na⟩ := max_lt_iff.mp p
    have k' : 1-v.val < a.val := na
    exact ⟨a,au,by rw [nm_hi (show 1 < a.val+v.val by linarith)]; exact lt_min xa h.2⟩
  · rw [nm_lo (le_of_not_gt k)] at h
    exact (not_lt_bot h).elim

theorem nm_no_cont : ¬ Cont nilmin := by
  intro c
  have ct : Continuous (fun x => nilmin x halfU) := c.comp (continuous_id.prodMk continuous_const)
  have := nhdsGT_neBot_of_exists_gt ⟨_,half_lt⟩
  have h : halfU ≤ nilmin halfU halfU := by
    apply ge_of_tendsto (ct.continuousWithinAt (x := halfU) (s := Ioi halfU))
    filter_upwards [self_mem_nhdsWithin] with x p
    have hx : (1:ℝ)/2 < x.val := p
    rw [nm_hi (show 1 < x.val + halfU.val by change 1 < x.val + 1/2; linarith)]
    exact le_min (mem_Ioi.mp p).le le_rfl
  rw [nm_lo (show halfU.val + halfU.val ≤ 1 by norm_num [halfU])] at h
  exact half_pos.not_ge h

def claim_24 : Prop := Tri (min : Op) ∧ Cont (min : Op) ∧ Tri prodU ∧ Cont prodU ∧
    Tri luka ∧ Cont luka

theorem prove_claim_24 : claim_24 := ⟨min_tri, min_cont, prod_tri, prod_cont, luka_tri, luka_cont⟩

def claim_25 : Prop := Tri drastic ∧ (∀ x y, drastic x y = if max x y = ⊤ then min x y else ⊥) ∧
    ¬ LC drastic ∧ ¬ Cont drastic ∧ Tri nilmin ∧ LC nilmin ∧ ¬ Cont nilmin

theorem prove_claim_25 : claim_25 :=
  ⟨dr_tri, dr_pair, dr_no_lc, fun h => dr_no_lc h.left, nm_tri, nm_lc, nm_no_cont⟩

def ElemStep (f : Fuz) : Prop := ∃ r a, f = rect r a

def claim_26 : Prop := (∀ r a, rect r a = ⊥ ↔ r = ⊥ ∨ a = ⊥) ∧
    (∀ r a u b, rect r a ≠ ⊥ → (rect r a ≤ rect u b ↔ r ≤ u ∧ a ≤ b)) ∧
    ∀ r a u b, rect r a ≠ ⊥ → rect r a = rect u b → r = u ∧ a = b

theorem prove_claim_26 : claim_26 := by
  have z : ∀ r a, rect r a = ⊥ ↔ r = ⊥ ∨ a = ⊥ := by
    intro r a
    rw [eq_bot_iff, ← rect_bot_left (⊥ : U), rect_order]
    simp only [le_bot_iff]
    tauto
  have m : ∀ r a u b, rect r a ≠ ⊥ → (rect r a ≤ rect u b ↔ r ≤ u ∧ a ≤ b) := by
    intro r a u b h
    rw [ne_eq, z, not_or] at h
    simp [rect_order, h.1, h.2]
  refine ⟨z, m, fun r a u b h p => ?_⟩
  have q := (m _ _ _ _ h).mp p.le
  have w := (m _ _ _ _ (p ▸ h : rect u b ≠ ⊥)).mp p.ge
  exact ⟨le_antisymm q.1 w.1, le_antisymm q.2 w.2⟩

def claim_27 : Prop := ∀ T S : Op, Tri T → Tri S →
    (∀ x, T ⊥ x = ⊥ ∧ S ⊥ x = ⊥) ∧
    (∀ r a u b, starF T S (rect r a) (rect u b) = rect (T r u) (S a b)) ∧
    (∀ f g, ElemStep f → ElemStep g → ElemStep (starF T S f g)) ∧
    (∀ f g h, ElemStep f → ElemStep g → ElemStep h →
      starF T S (starF T S f g) h = starF T S f (starF T S g h)) ∧
    PreT (starF T S)

theorem prove_claim_27 : claim_27 := by
  intro T S t s
  refine ⟨fun x => ⟨t.zero x,s.zero x⟩, star_rect t s, ?_, ?_, star_pre t s⟩
  · rintro _ _ ⟨r,a,rfl⟩ ⟨u,b,rfl⟩
    exact ⟨_, _, star_rect t s _ _ _ _⟩
  · rintro _ _ _ ⟨r,a,rfl⟩ ⟨u,b,rfl⟩ ⟨v,c,rfl⟩
    simp only [star_rect t s, t.assoc, s.assoc]

def claim_28 : Prop := (∀ r a, adj (rect r a) = rect a r) ∧
    (∀ f : Fuz, ∀ r a, rect r a ≤ f ↔ rect a r ≤ adj f) ∧
    ∀ T S : Op, Tri T → Tri S → ∀ (f g : Fuz),
      starF T S f g = ⨆ u, ⨆ v, rect (T u v) (S (ll f u) (ll g v))

theorem prove_claim_28 : claim_28 := by
  refine ⟨adj_rect, fun f r a => ?_, fun _ _ _ s => star_lim s⟩
  rw [← adj_rect, swap_le]

theorem star_big {T S : Op} (t : Tri T) (s : Tri S) (c : LC T) (d : LC S)
    {ι : Type} (p : ι → Fuz) (h : Fuz) :
    starF T S (⨆ i, p i) h = ⨆ i, starF T S (p i) h := by
  refine le_antisymm ?_ (iSup_le fun i => star_mono _ _ (le_iSup p i) le_rfl)
  intro x
  change starF T S (⨆ i, p i) h x ≤ (⨆ i, starF T S (p i) h) x
  simp only [star_tensor t s c, big_eval, tensor_eval, lc_sup s d]
  exact iSup_le fun u => iSup_le fun v => iSup_le fun w => iSup_le fun i =>
    le_iSup_of_le i (le_iSup₂_of_le u v (le_iSup_of_le w le_rfl))

def claim_29 : Prop := ∀ T : Op, Tri T → LC T → Bimor T

theorem prove_claim_29 : claim_29 := by
  intro T t h
  refine ⟨fun y _ p => lc_sup t h p y, fun x ι p => ?_⟩
  rw [t.comm, lc_sup t h]
  exact iSup_congr fun i => t.comm _ _

def claim_30 : Prop := ∀ T S : Op, Tri T → Tri S → LC T → LC S →
    Tri (starF T S) ∧ Bimor (starF T S) ∧ Tri (tensorF T S) ∧ Bimor (tensorF T S)

theorem prove_claim_30 : claim_30 := by
  intro T S t s c d
  have tri := assoc_left t s c (Or.inr d)
  have b : Bimor (starF T S) := by
    refine ⟨fun y _ p => star_big t s c d p y, fun x ι p => ?_⟩
    rw [tri.comm, star_big t s c d]
    exact iSup_congr fun i => tri.comm _ _
  rw [← star_tensor t s c]
  exact ⟨tri,b,tri,b⟩

def OrdinaryArch (T : Op) : Prop :=
  ∀ x y, ⊥ < x → x < ⊤ → ⊥ < y → y < ⊤ → ∃ n, series T x n < y

def claim_31 : Prop := ∀ T : Op, Tri T →
    (OrdinaryArch T ↔ Arch T) ∧
    (OrdinaryArch T ↔ ∀ x, ⊥ < x → x < ⊤ → (⨅ n, series T x n) = ⊥) ∧
    (OrdinaryArch T → ∀ x, x < ⊤ → Tendsto (iterT T x) atTop (𝓝 ⊥))

theorem prove_claim_31 : claim_31 := by
  intro T t
  have out : OrdinaryArch T → Arch T := by
    intro h x y q
    by_cases e : x = ⊤
    · exact Or.inl e
    right
    by_contra p
    have yx : y ≤ x := q 0
    have yp := bot_lt_iff_ne_bot.mpr p
    have xp := lt_top_iff_ne_top.mpr e
    obtain ⟨n, hn⟩ := h x y (yp.trans_le yx) xp yp (yx.trans_lt xp)
    exact hn.not_ge (q n)
  have inp : Arch T → OrdinaryArch T :=
    fun a _ _ _ hx hy _ => small_power a hx.ne hy
  refine ⟨⟨out,inp⟩, ⟨fun h x _ hx => (arch_iff T).mp (out h) x hx.ne,
    fun h x y p q r _ => iInf_eq_bot.mp (h x p q) y r⟩, fun h x p => ?_⟩
  have z : (⨅ n, iterT T x n) = ⊥ := by
    refine iInf_eq_bot.mpr fun y hy => ?_
    obtain ⟨n,hn⟩ := small_power (out h) p.ne hy
    exact ⟨n+1,hn⟩
  exact z ▸ tendsto_atTop_iInf (iter_anti t.toPreT x)

def claim_32 : Prop := ∀ (f g : Fuz) (r a : U),
    ll (f ⊔ g : Fuz) r = max (ll f r) (ll g r) ∧
    (rect r a ≤ f ⊔ g ↔ rect r a ≤ f ∨ rect r a ≤ g)

theorem prove_claim_32 : claim_32 :=
  fun f g r a => ⟨lim_join f g r, prime_step r a f g⟩

def claim_33 : Prop := ∀ f : Fuz, f < ⊤ →
    (∃ r a : U, ⊥ < r ∧ r < ⊤ ∧ ⊥ < a ∧ a < ⊤ ∧ f r ≤ a ∧ f ≤ fence r a)

theorem prove_claim_33 : claim_33 := fun _ h => fence_bound h.ne

def claim_34 : Prop := ∀ T S : Op, Tri T → Tri S → ∀ r a : U, ∀ n : ℕ,
    iterT (starF T S) (fence r a) n =
      (Finset.range (n+1)).sup fun j => rect (iterT T r j) (iterT S a (n-j))

theorem prove_claim_34 : claim_34 := fun _ _ t s => row_power t s

def claim_35 : Prop := ∀ T S : Op, Tri T → Tri S → ∀ (r a : U) (f : Fuz),
    f ≤ fence r a → ∀ n : ℕ, iterT (starF T S) f (2*n) ≤ iterT (starF T S) (fence r a) (2*n) ∧
    iterT (starF T S) (fence r a) (2*n) ≤ fence (iterT T r n) (iterT S a n)

theorem prove_claim_35 : claim_35 :=
  fun _ _ t s r a _ h n => ⟨iter_mono (star_pre t s) h _, even_bound t s r a n⟩

theorem product_power (x : U) (n : ℕ) : iterT prodU x n = x ^ n := by
  induction n with
  | zero => rw [iterT, pow_zero]; rfl
  | succ n ih => rw [iter_succ prod_tri.toPreT, ih, pow_succ]; rfl

theorem prod_arch : Arch prodU := by
  intro x y h
  by_cases p : x = ⊤
  · exact Or.inl p
  right
  by_contra e
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < y.val from bot_lt_iff_ne_bot.mpr e)
    (show x.val < 1 from lt_top_iff_ne_top.mpr p)
  have yn : y ≤ iterT prodU x n := by
    cases n with
    | zero => exact le_top
    | succ n => exact h n
  rw [product_power] at yn
  apply hn.not_ge
  rw [← Icc.coe_pow]
  exact yn

theorem rect_prod_pow (n : ℕ) :
    iterT (starF prodU prodU) (rect halfU ⊤) n = rect (halfU ^ n) ⊤ := by
  induction n with
  | zero =>
    rw [pow_zero, iterT]
    exact rect_top.symm
  | succ n ih =>
    rw [iter_succ (star_pre prod_tri prod_tri), ih, star_rect prod_tri prod_tri, prod_tri.one, pow_succ]
    rfl

theorem half_pow_lt (n : ℕ) : halfU ^ (n+1) < halfU ^ n := by
  change (halfU ^ (n+1)).val < (halfU ^ n).val
  rw [Icc.coe_pow, Icc.coe_pow, pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos (show 0 < halfU.val from half_pos) n)
    (show halfU.val < 1 from half_lt)

theorem half_pow_le (n : ℕ) : halfU ^ (n+1) ≤ halfU :=
  (product_power _ _).ge.trans (iter_anti prod_tri.toPreT halfU (show 1 ≤ n+1 by omega))

def claim_36 : Prop := Tri (starF prodU prodU) ∧ Arch prodU ∧
    (∀ n, series (starF prodU prodU) (rect halfU ⊤) n = rect (halfU ^ (n+1)) ⊤) ∧
    ∀ n, series (starF prodU prodU) (rect halfU ⊤) n (halfU ^ (n+2)) = ⊤ ∧
      rect halfU halfU (halfU ^ (n+2)) = halfU

theorem prove_claim_36 : claim_36 := by
  refine ⟨prove_claim_12 _ _ prod_tri prod_tri (Or.inl prod_cont), prod_arch, fun n => rect_prod_pow (n+1),
    fun n => ?_⟩
  change iterT (starF prodU prodU) (rect halfU ⊤) (n+1) (halfU ^ (n+2)) = ⊤ ∧ _
  rw [rect_prod_pow, rect_eval, ite_eq_left (half_pow_lt (n+1)), rect_eval,
    ite_eq_left ((half_pow_lt (n+1)).trans_le (half_pow_le n))]
  exact ⟨rfl,rfl⟩

def claim_37 : Prop :=
    let f := rect halfU ⊤
    let g := rect halfU halfU
    ⊥ < g ∧ g < f ∧ f < ⊤ ∧ (⨅ n, series (starF prodU prodU) f n) = ⊥ ∧
    ∀ n, ¬ series (starF prodU prodU) f n ≤ g

theorem prove_claim_37 : claim_37 := by
  have p : rect halfU ⊤ < ⊤ := by
    conv_rhs => rw [← rect_top]
    exact lt_iff_le_not_ge.mpr ⟨rect_mono le_top le_rfl, by simp [rect_order, half_lt.ne]⟩
  refine ⟨bot_lt_iff_ne_bot.mpr ?_, lt_iff_le_not_ge.mpr ⟨rect_mono le_rfl le_top, ?_⟩, p,
    (arch_iff _).mp (arch_star prod_tri prod_tri prod_arch prod_arch) _ p.ne, fun n h => ?_⟩
  · rw [ne_eq, prove_claim_26.1]; simp [half_pos.ne']
  · simp [rect_order, half_pos.ne', half_lt.ne]
  · have k := h (halfU ^ (n+2))
    have q := prove_claim_36.2.2.2 n
    exact half_lt.not_ge (q.1.ge.trans (k.trans_eq q.2))

def claim_38 : Prop := ∀ T S : Op, Tri T → Tri S → Cont T → ∀ (f g h : Fuz) (x : U),
    starF T S (starF T S f g) h x =
      (⨆ u, ⨆ v, ⨆ w, ⨆ (_ : x < T (T u v) w), S (S (ll f u) (ll g v)) (ll h w)) ∧
    starF T S f (starF T S g h) x =
      (⨆ u, ⨆ v, ⨆ w, ⨆ (_ : x < T u (T v w)), S (ll f u) (S (ll g v) (ll h w)))

theorem prove_claim_38 : claim_38 := by
  intro T S t s c f g h x
  constructor
  · refine eq_of_forall_lt_iff fun z => ?_
    simp only [flat_gt t s c.left (Or.inl c), lt_iSup_iff, exists_prop]
  · rw [star_comm t s f, star_comm t s g h]
    refine eq_of_forall_lt_iff fun z => ?_
    simp only [flat_gt t s c.left (Or.inl c), lt_iSup_iff, exists_prop]
    constructor
    · rintro ⟨w,v,u,p,q⟩
      exact ⟨u,v,w,by rwa [t.comm u,t.comm v],by rwa [s.comm (ll f u),s.comm (ll g v)]⟩
    · rintro ⟨u,v,w,p,q⟩
      exact ⟨w,v,u,by rwa [t.comm u,t.comm v] at p,by rwa [s.comm (ll f u),s.comm (ll g v)] at q⟩

def claim_39 : Prop := ∀ f g : Fuz, f ≠ ⊤ → g ≠ ⊤ →
    starF drastic drastic f g = rect (edge (adj f)) (edge g) ⊔ rect (edge (adj g)) (edge f) ∧
    max (edge (adj f)) (edge (adj g)) < ⊤ ∧ max (edge f) (edge g) < ⊤ ∧
    starF drastic drastic f g ≤ rect (max (edge (adj f)) (edge (adj g))) (max (edge f) (edge g))

theorem prove_claim_39 : claim_39 :=
  fun _ _ hf hg => ⟨dr_formula hf hg, max_lt (low_edge (low_swap hf)) (low_edge (low_swap hg)),
    max_lt (low_edge hf) (low_edge hg), dr_bound hf hg⟩

def claim_40 : Prop := ∀ f g h : Fuz, f ≠ ⊤ → g ≠ ⊤ → h ≠ ⊤ →
    starF drastic drastic (starF drastic drastic f g) h = ⊥ ∧
    starF drastic drastic f (starF drastic drastic g h) = ⊥

theorem prove_claim_40 : claim_40 := by
  intro f g h hf hg hh
  rw [dr_three hf hg hh, star_comm dr_tri dr_tri f, dr_three hg hh hf]
  exact ⟨rfl,rfl⟩

theorem dr_gt (x u v : U) :
    x < drastic u v ↔ u = ⊤ ∧ x < v ∨ v = ⊤ ∧ x < u := by
  by_cases p : u = ⊤
  · subst u
    rw [dr_tri.unit]
    exact ⟨fun h => Or.inl ⟨rfl,h⟩, fun h => h.elim And.right fun q => q.1.symm ▸ q.2⟩
  by_cases q : v = ⊤ <;> simp [drastic, p, q]

theorem dr_decomp {S : Op} (s : Tri S) (f g : Fuz) (x : U) :
    starF drastic S f g x =
      max (⨆ v, ⨆ (_ : x < v), S (edge f) (ll g v))
        (⨆ u, ⨆ (_ : x < u), S (ll f u) (edge g)) := by
  rw [star_eval s]
  apply le_antisymm
  · refine iSup_le fun u => iSup_le fun v => iSup_le fun q => ?_
    rcases (dr_gt x u v).mp q with ⟨rfl,p⟩ | ⟨rfl,p⟩
    · exact le_max_of_le_left (le_iSup₂_of_le v p le_rfl)
    · exact le_max_of_le_right (le_iSup₂_of_le u p le_rfl)
  · apply max_le
    · exact iSup_le fun v => iSup_le fun p => le_iSup₂_of_le ⊤ v
        (le_iSup_of_le ((dr_gt _ _ _).mpr (Or.inl ⟨rfl,p⟩)) le_rfl)
    · exact iSup_le fun u => iSup_le fun p => le_iSup₂_of_le u ⊤
        (le_iSup_of_le ((dr_gt _ _ _).mpr (Or.inr ⟨rfl,p⟩)) le_rfl)

theorem lc_sup' {S : Op} (s : Tri S) (c : LC S) {ι : Sort*} (p : ι → U) (y : U) :
    S y (⨆ i, p i) = ⨆ i, S y (p i) := by
  rw [s.comm, lc_sup s c]
  exact iSup_congr fun _ => s.comm _ _

theorem dr_lc {S : Op} (s : Tri S) (c : LC S) (f g : Fuz) (x : U) :
    starF drastic S f g x = max (S (edge f) (g x)) (S (f x) (edge g)) := by
  rw [dr_decomp s, point_dense f x, point_dense g x]
  simp only [lc_sup' s c, lc_sup s c]

theorem edge_rect (a : U) : edge (rect ⊤ a) = a := by
  have p : ⊥ < (⊤ : U) := bot_lt_top
  exact le_antisymm (iInf₂_le_of_le ⊥ p (by rw [rect_eval,ite_eq_left p])) ((rect_le _ _ _).mp le_rfl)

noncomputable abbrev DN := starF drastic nilmin

def Profile (f : Fuz) (a : U) : Prop :=
  StrictAnti f.val ∧ ContinuousOn f.val (Iio ⊤) ∧ f ⊥ = ⊤ ∧ edge f = loU ∧ f a = hiU

theorem profile_high {f : Fuz} {a : U} (h : Profile f a) {x : U} (hx : x < ⊤) :
    loU < f x := by
  obtain ⟨t,xt,ht⟩ := exists_between hx
  rw [← h.2.2.2.1]
  exact lt_of_le_of_lt (iInf₂_le_of_le t ht le_rfl) (h.1 xt)

theorem nm_low_lo {x : U} (p : x ≤ hiU) : nilmin loU x = ⊥ := by
  have l : x.val ≤ 9/10 := p
  exact nm_lo (show (1:ℝ)/10+x.val ≤ 1 by linarith)

theorem nm_hi_hi {x : U} (p : loU < x) : nilmin x hiU = min x hiU := by
  have l : (1:ℝ)/10 < x.val := p
  exact nm_hi (show 1 < x.val+9/10 by linarith)

theorem cap_profile {f : Fuz} {a : U} (h : Profile f a) (x : U) :
    DN f (rect ⊤ hiU) x = min (f x) hiU := by
  rw [DN, dr_lc nm_tri nm_lc, h.2.2.2.1, edge_rect]
  rcases eq_or_lt_of_le (le_top : x ≤ ⊤) with rfl | hx
  · rw [Fuz.last, Fuz.last, nm_tri.zero, nm_tri.zero', max_self, min_eq_left bot_le]
  · rw [rect_eval, ite_eq_left hx, nm_low_lo le_rfl, nm_hi_hi (profile_high h hx), max_eq_right bot_le]

theorem cap_edge {f : Fuz} {a : U} (h : Profile f a) :
    edge (DN f (rect ⊤ hiU)) = loU := by
  have e : edge f = loU := h.2.2.2.1
  apply le_antisymm
  · refine le_trans ?_ e.le
    exact iInf₂_mono fun i _ => (cap_profile h i).le.trans (min_le_left _ _)
  · refine le_iInf fun i => le_iInf fun p => ?_
    rw [cap_profile h]
    exact le_min (profile_high h p).le lo_hi.le

theorem uncapped_lo {f : Fuz} {a : U} (h : Profile f a) (x : U) :
    nilmin loU (f x) = rect a loU x := by
  rw [rect_eval]
  by_cases p : x < a
  · have q : hiU < f x := h.2.2.2.2 ▸ h.1 p
    have q' : (9:ℝ)/10 < (f x).val := q
    rw [ite_eq_left p, nm_hi (show 1 < loU.val+(f x).val by change 1 < 1/10+(f x).val; linarith),
      min_eq_left (lo_hi.trans q).le]
  · have q := f.anti (le_of_not_gt p)
    rw [h.2.2.2.2] at q
    rw [ite_eq_right p, nm_low_lo q]

theorem clipped_formula {f : Fuz} {a : U} (h : Profile f a) (x : U) :
    DN f (rect ⊤ hiU) x = if x < a then hiU else f x := by
  rw [cap_profile h]
  by_cases p : x < a
  · have q := h.1 p
    rw [h.2.2.2.2] at q
    rw [ite_eq_left p, min_eq_right q.le]
  · have q := f.anti (le_of_not_gt p)
    rw [h.2.2.2.2] at q
    rw [ite_eq_right p, min_eq_left q]

theorem triple_profile {f h : Fuz} {a b : U} (p : Profile f a) (q : Profile h b) :
    DN (DN f (rect ⊤ hiU)) h = rect b loU := by
  apply fext
  intro x
  rw [show DN (DN f (rect ⊤ hiU)) h = starF drastic nilmin (DN f (rect ⊤ hiU)) h from rfl,
    dr_lc nm_tri nm_lc, cap_edge p, q.2.2.2.1, uncapped_lo q, nm_comm _ loU, cap_profile p,
    nm_low_lo (min_le_right _ _), max_eq_left bot_le]

theorem triple_profile' {f h : Fuz} {a b : U} (p : Profile f a) (q : Profile h b) :
    DN f (DN (rect ⊤ hiU) h) = rect a loU := by
  have e : ∀ f g, DN f g = DN g f := star_comm dr_tri nm_tri
  rw [e f, e (rect ⊤ hiU)]
  exact triple_profile q p

theorem split_profile {f h : Fuz} {a b : U} (p : Profile f a) (q : Profile h b) (ab : a < b) :
    DN (DN f (rect ⊤ hiU)) h ≠ DN f (DN (rect ⊤ hiU) h) := by
  rw [triple_profile p q, triple_profile' p q]
  intro e
  have k := congrArg (fun z : Fuz => z a) e
  simp only [rect_eval, ab, ↓reduceIte, lt_self_iff_false] at k
  exact lo_pos.ne' k

noncomputable def bend (a x : U) : ℝ :=
  if x ≤ a then 9/10 + (a.val-x.val) / a.val / 10
  else 9/10 - (x.val-a.val) / (1-a.val) * (4/5)

theorem bend_cont (a : U) : Continuous (bend a) := by
  unfold bend
  apply Continuous.if_le _ _ continuous_id continuous_const
  · intro x e
    change x = a at e
    simp [e]
  · exact continuous_const.add (((continuous_const.sub continuous_subtype_val).div_const _).div_const _)
  · exact continuous_const.sub (((continuous_subtype_val.sub continuous_const).div_const _).mul continuous_const)

theorem bend_anti {a : U} (p : ⊥ < a) (q : a < ⊤) : StrictAnti (bend a) := by
  have h : 0 < a.val := p
  have k : a.val < 1 := q
  have j : 0 < 1-a.val := by linarith
  intro x y xy
  have l : x.val < y.val := xy
  unfold bend
  by_cases py : y ≤ a
  · rw [ite_eq_left py, ite_eq_left (xy.le.trans py)]
    have d := div_lt_div_of_pos_right (show a.val-y.val < a.val-x.val by linarith) h
    linarith
  rw [ite_eq_right py]
  by_cases px : x ≤ a
  · rw [ite_eq_left px]
    have u : 0 ≤ (a.val-x.val) / a.val :=
      div_nonneg (sub_nonneg.mpr (show x.val ≤ a.val from px)) h.le
    have v : 0 < (y.val-a.val) / (1-a.val) :=
      div_pos (sub_pos.mpr (show a.val < y.val from lt_of_not_ge py)) j
    linarith
  rw [ite_eq_right px]
  have d := div_lt_div_of_pos_right (show x.val-a.val < y.val-a.val by linarith) j
  linarith

theorem bend_first {a : U} (p : ⊥ < a) : bend a ⊥ = 1 := by
  have h : 0 < a.val := p
  rw [bend, ite_eq_left bot_le]
  change 9/10+(a.val-0)/a.val/10 = 1
  rw [sub_zero, div_self h.ne']
  norm_num

theorem bend_last {a : U} (q : a < ⊤) : bend a ⊤ = 1/10 := by
  have k : a.val < 1 := q
  rw [bend, ite_eq_right q.not_ge]
  change 9/10 - (1-a.val)/(1-a.val)*(4/5) = 1/10
  rw [div_self (sub_pos.mpr k).ne']
  norm_num

noncomputable def curve (a : U) (p : ⊥ < a) (q : a < ⊤) (x : U) : U :=
  ⟨bend a x, by
    have lo := (bend_anti p q).antitone (show x ≤ ⊤ from le_top)
    have hi := (bend_anti p q).antitone (show ⊥ ≤ x from bot_le)
    rw [bend_last q] at lo
    rw [bend_first p] at hi
    exact ⟨by linarith, hi⟩⟩

theorem profile_exists {a : U} (p : ⊥ < a) (q : a < ⊤) : ∃ f, Profile f a := by
  let C := curve a p q
  have hc : Continuous C := (bend_cont a).subtype_mk _
  have hm : StrictAnti C := fun _ _ l => bend_anti p q l
  have h1 : C ⊤ = loU := Subtype.ext (bend_last q)
  let F : U → U := fun x => if x = ⊤ then ⊥ else C x
  have ev : ∀ x < (⊤ : U), F x = C x := fun x l => ite_eq_right l.ne
  have sa : StrictAnti F := by
    intro x y h
    rw [ev x (lt_top_of_lt h)]
    rcases eq_or_lt_of_le (le_top : y ≤ ⊤) with rfl | hy
    · rw [show F ⊤ = ⊥ by simp [F]]
      exact lo_pos.trans (h1.ge.trans_lt (hm h))
    · rw [ev y hy]; exact hm h
  have ct : ∀ x < (⊤ : U), ContinuousAt F x := by
    intro x hx
    apply hc.continuousAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact ev y hy
  have good : ICond F := by
    refine (cond_iff F).mpr ⟨sa.antitone, by simp [F], fun x => ?_⟩
    rcases eq_or_lt_of_le (le_top : x ≤ ⊤) with rfl | hx
    · rw [Ici_top]; exact continuousWithinAt_singleton
    · exact (ct x hx).continuousWithinAt
  refine ⟨⟨F,good⟩, sa, fun x hx => (ct x hx).continuousWithinAt, ?_, ?_, ?_⟩
  · exact (ev ⊥ bot_lt_top).trans (Subtype.ext (bend_first p))
  · change ll F ⊤ = loU
    apply le_antisymm
    · have := nhdsLT_neBot_of_exists_lt ⟨_,q⟩
      rw [← h1]
      apply ge_of_tendsto (hc.continuousWithinAt (x:=⊤) (s:=Iio ⊤))
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact iInf₂_le_of_le x (mem_Iio.mp hx) (ev x hx).le
    · exact le_iInf fun x => le_iInf fun hx =>
        h1.ge.trans ((hm hx).le.trans_eq (ev x hx).symm)
  · exact (ev a q).trans (Subtype.ext (by change bend a a = 9/10; simp [bend]))

def claim_41 : Prop := ∀ a b : U, ⊥ < a → a < b → b < ⊤ →
    ∃ f h : Fuz, Profile f a ∧ Profile h b ∧ DN (DN f (rect ⊤ hiU)) h ≠ DN f (DN (rect ⊤ hiU) h)

theorem prove_claim_41 : claim_41 := by
  intro a b ha ab hb
  obtain ⟨f,p⟩ := profile_exists ha (ab.trans hb)
  obtain ⟨h,q⟩ := profile_exists (ha.trans ab) hb
  exact ⟨f,h,p,q,split_profile p q ab⟩

def claim_42 : Prop := (∀ x u v : U, x < drastic u v ↔ u = ⊤ ∧ x < v ∨ v = ⊤ ∧ x < u) ∧
    ∀ (f g : Fuz) (x : U), DN f g x =
      max (⨆ v, ⨆ (_ : x < v), nilmin (edge f) (ll g v))
        (⨆ u, ⨆ (_ : x < u), nilmin (ll f u) (edge g))

theorem prove_claim_42 : claim_42 := ⟨dr_gt, dr_decomp nm_tri⟩

def claim_43 : Prop := ∀ (a : U) (f : Fuz), Profile f a →
    let g := rect ⊤ hiU
    edge (DN f g) = loU ∧ (∀ x, DN f g x = if x < a then hiU else f x) ∧
      (∀ x, DN g f x = if x < a then hiU else f x) ∧
      ∀ x, (⨆ v, ⨆ (_ : x < v), nilmin (edge f) (ll g v)) = ⊥ ∧
        (⨆ u, ⨆ (_ : x < u), nilmin (ll f u) (edge g)) = if x < a then hiU else f x

theorem prove_claim_43 : claim_43 := by
  intro a f p
  dsimp only
  refine ⟨cap_edge p, clipped_formula p, fun x => ?_, fun x => ?_⟩
  · rw [show DN (rect ⊤ hiU) f = DN f (rect ⊤ hiU) from star_comm dr_tri nm_tri _ _]
    exact clipped_formula p x
  · have l : nilmin (edge f) (rect ⊤ hiU x) =
        ⨆ v, ⨆ (_ : x < v), nilmin (edge f) (ll (rect ⊤ hiU) v) := by
      rw [point_dense (rect ⊤ hiU) x]; simp only [lc_sup' nm_tri nm_lc]
    have r : nilmin (f x) (edge (rect ⊤ hiU)) =
        ⨆ u, ⨆ (_ : x < u), nilmin (ll f u) (edge (rect ⊤ hiU)) := by
      rw [point_dense f x]; simp only [lc_sup nm_tri nm_lc]
    rw [← l, ← r, p.2.2.2.1, edge_rect]
    have h : nilmin loU (rect ⊤ hiU x) = ⊥ := nm_low_lo (by rw [rect_eval]; split <;> simp)
    refine ⟨h, ?_⟩
    have e := clipped_formula p x
    rw [DN, dr_lc nm_tri nm_lc, p.2.2.2.1, edge_rect, h, max_eq_right bot_le] at e
    exact e

def claim_44 : Prop := ∀ (a b : U) (f h : Fuz), ⊥ < a → a < b → b < ⊤ → Profile f a → Profile h b →
    let g := rect ⊤ hiU
    DN (DN f g) h = rect b loU ∧ DN f (DN g h) = rect a loU ∧ DN (DN f g) h ≠ DN f (DN g h)

theorem prove_claim_44 : claim_44 :=
  fun _ _ _ _ _ ab _ p q => ⟨triple_profile p q, triple_profile' p q, split_profile p q ab⟩

def claim_45 : Prop := ¬ AssocF DN ∧ ¬ Tri DN

theorem prove_claim_45 : claim_45 := by
  obtain ⟨f,h,_,_,ne⟩ := prove_claim_41 loU hiU lo_pos lo_hi hi_lt
  exact ⟨fun p => ne (p f _ h), fun p => ne (p.assoc f _ h)⟩

def claim_46 : Prop :=
    (∀ T S : Op, Tri T → Tri S → LC T → LC S → Tri (starF T S)) ∧
    (∀ T S : Op, Tri T → Tri S → Cont T → Tri (starF T S)) ∧
    (∀ T S : Op, Tri T → Tri S → Cont S → Tri (starF T S)) ∧
    Tri (starF drastic drastic) ∧ ¬ Tri (starF drastic nilmin)

theorem prove_claim_46 : claim_46 :=
  ⟨fun _ _ t s c d => assoc_left t s c (Or.inr d),
    fun _ _ t s c => prove_claim_12 _ _ t s (Or.inl c),
    fun _ _ t s c => prove_claim_12 _ _ t s (Or.inr c), prove_claim_13, prove_claim_45.2⟩

def StrictPair (T : Op) : Prop := ∀ u u' v v', u < u' → v < v' → T u v < T u' v'

def PositivePair (T : Op) : Prop :=
  ∀ u u' v v', u < u' → v < v' → ⊥ < T u v → T u v < T u' v'

noncomputable def eqConv (T S : Op) (f g : Fuz) (x : U) : U :=
  ⨆ u, ⨆ v, ⨆ (_ : T u v = x), S (f u) (g v)

theorem tensor_eqConv {T S : Op} (t : Tri T) (s : Tri S) (c : Cont T) (f g : Fuz) (x : U) :
    tensorF T S f g x ≤ eqConv T S f g x := by
  rw [tensor_eval]
  refine iSup_le fun u => iSup_le fun v => iSup_le fun p => ?_
  have hc : Continuous (fun a => T a v) := c.comp (continuous_id.prodMk continuous_const)
  have e : T ⊥ v ≤ x := (t.zero _).le.trans bot_le
  obtain ⟨a,ha,ea⟩ := intermediate_value_Icc (show (⊥ : U) ≤ u from bot_le)
    hc.continuousOn (show x ∈ Icc (T ⊥ v) (T u v) from ⟨e,p.le⟩)
  exact le_iSup₂_of_le a v (le_iSup_of_le ea (s.mono (f.anti ha.2) le_rfl))

theorem eqConv_tensor {T S : Op} (s : Tri S) (d : LC S) (f g : Fuz) (x : U)
    (h : ∀ u u' v v', u < u' → v < v' → T u v = x → x < T u' v') :
    eqConv T S f g x ≤ tensorF T S f g x := by
  rw [tensor_eval]
  refine iSup_le fun u => iSup_le fun v => iSup_le fun p => ?_
  rw [← f.right u, ← g.right v, rr, rr]
  simp only [lc_sup s d, lc_sup' s d]
  refine iSup_le fun a => iSup_le fun ua => iSup_le fun b => iSup_le fun vb => ?_
  exact le_iSup₂_of_le a b (le_iSup_of_le (h _ _ _ _ ua vb p) le_rfl)

theorem conv_iff {T S : Op} (t : Tri T) (s : Tri S) (c : Cont T) (d : LC S) :
    (∀ (f g : Fuz) (x : U), ⊥ < x → eqConv T S f g x = tensorF T S f g x) ↔ PositivePair T := by
  constructor
  · intro he u a v b hu hv hx
    let f := rect a ⊤
    let g := rect b ⊤
    have k : ⊤ ≤ eqConv T S f g (T u v) := by
      refine le_iSup₂_of_le u v (le_iSup_of_le rfl ?_)
      simp only [f,g,rect_eval,hu,hv,↓reduceIte,s.one, le_rfl]
    rw [he f g _ hx, ← star_tensor t s c.left, star_rect t s, s.one, rect_eval] at k
    by_contra p
    rw [ite_eq_right p] at k
    exact top_ne_bot (top_unique k).symm
  · intro h f g x hx
    refine le_antisymm (eqConv_tensor s d f g x ?_) (tensor_eqConv t s c f g x)
    rintro u a v b hu hv rfl
    exact h _ _ _ _ hu hv hx

def claim_47 : Prop := ∀ T : Op, Tri T → Cont T → StrictPair T → ∀ f g : Fuz,
    (starF T min f g).val = convU T f g ∧ ICond (convU T f g)

theorem prove_claim_47 : claim_47 := by
  intro T t c h f g
  have e : (starF T min f g).val = convU T f g := by
    funext x
    rw [star_tensor t min_tri c.left]
    refine le_antisymm (tensor_eqConv t min_tri c f g x) (eqConv_tensor min_tri min_cont.left f g x ?_)
    rintro u a v b hu hv rfl
    exact h _ _ _ _ hu hv
  exact ⟨e, e ▸ (starF T min f g).property⟩

open scoped ENNReal

noncomputable def eInv (y : ℝ≥0∞) : U :=
  if y = ⊤ then ⊥ else
    ⟨Real.exp (-y.toReal), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩

noncomputable def nLog (x : U) : ℝ≥0∞ :=
  if x = ⊥ then ⊤ else ENNReal.ofReal (-Real.log x.val)

theorem eInf : eInv ⊤ = ⊥ := by simp [eInv]
theorem logZero : nLog ⊥ = ⊤ := by simp [nLog]
theorem eZero : eInv 0 = ⊤ := by
  apply Subtype.ext
  simp [eInv]

theorem ePos {y : ℝ≥0∞} (h : y ≠ ⊤) : ⊥ < eInv y := by
  rw [eInv, ite_eq_right h]
  exact Real.exp_pos _

theorem exp_log_u (x : U) : eInv (nLog x) = x := by
  by_cases h : x = ⊥
  · rw [h, logZero, eInf]
  rw [nLog, ite_eq_right h, eInv, ite_eq_right ENNReal.ofReal_ne_top]
  have hp : 0 < x.val := bot_lt_iff_ne_bot.mpr h
  have hn := neg_nonneg.mpr (Real.log_nonpos x.property.1 x.property.2)
  apply Subtype.ext
  change Real.exp (-(ENNReal.ofReal (-Real.log x.val)).toReal) = x.val
  rw [ENNReal.toReal_ofReal hn, neg_neg, Real.exp_log hp]

theorem log_exp_d (y : ℝ≥0∞) : nLog (eInv y) = y := by
  by_cases h : y = ⊤
  · rw [h, eInf, logZero]
  rw [nLog, ite_eq_right (ePos h).ne', eInv, ite_eq_right h]
  change ENNReal.ofReal (-Real.log (Real.exp (-y.toReal))) = y
  rw [Real.log_exp, neg_neg, ENNReal.ofReal_toReal h]

theorem logOne : nLog ⊤ = 0 := by rw [← eZero, log_exp_d]

theorem eAnti : Antitone eInv := by
  intro x y xy
  by_cases h : y = ⊤
  · rw [h, eInf]; exact bot_le
  have k := ne_top_of_le_ne_top h xy
  rw [eInv, ite_eq_right h, eInv, ite_eq_right k]
  exact Real.exp_le_exp.mpr (neg_le_neg (ENNReal.toReal_mono h xy))

theorem eStrict : StrictAnti eInv :=
  fun x y h => lt_of_le_of_ne (eAnti h.le) (fun e => h.ne' ((log_exp_d y).symm.trans
    ((congrArg nLog e).trans (log_exp_d x))))

theorem e_le {x y : ℝ≥0∞} : eInv x ≤ eInv y ↔ y ≤ x :=
  ⟨fun h => le_of_not_gt fun l => (eStrict l).not_ge h, fun h => eAnti h⟩

theorem e_lt {x y : ℝ≥0∞} : eInv x < eInv y ↔ y < x :=
  ⟨fun h => lt_of_not_ge fun l => h.not_ge (eAnti l), fun h => eStrict h⟩

theorem log_le {x y : U} : nLog x ≤ nLog y ↔ y ≤ x := by
  rw [← e_le, exp_log_u, exp_log_u]

theorem log_lt {x y : U} : nLog x < nLog y ↔ y < x := by
  rw [← e_lt, exp_log_u, exp_log_u]

theorem logFin {x : U} (p : ⊥ < x) : nLog x ≠ ⊤ := by
  rw [nLog, ite_eq_right p.ne']
  exact ENNReal.ofReal_ne_top

noncomputable def expIso : (ℝ≥0∞)ᵒᵈ ≃o U :=
  ⟨⟨fun y => eInv y, fun x => nLog x, log_exp_d, exp_log_u⟩, e_le⟩

theorem eCont : Continuous eInv := expIso.continuous
theorem logCont : Continuous nLog := expIso.symm.continuous

def DCond (F : ℝ≥0∞ → U) : Prop :=
  Monotone F ∧ F 0 = ⊥ ∧ F ⊤ = ⊤ ∧
    ∀ x : ℝ≥0∞, 0 < x → x < ⊤ → ContinuousWithinAt F (Iic x) x

def Ddf := {F : ℝ≥0∞ → U // DCond F}

instance : CoeFun Ddf (fun _ => ℝ≥0∞ → U) := ⟨fun F => F.val⟩
instance : PartialOrder Ddf := PartialOrder.lift (fun F : Ddf => F.val) Subtype.val_injective

theorem Ddf.mono (F : Ddf) : Monotone F := F.property.1
theorem Ddf.zero (F : Ddf) : F 0 = ⊥ := F.property.2.1
theorem Ddf.inf (F : Ddf) : F ⊤ = ⊤ := F.property.2.2.1

noncomputable def leftD (F : Ddf) (t : ℝ≥0∞) := ⨆ r, ⨆ (_ : r < t), F r

theorem Ddf.left (F : Ddf) {t : ℝ≥0∞} (p : t ≠ ⊤) : leftD F t = F t := by
  refine le_antisymm (iSup_le fun _ => iSup_le fun h => F.mono h.le) ?_
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with e | h
  · rw [← e, F.zero]; exact bot_le
  have := nhdsLT_neBot_of_exists_lt ⟨_,h⟩
  apply le_of_tendsto (continuousWithinAt_Iio_iff_Iic.mpr
    (F.property.2.2.2 t h (lt_top_iff_ne_top.mpr p)))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact le_iSup₂_of_le r (mem_Iio.mp hr) le_rfl

noncomputable def liftD (f : Fuz) : Ddf :=
  ⟨fun t => if t = ⊤ then ⊤ else f (eInv t), by
    refine ⟨?_, by simp [eZero, f.last], by simp, fun t _ ht => ?_⟩
    · intro x y h
      by_cases q : y = ⊤
      · simp [q]
      have p := ne_top_of_le_ne_top q h
      simpa only [q,p,↓reduceIte] using f.anti (eAnti h)
    · have h := ((cond_iff _).mp f.property).2.2 (eInv t)
      have e : MapsTo eInv (Iic t) (Ici (eInv t)) := fun _ h => eAnti h
      apply (h.comp eCont.continuousWithinAt e).congr
      · intro x hx
        rw [ite_eq_right (ne_top_of_le_ne_top ht.ne (mem_Iic.mp hx))]
        rfl
      · rw [ite_eq_right ht.ne]; rfl⟩

theorem lift_eval (f : Fuz) {t : ℝ≥0∞} (h : t ≠ ⊤) : liftD f t = f (eInv t) :=
  ite_eq_right h

noncomputable def projectD (F : Ddf) : Fuz :=
  ⟨rr (fun x => F (nLog x)), rcond _⟩

theorem project_cut (F : Ddf) (x : U) : projectD F x = leftD F (nLog x) := by
  apply le_antisymm
  · exact iSup_le fun t => iSup_le fun p => le_iSup₂_of_le (nLog t) (log_lt.mpr p) le_rfl
  · refine iSup_le fun r => iSup_le fun p => ?_
    have l : x < eInv r := by rw [← exp_log_u x]; exact e_lt.mpr p
    exact le_iSup₂_of_le (eInv r) l (by change F r ≤ F (nLog (eInv r)); rw [log_exp_d])

theorem project_pos (F : Ddf) {x : U} (p : ⊥ < x) : projectD F x = F (nLog x) :=
  (project_cut F x).trans (F.left (logFin p))

theorem project_exp (F : Ddf) {t : ℝ≥0∞} (p : t ≠ ⊤) : projectD F (eInv t) = F t := by
  rw [project_pos F (ePos p), log_exp_d]

theorem project_lift (f : Fuz) : projectD (liftD f) = f := by
  apply fext
  intro x
  change rr (fun u => liftD f (nLog u)) x = f x
  rw [← f.right x, rr, rr]
  exact iSup_congr fun u => iSup_congr fun p => by
    rw [lift_eval f (logFin (bot_lt_of_lt p)), exp_log_u]

theorem lift_project (F : Ddf) : liftD (projectD F) = F := by
  apply Subtype.ext
  funext t
  change liftD (projectD F) t = F t
  by_cases p : t = ⊤
  · rw [p, Ddf.inf, Ddf.inf]
  rw [lift_eval _ p, project_exp _ p]

theorem lift_order (f g : Fuz) (h : f ≤ g) : liftD f ≤ liftD g := by
  intro t
  change liftD f t ≤ liftD g t
  by_cases p : t = ⊤
  · rw [p, Ddf.inf, Ddf.inf]
  rw [lift_eval _ p, lift_eval _ p]
  exact h _

theorem proj_order (F G : Ddf) (h : F ≤ G) : projectD F ≤ projectD G :=
  fun _ => iSup₂_mono fun _ _ => h _

noncomputable def phiD : Ddf ≃o Fuz :=
  ⟨⟨projectD,liftD,lift_project,project_lift⟩, by
    intro F G
    refine ⟨fun h => ?_, fun h => proj_order _ _ h⟩
    simpa only [lift_project] using lift_order (projectD F) (projectD G) h⟩

def claim_48 : Prop :=
    (∀ x : U, eInv (nLog x) = x) ∧ (∀ t : ℝ≥0∞, nLog (eInv t) = t) ∧
    (∀ r s : ℝ≥0∞, eInv r ≤ eInv s ↔ s ≤ r) ∧
    (∀ x y : U, nLog x ≤ nLog y ↔ y ≤ x) ∧ eInv ⊤ = ⊥ ∧ nLog ⊥ = ⊤

theorem prove_claim_48 : claim_48 :=
  ⟨exp_log_u,log_exp_d,fun _ _ => e_le,fun _ _ => log_le,eInf,logZero⟩

def claim_49 : Prop := ∃ e : Ddf ≃o Fuz, ∀ F : Ddf, (e F) ⊥ = leftD F ⊤ ∧
    ∀ x : U, ⊥ < x → (e F) x = F (nLog x)

theorem prove_claim_49 : claim_49 := by
  refine ⟨phiD, fun F => ⟨?_, fun _ p => project_pos F p⟩⟩
  change projectD F ⊥ = _
  rw [project_cut, logZero]

abbrev LenOp := ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞

noncomputable def logL (T : Op) (x y : ℝ≥0∞) : ℝ≥0∞ := nLog (T (eInv x) (eInv y))

theorem log_cancel (T : Op) (x y : ℝ≥0∞) : eInv (logL T x y) = T (eInv x) (eInv y) :=
  exp_log_u _

def ConormD (L : LenOp) : Prop :=
  (∀ x, L x 0 = x) ∧ (∀ x y, L x y = L y x) ∧ AssocF L ∧
    ∀ x y z w, x ≤ z → y ≤ w → L x y ≤ L z w

def RightD (L : LenOp) : Prop := ∀ x y, ContinuousWithinAt (fun z => L z y) (Ici x) x

def LCS (L : LenOp) : Prop :=
  ∀ r u s v, r < u → s < v → L u v < ⊤ → L r s < L u v

theorem conorm_log {T : Op} (t : Tri T) : ConormD (logL T) := by
  refine ⟨fun x => ?_, fun x y => ?_, fun x y z => ?_, fun x y z w h k => ?_⟩
  · rw [logL,eZero,t.one,log_exp_d]
  · rw [logL,logL,t.comm]
  · simp only [logL, exp_log_u, t.assoc]
  · exact log_le.mpr (t.mono (eAnti h) (eAnti k))

theorem right_log {T : Op} (c : LC T) : RightD (logL T) := by
  intro x y
  have m : MapsTo eInv (Ici x) (Iic (eInv x)) := fun _ h => eAnti h
  exact logCont.continuousAt.comp_continuousWithinAt
    ((c (eInv x) (eInv y)).comp eCont.continuousWithinAt m)

theorem log_all {T : Op} (c : Cont T) : Continuous (Function.uncurry (logL T)) :=
  logCont.comp (c.comp ((eCont.comp continuous_fst).prodMk (eCont.comp continuous_snd)))

theorem positive_lcs (T : Op) : PositivePair T ↔ LCS (logL T) := by
  constructor
  · intro h r u s v p q k
    have xp : ⊥ < T (eInv u) (eInv v) := (ePos k.ne).trans_eq (log_cancel T u v)
    exact log_lt.mpr (h _ _ _ _ (eStrict p) (eStrict q) xp)
  · intro h x a y b p q k
    have f : logL T (nLog x) (nLog y) < ⊤ := by
      rw [logL,exp_log_u,exp_log_u]
      exact lt_top_iff_ne_top.mpr (logFin k)
    have e := h _ _ _ _ (log_lt.mpr p) (log_lt.mpr q) f
    simpa only [logL,exp_log_u,log_lt] using e

noncomputable def etaD (r : ℝ≥0∞) (a : U) : Ddf := liftD (rect (eInv r) a)

def claim_50 : Prop := ∀ T S : Op, Tri T → Tri S → LC T → LC S →
    ConormD (logL T) ∧ RightD (logL T) ∧ (Cont T → Continuous (Function.uncurry (logL T)))

theorem prove_claim_50 : claim_50 := fun _ _ t _ c _ => ⟨conorm_log t,right_log c,log_all⟩

def claim_51 : Prop := ∀ (r : ℝ≥0∞) (a : U),
    (∀ t : ℝ≥0∞, etaD r a t = if t = ⊤ then ⊤ else if r < t then a else ⊥) ∧
    projectD (etaD r a) = rect (eInv r) a

theorem prove_claim_51 : claim_51 := by
  intro r a
  refine ⟨fun t => ?_,project_lift _⟩
  by_cases p : t = ⊤
  · simp only [p,Ddf.inf,↓reduceIte]
  · simp only [etaD,lift_eval _ p,rect_eval,e_lt,p,↓reduceIte]

noncomputable def lengthTensor (L : LenOp) (S : Op) (F G : Ddf) (t : ℝ≥0∞) : U :=
  if t = ⊤ then ⊤ else ⨆ r, ⨆ s, ⨆ (_ : L r s < t), S (F r) (G s)

noncomputable def tauD (L : LenOp) (S : Op) (F G : Ddf) (t : ℝ≥0∞) : U :=
  ⨆ r, ⨆ s, ⨆ (_ : L r s = t), S (F r) (G s)

theorem finite_pair {T : Op} (t : Tri T) {r s : ℝ≥0∞} (p : logL T r s < ⊤) :
    r ≠ ⊤ ∧ s ≠ ⊤ := by
  have h := (ePos p.ne).trans_eq (log_cancel T r s)
  exact ⟨fun q => (h.trans_le (t.fst _ _)).ne (q.symm ▸ eInf.symm),
    fun q => (h.trans_le (t.snd _ _)).ne (q.symm ▸ eInf.symm)⟩

theorem length_lift {T : Op} (t : Tri T) (S : Op) (F G : Ddf) :
    lengthTensor (logL T) S F G = (liftD (tensorF T S (projectD F) (projectD G))).val := by
  funext x
  by_cases h : x = ⊤
  · rw [h, Ddf.inf, lengthTensor, ite_eq_left rfl]
  rw [lengthTensor, ite_eq_right h, lift_eval _ h, tensor_eval]
  apply le_antisymm
  · refine iSup_le fun r => iSup_le fun u => iSup_le fun p => ?_
    obtain ⟨r',u'⟩ := finite_pair t (lt_top_of_lt p)
    have a := (eStrict p).trans_eq (log_cancel T r u)
    exact le_iSup₂_of_le (eInv r) (eInv u) (le_iSup_of_le a
      (by rw [project_exp _ r',project_exp _ u']))
  · refine iSup_le fun r => iSup_le fun u => iSup_le fun p => ?_
    have r' := bot_lt_of_lt (p.trans_le (t.fst _ _))
    have u' := bot_lt_of_lt (p.trans_le (t.snd _ _))
    have a : logL T (nLog r) (nLog u) < x := by
      rw [logL, exp_log_u, exp_log_u, ← e_lt, exp_log_u]
      exact p
    exact le_iSup₂_of_le (nLog r) (nLog u) (le_iSup_of_le a
      (by rw [project_pos _ r',project_pos _ u']))

noncomputable def tensorD (T S : Op) (t : Tri T) (F G : Ddf) : Ddf :=
  ⟨lengthTensor (logL T) S F G, by
    rw [length_lift t]
    exact (liftD _).property⟩

theorem project_tensor {T : Op} (t : Tri T) (S : Op) (F G : Ddf) :
    projectD (tensorD T S t F G) = tensorF T S (projectD F) (projectD G) := by
  have e : tensorD T S t F G = liftD (tensorF T S (projectD F) (projectD G)) :=
    Subtype.ext (length_lift t S F G)
  rw [e,project_lift]

def claim_52 : Prop := ∀ (T S : Op) (t : Tri T), Tri S → LC T → LC S →
    ∀ F G : Ddf, DCond (lengthTensor (logL T) S F G) ∧
      projectD (tensorD T S t F G) = tensorF T S (projectD F) (projectD G) ∧
      projectD (tensorD T S t F G) = starF T S (projectD F) (projectD G)

theorem prove_claim_52 : claim_52 := by
  intro T S t s c _ F G
  rw [star_tensor t s c]
  exact ⟨(tensorD T S t F G).property,project_tensor t S F G,project_tensor t S F G⟩

theorem tau_inf {T S : Op} (t : Tri T) (s : Tri S) (F G : Ddf) :
    tauD (logL T) S F G ⊤ = ⊤ := by
  have h : logL T ⊤ ⊤ = ⊤ := by rw [logL,eInf,t.zero,logZero]
  apply top_unique
  exact le_iSup₂_of_le ⊤ ⊤ (le_iSup_of_le h (by rw [F.inf,G.inf,s.one]))

theorem tau_finite {T : Op} (t : Tri T) (S : Op) (F G : Ddf) {x : ℝ≥0∞} (h : x ≠ ⊤) :
    tauD (logL T) S F G x = eqConv T S (projectD F) (projectD G) (eInv x) := by
  apply le_antisymm
  · refine iSup_le fun r => iSup_le fun u => iSup_le fun p => ?_
    obtain ⟨r',u'⟩ := finite_pair t (p.trans_lt (lt_top_iff_ne_top.mpr h))
    have a : T (eInv r) (eInv u) = eInv x := (log_cancel _ _ _).symm.trans (congrArg eInv p)
    exact le_iSup₂_of_le (eInv r) (eInv u) (le_iSup_of_le a
      (by rw [project_exp _ r',project_exp _ u']))
  · refine iSup_le fun r => iSup_le fun u => iSup_le fun p => ?_
    have q := (ePos h).trans_eq p.symm
    have r' := q.trans_le (t.fst _ _)
    have u' := q.trans_le (t.snd _ _)
    have a : logL T (nLog r) (nLog u) = x := by
      rw [logL, exp_log_u, exp_log_u, p,log_exp_d]
    exact le_iSup₂_of_le (nLog r) (nLog u) (le_iSup_of_le a
      (by rw [project_pos _ r',project_pos _ u']))

def claim_53 : Prop := ∀ (T S : Op), Tri T → Tri S → LC T → LC S → Cont T →
    (tauD (logL T) S = lengthTensor (logL T) S ↔ LCS (logL T))

theorem prove_claim_53 : claim_53 := by
  intro T S t s _ d c
  rw [← positive_lcs, ← conv_iff t s c d]
  constructor
  · intro e f g x h
    have w := congrFun (congrFun (congrFun e (liftD f)) (liftD g)) (nLog x)
    rw [tau_finite t _ _ _ (logFin h), length_lift t, lift_eval _ (logFin h),
      project_lift,project_lift,exp_log_u] at w
    exact w
  · intro e
    funext F G x
    rw [length_lift t]
    by_cases h : x = ⊤
    · rw [h,tau_inf t s,Ddf.inf]
    · rw [tau_finite t _ _ _ h,lift_eval _ h,e _ _ _ (ePos h)]

def claim_54 : Prop := ∀ (T S : Op), Tri T → Tri S → LC T → LC S → Cont T →
    LCS (logL T) → ∀ F G : Ddf, DCond (tauD (logL T) S F G) ∧
      tauD (logL T) S F G = (liftD (starF T S (projectD F) (projectD G))).val

theorem prove_claim_54 : claim_54 := by
  intro T S t s a d c l F G
  rw [(prove_claim_53 T S t s a d c).mpr l, length_lift t, star_tensor t s a]
  exact ⟨(liftD _).property,rfl⟩

def claim_55 : Prop := ∀ T : Op, Tri T → (Bimor T ↔ LC T)

theorem prove_claim_55 : claim_55 := by
  intro T t
  refine ⟨fun h => lc_of_down t ?_, prove_claim_29 T t⟩
  intro x u v hx
  have k := h.1 v (Iio u) (fun z => z.val)
  rw [sup_below] at k
  obtain ⟨z,hz⟩ := lt_iSup_iff.mp (hx.trans_eq k)
  exact ⟨z.val, z.property, hz⟩

def claim_56 : Prop := ∀ T S : Op, Tri T → Tri S → LC T → LC S →
    ∀ (f g : Fuz) (x : U),
      tensorF T S f g x = (⨆ r, ⨆ s, ⨆ (_ : x < T r s), S (f r) (g s)) ∧
      (∀ r s, x < T r s → ∃ u v, u < r ∧ v < s ∧ x < T u v ∧ T u v ≤ T r s ∧
        S (ll f r) (ll g s) ≤ S (f u) (g v))

theorem prove_claim_56 : claim_56 := by
  intro T S t s c _ f g x
  refine ⟨tensor_eval _ _ _ _ _, fun r v h => ?_⟩
  obtain ⟨a,b,p,q,k⟩ := down_both t c h
  exact ⟨a,b,p,q,k,t.mono p.le q.le,s.mono (iInf₂_le_of_le a p le_rfl)
    (iInf₂_le_of_le b q le_rfl)⟩

theorem lower_level {T : Op} (t : Tri T) (c : Cont T)
    {r w y : U} (p : y < T r w) : ∃ q < r, T q w = y := by
  have hc : Continuous (fun a => T a w) := c.comp (continuous_id.prodMk continuous_const)
  obtain ⟨q,hq,e⟩ := intermediate_value_Icc (show (⊥ : U) ≤ r from bot_le)
    hc.continuousOn (show y ∈ Icc (T ⊥ w) (T r w) from ⟨(t.zero _).le.trans bot_le,p.le⟩)
  exact ⟨q,lt_of_le_of_ne hq.2 (fun l => p.ne (e.symm.trans (congrArg (fun a => T a w) l))),e⟩

def claim_57 : Prop := ∀ T : Op, Tri T → Cont T → ∀ r w x, x < T r w →
    ∃ a b, b < a ∧ a < r ∧ x < T b w ∧ T b w < T a w ∧ T a w < T r w

theorem prove_claim_57 : claim_57 := by
  intro T t c r w x p
  obtain ⟨y,h,k⟩ := exists_between p
  obtain ⟨z,l,m⟩ := exists_between h
  obtain ⟨a,ar,ea⟩ := lower_level t c k
  obtain ⟨b,ba,eb⟩ := lower_level t c (m.trans_eq ea.symm)
  exact ⟨a,b,ba,ar,l.trans_eq eb.symm,eb.trans_lt (m.trans_eq ea.symm),ea.trans_lt k⟩

def claim_58 : Prop := ∀ T S : Op, Tri T → Tri S → Cont T → ∀ (f g : Fuz) (r w x : U),
    x < T r w → ∃ u v, x < T (T u v) w ∧ ll (starF T S f g) r ≤ S (ll f u) (ll g v)

theorem prove_claim_58 : claim_58 := by
  intro T S t s c f g r w x h
  obtain ⟨a,b,ba,ar,xb,_,_⟩ := prove_claim_57 _ t c r w x h
  obtain ⟨u,v,p,q⟩ := approx_star t s c f g ba
  exact ⟨u,v,xb.trans_le (t.mono p.le le_rfl),iInf₂_le_of_le a ar q⟩

end Audit.A5301
