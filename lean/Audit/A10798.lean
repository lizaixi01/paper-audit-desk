import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10798

/- The cited method: Zhao, The Bipartite Swapping Trick on Graph Homomorphisms,
arXiv 1104.3704, §§3–5. G is simple. H is undirected and can have loops.
The flag b = false means G ⊔ G, and b = true means the double cover G × K₂.
Both have vertex set V × Bool, so a map is exactly an H-pair-labeling. -/
structure Host (C : Type) where
  edge : C → C → Prop
  symm : ∀ {x y : C}, edge x y → edge y x

variable {V C : Type}

def palette (q : ℕ) : Host (Fin q) where
  edge := (SimpleGraph.completeGraph (Fin q)).Adj
  symm := fun h => h.symm

def liftGraph (G : SimpleGraph V) (b : Bool) : SimpleGraph (V × Bool) where
  Adj x y := G.Adj x.1 y.1 ∧ (x.2 ^^ y.2) = b
  symm := ⟨fun _ _ h => ⟨h.1.symm, (Bool.xor_comm _ _).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem lift_same (G : SimpleGraph V) (u v : V) (i j : Bool) :
    (liftGraph G false).Adj (u,i) (v,j) ↔ G.Adj u v ∧ i = j := by
  change (G.Adj u v ∧ (i ^^ j) = false) ↔ _
  cases i <;> cases j <;> simp

theorem lift_cross (G : SimpleGraph V) (u v : V) (i j : Bool) :
    (liftGraph G true).Adj (u,i) (v,j) ↔ G.Adj u v ∧ i ≠ j := by
  change (G.Adj u v ∧ (i ^^ j) = true) ↔ _
  cases i <;> cases j <;> simp

def homSet (G : SimpleGraph V) (H : Host C) (b : Bool) : Set (V × Bool → C) :=
  {p | ∀ ⦃x y⦄, (liftGraph G b).Adj x y → H.edge (p x) (p y)}

def asColorings (G : SimpleGraph V) (q : ℕ) (b : Bool) :
    ↥(homSet G (palette q) b) ≃ (liftGraph G b).Coloring (Fin q) where
  toFun p := SimpleGraph.Coloring.mk p.1 (fun h => p.2 h)
  invFun f := ⟨f, fun _ _ h => f.valid h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/- Definition 3.2 checks all four pairs, including pairs unconstrained by
the current layer graph. The violated edges belong to the base graph. -/
def violated (G : SimpleGraph V) (H : Host C) (p : V × Bool → C) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ∃ i j : Bool, ¬ H.edge (p (u,i)) (p (v,j))
  symm := by
    constructor
    rintro u v ⟨h,i,j,e⟩
    exact ⟨h.symm,j,i,fun h' => e (H.symm h')⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem violated_subgraph (G : SimpleGraph V) (H : Host C) (p : V × Bool → C) :
    violated G H p ≤ G := fun _ _ h => h.1

/- Example 3.3 specialized to the disjoint union. Cross-equalities
are a derived test for proper input colorings only. -/
theorem cross_test {G : SimpleGraph V} {q : ℕ} {p : V × Bool → Fin q}
    (hp : p ∈ homSet G (palette q) false) (u v : V) :
    (violated G (palette q) p).Adj u v ↔ G.Adj u v ∧
      (p (u,false) = p (v,true) ∨ p (u,true) = p (v,false)) := by
  constructor
  · rintro ⟨h,i,j,e⟩
    refine ⟨h, ?_⟩
    have eq : p (u,i) = p (v,j) := not_not.mp e
    have ne : i ≠ j := fun hij => e (hp ((lift_same G u v i j).mpr ⟨h,hij⟩))
    cases i <;> cases j <;> simp_all
  · rintro ⟨h,e | e⟩
    · exact ⟨h,false,true,fun ne => ne e⟩
    · exact ⟨h,true,false,fun ne => ne e⟩

/- Definitions 3.5 and 4.1, with all finite simple sources quantified. -/
def bspHom (G : SimpleGraph V) (H : Host C) (b : Bool) : Set (V × Bool → C) :=
  {p | p ∈ homSet G H b ∧ (violated G H p).IsBipartite}

def bipartiteSwappingTarget (H : Host C) : Prop :=
  ∀ (U : Type) [Finite U] (G : SimpleGraph U), bspHom G H false = homSet G H false

noncomputable def mark (W : Set V) (v : V) : Bool := by
  classical
  exact decide (v ∈ W)

theorem mark_iff (W : Set V) (v : V) : mark W v = true ↔ v ∈ W := by
  classical
  simp [mark]

theorem mark_of_fun (f : V → Bool) (v : V) : mark {x | f x = true} v = f v := by
  apply Bool.eq_iff_iff.mpr
  exact mark_iff _ _

theorem mark_ext {W X : Set V} (h : ∀ v, mark W v = mark X v) : W = X := by
  ext v
  rw [← mark_iff, ← mark_iff, h]

def cuts (F : SimpleGraph V) (W : Set V) : Prop :=
  ∀ ⦃u v⦄, F.Adj u v → mark W u ≠ mark W v

theorem cuts_iff (F : SimpleGraph V) (W : Set V) :
    cuts F W ↔ ∀ ⦃u v⦄, F.Adj u v → (u ∈ W ↔ v ∉ W) := by
  have key : ∀ a b : Bool, a ≠ b ↔ (a = true ↔ ¬ b = true) := by decide
  simp only [cuts, key, mark_iff]

theorem exists_cut (F : SimpleGraph V) : (∃ W, cuts F W) ↔ F.IsBipartite := by
  constructor
  · rintro ⟨W,h⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => if mark W v then (1 : Fin 2) else 0) ?_⟩
    intro u v huv
    have ne := h huv
    cases hu : mark W u <;> cases hv : mark W v <;> simp_all
  · rintro ⟨c⟩
    refine ⟨{v | c v = 0}, (cuts_iff _ _).mpr ?_⟩
    intro u v huv
    change c u = 0 ↔ ¬ c v = 0
    have ne := c.valid huv
    omega

/- Definition 3.4. W is a subset of the base vertices. -/
noncomputable def flipAt (p : V × Bool → C) (W : Set V) (x : V × Bool) : C :=
  p (x.1, x.2 ^^ mark W x.1)

theorem flipAt_apply (p : V × Bool → C) (W : Set V) (v : V) (i : Bool) :
    flipAt p W (v,i) = if mark W v then p (v,!i) else p (v,i) := by
  change p (v,i ^^ mark W v) = _
  cases h : mark W v <;> cases i <;> rfl

theorem twice_bit : ∀ a b : Bool, ((a ^^ b) ^^ b) = a := by decide

theorem flipAt_twice (p : V × Bool → C) (W : Set V) :
    flipAt (flipAt p W) W = p := by
  funext ⟨v,i⟩
  change p (v, (i ^^ mark W v) ^^ mark W v) = _
  rw [twice_bit]

theorem violated_flipAt (G : SimpleGraph V) (H : Host C) (p : V × Bool → C) (W : Set V) :
    violated G H (flipAt p W) = violated G H p := by
  ext u v
  constructor
  · rintro ⟨h,i,j,e⟩
    exact ⟨h,i ^^ mark W u,j ^^ mark W v,e⟩
  · rintro ⟨h,i,j,e⟩
    refine ⟨h,i ^^ mark W u,j ^^ mark W v,?_⟩
    change ¬ H.edge (p (u, (i ^^ mark W u) ^^ mark W u)) (p (v, (j ^^ mark W v) ^^ mark W v))
    rwa [twice_bit, twice_bit]

/- Lemma 3.8, also proving necessity for every W and both directions. -/
theorem flipAt_iff {G : SimpleGraph V} {H : Host C} {p : V × Bool → C} {b : Bool}
    (hp : p ∈ homSet G H b) (W : Set V) :
    flipAt p W ∈ homSet G H (!b) ↔ cuts (violated G H p) W := by
  constructor
  · rintro hf u v ⟨h,i,j,e⟩ he
    have hn : (i ^^ j) ≠ b := fun hij => e (hp (x := (u,i)) (y := (v,j)) ⟨h,hij⟩)
    have table : ∀ i j a b : Bool, (i ^^ j) ≠ b → ((i ^^ a) ^^ (j ^^ a)) = !b := by decide
    have he' : ((i ^^ mark W u) ^^ (j ^^ mark W v)) = !b := by
      rw [he]
      exact table i j _ b hn
    have h' := hf (x := (u,i ^^ mark W u)) (y := (v,j ^^ mark W v)) ⟨h,he'⟩
    change H.edge (p (u, (i ^^ mark W u) ^^ mark W u)) (p (v, (j ^^ mark W v) ^^ mark W v)) at h'
    rw [twice_bit, twice_bit] at h'
    exact e h'
  · rintro cut ⟨u,i⟩ ⟨v,j⟩ ⟨h,ij⟩
    by_contra e
    have ne := cut (u := u) (v := v) ⟨h,i ^^ mark W u,j ^^ mark W v,e⟩
    have table : ∀ i j a d b : Bool, (i ^^ j) = !b → a ≠ d → ((i ^^ a) ^^ (j ^^ d)) = b := by decide
    exact e (hp (x := (u,i ^^ mark W u)) (y := (v,j ^^ mark W v)) ⟨h,table i j _ _ b ij ne⟩)

theorem can_swap_iff {G : SimpleGraph V} {H : Host C} {p : V × Bool → C} {b : Bool}
    (hp : p ∈ homSet G H b) :
    (∃ W, flipAt p W ∈ homSet G H (!b)) ↔ (violated G H p).IsBipartite := by
  simp only [flipAt_iff hp, exists_cut]

/- Proposition 3.7. For each bipartite violation graph F choose one W_F.
Invariance of the graph guarantees reuse of exactly that choice on return. -/
noncomputable def fixedChoice (F : SimpleGraph V) : Set V := by
  classical
  exact if h : F.IsBipartite then Classical.choose ((exists_cut F).mpr h) else ∅

theorem fixedChoice_spec {F : SimpleGraph V} (h : F.IsBipartite) :
    cuts F (fixedChoice F) := by
  classical
  rw [fixedChoice, dite_eq_left h]
  exact Classical.choose_spec ((exists_cut F).mpr h)

noncomputable def sendBsp (G : SimpleGraph V) (H : Host C) (b : Bool) :
    ↥(bspHom G H b) → ↥(bspHom G H (!b)) := fun p =>
  ⟨flipAt p.1 (fixedChoice (violated G H p.1)),
   (flipAt_iff p.2.1 _).mpr (fixedChoice_spec p.2.2),
   by rw [violated_flipAt]; exact p.2.2⟩

theorem fixedChoice_twice (G : SimpleGraph V) (H : Host C) (p : V × Bool → C) :
    flipAt (flipAt p (fixedChoice (violated G H p)))
      (fixedChoice (violated G H (flipAt p (fixedChoice (violated G H p))))) = p := by
  rw [violated_flipAt, flipAt_twice]

noncomputable def bspSwap (G : SimpleGraph V) (H : Host C) :
    ↥(bspHom G H false) ≃ ↥(bspHom G H true) where
  toFun := sendBsp G H false
  invFun := sendBsp G H true
  left_inv p := Subtype.ext (fixedChoice_twice G H p.1)
  right_inv p := Subtype.ext (fixedChoice_twice G H p.1)

theorem bspSwap_formula (G : SimpleGraph V) (H : Host C) (p : ↥(bspHom G H false)) :
    ((bspSwap G H) p).1 = flipAt p.1 (fixedChoice (violated G H p.1)) := rfl

/- Every fixed bipartite F also gives a bijection between the two fibers
of the violated graph map. It works for each individual cut of F. -/
def exactFiber (G F : SimpleGraph V) (H : Host C) (b : Bool) : Set (V × Bool → C) :=
  {p | p ∈ homSet G H b ∧ violated G H p = F}

noncomputable def sendFiber {G F : SimpleGraph V} {H : Host C} {W : Set V}
    (hw : cuts F W) (b : Bool) (p : ↥(exactFiber G F H b)) : ↥(exactFiber G F H (!b)) :=
  ⟨flipAt p.1 W, (flipAt_iff p.2.1 W).mpr (by rw [p.2.2]; exact hw),
   (violated_flipAt G H p.1 W).trans p.2.2⟩

noncomputable def fiberSwap (G F : SimpleGraph V) (H : Host C) (W : Set V)
    (hw : cuts F W) : ↥(exactFiber G F H false) ≃ ↥(exactFiber G F H true) where
  toFun := sendFiber hw false
  invFun := sendFiber hw true
  left_inv p := Subtype.ext (flipAt_twice p.1 W)
  right_inv p := Subtype.ext (flipAt_twice p.1 W)

/- Definition 4.1 literally has equality of sets. Its operational meaning
now follows in both directions, with no prescribed rule for choosing W. -/
theorem target_iff_every_input (H : Host C) :
    bipartiteSwappingTarget H ↔
      ∀ (U : Type) [Finite U] (G : SimpleGraph U) (p : U × Bool → C),
        p ∈ homSet G H false → ∃ W, flipAt p W ∈ homSet G H true := by
  constructor
  · intro ht U _ G p hp
    apply (can_swap_iff hp).mpr
    have h : p ∈ bspHom G H false := by rwa [ht U G]
    exact h.2
  · intro hs U _ G
    ext p
    exact ⟨fun h => h.1, fun hp => ⟨hp, (can_swap_iff hp).mp (hs U G p hp)⟩⟩

/- Proposition 4.4. On a swapping target, Proposition 3.7
gives an injection on the full source set. -/
theorem injection_by_swaps {H : Host C} (ht : bipartiteSwappingTarget H)
    [Finite V] (G : SimpleGraph V) :
    ∃ f : ↥(homSet G H false) ↪ ↥(homSet G H true),
    ∀ p, (f p).1 = flipAt p.1 (fixedChoice (violated G H p.1)) := by
  let lift : ↥(homSet G H false) → ↥(bspHom G H false) :=
    fun p => ⟨p.1, by rw [ht V G]; exact p.2⟩
  let f : ↥(homSet G H false) → ↥(homSet G H true) :=
    fun p => ⟨(bspSwap G H (lift p)).1, (bspSwap G H (lift p)).2.1⟩
  refine ⟨⟨f, ?_⟩, fun _ => rfl⟩
  intro p p' h
  have same := congrArg Subtype.val h
  have heq : bspSwap G H (lift p) = bspSwap G H (lift p') := Subtype.ext same
  have same' := congrArg Subtype.val ((bspSwap G H).injective heq)
  exact Subtype.ext same'

/- A converse that separates the method from an arbitrary comparison
of cardinalities. The choice of W may even depend on the entire input. -/
theorem target_iff_direct_injection (H : Host C) :
    bipartiteSwappingTarget H ↔
      ∀ (U : Type) [Finite U] (G : SimpleGraph U),
      ∃ f : ↥(homSet G H false) ↪ ↥(homSet G H true),
      ∀ p, ∃ W, (f p).1 = flipAt p.1 W := by
  constructor
  · intro ht U _ G
    obtain ⟨f,hf⟩ := injection_by_swaps ht G
    exact ⟨f,fun p => ⟨_,hf p⟩⟩
  · intro hi
    apply (target_iff_every_input H).mpr
    intro U _ G p hp
    obtain ⟨f,hf⟩ := hi U G
    obtain ⟨W,hW⟩ := hf ⟨p,hp⟩
    exact ⟨W,hW ▸ (f ⟨p,hp⟩).2⟩

/- Count every possible successful subset W. Relative to one cut it is
specified by one bit per connected component, including isolated vertices. -/
theorem changes_constant {F : SimpleGraph V} {W X : Set V}
    (hw : cuts F W) (hx : cuts F X) {u v : V} (p : F.Walk u v) :
    (mark W u ^^ mark X u) = (mark W v ^^ mark X v) := by
  induction p with
  | nil => rfl
  | cons e _ ih =>
    have table : ∀ a b c d : Bool, a ≠ b → c ≠ d → (a ^^ c) = (b ^^ d) := by decide
    exact (table _ _ _ _ (hw e) (hx e)).trans ih

noncomputable def allCuts {F : SimpleGraph V} {W : Set V} (hw : cuts F W) :
    (F.ConnectedComponent → Bool) ≃ {X : Set V // cuts F X} where
  toFun bits := by
    refine ⟨{v | (mark W v ^^ bits (F.connectedComponentMk v)) = true}, ?_⟩
    intro u v h
    have table : ∀ a b c : Bool, a ≠ b → (a ^^ c) ≠ (b ^^ c) := by decide
    rw [mark_of_fun (fun x => mark W x ^^ bits (F.connectedComponentMk x)),
      mark_of_fun (fun x => mark W x ^^ bits (F.connectedComponentMk x)),
      SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h]
    exact table _ _ _ (hw h)
  invFun X := SimpleGraph.ConnectedComponent.lift
    (fun v => mark W v ^^ mark X.1 v) (fun _ _ p _ => changes_constant hw X.2 p)
  left_inv bits := by
    funext c
    refine SimpleGraph.ConnectedComponent.ind (fun v => ?_) c
    change (mark W v ^^ mark {x | (mark W x ^^ bits (F.connectedComponentMk x)) = true} v) = _
    rw [mark_of_fun (fun x => mark W x ^^ bits (F.connectedComponentMk x))]
    exact (show ∀ a b : Bool, (a ^^ (a ^^ b)) = b by decide) _ _
  right_inv X := by
    apply Subtype.ext
    apply mark_ext
    intro v
    change mark {x | (mark W x ^^ (mark W x ^^ mark X.1 x)) = true} v = mark X.1 v
    rw [mark_of_fun (fun x => mark W x ^^ (mark W x ^^ mark X.1 x))]
    exact (show ∀ a b : Bool, (a ^^ (a ^^ b)) = b by decide) _ _

theorem cut_count [Finite V] (F : SimpleGraph V) [Decidable F.IsBipartite] :
    Nat.card {W : Set V // cuts F W} =
      if F.IsBipartite then 2 ^ Nat.card F.ConnectedComponent else 0 := by
  by_cases h : F.IsBipartite
  · obtain ⟨W,hw⟩ := (exists_cut F).mpr h
    rw [ite_eq_left h, Nat.card_congr (allCuts hw).symm, Nat.card_fun]
    simp
  · have : IsEmpty {W : Set V // cuts F W} :=
      ⟨fun w => h ((exists_cut F).mp ⟨w.1,w.2⟩)⟩
    rw [ite_eq_right h, Nat.card_of_isEmpty]

theorem successful_subset_count [Finite V] {G : SimpleGraph V} {H : Host C}
    {p : V × Bool → C} {b : Bool} (hp : p ∈ homSet G H b)
    [Decidable (violated G H p).IsBipartite] :
    Nat.card {W : Set V // flipAt p W ∈ homSet G H (!b)} =
      if (violated G H p).IsBipartite
      then 2 ^ Nat.card (violated G H p).ConnectedComponent else 0 := by
  simp only [flipAt_iff hp]
  exact cut_count _

/- Counting subsets is different from counting output maps. Equal labels
allow a vertex to be included or omitted without changing the output. -/
theorem flipAt_eq_iff (p : V × Bool → C) (W X : Set V) :
    flipAt p W = flipAt p X ↔
      ∀ v, p (v,false) ≠ p (v,true) → mark W v = mark X v := by
  constructor
  · intro h v ne
    have he := congrFun h (v,false)
    rw [flipAt_apply, flipAt_apply] at he
    cases hw : mark W v <;> cases hx : mark X v <;> simp [hw,hx,ne,ne.symm] at he ⊢
  · intro h
    funext ⟨v,i⟩
    rw [flipAt_apply, flipAt_apply]
    by_cases he : p (v,false) = p (v,true)
    · cases i <;> simp [he]
    · rw [h v he]

noncomputable def selectBits (p : V × Bool → C) (W : Set V)
    (bits : {v : V // p (v,false) = p (v,true)} → Bool) (v : V) : Bool := by
  classical
  exact if h : p (v,false) = p (v,true) then bits ⟨v,h⟩ else mark W v

noncomputable def outputFiber (p : V × Bool → C) (W : Set V) :
    ({v : V // p (v,false) = p (v,true)} → Bool) ≃
      {X : Set V // flipAt p X = flipAt p W} where
  toFun bits := by
    refine ⟨{v | selectBits p W bits v = true}, (flipAt_eq_iff _ _ _).mpr ?_⟩
    intro v ne
    rw [mark_of_fun (selectBits p W bits)]
    simp [selectBits,ne]
  invFun X := fun v => mark X.1 v.1
  left_inv bits := by
    funext v
    change mark {x | selectBits p W bits x = true} v.1 = _
    rw [mark_of_fun (selectBits p W bits)]
    simp [selectBits,v.2]
  right_inv X := by
    apply Subtype.ext
    apply mark_ext
    intro v
    change mark {x | selectBits p W (fun t => mark X.1 t.1) x = true} v = _
    rw [mark_of_fun (selectBits p W (fun t => mark X.1 t.1))]
    by_cases he : p (v,false) = p (v,true)
    · simp [selectBits,he]
    · simp [selectBits,he,(flipAt_eq_iff _ _ _).mp X.2 v he]

theorem output_fiber_count [Finite V] (p : V × Bool → C) (W : Set V) :
    Nat.card {X : Set V // flipAt p X = flipAt p W} =
      2 ^ Nat.card {v : V // p (v,false) = p (v,true)} := by
  rw [Nat.card_congr (outputFiber p W).symm, Nat.card_fun]
  simp

/- Example 4.3 on the three-cycle, followed by Zhao §5 on K_q.
For an induced triangle the same witness works inside the larger H. -/
def cyclicPair (f : Fin 3 → C) (x : Fin 3 × Bool) : C :=
  f (if x.2 then x.1 + 1 else x.1)

theorem no_triangle_cut : ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite := by
  intro h
  obtain ⟨W,hw⟩ := (exists_cut _).mpr h
  have step : ∀ a b c : Bool, a ≠ b → b ≠ c → c ≠ a → False := by decide
  exact step (mark W 0) (mark W 1) (mark W 2)
    (hw (show (0 : Fin 3) ≠ 1 by decide)) (hw (show (1 : Fin 3) ≠ 2 by decide))
    (hw (show (2 : Fin 3) ≠ 0 by decide))

theorem induced_triangle_witness (H : Host C) (f : Fin 3 → C)
    (hf : ∀ i j, H.edge (f i) (f j) ↔ i ≠ j) :
    cyclicPair f ∈ homSet ⊤ H false ∧ violated ⊤ H (cyclicPair f) = ⊤ ∧
    ∀ W, flipAt (cyclicPair f) W ∉ homSet ⊤ H true := by
  have hp : cyclicPair f ∈ homSet ⊤ H false := by
    rintro ⟨u,i⟩ ⟨v,j⟩ e
    obtain ⟨huv,rfl⟩ := (lift_same _ u v i j).mp e
    apply (hf _ _).mpr
    cases i
    · exact huv.ne
    · exact fun he => huv.ne (add_right_cancel he)
  have hv : violated ⊤ H (cyclicPair f) = ⊤ := by
    apply le_antisymm (violated_subgraph _ _ _)
    intro u v huv
    have step : ∀ i j : Fin 3, i ≠ j → i + 1 = j ∨ i = j + 1 := by decide
    rcases step u v huv.ne with he | he
    · exact ⟨huv,true,false,fun e => (hf _ _).mp e he⟩
    · exact ⟨huv,false,true,fun e => (hf _ _).mp e he⟩
  refine ⟨hp,hv,?_⟩
  intro W hW
  have hb := (can_swap_iff hp).mp ⟨W,hW⟩
  rw [hv] at hb
  exact no_triangle_cut hb

/- There is a proper coloring of the double cover, even though every
swap of this particular proper pair fails. The base graph is 2-regular. -/
theorem palette_obstruction (q : ℕ) (hq : 3 ≤ q) :
    (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 ∧
    (∃ p, p ∈ homSet (⊤ : SimpleGraph (Fin 3)) (palette q) false ∧
      violated ⊤ (palette q) p = ⊤ ∧
      ∀ W, flipAt p W ∉ homSet ⊤ (palette q) true) ∧
    (homSet (⊤ : SimpleGraph (Fin 3)) (palette q) true).Nonempty := by
  let f : Fin 3 → Fin q := Fin.castLE hq
  have hf : ∀ i j, (palette q).edge (f i) (f j) ↔ i ≠ j := by
    intro i j
    change f i ≠ f j ↔ _
    exact ⟨fun h e => h (congrArg f e), fun h e => h (Fin.ext (congrArg (@Fin.val q) e))⟩
  refine ⟨?_, ⟨cyclicPair f,induced_triangle_witness _ f hf⟩, ?_⟩
  · simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 3))
  · refine ⟨fun x => f (if x.2 then 1 else 0), ?_⟩
    rintro ⟨u,i⟩ ⟨v,j⟩ e
    have hij := ((lift_cross _ u v i j).mp e).2
    apply (hf _ _).mpr
    cases i <;> cases j <;> simp_all

-- [NOTE] Sah et al., arXiv 1805.04021v3, §5.3 p. 12 cite Zhao11.
-- Their L262 refers to Zhao11 for the elaboration of this trick.
-- In Zhao, arXiv 1104.3704, §5 p. 14, the stated reason is that
-- when q ≥ 3, K_q is not a bipartite swapping target.
-- We use the cited Definition 4.1, with Definitions 3.2, 3.4 and 3.5.
-- This precisely obstructs the direct application of Proposition 3.7.
-- The bijections, converses and fiber counts above are supporting results.
-- No claim is made about other methods, asymptotic uses of swaps,
-- or failure of a counting inequality.
def claim_1 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ¬ bipartiteSwappingTarget (palette q)

theorem prove_claim_1 : claim_1 := by
  intro q hq ht
  obtain ⟨_,⟨p,hp,_,bad⟩,_⟩ := palette_obstruction q hq
  obtain ⟨f,hf⟩ := (target_iff_direct_injection _).mp ht (Fin 3) ⊤
  obtain ⟨W,hW⟩ := hf ⟨p,hp⟩
  apply bad W
  change flipAt (⟨p,hp⟩ : ↥(homSet ⊤ (palette q) false)).1 W ∈ _
  rw [← hW]
  exact (f ⟨p,hp⟩).2

end Audit.A10798
