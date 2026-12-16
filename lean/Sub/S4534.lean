import Audit.A4292
import Audit.A4292s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4534

open Audit.A4292.Friedman0405020LateReadback Audit.A4292s21
open scoped ENNReal Classical
open Set Filter
open scoped Topology

variable {V E : Type}

def intoRoads (G : DirectedVLG V E) : Roads V E :=
  ⟨G.origin,G.destination,G.length,G.positive⟩

def intoGraph (G : Roads V E) : DirectedVLG V E :=
  ⟨G.src,G.dst,G.len,G.positive⟩

theorem run_eq (G : DirectedVLG V E) (u v : V) (es : List E) :
    G.isWalk u es v ↔ runs (intoRoads G) u v es := by
  induction es generalizing u with
  | nil => simp [DirectedVLG.isWalk,runs]
  | cons e l ih =>
    rw [DirectedVLG.isWalk,runs,ih]
    rfl

theorem walks_match (G : DirectedVLG V E) (u v : V) (k : ℕ) :
    G.walkCount u v k = walkCount (intoRoads G) u v k := by
  have p : (fun l => G.isWalk u l v ∧ (l.map G.length).sum = k) =
      (fun l => runs (intoRoads G) u v l ∧ walkSize (intoRoads G) l = k) := by
    funext l
    exact propext (and_congr (run_eq G _ _ _) Iff.rfl)
  unfold DirectedVLG.walkCount walkCount
  rw [p]

theorem strong_eq (G : DirectedVLG V E) :
    G.stronglyConnected ↔ strong (intoRoads G) := by
  unfold DirectedVLG.stronglyConnected strong
  simp only [run_eq]

abbrev Loops (G : Roads V E) (v : V) (k : ℕ) :=
  {p : List E // runs G v v p ∧ walkSize G p = k}

theorem run_append {G : Roads V E} {a b c : V} {p q : List E}
    (h : runs G a b p) (g : runs G b c q) : runs G a c (p ++ q) := by
  induction p generalizing a with
  | nil =>
    rw [runs] at h
    exact h.symm ▸ g
  | cons e p ih =>
    rw [runs] at h
    rw [List.cons_append,runs]
    exact ⟨h.1,ih h.2⟩

theorem size_add (G : Roads V E) (p q : List E) :
    walkSize G (p ++ q) = walkSize G p + walkSize G q := by
  simp [walkSize]

def appendLoops (G : Roads V E) (v : V) (m k : ℕ)
    (p : Loops G v m × Loops G v k) : Loops G v (m+k) :=
  ⟨p.1.val ++ p.2.val,run_append p.1.property.1 p.2.property.1,by
    rw [size_add,p.1.property.2,p.2.property.2]⟩

theorem size_zero_nil (G : Roads V E) {p : List E} (h : walkSize G p = 0) : p = [] := by
  cases p with
  | nil => rfl
  | cons x xs =>
    simp only [walkSize,List.map_cons,List.sum_cons] at h
    have := G.positive x
    omega

theorem concat_inj (G : Roads V E) (v : V) (m k : ℕ) :
    Function.Injective (appendLoops G v m k) := by
  rintro ⟨⟨u,_,a⟩,⟨v',_,_⟩⟩ ⟨⟨w,_,b⟩,⟨z,_,_⟩⟩ h
  have e : u ++ v' = w ++ z := congrArg Subtype.val h
  rcases List.append_eq_append_iff.mp e with ⟨r,rfl,rfl⟩ | ⟨r,rfl,rfl⟩
  · rw [size_add,a] at b
    have z0 := size_zero_nil G (p := r) (by omega)
    simp [z0]
  · rw [size_add,b] at a
    have z0 := size_zero_nil G (p := r) (by omega)
    simp [z0]

theorem supermul (G : Roads V E) (v : V) (m k : ℕ) :
    walkCount G v v m * walkCount G v v k ≤ walkCount G v v (m+k) := by
  have le := tsum_comp_le_tsum_of_injective (concat_inj G v m k)
    (fun _ => (1 : ℝ≥0∞))
  have calcSum : (∑' _ : Loops G v m × Loops G v k, (1 : ℝ≥0∞)) =
      walkCount G v v m * walkCount G v v k := by
    rw [tsum_prod (f := fun (_ : Loops G v m) (_ : Loops G v k) => (1 : ℝ≥0∞))]
    change _ = (∑' _ : Loops G v m, (1 : ℝ≥0∞)) * (∑' _ : Loops G v k, (1 : ℝ≥0∞))
    rw [← ENNReal.tsum_mul_right]
    simp only [one_mul]
  exact calcSum.ge.trans le

theorem multiples (G : Roads V E) (v : V) (k : ℕ) :
    ∀ m : ℕ, 0 < m → walkCount G v v k ^ m ≤ walkCount G v v (k*m) := by
  intro m hm
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [pow_succ,Nat.mul_succ]
    exact (mul_le_mul' ih le_rfl).trans (supermul _ _ _ _)

theorem root_identity (G : Roads V E) (v : V) :
    limsup (fun k : ℕ => walkCount G v v k ^ (1 / (k:ℝ))) atTop =
      ⨆ k : ℕ+, walkCount G v v k ^ (1 / (k.val:ℝ)) := by
  apply le_antisymm
  · refine limsup_le_of_le (h := ?_)
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact le_iSup (fun k : ℕ+ => walkCount G v v k ^ (1 / (k.val:ℝ))) ⟨k,hk⟩
  apply iSup_le
  intro k
  refine le_limsup_of_frequently_le ?_
  rw [frequently_atTop]
  intro a
  have pos : 0 < k.val := k.property
  refine ⟨k.val * (a+1),le_trans (Nat.le_succ a) (Nat.le_mul_of_pos_left _ pos),?_⟩
  apply le_trans _ (ENNReal.rpow_le_rpow (multiples G v k.val (a+1) (by omega))
    (show 0 ≤ 1 / ((k.val * (a+1) : ℕ) : ℝ) by positivity))
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  have hp : (0 : ℝ) < k.val := by exact_mod_cast pos
  apply le_of_eq
  congr 1
  push_cast
  field_simp

theorem perron_eq (G : DirectedVLG V E) :
    G.perron = perron (intoRoads G) := by
  unfold DirectedVLG.perron perron
  simp only [walks_match,root_identity]


variable {X Y A B : Type}

def follows (R : X → X → Prop) : X → List X → X → Prop
  | x,[],y => x = y
  | x,z::p,y => R x z ∧ follows R z p y

abbrev Closed (R : X → X → Prop) (w : X → ℕ) (u : X) (k : ℕ) :=
  {p : List X // follows R u p u ∧ (p.map w).sum = k}

noncomputable def rate (R : X → X → Prop) (w : X → ℕ) : ℝ≥0∞ :=
  ⨆ x : X, ⨆ k : ℕ+, (∑' _ : Closed R w x k, (1:ℝ≥0∞)) ^ (1/(k.val:ℝ))

structure Coding (G : Roads V E) (R : V → V → Prop) (w : V → ℕ) : Prop where
  sound : ∀ e, R (G.src e) (G.dst e)
  full : ∀ x y, R x y → ∃ e, G.src e = x ∧ G.dst e = y
  unique : ∀ e f, G.src e = G.src f → G.dst e = G.dst f → e = f
  lengths : (∀ e, G.len e = w (G.src e)) ∨ (∀ e, G.len e = w (G.dst e))

variable {R : V → V → Prop} {w : V → ℕ} {G : Roads V E}

theorem codes_run (m : Coding G R w) {a b} {p : List E} (h : runs G a b p) :
    follows R a (p.map G.dst) b := by
  induction p generalizing a with
  | nil => exact h
  | cons e p ih =>
    obtain ⟨rfl,he⟩ := h
    exact ⟨m.sound e,ih he⟩

theorem length_code (m : Coding G R w) {u} {p : List E} (h : runs G u u p) :
    ((p.map G.dst).map w).sum = walkSize G p := by
  rcases m.lengths with a|a
  · have key {x y} {l : List E} (hl : runs G x y l) :
        ((l.map G.dst).map w).sum + w x = walkSize G l + w y := by
      induction l generalizing x with
      | nil => change x = y at hl;subst x;rfl
      | cons e l ih =>
        obtain ⟨rfl,he⟩ := hl
        have eq := ih he
        simp only [walkSize,List.map_cons,List.sum_cons,a] at eq ⊢
        omega
    exact Nat.add_right_cancel (key h)
  · simp only [walkSize,List.map_map,show G.len = w ∘ G.dst from funext a]

theorem lift_code (m : Coding G R w) {x y} {l : List V} (h : follows R x l y) :
    ∃ p, runs G x y p ∧ p.map G.dst = l := by
  induction l generalizing x with
  | nil => exact ⟨[],h,rfl⟩
  | cons a l ih =>
    obtain ⟨hx,hl⟩ := h
    obtain ⟨p,hp,rfl⟩ := ih hl
    obtain ⟨e,rfl,rfl⟩ := m.full _ _ hx
    exact ⟨e::p,⟨rfl,hp⟩,rfl⟩

theorem code_injective (m : Coding G R w) {a b} {p q : List E}
    (h : runs G a b p) (g : runs G a b q) (e : p.map G.dst = q.map G.dst) : p = q := by
  induction p generalizing q a with
  | nil => simpa using e
  | cons x p ih =>
    cases q with
    | nil => contradiction
    | cons y q =>
      obtain ⟨hy,hq⟩ := List.cons.inj e
      have ex := m.unique x y (h.1.symm.trans g.1) hy
      subst y
      exact congrArg (List.cons x) (ih h.2 g.2 hq)

theorem coding_rate (m : Coding G R w) : perron G = rate R w := by
  unfold perron rate
  apply iSup_congr
  intro x
  rw [root_identity]
  apply iSup_congr
  intro k
  congr 1
  let f : Loops G x k → Closed R w x k := fun p =>
    ⟨p.val.map G.dst,codes_run m p.property.1,(length_code m p.property.1).trans p.property.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q h
      exact Subtype.ext (code_injective m p.property.1 q.property.1 (congrArg Subtype.val h))
    · rintro ⟨l,hl,he⟩
      obtain ⟨p,hp,rfl⟩ := lift_code m hl
      exact ⟨⟨p,hp,(length_code m hp).symm.trans he⟩,rfl⟩
  exact (Equiv.ofBijective f hf).tsum_eq (fun _ => 1)

noncomputable def weight (w : X → ℕ) (S : Set X) (a : Segments w S) : ℕ := if a.1 ∈ S then 1 else w a.1

theorem turns_rate {r : X → X → Prop} {l : X → ℕ} (h : ∀ x, 0 < l x) :
    perron (turns r l) = rate r l := by
  apply coding_rate
  exact ⟨fun a => a.property.1,fun x y e => ⟨⟨(x,y),e,h x⟩,rfl,rfl⟩,
    fun _ _ e f => Subtype.ext (Prod.ext e f),.inl (fun _ => rfl)⟩

theorem split_rate (N : Net X A) (l : A → ℕ) (hl : ∀ a, 0 < l a) (S : Set A) :
    afterSplit N l S = rate (pieceNext N l S) (weight l S) := by
  apply turns_rate
  intro a
  change 0 < weight l S a
  unfold weight
  split
  · decide
  · exact hl _

def network (H : PairedVLG X A) : Net X A := ⟨H.source,H.opposite,H.opposite_involutive⟩

theorem paired_rate (H : PairedVLG X A) :
    H.irreduciblePerron = rate (nextArc (network H)) H.length := by
  rw [PairedVLG.irreduciblePerron,perron_eq]
  apply coding_rate
  exact ⟨fun t => t.property,fun a b e => ⟨⟨(a,b),e⟩,rfl,rfl⟩,
    fun _ _ e f => Subtype.ext (Prod.ext e f),.inr (fun _ => rfl)⟩

structure Portion (R : X → X → Prop) (u : X → ℕ) (S : Y → Y → Prop) (v : Y → ℕ)
    (f : X → Y) : Prop where
  inject : Function.Injective f
  step : ∀ a b, R a b ↔ S (f a) (f b)
  cost : ∀ a, v (f a) = u a

variable {r : X → X → Prop} {l : X → ℕ} {t : Y → Y → Prop} {z : Y → ℕ} {f : X → Y}

theorem Portion.path (h : Portion r l t z f) (a b : X) (p : List X) :
    follows t (f a) (p.map f) (f b) ↔ follows r a p b := by
  induction p generalizing a with
  | nil => exact h.inject.eq_iff
  | cons x p ih => simp only [List.map_cons,follows,←h.step,ih]

theorem Portion.lengths (h : Portion r l t z f) (p : List X) :
    ((p.map f).map z).sum = (p.map l).sum := by
  simp only [List.map_map,Function.comp_def,h.cost]

def carry (h : Portion r l t z f) (a : X) (k : ℕ) : Closed r l a k → Closed t z (f a) k :=
  fun p => ⟨p.val.map f,(h.path _ _ _).mpr p.property.1,(h.lengths _).trans p.property.2⟩

theorem carry_inj (h : Portion r l t z f) (a : X) (k : ℕ) : Function.Injective (carry h a k) :=
  fun _ _ e => Subtype.ext ((List.map_injective_iff.mpr h.inject) (congrArg Subtype.val e))

theorem incl_rate (h : Portion r l t z f) : rate r l ≤ rate t z := by
  apply iSup_le
  intro a
  apply iSup_le
  intro k
  refine le_iSup_of_le (f a) (le_iSup_of_le k ?_)
  exact ENNReal.rpow_le_rpow
    (tsum_comp_le_tsum_of_injective (carry_inj h a k) (fun _ => 1)) (by positivity)

theorem bij_rate (h : Portion r l t z f) (hs : Function.Surjective f) : rate r l = rate t z := by
  let e := Equiv.ofBijective f ⟨h.inject,hs⟩
  refine le_antisymm (incl_rate h) (incl_rate (f:=e.symm) ⟨e.symm.injective,?_,?_⟩)
  · intro a b
    rw [h.step]
    change _ ↔ t (e (e.symm a)) (e (e.symm b))
    simp
  · intro a
    rw [←h.cost]
    exact congrArg z (e.apply_symm_apply a)

theorem sub_count (h : Portion r l t z f) (a : X) (k : ℕ)
    (s : Finset (Closed t z (f a) k)) (hs : ∀ p ∈ s, ∀ x ∈ p.val, x ∈ Set.range f) :
    (∑ _p ∈ s, (1 : ℝ≥0∞)) ≤ ∑' _ : Closed r l a k, (1 : ℝ≥0∞) := by
  have lift (p : ↥s) : ∃ q, carry h a k q = p.val := by
    have e (q : List Y) (hq : ∀ y ∈ q, y ∈ Set.range f) : ∃ m, List.map f m = q := by
      induction q with
      | nil => exact ⟨[],rfl⟩
      | cons y l ih =>
        obtain ⟨x,rfl⟩ := hq y (by simp)
        obtain ⟨m,rfl⟩ := ih (fun i hi => hq _ (List.mem_cons_of_mem _ hi))
        exact ⟨x::m,rfl⟩
    obtain ⟨m,hm⟩ := e _ (hs _ p.property)
    refine ⟨⟨m,(h.path _ _ _).mp ?_,?_⟩,Subtype.ext hm⟩
    · rw [hm];exact p.val.property.1
    · rw [←h.lengths,hm];exact p.val.property.2
  choose g hg using lift
  have inj : Function.Injective g := fun u v e =>
    Subtype.ext ((hg u).symm.trans ((congrArg (carry h a k) e).trans (hg v)))
  rw [←Finset.sum_attach]
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective inj (fun _ => 1))
  exact sum_le_tsum _

theorem local_bound (D : ℝ≥0∞)
    (h : ∀ b : Y, ∀ m : Set Y, m.Countable → ∃ (X : Type) (r : X → X → Prop) (l : X → ℕ)
      (f : X → Y) (a : X), f a = b ∧ m ⊆ Set.range f ∧ Portion r l t z f ∧ rate r l ≤ D) :
    rate t z ≤ D := by
  apply iSup_le
  intro b
  apply iSup_le
  intro k
  have hk : (0:ℝ) < k.val := by exact_mod_cast k.property
  apply (ENNReal.rpow_le_rpow_iff hk).mp
  rw [←ENNReal.rpow_mul,one_div_mul_cancel hk.ne',ENNReal.rpow_one,tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let m := ⋃ p ∈ (s : Set (Closed t z b k)), {y | y ∈ p.val}
  have hm : m.Countable := s.finite_toSet.countable.biUnion
    fun p _ => p.val.finite_toSet.countable
  obtain ⟨X,r,l,f,a,hb,hsub,inc,le⟩ := h b m hm
  have help {x : Y} (u : Finset (Closed t z x k)) (e : f a = x)
      (q : ∀ p ∈ u, ∀ y ∈ p.val, y ∈ Set.range f) :
      (∑ _ ∈ u, (1:ℝ≥0∞)) ≤ D^(k.val:ℝ) := by
    subst x
    apply le_trans (sub_count inc a _ u q)
    have c : (∑' _ : Closed r l a k, (1:ℝ≥0∞))^(1/(k.val:ℝ)) ≤ D :=
      (le_iSup_of_le a (le_iSup_of_le k le_rfl) : _ ≤ rate r l).trans le
    have p := ENNReal.rpow_le_rpow c hk.le
    rw [←ENNReal.rpow_mul,one_div_mul_cancel hk.ne',ENNReal.rpow_one] at p
    exact p
  exact help s hb (fun p hp y hy => hsub (mem_iUnion₂.mpr ⟨p,hp,hy⟩))

def paired (N : Net X A) (u : A → ℕ) (h : ∀ a, 0 < u a ∧ u (N.rev a) = u a) : PairedVLG X A :=
  ⟨⟨N.tail,N.rev,N.back⟩,u,fun a => (h a).1,fun a => (h a).2⟩

def PartialSplit (N : Net X A) (S : Set A) :=
  ∀ a ∈ S, N.rev a ∈ S ∧ N.rev a ≠ a

def preserved (N : Net X A) (u : A → ℕ) (S : Set A) :=
  rate (pieceNext N u S) (weight u S) = rate (nextArc N) u

variable {N : Net X A} {u : A → ℕ} {S : Set A}

theorem match_S (h : PartialSplit N S) (a : A) : N.rev a ∈ S ↔ a ∈ S := by
  exact ⟨fun ha => N.back a ▸ (h _ ha).1,fun ha => (h _ ha).1⟩

def invariant (N : Net X A) (L : Set A) := ∀ a ∈ L, N.rev a ∈ L

theorem enlarge (N : Net X A) (a : A) (m : Set A) (hc : m.Countable) :
    ∃ L : Set A, a ∈ L ∧ m ⊆ L ∧ L.Countable ∧ invariant N L := by
  let B := insert a m
  refine ⟨B ∪ N.rev '' B,Or.inl (mem_insert _ _),
    fun x hx => Or.inl (mem_insert_of_mem a hx),(hc.insert a).union ((hc.insert a).image _),?_⟩
  rintro b (h|⟨y,hy,rfl⟩)
  · exact Or.inr ⟨b,h,rfl⟩
  · rw [N.back];exact .inl hy

variable {L : Set A}
def smaller (h : invariant N L) : Net (N.tail '' L) L where
  tail a := ⟨N.tail a.val,a.val,a.property,rfl⟩
  rev a := ⟨N.rev a.val,h _ a.property⟩
  back a := Subtype.ext (N.back a.val)

theorem small_portion (h : invariant N L) (u : A → ℕ) :
    Portion (nextArc (smaller h)) (u ∘ Subtype.val) (nextArc N) u (@Subtype.val A (· ∈ L)) := by
  refine ⟨Subtype.val_injective,?_,fun _ => rfl⟩
  intro a b
  unfold nextArc
  rw [Subtype.ext_iff,Ne,Subtype.ext_iff]
  rfl

abbrev inside (L S : Set A) := (@Subtype.val A (· ∈ L)) ⁻¹' S

theorem piece_count (u : A → ℕ) (L S : Set A) (a : L) :
    pieces (u ∘ Subtype.val) (inside L S) a = pieces u S a.val := by
  simp [pieces,inside]

def sendPiece (u : A → ℕ) (S L : Set A)
    (p : Segments (u ∘ Subtype.val) (inside L S)) : Segments u S :=
  ⟨p.1.val,⟨p.2.val,by rw [←piece_count u L S p.1];exact p.2.isLt⟩⟩

theorem piece_ext {a b : Segments u S} (h : a.1 = b.1) (e : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  change a = b at h
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext e)

theorem send_exists (u : A → ℕ) (S L : Set A) (p : Segments u S) (hp : p.1 ∈ L) :
    ∃ a, sendPiece u S L a = p := by
  let a : L := ⟨p.1,hp⟩
  exact ⟨⟨a,⟨p.2.val,by rw [piece_count];exact p.2.isLt⟩⟩,piece_ext rfl rfl⟩

theorem pieces_portion (h : invariant N L) (u : A → ℕ) (S : Set A) :
    Portion (pieceNext (smaller h) (u ∘ Subtype.val) (inside L S))
      (weight (u ∘ Subtype.val) (inside L S)) (pieceNext N u S) (weight u S)
      (sendPiece u S L) := by
  refine ⟨?_,?_,?_⟩
  · intro p q he
    exact piece_ext (Subtype.ext (congrArg Sigma.fst he))
      (congrArg (fun x : Segments u S => x.2.val) he)
  · intro p q
    simp only [pieceNext,piece_count,sendPiece,(small_portion h u).step,Subtype.ext_iff]
  · intro p
    by_cases e : p.1.val ∈ S <;> simp [weight,sendPiece,inside,e]

def CountedSplit : Prop :=
  ∀ (X A : Type) [Countable X] [Countable A] (N : Net X A) (u : A → ℕ)
    (_ : ∀ a, 0 < u a ∧ u (N.rev a) = u a) (S : Set A), PartialSplit N S → preserved N u S

theorem using_counted (h : CountedSplit) (hu : ∀ a, 0 < u a ∧ u (N.rev a) = u a)
    (hs : PartialSplit N S) : preserved N u S := by
  have small (L : Set A) (hl : invariant N L) (hc : L.Countable) :
      preserved (smaller hl) (u ∘ Subtype.val) (inside L S) := by
    have va := (hc.image N.tail).to_subtype
    have vb := hc.to_subtype
    apply h _ _ _ _ (fun a => hu a.val)
    intro a ha
    obtain ⟨hr,ne⟩ := hs a.val ha
    exact ⟨hr,fun e => ne (congrArg Subtype.val e)⟩
  apply le_antisymm
  · apply local_bound
    intro a m hc
    obtain ⟨L,ha,hm,hc',hl⟩ := enlarge N a.1 (Sigma.fst '' m) (hc.image _)
    obtain ⟨b,hb⟩ := send_exists u S L a ha
    have z := small L hl hc'
    unfold preserved at z
    exact ⟨_,_,_,_,b,hb,fun p hp => send_exists u S L p (hm ⟨p,hp,rfl⟩),
      pieces_portion hl u S,z.le.trans (incl_rate (small_portion hl u))⟩
  · apply local_bound
    intro a m hc
    obtain ⟨L,ha,hm,hc',hl⟩ := enlarge N a m hc
    have z := small L hl hc'
    unfold preserved at z
    exact ⟨_,_,_,_,⟨a,ha⟩,rfl,fun p hp => ⟨⟨p,hm hp⟩,rfl⟩,
      small_portion hl u,z.ge.trans (incl_rate (pieces_portion hl u S))⟩

theorem including_halves (h : CountedSplit) (hu : ∀ a, 0 < u a ∧ u (N.rev a) = u a)
    (hh : ∀ a, N.rev a = a → u a = 1) : preserved N u Set.univ := by
  let J := {a | N.rev a ≠ a}
  have j : PartialSplit N J := by
    intro a ha
    exact ⟨fun he => ha (N.back.injective he),ha⟩
  have eq (a) : pieces u Set.univ a = pieces u J a := by
    by_cases e : N.rev a = a
    · simp [pieces,J,hh a e]
    · simp [pieces,J,e]
  let f : Segments u Set.univ → Segments u J := fun a =>
    ⟨a.1,⟨a.2.val,by rw [←eq];exact a.2.isLt⟩⟩
  have hf : Portion (pieceNext N u Set.univ) (weight u Set.univ)
      (pieceNext N u J) (weight u J) f := by
    refine ⟨?_,?_,?_⟩
    · intro p q e
      exact piece_ext (congrArg (fun a : Segments u J => a.1) e) (congrArg (fun a : Segments u J => a.2.val) e)
    · intro p q
      simp only [pieceNext,f,eq]
    · intro a
      by_cases e : N.rev a.1 = a.1
      · simp [weight,f,J,hh _ e]
      · simp [weight,f,J,e]
  have surj : Function.Surjective f := by
    intro a
    exact ⟨⟨a.1,⟨a.2.val,by rw [eq];exact a.2.isLt⟩⟩,piece_ext rfl rfl⟩
  exact (bij_rate hf surj).trans (using_counted h hu j)

theorem suppression (H : Net Y B) (_hu : ∀ a, 0 < u a ∧ u (N.rev a) = u a)
    (hh : ∀ a, N.rev a = a → u a = 1) (hs : suppressedFrom H N u) :
    rate (nextArc H) (fun _ => 1) = rate (pieceNext N u Set.univ) (weight u Set.univ) := by
  obtain ⟨_,f,hf⟩ := hs
  apply bij_rate (f:=f) _ f.surjective
  refine ⟨f.injective,?_,fun a => by simp [weight]⟩
  intro a b
  obtain ⟨h,e,hj⟩ := hf a b
  have ne (k : (f a).1 = (f b).1) (l : (f b).2.val = (f a).2.val+1) : H.rev a ≠ b := by
    rintro rfl
    have p := hh _ (e.symm.trans k.symm)
    omega
  have equiv (hi : (f a).2.val+1 = u (f a).1) (hz : (f b).2.val = 0) :
      H.rev a ≠ b ↔ N.rev (f a).1 ≠ (f b).1 := by
    refine not_congr ⟨fun eq => e.symm.trans (congrArg Sigma.fst (congrArg f eq)),?_⟩
    intro k
    exact f.injective (piece_ext (e.trans k) (by omega))
  unfold nextArc pieceNext
  rw [h]
  simp only [pieces,Set.mem_univ,ite_true]
  constructor
  · rintro ⟨h1,h2⟩
    rcases h1 with ⟨hl,hk⟩|⟨hu,hz,hx⟩|he
    · exact .inl ⟨hl,hk⟩
    · exact .inr ⟨hu,hz,hx,(equiv hu hz).mp h2⟩
    · exact (h2 (f.injective he.symm)).elim
  · rintro (⟨hl,hk⟩|⟨hi,hz,hx,hn⟩)
    · exact ⟨.inl ⟨hl,hk⟩,ne hl hk⟩
    · exact ⟨.inr (.inl ⟨hi,hz,hx⟩),(equiv hi hz).mpr hn⟩

theorem from_counted (h : CountedSplit) : Audit.A4292s21.claim_1 := by
  intro X A N u hu
  have he : irValue N u = rate (nextArc N) u := turns_rate (fun a => (hu a).1)
  refine ⟨fun S hs => ?_,?_⟩
  · rw [split_rate N u (fun a => (hu a).1),he]
    exact using_counted h hu hs
  · intro hh
    have e := including_halves (N:=N) (u:=u) h hu hh
    refine ⟨?_,?_⟩
    · rw [split_rate N u (fun a => (hu a).1),he]
      exact e
    · intro Y B H hs
      rw [irValue,turns_rate (fun _ => Nat.one_pos),he]
      exact (suppression H hu hh hs).trans e

structure Data (N : Net X A) (u : A → ℕ) (S : Set A) : Prop where
  len : ∀ a, 0 < u a ∧ u (N.rev a) = u a
  sym : ∀ a, N.rev a ∈ S ↔ a ∈ S
  half : ∀ a, N.rev a = a → pieces u S a = 1

variable (D : Data N u S)
theorem Data.pos (D : Data N u S) (a : A) : 0 < pieces u S a := by
  unfold pieces
  split
  · exact (D.len a).1
  · decide

theorem Data.same (D : Data N u S) (a : A) : pieces u S (N.rev a) = pieces u S a := by
  simp only [pieces,D.sym,(D.len a).2]

noncomputable def oppositePiece (D : Data N u S) (p : Segments u S) : Segments u S :=
  ⟨N.rev p.1,⟨pieces u S p.1 - (p.2.val+1),by rw [D.same];have := p.2.isLt;omega⟩⟩

theorem opposite_twice (p : Segments u S) :
    oppositePiece D (oppositePiece D p) = p := by
  refine piece_ext (N.back _) ?_
  simp only [oppositePiece,D.same]
  have := p.2.isLt;omega

noncomputable def position (N : Net X A) (u : A → ℕ) (S : Set A) (a : A) (i : ℕ) : Set (A × ℕ) :=
  {(a,i),(N.rev a,pieces u S a-i)}

abbrev NewNode (N : Net X A) (u : A → ℕ) (S : Set A) :=
  {C : Set (A × ℕ) // ∃ a i, 0 < i ∧ i < pieces u S a ∧ C = position N u S a i}

abbrev Places (N : Net X A) (u : A → ℕ) (S : Set A) := X ⊕ NewNode N u S

noncomputable def beginning (N : Net X A) (u : A → ℕ) (S : Set A) (p : Segments u S) : Places N u S :=
  if h : p.2.val = 0 then .inl (N.tail p.1) else
    .inr ⟨position N u S p.1 p.2.val,p.1,p.2.val,Nat.pos_of_ne_zero h,p.2.isLt,rfl⟩

theorem places_small [Countable X] [Countable A] (N : Net X A) (u : A → ℕ) (S : Set A) :
    Countable (Places N u S) := by
  have hm : Countable (NewNode N u S) := by
    refine Set.Countable.to_subtype (s:={C : Set (A × ℕ) | ∃ a i, 0 < i ∧ i < pieces u S a ∧ C = position N u S a i}) ?_
    refine (Set.countable_range (fun t : A × ℕ => position N u S t.1 t.2)).mono ?_
    rintro C ⟨a,i,_,_,rfl⟩
    exact ⟨(a,i),rfl⟩
  exact inferInstance

theorem pos_flip (D : Data N u S) (a : A) (i : ℕ) (hi : i < pieces u S a) :
    position N u S (N.rev a) (pieces u S a-i) = position N u S a i := by
  unfold position
  rw [D.same,N.back,Nat.sub_sub_self hi.le,Set.pair_comm]

theorem start_eq (D : Data N u S) {p q : Segments u S} (hp : 0 < p.2.val) :
    beginning N u S p = beginning N u S q ↔
      p = q ∨ (q.1 = N.rev p.1 ∧ q.2.val = pieces u S p.1 - p.2.val) := by
  have h := p.2.isLt
  by_cases hq : q.2.val = 0
  · simp [beginning,hp.ne',hq]
    exact ⟨fun e => hp.ne' ((congrArg (fun z : Segments u S => z.2.val) e).trans hq),
      fun _ => by omega⟩
  · simp only [beginning,dite_eq_right hp.ne',dite_eq_right hq,Sum.inr.injEq,Subtype.mk.injEq]
    constructor
    · intro e
      have m : (q.1,q.2.val) ∈ position N u S p.1 p.2.val := by rw [e];simp [position]
      rcases m with t|t
      · exact .inl (piece_ext (congrArg Prod.fst t.symm) (congrArg Prod.snd t.symm))
      · exact .inr (Prod.mk.inj t)
    · rintro (rfl|⟨a,b⟩)
      · rfl
      · rw [b,a,pos_flip D _ _ h]

noncomputable def unfolded (D : Data N u S) : PairedVLG (Places N u S) (Segments u S) where
  source := beginning N u S
  opposite := oppositePiece D
  opposite_involutive := opposite_twice D
  length := weight u S
  positive a := by
    unfold weight
    split
    · decide
    · exact (D.len _).1
  pairedLength a := by simp only [weight,oppositePiece,D.sym,(D.len a.1).2]

theorem segment_turn (p q : Segments u S) :
    nextArc (network (unfolded D)) p q ↔ pieceNext N u S p q := by
  change (beginning N u S (oppositePiece D p) = beginning N u S q ∧ oppositePiece D p ≠ q) ↔ _
  have bound := p.2.isLt
  by_cases hi : p.2.val + 1 = pieces u S p.1
  · have end0 : (oppositePiece D p).2.val = 0 := by simp only [oppositePiece];omega
    have h0 : beginning N u S (oppositePiece D p) = .inl (head N p.1) := by
      rw [beginning,dite_eq_left end0]
      rfl
    have ne : ¬ (p.1 = q.1 ∧ q.2.val = p.2.val + 1) := by
      rintro ⟨e,hi'⟩
      have hq := q.2.isLt
      have eq := congrArg (pieces u S) e
      omega
    rw [pieceNext,or_iff_right ne,and_iff_right hi,h0]
    by_cases hz : q.2.val = 0
    · have eq : oppositePiece D p ≠ q ↔ N.rev p.1 ≠ q.1 :=
        not_congr ⟨fun e => congrArg Sigma.fst e,fun e => piece_ext e (end0.trans hz.symm)⟩
      simp [beginning,hz,eq,nextArc]
    · simp [beginning,hz]
  · have hp : 0 < (oppositePiece D p).2.val := by simp only [oppositePiece];omega
    rw [start_eq D hp,pieceNext]
    simp only [oppositePiece,D.same,N.back p.1,hi,false_and,or_false]
    constructor
    · rintro ⟨h1|⟨h1,h2⟩,h3⟩
      · contradiction
      · exact ⟨h1.symm,by omega⟩
    · rintro ⟨e,h⟩
      refine ⟨.inr ⟨e.symm,by omega⟩,?_⟩
      intro he
      have ex : N.rev p.1 = q.1 := congrArg (fun z : Segments u S => z.1) he
      have := D.half _ (ex.trans e.symm)
      omega

noncomputable def sequenceOf (u : A → ℕ) (S : Set A) (a : A) : List (Segments u S) :=
  List.ofFn (fun i => ⟨a,i⟩)

theorem seq_size (a : A) : (sequenceOf u S a).length = pieces u S a := List.length_ofFn

theorem seq_entry (a : A) (i : ℕ) (hi : i < (sequenceOf u S a).length) :
    (sequenceOf u S a)[i] = (⟨a,⟨i,by rwa [seq_size] at hi⟩⟩ : Segments u S) :=
  List.getElem_ofFn _

theorem seq_opposite (a : A) :
    sequenceOf u S (N.rev a) = ((sequenceOf u S a).map (oppositePiece D)).reverse := by
  apply List.ext_getElem
  · rw [List.length_reverse,List.length_map,seq_size,seq_size,D.same]
  · intro i h1 h2
    rw [List.getElem_reverse,List.getElem_map,seq_entry,seq_entry]
    refine piece_ext rfl ?_
    simp only [oppositePiece,List.length_map,seq_size]
    rw [seq_size,D.same] at h1
    omega

theorem seq_reduced (a : A) : reduced (unfolded D).toPairedGraph (sequenceOf u S a) := by
  apply List.isChain_iff_getElem.mpr
  intro i hi
  rw [seq_entry,seq_entry]
  rw [seq_size] at hi
  exact (segment_turn D ⟨a,⟨i,by omega⟩⟩ ⟨a,⟨i+1,hi⟩⟩).mpr (.inl ⟨rfl,rfl⟩)

theorem chain_walk (H : PairedVLG X A) (p : List A) (h : p ≠ []) (r : reduced H.toPairedGraph p) :
    H.directed.isWalk (H.source (p.head h)) p (H.toPairedGraph.target (p.getLast h)) := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    cases p with
    | nil => exact ⟨rfl,rfl⟩
    | cons b p =>
      have z := (List.isChain_cons_cons.mp r).1.1
      refine ⟨rfl,?_⟩
      rw [List.getLast_cons_cons]
      change H.directed.isWalk (H.toPairedGraph.target a) (b::p) _
      rw [z]
      exact ih (List.cons_ne_nil _ _) r.tail

theorem seq_walk (a : A) : (unfolded D).directed.isWalk (.inl (N.tail a)) (sequenceOf u S a)
    (.inl (head N a)) := by
  have h : sequenceOf u S a ≠ [] := List.length_pos_iff.mp (by rw [seq_size];exact D.pos a)
  have z := chain_walk (unfolded D) _ h (seq_reduced D a)
  rw [List.head_eq_getElem,List.getLast_eq_getElem,seq_entry,seq_entry] at z
  have end0 (i : Fin (pieces u S a)) (e : i.val = (sequenceOf u S a).length - 1) :
      (unfolded D).toPairedGraph.target ⟨a,i⟩ = Sum.inl (head N a) := by
    have hz : (oppositePiece D ⟨a,i⟩).2.val = 0 := by
      simp only [oppositePiece]
      rw [seq_size] at e
      omega
    change beginning N u S (oppositePiece D ⟨a,i⟩) = _
    rw [beginning,dite_eq_left hz]
    rfl
  rw [end0 _ rfl] at z
  exact z

theorem seq_unique (p : Segments u S) :
    ∃! q : Σ a : A, Fin (sequenceOf u S a).length, (sequenceOf u S q.1).get q.2 = p := by
  rcases p with ⟨a,i⟩
  refine ⟨⟨a,⟨i.val,by rw [seq_size];exact i.isLt⟩⟩,?_,?_⟩
  · change (sequenceOf u S a)[i.val]'_ = _
    rw [seq_entry]
  · rintro ⟨b,j⟩ h
    change (sequenceOf u S b)[j.val]'_ = _ at h
    rw [seq_entry] at h
    have he : b = a := congrArg Sigma.fst h
    subst b
    have e : j.val = i.val := congrArg (fun z : Segments u S => z.2.val) h
    exact congrArg (Sigma.mk a) (Fin.ext e)

theorem seq_sum (a : A) : ((sequenceOf u S a).map (weight u S)).sum = u a := by
  unfold sequenceOf
  rw [List.map_ofFn,List.sum_ofFn]
  have h : (weight u S ∘ fun i => (⟨a,i⟩ : Segments u S)) =
      (fun _ : Fin (pieces u S a) => if a ∈ S then 1 else u a) := rfl
  rw [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  by_cases e : a ∈ S <;> simp [pieces,e]

theorem interior_deg (D : Data N u S) (p : Segments u S) (hp : 0 < p.2.val) :
    beginning N u S p ∉ Set.range (Function.Embedding.inl : X ↪ Places N u S) ∧
    Finite {b : Segments u S // beginning N u S b = beginning N u S p} ∧
    Nat.card {b : Segments u S // beginning N u S b = beginning N u S p} = 2 := by
  let b : Segments u S :=
    ⟨N.rev p.1,⟨pieces u S p.1 - p.2.val,by rw [D.same];have := p.2.isLt;omega⟩⟩
  have h : p ≠ b := by
    intro e
    have u' : p.1 = N.rev p.1 := congrArg Sigma.fst e
    have := D.half p.1 u'.symm
    have := p.2.isLt
    omega
  have eq : {q : Segments u S | beginning N u S q = beginning N u S p} = {p,b} := by
    ext q
    rw [mem_ofPred_eq,eq_comm,start_eq D hp,Set.mem_insert_iff,Set.mem_singleton_iff]
    exact or_congr eq_comm ⟨fun ⟨a,i⟩ => piece_ext a i,fun e => by subst q;exact ⟨rfl,rfl⟩⟩
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,e⟩
    change Sum.inl x = beginning N u S p at e
    rw [beginning,dite_eq_right hp.ne'] at e
    contradiction
  · exact Set.Finite.to_subtype (s:={q : Segments u S | beginning N u S q = beginning N u S p})
      (by rw [eq];exact (Set.finite_singleton b).insert p)
  · change Nat.card ↥{q : Segments u S | beginning N u S q = beginning N u S p} = 2
    rw [eq,Nat.card_coe_set_eq,Set.ncard_pair h]

theorem realization (h : PartialSplit N S) :
    isSubdivision (paired N u D.len) (unfolded D) S := by
  refine ⟨h,Function.Embedding.inl,sequenceOf u S,?_,?_,?_,seq_unique,?_,?_⟩
  · intro a
    exact ⟨List.length_pos_iff.mp (by rw [seq_size];exact D.pos a),seq_walk D a,
      seq_reduced D a,seq_opposite D a,seq_sum a⟩
  · intro a ha
    refine ⟨by rw [seq_size];exact (show pieces u S a = u a by simp [pieces,ha]),?_⟩
    intro b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hb
    rw [seq_entry]
    change (if a ∈ S then 1 else u a) = 1
    simp [ha]
  · intro a ha
    simp [seq_size,pieces,ha]
  · intro a b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hb
    rw [List.getElem_tail,seq_entry]
    exact interior_deg D ⟨a,⟨i+1,by rw [List.length_tail,seq_size] at hi;omega⟩⟩ (Nat.succ_pos i)
  · rintro (x|⟨_,a,i,hi,hil,rfl⟩)
    · exact .inl ⟨x,rfl⟩
    · right
      let p : Segments u S := ⟨a,⟨i,hil⟩⟩
      refine ⟨a,p,?_,?_⟩
      · refine List.mem_iff_getElem.mpr ⟨i-1,by rw [List.length_tail,seq_size];omega,?_⟩
        rw [List.getElem_tail,seq_entry]
        exact piece_ext rfl (Nat.sub_add_cancel hi)
      · change beginning N u S p = _
        rw [beginning,dite_eq_right (show p.2.val ≠ 0 from hi.ne')]

theorem forward (h : Audit.A4292.claim_21) : CountedSplit := by
  intro X A _ _ N u hu S hs
  let D : Data N u S :=
    ⟨hu,match_S hs,fun a he => by
      have na : a ∉ S := fun ha => (hs a ha).2 he
      simp [pieces,na]⟩
  have cw := places_small N u S
  have e := (h _ _ _ _ (paired N u hu) (unfolded D)).1 S (realization D hs)
  rw [paired_rate,paired_rate] at e
  have step : nextArc (network (unfolded D)) = pieceNext N u S :=
    funext fun x => funext fun y => propext (segment_turn D x y)
  rw [step] at e
  exact e.symm

theorem reverse_one (h : Audit.A4292s21.claim_1) (G : PairedVLG X A) (H : PairedVLG Y B)
    (T : Set A) (hs : isSubdivision G H T) : G.irreduciblePerron = H.irreduciblePerron := by
  obtain ⟨sel,embed,path,hw,splitOn,splitOff,unique,insideDeg,_⟩ := hs
  have v := (h X A (network G) G.length (fun a => ⟨G.positive a,G.pairedLength a⟩)).1 T sel
  rw [split_rate _ _ G.positive,irValue,turns_rate G.positive] at v
  rw [paired_rate,paired_rate,← v]
  have len (a : A) : (path a).length = pieces G.length T a := by
    unfold pieces
    split
    · exact (splitOn a ‹_›).1
    · exact splitOff a ‹_›
  have pos (a : A) : 0 < (path a).length := List.length_pos_iff.mpr (hw a).1
  have bij : Function.Bijective (pathArc37 path) :=
    ⟨fun i j e => (unique _).unique (show (path i.1).get i.2 = pathArc37 path i from rfl) e.symm,
     fun b => (unique b).exists⟩
  let index : Segments G.length T → PathPos37 path := fun p =>
    ⟨p.1,⟨p.2.val,by rw [len];exact p.2.isLt⟩⟩
  have ix : Function.Bijective index := by
    constructor
    · exact fun _ _ e => piece_ext (congrArg (fun x : PathPos37 path => x.1) e)
        (congrArg (fun x : PathPos37 path => x.2.val) e)
    · rintro ⟨a,i⟩
      exact ⟨⟨a,⟨i.val,by rw [← len];exact i.isLt⟩⟩,rfl⟩
  let f := pathArc37 path ∘ index
  apply bij_rate (f:=f) _ (bij.2.comp ix.2)
  refine ⟨bij.1.comp ix.1,?_,?_⟩
  case refine_2 =>
    intro p
    rw [weight]
    split
    · exact (splitOn p.1 ‹_›).2 _ (List.get_mem _ (index p).2)
    · have sm := (hw p.1).2.2.2.2
      have ne := splitOff p.1 ‹_›
      change H.length ((path p.1).get (index p).2) = _
      rw [← sm]
      suffices ∀ l : List B, l.length = 1 → ∀ i, H.length (l.get i) = (l.map H.length).sum from
        this _ ne _
      intro l hl i
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hl
      simp
  intro p q

  have ip := p.2.isLt
  by_cases hi : p.2.val + 1 < pieces G.length T p.1
  · let r : Segments G.length T := ⟨p.1,⟨p.2.val + 1,hi⟩⟩
    have ht : H.source (H.opposite (f p)) = H.source (f r) ∧ H.opposite (f p) ≠ f r := by
      have chain := (hw p.1).2.2.1
      rw [reduced,List.isChain_iff_getElem] at chain
      exact chain p.2.val (by rw [len];exact hi)
    rw [pieceNext,or_iff_left (fun e => hi.ne e.1)]
    constructor
    · rintro ⟨he,eq⟩
      have rq : r = q := piece_ext he eq.symm
      rw [← rq]
      exact ht
    · rintro ⟨he,ne⟩
      have hm : f r ∈ (path p.1).tail := pathTailMem37 (index r).2 (Nat.succ_ne_zero _)
      obtain ⟨_,fin,deg⟩ := insideDeg p.1 _ hm
      let a : {b : B // H.source b = H.source (f r)} := ⟨H.opposite (f p),ht.1⟩
      let b : {b : B // H.source b = H.source (f r)} := ⟨f r,rfl⟩
      let c : {b : B // H.source b = H.source (f r)} := ⟨f q,he.symm.trans ht.1⟩
      have ab : a ≠ b := fun e => ht.2 (congrArg Subtype.val e)
      rcases cardTwoForces37 deg ab (x:=c) with e|e
      · exact (ne (congrArg Subtype.val e.symm)).elim
      · have qr : q = r := ix.1 (bij.1 (congrArg Subtype.val e))
        rw [qr]
        exact ⟨rfl,rfl⟩
  have il : p.2.val + 1 = pieces G.length T p.1 := by omega
  have falseLeft : ¬(p.1 = q.1 ∧ q.2.val = p.2.val + 1) := by
    rintro ⟨he,eq⟩
    have iq := q.2.isLt
    rw [eq,il,he] at iq
    exact lt_irrefl _ iq
  rw [pieceNext,or_iff_right falseLeft,and_iff_right il]
  have last : index p = ⟨p.1,⟨(path p.1).length-1,by rw [len];omega⟩⟩ :=
    congrArg (Sigma.mk p.1) (Fin.ext (show p.2.val = (path p.1).length - 1 by rw [len];omega))
  have target : H.source (H.opposite (f p)) = embed (G.source (G.opposite p.1)) := by
    rw [show f p = pathArc37 path (index p) from rfl,last]
    exact pathEnd37 H.directed (hw p.1).2.1 (pos p.1)
  have first (hq : q.2.val = 0) : index q = ⟨q.1,⟨0,pos q.1⟩⟩ :=
    congrArg (Sigma.mk q.1) (Fin.ext hq)
  have start (hq : q.2.val = 0) : H.source (f q) = embed (G.source q.1) := by
    rw [show f q = pathArc37 path (index q) from rfl,first hq]
    exact pathStart37 H.directed (hw q.1).2.1 (pos q.1)
  have rev : H.opposite (f p) = pathArc37 path ⟨G.opposite p.1,⟨0,pos _⟩⟩ := by
    rw [show f p = pathArc37 path (index p) from rfl,last]
    exact invPathLast37 G H path (fun a => (hw a).2.2.2.1) pos p.1
  constructor
  · rintro ⟨hq,e,ne⟩
    refine ⟨target.trans ((congrArg embed e).trans (start hq).symm),?_⟩
    change H.opposite (f p) ≠ pathArc37 path (index q)
    rw [rev]
    exact fun he => ne (congrArg (fun x : PathPos37 path => x.1) (bij.1 he))
  · rintro ⟨e,ne⟩
    have hq : q.2.val = 0 := by
      by_contra hn
      have hn' : f q ∈ (path q.1).tail := pathTailMem37 (index q).2 hn
      exact (insideDeg q.1 _ hn').1 ⟨_,target.symm.trans e⟩
    refine ⟨hq,embed.injective (target.symm.trans (e.trans (start hq))),?_⟩
    change G.opposite p.1 ≠ q.1
    intro bad
    apply ne
    change H.opposite (f p) = pathArc37 path (index q)
    rw [rev,first hq,bad]

theorem solution : Audit.A4292.claim_21 ↔ Audit.A4292s21.claim_1 := by
  refine ⟨fun h => from_counted (forward h),?_⟩
  intro h X A Y B _ _ _ _ G H
  exact ⟨reverse_one h G H,fun S hs => (reverse_one h H G S hs).symm⟩

end Sub.S4534
