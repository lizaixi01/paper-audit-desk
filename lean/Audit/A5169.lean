import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169

def related {L : Type} [LE L] (x y : L) : Prop := x ≤ y ∨ y ≤ x

def regOp {L : Type} [LE L] (U : L → L → L) : Prop :=
  (∀ x y, U x y = U y x) ∧ (∀ x y z, U (U x y) z = U x (U y z)) ∧
  (∀ x y z, x ≤ y → U x z ≤ U y z) ∧ (∀ x y z, x ≤ y → U z x ≤ U z y)

def uniAt {L : Type} [LE L] (U : L → L → L) (e : L) : Prop :=
  regOp U ∧ ∀ x, U e x = x ∧ U x e = x

def nullAt {L : Type} [Lattice L] [BoundedOrder L] (U : L → L → L) (a : L) : Prop :=
  regOp U ∧ (∀ x, x ≤ a → U x ⊥ = x) ∧ ∀ x, a ≤ x → U x ⊤ = x

def twoAt {L : Type} [LE L] (U : L → L → L) (b a c : L) : Prop :=
  regOp U ∧ b ≤ a ∧ a ≤ c ∧ (∀ x, x ≤ a → U b x = x) ∧ ∀ x, a ≤ x → U c x = x

def uniNullAt {L : Type} [Lattice L] [BoundedOrder L] (U : L → L → L) (e a : L) : Prop :=
  regOp U ∧ e < a ∧ (∀ x, x ≤ a → U e x = x) ∧ ∀ x, a ≤ x → U x ⊤ = x

def nullUniAt {L : Type} [Lattice L] [BoundedOrder L] (U : L → L → L) (a e : L) : Prop :=
  regOp U ∧ a < e ∧ (∀ x, x ≤ a → U x ⊥ = x) ∧ ∀ x, a ≤ x → U e x = x

def rightIdAt {L : Type} [LE L] (U : L → L → L) (e : L) : Prop :=
  regOp U ∧ ∀ x, U x e = x

theorem rightId_iff_uniAt {L : Type} [LE L] (U : L → L → L) (e : L) :
    rightIdAt U e ↔ uniAt U e :=
  ⟨fun h ↦ ⟨h.1, fun x ↦ ⟨(h.1.1 e x).trans (h.2 x), h.2 x⟩⟩,
   fun h ↦ ⟨h.1, fun x ↦ (h.2 x).2⟩⟩

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (U : L → L → L),
    (rightIdAt U ⊤ ↔ uniAt U ⊤) ∧ (rightIdAt U ⊥ ↔ uniAt U ⊥)

theorem prove_claim_1 : claim_1 :=
  fun _ _ _ U ↦ ⟨rightId_iff_uniAt U ⊤, rightId_iff_uniAt U ⊥⟩

def claim_2 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (U : L → L → L),
    (rightIdAt U ⊤ ↔ nullAt U ⊥) ∧ (rightIdAt U ⊥ ↔ nullAt U ⊤)

theorem prove_claim_2 : claim_2 := by
  intro L _ _ U
  constructor
  · refine ⟨fun h ↦ ⟨h.1, ?_, fun x _ ↦ h.2 x⟩, fun h ↦ ⟨h.1, fun x ↦ h.2.2 x bot_le⟩⟩
    intro x hx
    rw [le_bot_iff.mp hx]
    exact le_bot_iff.mp ((h.1.2.2.2 ⊥ ⊤ ⊥ bot_le).trans_eq (h.2 ⊥))
  · refine ⟨fun h ↦ ⟨h.1, fun x _ ↦ h.2 x, ?_⟩, fun h ↦ ⟨h.1, fun x ↦ h.2.1 x le_top⟩⟩
    intro x hx
    rw [top_le_iff.mp hx]
    exact top_le_iff.mp ((h.2 ⊤).symm.trans_le (h.1.2.2.2 ⊥ ⊤ ⊤ bot_le))

def properPart (A : Set EReal) (x a : EReal) : Prop :=
  x ∈ A ∧ a ∈ A ∧ x ≠ 0 ∧ a ≠ 0 ∧ ∃ b ∈ A, x = a + b ∧ 0 < a * b

def claim_3 : Prop :=
  ∀ (A : Set EReal), 0 ∈ A → ∀ x ∈ A, x = 0 → ¬ ∃ a, properPart A x a

theorem prove_claim_3 : claim_3 := by
  rintro A _ x _ rfl ⟨a, h⟩
  exact h.2.2.1 rfl

def claim_4 : Prop :=
  ∀ (A : Set EReal), 0 ∈ A → ∀ x ∈ A, x ≠ 0 → properPart A x x

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  obtain ⟨_, _, _, _, b, hb, eq, hp⟩ := h {0, 1} (by simp) 1 (by simp) one_ne_zero
  rcases (show b = 0 ∨ b = 1 by simpa using hb) with rfl | rfl
  · simp at hp
  · have ht : ((1 : ℝ) : EReal) = ((1 + 1 : ℝ) : EReal) := by simpa using eq
    rw [EReal.coe_eq_coe_iff] at ht
    norm_num at ht

def claim_5 : Prop :=
  ∀ (A : Set EReal), 0 ∈ A → ∀ x ∈ A, x ≠ 0 → ∀ a, properPart A x a → 0 < x * a

theorem prove_claim_5 : claim_5 := by
  rintro A _ x _ _ a ⟨_, _, _, _, b, _, rfl, hp⟩
  rw [EReal.mul_pos_iff] at hp ⊢
  rcases hp with ⟨h, k⟩ | ⟨h, k⟩
  · exact Or.inl ⟨EReal.add_pos h k, h⟩
  · exact Or.inr ⟨lt_of_le_of_lt (add_le_of_nonpos_right k.le) h, h⟩

theorem regularInf {L : Type} [Lattice L] : regOp (fun x y : L ↦ x ⊓ y) :=
  ⟨inf_comm, inf_assoc, fun _ _ _ h ↦ inf_le_inf_right _ h,
    fun _ _ _ h ↦ inf_le_inf_left _ h⟩

theorem regularSup {L : Type} [Lattice L] : regOp (fun x y : L ↦ x ⊔ y) :=
  ⟨sup_comm, sup_assoc, fun _ _ _ h ↦ sup_le_sup_right h _,
    fun _ _ _ h ↦ sup_le_sup_left h _⟩

def claim_6 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (U : L → L → L) (b a : L),
    twoAt U b a ⊤ → ∃ e v, uniNullAt U e v

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  obtain ⟨e, v, _, he, hn, _⟩ := h Bool (fun x y ↦ x ⊓ y) ⊤ ⊤
    ⟨regularInf, le_rfl, le_rfl, fun x _ ↦ top_inf_eq x, fun x _ ↦ top_inf_eq x⟩
  exact he.ne ((inf_eq_left.mpr he.le).symm.trans (hn v le_rfl))

def claim_7 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (U : L → L → L) (a c : L),
    twoAt U ⊥ a c → ∃ v e, nullUniAt U v e

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  obtain ⟨v, e, _, he, _, hn⟩ := h Bool (fun x y ↦ x ⊔ y) ⊥ ⊥
    ⟨regularSup, le_rfl, le_rfl, fun x _ ↦ bot_sup_eq x, fun x _ ↦ bot_sup_eq x⟩
  exact he.ne ((hn v le_rfl).symm.trans (sup_eq_left.mpr he.le))

def claim_8 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (U : L → L → L) (b a c : L),
    twoAt U b a c → a = ⊤ ∨ a = ⊥ → ∃ e, uniAt U e

theorem prove_claim_8 : claim_8 := by
  rintro L _ _ U b a c ⟨h, _, _, hu, hv⟩ (rfl | rfl)
  · exact ⟨b, h, fun x ↦ ⟨hu x le_top, (h.1 x b).trans (hu x le_top)⟩⟩
  · exact ⟨c, h, fun x ↦ ⟨hv x bot_le, (h.1 x c).trans (hv x bot_le)⟩⟩

def claim_9 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (U : L → L → L) (a : L),
    twoAt U ⊥ a ⊤ → nullAt U a

theorem prove_claim_9 : claim_9 := by
  rintro L _ _ U a ⟨h, _, _, hu, hv⟩
  exact ⟨h, fun x hx ↦ (h.1 x ⊥).trans (hu x hx), fun x hx ↦ (h.1 x ⊤).trans (hv x hx)⟩

def claim_10 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (f : L → EReal) (x y a : L),
    Function.Injective f → Monotone f → x ≤ y → f x ≤ f y → f y ≤ f a →
    ¬ related x a → ¬ related y a

theorem prove_claim_10 : claim_10 := by
  rintro L _ _ f x y a hi hm h _ hf hx (ha | ha)
  · exact hx (.inl (h.trans ha))
  · exact hx (.inl (h.trans_eq (hi (le_antisymm hf (hm ha)))))

def upInv {L : Type} [Lattice L] (f : L → EReal) (r : EReal → L) : Prop :=
  Function.LeftInverse r f ∧ ∀ t, t ∉ Set.range f → IsGLB {x | t < f x} (r t)

def downInv {L : Type} [Lattice L] (f : L → EReal) (r : EReal → L) : Prop :=
  Function.LeftInverse r f ∧ ∀ t, t ∉ Set.range f → IsLUB {x | t < f x} (r t)

theorem hasBothInverses {L : Type} [CompleteLattice L] {f : L → EReal}
    (hi : Function.Injective f) : (∃ r, upInv f r) ∧ ∃ r, downInv f r := by
  classical
  constructor
  · refine ⟨fun t ↦ if ht : ∃ y, f y = t then Classical.choose ht else sInf {x | t < f x},
      ?_, ?_⟩
    · intro x
      have hx : ∃ y, f y = f x := ⟨x, rfl⟩
      simp only [dite_eq_left hx]
      exact hi (Classical.choose_spec hx)
    · intro t ht
      change ¬ ∃ x, f x = t at ht
      simp only [dite_eq_right ht]
      exact isGLB_sInf _
  · refine ⟨fun t ↦ if ht : ∃ y, f y = t then Classical.choose ht else sSup {x | t < f x},
      ?_, ?_⟩
    · intro x
      have hx : ∃ y, f y = f x := ⟨x, rfl⟩
      simp only [dite_eq_left hx]
      exact hi (Classical.choose_spec hx)
    · intro t ht
      change ¬ ∃ x, f x = t at ht
      simp only [dite_eq_right ht]
      exact isLUB_sSup _

def inUp (v t : EReal) : Prop := 0 ≤ t ∧ t ≤ v

def inDown (v t : EReal) : Prop := v ≤ t ∧ t ≤ 0

def pairUp (v x y : EReal) : Prop :=
  (inUp v x ∧ inUp v y) ∨ (x ≤ 0 ∧ y ≤ 0)

def pairDown (v x y : EReal) : Prop :=
  (inDown v x ∧ inDown v y) ∨ (0 ≤ x ∧ 0 ≤ y)

def upClosure {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (a : L) : Prop :=
  ∀ x y, pairUp (f a) (f x) (f y) →
    min (f x + f y) (f a) ∈ Set.range f ∨ min (f x + f y) (f a) < f ⊥

def downClosure {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (a : L) : Prop :=
  ∀ x y, pairDown (f a) (f x) (f y) →
    max (f x + f y) (f a) ∈ Set.range f ∨ f ⊥ < max (f x + f y) (f a)

def commonTest {L : Type} [LE L] (f : L → EReal) (D : EReal → EReal → Prop) : Prop :=
  ∀ x y, D (f x) (f y) → (∃ z, properPart (Set.range f) (f x) (f z) ∧
    properPart (Set.range f) (f y) (f z)) → related x y

def upCross {L : Type} [LT L] (f : L → EReal) (b a : L) [LE L] : Prop :=
  ∀ x y, f x < 0 → 0 < f y → f y ≤ f a → x < b → related x y

def downCross {L : Type} [LT L] (f : L → EReal) (b a : L) [LE L] : Prop :=
  ∀ x y, f a ≤ f x → f x < 0 → 0 < f y → b < y → related x y

def upCmp {L : Type} [LE L] (f : L → EReal) (a : L) : Prop :=
  ∀ x y, (f a ≤ f x ∧ f x < f y) ∨ (f x < 0 ∧ 0 < f a ∧ f a ≤ f y) → related x y

def downCmp {L : Type} [LE L] (f : L → EReal) (a : L) : Prop :=
  ∀ x y, (f x ≤ f a ∧ f y < f x) ∨ (f x ≤ f a ∧ f a < 0 ∧ 0 < f y) → related x y

def upSumCmp {L : Type} [LE L] (f : L → EReal) (a : L) : Prop :=
  ∀ x y, 0 < f x → f x < f a → 0 < f y → f y < f a → 0 < f x + f y →
    f x + f y ≤ f a → ∀ z, f z = f x + f y → related z a

def downSumCmp {L : Type} [LE L] (f : L → EReal) (a : L) : Prop :=
  ∀ x y, f a < f x → f x < 0 → f a < f y → f y < 0 → f a ≤ f x + f y →
    f x + f y < 0 → ∀ z, f z = f x + f y → related z a

def upAssumptions {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (b a c : L) : Prop :=
  b ≤ a ∧ a ≤ c ∧ Function.Injective f ∧ Monotone f ∧ f b = 0 ∧ upClosure f a ∧
  commonTest f (pairUp (f a)) ∧ upCross f b a ∧ upCmp f a ∧ upSumCmp f a

def downAssumptions {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (b a c : L) : Prop :=
  b ≤ a ∧ a ≤ c ∧ Function.Injective f ∧ Antitone f ∧ f b = 0 ∧ downClosure f a ∧
  commonTest f (pairDown (f a)) ∧ downCross f b a ∧ downCmp f a ∧ downSumCmp f a

def faSet {L : Type} [LE L] (f : L → EReal) (a : L) : Set EReal :=
  {t | ∃ x, f x = t ∧ 0 < f x ∧ f x < f a ∧ ¬ related x a}

def gaSet {L : Type} [LE L] (f : L → EReal) (a : L) : Set EReal :=
  {t | ∃ x, f x = t ∧ f a < f x ∧ f x < 0 ∧ ¬ related x a}

def mixUp {L : Type} [LE L] (f : L → EReal) (a x y : L) : Prop :=
  (f a < f x ∧ inUp (f a) (f y)) ∨ (inUp (f a) (f x) ∧ f a < f y) ∨
  (inUp (f a) (f x) ∧ f y ∈ faSet f a) ∨ (f x ∈ faSet f a ∧ inUp (f a) (f y))

def mixDown {L : Type} [LE L] (f : L → EReal) (a x y : L) : Prop :=
  (f x < f a ∧ inDown (f a) (f y)) ∨ (inDown (f a) (f x) ∧ f y < f a) ∨
  (inDown (f a) (f x) ∧ f y ∈ gaSet f a) ∨ (f x ∈ gaSet f a ∧ inDown (f a) (f y))

def highPair (v w x y : EReal) : Prop := v < x ∧ v < y ∧ (w < x ∨ w < y)

def lowPair (v w x y : EReal) : Prop := x < v ∧ y < v ∧ (x < w ∨ y < w)

noncomputable def upFormula {L : Type} [LE L] (f : L → EReal) (r : EReal → L)
    (a c x y : L) : L := by
  classical
  exact if f x ≤ 0 ∧ f y ≤ 0 then r (f x + f y)
    else if inUp (f a) (f x) ∧ inUp (f a) (f y) ∧ related x a ∧ related y a then
      r (min (f x + f y) (f a))
    else if mixUp f a x y then a
    else if highPair (f a) (f c) (f x) (f y) then r (max (f x) (f y))
    else r (min (f x) (f y))

noncomputable def downFormula {L : Type} [LE L] (f : L → EReal) (r : EReal → L)
    (a c x y : L) : L := by
  classical
  exact if 0 ≤ f x ∧ 0 ≤ f y then r (f x + f y)
    else if inDown (f a) (f x) ∧ inDown (f a) (f y) ∧ related x a ∧ related y a then
      r (max (f x + f y) (f a))
    else if mixDown f a x y then a
    else if lowPair (f a) (f c) (f x) (f y) then r (min (f x) (f y))
    else r (max (f x) (f y))

abbrev Five := WithTop (Bool × Bool)

def pAtom : Five := ↑(true, false)
def qAtom : Five := ↑(false, true)
def crest : Five := ↑(true, true)

def indexF (x : Five) : ℤ :=
  WithTop.recTopCoe 4 (fun t ↦ (if t.1 then 1 else 0) + (if t.2 then 2 else 0)) x

theorem five_cases (x : Five) :
    x = ⊥ ∨ x = pAtom ∨ x = qAtom ∨ x = crest ∨ x = ⊤ := by
  induction x using WithTop.recTopCoe with
  | top => exact .inr (.inr (.inr (.inr rfl)))
  | coe t => rcases t with ⟨_ | _, _ | _⟩ <;> decide

theorem indexF_injective : Function.Injective indexF := by
  intro x y
  rcases five_cases x with rfl | rfl | rfl | rfl | rfl <;>
    rcases five_cases y with rfl | rfl | rfl | rfl | rfl <;> decide

theorem indexF_mono : Monotone indexF := by
  intro x y
  rcases five_cases x with rfl | rfl | rfl | rfl | rfl <;>
    rcases five_cases y with rfl | rfl | rfl | rfl | rfl <;> decide

theorem indexF_bounds (x : Five) : 0 ≤ indexF x ∧ indexF x ≤ 4 :=
  ⟨indexF_mono (bot_le (a := x)), indexF_mono (le_top (a := x))⟩

theorem indexF_onto (n : ℤ) (hn : 0 ≤ n) (hm : n ≤ 4) : ∃ x, indexF x = n := by
  interval_cases n
  · exact ⟨⊥, rfl⟩
  · exact ⟨pAtom, rfl⟩
  · exact ⟨qAtom, rfl⟩
  · exact ⟨crest, rfl⟩
  · exact ⟨⊤, rfl⟩

theorem five_related (x y : Five) : related x y ∨ x = pAtom ∨ y = pAtom := by
  unfold related
  rcases five_cases x with rfl | rfl | rfl | rfl | rfl <;>
    rcases five_cases y with rfl | rfl | rfl | rfl | rfl <;> decide

theorem five_crest (x : Five) : related x crest := by
  unfold related
  rcases five_cases x with rfl | rfl | rfl | rfl | rfl <;> decide

theorem five_high (x y : Five) (h : 3 ≤ indexF x) : related x y := by
  revert h
  unfold related
  rcases five_cases x with rfl | rfl | rfl | rfl | rfl <;>
    rcases five_cases y with rfl | rfl | rfl | rfl | rfl <;> decide

noncomputable def zReal (n : ℤ) : EReal := ((n : ℝ) : EReal)

theorem zReal_le {m n : ℤ} : zReal m ≤ zReal n ↔ m ≤ n := EReal.coe_le_coe_iff.trans Int.cast_le

theorem zReal_lt {m n : ℤ} : zReal m < zReal n ↔ m < n := EReal.coe_lt_coe_iff.trans Int.cast_lt

theorem zReal_eq {m n : ℤ} : zReal m = zReal n ↔ m = n := EReal.coe_eq_coe_iff.trans Int.cast_inj

theorem zReal_zero : zReal 0 = 0 := by simp [zReal]

theorem zReal_add (m n : ℤ) : zReal m + zReal n = zReal (m + n) := by
  simp [zReal]

theorem zReal_mul (m n : ℤ) : zReal m * zReal n = zReal (m * n) := by
  simp [zReal]

theorem zReal_min (m n : ℤ) : min (zReal m) (zReal n) = zReal (min m n) :=
  ((show Monotone zReal from fun _ _ h ↦ zReal_le.mpr h).map_min).symm

theorem zReal_max (m n : ℤ) : max (zReal m) (zReal n) = zReal (max m n) :=
  ((show Monotone zReal from fun _ _ h ↦ zReal_le.mpr h).map_max).symm

noncomputable def posF (x : Five) : EReal := zReal (indexF x)
noncomputable def negF (x : Five) : EReal := zReal (-indexF x)

theorem posF_inj : Function.Injective posF :=
  fun _ _ h ↦ indexF_injective (zReal_eq.mp h)

theorem negF_inj : Function.Injective negF :=
  fun _ _ h ↦ indexF_injective (neg_injective (zReal_eq.mp h))

theorem posF_mon : Monotone posF :=
  fun _ _ h ↦ zReal_le.mpr (indexF_mono h)

theorem negF_ant : Antitone negF :=
  fun _ _ h ↦ zReal_le.mpr (neg_le_neg (indexF_mono h))

theorem noSmallPart (g : Five → ℤ) (h : -1 ≤ g pAtom ∧ g pAtom ≤ 1) (z : Five) :
    ¬ properPart (Set.range (fun x ↦ zReal (g x))) (zReal (g pAtom)) (zReal (g z)) := by
  rintro ⟨_, _, _, _, _, ⟨w, rfl⟩, he, hp⟩
  rw [zReal_add, zReal_eq] at he
  rw [zReal_mul, ← zReal_zero, zReal_lt, Int.mul_pos_iff] at hp
  omega

theorem five_common (g : Five → ℤ) (h : -1 ≤ g pAtom ∧ g pAtom ≤ 1)
    (D : EReal → EReal → Prop) : commonTest (fun x ↦ zReal (g x)) D := by
  rintro x y _ ⟨z, hx, hy⟩
  rcases five_related x y with hc | rfl | rfl
  · exact hc
  · exact (noSmallPart g h z hx).elim
  · exact (noSmallPart g h z hy).elim

theorem posClosure (a : Five) : upClosure posF a := by
  intro x y _
  obtain ⟨hx, _⟩ := indexF_bounds x
  obtain ⟨hy, _⟩ := indexF_bounds y
  obtain ⟨ha, hb⟩ := indexF_bounds a
  obtain ⟨z, hz⟩ := indexF_onto (min (indexF x + indexF y) (indexF a))
    (by omega) (by omega)
  left
  exact ⟨z, by rw [posF, posF, posF, posF, zReal_add, zReal_min, hz]⟩

theorem negClosure (a : Five) : downClosure negF a := by
  intro x y _
  obtain ⟨hx, _⟩ := indexF_bounds x
  obtain ⟨hy, _⟩ := indexF_bounds y
  obtain ⟨ha, hb⟩ := indexF_bounds a
  obtain ⟨z, hz⟩ := indexF_onto (min (indexF x + indexF y) (indexF a))
    (by omega) (by omega)
  left
  exact ⟨z, by rw [negF, negF, negF, negF, zReal_add, zReal_max, zReal_eq]; omega⟩

theorem posBottom : posF ⊥ = 0 := zReal_zero
theorem negBottom : negF ⊥ = 0 := zReal_zero

theorem posNonnegative (x : Five) : 0 ≤ posF x :=
  posBottom.symm.trans_le (posF_mon bot_le)

theorem negNonpositive (x : Five) : negF x ≤ 0 :=
  (negF_ant bot_le).trans_eq negBottom

theorem posHyp (a : Five) (ha : a = crest ∨ a = ⊤) :
    upAssumptions posF ⊥ a ⊤ := by
  have hc : 3 ≤ indexF a := by rcases ha with rfl | rfl <;> decide
  refine ⟨bot_le, le_top, posF_inj, posF_mon, posBottom, posClosure a,
    five_common indexF (by decide) _, ?_, ?_, ?_⟩
  · exact fun x _ h ↦ (h.not_ge (posNonnegative x)).elim
  · rintro x y (⟨ha', _⟩ | ⟨hx, _⟩)
    · exact five_high x y (hc.trans (zReal_le.mp ha'))
    · exact (hx.not_ge (posNonnegative x)).elim
  · intro _ _ _ _ _ _ _ _ z _
    rcases ha with rfl | rfl
    · exact five_crest _
    · exact .inl le_top

theorem negHyp (a : Five) (ha : a = crest ∨ a = ⊤) :
    downAssumptions negF ⊥ a ⊤ := by
  have hc : 3 ≤ indexF a := by rcases ha with rfl | rfl <;> decide
  refine ⟨bot_le, le_top, negF_inj, negF_ant, negBottom, negClosure a,
    five_common (fun x ↦ -indexF x) (by decide) _, ?_, ?_, ?_⟩
  · exact fun _ y _ _ h ↦ (h.not_ge (negNonpositive y)).elim
  · rintro x y (⟨ha', _⟩ | ⟨ha', _⟩) <;>
      exact five_high x y (hc.trans (neg_le_neg_iff.mp (zReal_le.mp ha')))
  · intro _ _ _ _ _ _ _ _ z _
    rcases ha with rfl | rfl
    · exact five_crest _
    · exact .inl le_top

theorem badStep {U : Five → Five → Five} (hp : U ⊥ pAtom = pAtom)
    (hq : U pAtom pAtom = qAtom) : ¬ regOp U := by
  intro h
  have k := h.2.2.1 ⊥ pAtom pAtom bot_le
  rw [hp, hq] at k
  exact (by decide : ¬ pAtom ≤ qAtom) k

theorem posDouble : posF pAtom + posF pAtom = posF qAtom := zReal_add 1 1

theorem negDouble : negF pAtom + negF pAtom = negF qAtom := zReal_add (-1) (-1)

theorem posAtom : 0 < posF pAtom := posBottom ▸ (zReal_lt.mpr (by decide : indexF ⊥ < indexF pAtom))

theorem negAtom : negF pAtom < 0 := negBottom ▸ (zReal_lt.mpr (by decide : -indexF pAtom < -indexF ⊥))

theorem pBelow : pAtom ≤ crest := by decide
theorem qBelow : qAtom ≤ crest := by decide

def claim_11 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b a c : L) (f : L → EReal) (r : EReal → L),
    upAssumptions f b a c → upInv f r → twoAt (upFormula f r a c) b a c

theorem refute_claim_11 : ¬ claim_11 := by
  intro h
  obtain ⟨r, hr⟩ := (hasBothInverses posF_inj).1
  have hn := (h Five ⊥ crest ⊤ posF r (posHyp _ (.inl rfl)) hr).1
  refine badStep ?_ ?_ hn <;>
    simp [upFormula, posBottom, posAtom.not_ge, inUp, related, posAtom.le, posNonnegative,
      posF_mon pBelow, posF_mon qBelow, pBelow, posDouble, hr.1 _]

def claim_12 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b a c : L) (f : L → EReal) (r : EReal → L),
    downAssumptions f b a c → downInv f r → twoAt (downFormula f r a c) b a c

theorem refute_claim_12 : ¬ claim_12 := by
  intro h
  obtain ⟨r, hr⟩ := (hasBothInverses negF_inj).2
  have hn := (h Five ⊥ crest ⊤ negF r (negHyp _ (.inl rfl)) hr).1
  refine badStep ?_ ?_ hn <;>
    simp [downFormula, negBottom, negAtom.not_ge, inDown, related, negAtom.le, negNonpositive,
      negF_ant pBelow, negF_ant qBelow, pBelow, negDouble, hr.1 _]

def mixHalf {L : Type} [LE L] (f : L → EReal) (a x y : L) : Prop :=
  ((f a ≤ f x ∧ f x < ⊤) ∧ inUp (f a) (f y)) ∨
  (inUp (f a) (f x) ∧ (f a ≤ f y ∧ f y < ⊤)) ∨
  (inUp (f a) (f x) ∧ f y ∈ faSet f a) ∨ (f x ∈ faSet f a ∧ inUp (f a) (f y))

noncomputable def corV {L : Type} [LE L] (f : L → EReal) (r : EReal → L)
    (a x y : L) : L := by
  classical
  exact if inUp (f a) (f x) ∧ inUp (f a) (f y) ∧ related x a ∧ related y a then
      r (min (f x + f y) (f a))
    else if mixHalf f a x y then a
    else r (min (f x) (f y))

noncomputable def corVI {L : Type} [LE L] (f : L → EReal) (r : EReal → L)
    (a x y : L) : L := by
  classical
  exact if inDown (f a) (f x) ∧ inDown (f a) (f y) ∧ related x a ∧ related y a then
      r (max (f x + f y) (f a))
    else if mixDown f a x y then a
    else r (max (f x) (f y))

noncomputable def corI {L : Type} [LE L] (f : L → EReal) (r : EReal → L)
    (a x y : L) : L := by
  classical
  exact if f x ≤ 0 ∧ f y ≤ 0 then r (f x + f y) else corV f r a x y

noncomputable def corII {L : Type} [LE L] (f : L → EReal) (r : EReal → L)
    (a x y : L) : L := by
  classical
  exact if 0 < f x ∧ 0 < f y then r (f x + f y) else corVI f r a x y

noncomputable def corIII {L : Type} [LE L] (f : L → EReal) (r : EReal → L)
    (a c x y : L) : L := by
  classical
  exact if inUp (f a) (f x) ∧ inUp (f a) (f y) ∧ related x a ∧ related y a then
      r (min (f x + f y) (f a))
    else if mixHalf f a x y then a
    else if (f a ≤ f x ∧ f x ≤ f c) ∧ (f a ≤ f y ∧ f y ≤ f c) then r (min (f x) (f y))
    else r (max (f x) (f y))

noncomputable def corIV {L : Type} [LE L] (f : L → EReal) (r : EReal → L)
    (a c x y : L) : L := by
  classical
  exact if inDown (f a) (f x) ∧ inDown (f a) (f y) ∧ related x a ∧ related y a then
      r (max (f x + f y) (f a))
    else if mixDown f a x y then a
    else if (f c ≤ f x ∧ f x ≤ f a) ∧ (f c ≤ f y ∧ f y ≤ f a) then r (max (f x) (f y))
    else r (min (f x) (f y))

def sameHalf (x y : EReal) : Prop := (x ≤ 0 ∧ y ≤ 0) ∨ (0 ≤ x ∧ 0 ≤ y)

noncomputable def corVII {L : Type} (f : L → EReal) (r : EReal → L) (x y : L) : L := by
  classical
  exact if sameHalf (f x) (f y) then r (f x + f y) else r (min (f x) (f y))

noncomputable def corVIII {L : Type} (f : L → EReal) (r : EReal → L) (x y : L) : L := by
  classical
  exact if sameHalf (f x) (f y) then r (f x + f y) else r (max (f x) (f y))

def botUpHyp {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (a : L) : Prop :=
  Function.Injective f ∧ Monotone f ∧ f ⊥ = 0 ∧ (∀ x, 0 ≤ f x) ∧ upClosure f a ∧
  commonTest f (pairUp (f a)) ∧ (∀ x y, f a ≤ f x → f x < f y → related x y) ∧ upSumCmp f a

def botDownHyp {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (a : L) : Prop :=
  Function.Injective f ∧ Antitone f ∧ f ⊥ = 0 ∧ (∀ x, f x ≤ 0) ∧ downClosure f a ∧
  commonTest f (pairDown (f a)) ∧ (∀ x y, f x < f y → f y ≤ f a → related x y) ∧ downSumCmp f a

def topUpHyp {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (b : L) : Prop :=
  Function.Injective f ∧ Monotone f ∧ f b = 0 ∧ upClosure f ⊤ ∧
  commonTest f (pairUp (f ⊤)) ∧ upCross f b ⊤

def topDownHyp {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (b : L) : Prop :=
  Function.Injective f ∧ Antitone f ∧ f b = 0 ∧ downClosure f ⊤ ∧
  commonTest f (pairDown (f ⊤)) ∧ downCross f b ⊤

theorem related_symm {L : Type} [LE L] {x y : L} (h : related x y) : related y x := h.symm

theorem botUp_iff {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (a c : L) :
    upAssumptions f ⊥ a c ↔ a ≤ c ∧ botUpHyp f a := by
  constructor
  · rintro ⟨_, h, hi, hm, hz, h1, h2, _, h4, h5⟩
    exact ⟨h, hi, hm, hz, fun x ↦ hz.symm.trans_le (hm bot_le), h1, h2,
      fun x y u v ↦ h4 x y (.inl ⟨u, v⟩), h5⟩
  · rintro ⟨h, hi, hm, hz, hp, h1, h2, h4, h5⟩
    refine ⟨bot_le, h, hi, hm, hz, h1, h2, fun x _ k ↦ (k.not_ge (hp x)).elim, ?_, h5⟩
    rintro x y (⟨u, v⟩ | ⟨k, _⟩)
    · exact h4 x y u v
    · exact (k.not_ge (hp x)).elim

theorem botDown_iff {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (a c : L) :
    downAssumptions f ⊥ a c ↔ a ≤ c ∧ botDownHyp f a := by
  constructor
  · rintro ⟨_, h, hi, hm, hz, h1, h2, _, h4, h5⟩
    exact ⟨h, hi, hm, hz, fun x ↦ (hm bot_le).trans_eq hz, h1, h2,
      fun x y u v ↦ related_symm (h4 y x (.inl ⟨v, u⟩)), h5⟩
  · rintro ⟨h, hi, hm, hz, hp, h1, h2, h4, h5⟩
    refine ⟨bot_le, h, hi, hm, hz, h1, h2, fun _ y _ _ k ↦ (k.not_ge (hp y)).elim, ?_, h5⟩
    rintro x y (⟨u, v⟩ | ⟨_, _, k⟩)
    · exact related_symm (h4 y x v u)
    · exact (k.not_ge (hp y)).elim

theorem topUp_iff {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (b : L) :
    upAssumptions f b ⊤ ⊤ ↔ topUpHyp f b := by
  constructor
  · rintro ⟨_, _, hi, hm, hz, h1, h2, h3, _⟩
    exact ⟨hi, hm, hz, h1, h2, h3⟩
  · rintro ⟨hi, hm, hz, h1, h2, h3⟩
    refine ⟨le_top, le_rfl, hi, hm, hz, h1, h2, h3, ?_, fun _ _ _ _ _ _ _ _ _ _ ↦ .inl le_top⟩
    rintro x y (⟨u, v⟩ | ⟨_, _, k⟩)
    · exact (v.not_ge ((hm le_top).trans u)).elim
    · exact .inl (le_top.trans_eq (hi (le_antisymm k (hm le_top))))

theorem topDown_iff {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (b : L) :
    downAssumptions f b ⊤ ⊤ ↔ topDownHyp f b := by
  constructor
  · rintro ⟨_, _, hi, hm, hz, h1, h2, h3, _⟩
    exact ⟨hi, hm, hz, h1, h2, h3⟩
  · rintro ⟨hi, hm, hz, h1, h2, h3⟩
    refine ⟨le_top, le_rfl, hi, hm, hz, h1, h2, h3, ?_, fun _ _ _ _ _ _ _ _ _ _ ↦ .inl le_top⟩
    rintro x y (⟨u, v⟩ | ⟨k, _⟩)
    · exact (v.not_ge (u.trans (hm le_top))).elim
    · exact .inr (le_top.trans_eq (hi (le_antisymm (hm le_top) k)))

def corOne : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b a : L) (f : L → EReal) (r : EReal → L),
    upAssumptions f b a ⊤ → upInv f r → ∃ e v, uniNullAt (corI f r a) e v

def corTwo : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b a : L) (f : L → EReal) (r : EReal → L),
    downAssumptions f b a ⊤ → downInv f r → ∃ e v, uniNullAt (corII f r a) e v

def corThree : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a c : L) (f : L → EReal) (r : EReal → L),
    a ≤ c → botUpHyp f a → upInv f r → ∃ v e, nullUniAt (corIII f r a c) v e

def corFour : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a c : L) (f : L → EReal) (r : EReal → L),
    a ≤ c → botDownHyp f a → downInv f r → ∃ v e, nullUniAt (corIV f r a c) v e

def corFive : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L) (f : L → EReal) (r : EReal → L),
    botUpHyp f a → upInv f r → nullAt (corV f r a) a

def corSix : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L) (f : L → EReal) (r : EReal → L),
    botDownHyp f a → downInv f r → nullAt (corVI f r a) a

def corSeven : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b : L) (f : L → EReal) (r : EReal → L),
    topUpHyp f b → upInv f r → uniAt (corVII f r) b ∧
      (b = ⊤ → rightIdAt (corVII f r) ⊤) ∧ (b = ⊥ → rightIdAt (corVII f r) ⊥)

def corEight : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b : L) (f : L → EReal) (r : EReal → L),
    topDownHyp f b → downInv f r → uniAt (corVIII f r) b

theorem failsI : ¬ corOne := by
  intro h
  obtain ⟨r, hr⟩ := (hasBothInverses posF_inj).1
  obtain ⟨_, _, hn, _⟩ := h Five ⊥ crest posF r (posHyp _ (.inl rfl)) hr
  refine badStep ?_ ?_ hn <;>
    simp [corI, corV, posBottom, posAtom.not_ge, inUp, related, posAtom.le, posNonnegative,
      posF_mon pBelow, posF_mon qBelow, pBelow, posDouble, hr.1 _]

theorem failsII : ¬ corTwo := by
  intro h
  obtain ⟨r, hr⟩ := (hasBothInverses negF_inj).2
  obtain ⟨_, _, hn, _⟩ := h Five ⊥ crest negF r (negHyp _ (.inl rfl)) hr
  refine badStep ?_ ?_ hn <;>
    simp [corII, corVI, negBottom, negAtom.not_gt, inDown, related, negAtom.le, negNonpositive,
      negF_ant pBelow, negF_ant qBelow, pBelow, negDouble, hr.1 _]

theorem failsIII : ¬ corThree := by
  intro h
  obtain ⟨r, hr⟩ := (hasBothInverses posF_inj).1
  have ha := ((botUp_iff _ _ _).mp (posHyp crest (.inl rfl))).2
  obtain ⟨_, _, hn, _⟩ := h Five crest ⊤ posF r le_top ha hr
  refine badStep ?_ ?_ hn <;>
    simp [corIII, posBottom, inUp, related, posAtom.le, posNonnegative,
      posF_mon pBelow, posF_mon qBelow, pBelow, posDouble, hr.1 _]

theorem failsIV : ¬ corFour := by
  intro h
  obtain ⟨r, hr⟩ := (hasBothInverses negF_inj).2
  have ha := ((botDown_iff _ _ _).mp (negHyp crest (.inl rfl))).2
  obtain ⟨_, _, hn, _⟩ := h Five crest ⊤ negF r le_top ha hr
  refine badStep ?_ ?_ hn <;>
    simp [corIV, negBottom, inDown, related, negAtom.le, negNonpositive,
      negF_ant pBelow, negF_ant qBelow, pBelow, negDouble, hr.1 _]

theorem failsV : ¬ corFive := by
  intro h
  obtain ⟨r, hr⟩ := (hasBothInverses posF_inj).1
  have ha := ((botUp_iff _ _ _).mp (posHyp crest (.inl rfl))).2
  refine badStep ?_ ?_ (h Five crest posF r ha hr).1 <;>
    simp [corV, posBottom, inUp, related, posAtom.le, posNonnegative,
      posF_mon pBelow, posF_mon qBelow, pBelow, posDouble, hr.1 _]

theorem failsVI : ¬ corSix := by
  intro h
  obtain ⟨r, hr⟩ := (hasBothInverses negF_inj).2
  have ha := ((botDown_iff _ _ _).mp (negHyp crest (.inl rfl))).2
  refine badStep ?_ ?_ (h Five crest negF r ha hr).1 <;>
    simp [corVI, negBottom, inDown, related, negAtom.le, negNonpositive,
      negF_ant pBelow, negF_ant qBelow, pBelow, negDouble, hr.1 _]

theorem failsVIIConorm {r : EReal → Five} (hr : upInv posF r) : ¬ regOp (corVII posF r) := by
  refine badStep ?_ ?_ <;>
    simp [corVII, posBottom, sameHalf, posNonnegative, posDouble, hr.1 _]

theorem failsVII : ¬ corSeven := by
  intro h
  obtain ⟨r, hr⟩ := (hasBothInverses posF_inj).1
  have ha := (topUp_iff _ _).mp (posHyp ⊤ (.inr rfl))
  exact failsVIIConorm hr (h Five ⊥ posF r ha hr).1.1

theorem failsVIII : ¬ corEight := by
  intro h
  obtain ⟨r, hr⟩ := (hasBothInverses negF_inj).2
  have ha := (topDown_iff _ _).mp (negHyp ⊤ (.inr rfl))
  refine badStep ?_ ?_ (h Five ⊥ negF r ha hr).1 <;>
    simp [corVIII, negBottom, sameHalf, negNonpositive, negDouble, hr.1 _]

def claim_13 : Prop := corOne ∧ corTwo ∧ corThree ∧ corFour ∧ corFive ∧ corSix ∧ corSeven ∧ corEight

theorem refute_claim_13 : ¬ claim_13 := fun h ↦ failsI h.1

noncomputable def dualF (x : OrderDual Five) : EReal := negF (OrderDual.ofDual x)

theorem dualInj : Function.Injective dualF := fun _ _ h ↦ negF_inj h

theorem dualNeg (x : OrderDual Five) : dualF x ≤ 0 := negNonpositive _

theorem dualHyp : topUpHyp dualF ⊤ := by
  refine ⟨dualInj, fun _ _ h ↦ negF_ant h, negBottom, ?_, ?_, ?_⟩
  · intro x y _
    change min (zReal (-indexF (OrderDual.ofDual x)) + zReal (-indexF (OrderDual.ofDual y)))
      (zReal 0) ∈ Set.range dualF ∨ min _ _ < zReal (-4)
    let n := min (-indexF (OrderDual.ofDual x) + -indexF (OrderDual.ofDual y)) 0
    rw [zReal_add, zReal_min]
    by_cases hn : n < -4
    · right
      change min (zReal (-indexF (OrderDual.ofDual x)) + zReal (-indexF (OrderDual.ofDual y)))
        (zReal 0) < zReal (-4)
      rw [zReal_add, zReal_min]
      exact zReal_lt.mpr hn
    · obtain ⟨z, hz⟩ := indexF_onto (-n) (neg_nonneg.mpr (min_le_right _ _)) (by omega)
      exact .inl ⟨OrderDual.toDual z, zReal_eq.mpr (congrArg Neg.neg hz |>.trans (neg_neg n))⟩
  · intro x y _ he
    exact related_symm (five_common (fun v ↦ -indexF v) (by decide)
      (fun _ _ ↦ True) (OrderDual.ofDual x) (OrderDual.ofDual y) trivial he)
  · exact fun _ y _ hy ↦ (hy.not_ge (dualNeg y)).elim

def claim_14 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (f : L → EReal) (r : EReal → L),
    topUpHyp f ⊤ → upInv f r → rightIdAt (corVII f r) ⊤

theorem refute_claim_14 : ¬ claim_14 := by
  intro h
  obtain ⟨r, hr⟩ := (hasBothInverses dualInj).1
  have hu := (h (OrderDual Five) dualF r dualHyp hr).1
  have k := hu.2.2.1 (OrderDual.toDual pAtom) ⊤ (OrderDual.toDual pAtom) le_top
  have hx : dualF ⊤ = 0 := negBottom
  have he : dualF (OrderDual.toDual pAtom) + dualF (OrderDual.toDual pAtom) =
      dualF (OrderDual.toDual qAtom) := negDouble
  simp [corVII, sameHalf, dualNeg, hx, he, hr.1 _] at k
  exact (by decide : ¬ pAtom ≤ qAtom) k

def claim_15 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (f : L → EReal) (r : EReal → L),
    topUpHyp f ⊥ → upInv f r → rightIdAt (corVII f r) ⊥

theorem refute_claim_15 : ¬ claim_15 := by
  intro h
  obtain ⟨r, hr⟩ := (hasBothInverses posF_inj).1
  exact failsVIIConorm hr (h Five posF r ((topUp_iff _ _).mp (posHyp ⊤ (.inr rfl))) hr).1

def claim_16 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L], Cardinal.aleph 1 < Cardinal.mk L →
    ¬ ∃ (b a c : L) (f : L → EReal), upAssumptions f b a c ∨ downAssumptions f b a c

theorem sizeEReal : Cardinal.mk EReal = Cardinal.continuum := by
  change Cardinal.mk (Option (Option ℝ)) = Cardinal.continuum
  rw [Cardinal.mk_option, Cardinal.mk_option, Cardinal.mk_real,
    Cardinal.add_one_eq Cardinal.aleph0_le_continuum, Cardinal.add_one_eq Cardinal.aleph0_le_continuum]

theorem erealIdentity : upAssumptions (id : EReal → EReal) 0 ⊤ ⊤ := by
  apply (topUp_iff _ _).mpr
  exact ⟨Function.injective_id, monotone_id, rfl, fun _ _ _ ↦ .inl ⟨_, rfl⟩,
    fun x y _ _ ↦ le_total x y, fun x y _ _ _ _ ↦ le_total x y⟩

theorem cardinality_iff_CH : claim_16 ↔ Cardinal.continuum.{0} = Cardinal.aleph 1 := by
  constructor
  · intro h
    refine le_antisymm (le_of_not_gt fun k ↦ ?_) Cardinal.aleph_one_le_continuum
    exact h EReal (sizeEReal.symm ▸ k) ⟨0, ⊤, ⊤, id, .inl erealIdentity⟩
  · rintro h L _ _ hc ⟨b, a, c, f, hf⟩
    have hi : Function.Injective f := hf.elim (fun p ↦ p.2.2.1) (fun p ↦ p.2.2.1)
    exact hc.not_ge ((Cardinal.mk_le_of_injective hi).trans_eq (sizeEReal.trans h))

def rowPick {L : Type} (s z a x y u : L) (p q r t v : Prop) : Prop :=
  (p → u = s) ∧ (¬ p → q → u = z) ∧ (¬ p → ¬ q → r → u = a) ∧
  (¬ p → ¬ q → ¬ r → t → u = x) ∧ (¬ p → ¬ q → ¬ r → ¬ t → v ∧ u = y)

def upOther {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (r : EReal → L)
    (a c x y u : L) : Prop :=
  rowPick (r (f x + f y)) ⊥ a x y u
    (((f x ≤ 0 ∧ f y ≤ 0) ∨
       (inUp (f a) (f x) ∧ inUp (f a) (f y) ∧ f x + f y ≤ f a ∧ related x a ∧ related y a)) ∧
       f x + f y ∈ Set.range f)
    (f x ≤ 0 ∧ f y ≤ 0 ∧ f x + f y < f ⊥)
    ((inUp (f a) (f x) ∧ inUp (f a) (f y) ∧ f a ≤ f x + f y) ∨
     (f a ≤ f x ∧ inUp (f a) (f y)) ∨ (inUp (f a) (f x) ∧ f a ≤ f y) ∨
     (inUp (f a) (f x) ∧ f y ∈ faSet f a) ∨ (f x ∈ faSet f a ∧ inUp (f a) (f y)))
    ((f x ≤ 0 ∧ 0 ≤ f y) ∨ (f c ≤ f x ∧ f y ∈ Set.Icc (f a) (f c)) ∨
     (f x ∈ Set.Icc (f a) (f c) ∧ f y ∈ Set.Icc (f a) (f c) ∧ f x ≤ f y) ∨
     (f c ≤ f x ∧ f c ≤ f y ∧ f y ≤ f x))
    ((0 ≤ f x ∧ f y ≤ 0) ∨ (f x ∈ Set.Icc (f a) (f c) ∧ f c ≤ f y) ∨
     (f x ∈ Set.Icc (f a) (f c) ∧ f y ∈ Set.Icc (f a) (f c) ∧ f y ≤ f x) ∨
     (f c ≤ f x ∧ f c ≤ f y ∧ f x ≤ f y))

def downOther {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (r : EReal → L)
    (b a c x y u : L) : Prop :=
  rowPick (r (f x + f y)) ⊥ a x y u
    (((0 ≤ f x ∧ 0 ≤ f y) ∨
       (inDown (f a) (f x) ∧ inDown (f a) (f y) ∧ f a ≤ f x + f y ∧ related x a ∧ related y a)) ∧
       f x + f y ∈ Set.range f)
    (0 ≤ f x ∧ 0 ≤ f y ∧ f ⊥ ≤ f x + f y ∧ f x + f y < ⊤)
    ((f x ∈ Set.Icc (f a) (f b) ∧ f y ≤ f a) ∨ (f x ≤ f a ∧ f y ∈ Set.Icc (f a) (f b)) ∨
     (inUp (f a) (f x) ∧ inUp (f a) (f y) ∧ related x a ∧ related y a) ∨
     (inDown (f a) (f x) ∧ f y ∈ faSet f a) ∨ (f x ∈ faSet f a ∧ inDown (f a) (f y)))
    ((0 ≤ f x ∧ f y ≤ 0) ∨ (f x ∈ Set.Icc (f c) (f a) ∧ f y ≤ f c) ∨
     (f x ∈ Set.Icc (f c) (f a) ∧ f y ∈ Set.Icc (f c) (f a) ∧ f y ≤ f x) ∨
     (f x ≤ f c ∧ f y ≤ f c ∧ f y ≤ f x))
    ((f x ≤ 0 ∧ 0 ≤ f y) ∨ (f x ≤ f c ∧ f y ∈ Set.Icc (f c) (f a)) ∨
     (f x ∈ Set.Icc (f c) (f a) ∧ f y ∈ Set.Icc (f c) (f a) ∧ f x ≤ f y) ∨
     (f x ≤ f c ∧ f y ≤ f c ∧ f x ≤ f y))

theorem idInv : upInv (id : EReal → EReal) id :=
  ⟨fun _ ↦ rfl, fun t h ↦ (h ⟨t, rfl⟩).elim⟩

theorem idHyp (c : EReal) (hc : 0 ≤ c) : upAssumptions id 0 0 c :=
  ⟨le_rfl, hc, Function.injective_id, monotone_id, rfl, fun _ _ _ ↦ .inl ⟨_, rfl⟩,
    fun x y _ _ ↦ le_total x y, fun x y _ _ _ _ ↦ le_total x y,
    fun x y _ ↦ le_total x y, fun _ _ _ _ _ _ _ _ z _ ↦ le_total z 0⟩

theorem idInvDown : downInv (OrderDual.ofDual : OrderDual EReal → EReal) OrderDual.toDual :=
  ⟨fun _ ↦ rfl, fun t h ↦ (h ⟨OrderDual.toDual t, rfl⟩).elim⟩

theorem idHypDown (c : EReal) (hc : c ≤ 0) :
    downAssumptions OrderDual.ofDual (OrderDual.toDual (0 : EReal)) (OrderDual.toDual 0)
      (OrderDual.toDual c) :=
  ⟨le_rfl, hc, fun _ _ h ↦ h, fun _ _ h ↦ h, rfl, fun _ _ _ ↦ .inl ⟨OrderDual.toDual _, rfl⟩,
    fun x y _ _ ↦ le_total x y, fun x y _ _ _ _ ↦ le_total x y,
    fun x y _ ↦ le_total x y, fun _ _ _ _ _ _ _ _ z _ ↦ le_total z _⟩

def claim_17 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b a c : L) (f : L → EReal) (r : EReal → L),
    upAssumptions f b a c → upInv f r → ∀ x y, upOther f r a c x y (upFormula f r a c x y)

theorem refute_claim_17 : ¬ claim_17 := by
  intro h
  have hy : 0 < zReal 1 := zReal_zero ▸ (zReal_lt.mpr (by decide : (0 : ℤ) < 1))
  have hxy : zReal 1 < zReal 2 := zReal_lt.mpr (by decide)
  have hx := hy.trans hxy
  have k := h EReal 0 0 (zReal 2) id id (idHyp _ hx.le) idInv (zReal 2) (zReal 1)
  simp [upOther, rowPick, upFormula, inUp, mixUp, highPair, hx.not_ge, hy.not_ge,
    hy.le, hxy.le, hxy.not_ge, hxy.not_gt, hxy.ne] at k

def claim_18 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b a c : L) (f : L → EReal) (r : EReal → L),
    downAssumptions f b a c → downInv f r →
    ∀ x y, downOther f r b a c x y (downFormula f r a c x y)

theorem refute_claim_18 : ¬ claim_18 := by
  intro h
  have hx : zReal (-1) < 0 := zReal_zero ▸ (zReal_lt.mpr (by decide : (-1 : ℤ) < 0))
  have hyx : zReal (-2) < zReal (-1) := zReal_lt.mpr (by decide)
  have hy := hyx.trans hx
  have k := h _ _ _ _ _ _ (idHypDown _ hx.le) idInvDown
    (OrderDual.toDual (zReal (-1))) (OrderDual.toDual (zReal (-2)))
  simp [downOther, rowPick, downFormula, inDown, inUp, mixDown, lowPair,
    hx, hx.le, hx.not_ge, hy, hy.le, hy.not_ge, hyx, hyx.le, hyx.ne, hx.ne, hy.ne] at k

def wellOn {A : Type} [LE A] (S : Set A) (U : A → A → A) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, U x y ∈ S) ∧
  (∀ x ∈ S, ∀ y ∈ S, U x y = U y x) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, U (U x y) z = U x (U y z)) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≤ y → U x z ≤ U y z)

theorem joinRegions {A : Type} [LinearOrder A] {S P Q : Set A} {U V W : A → A → A}
    (g : A → A) (cover : ∀ x ∈ S, x ∈ P ∨ x ∈ Q) (hp : P ⊆ S) (hq : Q ⊆ S)
    (sep : ∀ x ∈ P, ∀ y ∈ Q, x < y)
    (left : wellOn P V) (right : wellOn Q W)
    (ll : ∀ x ∈ P, ∀ y ∈ P, U x y = V x y)
    (rr : ∀ x ∈ Q, ∀ y ∈ Q, U x y = W x y)
    (lr : ∀ x ∈ P, ∀ y ∈ Q, U x y = g x)
    (rl : ∀ x ∈ Q, ∀ y ∈ P, U x y = g y)
    (stay : ∀ x ∈ P, g x ∈ P)
    (gm : MonotoneOn g P)
    (gi : ∀ x ∈ P, g (g x) = g x)
    (inter : ∀ x ∈ P, ∀ y ∈ P, g (V x y) = V x (g y))
    (limit : ∀ x ∈ P, ∀ y ∈ P, V x y ≤ g y) : wellOn S U := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    rcases cover x hx with h | h <;> rcases cover y hy with k | k
    · rw [ll x h y k]; exact hp (left.1 x h y k)
    · rw [lr x h y k]; exact hp (stay x h)
    · rw [rl x h y k]; exact hp (stay y k)
    · rw [rr x h y k]; exact hq (right.1 x h y k)
  · intro x hx y hy
    rcases cover x hx with h | h <;> rcases cover y hy with k | k
    · rw [ll x h y k, ll y k x h, left.2.1 x h y k]
    · rw [lr x h y k, rl y k x h]
    · rw [rl x h y k, lr y k x h]
    · rw [rr x h y k, rr y k x h, right.2.1 x h y k]
  · intro x hx y hy z hz
    rcases cover x hx with h | h <;> rcases cover y hy with k | k <;>
      rcases cover z hz with j | j
    · rw [ll x h y k, ll y k z j, ll _ (left.1 x h y k) z j, ll x h _ (left.1 y k z j),
        left.2.2.1 x h y k z j]
    · rw [ll x h y k, lr y k z j, lr _ (left.1 x h y k) z j, ll x h _ (stay y k),
        inter x h y k]
    · rw [lr x h y k, rl y k z j, ll _ (stay x h) z j, ll x h _ (stay z j),
        left.2.1 _ (stay x h) z j, ← inter z j x h, ← inter x h z j, left.2.1 z j x h]
    · rw [lr x h y k, rr y k z j, lr _ (stay x h) z j, lr x h _ (right.1 y k z j),
        gi x h]
    · rw [rl x h y k, ll y k z j, ll _ (stay y k) z j, rl x h _ (left.1 y k z j),
        left.2.1 _ (stay y k) z j, ← inter z j y k, left.2.1 z j y k]
    · rw [rl x h y k, lr y k z j, lr _ (stay y k) z j, rl x h _ (stay y k)]
    · rw [rr x h y k, rl y k z j, rl _ (right.1 x h y k) z j, rl x h _ (stay z j),
        gi z j]
    · rw [rr x h y k, rr y k z j, rr _ (right.1 x h y k) z j, rr x h _ (right.1 y k z j),
        right.2.2.1 x h y k z j]
  · intro x hx y hy z hz hxy
    rcases cover x hx with h | h <;> rcases cover y hy with k | k <;>
      rcases cover z hz with j | j
    · rw [ll x h z j, ll y k z j]; exact left.2.2.2 x h y k z j hxy
    · rw [lr x h z j, lr y k z j]; exact gm h k hxy
    · rw [ll x h z j, rl y k z j]; exact limit x h z j
    · rw [lr x h z j, rr y k z j]; exact (sep _ (stay x h) _ (right.1 y k z j)).le
    · exact ((sep y k x h).not_ge hxy).elim
    · exact ((sep y k x h).not_ge hxy).elim
    · rw [rl x h z j, rl y k z j]
    · rw [rr x h z j, rr y k z j]; exact right.2.2.2 x h y k z j hxy

noncomputable def negZone (d x y : EReal) : EReal := max d (x + y)
noncomputable def midZone (a x y : EReal) : EReal := min a (x + y)
noncomputable def posZone (c x y : EReal) : EReal :=
  if x ≤ c ∧ y ≤ c then min x y else max x y

theorem negZone_ok (d : EReal) : wellOn (Set.Ico d 0) (negZone d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x ⟨hx, ux⟩ y ⟨_, uy⟩
    exact ⟨le_max_left _ _, max_lt (hx.trans_lt ux) ((add_le_of_nonpos_right uy.le).trans_lt ux)⟩
  · intro x _ y _
    simp only [negZone, add_comm x y]
  · rintro x ⟨_, hx⟩ y _ z ⟨_, hz⟩
    unfold negZone
    rw [← max_add_add_right, ← max_add_add_left, ← max_assoc, ← max_assoc,
      max_eq_left (add_le_of_nonpos_right hz.le), max_eq_left (add_le_of_nonpos_left hx.le), add_assoc]
  · intro x _ y _ z _ h
    exact max_le_max le_rfl (add_le_add_left h z)

theorem midZone_ok (a : EReal) : wellOn (Set.Icc 0 a) (midZone a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x ⟨hx, ux⟩ y ⟨hy, _⟩
    exact ⟨le_min (hx.trans ux) (add_nonneg hx hy), min_le_left _ _⟩
  · intro x _ y _
    simp only [midZone, add_comm x y]
  · rintro x ⟨hx, _⟩ y _ z ⟨hz, _⟩
    unfold midZone
    rw [← min_add_add_right, ← min_add_add_left, ← min_assoc, ← min_assoc,
      min_eq_left (le_add_of_nonneg_right hz), min_eq_left (le_add_of_nonneg_left hx), add_assoc]
  · intro x _ y _ z _ h
    exact min_le_min le_rfl (add_le_add_left h z)

theorem posZone_ok (a c : EReal) : wellOn (Set.Ioi a) (posZone c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    change a < x at hx
    change a < y at hy
    unfold posZone
    split
    · exact lt_min hx hy
    · exact lt_max_of_lt_left hx
  · intro x _ y _
    simp only [posZone, and_comm, min_comm x y, max_comm x y]
  · intro x _ y _ z _
    by_cases hx : x ≤ c <;> by_cases hy : y ≤ c <;> by_cases hz : z ≤ c
    · simp [posZone, hx, hy, hz, min_assoc]
    · simp [posZone, hx, hy, hz, max_eq_right (hy.trans (le_of_not_ge hz)),
        max_eq_right (hx.trans (le_of_not_ge hz)),
        max_eq_right ((min_le_left x y).trans (hx.trans (le_of_not_ge hz)))]
    · simp [posZone, hx, hy, hz, max_eq_right (hx.trans (le_of_not_ge hy)),
        max_eq_left (hz.trans (le_of_not_ge hy))]
    · simp [posZone, hx, hy, hz, max_assoc]
    · simp [posZone, hx, hy, hz, max_eq_left (hy.trans (le_of_not_ge hx)),
        max_eq_left (hz.trans (le_of_not_ge hx)),
        max_eq_left ((min_le_left y z).trans (hy.trans (le_of_not_ge hx)))]
    · simp [posZone, hx, hy, hz, max_assoc]
    · simp [posZone, hx, hy, hz, max_assoc]
    · simp [posZone, hx, hy, hz, max_assoc]
  · intro x _ y _ z _ h
    unfold posZone
    split <;> split
    · exact min_le_min h le_rfl
    · exact (min_le_right _ _).trans (le_max_right _ _)
    · rename_i h1 h2
      exact (h1 ⟨h.trans h2.1, h2.2⟩).elim
    · exact max_le_max h le_rfl

noncomputable def upperZone (a c x y : EReal) : EReal :=
  if x ≤ a then (if y ≤ a then midZone a x y else a)
  else if y ≤ a then a else posZone c x y

noncomputable def layered (d a c x y : EReal) : EReal :=
  if x < 0 then (if y < 0 then negZone d x y else x)
  else if y < 0 then y else upperZone a c x y

theorem upperZone_ok {a : EReal} (ha : 0 ≤ a) (c : EReal) :
    wellOn (Set.Ici 0) (upperZone a c) := by
  refine joinRegions (fun _ ↦ a) ?_ ?_ ?_ ?_ (midZone_ok a) (posZone_ok a c)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact (le_or_gt x a).imp (fun h ↦ ⟨hx, h⟩) id
  · exact fun _ h ↦ h.1
  · exact fun _ h ↦ ha.trans (Set.mem_Ioi.mp h).le
  · exact fun _ h _ k ↦ h.2.trans_lt (Set.mem_Ioi.mp k)
  · intro x hx y hy
    simp [upperZone, hx.2, hy.2]
  · intro x hx y hy
    simp [upperZone, (Set.mem_Ioi.mp hx).not_ge, (Set.mem_Ioi.mp hy).not_ge]
  · intro x hx y hy
    simp [upperZone, hx.2, (Set.mem_Ioi.mp hy).not_ge]
  · intro x hx y hy
    simp [upperZone, (Set.mem_Ioi.mp hx).not_ge, hy.2]
  · exact fun _ _ ↦ ⟨ha, le_rfl⟩
  · exact fun _ _ _ _ _ ↦ le_rfl
  · exact fun _ _ ↦ rfl
  · exact fun _ hx _ _ ↦ (min_eq_left (le_add_of_nonneg_left hx.1)).symm
  · exact fun _ _ _ _ ↦ min_le_left _ _

theorem layered_ok {d a : EReal} (hd : d ≤ 0) (ha : 0 ≤ a) (c : EReal) :
    wellOn (Set.Ici d) (layered d a c) := by
  refine joinRegions id ?_ ?_ ?_ ?_ (negZone_ok d) (upperZone_ok ha c)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact (lt_or_ge x 0).imp (fun h ↦ ⟨hx, h⟩) id
  · exact fun _ h ↦ h.1
  · exact fun _ h ↦ hd.trans h
  · exact fun _ h _ k ↦ h.2.trans_le k
  · intro x hx y hy
    simp [layered, hx.2, hy.2]
  · intro x hx y hy
    simp [layered, (Set.mem_Ici.mp hx).not_gt, (Set.mem_Ici.mp hy).not_gt]
  · intro x hx y hy
    simp [layered, hx.2, (Set.mem_Ici.mp hy).not_gt]
  · intro x hx y hy
    simp [layered, (Set.mem_Ici.mp hx).not_gt, hy.2]
  · exact fun _ h ↦ h
  · exact fun _ _ _ _ h ↦ h
  · exact fun _ _ ↦ rfl
  · exact fun _ _ _ _ ↦ rfl
  · exact fun _ hx _ hy ↦ max_le hy.1 (add_le_of_nonpos_left hx.2.le)

theorem layered_lo_id {d a : EReal} (ha : 0 ≤ a) (c x : EReal)
    (hx : x ≤ a) : layered d a c 0 x = x := by
  by_cases h : x < 0
  · simp [layered, h]
  · simp [layered, h, upperZone, ha, hx, midZone]

theorem layered_hi_id {d a c : EReal} (ha : 0 ≤ a) (hc : a ≤ c) (x : EReal)
    (hx : a ≤ x) (hne : a < c ∨ x = a) : layered d a c c x = x := by
  have hu := ha.trans hc
  have hv := ha.trans hx
  simp only [layered, hu.not_gt, hv.not_gt, ↓reduceIte, upperZone]
  rcases hc.eq_or_lt with rfl | h
  · rcases hx.eq_or_lt with rfl | k
    · simp [midZone, le_add_of_nonneg_right ha]
    · exact (hne.elim (lt_irrefl _) k.ne.symm).elim
  · rcases hx.eq_or_lt with rfl | k
    · simp [h.not_ge]
    · simp only [h.not_ge, k.not_ge, ↓reduceIte, posZone, le_refl, true_and]
      split
      · exact min_eq_right ‹_›
      · exact max_eq_right (le_of_not_ge ‹_›)

noncomputable def stripFormula {L : Type} (f : L → EReal) (r : EReal → L)
    (a c x y : L) : L := by
  classical
  exact if pairUp (f a) (f x) (f y) then r (min (f x + f y) (f a))
    else if (f a < f x ∧ inUp (f a) (f y)) ∨ (inUp (f a) (f x) ∧ f a < f y) then a
    else if highPair (f a) (f c) (f x) (f y) then r (max (f x) (f y))
    else r (min (f x) (f y))

theorem strip_comm {L : Type} (f : L → EReal) (r : EReal → L)
    (a c x y : L) : stripFormula f r a c x y = stripFormula f r a c y x := by
  have hp : pairUp (f a) (f x) (f y) ↔ pairUp (f a) (f y) (f x) := by
    unfold pairUp
    tauto
  have hm : (f a < f x ∧ inUp (f a) (f y)) ∨ (inUp (f a) (f x) ∧ f a < f y) ↔
      (f a < f y ∧ inUp (f a) (f x)) ∨ (inUp (f a) (f y) ∧ f a < f x) := by tauto
  have hh : highPair (f a) (f c) (f x) (f y) ↔ highPair (f a) (f c) (f y) (f x) := by
    unfold highPair
    tauto
  unfold stripFormula
  rw [add_comm (f x) (f y), min_comm (f x) (f y), max_comm (f x) (f y)]
  classical
  exact if_congr hp rfl (if_congr hm rfl (if_congr hh rfl rfl))

theorem rangeCap {L : Type} [Lattice L] [BoundedOrder L]
    {f : L → EReal} {r : EReal → L} {a : L}
    (hm : Monotone f) (hr : upInv f r) (hk : upClosure f a) {x y : L}
    (hp : pairUp (f a) (f x) (f y)) :
    f (r (min (f x + f y) (f a))) = max (f ⊥) (min (f x + f y) (f a)) := by
  rcases hk x y hp with ⟨z, hz⟩ | h
  · rw [← hz, hr.1 z, max_eq_right (hm bot_le)]
  · have hn : min (f x + f y) (f a) ∉ Set.range f := by
      rintro ⟨z, hz⟩
      exact h.not_ge ((hm (bot_le (a := z))).trans_eq hz)
    have hb : r (min (f x + f y) (f a)) ≤ ⊥ := (hr.2 _ hn).1 h
    rw [le_bot_iff.mp hb, max_eq_left h.le]

theorem strip_transfer_ordered {L : Type} [Lattice L] [BoundedOrder L]
    {f : L → EReal} {r : EReal → L} {a : L}
    (hm : Monotone f) (hr : upInv f r) (hk : upClosure f a) (ha : 0 ≤ f a)
    (c x y : L) (hxy : f x ≤ f y) :
    f (stripFormula f r a c x y) = layered (f ⊥) (f a) (f c) (f x) (f y) := by
  have hd := hm (bot_le (a := x))
  unfold stripFormula
  by_cases hx : f x < 0
  · by_cases hy : f y ≤ 0
    · have hp : pairUp (f a) (f x) (f y) := .inr ⟨hx.le, hy⟩
      rw [ite_eq_left hp, rangeCap hm hr hk hp, min_eq_left ((add_le_of_nonpos_right hy).trans
        (hx.le.trans ha))]
      rcases hy.eq_or_lt with h | h
      · simp [layered, hx, h, hd]
      · simp [layered, hx, h, negZone]
    · simp [pairUp, inUp, hx.not_ge, hy, (hx.trans_le ha).not_gt, (lt_of_not_ge hy).not_gt, highPair, layered, hx,
        min_eq_left hxy, hr.1 _]
  · have ux := le_of_not_gt hx
    have uy := ux.trans hxy
    have ny := uy.not_gt
    by_cases hya : f y ≤ f a
    · have hxa := hxy.trans hya
      have hp : pairUp (f a) (f x) (f y) := .inl ⟨⟨ux, hxa⟩, uy, hya⟩
      rw [ite_eq_left hp, rangeCap hm hr hk hp, max_eq_right (le_min
        (hd.trans (le_add_of_nonneg_right uy)) (hd.trans hxa))]
      simp [layered, hx, ny, upperZone, hxa, hya, midZone, min_comm]
    · have gy := lt_of_not_ge hya
      have py := ha.trans_lt gy
      by_cases hxa : f x ≤ f a
      · simp [pairUp, inUp, hya, py.not_ge, ux, hxa, gy, layered, hx, ny, upperZone]
      · have gx := lt_of_not_ge hxa
        by_cases hyc : f y ≤ f c
        · simp [pairUp, inUp, hxa, hya, py.not_ge, highPair, hyc.not_gt,
            (hxy.trans hyc).not_gt, min_eq_left hxy, hr.1 _, layered, hx, ny, upperZone, posZone,
            hxy.trans hyc, hyc]
        · simp [pairUp, inUp, hxa, hya, py.not_ge, highPair, gx, gy, lt_of_not_ge hyc,
            max_eq_right hxy, hr.1 _, layered, hx, ny, upperZone, posZone, hyc]

theorem strip_transfer {L : Type} [Lattice L] [BoundedOrder L]
    {f : L → EReal} {r : EReal → L} {a : L}
    (hm : Monotone f) (hr : upInv f r) (hk : upClosure f a) (ha : 0 ≤ f a)
    (hd : f ⊥ ≤ 0) (c x y : L) :
    f (stripFormula f r a c x y) = layered (f ⊥) (f a) (f c) (f x) (f y) := by
  rcases le_total (f x) (f y) with h | h
  · exact strip_transfer_ordered hm hr hk ha c x y h
  · rw [strip_comm, strip_transfer_ordered hm hr hk ha c y x h]
    exact (layered_ok hd ha (f c)).2.1 _ (hm bot_le) _ (hm bot_le)

theorem strip_regular {L : Type} [LinearOrder L] [BoundedOrder L]
    {f : L → EReal} {r : EReal → L} {a : L} (hf : StrictMono f) (hr : upInv f r)
    (hk : upClosure f a) (ha : 0 ≤ f a) (hd : f ⊥ ≤ 0) (c : L) :
    regOp (stripFormula f r a c) := by
  have hu := layered_ok hd ha (f c)
  have eqn := strip_transfer hf.monotone hr hk ha hd c
  have mono : ∀ x y z, x ≤ y → stripFormula f r a c x z ≤ stripFormula f r a c y z := by
    intro x y z h
    apply hf.le_iff_le.mp
    rw [eqn, eqn]
    exact hu.2.2.2 _ (hf.monotone bot_le) _ (hf.monotone bot_le) _ (hf.monotone bot_le)
      (hf.monotone h)
  refine ⟨strip_comm _ _ _ _, ?_, mono, ?_⟩
  · intro x y z
    apply hf.injective
    rw [eqn, eqn, eqn, eqn]
    exact hu.2.2.1 _ (hf.monotone bot_le) _ (hf.monotone bot_le) _ (hf.monotone bot_le)
  · intro x y z h
    rw [strip_comm f r a c z x, strip_comm f r a c z y]
    exact mono x y z h

theorem strip_exact {L : Type} [LinearOrder L] [BoundedOrder L]
    {f : L → EReal} {r : EReal → L} {a b c : L}
    (hb : b ≤ a) (hc : a ≤ c) (hf : StrictMono f) (hz : f b = 0) (hr : upInv f r)
    (hk : upClosure f a) :
    twoAt (stripFormula f r a c) b a c ↔ a < c ∨ a = ⊤ := by
  have hd := (hf.monotone (bot_le (a := b))).trans_eq hz
  have ha := hz.symm.trans_le (hf.monotone hb)
  have eqn := strip_transfer hf.monotone hr hk ha hd c
  constructor
  · intro h
    rcases hc.eq_or_lt with rfl | k
    · right
      by_contra he
      have ht := hf (lt_top_iff_ne_top.mpr he)
      have hu := eqn a ⊤
      rw [h.2.2.2.2 ⊤ le_top] at hu
      simp [layered, ha.not_gt, (ha.trans ht.le).not_gt, upperZone, ht.not_ge, ht.ne.symm] at hu
    · exact .inl k
  · intro h
    refine ⟨strip_regular hf hr hk ha hd c, hb, hc, ?_, ?_⟩
    · intro x hx
      apply hf.injective
      rw [eqn, hz]
      exact layered_lo_id ha (f c) _ (hf.monotone hx)
    · intro x hx
      apply hf.injective
      rw [eqn]
      exact layered_hi_id ha (hf.monotone hc) _ (hf.monotone hx)
        (h.imp (fun k ↦ hf k) (fun k ↦ congrArg f (le_antisymm (le_top.trans_eq k.symm) hx)))

abbrev UInterval := ↥unitInterval

def claim_19 : Prop :=
  ∀ (b a c : UInterval) (f : UInterval → EReal),
    b ≤ a → a ≤ c → Function.Injective f → Monotone f → f b = 0 →
    (upAssumptions f b a c ↔ upClosure f a)

theorem prove_claim_19 : claim_19 := by
  intro b a c f hb hc hi hm hz
  exact ⟨fun h ↦ h.2.2.2.2.2.1, fun hk ↦ ⟨hb, hc, hi, hm, hz, hk,
    fun x y _ _ ↦ le_total x y, fun x y _ _ _ _ ↦ le_total x y,
    fun x y _ ↦ le_total x y, fun _ _ _ _ _ _ _ _ z _ ↦ le_total z _⟩⟩

def claim_20 : Prop :=
  ∀ (b a c : UInterval) (f : UInterval → EReal) (r : EReal → UInterval),
    b ≤ a → a ≤ c → Function.Injective f → Monotone f → f b = 0 →
    upClosure f a → upInv f r → twoAt (stripFormula f r a c) b a c

noncomputable def intervalGen (x : UInterval) : EReal := ((x : ℝ) : EReal)

theorem iGenMono : StrictMono intervalGen := fun _ _ h ↦ EReal.coe_lt_coe_iff.mpr h

theorem iGen0 : intervalGen ⊥ = 0 := EReal.coe_zero

theorem iGenClosed : upClosure intervalGen ⊥ := by
  intro x y _
  have hx := iGen0.symm.trans_le (iGenMono.monotone (bot_le (a := x)))
  have hy := iGen0.symm.trans_le (iGenMono.monotone (bot_le (a := y)))
  exact .inl ⟨⊥, (min_eq_right (iGen0.trans_le (add_nonneg hx hy))).symm⟩

theorem refute_claim_20 : ¬ claim_20 := by
  intro h
  obtain ⟨r, hr⟩ := (hasBothInverses iGenMono.injective).1
  have hu := h ⊥ ⊥ ⊥ intervalGen r le_rfl le_rfl iGenMono.injective iGenMono.monotone
    iGen0 iGenClosed hr
  exact ((strip_exact le_rfl le_rfl iGenMono iGen0 hr iGenClosed).mp hu).elim
    (lt_irrefl _) bot_ne_top

theorem iGenNoLocalId {r : EReal → UInterval} (hr : upInv intervalGen r)
    (e t : UInterval) (ht : ⊥ < t) :
    ¬ ∀ x, x ≤ t → stripFormula intervalGen r ⊥ ⊥ e x = x := by
  intro hn
  have h := strip_transfer iGenMono.monotone hr iGenClosed iGen0.ge iGen0.le ⊥ e
  rcases eq_or_lt_of_le (bot_le (a := e)) with rfl | he
  · have h' := h t
    have pt := iGen0.symm.trans_lt (iGenMono ht)
    rw [hn t le_rfl] at h'
    simp [layered, upperZone, iGen0, pt.not_gt, pt.not_ge, pt.ne.symm] at h'
  · obtain ⟨x, hx, hxt⟩ := exists_between (lt_min he ht)
    have h' := h x
    have px := iGen0.symm.trans_lt (iGenMono hx)
    have xe := iGenMono ((lt_min_iff.mp hxt).1)
    have pe := px.trans xe
    rw [hn x (lt_min_iff.mp hxt).2.le] at h'
    simp [layered, upperZone, posZone, iGen0, px.not_gt, pe.not_gt, px.not_ge, pe.not_ge,
      xe.le, xe.ne] at h'

theorem iGenNoTriple {r : EReal → UInterval} (hr : upInv intervalGen r) :
    ¬ ∃ b a c, twoAt (stripFormula intervalGen r ⊥ ⊥) b a c := by
  rintro ⟨b, a, c, _, _, _, hu, hv⟩
  rcases eq_or_lt_of_le (bot_le (a := a)) with rfl | h
  · exact iGenNoLocalId hr c ⊤ bot_lt_top (fun x _ ↦ hv x bot_le)
  · exact iGenNoLocalId hr b a h hu

abbrev Bin (A : Type) := A → A → A

structure Chart (n : ℕ) where
  base : Fin n
  peak : Fin n
  le : Fin n → Fin n → Bool
  j : Bin (Fin n)
  m : Bin (Fin n)
  single : ∀ x, le x x ∧ le base x ∧ le x peak
  pairs : ∀ x y, (le x y → le y x → x = y) ∧
    le x (j x y) ∧ le y (j x y) ∧ le (m x y) x ∧ le (m x y) y
  trans : ∀ x y z, le x y → le y z → le x z
  upper : ∀ x y z, le x z → le y z → le (j x y) z
  lower : ∀ x y z, le x y → le x z → le x (m y z)

variable {N : ℕ}

structure Dot (M : Chart N) where
  id : Fin N
  deriving DecidableEq

variable {M : Chart N}

theorem dot_inj : Function.Injective (Dot.id (M:=M)) := by rintro ⟨x⟩ ⟨y⟩ e;cases e;rfl

instance chartLat : Lattice (Dot M) where
  le x y := M.le x.id y.id
  le_refl x := (M.single _).1
  le_trans _ _ _ := M.trans _ _ _
  le_antisymm _ _ h g := dot_inj ((M.pairs _ _).1 h g)
  sup x y := ⟨M.j x.id y.id⟩
  le_sup_left _ _ := (M.pairs _ _).2.1
  le_sup_right _ _ := (M.pairs _ _).2.2.1
  sup_le _ _ _ := M.upper _ _ _
  inf x y := ⟨M.m x.id y.id⟩
  inf_le_left _ _ := (M.pairs _ _).2.2.2.1
  inf_le_right _ _ := (M.pairs _ _).2.2.2.2
  le_inf _ _ _ := M.lower _ _ _

instance chartBounds : BoundedOrder (Dot M) where
  top := ⟨M.peak⟩
  bot := ⟨M.base⟩
  le_top _ := (M.single _).2.2
  bot_le _ := (M.single _).2.1


def op (M : Chart N) (p : Bin (Fin N)) (x y : Dot M) : Dot M := ⟨p x.id y.id⟩


instance chartDec (x y : Dot M) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (M.le x.id y.id = true))

instance allDots (P : Dot M → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (∀ i : Fin N, P ⟨i⟩)
    ⟨fun a x => a x.id,fun a i => a ⟨i⟩⟩

instance chartLT (x y : Dot M) : Decidable (x < y) :=
  decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

def drawing1 : Chart 16 where
  base := 0
  peak := 15
  le x y := Nat.testBit (![65535,65534,65532,65304,64272,64496,63936,63616,63744,61952,50176,63488,61440,57344,49152,32768] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
    ![1,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
    ![2,2,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
    ![3,3,3,3,4,4,8,11,8,9,10,11,12,13,14,15],
    ![4,4,4,4,4,4,8,11,8,9,14,11,12,13,14,15],
    ![5,5,5,4,4,5,6,7,8,9,14,11,12,13,14,15],
    ![6,6,6,8,8,6,6,7,8,12,14,11,12,13,14,15],
    ![7,7,7,11,11,7,7,7,11,12,14,11,12,13,14,15],
    ![8,8,8,8,8,8,8,11,8,12,14,11,12,13,14,15],
    ![9,9,9,9,9,9,12,12,12,9,14,12,12,13,14,15],
    ![10,10,10,10,14,14,14,14,14,14,10,14,14,14,14,15],
    ![11,11,11,11,11,11,11,11,11,12,14,11,12,13,14,15],
    ![12,12,12,12,12,12,12,12,12,12,14,12,12,13,14,15],
    ![13,13,13,13,13,13,13,13,13,13,14,13,13,13,14,15],
    ![14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,15],
    ![15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]]
  m := ![![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
    ![0,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
    ![0,1,2,3,3,2,2,2,3,3,3,3,3,3,3,3],
    ![0,1,2,3,4,5,5,5,4,4,3,4,4,4,4,4],
    ![0,1,2,2,5,5,5,5,5,5,2,5,5,5,5,5],
    ![0,1,2,2,5,5,6,6,6,5,2,6,6,6,6,6],
    ![0,1,2,2,5,5,6,7,6,5,2,7,7,7,7,7],
    ![0,1,2,3,4,5,6,6,8,4,3,8,8,8,8,8],
    ![0,1,2,3,4,5,5,5,4,9,3,4,9,9,9,9],
    ![0,1,2,3,3,2,2,2,3,3,10,3,3,3,10,10],
    ![0,1,2,3,4,5,6,7,8,4,3,11,11,11,11,11],
    ![0,1,2,3,4,5,6,7,8,9,3,11,12,12,12,12],
    ![0,1,2,3,4,5,6,7,8,9,3,11,12,13,13,13],
    ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,14],
    ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

abbrev Dia1 := Dot drawing1
def b1 : Dia1 := ⟨5⟩
def a1 : Dia1 := ⟨8⟩
def c1 : Dia1 := ⟨12⟩

def drawing2 : Chart 16 where
  base := 0
  peak := 15
  le x y := Nat.testBit (![65535,65534,64508,64280,64272,64496,63936,63616,63744,61952,50176,63488,61440,57344,49152,32768] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
    ![1,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
    ![2,2,2,3,4,5,6,7,8,9,14,11,12,13,14,15],
    ![3,3,3,3,4,4,8,11,8,9,14,11,12,13,14,15],
    ![4,4,4,4,4,4,8,11,8,9,14,11,12,13,14,15],
    ![5,5,5,4,4,5,6,7,8,9,14,11,12,13,14,15],
    ![6,6,6,8,8,6,6,7,8,12,14,11,12,13,14,15],
    ![7,7,7,11,11,7,7,7,11,12,14,11,12,13,14,15],
    ![8,8,8,8,8,8,8,11,8,12,14,11,12,13,14,15],
    ![9,9,9,9,9,9,12,12,12,9,14,12,12,13,14,15],
    ![10,10,14,14,14,14,14,14,14,14,10,14,14,14,14,15],
    ![11,11,11,11,11,11,11,11,11,12,14,11,12,13,14,15],
    ![12,12,12,12,12,12,12,12,12,12,14,12,12,13,14,15],
    ![13,13,13,13,13,13,13,13,13,13,14,13,13,13,14,15],
    ![14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,15],
    ![15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]]
  m := ![![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
    ![0,1,2,2,2,2,2,2,2,2,1,2,2,2,2,2],
    ![0,1,2,3,3,2,2,2,3,3,1,3,3,3,3,3],
    ![0,1,2,3,4,5,5,5,4,4,1,4,4,4,4,4],
    ![0,1,2,2,5,5,5,5,5,5,1,5,5,5,5,5],
    ![0,1,2,2,5,5,6,6,6,5,1,6,6,6,6,6],
    ![0,1,2,2,5,5,6,7,6,5,1,7,7,7,7,7],
    ![0,1,2,3,4,5,6,6,8,4,1,8,8,8,8,8],
    ![0,1,2,3,4,5,5,5,4,9,1,4,9,9,9,9],
    ![0,1,1,1,1,1,1,1,1,1,10,1,1,1,10,10],
    ![0,1,2,3,4,5,6,7,8,4,1,11,11,11,11,11],
    ![0,1,2,3,4,5,6,7,8,9,1,11,12,12,12,12],
    ![0,1,2,3,4,5,6,7,8,9,1,11,12,13,13,13],
    ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,14],
    ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

abbrev Dia2 := Dot drawing2
def b2 : Dia2 := ⟨5⟩
def a2 : Dia2 := ⟨8⟩
def c2 : Dia2 := ⟨12⟩

def gen0 : Dia1 → ℤ := fun x ↦ ![-11,-8,-4,6,12,0,9,14,15,13,11,17,18,20,22,24] x.id
def printedTable : Bin (Fin 16) := ![![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1],
    ![0,0,1,2,2,2,2,2,2,2,2,2,2,2,2,2],
    ![0,1,2,4,8,3,8,8,8,8,8,8,8,8,8,8],
    ![0,1,2,8,8,4,8,8,8,8,8,8,8,8,8,8],
    ![0,1,2,3,4,5,6,8,8,8,8,8,8,8,8,8],
    ![0,1,2,8,8,6,8,8,8,8,8,8,8,8,8,8],
    ![0,1,2,8,8,8,8,8,8,8,8,8,8,8,8,8],
    ![0,1,2,8,8,8,8,8,8,8,8,8,8,8,8,8],
    ![0,1,2,8,8,8,8,8,8,8,8,8,8,8,8,8],
    ![0,1,2,8,8,8,8,8,8,8,8,8,8,8,8,8],
    ![0,1,2,8,8,8,8,8,8,8,8,11,11,13,14,15],
    ![0,1,2,8,8,8,8,8,8,8,8,11,12,13,14,15],
    ![0,1,2,8,8,8,8,8,8,8,8,13,13,13,14,15],
    ![0,1,2,8,8,8,8,8,8,8,8,14,14,14,14,15],
    ![0,1,2,8,8,8,8,8,8,8,8,15,15,15,15,15]]

def gen1 : Dia1 → ℤ := fun x ↦ ![-11,-8,-4,6,10,0,9,14,15,13,11,17,18,20,22,24] x.id

def gen2 : Dia1 → ℤ := fun x ↦ ![-11,-8,-4,6,9,0,12,14,15,13,11,17,18,20,22,24] x.id

def gen3 : Dia2 → ℤ := fun x ↦ ![-11,-8,-4,6,12,0,9,14,15,13,11,17,18,20,22,24] x.id

def gen4 : Dia1 → ℤ := fun x ↦ ![-11,-8,-4,6,12,0,9,14,15,13,19,17,18,20,22,24] x.id

def gen5 : Dia1 → ℤ := fun x ↦ ![-11,-8,-4,9,13,0,6,12,15,14,11,17,18,20,22,24] x.id

instance someDot (P : Dot M → Prop) [DecidablePred P] : Decidable (∃ x, P x) :=
  decidable_of_iff (∃ i : Fin N, P ⟨i⟩)
    ⟨fun ⟨i, h⟩ ↦ ⟨⟨i⟩, h⟩, fun ⟨x, h⟩ ↦ ⟨x.id, h⟩⟩

theorem dotsHaveInverse {f : Dot M → EReal} (hi : Function.Injective f) : ∃ r, upInv f r := by
  let : Fintype (Dot M) := Fintype.ofInjective Dot.id dot_inj
  let : CompleteLattice (Dot M) := Fintype.toCompleteLattice (Dot M)
  exact (hasBothInverses hi).1

noncomputable def encodeGen (g : Dot M → ℤ) : Dot M → EReal := fun x ↦ zReal (g x)

def genLaws (g : Dot M → ℤ) (b a c : Dot M) : Prop :=
  b ≤ a ∧ a ≤ c ∧ g b = 0 ∧ (∀ x y, g x = g y → x = y) ∧ (∀ x y, x ≤ y → g x ≤ g y) ∧
  ∀ x, -11 ≤ g x ∧ g x ≤ 24

theorem hInj {g : Dot M → ℤ} {b a c : Dot M} (h : genLaws g b a c) :
    Function.Injective (encodeGen g) :=
  fun x y he ↦ h.2.2.2.1 x y (zReal_eq.mp he)

theorem hMon {g : Dot M → ℤ} {b a c : Dot M} (h : genLaws g b a c) :
    Monotone (encodeGen g) :=
  fun x y he ↦ zReal_le.mpr (h.2.2.2.2.1 x y he)

def smallD (v x y : ℤ) : Prop :=
  ((0 ≤ x ∧ x ≤ v) ∧ (0 ≤ y ∧ y ≤ v)) ∨ (x ≤ 0 ∧ y ≤ 0)

def smallPart (g : Dot M → ℤ) (x z : Dot M) : Prop :=
  ∃ w, g x = g z + g w ∧ 0 < g z * g w

def checkOne (g : Dot M → ℤ) (a : Dot M) : Prop :=
  ∀ x y, smallD (g a) (g x) (g y) →
    (∃ z, g z = min (g x + g y) (g a)) ∨ min (g x + g y) (g a) < g ⊥

def checkTwo (g : Dot M → ℤ) (a : Dot M) : Prop :=
  ∀ x y, related x y ∨ ¬ smallD (g a) (g x) (g y) ∨
    ¬ (∃ z, smallPart g x z ∧ smallPart g y z)

def checkThree (g : Dot M → ℤ) (b a : Dot M) : Prop :=
  ∀ x y, g x < 0 → 0 < g y → g y ≤ g a → x < b → related x y

def checkFour (g : Dot M → ℤ) (a : Dot M) : Prop :=
  ∀ x y, (g a ≤ g x ∧ g x < g y) ∨ (g x < 0 ∧ 0 < g a ∧ g a ≤ g y) → related x y

def checkFive (g : Dot M → ℤ) (a : Dot M) : Prop :=
  ∀ x y, 0 < g x → g x < g a → 0 < g y → g y < g a → 0 < g x + g y →
    g x + g y ≤ g a → ∀ z, g z = g x + g y → related z a

theorem smallPart_iff (g : Dot M → ℤ) (x z : Dot M) :
    properPart (Set.range (encodeGen g)) (encodeGen g x) (encodeGen g z) ↔ smallPart g x z := by
  constructor
  · rintro ⟨_, _, _, _, _, ⟨w, rfl⟩, he, hp⟩
    simp only [encodeGen, zReal_add, zReal_eq, zReal_mul, ← zReal_zero, zReal_lt] at he hp
    exact ⟨w, he, hp⟩
  · rintro ⟨w, he, hp⟩
    refine ⟨Set.mem_range_self _, Set.mem_range_self _, ?_, ?_, encodeGen g w,
      Set.mem_range_self _, ?_, ?_⟩
    · simp only [encodeGen, ← zReal_zero, ne_eq, zReal_eq]
      rw [Int.mul_pos_iff] at hp
      omega
    · simp only [encodeGen, ← zReal_zero, ne_eq, zReal_eq]
      rw [Int.mul_pos_iff] at hp
      omega
    · simp only [encodeGen, zReal_add, he]
    · simp only [encodeGen, zReal_mul, ← zReal_zero, zReal_lt, hp]

theorem condOne (g : Dot M → ℤ) (a : Dot M) :
    upClosure (encodeGen g) a ↔ checkOne g a := by
  simp only [upClosure, checkOne, pairUp, inUp, smallD, Set.mem_range, encodeGen, zReal_add,
    zReal_min, ← zReal_zero, zReal_eq, zReal_le, zReal_lt]

theorem condTwo (g : Dot M → ℤ) (a : Dot M) :
    commonTest (encodeGen g) (pairUp (encodeGen g a)) ↔ checkTwo g a := by
  simp only [commonTest, smallPart_iff]
  simp only [checkTwo, pairUp, inUp, smallD, encodeGen,
    ← zReal_zero, zReal_le]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  constructor
  · intro h
    by_cases hc : related x y
    · exact .inl hc
    · right
      by_cases hd : smallD (g a) (g x) (g y)
      · exact .inr (fun he ↦ hc (h hd he))
      · exact .inl hd
  · rintro (h | h | h) hd he
    · exact h
    · exact (h hd).elim
    · exact (h he).elim

theorem condThree (g : Dot M → ℤ) (b a : Dot M) :
    upCross (encodeGen g) b a ↔ checkThree g b a := by
  simp only [upCross, checkThree, encodeGen, ← zReal_zero, zReal_le, zReal_lt]

theorem condFour (g : Dot M → ℤ) (a : Dot M) :
    upCmp (encodeGen g) a ↔ checkFour g a := by
  simp only [upCmp, checkFour, encodeGen, ← zReal_zero, zReal_le, zReal_lt]

theorem condFive (g : Dot M → ℤ) (a : Dot M) :
    upSumCmp (encodeGen g) a ↔ checkFive g a := by
  simp only [upSumCmp, checkFive, encodeGen, zReal_add, ← zReal_zero, zReal_le, zReal_lt,
    zReal_eq]

instance dotRelated (x y : Dot M) : Decidable (related x y) := by
  unfold related
  infer_instance

theorem fa_member {L : Type} [LE L] {f : L → EReal} (hi : Function.Injective f) (x a : L) :
    f x ∈ faSet f a ↔ 0 < f x ∧ f x < f a ∧ ¬ related x a := by
  constructor
  · rintro ⟨z, h, k⟩
    exact hi h ▸ k
  · exact fun h ↦ ⟨x, rfl, h⟩

def numStep (g : Dot M → ℤ) (a c x y : Dot M) : ℤ :=
  let u := g x
  let v := g y
  let w := g a
  if u ≤ 0 ∧ v ≤ 0 then u + v
  else if (0 ≤ u ∧ u ≤ w) ∧ (0 ≤ v ∧ v ≤ w) ∧ related x a ∧ related y a then min (u + v) w
  else if (w < u ∧ (0 ≤ v ∧ v ≤ w)) ∨ ((0 ≤ u ∧ u ≤ w) ∧ w < v) ∨
    ((0 ≤ u ∧ u ≤ w) ∧ 0 < v ∧ v < w ∧ ¬ related y a) ∨
    ((0 < u ∧ u < w ∧ ¬ related x a) ∧ (0 ≤ v ∧ v ≤ w)) then w
  else if w < u ∧ w < v ∧ (g c < u ∨ g c < v) then max u v else min u v

theorem realizeStep {g : Dot M → ℤ} (hi : Function.Injective (encodeGen g))
    {r : EReal → Dot M} (hr : upInv (encodeGen g) r) (a c x y : Dot M) :
    upFormula (encodeGen g) r a c x y = r (zReal (numStep g a c x y)) := by
  have ha : r (zReal (g a)) = a := hr.1 a
  simp only [upFormula, mixUp, fa_member hi, highPair, inUp, numStep]
  simp only [encodeGen, zReal_add, zReal_min, zReal_max, ← zReal_zero, zReal_le, zReal_lt,
    apply_ite zReal, apply_ite r, ha]

def certInv (g : Dot M → ℤ) (t : ℤ) (z : Dot M) : Prop :=
  g z = t ∨ (z = ⊥ ∧ t < g ⊥) ∨
  ((∀ i, g i ≠ t) ∧ ∀ k, k ≤ z ↔ ∀ i, t < g i → k ≤ i)

theorem realizeValue {g : Dot M → ℤ} (hm : Monotone (encodeGen g))
    {r : EReal → Dot M} (hr : upInv (encodeGen g) r) (t : ℤ) (z : Dot M)
    (hv : certInv g t z) : r (zReal t) = z := by
  rcases hv with he | ⟨rfl, ht⟩ | ⟨hne, hglb⟩
  · rw [← he]
    exact hr.1 z
  · have hb : zReal t < encodeGen g ⊥ := zReal_lt.mpr ht
    have hn : zReal t ∉ Set.range (encodeGen g) := by
      rintro ⟨w, hw⟩
      exact hb.not_ge ((hm (bot_le (a := w))).trans_eq hw)
    exact le_bot_iff.mp ((hr.2 _ hn).1 hb)
  · have hn : zReal t ∉ Set.range (encodeGen g) := by
      rintro ⟨w, hw⟩
      exact hne w (zReal_eq.mp hw)
    refine (hr.2 _ hn).unique (isGLB_iff_le_iff.mpr ?_)
    intro k
    refine (hglb k).trans ⟨fun h i hi ↦ h i (zReal_lt.mp hi), ?_⟩
    exact fun h i hi ↦ h (zReal_lt.mpr hi)

def computed (g : Dot M → ℤ) (a c : Dot M) (U : Bin (Dot M)) : Prop :=
  ∀ x y, certInv g (numStep g a c x y) (U x y)

theorem agreeCode {g : Dot M → ℤ} {U : Bin (Dot M)} {b a c : Dot M}
    (h : genLaws g b a c) (hU : computed g a c U)
    {r : EReal → Dot M} (hr : upInv (encodeGen g) r) :
    upFormula (encodeGen g) r a c = U := by
  funext x y
  rw [realizeStep (hInj h) hr]
  exact realizeValue (hMon h) hr _ _ (hU x y)

def packedGrid (t : ℕ) (i j : Fin 16) : Fin 16 :=
  ⟨(t >>> (4 * (i.val * 16 + j.val))) % 16, Nat.mod_lt _ (by decide)⟩

def table0 : Bin Dia1 := op drawing1 (packedGrid
  0xfffff88888888210feeee88888888210feddd88888888210fedcb88888888210fedbb8888888821088888888888882108888888888888210888888888888821088888888888882108888888888688210888888888654321088888888884882108888888888384210222222222222210011111111111110000000000000000000)

def table1 : Bin Dia1 := op drawing1 (packedGrid
  0xfffff88888888210feeee88888888210feddd88888888210fedcb88888888210fedbb8888888821088888888888882108888888888888210888888888888821088888888888882108888888888688210888888888654321088888888884882108888888888385210222222222222210011111111111110000000000000000000)

def table2 : Bin Dia1 := op drawing1 (packedGrid
  0xfffff88888888210feeee88888888210feddd88888888210fedcb88888888210fedbb8888888821088888888888882108888888888888210888888888888821088888888888882108888888888688210888888888654321088888888884882108888888888386210222222222222210011111111111110000000000000000000)

def table3 : Bin Dia2 := op drawing2 (packedGrid
  0xfffff88888888210feeee88888888210feddd88888888210fedcb88888888210fedbb8888888821088888888888882108888888888888210888888888888821088888888888882108888888888688210888888888654321088888888884882108888888888384210222222222222210011111111111110000000000000000000)

def table4 : Bin Dia1 := op drawing1 (packedGrid
  0xffffff8888888210feeeee8888888210fedddd8888888210fedcba8888888210fedbba8888888210fedaaa88888882108888888888888210888888888888821088888888888882108888888888688210888888888654321088888888884882108888888888384210222222222222210011111111111110000000000000000000)

def table5 : Bin Dia1 := op drawing1 (packedGrid
  0xfffff88888888210feeee88888888210feddd88888888210fedcb88888888210fedbb8888888821088888888888882108888888888888210888888888888821088888888888882108888888887688210888888888654321088888888884882108888888888388210222222222222210011111111111110000000000000000000)

theorem laws0 : genLaws gen0 b1 a1 c1 := by
  unfold genLaws
  decide +kernel

theorem conditions0 :
    upClosure (encodeGen gen0) a1 ∧
    commonTest (encodeGen gen0) (pairUp ((encodeGen gen0) a1)) ∧
    upCross (encodeGen gen0) b1 a1 ∧
    upCmp (encodeGen gen0) a1 ∧
    upSumCmp (encodeGen gen0) a1 := by
  rw [condOne, condTwo, condThree, condFour, condFive]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold checkOne smallD
    decide +kernel
  · unfold checkTwo smallD related smallPart
    decide +kernel
  · unfold checkThree related
    decide +kernel
  · unfold checkFour related
    decide +kernel
  · unfold checkFive related
    decide +kernel

theorem verifiedTable0 : computed gen0 a1 c1 table0 := by
  unfold computed certInv
  decide +kernel

theorem laws1 : genLaws gen1 b1 a1 c1 := by
  unfold genLaws
  decide +kernel

theorem conditions1 :
    ¬ upClosure (encodeGen gen1) a1 ∧
    commonTest (encodeGen gen1) (pairUp ((encodeGen gen1) a1)) ∧
    upCross (encodeGen gen1) b1 a1 ∧
    upCmp (encodeGen gen1) a1 ∧
    upSumCmp (encodeGen gen1) a1 := by
  rw [condOne, condTwo, condThree, condFour, condFive]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold checkOne smallD
    decide +kernel
  · unfold checkTwo smallD related smallPart
    decide +kernel
  · unfold checkThree related
    decide +kernel
  · unfold checkFour related
    decide +kernel
  · unfold checkFive related
    decide +kernel

theorem verifiedTable1 : computed gen1 a1 c1 table1 := by
  unfold computed certInv
  decide +kernel

theorem laws2 : genLaws gen2 b1 a1 c1 := by
  unfold genLaws
  decide +kernel

theorem conditions2 :
    upClosure (encodeGen gen2) a1 ∧
    commonTest (encodeGen gen2) (pairUp ((encodeGen gen2) a1)) ∧
    upCross (encodeGen gen2) b1 a1 ∧
    upCmp (encodeGen gen2) a1 ∧
    upSumCmp (encodeGen gen2) a1 := by
  rw [condOne, condTwo, condThree, condFour, condFive]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold checkOne smallD
    decide +kernel
  · unfold checkTwo smallD related smallPart
    decide +kernel
  · unfold checkThree related
    decide +kernel
  · unfold checkFour related
    decide +kernel
  · unfold checkFive related
    decide +kernel

theorem verifiedTable2 : computed gen2 a1 c1 table2 := by
  unfold computed certInv
  decide +kernel

theorem laws3 : genLaws gen3 b2 a2 c2 := by
  unfold genLaws
  decide +kernel

theorem conditions3 :
    upClosure (encodeGen gen3) a2 ∧
    commonTest (encodeGen gen3) (pairUp ((encodeGen gen3) a2)) ∧
    ¬ upCross (encodeGen gen3) b2 a2 ∧
    upCmp (encodeGen gen3) a2 ∧
    upSumCmp (encodeGen gen3) a2 := by
  rw [condOne, condTwo, condThree, condFour, condFive]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold checkOne smallD
    decide +kernel
  · unfold checkTwo smallD related smallPart
    decide +kernel
  · unfold checkThree related
    decide +kernel
  · unfold checkFour related
    decide +kernel
  · unfold checkFive related
    decide +kernel

theorem verifiedTable3 : computed gen3 a2 c2 table3 := by
  unfold computed certInv
  decide +kernel

theorem laws4 : genLaws gen4 b1 a1 c1 := by
  unfold genLaws
  decide +kernel

theorem conditions4 :
    upClosure (encodeGen gen4) a1 ∧
    commonTest (encodeGen gen4) (pairUp ((encodeGen gen4) a1)) ∧
    upCross (encodeGen gen4) b1 a1 ∧
    ¬ upCmp (encodeGen gen4) a1 ∧
    upSumCmp (encodeGen gen4) a1 := by
  rw [condOne, condTwo, condThree, condFour, condFive]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold checkOne smallD
    decide +kernel
  · unfold checkTwo smallD related smallPart
    decide +kernel
  · unfold checkThree related
    decide +kernel
  · unfold checkFour related
    decide +kernel
  · unfold checkFive related
    decide +kernel

theorem verifiedTable4 : computed gen4 a1 c1 table4 := by
  unfold computed certInv
  decide +kernel

theorem laws5 : genLaws gen5 b1 a1 c1 := by
  unfold genLaws
  decide +kernel

theorem conditions5 :
    upClosure (encodeGen gen5) a1 ∧
    ¬ commonTest (encodeGen gen5) (pairUp ((encodeGen gen5) a1)) ∧
    upCross (encodeGen gen5) b1 a1 ∧
    upCmp (encodeGen gen5) a1 ∧
    ¬ upSumCmp (encodeGen gen5) a1 := by
  rw [condOne, condTwo, condThree, condFour, condFive]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold checkOne smallD
    decide +kernel
  · unfold checkTwo smallD related smallPart
    decide +kernel
  · unfold checkThree related
    decide +kernel
  · unfold checkFour related
    decide +kernel
  · unfold checkFive related
    decide +kernel

theorem verifiedTable5 : computed gen5 a1 c1 table5 := by
  unfold computed certInv
  decide +kernel


theorem fromRows {A : Type} [LE A] {U : Bin A} (h : ∀ x y, U x y = U y x)
    (k : ∀ x y z, U (U x y) z = U x (U y z))
    (l : ∀ x y z, y ≤ z → U x y ≤ U x z) : regOp U := by
  refine ⟨h, k, ?_, fun x y z ↦ l z x y⟩
  intro x y z he
  rw [h x z, h y z]
  exact l z x y he

theorem valid0 : twoAt table0 b1 a1 c1 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  apply fromRows
  · decide +kernel
  · rintro ⟨x⟩
    fin_cases x <;> decide +kernel
  · rintro ⟨x⟩
    fin_cases x <;> decide +kernel

theorem valid2 : twoAt table2 b1 a1 c1 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  apply fromRows
  · decide +kernel
  · rintro ⟨x⟩
    fin_cases x <;> decide +kernel
  · rintro ⟨x⟩
    fin_cases x <;> decide +kernel

theorem valid3 : twoAt table3 b2 a2 c2 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  apply fromRows
  · decide +kernel
  · rintro ⟨x⟩
    fin_cases x <;> decide +kernel
  · rintro ⟨x⟩
    fin_cases x <;> decide +kernel

theorem inputOK {g : Dot M → ℤ} {b a c : Dot M} (h : genLaws g b a c) :
    Function.Injective (encodeGen g) ∧ Monotone (encodeGen g) ∧ encodeGen g b = 0 ∧
    ∀ x, encodeGen g x ∈ Set.Icc (zReal (-11)) (zReal 24) := by
  refine ⟨hInj h, hMon h, ?_, fun x ↦
    ⟨zReal_le.mpr (h.2.2.2.2.2 x).1, zReal_le.mpr (h.2.2.2.2.2 x).2⟩⟩
  rw [encodeGen, h.2.2.1, zReal_zero]

def claim_21 : Prop := upAssumptions (encodeGen gen0) b1 a1 c1

theorem prove_claim_21 : claim_21 :=
  ⟨laws0.1, laws0.2.1, hInj laws0, hMon laws0, (inputOK laws0).2.2.1, conditions0⟩

def claim_22 : Prop :=
  (∃ r, upInv (encodeGen gen0) r) ∧
  (∀ r, upInv (encodeGen gen0) r →
    upFormula (encodeGen gen0) r a1 c1 = op drawing1 printedTable) ∧
  twoAt (op drawing1 printedTable) b1 a1 c1

theorem prove_claim_22 : claim_22 := by
  have he : table0 = op drawing1 printedTable :=
    funext fun i ↦ funext fun j ↦
      (show ∀ x y, table0 x y = op drawing1 printedTable x y by decide +kernel) i j
  refine ⟨dotsHaveInverse (hInj laws0), fun _ h ↦ (agreeCode laws0 verifiedTable0 h).trans he, ?_⟩
  rw [← he]
  exact valid0

def validGen {M : Chart N} (g : Dot M → ℤ) (b : Dot M) : Prop :=
  Function.Injective (encodeGen g) ∧ Monotone (encodeGen g) ∧ encodeGen g b = 0 ∧
  ∀ x, encodeGen g x ∈ Set.Icc (zReal (-11)) (zReal 24)

def claim_23 : Prop :=
  validGen gen1 b1 ∧ validGen gen2 b1 ∧ validGen gen3 b2 ∧ validGen gen4 b1 ∧ validGen gen5 b1

theorem prove_claim_23 : claim_23 :=
  ⟨inputOK laws1, inputOK laws2, inputOK laws3, inputOK laws4, inputOK laws5⟩

def claim_24 : Prop :=
  ¬ upClosure (encodeGen gen1) a1 ∧
  commonTest (encodeGen gen1) (pairUp (encodeGen gen1 a1)) ∧
  upCross (encodeGen gen1) b1 a1 ∧ upCmp (encodeGen gen1) a1 ∧ upSumCmp (encodeGen gen1) a1 ∧
  gen1 ⟨3⟩ + gen1 ⟨3⟩ = 12 ∧ (∀ z, gen1 z ≠ 12) ∧ gen1 ⊥ < 12

theorem prove_claim_24 : claim_24 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := conditions1
  exact ⟨h1, h2, h3, h4, h5, by decide +kernel⟩

def witnessOne (U : Bin Dia1) : Prop :=
  U (U ⟨3⟩ ⟨3⟩) ⟨4⟩ = U b1 ⟨4⟩ ∧ U b1 ⟨4⟩ = ⟨4⟩ ∧ (⟨4⟩ : Dia1) ≠ a1 ∧
  a1 = U ⟨3⟩ a1 ∧ U ⟨3⟩ a1 = U ⟨3⟩ (U ⟨3⟩ ⟨4⟩)

def claim_25 : Prop :=
  ∀ r, upInv (encodeGen gen1) r →
    witnessOne (upFormula (encodeGen gen1) r a1 c1) ∧
    ¬ twoAt (upFormula (encodeGen gen1) r a1 c1) b1 a1 c1

theorem prove_claim_25 : claim_25 := by
  intro r hr
  rw [agreeCode laws1 verifiedTable1 hr]
  refine ⟨by unfold witnessOne; decide +kernel, ?_⟩
  intro h
  exact (by decide +kernel :
    table1 (table1 ⟨3⟩ ⟨3⟩) ⟨4⟩ ≠ table1 ⟨3⟩ (table1 ⟨3⟩ ⟨4⟩)) (h.1.2.1 _ _ _)

def claim_26 : Prop :=
  upClosure (encodeGen gen2) a1 ∧ upCross (encodeGen gen2) b1 a1 ∧
  upCmp (encodeGen gen2) a1 ∧ upSumCmp (encodeGen gen2) a1 ∧
  ¬ commonTest (encodeGen gen2) (pairUp (encodeGen gen2 a1))

theorem refute_claim_26 : ¬ claim_26 := fun h ↦ h.2.2.2.2 conditions2.2.1

def claim_27 : Prop :=
  properPart (Set.range (encodeGen gen2)) (encodeGen gen2 ⟨6⟩) (encodeGen gen2 ⟨3⟩) ∧
  properPart (Set.range (encodeGen gen2)) (encodeGen gen2 ⟨3⟩) (encodeGen gen2 ⟨3⟩) ∧
  ¬ related (⟨3⟩ : Dia1) ⟨6⟩

theorem refute_claim_27 : ¬ claim_27 := by
  unfold claim_27
  rw [smallPart_iff, smallPart_iff]
  unfold smallPart
  decide +kernel

def claim_28 : Prop :=
  ∀ r, upInv (encodeGen gen2) r →
    let U := upFormula (encodeGen gen2) r a1 c1
    U ⟨3⟩ b1 = ⟨3⟩ ∧ ¬ related (⟨3⟩ : Dia1) ⟨6⟩ ∧ U ⟨3⟩ ⟨3⟩ = ⟨6⟩ ∧ b1 ≤ ⟨3⟩ ∧
    ¬ twoAt U b1 a1 c1

theorem refute_claim_28 : ¬ claim_28 := by
  intro h
  obtain ⟨r, hr⟩ := dotsHaveInverse (hInj laws2)
  have k := h r hr
  rw [agreeCode laws2 verifiedTable2 hr] at k
  exact k.2.2.2.2 valid2

theorem actualStepTwo : table2 ⟨3⟩ b1 = ⟨3⟩ ∧ ¬ related (⟨3⟩ : Dia1) ⟨6⟩ ∧
    table2 ⟨3⟩ ⟨3⟩ = ⟨6⟩ ∧ ¬ related b1 ⟨3⟩ := by decide +kernel

def claim_29 : Prop :=
  upClosure (encodeGen gen3) a2 ∧ commonTest (encodeGen gen3) (pairUp (encodeGen gen3 a2)) ∧
  ¬ upCross (encodeGen gen3) b2 a2 ∧ upCmp (encodeGen gen3) a2 ∧ upSumCmp (encodeGen gen3) a2 ∧
  gen3 ⟨2⟩ < 0 ∧ (⟨2⟩ : Dia2) < b2 ∧ ¬ related (⟨2⟩ : Dia2) ⟨10⟩

theorem prove_claim_29 : claim_29 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := conditions3
  exact ⟨h1, h2, h3, h4, h5, by decide +kernel⟩

def claim_30 : Prop :=
  ∀ r, upInv (encodeGen gen3) r →
    let U := upFormula (encodeGen gen3) r a2 c2
    U ⟨2⟩ ⟨10⟩ = ⟨2⟩ ∧ U b2 ⟨10⟩ = ⟨10⟩ ∧ ¬ related (U ⟨2⟩ ⟨10⟩) (U b2 ⟨10⟩) ∧
    (⟨2⟩ : Dia2) < b2 ∧ ¬ twoAt U b2 a2 c2

theorem refute_claim_30 : ¬ claim_30 := by
  intro h
  obtain ⟨r, hr⟩ := dotsHaveInverse (hInj laws3)
  have k := h r hr
  rw [agreeCode laws3 verifiedTable3 hr] at k
  exact k.2.2.2.2 valid3

theorem actualStepThree : table3 ⟨2⟩ ⟨10⟩ = ⟨2⟩ ∧ table3 b2 ⟨10⟩ = a2 ∧
    a2 ≠ (⟨10⟩ : Dia2) ∧ (⟨2⟩ : Dia2) ≤ a2 := by decide +kernel

def claim_31 : Prop :=
  upClosure (encodeGen gen4) a1 ∧ commonTest (encodeGen gen4) (pairUp (encodeGen gen4 a1)) ∧
  upCross (encodeGen gen4) b1 a1 ∧ upSumCmp (encodeGen gen4) a1 ∧
  ¬ upCmp (encodeGen gen3) a2 ∧ gen4 a1 < gen4 ⟨11⟩ ∧ gen4 ⟨11⟩ < gen4 ⟨13⟩ ∧
  ¬ related (⟨10⟩ : Dia1) ⟨13⟩

theorem refute_claim_31 : ¬ claim_31 := fun h ↦ h.2.2.2.2.1 conditions3.2.2.2.1

theorem actualStepFour : ¬ upCmp (encodeGen gen4) a1 ∧ gen4 a1 < gen4 ⟨11⟩ ∧
    gen4 ⟨11⟩ < gen4 ⟨13⟩ ∧ ¬ related (⟨10⟩ : Dia1) ⟨13⟩ :=
  ⟨conditions4.2.2.2.1, by decide +kernel⟩

def claim_32 : Prop :=
  ∀ r, upInv (encodeGen gen4) r →
    let U := upFormula (encodeGen gen4) r a1 c1
    U ⟨11⟩ ⟨10⟩ = ⟨10⟩ ∧ U ⟨13⟩ ⟨10⟩ = ⟨13⟩ ∧
    ¬ related (U ⟨11⟩ ⟨10⟩) (U ⟨13⟩ ⟨10⟩) ∧ (⟨11⟩ : Dia1) < ⟨13⟩ ∧ ¬ twoAt U b1 a1 c1

theorem prove_claim_32 : claim_32 := by
  intro r hr
  rw [agreeCode laws4 verifiedTable4 hr]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro h
  exact (by decide +kernel : ¬ table4 ⟨11⟩ ⟨10⟩ ≤ table4 ⟨13⟩ ⟨10⟩)
    (h.1.2.2.1 _ _ _ (by decide +kernel))

def claim_33 : Prop :=
  upClosure (encodeGen gen5) a1 ∧ commonTest (encodeGen gen5) (pairUp (encodeGen gen5 a1)) ∧
  upCross (encodeGen gen5) b1 a1 ∧ upCmp (encodeGen gen5) a1 ∧ ¬ upSumCmp (encodeGen gen5) a1 ∧
  0 < gen5 ⟨6⟩ ∧ gen5 ⟨6⟩ < gen5 a1 ∧ related (⟨7⟩ : Dia1) a1

theorem refute_claim_33 : ¬ claim_33 := fun h ↦ conditions5.2.1 h.2.1

theorem actualStepFive :
    smallPart gen5 ⟨7⟩ ⟨6⟩ ∧ smallPart gen5 a1 ⟨6⟩ ∧ ¬ related (⟨7⟩ : Dia1) a1 ∧
    gen5 ⟨7⟩ = gen5 ⟨6⟩ + gen5 ⟨6⟩ ∧ gen5 ⟨7⟩ ≤ gen5 a1 := by
  unfold smallPart
  decide +kernel

def claim_34 : Prop :=
  ∀ r, upInv (encodeGen gen5) r →
    let U := upFormula (encodeGen gen5) r a1 c1
    U ⟨6⟩ ⟨6⟩ = ⟨7⟩ ∧ U ⟨6⟩ ⟨7⟩ = a1 ∧ U ⟨6⟩ ⟨6⟩ = r (encodeGen gen5 ⟨6⟩ + encodeGen gen5 ⟨6⟩) ∧
    ¬ related (⟨7⟩ : Dia1) a1 ∧ (⟨6⟩ : Dia1) < ⟨7⟩ ∧ ¬ twoAt U b1 a1 c1

theorem prove_claim_34 : claim_34 := by
  intro r hr
  rw [agreeCode laws5 verifiedTable5 hr]
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel, ?_⟩
  · have he : encodeGen gen5 ⟨6⟩ + encodeGen gen5 ⟨6⟩ = encodeGen gen5 ⟨7⟩ :=
      zReal_add 6 6
    rw [he, hr.1 _]
    decide +kernel
  · intro h
    exact (by decide +kernel : ¬ table5 ⟨6⟩ ⟨6⟩ ≤ table5 ⟨6⟩ ⟨7⟩)
      (h.1.2.2.2 _ _ _ (by decide +kernel))

def kite : Chart 5 where
  base := 0
  peak := 4
  le x y := Nat.testBit (![31,30,20,24,16] x) y.val
  j := ![![0,1,2,3,4],![1,1,2,3,4],![2,2,2,4,4],![3,3,4,3,4],![4,4,4,4,4]]
  m := ![![0,0,0,0,0],![0,1,1,1,1],![0,1,2,1,2],![0,1,1,3,3],![0,1,2,3,4]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def pent : Chart 5 where
  base := 0
  peak := 4
  le x y := Nat.testBit (![31,22,20,24,16] x) y.val
  j := ![![0,1,2,3,4],![1,1,2,4,4],![2,2,2,4,4],![3,4,4,3,4],![4,4,4,4,4]]
  m := ![![0,0,0,0,0],![0,1,1,0,1],![0,1,2,0,2],![0,0,0,3,3],![0,1,2,3,4]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def gTwo (x : Dot kite) : ℤ := ![0,1,2,3,4] x.id
def gThree (x : Dot pent) : ℤ := ![-2,-1,0,1,2] x.id
def gFive (x : Dot kite) : ℤ := ![0,2,4,5,6] x.id

def fiveTests {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (b a : L) :
    Fin 5 → Prop :=
  ![upClosure f a, commonTest f (pairUp (f a)), upCross f b a, upCmp f a, upSumCmp f a]

def independentAt (i : Fin 5) : Prop :=
  ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (b a c : L)
    (f : L → EReal) (r : EReal → L), b ≤ a ∧ a ≤ c ∧ Function.Injective f ∧
    Monotone f ∧ f b = 0 ∧ upInv f r ∧ (∀ j, fiveTests f b a j ↔ j ≠ i) ∧
    ¬ regOp (upFormula f r a c)

theorem omitAt {i : Fin 5} {g : Dot M → ℤ} {b a c : Dot M}
    (h : genLaws g b a c)
    (t : (upClosure (encodeGen g) a ↔ 0 ≠ i) ∧
      (commonTest (encodeGen g) (pairUp (encodeGen g a)) ↔ 1 ≠ i) ∧
      (upCross (encodeGen g) b a ↔ 2 ≠ i) ∧
      (upCmp (encodeGen g) a ↔ 3 ≠ i) ∧ (upSumCmp (encodeGen g) a ↔ 4 ≠ i))
    (bad : ∀ r, upInv (encodeGen g) r → ¬ regOp (upFormula (encodeGen g) r a c)) :
    independentAt i := by
  obtain ⟨r, hr⟩ := dotsHaveInverse (hInj h)
  refine ⟨Dot M, chartLat, chartBounds, b, a, c, encodeGen g, r, h.1, h.2.1,
    hInj h, hMon h, (inputOK h).2.2.1, hr, ?_, bad r hr⟩
  intro j
  fin_cases j
  · exact t.1
  · exact t.2.1
  · exact t.2.2.1
  · exact t.2.2.2.1
  · exact t.2.2.2.2

theorem wrongStep {i : Fin 5} {g : Dot M → ℤ} {b a c : Dot M}
    (h : genLaws g b a c)
    (t : (checkOne g a ↔ 0 ≠ i) ∧ (checkTwo g a ↔ 1 ≠ i) ∧ (checkThree g b a ↔ 2 ≠ i) ∧
      (checkFour g a ↔ 3 ≠ i) ∧ (checkFive g a ↔ 4 ≠ i))
    (x y z u v : Dot M) (hxy : x ≤ y)
    (hx : certInv g (numStep g a c x z) u) (hy : certInv g (numStep g a c y z) v)
    (hbad : ¬ u ≤ v) : independentAt i := by
  apply omitAt h
  · rw [condOne, condTwo, condThree, condFour, condFive]
    exact t
  · intro r hr hu
    have hs := hu.2.2.1 x y z hxy
    rw [realizeStep (hInj h) hr, realizeStep (hInj h) hr, realizeValue (hMon h) hr _ _ hx,
      realizeValue (hMon h) hr _ _ hy] at hs
    exact hbad hs

theorem separateTwo : independentAt 1 := by
  apply wrongStep (g := gTwo) (b := ⟨0⟩) (a := ⟨4⟩) (c := ⟨4⟩) (x := ⟨0⟩)
    (y := ⟨1⟩) (z := ⟨2⟩) (u := ⟨2⟩) (v := ⟨3⟩)
  · unfold genLaws
    decide +kernel
  · unfold checkOne checkTwo checkThree checkFour checkFive smallD smallPart related
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · decide +kernel
  · unfold certInv
    decide +kernel
  · unfold certInv
    decide +kernel
  · decide +kernel

theorem separateThree : independentAt 2 := by
  apply wrongStep (g := gThree) (b := ⟨2⟩) (a := ⟨4⟩) (c := ⟨4⟩) (x := ⟨1⟩)
    (y := ⟨2⟩) (z := ⟨3⟩) (u := ⟨1⟩) (v := ⟨3⟩)
  · unfold genLaws
    decide +kernel
  · unfold checkOne checkTwo checkThree checkFour checkFive smallD smallPart related
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · decide +kernel
  · unfold certInv
    decide +kernel
  · unfold certInv
    decide +kernel
  · decide +kernel

theorem separateFive : independentAt 4 := by
  apply wrongStep (g := gFive) (b := ⟨0⟩) (a := ⟨3⟩) (c := ⟨4⟩) (x := ⟨1⟩)
    (y := ⟨3⟩) (z := ⟨1⟩) (u := ⟨2⟩) (v := ⟨3⟩)
  · unfold genLaws
    decide +kernel
  · unfold checkOne checkTwo checkThree checkFour checkFive smallD smallPart related
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · decide +kernel
  · unfold certInv
    decide +kernel
  · unfold certInv
    decide +kernel
  · decide +kernel

theorem separateOne : independentAt 0 := by
  apply omitAt laws1
  · obtain ⟨h1, h2, h3, h4, h5⟩ := conditions1
    simp [h1, h2, h3, h4, h5]
  · intro r hr
    rw [agreeCode laws1 verifiedTable1 hr]
    intro h
    exact (by decide +kernel :
      table1 (table1 ⟨3⟩ ⟨3⟩) ⟨4⟩ ≠ table1 ⟨3⟩ (table1 ⟨3⟩ ⟨4⟩)) (h.2.1 _ _ _)

theorem separateFour : independentAt 3 := by
  apply omitAt laws4
  · obtain ⟨h1, h2, h3, h4, h5⟩ := conditions4
    simp [h1, h2, h3, h4, h5]
  · intro r hr
    rw [agreeCode laws4 verifiedTable4 hr]
    intro h
    exact (by decide +kernel : ¬ table4 ⟨11⟩ ⟨10⟩ ≤ table4 ⟨13⟩ ⟨10⟩)
      (h.2.2.1 _ _ _ (by decide +kernel))

def claim_35 : Prop := ∀ i : Fin 5, independentAt i

theorem prove_claim_35 : claim_35 := by
  intro i
  fin_cases i
  · exact separateOne
  · exact separateTwo
  · exact separateThree
  · exact separateFour
  · exact separateFive

structure Spine {L : Type} [Lattice L] [BoundedOrder L] (h : L → ℝ) (b a c : L) : Prop where
  unique : Function.Injective h
  asc : Monotone h
  lo : h ⊥ = -4
  hi : h ⊤ = 6
  h0 : h b = 0
  h3 : h a = 3
  h5 : h c = 5
  gap : ∀ x, h x ≤ -1 ∨ h x = 0 ∨ 1 ≤ h x
  spans : ∀ t, (-4 ≤ t ∧ t ≤ -2) ∨ (2 ≤ t ∧ t ≤ 3) → ∃ x, h x = t
  paths : ∀ x y, h x ≤ h y →
    h x ≤ -2 ∨ (h x ≤ 1 ∧ 1 ≤ h y) ∨ (x ≤ a ∧ 2 ≤ h y) ∨ 2 ≤ h x → x ≤ y

noncomputable def lifted {L : Type} (h : L → ℝ) : L → EReal := fun x ↦ ↑(h x)

noncomputable def labelsAt {L : Type} (h : L → ℝ) (x : L) : ℝ := h x + 4

variable {Y : Type} [Lattice Y] [BoundedOrder Y] {h : Y → ℝ} {b a c : Y}

theorem sInj (d : Spine h b a c) : Function.Injective (lifted h) :=
  fun _ _ k ↦ d.unique (EReal.coe_eq_coe_iff.mp k)

theorem sMono (d : Spine h b a c) : Monotone (lifted h) :=
  fun _ _ k ↦ EReal.coe_le_coe_iff.mpr (d.asc k)

theorem sBounds (d : Spine h b a c) (x : Y) : -4 ≤ h x ∧ h x ≤ 6 :=
  ⟨d.lo.symm.trans_le (d.asc bot_le), (d.asc le_top).trans_eq d.hi⟩

theorem sNeg (d : Spine h b a c) {x : Y} (hx : h x < 0) : h x ≤ -1 := by
  rcases d.gap x with k | k | k <;> linarith

theorem sPos (d : Spine h b a c) {x : Y} (hx : 0 < h x) : 1 ≤ h x := by
  rcases d.gap x with k | k | k <;> linarith

theorem sBot (d : Spine h b a c) : b ≤ a :=
  d.paths b a (by rw [d.h0,d.h3]; norm_num) (.inr (.inl (by rw [d.h0,d.h3]; norm_num)))

theorem sTop (d : Spine h b a c) : a ≤ c :=
  d.paths a c (by rw [d.h3,d.h5]; norm_num) (.inr (.inr (.inr (by rw [d.h3]; norm_num))))

theorem sInit (d : Spine h b a c) (x : Y) (hx : h x ≤ 1) : x ≤ a :=
  d.paths x a (by rw [d.h3]; linarith) (.inr (.inl ⟨hx, by rw [d.h3]; norm_num⟩))

theorem sTail (d : Spine h b a c) (x : Y) (hx : 2 ≤ h x) : related x a := by
  rcases le_total (h x) (h a) with k | k
  · exact .inl (d.paths x a k (.inr (.inr (.inr hx))))
  · exact .inr (d.paths a x k (.inr (.inr (.inr (by rw [d.h3]; norm_num)))))

omit [Lattice Y] [BoundedOrder Y] in
theorem sPair {x y : Y} : pairUp (lifted h a) (lifted h x) (lifted h y) ↔
    ((0 ≤ h x ∧ h x ≤ h a) ∧ 0 ≤ h y ∧ h y ≤ h a) ∨ h x ≤ 0 ∧ h y ≤ 0 := by
  simp only [pairUp, inUp, lifted, ← EReal.coe_zero, EReal.coe_le_coe_iff]

theorem sClosure (d : Spine h b a c) : upClosure (lifted h) a := by
  intro x y hxy
  have scalar : min (lifted h x + lifted h y) (lifted h a) =
      ((min (h x + h y) (h a) : ℝ) : EReal) := by
    rw [lifted, lifted, lifted, ← EReal.coe_add, EReal.coe_strictMono.monotone.map_min]
  rw [scalar]
  have exactVal (z : Y) (hz : h z = min (h x + h y) (h a)) :
      ((min (h x + h y) (h a) : ℝ) : EReal) ∈ Set.range (lifted h) :=
    ⟨z, EReal.coe_eq_coe_iff.mpr hz⟩
  by_cases hx : h x = 0
  · left
    apply exactVal y
    rcases sPair.mp hxy with h' | h'
    · simp [hx, h'.2.2]
    · simp [hx, h'.2.trans (by rw [d.h3]; norm_num : 0 ≤ h a)]
  by_cases hy : h y = 0
  · left
    apply exactVal x
    rcases sPair.mp hxy with h' | h'
    · simp [hy, h'.1.2]
    · simp [hy, h'.1.trans (by rw [d.h3]; norm_num : 0 ≤ h a)]
  rcases sPair.mp hxy with h' | h'
  · have ux := sPos d (lt_of_le_of_ne h'.1.1 (Ne.symm hx))
    have uy := sPos d (lt_of_le_of_ne h'.2.1 (Ne.symm hy))
    obtain ⟨z, hz⟩ := d.spans (min (h x + h y) (h a)) (.inr
      ⟨le_min (by linarith) (by rw [d.h3]; norm_num), (min_le_right _ _).trans_eq d.h3⟩)
    exact .inl (exactVal z hz)
  · have ux := sNeg d (lt_of_le_of_ne h'.1 hx)
    have uy := sNeg d (lt_of_le_of_ne h'.2 hy)
    rcases lt_or_ge (min (h x + h y) (h a)) (h ⊥) with k | k
    · exact .inr (EReal.coe_lt_coe_iff.mpr k)
    · obtain ⟨z, hz⟩ := d.spans (min (h x + h y) (h a)) (.inl
        ⟨d.lo.symm.trans_le k, (min_le_left _ _).trans (by linarith)⟩)
      exact .inl (exactVal z hz)

theorem sApart (d : Spine h b a c) {x z : Y}
    (hx : properPart (Set.range (lifted h)) (lifted h x) (lifted h z)) :
    (0 < h z ∧ 2 ≤ h x) ∨ (h z < 0 ∧ h x ≤ -2) := by
  obtain ⟨_, _, _, _, _, ⟨w, rfl⟩, he, hp⟩ := hx
  simp only [lifted, ← EReal.coe_add, EReal.coe_eq_coe_iff, ← EReal.coe_mul,
    EReal.coe_pos, mul_pos_iff] at he hp
  rcases hp with ⟨hz, hw⟩ | ⟨hz, hw⟩
  · exact .inl ⟨hz, by linarith [sPos d hz, sPos d hw]⟩
  · exact .inr ⟨hz, by linarith [sNeg d hz, sNeg d hw]⟩

theorem sCommon (d : Spine h b a c) : commonTest (lifted h) (pairUp (lifted h a)) := by
  rintro x y _ ⟨z, hx, hy⟩
  rcases sApart d hx with ⟨u, p⟩ | ⟨u, p⟩ <;> rcases sApart d hy with ⟨v, q⟩ | ⟨v, q⟩
  · rcases le_total (h x) (h y) with e | e
    · exact .inl (d.paths _ _ e (.inr (.inr (.inr p))))
    · exact .inr (d.paths _ _ e (.inr (.inr (.inr q))))
  · exact (u.not_ge v.le).elim
  · exact (v.not_ge u.le).elim
  · rcases le_total (h x) (h y) with e | e
    · exact .inl (d.paths _ _ e (.inl p))
    · exact .inr (d.paths _ _ e (.inl q))

theorem sAcross (d : Spine h b a c) {x y : Y} (hx : h x < 0) (hy : 0 < h y) : x ≤ y :=
  d.paths _ _ (hx.trans hy).le (.inr (.inl ⟨by linarith, sPos d hy⟩))

theorem sHyp (d : Spine h b a c) : upAssumptions (lifted h) b a c := by
  refine ⟨sBot d, sTop d, sInj d, sMono d, by simp [lifted, d.h0], sClosure d,
    sCommon d, ?_, ?_, ?_⟩
  · intro x y hx hy _ _
    exact .inl (sAcross d (EReal.coe_neg'.mp hx) (EReal.coe_pos.mp hy))
  · unfold upCmp
    simp only [lifted, ← EReal.coe_zero, EReal.coe_lt_coe_iff, EReal.coe_le_coe_iff]
    rintro x y (⟨p, q⟩ | ⟨p, q, k⟩)
    · exact .inl (d.paths _ _ q.le (.inr (.inr (.inr (by linarith [d.h3])))))
    · exact .inl (sAcross d p (q.trans_le k))
  · unfold upSumCmp
    simp only [lifted, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_lt_coe_iff,
      EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff]
    intro x y hx _ hy _ _ _ z he
    exact sTail d z (by linarith [sPos d hx, sPos d hy])

def claim_36 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (h : L → ℝ) (b a c : L),
    Spine h b a c → (∀ x, lifted h x = ((labelsAt h x - 4 : ℝ) : EReal)) ∧
      upAssumptions (lifted h) b a c

theorem prove_claim_36 : claim_36 := by
  intro L _ _ h b a c d
  exact ⟨fun x ↦ by simp [labelsAt, lifted], sHyp d⟩

noncomputable def projection {L : Type} [LE L] (a x : L) : L := by
  classical
  exact if related x a then x else a

omit [BoundedOrder Y] in
theorem projectedRel (a x : Y) : related (projection a x) a := by
  unfold projection
  split
  · exact ‹_›
  · exact .inl le_rfl

omit [BoundedOrder Y] in
theorem projectionMono (a : Y) : Monotone (projection a) := by
  intro x y hxy
  unfold projection
  split <;> split
  · exact hxy
  · rename_i hx hy
    exact hx.resolve_right fun h ↦ hy (.inr (h.trans hxy))
  · rename_i hx hy
    exact hy.resolve_left fun h ↦ hx (.inl (hxy.trans h))
  · exact le_rfl

theorem unrelBand (d : Spine h b a c) {x : Y} (k : ¬ related x a) :
    1 < h x ∧ h x < 2 :=
  ⟨lt_of_not_ge fun l ↦ k (.inl (sInit d x l)), lt_of_not_ge fun l ↦ k (sTail d x l)⟩

theorem projectedNeg (d : Spine h b a c) {x : Y} (hx : h x < 0) : projection a x = x := by
  have k : related x a := .inl (sInit d x (by linarith))
  simp [projection, k]

theorem projectedNN (d : Spine h b a c) {x : Y} (hx : 0 ≤ h x) : 0 ≤ h (projection a x) := by
  unfold projection
  split
  · exact hx
  · rw [d.h3]; norm_num

theorem up_comm {L : Type} [LE L] (f : L → EReal) (r : EReal → L)
    (a c x y : L) : upFormula f r a c x y = upFormula f r a c y x := by
  classical
  have hp : (inUp (f a) (f x) ∧ inUp (f a) (f y) ∧ related x a ∧ related y a) ↔
      (inUp (f a) (f y) ∧ inUp (f a) (f x) ∧ related y a ∧ related x a) := by tauto
  have hm : mixUp f a x y ↔ mixUp f a y x := by unfold mixUp; tauto
  have hh : highPair (f a) (f c) (f x) (f y) ↔ highPair (f a) (f c) (f y) (f x) := by
    unfold highPair
    tauto
  unfold upFormula
  rw [add_comm (f x) (f y), min_comm (f x) (f y), max_comm (f x) (f y)]
  exact if_congr and_comm rfl (if_congr hp rfl (if_congr hm rfl (if_congr hh rfl rfl)))

theorem strip_at_cut {L : Type} [Lattice L] {f : L → EReal} {r : EReal → L}
    (hr : upInv f r) (a c y : L) (ha : 0 < f a) :
    stripFormula f r a c a y = if f y < 0 then y else a := by
  by_cases hy : f y < 0
  · simp [stripFormula, pairUp, inUp, ha.not_ge, ha.le, hy, hy.not_ge, highPair,
      (hy.trans ha).not_gt, min_eq_right (hy.trans ha).le, hr.1 _]
  · have uy := le_of_not_gt hy
    rcases le_or_gt (f y) (f a) with k | k
    · simp [stripFormula, pairUp, inUp, ha.le, uy, k, hy, le_add_of_nonneg_right uy, hr.1 _]
    · simp [stripFormula, pairUp, inUp, ha.le, ha.not_ge, k, k.not_ge, hy]

theorem up_incomp (d : Spine h b a c) {r : EReal → Y} (hr : upInv (lifted h) r) (x y : Y)
    (hx : ¬ related x a) :
    upFormula (lifted h) r a c x y =
      stripFormula (lifted h) r a c (projection a x) (projection a y) := by
  have hg : 0 < lifted h a := EReal.coe_pos.mpr (by rw [d.h3]; norm_num)
  have hx1 : 0 < lifted h x := EReal.coe_pos.mpr (by linarith [(unrelBand d hx).1])
  have hx2 : lifted h x < lifted h a :=
    EReal.coe_lt_coe_iff.mpr (by linarith [d.h3, (unrelBand d hx).2])
  have px : projection a x = a := by simp [projection, hx]
  rw [px, strip_at_cut hr a c _ hg]
  have hx3 : lifted h x ∈ faSet (lifted h) a :=
    (fa_member (sInj d) _ _).mpr ⟨hx1, hx2, hx⟩
  by_cases hy : h y < 0
  · have hv : lifted h y < 0 := EReal.coe_neg'.mpr hy
    have hfa : lifted h y ∉ faSet (lifted h) a :=
      fun k ↦ hv.not_ge ((fa_member (sInj d) y a).mp k).1.le
    rw [projectedNeg d hy]
    simp [upFormula, mixUp, inUp, hv, hv.not_ge, hx1.not_ge, hx, hfa, (hv.trans hg).not_gt,
      highPair, hx2.not_gt, min_eq_right (hv.trans hx1).le, hr.1 _]
  · have hnn := le_of_not_gt hy
    have hv : 0 ≤ lifted h y := EReal.coe_nonneg.mpr hnn
    have hp : 0 ≤ lifted h (projection a y) := EReal.coe_nonneg.mpr (projectedNN d hnn)
    have hm : mixUp (lifted h) a x y := by
      rcases le_or_gt (lifted h y) (lifted h a) with k | k
      · exact .inr (.inr (.inr ⟨hx3, hv, k⟩))
      · exact .inr (.inl ⟨⟨hx1.le, hx2.le⟩, k⟩)
    simp [upFormula, hx1.not_ge, hx, hm, hp.not_gt]

theorem up_as_strip (d : Spine h b a c) {r : EReal → Y} (hr : upInv (lifted h) r) (x y : Y) :
    upFormula (lifted h) r a c x y =
      stripFormula (lifted h) r a c (projection a x) (projection a y) := by
  by_cases hx : related x a
  · by_cases hy : related y a
    · have fx : lifted h x ∉ faSet (lifted h) a := by
        rw [fa_member (sInj d)]
        exact fun k ↦ k.2.2 hx
      have fy : lifted h y ∉ faSet (lifted h) a := by
        rw [fa_member (sInj d)]
        exact fun k ↦ k.2.2 hy
      have ha : 0 ≤ lifted h a := EReal.coe_nonneg.mpr (by rw [d.h3]; norm_num)
      by_cases hn : lifted h x ≤ 0 ∧ lifted h y ≤ 0
      · have hl := (add_le_of_nonpos_right hn.2).trans (hn.1.trans ha)
        simp [upFormula, projection, hx, hy, stripFormula, pairUp, hn, hl]
      · rw [show projection a x = x by simp [projection, hx],
          show projection a y = y by simp [projection, hy]]
        classical
        unfold upFormula stripFormula
        rw [ite_eq_right hn]
        refine if_congr ?_ rfl (if_congr ?_ rfl rfl)
        · simp [hx, hy, pairUp, hn]
        · simp [mixUp, fx, fy]
    · rw [up_comm, strip_comm]
      exact up_incomp d hr y x hy
  · exact up_incomp d hr x y hx

theorem sTransfer (d : Spine h b a c) {r : EReal → Y} (hr : upInv (lifted h) r) (x y : Y) :
    lifted h (upFormula (lifted h) r a c x y) =
      layered (lifted h ⊥) (lifted h a) (lifted h c)
        (lifted h (projection a x)) (lifted h (projection a y)) := by
  rw [up_as_strip d hr]
  exact strip_transfer (sMono d) hr (sClosure d)
    (EReal.coe_nonneg.mpr (by rw [d.h3]; norm_num))
    (EReal.coe_nonpos.mpr (by rw [d.lo]; norm_num)) c _ _

theorem sIncValue (d : Spine h b a c) {r : EReal → Y} (hr : upInv (lifted h) r)
    {x y : Y} (z : Y) (hxy : x ≤ y) :
    h (upFormula (lifted h) r a c x z) ≤ h (upFormula (lifted h) r a c y z) := by
  apply EReal.coe_le_coe_iff.mp
  change lifted h _ ≤ lifted h _
  rw [sTransfer d hr, sTransfer d hr]
  have ha : 0 ≤ lifted h a := EReal.coe_nonneg.mpr (by rw [d.h3]; norm_num)
  have hd : lifted h ⊥ ≤ 0 := EReal.coe_nonpos.mpr (by rw [d.lo]; norm_num)
  exact (layered_ok hd ha (lifted h c)).2.2.2 _ (sMono d bot_le) _
    (sMono d bot_le) _ (sMono d bot_le) (sMono d (projectionMono a hxy))

theorem sLL (d : Spine h b a c) {r : EReal → Y} (hr : upInv (lifted h) r)
    {x y : Y} (hx : h x < 0) (hy : h y < 0) :
    h (upFormula (lifted h) r a c x y) ≤ -2 := by
  have u : lifted h x < 0 := EReal.coe_neg'.mpr hx
  have v : lifted h y < 0 := EReal.coe_neg'.mpr hy
  apply EReal.coe_le_coe_iff.mp
  change lifted h _ ≤ _
  rw [sTransfer d hr, projectedNeg d hx, projectedNeg d hy]
  simp only [layered, u, v, ↓reduceIte, negZone]
  refine max_le (EReal.coe_le_coe_iff.mpr (by rw [d.lo]; norm_num)) ?_
  rw [lifted, lifted, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [sNeg d hx, sNeg d hy]

theorem sMix (d : Spine h b a c) {r : EReal → Y} (hr : upInv (lifted h) r)
    {x y : Y} (hx : h x < 0) (hy : 0 ≤ h y) : upFormula (lifted h) r a c x y = x := by
  apply sInj d
  rw [sTransfer d hr, projectedNeg d hx]
  have u : lifted h x < 0 := EReal.coe_neg'.mpr hx
  have v : 0 ≤ lifted h (projection a y) := EReal.coe_nonneg.mpr (projectedNN d hy)
  simp [layered, u, v.not_gt]

theorem pPositive (d : Spine h b a c) {x : Y} (hx : 0 < h x) :
    1 ≤ h (projection a x) := by
  unfold projection
  split
  · exact sPos d hx
  · rw [d.h3]; norm_num

theorem sPP (d : Spine h b a c) {r : EReal → Y} (hr : upInv (lifted h) r)
    {x y : Y} (hx : 0 < h x) (hy : 0 < h y) :
    2 ≤ h (upFormula (lifted h) r a c x y) := by
  have u : 0 ≤ lifted h (projection a x) := EReal.coe_nonneg.mpr (projectedNN d hx.le)
  have v : 0 ≤ lifted h (projection a y) := EReal.coe_nonneg.mpr (projectedNN d hy.le)
  have k : ((2 : ℝ) : EReal) ≤ lifted h a :=
    EReal.coe_le_coe_iff.mpr (by rw [d.h3]; norm_num)
  apply EReal.coe_le_coe_iff.mp
  change _ ≤ lifted h _
  rw [sTransfer d hr]
  simp only [layered, u.not_gt, v.not_gt, ↓reduceIte, upperZone]
  split
  · split
    · apply le_min k
      rw [lifted, lifted, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [pPositive d hx, pPositive d hy]
    · exact k
  · rename_i gx
    split
    · exact k
    · rename_i gy
      have px := k.trans (le_of_not_ge gx)
      have py := k.trans (le_of_not_ge gy)
      unfold posZone
      split
      · exact le_min px py
      · exact px.trans (le_max_left _ _)

theorem sLoUnit (d : Spine h b a c) {r : EReal → Y} (hr : upInv (lifted h) r)
    {x : Y} (hx : x ≤ a) : upFormula (lifted h) r a c b x = x := by
  apply sInj d
  rw [sTransfer d hr]
  have hb : related b a := .inl (sBot d)
  have hn : related x a := .inl hx
  have ha : 0 ≤ lifted h a := EReal.coe_nonneg.mpr (by rw [d.h3]; norm_num)
  rw [show projection a b = b by simp [projection, hb],
    show projection a x = x by simp [projection, hn], show lifted h b = 0 by simp [lifted, d.h0]]
  exact layered_lo_id ha _ _ (sMono d hx)

theorem sHiUnit (d : Spine h b a c) {r : EReal → Y} (hr : upInv (lifted h) r)
    {x : Y} (hx : a ≤ x) : upFormula (lifted h) r a c c x = x := by
  apply sInj d
  rw [sTransfer d hr]
  have hc : related c a := .inr (sTop d)
  have hn : related x a := .inr hx
  have ha : 0 ≤ lifted h a := EReal.coe_nonneg.mpr (by rw [d.h3]; norm_num)
  rw [show projection a c = c by simp [projection, hc], show projection a x = x by simp [projection, hn]]
  exact layered_hi_id ha (sMono d (sTop d)) _ (sMono d hx)
    (.inl (EReal.coe_lt_coe_iff.mpr (by rw [d.h3, d.h5]; norm_num)))

theorem sAbove (d : Spine h b a c) {r : EReal → Y} (_hr : upInv (lifted h) r)
    {x : Y} (hx : ¬ x ≤ a) : upFormula (lifted h) r a c b x = a := by
  have hp : 0 < h x := by
    by_contra hn
    exact hx (sInit d x (by linarith))
  have hv : 0 < lifted h x := EReal.coe_pos.mpr hp
  have hb : lifted h b = 0 := by simp [lifted, d.h0]
  have ha : inUp (lifted h a) (lifted h b) := by
    exact ⟨hb.ge, sMono d (sBot d)⟩
  by_cases hxa : a ≤ x
  · have kg := EReal.coe_lt_coe_iff.mpr
      ((d.asc.strictMono_of_injective d.unique) (lt_of_le_not_ge hxa hx))
    have k : lifted h a < lifted h x := kg
    have hm : mixUp (lifted h) a b x := .inr (.inl ⟨ha, k⟩)
    simp [upFormula, hv.not_ge, inUp, k.not_ge, hm]
  · have hn : ¬ related x a := fun k ↦ k.elim hx hxa
    have k : lifted h x < lifted h a :=
      EReal.coe_lt_coe_iff.mpr (by linarith [d.h3,(unrelBand d hn).2])
    have hf := (fa_member (sInj d) x a).mpr ⟨hv,k,hn⟩
    have hm : mixUp (lifted h) a b x := .inr (.inr (.inl ⟨ha,hf⟩))
    simp [upFormula, hv.not_ge, hn, hm]

theorem sFixed (d : Spine h b a c) {r : EReal → Y} (hr : upInv (lifted h) r)
    (x y : Y) : projection a (upFormula (lifted h) r a c x y) =
        upFormula (lifted h) r a c x y := by
  suffices k : related (upFormula (lifted h) r a c x y) a from by simp [projection, k]
  have u (z : Y) : related (upFormula (lifted h) r a c b z) a := by
    by_cases hz : z ≤ a
    · rw [sLoUnit d hr hz]; exact .inl hz
    · rw [sAbove d hr hz]; exact .inl le_rfl
  rcases lt_trichotomy (h x) 0 with hx | hx | hx
  · rcases lt_or_ge (h y) 0 with hy | hy
    · exact .inl (sInit d _ (by linarith [sLL d hr hx hy]))
    · rw [sMix d hr hx hy]; exact .inl (sInit d _ (by linarith))
  · rw [d.unique (hx.trans d.h0.symm)]
    exact u y
  · rcases lt_trichotomy (h y) 0 with hy | hy | hy
    · rw [up_comm, sMix d hr hy hx.le]; exact .inl (sInit d _ (by linarith))
    · rw [up_comm, d.unique (hy.trans d.h0.symm)]
      exact u x
    · exact sTail d _ (sPP d hr hx hy)

theorem sAssoc (d : Spine h b a c) {r : EReal → Y} (hr : upInv (lifted h) r)
    (x y z : Y) : upFormula (lifted h) r a c (upFormula (lifted h) r a c x y) z =
      upFormula (lifted h) r a c x (upFormula (lifted h) r a c y z) := by
  apply sInj d
  rw [sTransfer d hr, sTransfer d hr x, sFixed d hr, sFixed d hr, sTransfer d hr, sTransfer d hr]
  have hd : lifted h ⊥ ≤ 0 := EReal.coe_nonpos.mpr (by rw [d.lo]; norm_num)
  have ha : 0 ≤ lifted h a := EReal.coe_nonneg.mpr (by rw [d.h3]; norm_num)
  exact (layered_ok hd ha (lifted h c)).2.2.1 _ (sMono d bot_le) _ (sMono d bot_le) _
    (sMono d bot_le)

theorem sLowerMono (d : Spine h b a c) {r : EReal → Y} (hr : upInv (lifted h) r)
    {x y : Y} (hxy : x ≤ y) :
    upFormula (lifted h) r a c b x ≤ upFormula (lifted h) r a c b y := by
  by_cases hy : y ≤ a
  · rw [sLoUnit d hr (hxy.trans hy), sLoUnit d hr hy]
    exact hxy
  · rw [sAbove d hr hy]
    by_cases hx : x ≤ a
    · rw [sLoUnit d hr hx]; exact hx
    · rw [sAbove d hr hx]

theorem sMonoOp (d : Spine h b a c) {r : EReal → Y} (hr : upInv (lifted h) r)
    (x y z : Y) (hxy : x ≤ y) :
    upFormula (lifted h) r a c x z ≤ upFormula (lifted h) r a c y z := by
  have uv := sIncValue d hr z hxy
  have k := d.asc hxy
  rcases lt_trichotomy (h z) 0 with hz | hz | hz
  · rcases lt_or_ge (h x) 0 with hx | hx
    · exact d.paths _ _ uv (.inl (sLL d hr hx hz))
    · rw [up_comm _ _ _ _ x z, up_comm _ _ _ _ y z, sMix d hr hz hx, sMix d hr hz (hx.trans k)]
  · rw [d.unique (hz.trans d.h0.symm), up_comm _ _ _ _ x b, up_comm _ _ _ _ y b]
    exact sLowerMono d hr hxy
  · rcases lt_or_ge (h y) 0 with hy | hy
    · rw [sMix d hr (k.trans_lt hy) hz.le, sMix d hr hy hz.le]
      exact hxy
    · rcases lt_trichotomy (h x) 0 with hx | hx | hx
      · rw [sMix d hr hx hz.le]
        apply sAcross d hx
        rcases hy.eq_or_lt with eq | gy
        · rw [d.unique (eq.symm.trans d.h0.symm)]
          by_cases kn : z ≤ a
          · rw [sLoUnit d hr kn]; exact hz
          · rw [sAbove d hr kn, d.h3]; norm_num
        · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (sPP d hr gy hz)
      · rcases hy.eq_or_lt with eq | gy
        · rw [d.unique (hx.trans eq)]
        · apply d.paths _ _ uv
          right; right; left
          refine ⟨?_, sPP d hr gy hz⟩
          rw [d.unique (hx.trans d.h0.symm)]
          by_cases kn : z ≤ a
          · rw [sLoUnit d hr kn]; exact kn
          · rw [sAbove d hr kn]
      · exact d.paths _ _ uv (.inr (.inr (.inr (sPP d hr hx hz))))

theorem genuine32 (d : Spine h b a c) {r : EReal → Y} (hr : upInv (lifted h) r) :
    twoAt (upFormula (lifted h) r a c) b a c := by
  refine ⟨⟨up_comm _ _ _ _, sAssoc d hr, sMonoOp d hr, ?_⟩, sBot d, sTop d,
    fun _ ↦ sLoUnit d hr, fun _ ↦ sHiUnit d hr⟩
  intro x y z he
  rw [up_comm _ _ _ _ z x, up_comm _ _ _ _ z y]
  exact sMonoOp d hr x y z he

def plot : Chart 20 where
  base := 0
  peak := 19
  le x y := Nat.testBit (![1048575,1048322,1048460,1048328,1048432,1048352,1047616,1047680,1048320,1048064,1047552,952320,528384,1040384,966656,950272,851968,917504,786432,524288] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],
    ![1,1,8,8,8,8,10,10,8,9,10,11,12,13,14,15,16,17,18,19],
    ![2,8,2,3,8,8,10,7,8,9,10,11,12,13,14,15,16,17,18,19],
    ![3,8,3,3,8,8,10,10,8,9,10,11,12,13,14,15,16,17,18,19],
    ![4,8,8,8,4,5,6,10,8,9,10,11,12,13,14,15,16,17,18,19],
    ![5,8,8,8,5,5,10,10,8,9,10,11,12,13,14,15,16,17,18,19],
    ![6,10,10,10,6,10,6,10,10,10,10,11,12,13,14,15,16,17,18,19],
    ![7,10,7,10,10,10,10,7,10,10,10,11,12,13,14,15,16,17,18,19],
    ![8,8,8,8,8,8,10,10,8,9,10,11,12,13,14,15,16,17,18,19],
    ![9,9,9,9,9,9,10,10,9,9,10,11,12,13,14,15,16,17,18,19],
    ![10,10,10,10,10,10,10,10,10,10,10,11,12,13,14,15,16,17,18,19],
    ![11,11,11,11,11,11,11,11,11,11,11,11,19,15,15,15,18,17,18,19],
    ![12,12,12,12,12,12,12,12,12,12,12,19,12,19,19,19,19,19,19,19],
    ![13,13,13,13,13,13,13,13,13,13,13,15,19,13,14,15,16,17,18,19],
    ![14,14,14,14,14,14,14,14,14,14,14,15,19,14,14,15,18,17,18,19],
    ![15,15,15,15,15,15,15,15,15,15,15,15,19,15,15,15,18,17,18,19],
    ![16,16,16,16,16,16,16,16,16,16,16,18,19,16,18,18,16,18,18,19],
    ![17,17,17,17,17,17,17,17,17,17,17,17,19,17,17,17,18,17,18,19],
    ![18,18,18,18,18,18,18,18,18,18,18,18,19,18,18,18,18,18,18,19],
    ![19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19]]
  m := ![![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,1,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1],
    ![0,0,2,2,0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,2],
    ![0,0,2,3,0,0,0,2,3,3,3,3,3,3,3,3,3,3,3,3],
    ![0,0,0,0,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4],
    ![0,0,0,0,4,5,4,0,5,5,5,5,5,5,5,5,5,5,5,5],
    ![0,0,0,0,4,4,6,0,4,4,6,6,6,6,6,6,6,6,6,6],
    ![0,0,2,2,0,0,0,7,2,2,7,7,7,7,7,7,7,7,7,7],
    ![0,1,2,3,4,5,4,2,8,8,8,8,8,8,8,8,8,8,8,8],
    ![0,1,2,3,4,5,4,2,8,9,9,9,9,9,9,9,9,9,9,9],
    ![0,1,2,3,4,5,6,7,8,9,10,10,10,10,10,10,10,10,10,10],
    ![0,1,2,3,4,5,6,7,8,9,10,11,10,10,10,11,10,11,11,11],
    ![0,1,2,3,4,5,6,7,8,9,10,10,12,10,10,10,10,10,10,12],
    ![0,1,2,3,4,5,6,7,8,9,10,10,10,13,13,13,13,13,13,13],
    ![0,1,2,3,4,5,6,7,8,9,10,10,10,13,14,14,13,14,14,14],
    ![0,1,2,3,4,5,6,7,8,9,10,11,10,13,14,15,13,15,15,15],
    ![0,1,2,3,4,5,6,7,8,9,10,10,10,13,13,13,16,13,16,16],
    ![0,1,2,3,4,5,6,7,8,9,10,11,10,13,14,15,13,17,17,17],
    ![0,1,2,3,4,5,6,7,8,9,10,11,10,13,14,15,16,17,18,18],
    ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

abbrev Tag32 := Dot plot

def lo32 (i : Tag32) : ℤ := ![-400,-190,-170,-160,-150,-129,-120,-109,-100,0,100,110,151,161,170,179,180,200,500,590] i.id
def hi32 (i : Tag32) : ℤ := ![-200,-180,-160,-151,-129,-121,-110,-101,-100,0,100,149,160,170,179,179,190,500,590,600] i.id

def leftOpen (i : Tag32) : Bool := ![false,false,false,true,false,true,false,false,false,false,false,false,false,false,true,false,false,false,false,false] i.id
def rightOpen (i : Tag32) : Bool := ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false] i.id

def inside32 (i : Tag32) (q : ℝ) : Prop :=
  ((lo32 i : ℝ) ≤ q ∧ q ≤ (hi32 i : ℝ)) ∧
  (leftOpen i → (lo32 i : ℝ) < q) ∧ (rightOpen i → q < (hi32 i : ℝ))

structure Point32 where
  tag : Tag32
  num : ℝ
  legal : inside32 tag num

theorem ends32 : ∀ i, lo32 i ≤ hi32 i ∧
    (leftOpen i ∨ rightOpen i → lo32 i < hi32 i) := by decide +kernel

theorem spread32 : ∀ i j, i.id < j.id →
    hi32 i < lo32 j ∨ (hi32 i = lo32 j ∧ (rightOpen i ∨ leftOpen j)) := by decide +kernel

theorem tagsAsc : ∀ i j : Tag32, i ≤ j → i.id ≤ j.id := by decide +kernel

theorem start32 (i : Tag32) (e : leftOpen i = false) :
    inside32 i (lo32 i) := by
  have h := ends32 i
  refine ⟨⟨le_rfl, Int.cast_le.mpr h.1⟩, ?_, fun k ↦ Int.cast_lt.mpr (h.2 (.inr k))⟩
  simp [e]

theorem finish32 (i : Tag32) (e : rightOpen i = false) :
    inside32 i (hi32 i) := by
  have h := ends32 i
  refine ⟨⟨Int.cast_le.mpr h.1, le_rfl⟩, fun k ↦ Int.cast_lt.mpr (h.2 (.inl k)), ?_⟩
  simp [e]

theorem tagOrder32 {x y : Point32} (u : x.tag.id < y.tag.id) : x.num < y.num := by
  have hx := x.legal
  have hy := y.legal
  rcases spread32 _ _ u with h | ⟨he, h | h⟩
  · exact hx.1.2.trans_lt ((Int.cast_lt.mpr h).trans_le hy.1.1)
  · exact (hx.2.2 h).trans_le ((congrArg (fun t : ℤ ↦ (t : ℝ)) he).trans_le hy.1.1)
  · exact (hx.1.2.trans_eq (congrArg (fun t : ℤ ↦ (t : ℝ)) he)).trans_lt (hy.2.1 h)

theorem numInj32 : Function.Injective Point32.num := by
  intro x y h
  rcases lt_trichotomy x.tag.id y.tag.id with k | k | k
  · exact ((tagOrder32 k).ne h).elim
  · have g := dot_inj k
    cases x
    cases y
    simp only at h g
    cases g
    cases h
    rfl
  · exact ((tagOrder32 k).ne h.symm).elim

instance order32 : PartialOrder Point32 where
  le x y := x.tag ≤ y.tag ∧ x.num ≤ y.num
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
  le_antisymm _ _ h k := numInj32 (le_antisymm h.2 k.2)

theorem different32 {x y : Point32} (k : x.tag < y.tag) : x ≤ y :=
  ⟨k.le, (tagOrder32 (lt_of_le_of_ne (tagsAsc _ _ k.le) (fun e ↦ k.ne (dot_inj e)))).le⟩

theorem relTag32 {x y : Point32} (k : related x.tag y.tag) : related x y := by
  by_cases he : x.tag = y.tag
  · rcases le_total x.num y.num with h | h
    · exact .inl ⟨he.le, h⟩
    · exact .inr ⟨he.ge, h⟩
  · exact k.imp (fun h ↦ different32 (lt_of_le_of_ne h he))
      (fun h ↦ different32 (lt_of_le_of_ne h (Ne.symm he)))

theorem branchEnds : ∀ i j : Tag32, ¬ related i j →
    leftOpen (i ⊔ j) = false ∧ rightOpen (i ⊓ j) = false := by decide +kernel

noncomputable def union32 (x y : Point32) : Point32 := by
  classical
  exact if hx : x ≤ y then y else if hy : y ≤ x then x else
    ⟨x.tag ⊔ y.tag, lo32 (x.tag ⊔ y.tag),
      start32 _ (branchEnds _ _ (fun k ↦ (relTag32 (x := x) (y := y) k).elim hx hy)).1⟩

noncomputable def inter32 (x y : Point32) : Point32 := by
  classical
  exact if hx : x ≤ y then x else if hy : y ≤ x then y else
    ⟨x.tag ⊓ y.tag, hi32 (x.tag ⊓ y.tag),
      finish32 _ (branchEnds _ _ (fun k ↦ (relTag32 (x := x) (y := y) k).elim hx hy)).2⟩

theorem unionSpec (x y z : Point32) : union32 x y ≤ z ↔ x ≤ z ∧ y ≤ z := by
  unfold union32
  split
  · rename_i h
    exact ⟨fun k ↦ ⟨h.trans k, k⟩, And.right⟩
  split
  · rename_i _ h
    exact ⟨fun k ↦ ⟨k, h.trans k⟩, And.left⟩
  · rename_i h k
    have hn : ¬ related x.tag y.tag := fun v ↦ (relTag32 (x := x) (y := y) v).elim h k
    have hx : x.tag < x.tag ⊔ y.tag :=
      lt_of_le_not_ge le_sup_left fun q ↦ hn (.inr (le_sup_right.trans q))
    have hy : y.tag < x.tag ⊔ y.tag :=
      lt_of_le_not_ge le_sup_right fun q ↦ hn (.inl (le_sup_left.trans q))
    constructor
    · intro q
      exact ⟨(different32 hx).trans q, (different32 hy).trans q⟩
    · rintro ⟨p, q⟩
      rcases (sup_le p.1 q.1).eq_or_lt with l | l
      · exact ⟨l.le, by change ((lo32 (x.tag ⊔ y.tag) : ℤ) : ℝ) ≤ z.num; rw [l]; exact z.legal.1.1⟩
      · exact different32 l

theorem interSpec (x y z : Point32) : z ≤ inter32 x y ↔ z ≤ x ∧ z ≤ y := by
  unfold inter32
  split
  · rename_i h
    exact ⟨fun k ↦ ⟨k, k.trans h⟩, And.left⟩
  split
  · rename_i _ h
    exact ⟨fun k ↦ ⟨k.trans h, k⟩, And.right⟩
  · rename_i h k
    have hn : ¬ related x.tag y.tag := fun v ↦ (relTag32 (x := x) (y := y) v).elim h k
    have hx : x.tag ⊓ y.tag < x.tag :=
      lt_of_le_not_ge inf_le_left fun q ↦ hn (.inl (q.trans inf_le_right))
    have hy : x.tag ⊓ y.tag < y.tag :=
      lt_of_le_not_ge inf_le_right fun q ↦ hn (.inr (q.trans inf_le_left))
    constructor
    · intro q
      exact ⟨q.trans (different32 hx), q.trans (different32 hy)⟩
    · rintro ⟨p, q⟩
      rcases (le_inf p.1 q.1).eq_or_lt with l | l
      · exact ⟨l.le, by change z.num ≤ ((hi32 (x.tag ⊓ y.tag) : ℤ) : ℝ); rw [← l]; exact z.legal.1.2⟩
      · exact different32 l

noncomputable instance lattice32 : Lattice Point32 where
  sup := union32
  le_sup_left x y := ((unionSpec x y _).mp le_rfl).1
  le_sup_right x y := ((unionSpec x y _).mp le_rfl).2
  sup_le x y z p q := (unionSpec x y z).mpr ⟨p, q⟩
  inf := inter32
  inf_le_left x y := ((interSpec x y _).mp le_rfl).1
  inf_le_right x y := ((interSpec x y _).mp le_rfl).2
  le_inf x y z p q := (interSpec y z x).mpr ⟨p, q⟩

theorem exterior32 : ∀ i : Tag32, -400 ≤ lo32 i ∧ hi32 i ≤ 600 := by decide +kernel

theorem limits32 (x : Point32) : -400 ≤ x.num ∧ x.num ≤ 600 := by
  have p := exterior32 x.tag
  exact ⟨le_trans (by exact_mod_cast p.1) x.legal.1.1, le_trans x.legal.1.2 (by exact_mod_cast p.2)⟩

noncomputable instance bounds32 : BoundedOrder Point32 where
  bot := ⟨⊥, lo32 ⊥, start32 _ (by decide +kernel)⟩
  top := ⟨⊤, hi32 ⊤, finish32 _ (by decide +kernel)⟩
  bot_le x := ⟨bot_le, by
    change ((lo32 (⊥ : Tag32) : ℤ) : ℝ) ≤ x.num
    rw [show lo32 ⊥ = -400 by decide +kernel]
    simpa using (limits32 x).1⟩
  le_top x := ⟨le_top, by
    change x.num ≤ ((hi32 (⊤ : Tag32) : ℤ) : ℝ)
    rw [show hi32 ⊤ = 600 by decide +kernel]
    simpa using (limits32 x).2⟩

theorem before32 : ∀ i : Tag32, leftOpen i →
    ∃ j : Tag32, j < i ∧ rightOpen j = false ∧ hi32 j = lo32 i ∧
      ∀ k, k < i → k ≤ j := by decide +kernel

theorem attach32 (i : Tag32) (t : ℝ) (ht : (lo32 i : ℝ) ≤ t) (ut : t ≤ (hi32 i : ℝ))
    (tr : rightOpen i → t < (hi32 i : ℝ)) :
    ∃ z : Point32, z.tag ≤ i ∧ z.num = t ∧ ∀ y : Point32, y.tag ≤ i → y.num ≤ t → y ≤ z := by
  by_cases hf : leftOpen i → (lo32 i : ℝ) < t
  · exact ⟨⟨i, t, ⟨ht,ut⟩, hf, tr⟩, le_rfl, rfl, fun _ p q ↦ ⟨p,q⟩⟩
  · push Not at hf
    have he := le_antisymm ht hf.2
    obtain ⟨j, hj, rj, hji, cover⟩ := before32 i hf.1
    have eqj : ((hi32 j : ℤ) : ℝ) = t := by rw [hji, he]
    refine ⟨⟨j, hi32 j, finish32 _ rj⟩, hj.le, eqj, ?_⟩
    intro y hy hy'
    refine ⟨cover _ (lt_of_le_of_ne hy ?_), hy'.trans_eq eqj.symm⟩
    intro e
    have h := y.legal
    rw [e] at h
    exact (h.2.1 hf.1).not_ge (hy'.trans_eq he.symm)

theorem oneFiber32 (S : Set Point32) (i : Tag32) (hf : ∀ x ∈ S, x.tag = i) :
    ∃ y, IsGLB S y := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · exact ⟨⊤, isGLB_empty⟩
  let T := Point32.num '' S
  have hl : (lo32 i : ℝ) ∈ lowerBounds T := by
    rintro _ ⟨x,hx,rfl⟩
    rw [← hf _ hx]
    exact x.legal.1.1
  have hd := isGLB_csInf (hs.image Point32.num) ⟨_, hl⟩
  have hu := hs.choose_spec
  have ht := hd.1 (Set.mem_image_of_mem Point32.num hu)
  have q := hs.choose.legal
  rw [hf _ hu] at q
  obtain ⟨p, pi, pe, pp⟩ := attach32 i (sInf T) (hd.2 hl) (ht.trans q.1.2)
    (fun k ↦ ht.trans_lt (q.2.2 k))
  refine ⟨p, fun x hx ↦ ⟨pi.trans_eq (hf x hx).symm, pe.trans_le (hd.1
    (Set.mem_image_of_mem Point32.num hx))⟩, ?_⟩
  intro z hz
  refine pp z ((hz hu).1.trans_eq (hf _ hu)) (hd.2 ?_)
  rintro _ ⟨w, hw, rfl⟩
  exact (hz hw).2

theorem finiteFibers32 (S : Set Point32) (F : Finset Tag32) :
    ∃ y, IsGLB {x | x ∈ S ∧ x.tag ∈ F} y := by
  induction F using Finset.induction_on with
  | empty => exact ⟨⊤, by simp⟩
  | @insert i F _ ih =>
    obtain ⟨u, hu⟩ := oneFiber32 {x | x ∈ S ∧ x.tag = i} i (fun _ h ↦ h.2)
    obtain ⟨v, hv⟩ := ih
    refine ⟨u ⊓ v, ?_⟩
    rw [show {x | x ∈ S ∧ x.tag ∈ insert i F} =
      {x | x ∈ S ∧ x.tag = i} ∪ {x | x ∈ S ∧ x.tag ∈ F} from by ext; simp [and_or_left]]
    exact hu.union hv

theorem glb32 (S : Set Point32) : ∃ y, IsGLB S y := by
  let : Fintype Tag32 := Fintype.ofInjective Dot.id dot_inj
  simpa using finiteFibers32 S Finset.univ

def at32 (i : Tag32) (n : ℤ) : Prop :=
  (lo32 i ≤ n ∧ n ≤ hi32 i) ∧ (leftOpen i → lo32 i < n) ∧ (rightOpen i → n < hi32 i)

noncomputable def dot32 (i : Fin 20) (n : ℤ) (h : at32 ⟨i⟩ n) : Point32 :=
  ⟨⟨i⟩, n, ⟨Int.cast_le.mpr h.1.1, Int.cast_le.mpr h.1.2⟩,
    fun k ↦ Int.cast_lt.mpr (h.2.1 k), fun k ↦ Int.cast_lt.mpr (h.2.2 k)⟩

noncomputable def b32 := dot32 9 0 (by unfold at32; decide +kernel)
noncomputable def a32 := dot32 17 300 (by unfold at32; decide +kernel)
noncomputable def c32 := dot32 18 500 (by unfold at32; decide +kernel)
noncomputable def p28 := dot32 6 (-120) (by unfold at32; decide +kernel)
noncomputable def p30 := dot32 8 (-100) (by unfold at32; decide +kernel)
noncomputable def p50 := dot32 10 100 (by unfold at32; decide +kernel)
noncomputable def p60 := dot32 17 200 (by unfold at32; decide +kernel)
noncomputable def p80 := dot32 17 400 (by unfold at32; decide +kernel)

noncomputable def wt32 (x : Point32) : ℝ := x.num / 100

theorem wtLe {x y : Point32} : wt32 x ≤ wt32 y ↔ x.num ≤ y.num :=
  div_le_div_iff_of_pos_right (by norm_num)

theorem root32 : wt32 ⊥ = -4 := by
  change (lo32 (⊥ : Tag32) : ℝ) / 100 = -4
  rw [show lo32 ⊥ = -400 by decide +kernel]
  norm_num

theorem peak32 : wt32 ⊤ = 6 := by
  change (hi32 (⊤ : Tag32) : ℝ) / 100 = 6
  rw [show hi32 ⊤ = 600 by decide +kernel]
  norm_num

theorem tagPaths : ∀ i j : Tag32, i.id ≤ j.id →
    lo32 i ≤ -200 ∨ (lo32 i ≤ 100 ∧ 100 ≤ hi32 j) ∨ (i ≤ ⟨17⟩ ∧ 200 ≤ hi32 j) ∨
    200 ≤ hi32 i → i ≤ j := by decide +kernel

theorem bandGap : ∀ i : Tag32,
    hi32 i ≤ -100 ∨ (lo32 i = 0 ∧ hi32 i = 0) ∨ 100 ≤ lo32 i := by decide +kernel

theorem span32 {t : ℝ} (ht : (-4 ≤ t ∧ t ≤ -2) ∨ (2 ≤ t ∧ t ≤ 3)) :
    ∃ x, wt32 x = t := by
  rcases ht with ⟨l,u⟩ | ⟨l,u⟩
  · have hv : inside32 ⟨0⟩ (100 * t) := by
      unfold inside32
      rw [show lo32 ⟨0⟩ = -400 by decide +kernel, show hi32 ⟨0⟩ = -200 by decide +kernel,
        show leftOpen ⟨0⟩ = false by decide +kernel, show rightOpen ⟨0⟩ = false by decide +kernel]
      norm_num
      constructor <;> linarith
    exact ⟨⟨_,_,hv⟩, by change 100 * t / 100 = t; ring⟩
  · have hv : inside32 ⟨17⟩ (100 * t) := by
      unfold inside32
      rw [show lo32 ⟨17⟩ = 200 by decide +kernel, show hi32 ⟨17⟩ = 500 by decide +kernel,
        show leftOpen ⟨17⟩ = false by decide +kernel, show rightOpen ⟨17⟩ = true by decide +kernel]
      norm_num
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    exact ⟨⟨_,_,hv⟩, by change 100 * t / 100 = t; ring⟩

theorem figure32 : Spine wt32 b32 a32 c32 := by
  refine ⟨fun x y e ↦ numInj32 (le_antisymm (wtLe.mp e.le) (wtLe.mp e.ge)),
    fun _ _ k ↦ wtLe.mpr k.2, root32, peak32, ?_, ?_, ?_, ?_, fun _ ↦ span32, ?_⟩
  · norm_num [wt32, b32, dot32]
  · norm_num [wt32, a32, dot32]
  · norm_num [wt32, c32, dot32]
  · intro x
    have ⟨l,u⟩ := x.legal.1
    unfold wt32
    rcases bandGap x.tag with k | ⟨e,f⟩ | k
    · have v : (hi32 x.tag : ℝ) ≤ -100 := by exact_mod_cast k
      left; linarith
    · rw [e] at l
      rw [f] at u
      norm_num at l u
      right; left; linarith
    · have v : (100 : ℝ) ≤ lo32 x.tag := by exact_mod_cast k
      right; right; linarith
  · intro x y k p
    have hxy := wtLe.mp k
    have htag : x.tag.id ≤ y.tag.id := le_of_not_gt (fun q ↦ (tagOrder32 q).not_ge hxy)
    refine ⟨tagPaths x.tag y.tag htag ?_, hxy⟩
    have l := x.legal.1.1
    have u := x.legal.1.2
    have v := y.legal.1.2
    unfold wt32 at p
    rcases p with q | ⟨q,r⟩ | ⟨q,r⟩ | q
    · have e : (lo32 x.tag : ℝ) ≤ -200 := by linarith
      left; exact_mod_cast e
    · have e : (lo32 x.tag : ℝ) ≤ 100 := by linarith
      have w : (100 : ℝ) ≤ hi32 y.tag := by linarith
      exact .inr (.inl ⟨by exact_mod_cast e, by exact_mod_cast w⟩)
    · have w : (200 : ℝ) ≤ hi32 y.tag := by linarith
      exact .inr (.inr (.inl ⟨q.1, by exact_mod_cast w⟩))
    · have w : (200 : ℝ) ≤ hi32 x.tag := by linarith
      exact .inr (.inr (.inr (by exact_mod_cast w)))

theorem actualInverse : ∃ r, upInv (lifted wt32) r := by
  classical
  let f := lifted wt32
  refine ⟨fun t ↦ if ht : ∃ y, f y = t then Classical.choose ht
    else Classical.choose (glb32 {x | t < f x}), ?_, ?_⟩
  · intro x
    have hx : ∃ y, f y = f x := ⟨x, rfl⟩
    change (if ht : ∃ y, f y = f x then Classical.choose ht else
      Classical.choose (glb32 {u | f x < f u})) = x
    rw [dite_eq_left hx]
    exact sInj figure32 (Classical.choose_spec hx)
  · intro t ht
    change ¬ ∃ x, f x = t at ht
    simp only [dite_eq_right ht]
    exact Classical.choose_spec (glb32 _)

noncomputable def eg32 := lifted wt32

noncomputable def label32 := labelsAt wt32

def claim_37 : Prop :=
  Function.Injective eg32 ∧ Monotone eg32 ∧ eg32 b32 = 0 ∧
    (∀ x, eg32 x = ((label32 x - 4 : ℝ) : EReal)) ∧
    (∀ t : ℝ, (-4 ≤ t ∧ t ≤ -2) ∨ (2 ≤ t ∧ t ≤ 3) → (t : EReal) ∈ Set.range eg32) ∧
    upClosure eg32 a32

theorem prove_claim_37 : claim_37 := by
  have hd := prove_claim_36 Point32 wt32 b32 a32 c32 figure32
  refine ⟨sInj figure32, sMono figure32, hd.2.2.2.2.2.1, hd.1, ?_, sClosure figure32⟩
  intro t ht
  obtain ⟨x,hx⟩ := span32 ht
  exact ⟨x,EReal.coe_eq_coe_iff.mpr hx⟩

def claim_38 : Prop :=
  ∀ x, label32 x ∈ Set.Icc 0 3 → wt32 x ∈ Set.Icc (-4) (-1) ∧
    ∀ y, label32 y ∈ Set.Icc 0 3 ∪ ({4} : Set ℝ) →
      wt32 x + wt32 y < wt32 ⊥ ∨ wt32 x + wt32 y ∈ Set.Icc (-4) (-2)

theorem refute_claim_38 : ¬ claim_38 := by
  intro h0
  have hx := h0 p30 (by norm_num [label32, labelsAt, wt32, p30, dot32])
  have k := hx.2 b32 (.inr (by simp [label32, labelsAt, figure32.h0]))
  rw [root32, figure32.h0] at k
  norm_num [p30, wt32, dot32] at k

def claim_39 : Prop :=
  ∀ x, label32 x ∈ Set.Icc 5 7 → wt32 x ∈ Set.Icc 1 3 ∧
    ∀ y, label32 y ∈ Set.Icc 5 7 ∪ ({4} : Set ℝ) →
      min (wt32 x + wt32 y) (wt32 a32) ∈ Set.Icc 2 3

theorem refute_claim_39 : ¬ claim_39 := by
  intro h0
  have hx := h0 p50 (by norm_num [label32, labelsAt, wt32, p50, dot32])
  have k := hx.2 b32 (.inr (by simp [label32, labelsAt, figure32.h0]))
  rw [figure32.h3, figure32.h0] at k
  norm_num [p50, wt32, dot32] at k

def claim_40 : Prop :=
  ∀ x y, pairUp (eg32 a32) (eg32 x) (eg32 y) →
    (∃ z, properPart (Set.range eg32) (eg32 x) (eg32 z) ∧
      properPart (Set.range eg32) (eg32 y) (eg32 z)) →
    ((label32 x ∈ Set.Icc 0 2 ∧ label32 y ∈ Set.Icc 0 2) ∨
     (label32 x ∈ Set.Icc 6 7 ∧ label32 y ∈ Set.Icc 6 7) ∨
     (label32 x ∈ Set.Icc 0 2 ∧ label32 y ∈ Set.Icc 2 3) ∨
     (label32 x ∈ Set.Icc 5 (11/2) ∧ label32 y ∈ Set.Icc 6 7)) ∧ related x y

theorem prove_claim_40 : claim_40 := by
  intro x y hxy hh
  refine ⟨?_, sCommon figure32 _ _ hxy hh⟩
  obtain ⟨z, hx, hy⟩ := hh
  have ux := sBounds figure32 x
  have uy := sBounds figure32 y
  have hp := sPair.mp hxy
  rw [figure32.h3] at hp
  simp only [label32, labelsAt, Set.mem_Icc]
  rcases sApart figure32 hx with ⟨u,p⟩ | ⟨u,p⟩ <;> rcases sApart figure32 hy with ⟨v,q⟩ | ⟨v,q⟩
  · rcases hp with hg | hg
    · right; left; constructor <;> constructor <;> linarith
    · linarith
  · linarith
  · linarith
  · left; constructor <;> constructor <;> linarith

def claim_41 : Prop :=
  (∀ x y, wt32 x < 0 → 0 < wt32 y → wt32 y ≤ wt32 a32 →
    label32 x ∈ Set.Icc 0 3 ∧ label32 y ∈ Set.Icc 5 7 ∧ related x y) ∧
    upCross eg32 b32 a32

theorem prove_claim_41 : claim_41 := by
  refine ⟨?_, (sHyp figure32).2.2.2.2.2.2.2.1⟩
  intro x y hx hy hk
  refine ⟨?_, ?_, .inl (sAcross figure32 hx hy)⟩
  · unfold label32 labelsAt
    constructor <;> linarith [sNeg figure32 hx, sBounds figure32 x]
  · unfold label32 labelsAt
    constructor <;> linarith [sPos figure32 hy, figure32.h3]

def claim_42 : Prop :=
  (∀ x y, wt32 a32 ≤ wt32 x → wt32 x < wt32 y →
    label32 x ∈ Set.Icc 7 10 ∧ label32 y ∈ Set.Icc 7 10 ∧ related x y) ∧
  (∀ x y, wt32 x < 0 → 0 < wt32 a32 → wt32 a32 ≤ wt32 y →
    label32 x ∈ Set.Icc 0 3 ∧ label32 y ∈ Set.Icc 7 10 ∧ related x y) ∧ upCmp eg32 a32

theorem prove_claim_42 : claim_42 := by
  have h4 := (sHyp figure32).2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_, h4⟩
  · intro x y hx hy
    have k : related x y := h4 x y (.inl ⟨EReal.coe_le_coe_iff.mpr hx, EReal.coe_lt_coe_iff.mpr hy⟩)
    refine ⟨?_, ?_, k⟩ <;> unfold label32 labelsAt <;>
      constructor <;> linarith [figure32.h3, sBounds figure32 x, sBounds figure32 y]
  · intro x y hx ha hy
    refine ⟨?_, ?_, .inl (sAcross figure32 hx (ha.trans_le hy))⟩ <;>
      unfold label32 labelsAt <;> constructor <;>
      linarith [figure32.h3, sNeg figure32 hx, sBounds figure32 x, sBounds figure32 y]

def claim_43 : Prop :=
  (∀ x y z, 0 < wt32 x → wt32 x < wt32 a32 → 0 < wt32 y → wt32 y < wt32 a32 →
    wt32 z = wt32 x + wt32 y → 0 < wt32 z → wt32 z ≤ wt32 a32 →
    wt32 z ∈ Set.Icc 2 3 ∧ label32 z ∈ Set.Icc 6 7 ∧ related z a32 ∧ related z p80) ∧
    upSumCmp eg32 a32

theorem prove_claim_43 : claim_43 := by
  refine ⟨?_, (sHyp figure32).2.2.2.2.2.2.2.2.2⟩
  intro x y z hx _ hy _ he _ hk
  have hz : 2 ≤ wt32 z := by linarith [sPos figure32 hx, sPos figure32 hy]
  have h8 : wt32 p80 = 4 := by norm_num [wt32, p80, dot32]
  refine ⟨⟨hz, hk.trans_eq figure32.h3⟩, ?_, sTail figure32 z hz,
    .inl (figure32.paths _ _ (by linarith [figure32.h3]) (.inr (.inr (.inr hz))))⟩
  unfold label32 labelsAt
  constructor <;> linarith [figure32.h3]

def claim_44 : Prop :=
  upAssumptions eg32 b32 a32 c32 ∧ (∃ r, upInv eg32 r) ∧
    ∀ r, upInv eg32 r → twoAt (upFormula eg32 r a32 c32) b32 a32 c32

theorem prove_claim_44 : claim_44 :=
  ⟨sHyp figure32, actualInverse, fun _ ↦ genuine32 figure32⟩

def lowerEx32 (x : Point32) : Prop := x ≤ b32 ∨ ¬ related x b32

def rowMin32 (x y : Point32) : Prop :=
  (x ∈ Set.Icc a32 c32 ∧ y ∈ Set.Icc a32 c32) ∨
  (x < b32 ∧ b32 ≤ y) ∨ (b32 ≤ x ∧ y < b32)

def rowMax32 (x y : Point32) : Prop :=
  (c32 ≤ x ∧ c32 ≤ y) ∨ (c32 < x ∧ y ∈ Set.Ioc a32 c32) ∨
  (x ∈ Set.Ioc a32 c32 ∧ c32 < y)

def printed32 (U : Bin Point32) : Prop := by
  classical
  exact ∀ x y,
    if lowerEx32 x ∧ lowerEx32 y then
      label32 (U x y) = max (label32 x + label32 y - 4) 0
    else if x ∈ Set.Icc b32 a32 ∧ y ∈ Set.Icc b32 a32 then
      label32 (U x y) = min (label32 x + label32 y - 4) 7
    else if rowMin32 x y then (x ≤ y ∧ U x y = x) ∨ (y ≤ x ∧ U x y = y)
    else if rowMax32 x y then (y ≤ x ∧ U x y = x) ∨ (x ≤ y ∧ U x y = y)
    else U x y = a32

theorem p28side : ¬ related p28 b32 := by
  rintro (h1 | h1)
  · exact (by decide +kernel : ¬ (⟨6⟩ : Tag32) ≤ ⟨9⟩) h1.1
  · exact (by decide +kernel : ¬ (⟨9⟩ : Tag32) ≤ ⟨6⟩) h1.1

theorem p28le : p28 ≤ p50 :=
  different32 (by decide +kernel : (⟨6⟩ : Tag32) < ⟨10⟩)

theorem p50high : b32 < p50 :=
  lt_of_le_not_ge (different32 (by decide +kernel : (⟨9⟩ : Tag32) < ⟨10⟩))
    (fun k ↦ (by decide +kernel : ¬ (⟨10⟩ : Tag32) ≤ ⟨9⟩) k.1)

theorem p50low : p50 < a32 :=
  lt_of_le_not_ge (different32 (by decide +kernel : (⟨10⟩ : Tag32) < ⟨17⟩))
    (fun k ↦ (by decide +kernel : ¬ (⟨17⟩ : Tag32) ≤ ⟨10⟩) k.1)

theorem printSide {U : Bin Point32} (hu : printed32 U) : U p28 p50 = a32 := by
  have v := hu p28 p50
  have q : ¬ lowerEx32 p50 := fun k ↦ k.elim p50high.not_ge (fun j ↦ j (.inr p50high.le))
  have r : ¬ b32 ≤ p28 := fun k ↦ p28side (.inr k)
  have s : ¬ p28 < b32 := fun k ↦ p28side (.inl k.le)
  have t := (p50low.trans_le (sTop figure32)).not_ge
  have u : ¬ c32 < p50 := (p50low.trans_le (sTop figure32)).not_gt
  simp [q, r, s, rowMin32, rowMax32, p50low.not_ge, p50low.not_gt, t, u] at v
  exact v

theorem printFive {U : Bin Point32} (hu : printed32 U) : wt32 (U p50 p50) = 2 := by
  have v := hu p50 p50
  have q : ¬ lowerEx32 p50 := fun k ↦ k.elim p50high.not_ge (fun j ↦ j (.inr p50high.le))
  have w : wt32 p50 = 1 := by norm_num [wt32,p50,dot32]
  simp [q, p50high.le, p50low.le, label32, labelsAt, w] at v
  norm_num at v
  linarith

def claim_45 : Prop := ∀ r, upInv eg32 r → printed32 (upFormula eg32 r a32 c32)

theorem refute_claim_45 : ¬ claim_45 := by
  intro k
  obtain ⟨r, hr⟩ := actualInverse
  have p := printSide (k _ hr)
  have e : upFormula eg32 r a32 c32 p28 p50 = p28 :=
    sMix figure32 hr (by norm_num [wt32,p28,dot32]) (by norm_num [wt32,p50,dot32])
  exact p50low.not_ge (p28le.trans' (e.symm.trans p).ge)

def claim_46 : Prop := ∃ U, printed32 U ∧ twoAt U b32 a32 c32

theorem refute_claim_46 : ¬ claim_46 := by
  rintro ⟨U, hU, hu⟩
  have k := figure32.asc (hu.1.2.2.1 _ _ p50 p28le)
  rw [printSide hU, printFive hU, figure32.h3] at k
  norm_num at k

noncomputable def cutBack {L : Type} [LE L] (f : L → EReal) (a x : L) : L := by
  classical
  exact if f x ∈ faSet f a then a else x

omit [BoundedOrder Y] in
theorem faOutside {f : Y → EReal} (hi : Function.Injective f) {x : Y} (k : related x a) :
    f x ∉ faSet f a := fun h0 ↦ ((fa_member hi _ _).mp h0).2.2 k

omit [BoundedOrder Y] in
theorem cutClosed {f : Y → EReal} (hi : Function.Injective f) (a x : Y) :
    f (cutBack f a x) ∉ faSet f a := by
  unfold cutBack
  split
  · exact faOutside hi (.inl le_rfl)
  · exact ‹_›

omit [BoundedOrder Y] in
theorem cutSame {f : Y → EReal} (hi : Function.Injective f) {x : Y} (k : related x a) :
    cutBack f a x = x := by simp [cutBack, faOutside hi k]

omit [BoundedOrder Y] in
theorem cutStrip {f : Y → EReal} {r : EReal → Y} (hi : Function.Injective f)
    (hr : upInv f r) (a c x y : Y) (hx : f x ∈ faSet f a) :
    upFormula f r a c x y = stripFormula f r a c (cutBack f a x) (cutBack f a y) := by
  have ⟨h1,h2,h3⟩ := (fa_member hi _ _).mp hx
  have ha := h1.trans h2
  rw [show cutBack f a x = a by simp [cutBack,hx], strip_at_cut hr a c _ ha]
  by_cases hy : f y < 0
  · have k : f y ∉ faSet f a := fun h0 ↦ hy.not_ge ((fa_member hi _ _).mp h0).1.le
    simp [cutBack, k, hy, upFormula, h3, h1.not_ge, highPair, h2.not_gt,
      mixUp, inUp, hy.not_ge, (hy.trans ha).not_gt, min_eq_right (hy.trans h1).le, hr.1 _]
  · have hnn : 0 ≤ f (cutBack f a y) := by
      unfold cutBack
      split
      · exact ha.le
      · exact le_of_not_gt hy
    have hm : mixUp f a x y := by
      rcases le_or_gt (f y) (f a) with k | k
      · exact .inr (.inr (.inr ⟨hx, le_of_not_gt hy, k⟩))
      · exact .inr (.inl ⟨⟨h1.le,h2.le⟩, k⟩)
    simp [upFormula, h1.not_ge, h3, hm, hnn.not_gt]

omit [BoundedOrder Y] in
theorem mid_rel {f : Y → EReal} (hb : b ≤ a) (hi : Function.Injective f) (hz : f b = 0)
    {x : Y} (hn : f x ∉ faSet f a) (hx : inUp (f a) (f x)) : related x a := by
  rcases hx.1.eq_or_lt with h | h
  · exact .inl ((hi (h.symm.trans hz.symm)).trans_le hb)
  rcases hx.2.eq_or_lt with k | k
  · exact .inl (hi k).le
  · by_contra q
    exact hn ((fa_member hi _ _).mpr ⟨h,k,q⟩)

theorem generalStrip {f : Y → EReal} {r : EReal → Y} (hf : upAssumptions f b a c)
    (hr : upInv f r) (x y : Y) :
    upFormula f r a c x y = stripFormula f r a c (cutBack f a x) (cutBack f a y) := by
  obtain ⟨hb, _, hi, hm, hz, _⟩ := hf
  by_cases hx : f x ∈ faSet f a
  · exact cutStrip hi hr a c x y hx
  by_cases hy : f y ∈ faSet f a
  · rw [up_comm, strip_comm]
    exact cutStrip hi hr a c y x hy
  rw [show cutBack f a x = x by simp [cutBack,hx], show cutBack f a y = y by simp [cutBack,hy]]
  by_cases hn : f x ≤ 0 ∧ f y ≤ 0
  · have hl := (add_le_of_nonpos_right hn.2).trans (hn.1.trans (hz.symm.trans_le (hm hb)))
    simp [upFormula, stripFormula, pairUp, hn, hl]
  · classical
    unfold upFormula stripFormula
    rw [ite_eq_right hn]
    refine if_congr ?_ rfl (if_congr ?_ rfl rfl)
    · simp only [pairUp, hn, or_false]
      exact ⟨fun k ↦ ⟨k.1,k.2.1⟩, fun k ↦ ⟨k.1,k.2,mid_rel hb hi hz hx k.1,
        mid_rel hb hi hz hy k.2⟩⟩
    · simp [mixUp, hx, hy]

theorem stableSum {f : Y → EReal} {r : EReal → Y} (hf : upAssumptions f b a c)
    (hr : upInv f r) {x y : Y} (hx : f x ∉ faSet f a) (hy : f y ∉ faSet f a)
    (hp : pairUp (f a) (f x) (f y)) :
    f (r (min (f x + f y) (f a))) ∉ faSet f a := by
  obtain ⟨_, _, hi, hm, hz, hk, _, _, _, hs⟩ := hf
  let v := r (min (f x + f y) (f a))
  intro hbad
  obtain ⟨hv, ha, hcomp⟩ := (fa_member hi v a).mp hbad
  have he : f v = max (f ⊥) (min (f x + f y) (f a)) := rangeCap hm hr hk hp
  have hbot : f ⊥ ≤ 0 := (hm bot_le).trans_eq hz
  have he' : f v = min (f x + f y) (f a) := by
    rcases le_total (f ⊥) (min (f x + f y) (f a)) with k | k
    · exact he.trans (max_eq_right k)
    · exact (hv.not_ge ((he.trans (max_eq_left k)).trans_le hbot)).elim
  have hev : f v = f x + f y := by
    rcases le_total (f x + f y) (f a) with k | k
    · exact he'.trans (min_eq_left k)
    · exact (ha.ne (he'.trans (min_eq_right k))).elim
  rw [hev] at hv ha
  rcases hp with ⟨⟨ux,_⟩,⟨uy,_⟩⟩ | ⟨ux,uy⟩
  · rcases ux.eq_or_lt with kx | kx
    · rw [kx.symm, zero_add] at hev
      exact hy (hev ▸ hbad)
    rcases uy.eq_or_lt with ky | ky
    · rw [ky.symm, add_zero] at hev
      exact hx (hev ▸ hbad)
    exact hcomp (hs x y kx ((le_add_of_nonneg_right uy).trans_lt ha) ky
      ((le_add_of_nonneg_left ux).trans_lt ha) hv ha.le v hev)
  · exact hv.not_ge ((add_le_of_nonpos_right uy).trans ux)

theorem stableStrip {f : Y → EReal} {r : EReal → Y} (hf : upAssumptions f b a c)
    (hr : upInv f r) {x y : Y} (hx : f x ∉ faSet f a) (hy : f y ∉ faSet f a) :
    f (stripFormula f r a c x y) ∉ faSet f a := by
  unfold stripFormula
  split
  · exact stableSum hf hr hx hy ‹_›
  split
  · exact faOutside hf.2.2.1 (.inl le_rfl)
  split
  · rcases max_choice (f x) (f y) with k | k
    · rwa [k, hr.1 x]
    · rwa [k, hr.1 y]
  · rcases min_choice (f x) (f y) with k | k
    · rwa [k, hr.1 x]
    · rwa [k, hr.1 y]

theorem stableBack {f : Y → EReal} {r : EReal → Y} (hf : upAssumptions f b a c)
    (hr : upInv f r) (x y : Y) : cutBack f a (upFormula f r a c x y) = upFormula f r a c x y := by
  have k : f (upFormula f r a c x y) ∉ faSet f a := by
    rw [generalStrip hf hr]
    exact stableStrip hf hr (cutClosed hf.2.2.1 _ _) (cutClosed hf.2.2.1 _ _)
  simp only [cutBack, ite_eq_right k]

theorem generalTransfer {f : Y → EReal} {r : EReal → Y} (hf : upAssumptions f b a c)
    (hr : upInv f r) (x y : Y) :
    f (upFormula f r a c x y) = layered (f ⊥) (f a) (f c)
      (f (cutBack f a x)) (f (cutBack f a y)) := by
  rw [generalStrip hf hr]
  obtain ⟨hb, _, _, hm, hz, hk, _⟩ := hf
  exact strip_transfer hm hr hk (hz.symm.trans_le (hm hb)) ((hm bot_le).trans_eq hz) c _ _

theorem generalAssoc {f : Y → EReal} {r : EReal → Y} (hf : upAssumptions f b a c)
    (hr : upInv f r) (x y z : Y) :
    upFormula f r a c (upFormula f r a c x y) z = upFormula f r a c x (upFormula f r a c y z) := by
  apply hf.2.2.1
  rw [generalTransfer hf hr, generalTransfer hf hr x, stableBack hf hr, stableBack hf hr,
    generalTransfer hf hr, generalTransfer hf hr]
  obtain ⟨hb, _, _, hm, hz, _⟩ := hf
  exact (layered_ok ((hm bot_le).trans_eq hz) (hz.symm.trans_le (hm hb)) (f c)).2.2.1 _
    (hm bot_le) _ (hm bot_le) _ (hm bot_le)

def usedInv {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (r : EReal → L) : Prop :=
  Function.LeftInverse r f ∧ ∀ t, t < f ⊥ → r t = ⊥

theorem usedFull {f : Y → EReal} {r : EReal → Y} (hm : Monotone f) (hr : upInv f r) :
    usedInv f r := by
  refine ⟨hr.1, ?_⟩
  intro t ht
  have k : t ∉ Set.range f := by
    rintro ⟨w,hw⟩
    exact ht.not_ge ((hm (bot_le (a := w))).trans_eq hw)
  exact le_bot_iff.mp ((hr.2 t k).1 ht)

theorem usedExists {f : Y → EReal} (hi : Function.Injective f) (hm : Monotone f) :
    ∃ r, usedInv f r := by
  classical
  refine ⟨fun t ↦ if ht : ∃ w, f w = t then Classical.choose ht else ⊥, ?_, ?_⟩
  · intro x
    have hx : ∃ y, f y = f x := ⟨x,rfl⟩
    simp only [dite_eq_left hx]
    exact hi (Classical.choose_spec hx)
  · intro t ht
    have k : ¬ ∃ w, f w = t := fun ⟨w,hw⟩ ↦ ht.not_ge ((hm (bot_le (a := w))).trans_eq hw)
    simp only [dite_eq_right k]

theorem sameInput {f : Y → EReal} {r s : EReal → Y}
    (hr : usedInv f r) (hs : usedInv f s) {t : EReal} (k : t ∈ Set.range f ∨ t < f ⊥) :
    r t = s t := by
  rcases k with ⟨z,rfl⟩ | h'
  · rw [hr.1 z,hs.1 z]
  · rw [hr.2 t h', hs.2 t h']

theorem formulaUnique {f : Y → EReal} {r s : EReal → Y} (hf : upAssumptions f b a c)
    (hr : usedInv f r) (hs : usedInv f s) : upFormula f r a c = upFormula f s a c := by
  obtain ⟨hb, _, _, hm, hz, hk, _⟩ := hf
  funext x y
  unfold upFormula
  split
  · rename_i k
    have q := hk x y (.inr k)
    rw [min_eq_left ((add_le_of_nonpos_right k.2).trans (k.1.trans
      (hz.symm.trans_le (hm hb))))] at q
    exact sameInput hr hs q
  split
  · rename_i k
    exact sameInput hr hs (hk x y (.inl ⟨k.1,k.2.1⟩))
  split
  · rfl
  split
  · exact sameInput hr hs (.inl ((max_choice (f x) (f y)).elim
      (fun k ↦ ⟨x,k.symm⟩) (fun k ↦ ⟨y,k.symm⟩)))
  · exact sameInput hr hs (.inl ((min_choice (f x) (f y)).elim
      (fun k ↦ ⟨x,k.symm⟩) (fun k ↦ ⟨y,k.symm⟩)))

def claim_47 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b a c : L) (f : L → EReal),
    upAssumptions f b a c → (∃ r, usedInv f r) ∧
    (∀ r, upInv f r → usedInv f r) ∧
    ∃! U : Bin L, ∀ r, usedInv f r → upFormula f r a c = U

theorem prove_claim_47 : claim_47 := by
  intro L _ _ b a c f hf
  obtain ⟨r, hr⟩ := usedExists hf.2.2.1 hf.2.2.2.1
  exact ⟨⟨r,hr⟩, fun _ ↦ usedFull hf.2.2.2.1,
    upFormula f r a c, fun _ hu ↦ formulaUnique hf hu hr, fun _ he ↦ (he r hr).symm⟩

def claim_48 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b a c : L) (f : L → EReal) (r : EReal → L),
    upAssumptions f b a c → upInv f r → ∀ x y, upFormula f r a c x y = upFormula f r a c y x

theorem prove_claim_48 : claim_48 := fun _ _ _ _ a c f r _ _ ↦ up_comm f r a c

def claim_49 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b a c : L) (f : L → EReal) (r : EReal → L),
    upAssumptions f b a c → upInv f r → ∀ x, x ≤ a →
      upFormula f r a c b x = r (min (f b + f x) (f a)) ∧
      r (min (f b + f x) (f a)) = r (f x) ∧ r (f x) = x

theorem prove_claim_49 : claim_49 := by
  intro L _ _ b a c f r hf hr x hx
  have eq : upFormula f r a c b x = x := by
    apply hf.2.2.1
    rw [generalTransfer hf hr, cutSame hf.2.2.1 (.inl hf.1), cutSame hf.2.2.1 (.inl hx), hf.2.2.2.2.1]
    exact layered_lo_id (hf.2.2.2.2.1.symm.trans_le (hf.2.2.2.1 hf.1)) _ _ (hf.2.2.2.1 hx)
  obtain ⟨hb, _, hi, hm, hz, _⟩ := hf
  rw [hz, zero_add, min_eq_left (hm hx), hr.1 x]
  exact ⟨eq, rfl, rfl⟩

theorem generalUpper {f : Y → EReal} {r : EReal → Y} (hf : upAssumptions f b a c)
    (hr : upInv f r) :
    (∀ x, a ≤ x → upFormula f r a c c x = x) ↔ a < c ∨ a = ⊤ := by
  have hb := hf.1
  have hc := hf.2.1
  have hi := hf.2.2.1
  have hm := hf.2.2.2.1
  have hz := hf.2.2.2.2.1
  have ha := hz.symm.trans_le (hm hb)
  have eqn (x : Y) (hx : a ≤ x) : f (upFormula f r a c c x) =
      layered (f ⊥) (f a) (f c) (f c) (f x) := by
    rw [generalTransfer hf hr, cutSame hi (.inr hc), cutSame hi (.inr hx)]
  constructor
  · intro hu
    rcases hc.eq_or_lt with rfl | k
    · right
      by_contra he
      have ht := hm.strictMono_of_injective hi (lt_top_iff_ne_top.mpr he)
      have h' := eqn ⊤ le_top
      rw [hu ⊤ le_top] at h'
      simp [layered, ha.not_gt, (ha.trans ht.le).not_gt, upperZone, ht.not_ge, ht.ne.symm] at h'
    · exact .inl k
  · intro h x hx
    apply hi
    rw [eqn x hx]
    exact layered_hi_id ha (hm hc) _ (hm hx) (h.imp (fun t ↦ hm.strictMono_of_injective hi t)
      (fun k ↦ congrArg f (le_antisymm (le_top.trans_eq k.symm) hx)))

def claim_50 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b a c : L) (f : L → EReal) (r : EReal → L),
    upAssumptions f b a c → upInv f r → ∀ x, a ≤ x →
    (f a ≤ f x ∧ f x ≤ f c →
        upFormula f r a c c x = r (min (f c) (f x)) ∧ r (min (f c) (f x)) = r (f x) ∧ r (f x) = x) ∧
    (f c ≤ f x →
        upFormula f r a c c x = r (max (f c) (f x)) ∧ r (max (f c) (f x)) = r (f x) ∧ r (f x) = x)

theorem refute_claim_50 : ¬ claim_50 := by
  intro h
  have g := idHyp 0 le_rfl
  have u : ∀ x, (0 : EReal) ≤ x → upFormula id id 0 0 0 x = x := by
    intro x hx
    obtain ⟨u,v,w⟩ := (h _ _ _ _ _ _ g idInv x hx).2 hx
    exact u.trans (v.trans w)
  rcases (generalUpper g idInv).mp u with k | k
  · exact (lt_irrefl _ k).elim
  · exact (zero_lt_one (α := EReal)).not_ge (le_top.trans_eq k.symm)

def claim_51 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b a c : L) (f : L → EReal) (r : EReal → L),
    upAssumptions f b a c → upInv f r → ∀ x y z, x ≤ y →
    upFormula f r a c x z ≤ upFormula f r a c y z

theorem refute_claim_51 : ¬ claim_51 := by
  intro h
  obtain ⟨r, hr⟩ := (hasBothInverses posF_inj).1
  have k := h Five ⊥ crest ⊤ posF r (posHyp _ (.inl rfl)) hr ⊥ pAtom pAtom bot_le
  have e : ¬ pAtom ≤ qAtom := by decide
  apply e
  simpa [upFormula, posBottom, posAtom.not_ge, inUp, related, posAtom.le, posNonnegative,
    posF_mon pBelow, posF_mon qBelow, pBelow, posDouble, hr.1 _] using k

def claim_52 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b a c : L) (f : L → EReal) (r : EReal → L),
    upAssumptions f b a c → upInv f r → ∀ x y z,
    upFormula f r a c x (upFormula f r a c y z) = upFormula f r a c (upFormula f r a c x y) z

theorem prove_claim_52 : claim_52 :=
  fun _ _ _ _ _ _ _ _ hf hr x y z ↦ (generalAssoc hf hr x y z).symm

def claim_53 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (U : Bin L) (e a : L),
    (uniAt U e → ∃ b v c, twoAt U b v c) ∧
    (nullAt U a → twoAt U ⊥ a ⊤) ∧
    (uniNullAt U e a → twoAt U e a ⊤) ∧ (nullUniAt U a e → twoAt U ⊥ a e)

theorem prove_claim_53 : claim_53 := by
  intro L _ _ U e a
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun h ↦ ⟨e,e,e,h.1,le_rfl,le_rfl,fun x _ ↦ (h.2 x).1,fun x _ ↦ (h.2 x).1⟩
  · exact fun h ↦ ⟨h.1,bot_le,le_top,fun x k ↦ (h.1.1 ⊥ x).trans (h.2.1 x k),
      fun x k ↦ (h.1.1 ⊤ x).trans (h.2.2 x k)⟩
  · exact fun h ↦ ⟨h.1,h.2.1.le,le_top,h.2.2.1,fun x k ↦ (h.1.1 ⊤ x).trans (h.2.2.2 x k)⟩
  · exact fun h ↦ ⟨h.1,bot_le,h.2.1.le,fun x k ↦ (h.1.1 ⊥ x).trans (h.2.2.1 x k),h.2.2.2⟩

theorem iGenAll (a : UInterval) : upClosure intervalGen a := by
  intro x y _
  let t := min ((x : ℝ) + (y : ℝ)) (a : ℝ)
  have ht : t ∈ unitInterval :=
    ⟨le_min (add_nonneg x.2.1 y.2.1) a.2.1, (min_le_right _ _).trans a.2.2⟩
  left
  refine ⟨⟨t, ht⟩, ?_⟩
  unfold intervalGen
  rw [← EReal.coe_add, ← EReal.coe_strictMono.monotone.map_min]

theorem iGenGood {r : EReal → UInterval} (hr : upInv intervalGen r) (a : UInterval) :
    upAssumptions intervalGen ⊥ a ⊤ ∧ twoAt (upFormula intervalGen r a ⊤) ⊥ a ⊤ := by
  have k := (prove_claim_19 ⊥ a ⊤ intervalGen bot_le le_top iGenMono.injective iGenMono.monotone
    iGen0).mpr (iGenAll a)
  have he : upFormula intervalGen r a ⊤ = stripFormula intervalGen r a ⊤ := by
    funext x y
    rw [generalStrip k hr, cutSame iGenMono.injective (show related x a from le_total _ _),
      cutSame iGenMono.injective (show related y a from le_total _ _)]
  refine ⟨k, ?_⟩
  rw [he]
  exact (strip_exact bot_le le_top iGenMono iGen0 hr (iGenAll a)).mpr (lt_or_eq_of_le le_top)

def admitsGen {L : Type} [Lattice L] [BoundedOrder L] (U : Bin L) : Prop :=
  ∃ b a c f r, (upAssumptions f b a c ∧ upInv f r ∧ U = upFormula f r a c ∧ twoAt U b a c) ∨
    (downAssumptions f b a c ∧ downInv f r ∧ U = downFormula f r a c ∧ twoAt U b a c)

def claim_54 : Prop :=
  (∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (U : Bin L) (e : L), uniAt U e ∧ admitsGen U) ∧
  (∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (U : Bin L) (a : L), nullAt U a ∧ admitsGen U) ∧
  (∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (U : Bin L) (e a : L),
    uniNullAt U e a ∧ admitsGen U) ∧
  (∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (U : Bin L) (a e : L),
    nullUniAt U a e ∧ admitsGen U)

theorem prove_claim_54 : claim_54 := by
  obtain ⟨r, hr⟩ := (hasBothInverses iGenMono.injective).1
  have hg (a : UInterval) : admitsGen (upFormula intervalGen r a ⊤) :=
    ⟨⊥,a,⊤,intervalGen,r,.inl ⟨(iGenGood hr a).1,hr,rfl,(iGenGood hr a).2⟩⟩
  obtain ⟨e, hu⟩ := prove_claim_8 UInterval _ _ _ _ (iGenGood hr ⊤).2 (.inl rfl)
  obtain ⟨a, h1, h2⟩ := exists_between (bot_lt_top : (⊥ : UInterval) < ⊤)
  have h := (iGenGood hr a).2
  have n := prove_claim_9 UInterval _ _ h
  exact ⟨⟨UInterval,inferInstance,inferInstance,_,e,hu,hg ⊤⟩,
    ⟨UInterval,inferInstance,inferInstance,_,a,n,hg a⟩,
    ⟨UInterval,inferInstance,inferInstance,_,⊥,a,⟨h.1,h1,h.2.2.2.1,n.2.2⟩,hg a⟩,
    ⟨UInterval,inferInstance,inferInstance,_,a,⊤,⟨h.1,h2,n.2.1,h.2.2.2.2⟩,hg a⟩⟩

theorem cardinalObstruction (U : Bin (Set EReal)) : ¬ admitsGen U := by
  rintro ⟨b,a,c,f,r, hf | hf⟩
  · exact Function.cantor_injective f hf.1.2.2.1
  · exact Function.cantor_injective f hf.1.2.2.1

theorem noUniversalGenerator :
    ∃ U : Bin (Set EReal), uniAt U ⊤ ∧ nullAt U ⊥ ∧ nullUniAt U ⊥ ⊤ ∧ ¬ admitsGen U := by
  have hu : uniAt (fun x y : Set EReal ↦ x ⊓ y) ⊤ :=
    ⟨regularInf, fun x ↦ ⟨top_inf_eq x, inf_top_eq x⟩⟩
  have hn := (prove_claim_2 (Set EReal) _).1.mp ((rightId_iff_uniAt _ _).mpr hu)
  exact ⟨_,hu,hn,⟨hu.1,bot_lt_top,hn.2.1,fun x _ ↦ (hu.2 x).1⟩, cardinalObstruction _⟩

end Audit.A5169
