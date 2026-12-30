import Mathlib
import Audit.A9084

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11331

/- We use augmented simplices (lists, with the empty list in degree zero).
   Their mod-two coboundary evaluates a cochain on all single deletions. -/

open scoped Classical

abbrev Bit := ZMod 2

lemma two_zero (a : Bit) : a + a = 0 := by
  revert a
  decide

variable {V1 W1 : Type}

def diff : (List V1 → Bit) → List V1 → Bit
  | _, [] => 0
  | f, x :: l => f l + diff (fun t => f (x :: t)) l

lemma diff_add (f g : List V1 → Bit) (l : List V1) :
    diff (fun s => f s + g s) l = diff f l + diff g l := by
  induction l generalizing f g with
  | nil => simp [diff]
  | cons x l ih =>
    simp only [diff]
    rw [ih (fun t => f (x :: t)) (fun t => g (x :: t))]
    ac_rfl

lemma diff_zero (l : List V1) : diff (fun _ => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [diff, ih]

lemma diff_sq (f : List V1 → Bit) (l : List V1) : diff (diff f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    simp only [diff]
    rw [diff_add f (diff (fun t => f (x :: t))), ih, add_zero, two_zero]

lemma diff_map (f : List W1 → Bit) (u : V1 → W1) (l : List V1) :
    diff (fun t => f (t.map u)) l = diff f (l.map u) := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, diff]
    rw [ih (fun t => f (u x :: t))]

lemma diff_congr {f g : List V1 → Bit} {l : List V1}
    (h : ∀ s : List V1, s ⊆ l → s.length + 1 = l.length → f s = g s) :
    diff f l = diff g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    simp only [diff]
    rw [h l (List.subset_cons_of_subset _ (List.Subset.refl _)) rfl]
    congr 1
    refine ih ?_
    intro s hs he
    exact h (x :: s) (List.cons_subset_cons _ hs) (by simpa using he)

lemma diff_vanish {f : List V1 → Bit} {l : List V1}
    (h : ∀ s : List V1, s ⊆ l → s.length + 1 = l.length → f s = 0) :
    diff f l = 0 :=
  (diff_congr (g := fun _ => 0) h).trans (diff_zero l)

def Symm (f : List V1 → Bit) : Prop := ∀ ⦃l r⦄, List.Perm l r → f l = f r

lemma diff_symm {f : List V1 → Bit} (h : Symm f) : Symm (diff f) := by
  intro l r p
  induction p generalizing f with
  | nil => rfl
  | cons x p ih =>
    rw [diff, diff, h p, ih (f := fun t => f (x :: t)) (fun _ _ q => h (.cons _ q))]
  | swap x y l =>
    simp only [diff]
    rw [show (fun t : List V1 => f (y :: x :: t)) = (fun t => f (x :: y :: t))
      from funext fun t => h (.swap _ _ t)]
    ac_rfl
  | trans _ _ ih jh => exact (ih h).trans (jh h)

lemma perm_pair {l : List V1} (h : ¬ l.Nodup) :
    ∃ x t, l.Perm (x :: x :: t) := by
  induction l with
  | nil => exact False.elim (h List.nodup_nil)
  | cons x l ih =>
    by_cases hx : x ∈ l
    · exact ⟨x, l.erase x, (List.perm_cons_erase hx).cons x⟩
    · obtain ⟨y, t, hyt⟩ := ih (fun hl => h (List.nodup_cons.mpr ⟨hx, hl⟩))
      exact ⟨y, x :: t, (hyt.cons x).trans ((List.Perm.swap _ _ _).trans
        (List.Perm.cons _ (.swap _ _ _)))⟩

lemma diff_alternating {f : List V1 → Bit} (hs : Symm f)
    (ha : ∀ l, ¬l.Nodup → f l = 0) {l : List V1} (h : ¬l.Nodup) :
    diff f l = 0 := by
  obtain ⟨x, t, ht⟩ := perm_pair h
  rw [diff_symm hs ht]
  simp only [diff]
  have h0 : diff (fun r => f (x :: x :: r)) t = 0 :=
    diff_vanish fun r _ _ => ha _ (by simp)
  rw [h0, add_zero, two_zero]

open scoped Classical

/- The label cochain selects the sign of a smallest index. Its coboundary
   is antipodally invariant. Repeated labels give zero in every degree. -/
abbrev Label (m2 : ℕ) := Fin m2 × Bool

variable {m2 : ℕ}

def flip (z : Label m2) : Label m2 := (z.1, !z.2)

def coherent (s : List (Label m2)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x.1 = y.1 → x = y

lemma coherent.subset {s t : List (Label m2)} (hs : coherent s) (ht : t ⊆ s) :
    coherent t := fun x hx y hy => hs x (ht hx) y (ht hy)

def gate (s : List (Label m2)) : Prop :=
  ∃ z ∈ s, z.2 = true ∧ ∀ w ∈ s, z.1 ≤ w.1

lemma gate_perm {s t : List (Label m2)} (h : s.Perm t) : gate s = gate t := by
  simp only [gate, h.mem_iff]

lemma gate_flip {s : List (Label m2)} (hs : coherent s) (h : s ≠ []) :
    gate (s.map flip) ↔ ¬gate s := by
  constructor
  · rintro ⟨a, ha, hsign, hmin⟩ ⟨b, hb, hsign', hmin'⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    have he : x = b := hs x hx b hb (le_antisymm
      (hmin (flip b) (List.mem_map.mpr ⟨b, hb, rfl⟩)) (hmin' x hx))
    subst x
    simp [flip, hsign'] at hsign
  · intro hg
    have hn : s.toFinset.Nonempty := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil s h
      exact ⟨x, List.mem_toFinset.mpr hx⟩
    obtain ⟨x, hx, hm⟩ := s.toFinset.exists_min_image Prod.fst hn
    have hx' := List.mem_toFinset.mp hx
    have hsign : x.2 ≠ true :=
      fun ht => hg ⟨x, hx', ht, fun y hy => hm y (List.mem_toFinset.mpr hy)⟩
    refine ⟨flip x, List.mem_map.mpr ⟨x, hx', rfl⟩, by simp [flip, hsign], ?_⟩
    intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    exact hm y (List.mem_toFinset.mpr hy)

noncomputable def alternating : ℕ → List (Label m2) → Bit
  | 0, l => if l = [] then 1 else 0
  | n + 1, l => if gate l then diff (alternating n) l else 0

lemma alternating_symm (n : ℕ) : Symm (alternating (m2 := m2) n) := by
  induction n with
  | zero =>
    intro l r h
    simp only [alternating, show (l = []) = (r = []) by
      simp only [← List.length_eq_zero_iff, h.length_eq]]
  | succ n ih =>
    intro l r h
    simp only [alternating, gate_perm h, diff_symm ih h]

lemma alternating_dup (n : ℕ) {s : List (Label m2)} (h : ¬s.Nodup) :
    alternating n s = 0 := by
  induction n generalizing s with
  | zero =>
    have hn : s ≠ [] := by rintro rfl; exact h List.nodup_nil
    simp [alternating, hn]
  | succ n ih =>
    simp only [alternating]
    split
    · exact diff_alternating (alternating_symm n) (fun _ => ih) h
    · rfl

lemma alternating_top (n : ℕ) {s : List (Label m2)} (h : coherent s)
    (hl : m2 < s.length) : alternating n s = 0 := by
  apply alternating_dup n
  intro hd
  have hd' : (s.map Prod.fst).Nodup := List.Nodup.map_on h hd
  have hc := Finset.card_le_univ (s.map Prod.fst).toFinset
  rw [List.toFinset_card_of_nodup hd', List.length_map, Fintype.card_fin] at hc
  exact (not_lt_of_ge hc) hl

lemma alternating_flip (n : ℕ) {s : List (Label m2)} (h : coherent s) :
    alternating (n + 1) s + alternating (n + 1) (s.map flip) = diff (alternating n) s := by
  induction n generalizing s with
  | zero =>
    have he : (fun t : List (Label m2) => alternating 0 (t.map flip)) = alternating 0 := by
      funext t
      simp [alternating]
    by_cases hn : s = []
    · subst s
      simp [alternating, gate, diff]
    · rw [alternating, alternating, ← diff_map, he]
      by_cases hg : gate s
      · rw [ite_eq_left hg, ite_eq_right (mt (gate_flip h hn).mp (not_not.mpr hg)), add_zero]
      · rw [ite_eq_right hg, ite_eq_left ((gate_flip h hn).mpr hg), zero_add]
  | succ n ih =>
    have he : diff (alternating (n + 1)) s = diff (alternating (n + 1)) (s.map flip) := by
      have hh : diff (fun t => alternating (n+1) t + alternating (n+1) (t.map flip)) s =
          diff (diff (alternating n)) s :=
        diff_congr fun _ hu _ => ih (h.subset hu)
      rw [diff_add, diff_map, diff_sq] at hh
      exact add_right_cancel (hh.trans (two_zero _).symm)
    by_cases hn : s = []
    · subst s
      simp [alternating, gate, diff]
    · rw [alternating, alternating, ← he]
      by_cases hg : gate s
      · rw [ite_eq_left hg, ite_eq_right (mt (gate_flip h hn).mp (not_not.mpr hg)), add_zero]
      · rw [ite_eq_right hg, ite_eq_left ((gate_flip h hn).mpr hg), zero_add]

/- The positive hemisphere of a cross-polytope is the cone from the
   first basis vector over both hemispheres of the remaining coordinates. -/
variable {V3 : Type} [AddGroup V3]

def antipode (l : List V3) := l.map Neg.neg

lemma antipode_twice (l : List V3) : antipode (antipode l) = l := by
  simp [antipode, List.map_map]

def hemi : List V3 → (List V3 → Bit) → Bit
  | [], f => f []
  | [x], f => f [x]
  | x :: y :: t, f =>
    hemi (y :: t) (fun s => f (x :: s)) +
    hemi (y :: t) (fun s => f (x :: antipode s))

lemma hemi_add (l : List V3) (f g : List V3 → Bit) :
    hemi l (fun s => f s + g s) = hemi l f + hemi l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y t =>
      simp only [hemi]
      rw [ih (fun s => f (x :: s)) (fun s => g (x :: s)),
        ih (fun s => f (x :: antipode s)) (fun s => g (x :: antipode s))]
      ac_rfl

lemma hemi_zero (l : List V3) : hemi l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y t => rw [hemi, ih, two_zero]

lemma hemi_diff (x : V3) (l : List V3) (f : List V3 → Bit) :
    hemi (x :: l) (diff f) =
      if l = [] then f [] else hemi l f + hemi l (fun t => f (antipode t)) := by
  induction l generalizing x f with
  | nil => simp [hemi, diff]
  | cons y t ih =>
    let g := fun s => f (x :: s)
    have hd : hemi (y :: t) (diff g) =
        hemi (y :: t) (fun s => diff g (antipode s)) := by
      have he : (fun s => diff g (antipode s)) = diff (fun s => g (antipode s)) :=
        funext fun s => (diff_map g Neg.neg s).symm
      rw [he, ih, ih]
      split
      · rfl
      · simp only [antipode_twice]
        exact add_comm _ _
    rw [hemi, ite_eq_right (List.cons_ne_nil y t)]
    simp only [diff]
    rw [hemi_add _ f (diff g), hemi_add _ (fun s => f (antipode s))
      (fun s => diff g (antipode s)), hd, add_add_add_comm, two_zero, add_zero]

lemma hemi_sign {ι3 : Type} [DecidableEq ι3] (b : ι3 → V3) (l : List ι3)
    (hl : l.Nodup) (f : List V3 → Bit)
    (h : ∀ u : ι3 → Bool, f (l.map (fun i => if u i then b i else -b i)) = 0) :
    hemi (l.map b) f = 0 := by
  induction l generalizing f with
  | nil => exact h (fun _ => true)
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp hl
    have h' (u : ι3 → Bool) :
        f (b x :: l.map (fun i => if u i then b i else -b i)) = 0 := by
      have hh := h (Function.update u x true)
      have he : l.map (fun i => if Function.update u x true i then b i else -b i) =
          l.map (fun i => if u i then b i else -b i) := by
        apply List.map_congr_left
        intro i hi
        have hne : i ≠ x := fun he => hx (he ▸ hi)
        rw [Function.update_of_ne hne]
      simpa only [List.map_cons, he, Function.update_self, ite_true] using hh
    cases l with
    | nil => exact h' (fun _ => true)
    | cons y t =>
      rw [List.map_cons, List.map_cons, hemi]
      have h₁ := ih hl (fun s => f (b x :: s)) h'
      have h₂ : hemi ((y :: t).map b) (fun s => f (b x :: antipode s)) = 0 := by
        apply ih hl
        intro u
        have he : antipode ((y :: t).map (fun i => if u i then b i else -b i)) =
            (y :: t).map (fun i => if (!u i) then b i else -b i) := by
          rw [antipode, List.map_map]
          apply List.map_congr_left
          intro i _
          cases hu : u i <;> simp [hu]
        rw [he]
        exact h' (fun i => !u i)
      exact (congrArg₂ (· + ·) h₁ h₂).trans (zero_add 0)

open scoped Classical

variable {V4 : Type} [AddCommGroup V4] [Module ℝ V4]
abbrev Form (V4 : Type) [AddCommGroup V4] [Module ℝ V4] := V4 →ₗ[ℝ] ℝ

def side (h : Form V4) (s : List V4) : Prop :=
  (∀ x ∈ s, 0 ≤ h x) ∨ (∀ x ∈ s, h x ≤ 0)

lemma side.subset {h : Form V4} {s t : List V4} (hs : side h s) (ht : t ⊆ s) :
    side h t := hs.imp (fun hp x hx => hp x (ht hx)) (fun hp x hx => hp x (ht hx))

lemma side.cons {h : Form V4} {s : List V4} {z : V4} (hs : side h s) (hz : h z = 0) :
    side h (z :: s) := by
  simp only [side, List.forall_mem_cons, hz, le_refl, true_and]
  exact hs

lemma side_neg (h : Form V4) (s : List V4) : side h (s.map Neg.neg) ↔ side h s := by
  simp only [side, List.forall_mem_map, map_neg, neg_nonneg, neg_nonpos]
  exact or_comm

/- A mixed simplex is split by coning its subdivided boundary from the
   positive combination of the first two vertices of opposite signs that
   lies on the cutting hyperplane. This choice commutes with negation. -/
noncomputable def firstPos (h : Form V4) : List V4 → V4
  | [] => 0
  | x :: t => if 0 < h x then x else firstPos h t

lemma firstPos_spec (h : Form V4) (s : List V4) (hs : ∃ x ∈ s, 0 < h x) :
    firstPos h s ∈ s ∧ 0 < h (firstPos h s) := by
  induction s with
  | nil => simp at hs
  | cons x l ih =>
    by_cases hx : 0 < h x
    · rw [firstPos, ite_eq_left hx]
      exact ⟨List.mem_cons_self, hx⟩
    · rw [firstPos, ite_eq_right hx]
      have hn : ∃ y ∈ l, 0 < h y := by
        obtain ⟨y, hy, hp⟩ := hs
        rcases List.mem_cons.mp hy with rfl | hy
        · exact (hx hp).elim
        · exact ⟨y, hy, hp⟩
      exact ⟨List.mem_cons_of_mem _ (ih hn).1, (ih hn).2⟩

lemma firstPos_neg (h : Form V4) (s : List V4) :
    firstPos h (s.map Neg.neg) = -firstPos (-h) s := by
  induction s with
  | nil => simp [firstPos]
  | cons x l ih =>
    simp only [List.map_cons, firstPos, map_neg, LinearMap.neg_apply, ih]
    split <;> rfl

noncomputable def apex (h : Form V4) (s : List V4) : V4 :=
  h (firstPos h s) • firstPos (-h) s + (-h) (firstPos (-h) s) • firstPos h s

lemma apex_zero (h : Form V4) (s : List V4) : h (apex h s) = 0 := by
  simp only [apex, map_add, map_smul, smul_eq_mul, LinearMap.neg_apply, neg_mul]
  rw [mul_comm, add_neg_cancel]

lemma apex_neg (h : Form V4) (s : List V4) : apex h (s.map Neg.neg) = -apex h s := by
  simp only [apex, firstPos_neg, neg_neg, map_neg, LinearMap.neg_apply,
    smul_neg, neg_smul, neg_add_rev]

def closedUnder (K : V4 → Prop) : Prop :=
  ∀ x y : V4, K x → K y → ∀ a b : ℝ, 0 < a → 0 < b → K (a • x + b • y)

lemma apex_mem {K : V4 → Prop} (hK : closedUnder K) {s : List V4}
    (hs : ∀ x ∈ s, K x) {h : Form V4} (hm : ¬side h s) : K (apex h s) := by
  have hp : ∃ x ∈ s, 0 < h x := by
    by_contra hn
    exact hm (.inr fun x hx => le_of_not_gt fun ht => hn ⟨x, hx, ht⟩)
  have hn : ∃ x ∈ s, 0 < (-h) x := by
    by_contra he
    refine hm (.inl fun x hx => le_of_not_gt fun ht => he ⟨x, hx, ?_⟩)
    exact neg_pos.mpr ht
  obtain ⟨hip, hp'⟩ := firstPos_spec h s hp
  obtain ⟨hin, hn'⟩ := firstPos_spec (-h) s hn
  exact hK _ _ (hs _ hin) (hs _ hip) _ _ hp' hn'

lemma closedUnder.le {K : V4 → Prop} (hK : closedUnder K) (h : Form V4) :
    closedUnder (fun x => K x ∧ h x ≤ 0) := by
  intro x y hx hy a b ha hb
  refine ⟨hK _ _ hx.1 hy.1 _ _ ha hb, ?_⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le hx.2)
    (mul_nonpos_of_nonneg_of_nonpos hb.le hy.2)

lemma closedUnder.ge {K : V4 → Prop} (hK : closedUnder K) (h : Form V4) :
    closedUnder (fun x => K x ∧ 0 ≤ h x) := by
  intro x y hx hy a b ha hb
  refine ⟨hK _ _ hx.1 hy.1 _ _ ha hb, ?_⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha.le hx.2) (mul_nonneg hb.le hy.2)

open scoped Classical

variable {V5 : Type} [AddCommGroup V5] [Module ℝ V5]

/- The dual of the subdivision operator. In a mixed simplex we evaluate
   on the cones over all subdivided facets. The parameter n counts the
   available number of vertices, including the current one. -/
noncomputable def subdiv (h : Form V5) : ℕ → (List V5 → Bit) → List V5 → Bit
  | 0, f, l => f l
  | n+1, f, l => if side h l then f l else
      diff (subdiv h n (fun s => f (apex h l :: s))) l

lemma subdiv_same (h : Form V5) (n : ℕ) (f : List V5 → Bit)
    {l : List V5} (hs : side h l) : subdiv h n f l = f l := by
  cases n with
  | zero => rfl
  | succ n => rw [subdiv, ite_eq_left hs]

lemma subdiv_add (h : Form V5) (n : ℕ) (f g : List V5 → Bit) :
    subdiv h n (fun t => f t + g t) = fun s => subdiv h n f s + subdiv h n g s := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    funext l
    simp only [subdiv]
    split
    · rfl
    · rw [ih (fun t => f (apex h l :: t)) (fun t => g (apex h l :: t)), diff_add]

lemma subdiv_diff (h : Form V5) (n : ℕ) (f : List V5 → Bit) :
    subdiv h (n+1) (diff f) = diff (subdiv h n f) := by
  induction n generalizing f with
  | zero =>
    funext l
    rw [subdiv]
    split
    · rfl
    · change diff (fun s => f s + diff (fun t => f (apex h l :: t)) s) l = diff f l
      rw [diff_add, diff_sq, add_zero]
  | succ n ih =>
    funext l
    rw [subdiv]
    split
    next hs => exact diff_congr fun _ ht _ => (subdiv_same h _ f (hs.subset ht)).symm
    next =>
      simp only [diff]
      rw [subdiv_add h (n+1) f (diff (fun s => f (apex h l :: s))), diff_add,
        ih, diff_sq, add_zero]

lemma subdiv_neg (h : Form V5) (n : ℕ) (f : List V5 → Bit) :
    subdiv h n (fun t => f (antipode t)) = fun s => subdiv h n f (antipode s) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    funext l
    simp only [subdiv, antipode, side_neg, apex_neg, List.map_cons]
    split
    · rfl
    · unfold antipode at ih
      rw [ih (fun t => f (-apex h l :: t))]
      exact diff_map _ Neg.neg _

lemma subdiv_vanish {K : V5 → Prop} (hK : closedUnder K) (h : Form V5) (n : ℕ)
    (f : List V5 → Bit) (l : List V5) (hl : ∀ x ∈ l, K x) (hlen : l.length = n)
    (hz : ∀ s : List V5, (∀ x ∈ s, K x) → s.length = n → side h s → f s = 0) :
    subdiv h n f l = 0 := by
  induction n generalizing f l with
  | zero =>
    have he := List.length_eq_zero_iff.mp hlen
    subst l
    exact hz _ hl rfl (.inl (by simp))
  | succ n ih =>
    rw [subdiv]
    split
    next hs => exact hz _ hl hlen hs
    next hs =>
      have ha := apex_mem hK hl hs
      apply diff_vanish
      intro r hr he
      apply ih _ _ (fun x hx => hl _ (hr hx)) (by omega)
      intro s ht htlen hside
      apply hz _ _ (by simp [htlen]) (hside.cons (apex_zero h l))
      simpa only [List.forall_mem_cons] using And.intro ha ht

noncomputable def refineAll : List (Form V5) → ℕ → (List V5 → Bit) → List V5 → Bit
  | [], _, f => f
  | h :: H, n, f => subdiv h n (refineAll H n f)

lemma refine_add (H : List (Form V5)) (n : ℕ) (f g : List V5 → Bit) :
    refineAll H n (fun t => f t + g t) =
      fun s => refineAll H n f s + refineAll H n g s := by
  induction H with
  | nil => rfl
  | cons h H ih => rw [refineAll, ih, subdiv_add]; rfl

lemma refine_diff (H : List (Form V5)) (n : ℕ) (f : List V5 → Bit) :
    refineAll H (n+1) (diff f) = diff (refineAll H n f) := by
  induction H with
  | nil => rfl
  | cons h H ih => rw [refineAll, ih, subdiv_diff, refineAll]

lemma refine_neg (H : List (Form V5)) (n : ℕ) (f : List V5 → Bit) :
    refineAll H n (fun t => f (antipode t)) = fun s => refineAll H n f (antipode s) := by
  induction H with
  | nil => rfl
  | cons h H ih => rw [refineAll, ih, subdiv_neg]; rfl

lemma refine_base (H : List (Form V5)) (f : List V5 → Bit) :
    refineAll H 0 f = f := by
  induction H with
  | nil => rfl
  | cons h H ih => rw [refineAll, ih]; rfl

lemma refine_vanish {K : V5 → Prop} (hK : closedUnder K) (H : List (Form V5)) (n : ℕ)
    (f : List V5 → Bit) (l : List V5) (hl : ∀ x ∈ l, K x) (hlen : l.length = n)
    (hz : ∀ s : List V5, (∀ x ∈ s, K x) → s.length = n →
      (∀ h ∈ H, side h s) → f s = 0) : refineAll H n f l = 0 := by
  induction H generalizing K l with
  | nil => exact hz _ hl hlen (by simp)
  | cons h H ih =>
    rw [refineAll]
    apply subdiv_vanish hK h n _ _ hl hlen
    intro s hs hlen' hside
    rcases hside with hp | hn
    · apply ih (hK.ge h) s (fun x hx => ⟨hs _ hx, hp _ hx⟩) hlen'
      intro t ht hlt hht
      apply hz _ (fun x hx => (ht x hx).1) hlt
      exact List.forall_mem_cons.mpr ⟨.inl (fun x hx => (ht x hx).2), hht⟩
    · apply ih (hK.le h) s (fun x hx => ⟨hs _ hx, hn _ hx⟩) hlen'
      intro t ht hlt hht
      apply hz _ (fun x hx => (ht x hx).1) hlt
      exact List.forall_mem_cons.mpr ⟨.inr (fun x hx => (ht x hx).2), hht⟩

open scoped Classical

variable {V6 : Type} [AddCommGroup V6] [Module ℝ V6] {ι6 : Type} [DecidableEq ι6] {m6 : ℕ}

def admissible (H : List (Form V6)) (s : List V6) : Prop :=
  (∀ x ∈ s, x ≠ 0) ∧ ∀ h ∈ H, side h s

/- All signed basis vectors in one orthant lie in one open half-space;
   in particular coning within that orthant never creates the origin. -/
lemma hemi_cut_zero (H : List (Form V6)) (b : Module.Basis ι6 ℝ V6) (l : List ι6)
    (hl : l.Nodup) (f : List V6 → Bit)
    (hz : ∀ s : List V6, admissible H s → s.length = l.length → f s = 0) :
    hemi (l.map b) (refineAll H l.length f) = 0 := by
  apply hemi_sign b l hl
  intro u
  let p : Form V6 := b.constr ℝ (fun i => if u i then (1 : ℝ) else -1)
  have hk : closedUnder (fun x => 0 < p x) := by
    intro x y hx hy a c ha hc
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_pos (mul_pos ha hx) (mul_pos hc hy)
  apply refine_vanish hk _ _ _
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    cases hu : u i <;> simp [p, hu, Module.Basis.constr_basis]
  · exact List.length_map _
  · intro s hs hlen hside
    apply hz s ⟨?_, hside⟩ hlen
    intro x hx he
    have hp := hs x hx
    rw [he, map_zero] at hp
    exact (lt_irrefl _) hp

lemma hemi_cut_congr (H : List (Form V6)) (b : Module.Basis ι6 ℝ V6) (l : List ι6)
    (hl : l.Nodup) (f g : List V6 → Bit)
    (he : ∀ s : List V6, admissible H s → s.length = l.length → f s = g s) :
    hemi (l.map b) (refineAll H l.length f) = hemi (l.map b) (refineAll H l.length g) := by
  have hz := hemi_cut_zero H b l hl (fun t => f t + g t)
    (fun t ht hn => (congrArg (· + g t) (he t ht hn)).trans (two_zero _))
  rw [refine_add, hemi_add] at hz
  exact add_right_cancel (hz.trans (two_zero _).symm)

noncomputable def tag (c : V6 → Label m6) (n : ℕ) (s : List V6) := alternating n (s.map c)

lemma tag_step (H : List (Form V6)) (c : V6 → Label m6) (n : ℕ)
    (hc : ∀ x, x ≠ 0 → c (-x) = flip (c x))
    (hh : ∀ s, admissible H s → coherent (s.map c))
    (s : List V6) (hs : admissible H s) :
    tag c (n+1) s + tag c (n+1) (antipode s) = diff (tag c n) s := by
  have he : (antipode s).map c = (s.map c).map flip := by
    rw [antipode, List.map_map, List.map_map]
    exact List.map_congr_left fun x hx => hc x (hs.1 x hx)
  unfold tag
  rw [he, diff_map]
  exact alternating_flip n (hh _ hs)

omit [AddCommGroup V6] [Module ℝ V6] in
lemma tag_overflow (c : V6 → Label m6) (s : List V6) (hs : coherent (s.map c))
    (hlen : m6 < s.length) : diff (tag c m6) s = 0 := by
  unfold tag
  rw [diff_map]
  apply diff_alternating (alternating_symm _) (fun _ h => alternating_dup _ h)
  intro hd
  have hd' : ((s.map c).map Prod.fst).Nodup := List.Nodup.map_on hs hd
  have he := Finset.card_le_univ ((s.map c).map Prod.fst).toFinset
  rw [List.toFinset_card_of_nodup hd', List.length_map, List.length_map, Fintype.card_fin] at he
  exact (not_lt_of_ge he) hlen

/- The parity of the top cochain on any signed-basis hemisphere is one.
   This is the finite-arrangement version of the antipodal obstruction. -/
lemma odd_degree (H : List (Form V6)) (b : Module.Basis ι6 ℝ V6) (c : V6 → Label m6)
    (hc : ∀ x, x ≠ 0 → c (-x) = flip (c x))
    (hh : ∀ s, admissible H s → coherent (s.map c))
    (l : List ι6) (hl : l.Nodup) (hne : l ≠ []) :
    hemi (l.map b) (refineAll H l.length (diff (tag c (l.length-1)))) = 1 := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons i l ih =>
    rw [List.map_cons, List.length_cons, Nat.add_sub_cancel, refine_diff, hemi_diff]
    split
    next he =>
      have hnil := List.map_eq_nil_iff.mp he
      subst l
      rw [List.length_nil, refine_base]
      simp [tag, alternating]
    next he =>
      have hne' : l ≠ [] := fun hh => he (hh ▸ rfl)
      have hd := (List.nodup_cons.mp hl).2
      rw [← refine_neg, ← hemi_add, ← refine_add]
      refine Eq.trans ?_ (ih hd hne')
      apply hemi_cut_congr H b l hd
      intro s hs _
      cases l with
      | nil => exact (hne' rfl).elim
      | cons j t =>
        simp only [List.length_cons, Nat.add_sub_cancel]
        exact tag_step H c _ hc hh s hs

theorem obstruction (H : List (Form V6)) (b : Module.Basis (Fin (m6 + 1)) ℝ V6)
    (c : V6 → Label m6) (hc : ∀ x, x ≠ 0 → c (-x) = flip (c x))
    (hh : ∀ s, admissible H s → coherent (s.map c)) : False := by
  let l := List.finRange (m6+1)
  have hl : l.length = m6 + 1 := List.length_finRange
  have hd : l.Nodup := List.nodup_finRange _
  have hn : l ≠ [] := fun he => by simp [he] at hl
  have ho := odd_degree H b c hc hh l hd hn
  have hz := hemi_cut_zero H b l hd (diff (tag c (l.length - 1))) (by
    intro s hs hlen
    rw [hl, Nat.add_sub_cancel]
    exact tag_overflow c s (hh s hs) (by omega))
  exact one_ne_zero (ho.symm.trans hz)

open scoped Classical
open Finset

variable {V7 X7 : Type} [AddCommGroup V7] [Module ℝ V7] {m7 : ℕ}

/- A failure of bisection means that one of the two strict signs has a
   majority. Two majorities in the same finite set have a common member. -/
def heavy (f : X7 → Form V7) (s : Finset X7) (p : V7) : Prop :=
  (s.card : ℝ) / 2 < ((s.filter fun x => 0 < f x p).card : ℝ)

lemma overlap {f : X7 → Form V7} {s : Finset X7} {p q : V7} (hp : heavy f s p)
    (hq : heavy f s (-q)) : ∃ x ∈ s, 0 < f x p ∧ f x q < 0 := by
  by_contra hn
  let a := (s.filter fun x => 0 < f x p)
  let b := (s.filter fun x => 0 < f x (-q))
  have hd : Disjoint a b := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    refine hn ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2, ?_⟩
    have hh := (mem_filter.mp hy).2
    rwa [map_neg, neg_pos] at hh
  have hab : a ∪ b ⊆ s :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hlt := Finset.card_le_card hab
  rw [Finset.card_union_of_disjoint hd] at hlt
  have hc : (a.card : ℝ) + (b.card : ℝ) ≤ s.card := by exact_mod_cast hlt
  change (s.card : ℝ) / 2 < (a.card : ℝ) at hp
  change (s.card : ℝ) / 2 < (b.card : ℝ) at hq
  linarith

lemma heavy_not_neg {f : X7 → Form V7} {s : Finset X7} {p : V7} (hp : heavy f s p) :
    ¬ heavy f s (-p) := by
  intro hn
  obtain ⟨_, _, hx, hy⟩ := overlap hp hn
  exact (not_lt_of_ge hx.le) hy

noncomputable def pick [NeZero m7] (P : Fin m7 → Prop) : Fin m7 :=
  if h : ∃ i, P i then h.choose else 0

lemma pick_spec [NeZero m7] {P : Fin m7 → Prop} (h : ∃ i, P i) : P (pick P) := by
  rw [pick, dite_eq_left h]
  exact h.choose_spec

variable [NeZero m7]

noncomputable def badIndex (f : X7 → Form V7) (S : Fin m7 → Finset X7) (p : V7) :=
  pick (fun i => heavy f (S i) p ∨ heavy f (S i) (-p))

lemma badIndex_neg (f : X7 → Form V7) (S : Fin m7 → Finset X7) (p : V7) :
    badIndex f S (-p) = badIndex f S p := by
  unfold badIndex
  congr 1
  funext i
  rw [neg_neg]
  exact propext or_comm

noncomputable def colour (f : X7 → Form V7) (S : Fin m7 → Finset X7) (p : V7) : Label m7 :=
  (badIndex f S p, if heavy f (S (badIndex f S p)) p then true else false)

lemma colour_neg (f : X7 → Form V7) (S : Fin m7 → Finset X7)
    (h : ∀ p, p ≠ 0 → ∃ i, heavy f (S i) p ∨ heavy f (S i) (-p))
    (p : V7) (hp : p ≠ 0) : colour f S (-p) = flip (colour f S p) := by
  have hb : heavy f (S (badIndex f S p)) p ∨ heavy f (S (badIndex f S p)) (-p) :=
    pick_spec (h p hp)
  simp only [colour, flip, badIndex_neg]
  rcases hb with ht | ht
  · simp [ht, heavy_not_neg ht]
  · have hn : ¬heavy f (S (badIndex f S p)) p := fun hh => heavy_not_neg hh ht
    simp [ht, hn]

noncomputable def cuts (f : X7 → Form V7) (S : Fin m7 → Finset X7) : List (Form V7) :=
  (univ.biUnion S).toList.map f

lemma colour_coherent (f : X7 → Form V7) (S : Fin m7 → Finset X7)
    (h : ∀ p, p ≠ 0 → ∃ i, heavy f (S i) p ∨ heavy f (S i) (-p))
    (s : List V7) (hs : admissible (cuts f S) s) : coherent (s.map (colour f S)) := by
  have no_pair (i : Fin m7) (p : V7) (hp : p ∈ s) (q : V7) (hq : q ∈ s)
      (h₁ : heavy f (S i) p) (h₂ : heavy f (S i) (-q)) : False := by
    obtain ⟨x, hx, hy, hz⟩ := overlap h₁ h₂
    have hmem : f x ∈ cuts f S := List.mem_map.mpr ⟨x, mem_toList.mpr
      (mem_biUnion.mpr ⟨i, mem_univ i, hx⟩), rfl⟩
    rcases hs.2 _ hmem with hpos | hneg
    · exact (not_lt_of_ge (hpos q hq)) hz
    · exact (not_lt_of_ge (hneg p hp)) hy
  intro a ha b hb he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
  change badIndex f S p = badIndex f S q at he
  have hbp : heavy f (S (badIndex f S p)) p ∨ heavy f (S (badIndex f S p)) (-p) :=
    pick_spec (h p (hs.1 p hp))
  have hbq : heavy f (S (badIndex f S q)) q ∨ heavy f (S (badIndex f S q)) (-q) :=
    pick_spec (h q (hs.1 q hq))
  rw [he] at hbp
  have eq : heavy f (S (badIndex f S q)) p ↔ heavy f (S (badIndex f S q)) q :=
    ⟨fun h₁ => hbq.resolve_right (no_pair _ p hp q hq h₁),
     fun h₂ => hbp.resolve_right (no_pair _ q hq p hp h₂)⟩
  simp only [colour, he, eq]

omit [NeZero m7] in
theorem halfspace (b : Module.Basis (Fin (m7+1)) ℝ V7) (f : X7 → Form V7)
    (S : Fin m7 → Finset X7) :
    ∃ p : V7, p ≠ 0 ∧ ∀ i,
      (((S i).filter fun x => 0 < f x p).card : ℝ) ≤ ((S i).card : ℝ) / 2 ∧
      (((S i).filter fun x => f x p < 0).card : ℝ) ≤ ((S i).card : ℝ) / 2 := by
  by_cases hm : m7 = 0
  · subst m7
    exact ⟨b 0, b.ne_zero 0, fun i => Fin.elim0 i⟩
  let _ : NeZero m7 := ⟨hm⟩
  by_contra hn
  have hf (p : V7) (hp : p ≠ 0) : ∃ i, heavy f (S i) p ∨ heavy f (S i) (-p) := by
    by_contra h
    refine hn ⟨p, hp, fun i => ⟨le_of_not_gt (fun t => h ⟨i, .inl t⟩), ?_⟩⟩
    apply le_of_not_gt
    intro t
    apply h
    refine ⟨i, .inr ?_⟩
    simpa only [heavy, map_neg, neg_pos] using t
  exact obstruction (cuts f S) b (colour f S) (colour_neg f S hf) (colour_coherent f S hf)

open scoped Classical
open MvPolynomial Finset

/- The space of polynomial functions as formal polynomials of degree at
   most d has dimension (n+d choose n). Count monomials by total degree. -/
lemma dimension_poly (n d : ℕ) :
    Module.finrank ℝ (restrictTotalDegree (Fin (n+1)) ℝ d) = (n+1+d).choose (n+1) := by
  let F := fun k : ℕ => (univ : Finset (Fin (n+1))).finsuppAntidiag k
  let E := (range (d+1)).biUnion F
  have eq : restrictTotalDegree (Fin (n+1)) ℝ d =
      restrictSupport ℝ (↑E : Set (Fin (n+1) →₀ ℕ)) := by
    unfold restrictTotalDegree
    congr 1
    ext v
    simp only [E, F, Set.mem_ofPred_eq, mem_coe, mem_biUnion, mem_range, mem_finsuppAntidiag',
      subset_univ, and_true]
    simp
  have hd : (↑(range (d+1)) : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro v hi hj
    exact hij ((mem_finsuppAntidiag'.mp hi).1.symm.trans (mem_finsuppAntidiag'.mp hj).1)
  rw [eq, Module.finrank_eq_card_basis (basisRestrictSupport ℝ (↑E : Set (Fin (n+1) →₀ ℕ)))]
  change Fintype.card (↥E) = _
  rw [Fintype.card_coe, card_biUnion hd, show n+1+d=d+n+1 by omega]
  refine Eq.trans ?_ (Nat.sum_range_add_choose d n)
  refine sum_congr rfl fun k _ => ?_
  unfold F
  rw [card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin,
    show n+1+k-1=k+n by omega, ← Nat.choose_symm (show k ≤ k+n by omega), Nat.add_sub_cancel_left]

def halves {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (S : Finset (Fin n → ℝ)) : Prop :=
  ((S.filter fun x => 0 < MvPolynomial.eval x p).card : ℝ) ≤ (S.card : ℝ) / 2 ∧
  ((S.filter fun x => MvPolynomial.eval x p < 0).card : ℝ) ≤ (S.card : ℝ) / 2

theorem polynomial_bisection (n d : ℕ)
    (S : Fin (Nat.choose (n+d) n - 1) → Finset (Fin n → ℝ)) :
    ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧ p.totalDegree ≤ d ∧
      ∀ i, halves p (S i) := by
  cases n with
  | zero =>
    refine ⟨1, one_ne_zero, by simp, fun i => ?_⟩
    have hi := i.isLt
    simp at hi
  | succ n =>
    let W8 := restrictTotalDegree (Fin (n+1)) ℝ d
    have hd : 0 < (n+1+d).choose (n+1) := Nat.choose_pos (by omega)
    have hdim : Module.finrank ℝ W8 = (n+1+d).choose (n+1) - 1 + 1 :=
      (dimension_poly n d).trans (by omega)
    let b := Module.finBasisOfFinrankEq ℝ W8 hdim
    let f : (Fin (n+1) → ℝ) → Form W8 := fun x =>
      (aeval x : MvPolynomial (Fin (n+1)) ℝ →ₐ[ℝ] ℝ).toLinearMap.comp W8.subtype
    obtain ⟨p, hp, hs⟩ := halfspace b f S
    exact ⟨p.val, fun he => hp (Subtype.ext he), (mem_restrictTotalDegree _ _ _).mp p.property, hs⟩

open scoped Classical
open MvPolynomial Finset Audit.A9084

/- With degree D = n! times the first power of two strictly above the
   integer part of 2^(j/n), the number of monomials exceeds 2^j. -/
def degreeBudget (n j : ℕ) : ℕ := n.factorial * 2 ^ (j / n + 1)

lemma degreeBudget_room (n j : ℕ) (hn : 1 ≤ n) :
    2^j ≤ (n + degreeBudget n j).choose n - 1 := by
  let D := degreeBudget n j
  have ht : j < (j / n + 1) * n :=
    (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
  have hl : n.factorial * 2^j < n.factorial * (n + D).choose n := by
    calc
      _ < n.factorial * (2 ^ (j / n + 1)) ^ n := by
        rw [← pow_mul]
        exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) ht) n.factorial_pos
      _ ≤ D ^ n := by
        unfold D degreeBudget
        rw [mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
      _ ≤ (D + 1) ^ n := Nat.pow_le_pow_left (by omega) _
      _ ≤ (D + 1).ascFactorial n := Nat.pow_succ_le_ascFactorial _ _
      _ = n.factorial * (n + D).choose n := by
        rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.add_comm D n]
  have hc : 2^j < (n + D).choose n := Nat.lt_of_mul_lt_mul_left hl
  change 2^j ≤ (n + D).choose n - 1
  omega

noncomputable def growth (n j : ℕ) : ℝ := (2 : ℝ) ^ ((j : ℝ) / (n : ℝ))

lemma growth_next (n j : ℕ) : growth n (j + 1) = growth n j * growth n 1 := by
  unfold growth
  rw [Nat.cast_add, add_div, Real.rpow_add (by norm_num)]

lemma degreeBudget_bound (n j : ℕ) :
    (degreeBudget n j : ℝ) ≤ 2 * (n.factorial : ℝ) * growth n j := by
  have ht : (2 : ℝ) ^ (j/n) ≤ growth n j := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) Nat.cast_div_le
  unfold degreeBudget
  rw [Nat.cast_mul, pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ = 2 * (n.factorial : ℝ) * (2 : ℝ)^(j/n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

lemma split_many (n j : ℕ) (hn : 1 ≤ n) (A : Fin (2^j) → Finset (Vec n)) :
    ∃ q : MvPolynomial (Fin n) ℝ, q ≠ 0 ∧ q.totalDegree ≤ degreeBudget n j ∧
      ∀ i, halves q (A i) := by
  let D := degreeBudget n j
  let B : Fin ((n+D).choose n - 1) → Finset (Vec n) :=
    fun i => if h : i.val < 2^j then A ⟨i.val,h⟩ else ∅
  obtain ⟨q, hq, hd, hh⟩ := polynomial_bisection n D B
  refine ⟨q, hq, hd, fun i => ?_⟩
  have hb := hh ⟨i.val, lt_of_lt_of_le i.isLt (degreeBudget_room n j hn)⟩
  simpa [B, i.isLt] using hb

noncomputable def region {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (b : Bool) : Set (Vec n) :=
  if b then {x | 0 < eval x q} else {x | eval x q < 0}

lemma region_open {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (b : Bool) : IsOpen (region q b) := by
  cases b
  · exact isOpen_lt (MvPolynomial.continuous_eval q) continuous_const
  · exact isOpen_lt continuous_const (MvPolynomial.continuous_eval q)

lemma region_disjoint {n : ℕ} (q : MvPolynomial (Fin n) ℝ) {b c : Bool} (hne : b ≠ c) :
    Disjoint (region q b) (region q c) := by
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  cases b <;> cases c <;> simp [region] at hne hx hy <;> exact (lt_asymm hx hy)

lemma region_ne {n : ℕ} {q : MvPolynomial (Fin n) ℝ} {b : Bool} {x : Vec n}
    (hx : x ∈ region q b) : eval x q ≠ 0 := by
  cases b
  · exact ne_of_lt hx
  · exact ne_of_gt hx

lemma region_cover {n : ℕ} {q : MvPolynomial (Fin n) ℝ} {x : Vec n}
    (hx : eval x q ≠ 0) : ∃ b, x ∈ region q b := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

lemma region_half {n : ℕ} {q : MvPolynomial (Fin n) ℝ} {S : Finset (Vec n)}
    (hh : halves q S) (b : Bool) :
    ((S.filter fun x => x ∈ region q b).card : ℝ) ≤ S.card / 2 := by
  cases b
  · simpa [region] using hh.2
  · simpa [region] using hh.1

lemma split_cells {n j : ℕ} {S : Finset (Vec n)} {p q : MvPolynomial (Fin n) ℝ}
    {O : Fin (2^j) → Set (Vec n)} (h : CellDecomposition S j p O)
    (hq : ∀ i, halves q (S.filter fun x => x ∈ O i)) :
    ∃ U, CellDecomposition S (j+1) (p*q) U := by
  let e : Fin (2^(j+1)) ≃ (Fin (2^j) × Bool) := Fintype.equivOfCardEq (by simp [pow_succ])
  let U : Fin (2^(j+1)) → Set (Vec n) := fun i => O (e i).1 ∩ region q (e i).2
  obtain ⟨ho, hd, hc, hs⟩ := h
  refine ⟨U, fun i => (ho _).inter (region_open _ _), ?_, ?_, ?_⟩
  · intro i k hik
    by_cases he : (e i).1 = (e k).1
    · have hb : (e i).2 ≠ (e k).2 := fun h' => hik (e.injective (Prod.ext he h'))
      exact (region_disjoint q hb).mono Set.inter_subset_right Set.inter_subset_right
    · exact (hd _ _ he).mono Set.inter_subset_left Set.inter_subset_left
  · ext x
    have hv : (∃ i, x ∈ O i) ↔ eval x p ≠ 0 := by
      rw [← Set.mem_iUnion, hc]
      rfl
    rw [Set.mem_iUnion]
    change (∃ i, x ∈ O (e i).1 ∩ region q (e i).2) ↔ eval x (p*q) ≠ 0
    rw [map_mul, mul_ne_zero_iff, ← hv]
    constructor
    · rintro ⟨i, h₁, h₂⟩
      exact ⟨⟨_, h₁⟩, region_ne h₂⟩
    · rintro ⟨⟨i, hi⟩, hn⟩
      obtain ⟨b, hb⟩ := region_cover hn
      exact ⟨e.symm (i,b), by simpa only [e.apply_symm_apply] using
        (show x ∈ O i ∩ region q b from ⟨hi, hb⟩)⟩
  · intro i
    refine le_trans ?_ ((region_half (hq (e i).1) (e i).2).trans ?_)
    · apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxS, hxU⟩ := (@Finset.mem_filter (Vec n) (fun z => z ∈ U i)
        (fun z => Classical.propDecidable (z ∈ U i)) S x).mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hxS, hxU.1⟩, hxU.2⟩
    have he' : (2 : ℝ) ^ (-((j+1 : ℕ) : ℤ)) * (S.card : ℝ) =
        ((2 : ℝ) ^ (-(j : ℤ)) * (S.card : ℝ)) / 2 := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num), zpow_neg_one]
      ring
    rw [he']
    exact div_le_div_of_nonneg_right (hs _) (by norm_num)

lemma polynomial_cells {n : ℕ} (hn : 1 ≤ n) (C : ℝ) (hC : 0 < C)
    (hc : C * (growth n 1 - 1) = 2 * (n.factorial : ℝ)) (S : Finset (Vec n)) (j : ℕ) :
    ∃ (p : MvPolynomial (Fin n) ℝ) (O : Fin (2^j) → Set (Vec n)),
      p ≠ 0 ∧ (p.totalDegree : ℝ) ≤ C * growth n j ∧ CellDecomposition S j p O := by
  induction j with
  | zero =>
    refine ⟨1, fun _ => Set.univ, one_ne_zero, by simpa [growth] using hC.le, ?_⟩
    refine ⟨fun _ => isOpen_univ, ?_, ?_, ?_⟩
    · intro i k h
      exact (h (Fin.ext (by have hi := i.isLt; have hk := k.isLt; norm_num at hi hk; omega))).elim
    · ext x
      simp [polyZeroSet]
    · intro i
      simp
  | succ j ih =>
    obtain ⟨p, O, hp, hd, ho⟩ := ih
    obtain ⟨q, hq, he, hh⟩ := split_many n j hn (fun i => S.filter fun x => x ∈ O i)
    obtain ⟨U, hu⟩ := split_cells ho hh
    refine ⟨p*q, U, mul_ne_zero hp hq, ?_, hu⟩
    have hm : ((p*q).totalDegree : ℝ) ≤ (p.totalDegree : ℝ) + (q.totalDegree : ℝ) := by
      exact_mod_cast totalDegree_mul p q
    have hb : (q.totalDegree : ℝ) ≤ (degreeBudget n j : ℝ) := by exact_mod_cast he
    refine (hm.trans (add_le_add hd (hb.trans (degreeBudget_bound n j)))).trans ?_
    rw [growth_next, ← hc]
    exact le_of_eq (by ring)

lemma planar_cells_theorem : Audit.A9084.claim_6 := by
  intro n hn
  have hr : 1 < growth n 1 := by
    unfold growth
    exact Real.one_lt_rpow (by norm_num) (by positivity)
  let C : ℝ := 2 * (n.factorial : ℝ) / (growth n 1-1)
  have hc : 0 < C := div_pos (by positivity) (sub_pos.mpr hr)
  have he : C * (growth n 1-1) = 2 * (n.factorial : ℝ) :=
    div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
  exact ⟨C, hc, fun S j _ => polynomial_cells hn C hc he S j⟩

/- An elementary incidence estimate for graphs of affine functions.
   Both directions count the same incidence relation. Each ordered pair
   of distinct points has at most one line and conversely. -/
open Finset MvPolynomial Audit.A9084
open scoped Classical

abbrev GraphLine := ℝ × ℝ
abbrev Point2 := Vec 2
abbrev PlanePoly := MvPolynomial (Fin 2) ℝ

def liesOn (x : Point2) (g : GraphLine) : Prop := x 1 = g.1 * x 0 + g.2

noncomputable def plot (g : GraphLine) (t : ℝ) : Point2 := ![t, g.1 * t + g.2]

lemma eq_plot {x : Point2} {g : GraphLine} (h : liesOn x g) : x = plot g (x 0) := by
  funext i
  fin_cases i
  · rfl
  · exact h

lemma plot_zero (g : GraphLine) (t : ℝ) : plot g t 0 = t := rfl

lemma plot_one (g : GraphLine) (t : ℝ) : plot g t 1 = g.1 * t + g.2 := rfl

lemma line_two_points {x y : Point2} {g h : GraphLine} (hne : x ≠ y)
    (hx : liesOn x g) (hy : liesOn y g) (hx' : liesOn x h) (hy' : liesOn y h) : g = h := by
  have h0 : x 0 ≠ y 0 := fun he => hne
    ((eq_plot hx).trans ((congrArg (plot g) he).trans (eq_plot hy).symm))
  unfold liesOn at *
  have hm : (g.1-h.1)*(x 0-y 0) = 0 := by
    linear_combination -hx + hy + hx' - hy'
  have hf := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr h0))
  exact Prod.ext hf (by rw [hf] at hx; exact add_left_cancel (hx.symm.trans hx'))

lemma point_two_lines {x y : Point2} {g h : GraphLine} (hne : g ≠ h)
    (hx : liesOn x g) (hy : liesOn y g) (hx' : liesOn x h) (hy' : liesOn y h) : x = y :=
  Classical.byContradiction fun he => hne (line_two_points he hx hy hx' hy')

lemma pair_count {A B : Type} (S : Finset A) (T : Finset B) (N : A → Finset B)
    (hsub : ∀ a ∈ S, N a ⊆ T)
    (hu : ∀ a ∈ S, ∀ b ∈ S, ∀ u ∈ N a, ∀ v ∈ N a, u ≠ v → u ∈ N b → v ∈ N b → a = b) :
    (∑ a ∈ S, (N a).card) ≤ S.card + T.card^2 := by
  let pairs := fun a => (N a).offDiag
  have hd : (↑S : Set A).PairwiseDisjoint pairs := by
    intro a ha b hb hn
    apply Finset.disjoint_left.mpr
    intro p h1 h2
    obtain ⟨hx, hy, he⟩ := mem_offDiag.mp h1
    obtain ⟨hx', hy', _⟩ := mem_offDiag.mp h2
    exact hn (hu a ha b hb _ hx _ hy he hx' hy')
  have hs : S.biUnion pairs ⊆ T ×ˢ T := by
    intro p hp
    obtain ⟨a, ha, hpa⟩ := mem_biUnion.mp hp
    obtain ⟨hx, hy, _⟩ := mem_offDiag.mp hpa
    exact mem_product.mpr ⟨hsub a ha hx, hsub a ha hy⟩
  calc
    _ ≤ ∑ a ∈ S, (1 + (pairs a).card) := by
      apply sum_le_sum
      intro a _
      unfold pairs
      rw [offDiag_card]
      cases hval : (N a).card with
      | zero => simp
      | succ k =>
        rw [show (k+1)*(k+1)= k*(k+1)+(k+1) by ring, Nat.add_sub_cancel]
        nlinarith
    _ = S.card + (S.biUnion pairs).card := by rw [card_biUnion hd, sum_add_distrib]; simp
    _ ≤ S.card + T.card^2 := Nat.add_le_add_left (by
      simpa only [card_product, sq] using Finset.card_le_card hs) _

noncomputable def onPoints (P : Finset Point2) (g : GraphLine) :=
  P.filter fun x => liesOn x g

noncomputable def onLines (G : Finset GraphLine) (x : Point2) :=
  G.filter fun g => liesOn x g

noncomputable def incid (P : Finset Point2) (G : Finset GraphLine) : ℕ :=
  ∑ x ∈ P, (onLines G x).card

lemma incid_rows (P : Finset Point2) (G : Finset GraphLine) :
    incid P G = ∑ g ∈ G, (onPoints P g).card :=
  Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow liesOn

lemma incid_lines (P : Finset Point2) (G : Finset GraphLine) :
    incid P G ≤ G.card + P.card^2 := by
  rw [incid_rows]
  apply pair_count G P (onPoints P) (fun _ _ => filter_subset _ _)
  intro g _ h _ x hx y hy hne hx' hy'
  exact line_two_points hne (mem_filter.mp hx).2 (mem_filter.mp hy).2
    (mem_filter.mp hx').2 (mem_filter.mp hy').2

lemma incid_points (P : Finset Point2) (G : Finset GraphLine) :
    incid P G ≤ P.card + G.card^2 := by
  apply pair_count P G (onLines G) (fun _ _ => filter_subset _ _)
  intro x _ y _ g hx h hx' hne hy hy'
  exact point_two_lines hne (mem_filter.mp hx).2 (mem_filter.mp hy).2
    (mem_filter.mp hx').2 (mem_filter.mp hy').2

lemma rich_incid (P : Finset Point2) (G : Finset GraphLine) {k : ℕ}
    (hk : ∀ x ∈ P, k ≤ (onLines G x).card) : P.card * k ≤ incid P G := by
  calc
    _ = ∑ _x ∈ P, k := by simp
    _ ≤ _ := sum_le_sum hk

lemma rich_pairs (P : Finset Point2) (G : Finset GraphLine) {k : ℕ} (hk : 2 ≤ k)
    (h : ∀ x ∈ P, k ≤ (onLines G x).card) : P.card ≤ G.card^2 := by
  have hi := Nat.mul_le_mul_left P.card hk
  have hu := (rich_incid P G h).trans (incid_points P G)
  omega

/- Restrict a plane polynomial to a parametrized graph or a vertical line.
   Counting roots in a generic vertical slice also controls the number of
   graphs contained in the surface. -/
abbrev RPoly := Polynomial ℝ

lemma pull_degree (p : PlanePoly) (f : Fin 2 → RPoly)
    (hf : ∀ i, (f i).natDegree ≤ 1) :
    (p.eval₂ Polynomial.C f).natDegree ≤ p.totalDegree := by
  rw [MvPolynomial.eval₂_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a ha
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply (Polynomial.natDegree_prod_le _ _).trans
  refine le_trans ?_ (MvPolynomial.le_totalDegree ha)
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun i _ => ?_
  exact Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (hf i)).trans (by simp))

lemma pull_eval (p : PlanePoly) (f : Fin 2 → RPoly) (t : ℝ) :
    Polynomial.eval t (p.eval₂ Polynomial.C f) = eval (fun i => Polynomial.eval t (f i)) p := by
  simp only [MvPolynomial.eval₂_eq, MvPolynomial.eval_eq, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_pow]

noncomputable def graphPull (p : PlanePoly) (g : GraphLine) : RPoly :=
  p.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C g.1 * Polynomial.X + Polynomial.C g.2]

noncomputable def verticalPull (p : PlanePoly) (x : ℝ) : RPoly :=
  p.eval₂ Polynomial.C ![Polynomial.C x, Polynomial.X]

lemma graph_degree (p : PlanePoly) (g : GraphLine) :
    (graphPull p g).natDegree ≤ p.totalDegree := by
  apply pull_degree
  intro i
  fin_cases i
  · exact Polynomial.natDegree_X.le
  · apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X.le
    · simp

lemma vertical_degree (p : PlanePoly) (x : ℝ) :
    (verticalPull p x).natDegree ≤ p.totalDegree := by
  apply pull_degree
  intro i
  fin_cases i <;> simp

lemma graph_eval (p : PlanePoly) (g : GraphLine) (t : ℝ) :
    (graphPull p g).eval t = eval (plot g t) p := by
  rw [graphPull, pull_eval]
  congr 2
  funext i
  fin_cases i <;> simp [plot]

lemma vertical_eval (p : PlanePoly) (x y : ℝ) :
    (verticalPull p x).eval y = eval ![x,y] p := by
  rw [verticalPull, pull_eval]
  congr 2
  funext i
  fin_cases i <;> simp

noncomputable def realZeros (r : RPoly) := r.roots.toFinset

lemma zeros_card (r : RPoly) : (realZeros r).card ≤ r.natDegree :=
  (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)

lemma zeros_iff {r : RPoly} (h : r ≠ 0) (t : ℝ) :
    t ∈ realZeros r ↔ r.eval t = 0 :=
  Multiset.mem_toFinset.trans (Polynomial.mem_roots h)

lemma vertical_sample (p : PlanePoly) (hp : p ≠ 0) (G : Finset GraphLine) :
    ∃ t : ℝ, verticalPull p t ≠ 0 ∧ Set.InjOn
      (fun g : GraphLine => g.1*t+g.2) ↑G := by
  obtain ⟨u, hu⟩ : ∃ u : Point2, eval u p ≠ 0 := by
    by_contra he
    apply hp
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    exact Classical.byContradiction fun hn => he ⟨x, hn⟩
  let g : GraphLine := (0, u 1)
  have he : plot g (u 0) = u := (eq_plot (x := u) (g := g) (by simp [liesOn, g])).symm
  have hn : graphPull p g ≠ 0 := by
    intro h
    apply hu
    have hx := graph_eval p g (u 0)
    simpa [h, he] using hx.symm
  let bad := (G ×ˢ G).image fun z => (z.2.2-z.1.2)/(z.1.1-z.2.1)
  obtain ⟨t, ht⟩ := (realZeros (graphPull p g) ∪ bad).exists_notMem
  refine ⟨t, ?_, ?_⟩
  · intro h
    apply ht
    apply mem_union_left
    rw [zeros_iff hn, graph_eval]
    have e : plot g t = ![t, u 1] := by
      funext i
      fin_cases i <;> simp [plot, g]
    rw [e, ← vertical_eval, h, Polynomial.eval_zero]
  · intro a ha b hb heq
    change a.1*t+a.2 = b.1*t+b.2 at heq
    by_cases h : a.1 = b.1
    · rw [h] at heq
      exact Prod.ext h (add_left_cancel heq)
    · exfalso
      apply ht
      apply mem_union_right
      refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, ?_⟩
      apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
      linear_combination -heq

lemma contained_count (p : PlanePoly) (hp : p ≠ 0) (B : Finset GraphLine)
    (hb : ∀ g ∈ B, graphPull p g = 0) : B.card ≤ p.totalDegree := by
  obtain ⟨t, ht, hi⟩ := vertical_sample p hp B
  refine le_trans ?_ ((zeros_card _).trans (vertical_degree p t))
  apply card_le_card_of_injOn (fun g : GraphLine => g.1*t+g.2) _ hi
  intro g hg
  change g.1*t+g.2 ∈ realZeros (verticalPull p t)
  rw [zeros_iff ht, vertical_eval]
  exact (graph_eval p g t).symm.trans (by rw [hb g hg, Polynomial.eval_zero])

lemma graph_few_zeros (p : PlanePoly) (g : GraphLine) (hg : graphPull p g ≠ 0)
    (Z : Finset Point2) (hz : ∀ x ∈ Z, eval x p = 0) :
    (onPoints Z g).card ≤ p.totalDegree := by
  refine le_trans ?_ ((zeros_card _).trans (graph_degree p g))
  apply card_le_card_of_injOn (fun x : Point2 => x 0)
  · intro x hx
    obtain ⟨hi, hs⟩ := mem_filter.mp hx
    change x 0 ∈ realZeros (graphPull p g)
    rw [zeros_iff hg, graph_eval, ← eq_plot hs]
    exact hz x hi
  · intro x hx y hy he
    exact (eq_plot (mem_filter.mp hx).2).trans ((congrArg (plot g) he).trans
      (eq_plot (mem_filter.mp hy).2).symm)

lemma wall_incid (p : PlanePoly) (hp : p ≠ 0)
    (Z : Finset Point2) (hz : ∀ x ∈ Z, eval x p = 0) (G : Finset GraphLine) :
    incid Z G ≤ Z.card + p.totalDegree^2 + G.card*p.totalDegree := by
  let B := G.filter fun g => graphPull p g = 0
  let A := G.filter fun g => ¬graphPull p g = 0
  have hb : B.card ≤ p.totalDegree := contained_count p hp B fun _ h => (mem_filter.mp h).2
  have hs : incid Z G = incid Z B + incid Z A := by
    rw [incid_rows, incid_rows, incid_rows]
    exact (sum_filter_add_sum_filter_not G (fun g => graphPull p g = 0)
      (fun g => (onPoints Z g).card)).symm
  rw [hs]
  apply Nat.add_le_add ((incid_points Z B).trans (Nat.add_le_add_left (Nat.pow_le_pow_left hb _) _))
  rw [incid_rows]
  calc
    _ ≤ ∑ _g ∈ A, p.totalDegree :=
      sum_le_sum fun g hg => graph_few_zeros p g (mem_filter.mp hg).2 Z hz
    _ = A.card * p.totalDegree := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card (filter_subset _ _))

/- Between visits to two different open cells the polynomial on the
   graph has a real root. Ranking a visit by the number of earlier roots
   gives at most degree plus one visited cells. -/
lemma continuous_plot (g : GraphLine) : Continuous (plot g) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_id
  · exact (continuous_const.mul continuous_id).add continuous_const

lemma cell_gap {I : Type} (O : I → Set Point2) (ho : ∀ i, IsOpen (O i))
    (hd : ∀ i j, i ≠ j → Disjoint (O i) (O j)) (f : ℝ → Point2) (hf : Continuous f)
    {i j : I} (hne : i ≠ j) {a b : ℝ} (hab : a ≤ b)
    (ha : f a ∈ O i) (hb : f b ∈ O j) :
    ∃ r ∈ Set.Icc a b, f r ∉ ⋃ u, O u := by
  by_contra hn
  let U := ⋃ u, ⋃ _ : u ≠ i, O u
  have hu : IsOpen U := isOpen_iUnion fun u => isOpen_iUnion fun _ => ho u
  have hx : Disjoint (O i) U := by
    apply Set.disjoint_left.mpr
    intro x hi h
    obtain ⟨u, hui, hxu⟩ := Set.mem_iUnion₂.mp h
    exact Set.disjoint_left.mp (hd i u hui.symm) hi hxu
  have hs : f '' Set.Icc a b ⊆ O i ∪ U := by
    rintro _ ⟨r, hr, rfl⟩
    have hh : f r ∈ ⋃ u, O u := Classical.byContradiction fun ht => hn ⟨r, hr, ht⟩
    obtain ⟨u, hu'⟩ := Set.mem_iUnion.mp hh
    by_cases he : u = i
    · exact .inl (he ▸ hu')
    · exact .inr (Set.mem_iUnion₂.mpr ⟨u, he, hu'⟩)
  have hc : IsPreconnected (f '' Set.Icc a b) := isPreconnected_Icc.image f hf.continuousOn
  have he := hc.subset_left_of_subset_union (ho i) hu hx hs
    ⟨f a, Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr hab), ha⟩
  exact Set.disjoint_left.mp (hd i j hne)
    (he (Set.mem_image_of_mem _ (Set.right_mem_Icc.mpr hab))) hb

noncomputable def earlierRoots (r : RPoly) (a : ℝ) :=
  (realZeros r).filter fun x => x < a

lemma earlier_strict {I : Type} (O : I → Set Point2) (ho : ∀ i, IsOpen (O i))
    (hd : ∀ i j, i ≠ j → Disjoint (O i) (O j)) {p : PlanePoly}
    (hc : (⋃ i, O i) = (polyZeroSet p)ᶜ) (g : GraphLine)
    {i j : I} (hne : i ≠ j) {a b : ℝ} (hab : a ≤ b)
    (ha : plot g a ∈ O i) (hb : plot g b ∈ O j) :
    (earlierRoots (graphPull p g) a).card < (earlierRoots (graphPull p g) b).card := by
  obtain ⟨r, ⟨har, hrb⟩, hr⟩ := cell_gap O ho hd _ (continuous_plot g) hne hab ha hb
  have hbt : plot g b ∈ ⋃ u, O u := Set.mem_iUnion.mpr ⟨j,hb⟩
  have hlt : r < b := hrb.lt_of_ne (fun h => hr (h ▸ hbt))
  rw [hc] at hbt hr
  change eval (plot g b) p ≠ 0 at hbt
  have hz : eval (plot g r) p = 0 := not_not.mp hr
  have hg : graphPull p g ≠ 0 := fun he => hbt (by
    rw [← graph_eval, he, Polynomial.eval_zero])
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h1, lt_of_lt_of_le h2 hab⟩
  · intro rev
    have hi : r ∈ earlierRoots (graphPull p g) b :=
      mem_filter.mpr ⟨(zeros_iff hg _).mpr ((graph_eval p g r).trans hz), hlt⟩
    exact (not_lt_of_ge har) (mem_filter.mp (rev hi)).2

def crosses (U : Set Point2) (g : GraphLine) : Prop := ∃ t : ℝ, plot g t ∈ U

lemma visits_bound {I : Type} [Fintype I] (O : I → Set Point2) (ho : ∀ i, IsOpen (O i))
    (hd : ∀ i j, i ≠ j → Disjoint (O i) (O j)) {p : PlanePoly}
    (hc : (⋃ i, O i) = (polyZeroSet p)ᶜ) (g : GraphLine) :
    (univ.filter (fun i => crosses (O i) g)).card ≤ p.totalDegree+1 := by
  let S := univ.filter (fun i => crosses (O i) g)
  have ht (i : I) (hi : i ∈ S) : ∃ t : ℝ, plot g t ∈ O i := (mem_filter.mp hi).2
  choose! t ht using ht
  let pos := fun i => (earlierRoots (graphPull p g) (t i)).card
  change S.card ≤ _
  calc
    _ ≤ (range (p.totalDegree+1)).card := by
      apply Finset.card_le_card_of_injOn pos
      · intro i _
        exact mem_range.mpr (Nat.lt_succ_of_le
          ((Finset.card_le_card (filter_subset _ _)).trans
            ((zeros_card _).trans (graph_degree p g))))
      · intro i hi j hj he
        by_contra hn
        rcases le_total (t i) (t j) with h | h
        · exact (earlier_strict O ho hd hc g hn h (ht i hi) (ht j hj)).ne he
        · exact (earlier_strict O ho hd hc g (Ne.symm hn) h (ht j hj) (ht i hi)).ne he.symm
    _ = _ := card_range _

lemma total_visits {I : Type} [Fintype I] (O : I → Set Point2)
    (ho : ∀ i, IsOpen (O i)) (hd : ∀ i j, i ≠ j → Disjoint (O i) (O j))
    {p : PlanePoly} (hc : (⋃ i, O i) = (polyZeroSet p)ᶜ) (G : Finset GraphLine) :
    (∑ i, (G.filter (crosses (O i))).card) ≤ G.card * (p.totalDegree+1) := by
  calc
    _ = ∑ g ∈ G, (univ.filter (fun i => crosses (O i) g)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun i g => crosses (O i) g)
    _ ≤ ∑ _g ∈ G, (p.totalDegree + 1) := sum_le_sum fun g _ => visits_bound O ho hd hc g
    _ = _ := by simp

lemma incid_cell (P : Finset Point2) (G : Finset GraphLine) (U : Set Point2)
    (hu : ∀ x ∈ P, x ∈ U) :
    incid P G ≤ (G.filter (crosses U)).card + P.card ^ 2 := by
  refine le_trans ?_ (incid_lines P (G.filter (crosses U)))
  unfold incid
  apply sum_le_sum
  intro x hx
  apply card_le_card
  intro g hg
  obtain ⟨hi, h⟩ := mem_filter.mp hg
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi, x 0, (eq_plot h) ▸ hu x hx⟩, h⟩

/- Aggregate the open-cell bounds and count all incidences on the zero
   locus separately. A line outside the surface has at most d zeros.
   On the at most d contained lines the dual pair bound is enough. -/
lemma sum_cell_sq (t : ℕ) (ht : 0 < t) (P : Finset Point2) (A : Fin t → Finset Point2)
    (hs : ∀ i, ((A i).card : ℝ) ≤ P.card / (t : ℝ)) :
    ((∑ i, (A i).card ^ 2 : ℕ) : ℝ) ≤ (P.card : ℝ)^2 / (t : ℝ) := by
  push_cast
  calc
    _ ≤ ∑ _i : Fin t, ((P.card : ℝ)/t)^2 :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hs i) _
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h : (0:ℝ) < t := by exact_mod_cast ht
      field_simp

lemma incidence_cells (P : Finset Point2) (G : Finset GraphLine)
    (p : PlanePoly) (hp : p ≠ 0) (j : ℕ) (O : Fin (2^j) → Set Point2)
    (h : CellDecomposition P j p O) :
    (incid P G : ℝ) ≤ P.card + (p.totalDegree : ℝ)^2 +
      G.card * (2 * (p.totalDegree : ℝ) + 1) + (P.card : ℝ)^2 / (2:ℝ)^j := by
  obtain ⟨ho, hd, hc, hs⟩ := h
  let A := fun i => P.filter fun x => x ∈ O i
  let Z := P.filter fun x => eval x p = 0
  have hdis : (↑(univ : Finset (Fin (2^j))) : Set (Fin (2^j))).PairwiseDisjoint A := by
    intro i _ k _ hne
    apply Finset.disjoint_left.mpr
    intro x hi hk
    exact Set.disjoint_left.mp (hd i k hne) (mem_filter.mp hi).2 (mem_filter.mp hk).2
  have hu : univ.biUnion A = P.filter (fun x => ¬eval x p = 0) := by
    ext x
    have he : (∃ i, x ∈ O i) ↔ eval x p ≠ 0 := by
      rw [← Set.mem_iUnion, hc]
      rfl
    simp only [mem_biUnion, mem_univ, true_and, A, mem_filter]
    rw [exists_and_left, he]
  have he : incid P G = incid Z G + ∑ i, incid (A i) G := by
    unfold incid
    rw [← Finset.sum_biUnion hdis, hu]
    exact (sum_filter_add_sum_filter_not P (fun x => eval x p = 0)
      (fun x => (onLines G x).card)).symm
  have hz : incid Z G ≤ P.card + p.totalDegree^2 + G.card * p.totalDegree :=
    (wall_incid p hp Z (fun _ hx => (mem_filter.mp hx).2) G).trans
      (Nat.add_le_add_right (Nat.add_le_add_right (card_le_card (filter_subset _ _)) _) _)
  have hi : (∑ i, incid (A i) G) ≤ G.card * (p.totalDegree+1) + ∑ i, (A i).card^2 := by
    calc
      _ ≤ ∑ i, ((G.filter (crosses (O i))).card + (A i).card^2) :=
        sum_le_sum fun i _ => incid_cell (A i) G (O i) fun _ hx => (mem_filter.mp hx).2
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact Nat.add_le_add_right (total_visits O ho hd hc G) _
  have hupp := he.le.trans (Nat.add_le_add hz hi)
  have hs' : ∀ i, ((A i).card : ℝ) ≤ P.card / ((2^j : ℕ) : ℝ) := by
    intro i
    simpa only [A, zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul] using hs i
  have hsq := sum_cell_sq (2^j) (by positivity) P A hs'
  rw [Nat.cast_pow, Nat.cast_ofNat] at hsq
  have hh := Nat.cast_le (α := ℝ) |>.mpr hupp
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hh
  linarith

lemma graph_partition : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (P : Finset Point2) (G : Finset GraphLine) (j : ℕ), 1 ≤ j →
      (incid P G : ℝ) ≤ P.card + C^2 * (2:ℝ)^j +
        G.card * (2*C*Real.sqrt ((2:ℝ)^j) + 1) + (P.card : ℝ)^2 / (2:ℝ)^j := by
  obtain ⟨C, _, hc⟩ := planar_cells_theorem 2 (by decide)
  refine ⟨max 1 C, le_max_left _ _, fun P G j hj => ?_⟩
  obtain ⟨p, O, hp, hd, ho⟩ := hc P j hj
  have he : (2:ℝ)^((j:ℝ)/(2:ℝ)) = Real.sqrt ((2:ℝ)^j) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  rw [Nat.cast_ofNat, he] at hd
  have hdeg : (p.totalDegree : ℝ) ≤ max 1 C * Real.sqrt ((2:ℝ)^j) :=
    hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  have hsq : (p.totalDegree : ℝ)^2 ≤ (max 1 C)^2 * (2:ℝ)^j := by
    simpa only [mul_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2^j by positivity)] using
      pow_le_pow_left₀ (Nat.cast_nonneg _) hdeg 2
  refine (incidence_cells P G p hp j O ho).trans ?_
  have hm := mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg (α:=ℝ) G.card)
  linarith

/- Optimize the dyadic partition size. When k is small use the
   line-pair bound. When s is small use the point-pair bound. In the
   remaining range, take t between 4s/k and 8s/k. -/
lemma dense_estimate (C s L k t : ℝ) (hc : 1 ≤ C) (hs : 0 < s) (hL : 0 ≤ L)
    (hk : 8*C + 4 ≤ k) (ht : 1 ≤ t) (hlo : 4*s ≤ t*k) (hhi : t*k ≤ 8*s)
    (h : s*k ≤ s + C^2*t + L*(2*C*Real.sqrt t + 1) + s^2/t) :
    s ≤ (128*(2*C+1)^2)*(L^2/k^3) := by
  have hk' : 0 < k := by linarith
  have ht' : 0 < t := by linarith
  have hs1 : s ≤ s*k/4 := by nlinarith
  have hs2 : s^2/t ≤ s*k/4 := by
    rw [div_le_iff₀ ht']
    nlinarith [mul_le_mul_of_nonneg_left hlo hs.le]
  have hc2 : 32*C^2 ≤ k^2 := by
    nlinarith [mul_nonneg (show 0 ≤ k-8*C by linarith) (show 0 ≤ k+8*C by linarith)]
  have hs3 : C^2*t ≤ s*k/4 := by
    apply le_of_mul_le_mul_right _ hk'
    nlinarith only [mul_le_mul_of_nonneg_left hc2 hs.le,
      mul_le_mul_of_nonneg_left hhi (sq_nonneg C)]
  have hrt : 1 ≤ Real.sqrt t := by
    simpa using Real.sqrt_le_sqrt ht
  have hmain : s*k ≤ 4*L*(2*C+1)*Real.sqrt t := by
    nlinarith only [h, hs1, hs2, hs3, mul_le_mul_of_nonneg_left hrt hL]
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hk' 3)]
  apply le_of_mul_le_mul_left _ hs
  calc
    _ = (s*k)^2*k := by ring
    _ ≤ (4*L*(2*C+1)*Real.sqrt t)^2*k :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hs.le hk'.le) hmain 2) hk'.le
    _ = 16*(2*C+1)^2*L^2*(t*k) := by
      rw [mul_pow, Real.sq_sqrt ht'.le]
      ring
    _ ≤ 16*(2*C+1)^2*L^2*(8*s) := mul_le_mul_of_nonneg_left hhi (by positivity)
    _ = _ := by ring

lemma graph_ST : ∃ K : ℝ, 0 < K ∧
    ∀ (P : Finset Point2) (G : Finset GraphLine) (k : ℕ), 2 ≤ k →
      (∀ x ∈ P, k ≤ (onLines G x).card) →
      (P.card : ℝ) ≤ K * ((G.card : ℝ)^2 / (k:ℝ)^3 + (G.card : ℝ) / k) := by
  obtain ⟨C, hc, hcell⟩ := graph_partition
  let K := (8*C+4)^3 + 128*(2*C+1)^2 + 2
  have hc' : 0 < C := by linarith
  have hkA : (8*C+4)^3 ≤ K := by unfold K; linarith [sq_nonneg (2*C+1)]
  have hkB : 128*(2*C+1)^2 ≤ K := by
    unfold K
    linarith [show 0 < (8*C+4)^3 by positivity]
  have hkC : 2 ≤ K := by
    unfold K
    linarith [show 0 < (8*C+4)^3 by positivity, sq_nonneg (2*C+1)]
  have hK : 0 < K := by linarith
  refine ⟨K, hK, ?_⟩
  intro P G k h2 hr
  let s : ℝ := P.card
  let L : ℝ := G.card
  let r : ℝ := k
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hr2 : 2 ≤ r := by unfold r; exact_mod_cast h2
  have hr' : 0 < r := by linarith
  have hi : s*r ≤ (incid P G : ℝ) := by unfold s r; exact_mod_cast rich_incid P G hr
  have hp : s ≤ L^2 := by unfold s L; exact_mod_cast rich_pairs P G h2 hr
  have hp' : (incid P G : ℝ) ≤ L + s^2 := by unfold s L; exact_mod_cast incid_lines P G
  have hnon : 0 ≤ L^2/r^3 := by positivity
  have hnon' : 0 ≤ L/r := by positivity
  have hfirst : K * (L^2/r^3) ≤ K * (L^2/r^3 + L/r) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnon') hK.le
  change s ≤ K * (L^2/r^3 + L/r)
  by_cases hsm : r ≤ 8*C+4
  · apply le_trans _ hfirst
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos hr' 3)]
    have hb : r^3 ≤ K := (pow_le_pow_left₀ hr'.le hsm 3).trans hkA
    exact (mul_le_mul hp hb (by positivity) (by positivity)).trans_eq (mul_comm _ _)
  by_cases hsmall : 4*s ≤ r
  · have hbound : s ≤ 2*(L/r) := by
      rw [← mul_div_assoc, le_div_iff₀ hr']
      nlinarith [mul_le_mul_of_nonneg_left hsmall hs]
    exact hbound.trans ((mul_le_mul_of_nonneg_right hkC hnon').trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hnon) hK.le))
  have hs' : 0 < s := by linarith
  have hh : 1 ≤ 4*s/r := by rw [le_div_iff₀ hr']; linarith
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near hh (by norm_num : (1:ℝ)<2)
  let t := (2:ℝ)^(j+1)
  have hlo : 4*s ≤ t*r := (div_le_iff₀ hr').mp hj'.le
  have hhi : t*r ≤ 8*s := by
    unfold t
    rw [pow_succ]
    linarith [(le_div_iff₀ hr').mp hj]
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hh' := dense_estimate C s L r t hc hs' hL (by linarith) ht hlo hhi
    (hi.trans (hcell P G (j+1) (by omega)))
  exact hh'.trans ((mul_le_mul_of_nonneg_right hkB hnon).trans hfirst)

/- Choose a first linear coordinate nonconstant on every line.
   Normalize each line to x = b + f(x) • w. A second coordinate separating
   a finite set of points, b's and w's makes all projected lines distinct. -/
lemma affine_frame {n : ℕ} (L : GeoLine n) :
    ∃ u v : Vec n, v ≠ 0 ∧ ∀ x : Vec n, x ∈ L.val ↔ ∃ t : ℝ, x = u + t • v := by
  have ne : L.val ≠ ⊥ := by
    intro h
    have z := L.property
    rw [h, AffineSubspace.direction_bot] at z
    simp at z
  obtain ⟨u, hu⟩ := (L.val.nonempty_iff_ne_bot).mpr ne
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℝ L.val.direction by rw [L.property]; decide)
  have nz : v.val ≠ 0 := fun e => hv (Subtype.ext e)
  refine ⟨u, v.val, nz, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · let z : L.val.direction := ⟨x-u, AffineSubspace.vsub_mem_direction hx hu⟩
    have h : z ∈ Submodule.span ℝ ({v} : Set L.val.direction) := by
      rw [(finrank_eq_one_iff_of_ne_zero v hv).mp L.property]
      trivial
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h
    have e : t • v.val = x-u := congrArg Subtype.val ht
    exact ⟨t, by rw [e, add_sub_cancel]⟩
  · rintro ⟨t, rfl⟩
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction (L.val.direction.smul_mem t v.property) hu

lemma separate_finite {n : ℕ} (S : Finset (Vec n)) :
    ∃ f : Form (Vec n), Set.InjOn f ↑S := by
  let d : ↥S.offDiag → Vec n := fun z => z.val.1 - z.val.2
  have hd (z : ↥S.offDiag) : d z ≠ 0 := sub_ne_zero.mpr (mem_offDiag.mp z.property).2.2
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) d hd
  refine ⟨f, fun x hx y hy he => ?_⟩
  by_contra hn
  exact hf ⟨(x,y), mem_offDiag.mpr ⟨hx,hy,hn⟩⟩ (by
    change f (x-y) = 0
    rw [map_sub, he, sub_self])

lemma common_coordinate {n : ℕ} (L : Finset (GeoLine n)) :
    ∃ (f : Form (Vec n)) (b w : GeoLine n → Vec n),
      ∀ l ∈ L, ∀ x, x ∈ l.val ↔ x = b l + (f x) • w l := by
  choose u v hv hl using fun l : GeoLine n => affine_frame l
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun l : ↥L => v l.val) (fun l => hv _)
  let b := fun l => u l - (f (u l)/f (v l)) • v l
  let w := fun l => (f (v l))⁻¹ • v l
  refine ⟨f,b,w,?_⟩
  intro l hmem x
  have hn : f (v l) ≠ 0 := hf ⟨l,hmem⟩
  rw [hl l]
  constructor
  · rintro ⟨t, rfl⟩
    unfold b w
    rw [map_add, map_smul, smul_eq_mul, smul_smul,
      show (f (u l) + t * f (v l)) * (f (v l))⁻¹ = f (u l) / f (v l) + t by field_simp,
      add_smul]
    abel
  · intro he
    refine ⟨f x * (f (v l))⁻¹ - f (u l) / f (v l), he.trans ?_⟩
    unfold b w
    rw [smul_smul, sub_smul]
    abel

lemma project_rich {n : ℕ} (L : Finset (GeoLine n)) (S : Finset (Vec n)) (k : ℕ)
    (hk : ∀ x ∈ S, k ≤ linesThrough L x) :
    ∃ (P : Finset Point2) (G : Finset GraphLine), P.card = S.card ∧ G.card = L.card ∧
      ∀ x ∈ P, k ≤ (onLines G x).card := by
  obtain ⟨f, b, w, hl⟩ := common_coordinate L
  let T := S ∪ (L.image b ∪ L.image w)
  obtain ⟨g, hg⟩ := separate_finite T
  let F := fun x : Vec n => (![f x, g x] : Point2)
  let H := fun l => (g (w l), g (b l))
  have fi : Set.InjOn F ↑S := by
    intro x hx y hy he
    exact hg (mem_union_left _ hx) (mem_union_left _ hy) (congrFun he 1)
  have hi : Set.InjOn H ↑L := by
    intro l ha r hb he
    have hw : w l = w r := hg (mem_union_right _ (mem_union_right _ (mem_image_of_mem w ha)))
      (mem_union_right _ (mem_union_right _ (mem_image_of_mem w hb))) (congrArg Prod.fst he)
    have hbb : b l = b r := hg (mem_union_right _ (mem_union_left _ (mem_image_of_mem b ha)))
      (mem_union_right _ (mem_union_left _ (mem_image_of_mem b hb))) (congrArg Prod.snd he)
    apply Subtype.ext
    apply SetLike.ext
    intro x
    rw [hl l ha, hl r hb, hw, hbb]
  refine ⟨S.image F, L.image H, card_image_of_injOn fi, card_image_of_injOn hi, ?_⟩
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  apply (hk x hx).trans
  unfold linesThrough
  apply card_le_card_of_injOn H
  · intro l hm
    obtain ⟨ha,hb⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨mem_image_of_mem H ha, ?_⟩
    change g x = g (w l) * f x + g (b l)
    have he := congrArg g ((hl _ ha _).mp hb)
    rw [map_add, map_smul, smul_eq_mul, add_comm, mul_comm] at he
    exact he
  · exact fun _ ha _ hb he => hi (mem_filter.mp ha).1 (mem_filter.mp hb).1 he

lemma rich_finite {n : ℕ} (L : Finset (GeoLine n)) (k : ℕ) (hk : 2 ≤ k) :
    (richPointSet L k).Finite := by
  by_contra hi
  have hh : (richPointSet L k).Infinite := hi
  obtain ⟨S, hs, hf, he⟩ := hh.exists_subset_ncard_eq (L.card^2 + 1)
  obtain ⟨P, G, hp, hg, hr⟩ := project_rich L hf.toFinset k
    (fun _ hx => hs (hf.mem_toFinset.mp hx))
  have h := rich_pairs P G hk hr
  rw [hp, hg, ← Set.ncard_eq_toFinset_card _ hf, he] at h
  omega

lemma all_dimensions_ST : Audit.A9084.claim_7 := by
  obtain ⟨C, hc, hg⟩ := graph_ST
  refine ⟨C, hc, ?_⟩
  intro n L k hk
  have hf := rich_finite L k hk
  obtain ⟨P, G, hp, hl, hr⟩ := project_rich L hf.toFinset k
    (fun _ hx => hf.mem_toFinset.mp hx)
  have h := hg P G k hk hr
  rw [hp, hl, ← Set.ncard_eq_toFinset_card _ hf] at h
  exact h

theorem prove_claim_3 : Audit.A9084.claim_3 := by
  -- [REPAIR] At L172-173 the frozen lower bound k ≥ 2 excludes the order-one case.
  -- [REPAIR] A single line already supplies infinitely many points when k = 1.
  obtain ⟨C, hc, h⟩ := all_dimensions_ST
  exact ⟨C, hc, h 2⟩

theorem prove_claim_7 : Audit.A9084.claim_7 := by
  -- [REPAIR] At L963-966 the same k ≥ 2 condition is required for finite counts.
  -- [REPAIR] The proof verifies actual finiteness before using the natural cardinality.
  exact all_dimensions_ST

end Sub.S11331
