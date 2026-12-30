import Mathlib
import Audit.A9084

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11328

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

theorem prove_claim_6 : Audit.A9084.claim_6 := by
  -- [REPAIR] The exponent J/n in L843 requires positive dimension. The frozen statement is unchanged.
  -- [REPAIR] The product of the nonzero partition factors in L921 is nonzero. This rules out the zero polynomial with empty complement.
  intro n hn
  have hr : 1 < growth n 1 := by
    unfold growth
    exact Real.one_lt_rpow (by norm_num) (by positivity)
  let C : ℝ := 2 * (n.factorial : ℝ) / (growth n 1-1)
  have hc : 0 < C := div_pos (by positivity) (sub_pos.mpr hr)
  have he : C * (growth n 1-1) = 2 * (n.factorial : ℝ) :=
    div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
  exact ⟨C, hc, fun S j _ => polynomial_cells hn C hc he S j⟩

end Sub.S11328
