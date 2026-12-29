import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10794

open Finset Module Matrix

open scoped Classical

abbrev Ambient (K : Type) (n : ℕ) := Fin n → K
abbrev Space (K : Type) [Field K] (n : ℕ) := Submodule K (Ambient K n)

variable {K : Type} [Field K] {n : ℕ}

noncomputable def dimS (X : Space K n) : ℕ := finrank K X

noncomputable def ds (X Y : Space K n) : ℕ :=
  dimS X + dimS Y - 2 * dimS (X ⊓ Y)

theorem d_bot : dimS (⊥ : Space K n) = 0 := by simp [dimS]
theorem d_top : dimS (⊤ : Space K n) = n := by simp [dimS]
theorem d_zero (X : Space K n) : dimS X = 0 ↔ X = ⊥ := Submodule.finrank_eq_zero
theorem d_mono {X Y : Space K n} (h : X ≤ Y) : dimS X ≤ dimS Y :=
  Submodule.finrank_mono h
theorem d_sup (X Y : Space K n) :
    dimS (X ⊔ Y) + dimS (X ⊓ Y) = dimS X + dimS Y :=
  Submodule.finrank_sup_add_finrank_inf_eq X Y

theorem d_compat (X Y : Space K n) :
    ds X Y + 2 * dimS (X ⊓ Y) = dimS X + dimS Y :=
  Nat.sub_add_cancel (by
    have := d_mono (inf_le_left : X ⊓ Y ≤ X)
    have := d_mono (inf_le_right : X ⊓ Y ≤ Y)
    omega)

theorem ds_self (X : Space K n) : ds X X = 0 := by
  simp only [ds, inf_idem]
  omega

theorem ds_bot (X : Space K n) : ds X ⊥ = dimS X := by
  simp [ds, d_bot]

theorem ds_comm (X Y : Space K n) : ds X Y = ds Y X := by
  rw [ds, ds, inf_comm, add_comm (dimS X)]

theorem ds_eq_zero (X Y : Space K n) : ds X Y = 0 ↔ X = Y := by
  refine ⟨fun h => ?_, fun h => h ▸ ds_self Y⟩
  have a := d_compat X Y
  have b := d_mono (inf_le_left : X ⊓ Y ≤ X)
  have c := d_mono (inf_le_right : X ⊓ Y ≤ Y)
  have hx : X ⊓ Y = X := Submodule.eq_of_le_of_finrank_eq inf_le_left
    (show dimS (X ⊓ Y) = dimS X by omega)
  have hy : X ⊓ Y = Y := Submodule.eq_of_le_of_finrank_eq inf_le_right
    (show dimS (X ⊓ Y) = dimS Y by omega)
  exact hx.symm.trans hy

-- An actual subset of the given projective space, with the elementary
-- abelian operation defined on that subset, as at L85-86.
structure Addition (S : Set (Space K n)) where
  e : S
  zero : e.val = ⊥
  op : S → S → S
  comm : ∀ x y, op x y = op y x
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  unit : ∀ x, op x e = x
  two : ∀ x, op x x = e
  shift : ∀ x y z, ds x.val y.val = ds (op x z).val (op y z).val

def linearSet (S : Set (Space K n)) := Nonempty (Addition S)

def dimValues (S : Set (Space K n)) : Set ℕ := {m | ∃ X ∈ S, dimS X = m}

def dValues (S : Set (Space K n)) : Set ℕ :=
  {d | ∃ X ∈ S, ∃ Y ∈ S, X ≠ Y ∧ ds X Y = d}

def uniformDistance (S : Set (Space K n)) :=
  ∃ r : ℕ, ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → ds X Y = r

-- [REPAIR] L89 explicitly refers to Basu's convention. In the cited
-- arXiv:2107.10820v1 at p.2 it is d/(2l), l the maximum dimension.
-- Take the minimum on distinct pairs of codewords, including the zero
-- word, exactly as in the definition of minimum distance. No fictitious
-- distance is assigned to a singleton. This is checked below, not assumed.
def basuDistance (S : Set (Space K n)) (δ : ℝ) : Prop :=
  ∃ d l : ℕ, IsLeast (dValues S) d ∧ IsGreatest (dimValues S) l ∧
    0 < l ∧ δ = (d:ℝ)/(2*l)

def basuValues (K : Type) [Field K] (n : ℕ) : Set ℝ :=
  {δ | ∃ S : Set (Space K n), linearSet S ∧ basuDistance S δ}

variable {S : Set (Space K n)}

theorem dim_bound (X : Space K n) : dimS X ≤ n :=
  (d_mono (le_top : X ≤ ⊤)).trans_eq d_top

theorem dim_of_zero (h : linearSet S) : 0 ∈ dimValues S := by
  obtain ⟨a⟩ := h
  exact ⟨a.e.val,a.e.property,by rw [a.zero,d_bot]⟩

theorem profile (h : linearSet S) :
    dValues S = {m | m ∈ dimValues S ∧ m ≠ 0} := by
  obtain ⟨a⟩ := h
  ext m
  constructor
  · rintro ⟨X,hX,Y,hY,hne,rfl⟩
    let x : S := ⟨X,hX⟩
    let y : S := ⟨Y,hY⟩
    refine ⟨⟨(a.op x y).val,(a.op x y).property,?_⟩,mt (ds_eq_zero X Y).mp hne⟩
    have he := a.shift x y y
    rw [a.two,a.zero,ds_bot] at he
    exact he.symm
  rintro ⟨⟨X,hX,rfl⟩,hne⟩
  exact ⟨X,hX,⊥,a.zero ▸ a.e.property,mt (d_zero X).mpr hne,ds_bot X⟩

theorem positive_distance {d : ℕ} (hd : d ∈ dValues S) : 0 < d := by
  obtain ⟨X,_,Y,_,hne,rfl⟩ := hd
  exact Nat.pos_of_ne_zero (mt (ds_eq_zero X Y).mp hne)

theorem nontrivial_values : S.Nontrivial ↔ (dValues S).Nonempty := by
  constructor
  · rintro ⟨X,hX,Y,hY,hne⟩
    exact ⟨_,X,hX,Y,hY,hne,rfl⟩
  rintro ⟨_,X,hX,Y,hY,hne,_⟩
  exact ⟨X,hX,Y,hY,hne⟩

theorem extrema (h : linearSet S) (hn : S.Nontrivial) :
    ∃ d l : ℕ, IsLeast (dValues S) d ∧ IsGreatest (dimValues S) l ∧
      0 < d ∧ d ≤ l ∧ l ∈ dValues S := by
  have hf : (dimValues S).Finite := by
    refine (Set.finite_Iic n).subset ?_
    rintro m ⟨X,_,rfl⟩
    exact dim_bound X
  have hsub : dValues S ⊆ dimValues S := by
    rw [profile h]
    exact fun _ hx => hx.1
  let d := sInf (dValues S)
  let l := sSup (dimValues S)
  have hd : IsLeast (dValues S) d := isLeast_csInf (nontrivial_values.mp hn)
  have hl : IsGreatest (dimValues S) l :=
    ⟨Nat.sSup_mem ⟨0,dim_of_zero h⟩ hf.bddAbove,fun _ hx => le_csSup hf.bddAbove hx⟩
  have hp := positive_distance hd.1
  have he := hl.2 (hsub hd.1)
  refine ⟨d,l,hd,hl,hp,he,?_⟩
  rw [profile h]
  exact ⟨hl.1,(hp.trans_le he).ne'⟩

theorem basu_defined (h : linearSet S) : (∃ δ, basuDistance S δ) ↔ S.Nontrivial := by
  constructor
  · rintro ⟨δ,d,l,hd,_⟩
    exact nontrivial_values.mpr ⟨d,hd.1⟩
  intro hn
  obtain ⟨d,l,hd,hl,hp,he,_⟩ := extrema h hn
  exact ⟨_,d,l,hd,hl,hp.trans_le he,rfl⟩

theorem basu_unique {δ τ : ℝ} (hd : basuDistance S δ) (ht : basuDistance S τ) : δ = τ := by
  obtain ⟨d,l,hd,hl,_,rfl⟩ := hd
  obtain ⟨d',l',hd',hl',_,rfl⟩ := ht
  rw [hd.unique hd',hl.unique hl']

theorem basu_extremal (h : linearSet S) {δ : ℝ} (hδ : basuDistance S δ) :
    0 < δ ∧ δ ≤ 1/2 ∧ (δ = 1/2 ↔ uniformDistance S) := by
  obtain ⟨d,l,hd,hl,hp,rfl⟩ := hδ
  have hn := positive_distance hd.1
  have hv : l ∈ dValues S := by rw [profile h];exact ⟨hl.1,hp.ne'⟩
  have hx := hd.2 hv
  have hp' : (0:ℝ) < l := by exact_mod_cast hp
  have hd' : (0:ℝ) < d := by exact_mod_cast hn
  have hx' : (d:ℝ) ≤ l := by exact_mod_cast hx
  refine ⟨by positivity, (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith), ?_⟩
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  constructor
  · intro he
    have hm : d = l := by exact_mod_cast (show (d:ℝ) = l by linarith)
    refine ⟨d,fun X hX Y hY hne => ?_⟩
    have hdxy : ds X Y ∈ dValues S := ⟨X,hX,Y,hY,hne,rfl⟩
    have hmax := hl.2 ((show ds X Y ∈ {q | q ∈ dimValues S ∧ q ≠ 0} by rwa [← profile h]).1)
    exact le_antisymm (hm.symm ▸ hmax) (hd.2 hdxy)
  rintro ⟨m,hall⟩
  have unique : ∀ w ∈ dValues S, w = m := by
    rintro _ ⟨X,hX,Y,hY,hne,rfl⟩
    exact hall X hX Y hY hne
  rw [unique d hd.1, unique l hv]
  ring

theorem binary_pair {α : Type} (a b : α) (hb : b ≠ a) (alt : ∀ x : α, x = a ∨ x = b)
    (d : α → α → ℕ) (hd : ∀ x, d x x = 0) (hs : ∀ x y, d x y = d y x) :
    ∃ f : α → α → α, (∀ x y, f x y = f y x) ∧ (∀ x y z, f (f x y) z = f x (f y z)) ∧
      (∀ x, f x a = x) ∧ (∀ x, f x x = a) ∧ (∀ x y z, d x y = d (f x z) (f y z)) := by
  let f : α → α → α := fun x y => if x = y then a else b
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · intro x y
    by_cases h : x = y
    · rw [h]
    simp [f,h,Ne.symm h]
  · intro x y z
    rcases alt x with rfl|rfl <;> rcases alt y with rfl|rfl <;>
      rcases alt z with rfl|rfl <;> simp [f,hb,hb.symm]
  · intro x
    rcases alt x with rfl|rfl <;> simp [f,hb]
  · intro x
    simp [f]
  intro x y z
  rcases alt x with rfl|rfl <;> rcases alt y with rfl|rfl <;>
    rcases alt z with rfl|rfl <;> simp [f,hb,hb.symm,hd,hs]

theorem pair_linear {X : Space K n} (h : X ≠ ⊥) : linearSet ({⊥,X} : Set (Space K n)) := by
  let T := ({⊥,X} : Set (Space K n))
  let a : T := ⟨⊥,by simp [T]⟩
  let b : T := ⟨X,by simp [T]⟩
  have hb : b ≠ a := fun e => h (congrArg Subtype.val e)
  have alt : ∀ x : T, x = a ∨ x = b := by
    rintro ⟨x,hx⟩
    have hy : x = ⊥ ∨ x = X := by simpa [T] using hx
    exact hy.imp Subtype.ext Subtype.ext
  obtain ⟨f,co,ass,un,tw,sh⟩ := binary_pair a b hb alt
    (fun x y => ds x.val y.val) (fun _ => ds_self _) (fun _ _ => ds_comm _ _)
  exact ⟨⟨a,rfl,f,co,ass,un,tw,sh⟩⟩

theorem pair_uniform {X : Space K n} :
    ∀ U ∈ ({⊥,X} : Set (Space K n)), ∀ V ∈ ({⊥,X} : Set (Space K n)),
      U ≠ V → ds U V = dimS X := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rintro U (rfl|rfl) V (rfl|rfl) h
  · exact (h rfl).elim
  · rw [ds_comm,ds_bot]
  · rw [ds_bot]
  exact (h rfl).elim

theorem pair_attains {X : Space K n} (h : X ≠ ⊥) :
    basuDistance ({⊥,X} : Set (Space K n)) (1/2) := by
  have hn : ({⊥,X} : Set (Space K n)).Nontrivial := ⟨X,by simp,⊥,by simp,h⟩
  obtain ⟨δ,hδ⟩ := (basu_defined (pair_linear h)).mpr hn
  rw [← (basu_extremal (pair_linear h) hδ).2.2.mpr ⟨_,pair_uniform⟩]
  exact hδ

theorem largest_value (K : Type) [Field K] {n : ℕ} (hn : 0 < n) :
    IsGreatest (basuValues K n) (1/2) := by
  have ht : (⊤ : Space K n) ≠ ⊥ := by
    intro h
    have hh := (d_zero (⊤ : Space K n)).mpr h
    rw [d_top] at hh
    exact hn.ne' hh
  refine ⟨⟨_,pair_linear ht,pair_attains ht⟩,?_⟩
  rintro δ ⟨S,h,hδ⟩
  exact (basu_extremal h hδ).2.1

theorem singleton_undefined (h : linearSet S) (hn : ¬S.Nontrivial) :
    S = {⊥} ∧ uniformDistance S ∧ ¬∃ δ, basuDistance S δ := by
  obtain ⟨a⟩ := h
  have he : S = {⊥} := by
    have hz : (⊥ : Space K n) ∈ S := a.zero ▸ a.e.property
    ext X
    rw [Set.mem_singleton_iff]
    exact ⟨fun hx => Classical.byContradiction fun hne => hn ⟨X,hx,⊥,hz,hne⟩,fun hx => hx.symm ▸ hz⟩
  exact ⟨he,⟨0,fun x hx y hy hne => (hn ⟨x,hx,y,hy,hne⟩).elim⟩,
    mt (basu_defined ⟨a⟩).mp hn⟩

theorem no_values_at_zero (K : Type) [Field K] : basuValues K 0 = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro δ ⟨S,_,d,l,hd,hl,hp,_⟩
  obtain ⟨X,hX,h⟩ := hl.1
  exact (not_le.mpr hp) (h ▸ dim_bound X)

theorem witness_optimality (h : linearSet S) {δ : ℝ} (hδ : basuDistance S δ) :
    uniformDistance S ↔ IsGreatest (basuValues K n) δ := by
  obtain ⟨d,l,_,hl,hp,_⟩ := id hδ
  obtain ⟨X,_,he⟩ := hl.1
  have hn : 0 < n := hp.trans_le (he ▸ dim_bound X)
  rw [← (basu_extremal h hδ).2.2]
  exact ⟨fun heq => heq.symm ▸ largest_value K hn,fun hmax => hmax.unique (largest_value K hn)⟩

-- [REPAIR] The words in his sense at L89 explicitly point to the
-- cited Basu, arXiv:2107.10820v1 (L582-583). Page 2 defines l and
-- delta, and p.6, Definition 8 and Corollary 17, give the fixed-space
-- comparison. The citing paper does not print a numerical denominator.
-- No optimization across unrelated alphabets, lengths, or dimensions.
-- [ADDITION] The exact maximum 1/2, converse and uniqueness below make
-- the cited comparison explicit. At positive length the two-word set
-- consisting of zero and the whole space attains the maximum, including
-- length one. No pair of distinct nonzero codewords is required.
-- [ADDITION] Every linear subspace code is included, without a nontrivial
-- typeclass. We prove exactly when it has a normalized minimum distance.
-- The trivial code is vacuously equidistant but has no distinct pair.
-- If the ambient dimension is zero there is no attained value at all.
-- [ADDITION] We also prove strict positivity of every defined score.
-- In full, the numerator d is the minimum over distinct pairs and l
-- the maximum dimension of a word. Both extrema must be attained.
-- We require l positive for the ratio d/(2*l) to be defined and prove
-- that every defined score lies in (0,1/2], with equality precisely
-- for equidistant codes. All comparisons use one fixed F and m.
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (m : ℕ),
    (0 < m → IsGreatest (basuValues F m) (1/2)) ∧
    (m = 0 → basuValues F m = ∅) ∧
    ∀ C : Set (Space F m), linearSet C →
      ((∃ δ, basuDistance C δ) ↔ C.Nontrivial) ∧
      (¬C.Nontrivial → C = {⊥} ∧ uniformDistance C ∧ ¬∃ δ, basuDistance C δ) ∧
      (∀ δ, basuDistance C δ →
        (uniformDistance C ↔ IsGreatest (basuValues F m) δ) ∧
        (∀ τ, basuDistance C τ → δ = τ) ∧
        0 < δ ∧ δ ≤ 1/2 ∧ (δ = 1/2 ↔ uniformDistance C))

theorem prove_claim_1 : claim_1 := by
  intro F _ _ m
  refine ⟨largest_value F,?_,fun C h => ?_⟩
  · rintro rfl
    exact no_values_at_zero F
  exact ⟨basu_defined h,singleton_undefined h,fun _ hδ =>
    ⟨witness_optimality h hδ,fun _ => basu_unique hδ,basu_extremal h hδ⟩⟩

end Audit.A10794
