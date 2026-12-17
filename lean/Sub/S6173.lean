import Audit.A2388
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6173

open Audit.A2388

def genSize (n : Nat) : Nat := (generation n).1
def genEdges (n : Nat) : List Edge := (generation n).2.1
def genFaces (n : Nat) : List Face := (generation n).2.2

def isBdry (e : Edge) : Bool :=
  e == (0, 1) || e == (0, 2) || e == (1, 2)

def faceHasV (f : Face) (v : Nat) : Bool :=
  f.1 == v || f.2.1 == v || f.2.2 == v

def faceHasEdge (f : Face) (e : Edge) : Bool :=
  e == (f.1, f.2.1) || e == (f.2.1, f.2.2) || e == (f.1, f.2.2)

def faceCount (fs : List Face) (e : Edge) : Nat :=
  (fs.filter (fun f => faceHasEdge f e)).length

def stepFace : Nat × List Edge × List Face → Face → Nat × List Edge × List Face
  | (i, es, fs), (a, b, c) =>
    (i + 1, [(a, i), (b, i), (c, i)] ++ es, [(a, b, i), (b, c, i), (a, c, i)] ++ fs)

def addedEdges (i0 : Nat) : List Face → List Edge
  | [] => []
  | (a, b, c) :: tl => addedEdges (i0 + 1) tl ++ [(a, i0), (b, i0), (c, i0)]

def addedFaces (i0 : Nat) : List Face → List Face
  | [] => []
  | (a, b, c) :: tl => addedFaces (i0 + 1) tl ++ [(a, b, i0), (b, c, i0), (a, c, i0)]

lemma foldl_stepFace (l : List Face) (i0 : Nat) (es0 : List Edge) (fs0 : List Face) :
    l.foldl stepFace (i0, es0, fs0) =
      (i0 + l.length, addedEdges i0 l ++ es0, addedFaces i0 l ++ fs0) := by
  induction l generalizing i0 es0 fs0 with
  | nil => simp [addedEdges, addedFaces]
  | cons f tl ih =>
    rcases f with ⟨a, b, c⟩
    simp only [List.foldl_cons, stepFace, ih, List.length_cons, addedEdges, addedFaces,
      List.append_assoc]
    refine Prod.ext (by omega) (Prod.ext rfl rfl)

lemma genSize_succ (n : Nat) : genSize (n + 1) = genSize n + (genFaces n).length := by
  unfold genSize genFaces
  change ((genFaces n).foldl stepFace (genSize n, genEdges n, [])).1 = _
  rw [foldl_stepFace]
  rfl

lemma genEdges_succ (n : Nat) :
    genEdges (n + 1) = addedEdges (genSize n) (genFaces n) ++ genEdges n := by
  unfold genEdges
  change ((genFaces n).foldl stepFace (genSize n, genEdges n, [])).2.1 = _
  rw [foldl_stepFace]
  rfl

lemma genFaces_succ (n : Nat) :
    genFaces (n + 1) = addedFaces (genSize n) (genFaces n) := by
  unfold genFaces
  change ((genFaces n).foldl stepFace (genSize n, genEdges n, [])).2.2 = _
  rw [foldl_stepFace, List.append_nil]
  rfl

lemma addedFaces_length (i0 : Nat) (l : List Face) :
    (addedFaces i0 l).length = 3 * l.length := by
  induction l generalizing i0 with
  | nil => simp [addedFaces]
  | cons f tl ih =>
    rcases f with ⟨a, b, c⟩
    simp [addedFaces, ih]
    omega

lemma genFaces_length (n : Nat) : (genFaces n).length = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [genFaces_succ, addedFaces_length, ih, pow_succ']

lemma genSize_ge_three (n : Nat) : 3 ≤ genSize n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [genSize_succ]
    omega

lemma mem_addedEdges_bounds (l : List Face) (i0 bound : Nat) (hb : bound ≤ i0)
    (hface : ∀ f ∈ l, f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < bound)
    {e : Edge} (he : e ∈ addedEdges i0 l) :
    e.1 < bound ∧ i0 ≤ e.2 ∧ e.2 < i0 + l.length := by
  induction l generalizing i0 with
  | nil => simp [addedEdges] at he
  | cons f tl ih =>
    rcases f with ⟨a, b, c⟩
    simp only [addedEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    have hf : a < b ∧ b < c ∧ c < bound := hface (a, b, c) (List.mem_cons_self ..)
    have htl : ∀ g ∈ tl, g.1 < g.2.1 ∧ g.2.1 < g.2.2 ∧ g.2.2 < bound :=
      fun g hg => hface g (List.mem_cons_of_mem _ hg)
    rcases he with h1 | h2 | h3 | h4
    · have h := ih (i0 + 1) (by omega) htl h1
      simp only [List.length_cons]
      omega
    · subst h2; simp only [List.length_cons]; omega
    · subst h3; simp only [List.length_cons]; omega
    · subst h4; simp only [List.length_cons]; omega

lemma mem_addedFaces_bounds (l : List Face) (i0 bound : Nat) (hb : bound ≤ i0)
    (hface : ∀ f ∈ l, f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < bound)
    {g : Face} (hg : g ∈ addedFaces i0 l) :
    g.1 < g.2.1 ∧ g.2.1 < g.2.2 ∧ g.2.2 < i0 + l.length := by
  induction l generalizing i0 with
  | nil => simp [addedFaces] at hg
  | cons f tl ih =>
    rcases f with ⟨a, b, c⟩
    simp only [addedFaces, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    have hf : a < b ∧ b < c ∧ c < bound := hface (a, b, c) (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 < bound :=
      fun x hx => hface x (List.mem_cons_of_mem _ hx)
    rcases hg with h1 | h2 | h3 | h4
    · have h := ih (i0 + 1) (by omega) htl h1
      simp only [List.length_cons]
      omega
    · subst h2; simp only [List.length_cons]; omega
    · subst h3; simp only [List.length_cons]; omega
    · subst h4; simp only [List.length_cons]; omega

lemma mem_addedFaces_snd_lt (l : List Face) (i0 bound : Nat) (hb : bound ≤ i0)
    (hface : ∀ f ∈ l, f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < bound)
    {g : Face} (hg : g ∈ addedFaces i0 l) :
    g.1 < bound ∧ g.2.1 < bound ∧ i0 ≤ g.2.2 := by
  induction l generalizing i0 with
  | nil => simp [addedFaces] at hg
  | cons f tl ih =>
    rcases f with ⟨a, b, c⟩
    simp only [addedFaces, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    have hf : a < b ∧ b < c ∧ c < bound := hface (a, b, c) (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 < bound :=
      fun x hx => hface x (List.mem_cons_of_mem _ hx)
    rcases hg with h1 | h2 | h3 | h4
    · have h := ih (i0 + 1) (by omega) htl h1; omega
    · subst h2; dsimp only; omega
    · subst h3; dsimp only; omega
    · subst h4; dsimp only; omega

lemma gen_bounds (n : Nat) :
    (∀ e ∈ genEdges n, e.1 < e.2 ∧ e.2 < genSize n) ∧
    (∀ f ∈ genFaces n, f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < genSize n) := by
  induction n with
  | zero =>
    constructor
    · intro e he
      simp only [genEdges, generation, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> decide
    · intro f hf
      simp only [genFaces, generation, List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf; decide
  | succ n ih =>
    constructor
    · intro e he
      rw [genEdges_succ, List.mem_append] at he
      rw [genSize_succ]
      rcases he with hnew | hold
      · have h := mem_addedEdges_bounds (genFaces n) (genSize n) (genSize n) (le_refl _) ih.2 hnew
        omega
      · have h := ih.1 e hold
        omega
    · intro f hf
      rw [genFaces_succ] at hf
      rw [genSize_succ]
      exact mem_addedFaces_bounds (genFaces n) (genSize n) (genSize n) (le_refl _) ih.2 hf

lemma mem_addedEdges_iff (l : List Face) (i0 bound : Nat) (hb : bound ≤ i0)
    (hface : ∀ f ∈ l, f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < bound)
    (u v : Nat) :
    (u, v) ∈ addedEdges i0 l ↔
      i0 ≤ v ∧ ∃ (h2 : v - i0 < l.length), faceHasV (l[v - i0]'h2) u = true := by
  induction l generalizing i0 with
  | nil => simp [addedEdges]
  | cons f tl ih =>
    rcases f with ⟨a, b, c⟩
    have htl : ∀ x ∈ tl, x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 < bound :=
      fun x hx => hface x (List.mem_cons_of_mem _ hx)
    simp only [addedEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h
      rcases h with h1 | h2 | h3 | h4
      · obtain ⟨hv1, hv2, hv3⟩ := (ih (i0 + 1) (by omega) htl).mp h1
        have hlt : v - i0 < ((a, b, c) :: tl).length := by simp; omega
        refine ⟨by omega, hlt, ?_⟩
        have hidx : v - i0 = (v - (i0 + 1)) + 1 := by omega
        simp only [hidx, List.getElem_cons_succ]
        exact hv3
      · cases h2
        refine ⟨le_refl _, by simp, ?_⟩
        simp [faceHasV]
      · cases h3
        refine ⟨le_refl _, by simp, ?_⟩
        simp [faceHasV]
      · cases h4
        refine ⟨le_refl _, by simp, ?_⟩
        simp [faceHasV]
    · rintro ⟨hv1, hv2, hv3⟩
      by_cases hveq : v = i0
      · subst v
        simp only [Nat.sub_self, List.getElem_cons_zero, faceHasV, Bool.or_eq_true, beq_iff_eq] at hv3
        rcases hv3 with (rfl | rfl) | rfl
        · right; left; rfl
        · right; right; left; rfl
        · right; right; right; rfl
      · left
        have hv1' : i0 + 1 ≤ v := by omega
        have hv2' : v - (i0 + 1) < tl.length := by simp at hv2; omega
        have hidx : v - i0 = (v - (i0 + 1)) + 1 := by omega
        simp only [hidx, List.getElem_cons_succ] at hv3
        exact (ih (i0 + 1) (by omega) htl).mpr ⟨hv1', hv2', hv3⟩

lemma addedEdges_filter_old (l : List Face) (i0 bound : Nat) (hb : bound ≤ i0)
    (hface : ∀ f ∈ l, f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < bound)
    (u : Nat) (hu : u < bound) :
    ((addedEdges i0 l).filter (fun e => e.1 == u || e.2 == u)).length =
      (l.filter (fun f => faceHasV f u)).length := by
  induction l generalizing i0 with
  | nil => simp [addedEdges]
  | cons f tl ih =>
    rcases f with ⟨a, b, c⟩
    have hf : a < b ∧ b < c ∧ c < bound := hface (a, b, c) (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 < bound :=
      fun x hx => hface x (List.mem_cons_of_mem _ hx)
    simp only [addedEdges, List.filter_append, List.length_append, ih (i0 + 1) (by omega) htl]
    have hne : (i0 == u) = false := beq_false_of_ne (by omega)
    simp only [List.filter_cons, hne, Bool.or_false, faceHasV]
    by_cases ha : a = u
    · subst ha
      have hbu : (b == a) = false := beq_false_of_ne (by omega)
      have hcu : (c == a) = false := beq_false_of_ne (by omega)
      simp [hbu, hcu]
    · by_cases hbu : b = u
      · subst hbu
        have hau : (a == b) = false := beq_false_of_ne (by omega)
        have hcu : (c == b) = false := beq_false_of_ne (by omega)
        simp [hau, hcu]
      · by_cases hcu : c = u
        · subst hcu
          have hau : (a == c) = false := beq_false_of_ne (by omega)
          have hbu' : (b == c) = false := beq_false_of_ne (by omega)
          simp [hau, hbu']
        · have hau : (a == u) = false := beq_false_of_ne ha
          have hbu' : (b == u) = false := beq_false_of_ne hbu
          have hcu' : (c == u) = false := beq_false_of_ne hcu
          simp [hau, hbu', hcu']

lemma addedEdges_filter_new (l : List Face) (i0 bound : Nat) (hb : bound ≤ i0)
    (hface : ∀ f ∈ l, f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < bound)
    (w : Nat) (hw1 : i0 ≤ w) (hw2 : w < i0 + l.length) :
    ((addedEdges i0 l).filter (fun e => e.1 == w || e.2 == w)).length = 3 := by
  induction l generalizing i0 with
  | nil => simp at hw2; omega
  | cons f tl ih =>
    rcases f with ⟨a, b, c⟩
    have hf : a < b ∧ b < c ∧ c < bound := hface (a, b, c) (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 < bound :=
      fun x hx => hface x (List.mem_cons_of_mem _ hx)
    simp only [addedEdges, List.filter_append, List.length_append]
    by_cases hweq : w = i0
    · subst w
      have h0 : (addedEdges (i0 + 1) tl).filter (fun e => e.1 == i0 || e.2 == i0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        have hb' := mem_addedEdges_bounds tl (i0 + 1) bound (by omega) htl he
        simp only [Bool.or_eq_true, beq_iff_eq, not_or]
        omega
      rw [h0]
      simp
    · have htail := ih (i0 + 1) (by omega) htl (by omega) (by simp at hw2; omega)
      rw [htail]
      have ha : (a == w) = false := beq_false_of_ne (by omega)
      have hb' : (b == w) = false := beq_false_of_ne (by omega)
      have hc : (c == w) = false := beq_false_of_ne (by omega)
      have hi : (i0 == w) = false := beq_false_of_ne (by omega)
      simp [ha, hb', hc, hi]

lemma addedEdges_filter_isBdry (l : List Face) (i0 bound : Nat) (hb : bound ≤ i0) (hi0 : 3 ≤ i0)
    (hface : ∀ f ∈ l, f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < bound) :
    ∀ e ∈ addedEdges i0 l, isBdry e = false := by
  intro e he
  have h := mem_addedEdges_bounds l i0 bound hb hface he
  simp only [isBdry, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro heq; rw [heq] at h; omega
  · intro heq; rw [heq] at h; omega
  · intro heq; rw [heq] at h; omega

lemma addedFaces_filter_old (l : List Face) (i0 bound : Nat) (hb : bound ≤ i0)
    (hface : ∀ f ∈ l, f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < bound)
    (u : Nat) (hu : u < bound) :
    ((addedFaces i0 l).filter (fun f => faceHasV f u)).length =
      2 * (l.filter (fun f => faceHasV f u)).length := by
  induction l generalizing i0 with
  | nil => simp [addedFaces]
  | cons f tl ih =>
    rcases f with ⟨a, b, c⟩
    have hf : a < b ∧ b < c ∧ c < bound := hface (a, b, c) (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 < bound :=
      fun x hx => hface x (List.mem_cons_of_mem _ hx)
    simp only [addedFaces, List.filter_append, List.length_append, ih (i0 + 1) (by omega) htl]
    have hi : (i0 == u) = false := beq_false_of_ne (by omega)
    simp only [List.filter_cons, faceHasV, hi, Bool.or_false]
    by_cases ha : a = u
    · subst ha
      have hbu : (b == a) = false := beq_false_of_ne (by omega)
      have hcu : (c == a) = false := beq_false_of_ne (by omega)
      simp [hbu, hcu]; omega
    · by_cases hbu : b = u
      · subst hbu
        have hau : (a == b) = false := beq_false_of_ne (by omega)
        have hcu : (c == b) = false := beq_false_of_ne (by omega)
        simp [hau, hcu]; omega
      · by_cases hcu : c = u
        · subst hcu
          have hau : (a == c) = false := beq_false_of_ne (by omega)
          have hbu' : (b == c) = false := beq_false_of_ne (by omega)
          simp [hau, hbu']; omega
        · have hau : (a == u) = false := beq_false_of_ne ha
          have hbu' : (b == u) = false := beq_false_of_ne hbu
          have hcu' : (c == u) = false := beq_false_of_ne hcu
          simp [hau, hbu', hcu']

lemma addedFaces_filter_new (l : List Face) (i0 bound : Nat) (hb : bound ≤ i0)
    (hface : ∀ f ∈ l, f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < bound)
    (w : Nat) (hw1 : i0 ≤ w) (hw2 : w < i0 + l.length) :
    ((addedFaces i0 l).filter (fun f => faceHasV f w)).length = 3 := by
  induction l generalizing i0 with
  | nil => simp at hw2; omega
  | cons f tl ih =>
    rcases f with ⟨a, b, c⟩
    have hf : a < b ∧ b < c ∧ c < bound := hface (a, b, c) (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 < bound :=
      fun x hx => hface x (List.mem_cons_of_mem _ hx)
    simp only [addedFaces, List.filter_append, List.length_append]
    by_cases hweq : w = i0
    · subst w
      have h0 : (addedFaces (i0 + 1) tl).filter (fun f => faceHasV f i0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro g hg
        have hb' := mem_addedFaces_snd_lt tl (i0 + 1) bound (by omega) htl hg
        simp only [faceHasV, Bool.or_eq_true, beq_iff_eq, not_or]
        omega
      rw [h0]
      simp [faceHasV]
    · have htail := ih (i0 + 1) (by omega) htl (by omega) (by simp at hw2; omega)
      rw [htail]
      have ha : (a == w) = false := beq_false_of_ne (by omega)
      have hb' : (b == w) = false := beq_false_of_ne (by omega)
      have hc : (c == w) = false := beq_false_of_ne (by omega)
      have hi : (i0 == w) = false := beq_false_of_ne (by omega)
      simp [faceHasV, ha, hb', hc, hi]

lemma faceCount_addedFaces_old (l : List Face) (i0 bound : Nat) (hb : bound ≤ i0)
    (hface : ∀ f ∈ l, f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < bound)
    (e : Edge) (he1 : e.1 < bound) (he2 : e.2 < bound) :
    faceCount (addedFaces i0 l) e = faceCount l e := by
  induction l generalizing i0 with
  | nil => simp [addedFaces, faceCount]
  | cons f tl ih =>
    rcases f with ⟨a, b, c⟩
    have hf : a < b ∧ b < c ∧ c < bound := hface (a, b, c) (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 < bound :=
      fun x hx => hface x (List.mem_cons_of_mem _ hx)
    simp only [faceCount, addedFaces, List.filter_append, List.length_append]
    have hrec := ih (i0 + 1) (by omega) htl
    simp only [faceCount] at hrec
    rw [hrec]
    have hne_ai : (e == (a, i0)) = false := beq_false_of_ne (by intro h; rw [h] at he2; omega)
    have hne_bi : (e == (b, i0)) = false := beq_false_of_ne (by intro h; rw [h] at he2; omega)
    have hne_ci : (e == (c, i0)) = false := beq_false_of_ne (by intro h; rw [h] at he2; omega)
    simp only [List.filter_cons, faceHasEdge, hne_ai, hne_bi, hne_ci, Bool.or_false]
    by_cases hab : e = (a, b)
    · subst hab
      have h1 : ((a, b) == (b, c)) = false := beq_false_of_ne (by intro h; cases h; omega)
      have h2 : ((a, b) == (a, c)) = false := beq_false_of_ne (by intro h; cases h; omega)
      simp [h1, h2]
    · by_cases hbc : e = (b, c)
      · subst hbc
        have h1 : ((b, c) == (a, b)) = false := beq_false_of_ne (by intro h; cases h; omega)
        have h2 : ((b, c) == (a, c)) = false := beq_false_of_ne (by intro h; cases h; omega)
        simp [h1, h2]
      · by_cases hac : e = (a, c)
        · subst hac
          have h1 : ((a, c) == (a, b)) = false := beq_false_of_ne (by intro h; cases h; omega)
          have h2 : ((a, c) == (b, c)) = false := beq_false_of_ne (by intro h; cases h; omega)
          simp [h1, h2]
        · have h1 : (e == (a, b)) = false := beq_false_of_ne hab
          have h2 : (e == (b, c)) = false := beq_false_of_ne hbc
          have h3 : (e == (a, c)) = false := beq_false_of_ne hac
          simp [h1, h2, h3]

lemma faceCount_addedFaces_new (l : List Face) (i0 bound : Nat) (hb : bound ≤ i0)
    (hface : ∀ f ∈ l, f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < bound)
    (u v : Nat) (hv : i0 ≤ v) :
    faceCount (addedFaces i0 l) (u, v) = if (u, v) ∈ addedEdges i0 l then 2 else 0 := by
  induction l generalizing i0 with
  | nil => simp [addedFaces, addedEdges, faceCount]
  | cons f tl ih =>
    rcases f with ⟨a, b, c⟩
    have hf : a < b ∧ b < c ∧ c < bound := hface (a, b, c) (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 < bound :=
      fun x hx => hface x (List.mem_cons_of_mem _ hx)
    simp only [faceCount, addedFaces, addedEdges, List.filter_append, List.length_append,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hveq : v = i0
    · subst v
      have hnotmem : (u, i0) ∉ addedEdges (i0 + 1) tl := by
        intro hm
        have hb' := mem_addedEdges_bounds tl (i0 + 1) bound (by omega) htl hm
        omega
      have h0 : (addedFaces (i0 + 1) tl).filter (fun g => faceHasEdge g (u, i0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro g hg
        have hb' := mem_addedFaces_snd_lt tl (i0 + 1) bound (by omega) htl hg
        simp only [faceHasEdge, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq, not_or]
        omega
      rw [h0]
      simp only [hnotmem, false_or, List.length_nil, Nat.zero_add]
      have hne_ab : ((u, i0) == (a, b)) = false := beq_false_of_ne (by intro h; cases h; omega)
      have hne_bc : ((u, i0) == (b, c)) = false := beq_false_of_ne (by intro h; cases h; omega)
      have hne_ac : ((u, i0) == (a, c)) = false := beq_false_of_ne (by intro h; cases h; omega)
      simp only [List.filter_cons, List.filter_nil, faceHasEdge, hne_ab, hne_bc, hne_ac,
        Bool.false_or]
      by_cases hua : u = a
      · subst u
        have h1 : ((a, i0) == (b, i0)) = false := beq_false_of_ne (by intro h; cases h; omega)
        have h2 : ((a, i0) == (c, i0)) = false := beq_false_of_ne (by intro h; cases h; omega)
        simp [h1, h2]
      · by_cases hub : u = b
        · subst u
          have h1 : ((b, i0) == (a, i0)) = false := beq_false_of_ne (by intro h; cases h; omega)
          have h2 : ((b, i0) == (c, i0)) = false := beq_false_of_ne (by intro h; cases h; omega)
          simp [h1, h2]
        · by_cases huc : u = c
          · subst u
            have h1 : ((c, i0) == (a, i0)) = false := beq_false_of_ne (by intro h; cases h; omega)
            have h2 : ((c, i0) == (b, i0)) = false := beq_false_of_ne (by intro h; cases h; omega)
            simp [h1, h2]
          · have h1 : ((u, i0) == (a, i0)) = false := beq_false_of_ne (by intro h; cases h; exact hua rfl)
            have h2 : ((u, i0) == (b, i0)) = false := beq_false_of_ne (by intro h; cases h; exact hub rfl)
            have h3 : ((u, i0) == (c, i0)) = false := beq_false_of_ne (by intro h; cases h; exact huc rfl)
            simp [h1, h2, h3, hua, hub, huc]
    · have hrec := ih (i0 + 1) (by omega) htl (by omega)
      simp only [faceCount] at hrec
      rw [hrec]
      have hne_ab : ((u, v) == (a, b)) = false := beq_false_of_ne (by intro h; cases h; omega)
      have hne_bc : ((u, v) == (b, c)) = false := beq_false_of_ne (by intro h; cases h; omega)
      have hne_ac : ((u, v) == (a, c)) = false := beq_false_of_ne (by intro h; cases h; omega)
      have hne_ai : ((u, v) == (a, i0)) = false := beq_false_of_ne (by intro h; cases h; omega)
      have hne_bi : ((u, v) == (b, i0)) = false := beq_false_of_ne (by intro h; cases h; omega)
      have hne_ci : ((u, v) == (c, i0)) = false := beq_false_of_ne (by intro h; cases h; omega)
      simp [faceHasEdge, hne_ab, hne_bc, hne_ac, hne_ai, hne_bi, hne_ci, hveq]

lemma gen_faceCount (n : Nat) (e : Edge) :
    faceCount (genFaces n) e =
      if e ∈ genEdges n then (if isBdry e then 1 else 2) else 0 := by
  induction n with
  | zero =>
    by_cases h1 : e = (0, 1)
    · subst h1; decide
    · by_cases h2 : e = (0, 2)
      · subst h2; decide
      · by_cases h3 : e = (1, 2)
        · subst h3; decide
        · have hmem : e ∉ genEdges 0 := by
            simp [genEdges, generation, h1, h2, h3]
          have hfc : faceCount (genFaces 0) e = 0 := by
            have h1' : (e == (0, 1)) = false := beq_false_of_ne h1
            have h2' : (e == (0, 2)) = false := beq_false_of_ne h2
            have h3' : (e == (1, 2)) = false := beq_false_of_ne h3
            simp [faceCount, genFaces, generation, faceHasEdge, h1', h2', h3']
          simp [hmem, hfc]
  | succ n ih =>
    rcases e with ⟨u, v⟩
    have hbnd := gen_bounds n
    have hsz3 := genSize_ge_three n
    rw [genFaces_succ, genEdges_succ]
    by_cases hv : genSize n ≤ v
    · rw [faceCount_addedFaces_new (genFaces n) (genSize n) (genSize n) (le_refl _) hbnd.2 u v hv]
      have hnotold : (u, v) ∉ genEdges n := by
        intro hm
        have := hbnd.1 (u, v) hm
        omega
      simp only [List.mem_append, hnotold, or_false]
      by_cases hmem : (u, v) ∈ addedEdges (genSize n) (genFaces n)
      · have hnb := addedEdges_filter_isBdry (genFaces n) (genSize n) (genSize n)
          (le_refl _) hsz3 hbnd.2 (u, v) hmem
        simp [hmem, hnb]
      · simp [hmem]
    · by_cases hu : u < genSize n
      · rw [faceCount_addedFaces_old (genFaces n) (genSize n) (genSize n) (le_refl _) hbnd.2
          (u, v) hu (by omega)]
        have hnotnew : (u, v) ∉ addedEdges (genSize n) (genFaces n) := by
          intro hm
          have := mem_addedEdges_bounds (genFaces n) (genSize n) (genSize n) (le_refl _) hbnd.2 hm
          omega
        simp only [List.mem_append, hnotnew, false_or]
        exact ih
      · have hnotnew : (u, v) ∉ addedEdges (genSize n) (genFaces n) := by
          intro hm
          have := mem_addedEdges_bounds (genFaces n) (genSize n) (genSize n) (le_refl _) hbnd.2 hm
          omega
        have hnotold : (u, v) ∉ genEdges n := by
          intro hm
          have := hbnd.1 (u, v) hm
          omega
        have hfc0 : faceCount (addedFaces (genSize n) (genFaces n)) (u, v) = 0 := by
          rw [faceCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro g hg
          have hgb := mem_addedFaces_snd_lt (genFaces n) (genSize n) (genSize n) (le_refl _) hbnd.2 hg
          simp only [faceHasEdge, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq, not_or]
          omega
        simp [hnotnew, hnotold, hfc0]

lemma gen_deg_face_eq (n : Nat) (u : Nat) :
    2 * ((genFaces n).filter (fun f => faceHasV f u)).length =
      ((genEdges n).filter (fun e => isBdry e && (e.1 == u || e.2 == u))).length +
      2 * ((genEdges n).filter (fun e => !isBdry e && (e.1 == u || e.2 == u))).length := by
  induction n with
  | zero =>
    match u with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      have h0 : (0 == k + 3) = false := beq_false_of_ne (by omega)
      have h1 : (1 == k + 3) = false := beq_false_of_ne (by omega)
      have h2 : (2 == k + 3) = false := beq_false_of_ne (by omega)
      simp [genFaces, genEdges, generation, faceHasV, isBdry, h0, h1, h2]
  | succ n ih =>
    have hbnd := gen_bounds n
    have hsz3 := genSize_ge_three n
    rw [genFaces_succ, genEdges_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append]
    have hnewBdry : ((addedEdges (genSize n) (genFaces n)).filter
        (fun e => isBdry e && (e.1 == u || e.2 == u))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he
      have hnb := addedEdges_filter_isBdry (genFaces n) (genSize n) (genSize n) (le_refl _) hsz3 hbnd.2 e he
      simp [hnb]
    have hnewInt : ((addedEdges (genSize n) (genFaces n)).filter
        (fun e => !isBdry e && (e.1 == u || e.2 == u))).length =
        ((addedEdges (genSize n) (genFaces n)).filter (fun e => e.1 == u || e.2 == u)).length := by
      congr 1
      apply List.filter_congr
      intro e he
      have hnb := addedEdges_filter_isBdry (genFaces n) (genSize n) (genSize n) (le_refl _) hsz3 hbnd.2 e he
      simp [hnb]
    rw [hnewBdry, hnewInt, Nat.zero_add]
    by_cases hu1 : u < genSize n
    · rw [addedFaces_filter_old (genFaces n) (genSize n) (genSize n) (le_refl _) hbnd.2 u hu1]
      rw [addedEdges_filter_old (genFaces n) (genSize n) (genSize n) (le_refl _) hbnd.2 u hu1]
      omega
    · have holdB : ((genEdges n).filter (fun e => isBdry e && (e.1 == u || e.2 == u))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro e he
        have := hbnd.1 e he
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, not_and, not_or]
        intro _; omega
      have holdI : ((genEdges n).filter (fun e => !isBdry e && (e.1 == u || e.2 == u))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro e he
        have := hbnd.1 e he
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, not_and, not_or]
        intro _; omega
      rw [holdB, holdI]
      by_cases hu2 : u < genSize n + (genFaces n).length
      · rw [addedFaces_filter_new (genFaces n) (genSize n) (genSize n) (le_refl _) hbnd.2 u (by omega) hu2]
        rw [addedEdges_filter_new (genFaces n) (genSize n) (genSize n) (le_refl _) hbnd.2 u (by omega) hu2]
      · have hf0 : ((addedFaces (genSize n) (genFaces n)).filter (fun f => faceHasV f u)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro g hg
          have := mem_addedFaces_bounds (genFaces n) (genSize n) (genSize n) (le_refl _) hbnd.2 hg
          simp only [faceHasV, Bool.or_eq_true, beq_iff_eq, not_or]
          omega
        have he0 : ((addedEdges (genSize n) (genFaces n)).filter (fun e => e.1 == u || e.2 == u)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro e he
          have := mem_addedEdges_bounds (genFaces n) (genSize n) (genSize n) (le_refl _) hbnd.2 he
          simp only [Bool.or_eq_true, beq_iff_eq, not_or]
          omega
        rw [hf0, he0]

lemma list_filter_partition_length {α : Type*} (l : List α) (p q : α → Bool) :
    (l.filter (fun x => p x && q x)).length + (l.filter (fun x => !p x && q x)).length =
      (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] <;> omega

lemma sum_fin_ite_eq_filter_length {α : Type*} (l : List α) (p : α → Bool) (c : ℚ) :
    (∑ t : Fin l.length, if p (l[t.val]'t.isLt) = true then c else 0) =
      ((l.filter p).length : ℚ) * c := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    change (∑ t : Fin (tl.length + 1), if p ((x :: tl)[t.val]'t.isLt) = true then c else 0) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]
    by_cases hp : p x = true
    · simp [hp]; ring
    · have hpf : p x = false := Bool.eq_false_iff.mpr hp
      simp [hpf]

def wLap (n : Nat) (a b : ℚ) : Matrix (Fin (genSize n - 1)) (Fin (genSize n - 1)) ℚ :=
  fun i j =>
    let u := i.val + 1
    let v := j.val + 1
    if i = j then
      (((genEdges n).filter (fun e => isBdry e && (e.1 == u || e.2 == u))).length : ℚ) * a +
      (((genEdges n).filter (fun e => !isBdry e && (e.1 == u || e.2 == u))).length : ℚ) * b
    else if (genEdges n).contains (min u v, max u v) then
      if isBdry (min u v, max u v) then -a else -b
    else 0

lemma faceHasV_and_eq_faceHasEdge (f : Face) (hf : f.1 < f.2.1 ∧ f.2.1 < f.2.2)
    (u v : Nat) (huv : u ≠ v) :
    (faceHasV f u && faceHasV f v) = faceHasEdge f (min u v, max u v) := by
  rcases f with ⟨a, b, c⟩
  rcases hf with ⟨hab, hbc⟩
  dsimp only at hab hbc
  simp only [faceHasV, faceHasEdge]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq]
  omega

lemma wLap_det_zero (a b : ℚ) : (wLap 0 a b).det = 3 * a ^ 2 := by
  let M0 : Matrix (Fin 2) (Fin 2) ℚ := wLap 0 a b
  change M0.det = 3 * a ^ 2
  rw [Matrix.det_fin_two]
  have h00 : M0 0 0 = 2 * a := by
    change wLap 0 a b ⟨0, by decide⟩ ⟨0, by decide⟩ = 2 * a
    unfold wLap
    simp only [↓reduceIte, genEdges, generation, isBdry]
    norm_num
  have h11 : M0 1 1 = 2 * a := by
    change wLap 0 a b ⟨1, by decide⟩ ⟨1, by decide⟩ = 2 * a
    unfold wLap
    simp only [↓reduceIte, genEdges, generation, isBdry]
    norm_num
  have h01 : M0 0 1 = -a := by
    change wLap 0 a b ⟨0, by decide⟩ ⟨1, by decide⟩ = -a
    unfold wLap
    have hne : (⟨0, by decide⟩ : Fin (genSize 0 - 1)) ≠ ⟨1, by decide⟩ := by decide
    simp only [hne, ↓reduceIte, genEdges, generation, isBdry]
    norm_num
  have h10 : M0 1 0 = -a := by
    change wLap 0 a b ⟨1, by decide⟩ ⟨0, by decide⟩ = -a
    unfold wLap
    have hne : (⟨1, by decide⟩ : Fin (genSize 0 - 1)) ≠ ⟨0, by decide⟩ := by decide
    simp only [hne, ↓reduceIte, genEdges, generation, isBdry]
    norm_num
  rw [h00, h11, h01, h10]
  ring

lemma wLap_det_succ (n : Nat) (a b : ℚ) (hb : b ≠ 0) :
    (wLap (n + 1) a b).det =
      (3 * b) ^ (3 ^ n) * (wLap n (a + b / 3) (5 * b / 3)).det := by
  have hsz3 := genSize_ge_three n
  have hbnd := gen_bounds n
  have hsz : (genSize n - 1) + (genFaces n).length = genSize (n + 1) - 1 := by
    rw [genSize_succ]; omega
  let e : Fin (genSize n - 1) ⊕ Fin (genFaces n).length ≃ Fin (genSize (n + 1) - 1) :=
    finSumFinEquiv.trans (finCongr hsz)
  have he_inl : ∀ i : Fin (genSize n - 1), (e (Sum.inl i)).val = i.val := by
    intro i; simp [e]
  have he_inr : ∀ t : Fin (genFaces n).length, (e (Sum.inr t)).val + 1 = genSize n + t.val := by
    intro t; simp [e]; omega
  let A : Matrix (Fin (genSize n - 1)) (Fin (genSize n - 1)) ℚ :=
    fun i j => wLap (n + 1) a b (e (Sum.inl i)) (e (Sum.inl j))
  let B : Matrix (Fin (genSize n - 1)) (Fin (genFaces n).length) ℚ :=
    fun i t => if faceHasV ((genFaces n)[t.val]'t.isLt) (i.val + 1) then -b else 0
  let C : Matrix (Fin (genFaces n).length) (Fin (genSize n - 1)) ℚ :=
    fun t j => if faceHasV ((genFaces n)[t.val]'t.isLt) (j.val + 1) then -b else 0
  let D : Matrix (Fin (genFaces n).length) (Fin (genFaces n).length) ℚ :=
    (3 * b) • (1 : Matrix (Fin (genFaces n).length) (Fin (genFaces n).length) ℚ)
  have hblock : Matrix.reindex e.symm e.symm (wLap (n + 1) a b) = Matrix.fromBlocks A B C D := by
    ext x y
    rcases x with i | t1 <;> rcases y with j | t2
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₁]
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₂]
      simp only [wLap, B]
      have hne : e (Sum.inl i) ≠ e (Sum.inr t2) := fun h => by
        have := e.injective h; cases this
      simp only [hne, ↓reduceIte, he_inl, he_inr]
      have hmin : min (i.val + 1) (genSize n + t2.val) = i.val + 1 := Nat.min_eq_left (by omega)
      have hmax : max (i.val + 1) (genSize n + t2.val) = genSize n + t2.val := Nat.max_eq_right (by omega)
      rw [hmin, hmax]
      have hnotold : (i.val + 1, genSize n + t2.val) ∉ genEdges n := by
        intro hm; have := hbnd.1 _ hm; omega
      have hmem : (genEdges (n + 1)).contains (i.val + 1, genSize n + t2.val) =
          faceHasV ((genFaces n)[t2.val]'t2.isLt) (i.val + 1) := by
        apply Bool.eq_iff_iff.mpr
        rw [List.contains_iff_mem, genEdges_succ, List.mem_append]
        simp only [hnotold, or_false]
        rw [mem_addedEdges_iff (genFaces n) (genSize n) (genSize n) (le_refl _) hbnd.2]
        constructor
        · rintro ⟨_, h2, h3⟩
          have hsub : genSize n + t2.val - genSize n = t2.val := by omega
          simpa [hsub] using h3
        · intro h3
          refine ⟨by omega, by omega, ?_⟩
          have hsub : genSize n + t2.val - genSize n = t2.val := by omega
          simpa [hsub] using h3
      rw [hmem]
      have hnb : isBdry (i.val + 1, genSize n + t2.val) = false := by
        simp only [isBdry, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
        omega
      rw [hnb]
      simp
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₂₁]
      simp only [wLap, C]
      have hne : e (Sum.inr t1) ≠ e (Sum.inl j) := fun h => by
        have := e.injective h; cases this
      simp only [hne, ↓reduceIte, he_inl, he_inr]
      have hmin : min (genSize n + t1.val) (j.val + 1) = j.val + 1 := Nat.min_eq_right (by omega)
      have hmax : max (genSize n + t1.val) (j.val + 1) = genSize n + t1.val := Nat.max_eq_left (by omega)
      rw [hmin, hmax]
      have hnotold : (j.val + 1, genSize n + t1.val) ∉ genEdges n := by
        intro hm; have := hbnd.1 _ hm; omega
      have hmem : (genEdges (n + 1)).contains (j.val + 1, genSize n + t1.val) =
          faceHasV ((genFaces n)[t1.val]'t1.isLt) (j.val + 1) := by
        apply Bool.eq_iff_iff.mpr
        rw [List.contains_iff_mem, genEdges_succ, List.mem_append]
        simp only [hnotold, or_false]
        rw [mem_addedEdges_iff (genFaces n) (genSize n) (genSize n) (le_refl _) hbnd.2]
        constructor
        · rintro ⟨_, h2, h3⟩
          have hsub : genSize n + t1.val - genSize n = t1.val := by omega
          simpa [hsub] using h3
        · intro h3
          refine ⟨by omega, by omega, ?_⟩
          have hsub : genSize n + t1.val - genSize n = t1.val := by omega
          simpa [hsub] using h3
      rw [hmem]
      have hnb : isBdry (j.val + 1, genSize n + t1.val) = false := by
        simp only [isBdry, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
        omega
      rw [hnb]
      simp
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₂₂]
      simp only [wLap, D, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases ht : t1 = t2
      · subst ht
        simp only [↓reduceIte, mul_one, he_inr]
        rw [genEdges_succ, List.filter_append, List.filter_append,
          List.length_append, List.length_append]
        have hnb1 : ((addedEdges (genSize n) (genFaces n)).filter
            (fun x => isBdry x && (x.1 == genSize n + t1.val || x.2 == genSize n + t1.val))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx
          have hnb := addedEdges_filter_isBdry (genFaces n) (genSize n) (genSize n) (le_refl _) hsz3 hbnd.2 x hx
          simp [hnb]
        have hold1 : ((genEdges n).filter
            (fun x => isBdry x && (x.1 == genSize n + t1.val || x.2 == genSize n + t1.val))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx
          have := hbnd.1 x hx
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, not_and, not_or]
          intro _; omega
        have hold2 : ((genEdges n).filter
            (fun x => !isBdry x && (x.1 == genSize n + t1.val || x.2 == genSize n + t1.val))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx
          have := hbnd.1 x hx
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, not_and, not_or]
          intro _; omega
        have hnew2 : ((addedEdges (genSize n) (genFaces n)).filter
            (fun x => !isBdry x && (x.1 == genSize n + t1.val || x.2 == genSize n + t1.val))).length = 3 := by
          have heq : (addedEdges (genSize n) (genFaces n)).filter
              (fun x => !isBdry x && (x.1 == genSize n + t1.val || x.2 == genSize n + t1.val)) =
              (addedEdges (genSize n) (genFaces n)).filter
              (fun x => x.1 == genSize n + t1.val || x.2 == genSize n + t1.val) := by
            apply List.filter_congr
            intro x hx
            have hnb := addedEdges_filter_isBdry (genFaces n) (genSize n) (genSize n) (le_refl _) hsz3 hbnd.2 x hx
            simp [hnb]
          rw [heq]
          exact addedEdges_filter_new (genFaces n) (genSize n) (genSize n) (le_refl _) hbnd.2
            (genSize n + t1.val) (by omega) (by omega)
        rw [hnb1, hold1, hold2, hnew2]
        simp
      · have hne : e (Sum.inr t1) ≠ e (Sum.inr t2) := fun h => ht (Sum.inr.inj (e.injective h))
        simp only [hne, ht, ↓reduceIte, mul_zero, he_inr]
        have hnotmem : (min (genSize n + t1.val) (genSize n + t2.val),
            max (genSize n + t1.val) (genSize n + t2.val)) ∉ genEdges (n + 1) := by
          rw [genEdges_succ, List.mem_append]
          rintro (hnew | hold)
          · have := mem_addedEdges_bounds (genFaces n) (genSize n) (genSize n) (le_refl _) hbnd.2 hnew
            omega
          · have := hbnd.1 _ hold
            omega
        have hcont : (genEdges (n + 1)).contains
            (min (genSize n + t1.val) (genSize n + t2.val),
              max (genSize n + t1.val) (genSize n + t2.val)) = false := by
          rw [Bool.eq_false_iff]
          intro hc
          exact hnotmem (List.contains_iff_mem.mp hc)
        rw [hcont]
        simp
  have h3b : (3 * b : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hb
  let hInvD : Invertible D :=
    { invOf := (3 * b)⁻¹ • (1 : Matrix (Fin (genFaces n).length) (Fin (genFaces n).length) ℚ)
      invOf_mul_self := by
        dsimp only [D]
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ h3b, one_smul]
      mul_invOf_self := by
        dsimp only [D]
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ h3b, one_smul] }
  have hdet_eq : (wLap (n + 1) a b).det = D.det * (A - B * ⅟D * C).det := by
    rw [← Matrix.det_reindex_self e.symm (wLap (n + 1) a b), hblock, Matrix.det_fromBlocks₂₂]
  have hDdet : D.det = (3 * b) ^ (3 ^ n) := by
    have hdiag : D = Matrix.diagonal (fun _ : Fin (genFaces n).length => 3 * b) := by
      ext t1 t2
      by_cases h : t1 = t2 <;> simp [D, h]
    rw [hdiag, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      genFaces_length]
  have hschur : A - B * ⅟D * C = wLap n (a + b / 3) (5 * b / 3) := by
    ext i j
    have hBDC : (B * ⅟D * C) i j =
        (((genFaces n).filter (fun f => faceHasV f (i.val + 1) && faceHasV f (j.val + 1))).length : ℚ) *
          (b / 3) := by
      have hinv : ⅟D = (3 * b)⁻¹ • (1 : Matrix (Fin (genFaces n).length) (Fin (genFaces n).length) ℚ) := rfl
      rw [hinv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply]
      have hterm : ∀ t : Fin (genFaces n).length,
          B i t * C t j =
            if (faceHasV ((genFaces n)[t.val]'t.isLt) (i.val + 1) &&
                faceHasV ((genFaces n)[t.val]'t.isLt) (j.val + 1)) = true
            then b * b else 0 := by
        intro t
        simp only [B, C]
        cases faceHasV ((genFaces n)[t.val]'t.isLt) (i.val + 1) <;>
        cases faceHasV ((genFaces n)[t.val]'t.isLt) (j.val + 1) <;>
        simp
      simp_rw [hterm]
      rw [sum_fin_ite_eq_filter_length (genFaces n)
        (fun f => faceHasV f (i.val + 1) && faceHasV f (j.val + 1)) (b * b)]
      field_simp [hb]
    rw [Matrix.sub_apply, hBDC]
    by_cases hij : i = j
    · subst hij
      have hAii : A i i =
          (((genEdges n).filter (fun x => isBdry x && (x.1 == i.val + 1 || x.2 == i.val + 1))).length : ℚ) * a +
          ((((genEdges n).filter (fun x => !isBdry x && (x.1 == i.val + 1 || x.2 == i.val + 1))).length : ℚ) +
            (((genFaces n).filter (fun f => faceHasV f (i.val + 1))).length : ℚ)) * b := by
        simp only [A, wLap, ↓reduceIte, he_inl]
        rw [genEdges_succ, List.filter_append, List.filter_append,
          List.length_append, List.length_append]
        have hnb1 : ((addedEdges (genSize n) (genFaces n)).filter
            (fun x => isBdry x && (x.1 == i.val + 1 || x.2 == i.val + 1))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx
          have hnb := addedEdges_filter_isBdry (genFaces n) (genSize n) (genSize n) (le_refl _) hsz3 hbnd.2 x hx
          simp [hnb]
        have hnew2 : ((addedEdges (genSize n) (genFaces n)).filter
            (fun x => !isBdry x && (x.1 == i.val + 1 || x.2 == i.val + 1))).length =
            ((genFaces n).filter (fun f => faceHasV f (i.val + 1))).length := by
          have heq : (addedEdges (genSize n) (genFaces n)).filter
              (fun x => !isBdry x && (x.1 == i.val + 1 || x.2 == i.val + 1)) =
              (addedEdges (genSize n) (genFaces n)).filter
              (fun x => x.1 == i.val + 1 || x.2 == i.val + 1) := by
            apply List.filter_congr
            intro x hx
            have hnb := addedEdges_filter_isBdry (genFaces n) (genSize n) (genSize n) (le_refl _) hsz3 hbnd.2 x hx
            simp [hnb]
          rw [heq]
          exact addedEdges_filter_old (genFaces n) (genSize n) (genSize n) (le_refl _) hbnd.2
            (i.val + 1) (by omega)
        rw [hnb1, hnew2, Nat.zero_add, Nat.cast_add]
        ring
      have hff : (genFaces n).filter (fun f => faceHasV f (i.val + 1) && faceHasV f (i.val + 1)) =
          (genFaces n).filter (fun f => faceHasV f (i.val + 1)) := by
        apply List.filter_congr; intro f _; simp
      rw [hAii, hff]
      simp only [wLap, ↓reduceIte]
      have hdeg := gen_deg_face_eq n (i.val + 1)
      have hdegQ : (2 : ℚ) * (((genFaces n).filter (fun f => faceHasV f (i.val + 1))).length : ℚ) =
          (((genEdges n).filter (fun x => isBdry x && (x.1 == i.val + 1 || x.2 == i.val + 1))).length : ℚ) +
          2 * (((genEdges n).filter (fun x => !isBdry x && (x.1 == i.val + 1 || x.2 == i.val + 1))).length : ℚ) := by
        exact_mod_cast hdeg
      calc
        (((genEdges n).filter (fun x => isBdry x && (x.1 == i.val + 1 || x.2 == i.val + 1))).length : ℚ) * a +
          ((((genEdges n).filter (fun x => !isBdry x && (x.1 == i.val + 1 || x.2 == i.val + 1))).length : ℚ) +
            (((genFaces n).filter (fun f => faceHasV f (i.val + 1))).length : ℚ)) * b -
          (((genFaces n).filter (fun f => faceHasV f (i.val + 1))).length : ℚ) * (b / 3)
          = (((genEdges n).filter (fun x => isBdry x && (x.1 == i.val + 1 || x.2 == i.val + 1))).length : ℚ) * a +
            (((genEdges n).filter (fun x => !isBdry x && (x.1 == i.val + 1 || x.2 == i.val + 1))).length : ℚ) * b +
            (2 * (((genFaces n).filter (fun f => faceHasV f (i.val + 1))).length : ℚ)) * (b / 3) := by ring
        _ = (((genEdges n).filter (fun x => isBdry x && (x.1 == i.val + 1 || x.2 == i.val + 1))).length : ℚ) * a +
            (((genEdges n).filter (fun x => !isBdry x && (x.1 == i.val + 1 || x.2 == i.val + 1))).length : ℚ) * b +
            ((((genEdges n).filter (fun x => isBdry x && (x.1 == i.val + 1 || x.2 == i.val + 1))).length : ℚ) +
            2 * (((genEdges n).filter (fun x => !isBdry x && (x.1 == i.val + 1 || x.2 == i.val + 1))).length : ℚ)) *
            (b / 3) := by rw [hdegQ]
        _ = (((genEdges n).filter (fun x => isBdry x && (x.1 == i.val + 1 || x.2 == i.val + 1))).length : ℚ) * (a + b / 3) +
            (((genEdges n).filter (fun x => !isBdry x && (x.1 == i.val + 1 || x.2 == i.val + 1))).length : ℚ) * (5 * b / 3) := by ring
    · have hne : e (Sum.inl i) ≠ e (Sum.inl j) := fun h => hij (Sum.inl.inj (e.injective h))
      have huv : i.val + 1 ≠ j.val + 1 := fun h => hij (Fin.ext (by omega))
      have hAij : A i j = wLap n a b i j := by
        simp only [A, wLap, hne, hij, ↓reduceIte, he_inl]
        have hnotnew : (min (i.val + 1) (j.val + 1), max (i.val + 1) (j.val + 1)) ∉
            addedEdges (genSize n) (genFaces n) := by
          intro hm
          have := mem_addedEdges_bounds (genFaces n) (genSize n) (genSize n) (le_refl _) hbnd.2 hm
          omega
        have hcont : (genEdges (n + 1)).contains (min (i.val + 1) (j.val + 1), max (i.val + 1) (j.val + 1)) =
            (genEdges n).contains (min (i.val + 1) (j.val + 1), max (i.val + 1) (j.val + 1)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.contains_iff_mem, genEdges_succ, List.mem_append, hnotnew, false_or]
        rw [hcont]
      have hfc : ((genFaces n).filter (fun f => faceHasV f (i.val + 1) && faceHasV f (j.val + 1))).length =
          faceCount (genFaces n) (min (i.val + 1) (j.val + 1), max (i.val + 1) (j.val + 1)) := by
        unfold faceCount
        congr 1
        apply List.filter_congr
        intro f hf
        have hfb := hbnd.2 f hf
        exact faceHasV_and_eq_faceHasEdge f ⟨hfb.1, hfb.2.1⟩ (i.val + 1) (j.val + 1) huv
      rw [hAij, hfc, gen_faceCount]
      simp only [wLap, hij, ↓reduceIte]
      by_cases hmem : (min (i.val + 1) (j.val + 1), max (i.val + 1) (j.val + 1)) ∈ genEdges n
      · have hcont : (genEdges n).contains (min (i.val + 1) (j.val + 1), max (i.val + 1) (j.val + 1)) = true :=
          List.contains_iff_mem.mpr hmem
        simp only [hcont, hmem, ↓reduceIte]
        cases isBdry (min (i.val + 1) (j.val + 1), max (i.val + 1) (j.val + 1))
        · simp; ring
        · simp; ring
      · have hcont : (genEdges n).contains (min (i.val + 1) (j.val + 1), max (i.val + 1) (j.val + 1)) = false := by
          rw [Bool.eq_false_iff]; intro hc; exact hmem (List.contains_iff_mem.mp hc)
        simp only [hcont, hmem, ↓reduceIte, Bool.false_eq_true, Nat.cast_zero, zero_mul, sub_zero]
  rw [hdet_eq, hDdet, hschur]

def expB (n : Nat) : Nat := (3 ^ n - 1) / 2
def exp5 (n : Nat) : Nat := (3 ^ n - 1 - 2 * n) / 4
def exp3 (n : Nat) : Nat := (3 ^ n - 1 + 2 * n) / 4

lemma three_pow_ge_one (n : Nat) : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)

lemma three_pow_ge_two_mul_add_one (n : Nat) : 2 * n + 1 ≤ 3 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

lemma three_pow_add_three_ge_six_mul (n : Nat) : 6 * n ≤ 3 ^ n + 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      have h1 : 6 * (m + 1) ≤ 3 ^ (m + 1) + 3 := ih
      have h2 : 3 ≤ 3 ^ (m + 1) := by
        have := three_pow_ge_two_mul_add_one (m + 1); omega
      rw [pow_succ]
      omega

lemma two_mul_expB (n : Nat) : 2 * expB n = 3 ^ n - 1 := by
  unfold expB
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 := three_pow_ge_one n
    rw [pow_succ]
    omega

lemma four_mul_exp5 (n : Nat) : 4 * exp5 n = 3 ^ n - 1 - 2 * n := by
  unfold exp5
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 := three_pow_ge_two_mul_add_one n
    rw [pow_succ]
    omega

lemma four_mul_exp3 (n : Nat) : 4 * exp3 n = 3 ^ n - 1 + 2 * n := by
  unfold exp3
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 := three_pow_ge_one n
    rw [pow_succ]
    omega

lemma expB_succ (n : Nat) : expB (n + 1) = 3 ^ n + expB n := by
  have h1 := two_mul_expB n
  have h2 := two_mul_expB (n + 1)
  have h3 := three_pow_ge_one n
  rw [pow_succ] at h2
  omega

lemma exp5_succ (n : Nat) : exp5 (n + 1) = exp5 n + expB n := by
  have h1 := four_mul_exp5 n
  have h2 := four_mul_exp5 (n + 1)
  have h3 := two_mul_expB n
  have h4 := three_pow_ge_two_mul_add_one n
  rw [pow_succ] at h2
  omega

lemma exp3_succ_add (n : Nat) : exp3 (n + 1) + expB n = 3 ^ n + exp3 n := by
  have h1 := four_mul_exp3 n
  have h2 := four_mul_exp3 (n + 1)
  have h3 := two_mul_expB n
  have h4 := three_pow_ge_one n
  rw [pow_succ] at h2
  omega

lemma exp3_add_one_eq (n : Nat) : exp3 n + 1 = (3 ^ n + 3 - 6 * n) / 4 + 2 * n := by
  have h1 := four_mul_exp3 n
  have h2 := three_pow_ge_one n
  have h3 := three_pow_add_three_ge_six_mul n
  omega

lemma wLap_det_formula (n : Nat) (a b : ℚ) (hb : b ≠ 0) :
    (wLap n a b).det =
      (3 : ℚ) ^ exp3 n * (5 : ℚ) ^ exp5 n * b ^ expB n * 3 *
        (a + b * ((5 / 3 : ℚ) ^ n - 1) / 2) ^ 2 := by
  induction n generalizing a b with
  | zero =>
    rw [wLap_det_zero]
    simp [exp3, exp5, expB]
  | succ n ih =>
    rw [wLap_det_succ n a b hb]
    have hb' : (5 * b / 3 : ℚ) ≠ 0 := by
      apply div_ne_zero (mul_ne_zero (by norm_num) hb) (by norm_num)
    rw [ih (a + b / 3) (5 * b / 3) hb']
    have hsq : a + b / 3 + 5 * b / 3 * ((5 / 3 : ℚ) ^ n - 1) / 2 =
        a + b * ((5 / 3 : ℚ) ^ (n + 1) - 1) / 2 := by
      rw [pow_succ]
      ring
    rw [hsq]
    have hpow3 : (3 : ℚ) ^ exp3 (n + 1) * (3 : ℚ) ^ expB n = (3 : ℚ) ^ (3 ^ n) * (3 : ℚ) ^ exp3 n := by
      rw [← pow_add, ← pow_add, exp3_succ_add]
    have hpow5 : (5 : ℚ) ^ exp5 (n + 1) = (5 : ℚ) ^ exp5 n * (5 : ℚ) ^ expB n := by
      rw [← pow_add, exp5_succ]
    have hpowb : b ^ expB (n + 1) = b ^ (3 ^ n) * b ^ expB n := by
      rw [← pow_add, expB_succ]
    rw [hpow5, hpowb, mul_pow, div_pow, mul_pow]
    have h3ne : (3 : ℚ) ^ expB n ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h3ne]
    rw [← hpow3]
    ring

lemma cofactor_length (n : Nat) : (cofactor n).length = genSize n - 1 := by
  simp [cofactor, genSize]

lemma cofactor_det_eq_wLap_det (n : Nat) :
    let rows := cofactor n
    let M : Matrix (Fin rows.length) (Fin rows.length) Int :=
      fun i j => ((rows[i.val]?.getD [])[j.val]?.getD 0)
    (M.det : ℚ) = (wLap n 1 1).det := by
  intro rows M
  have hlen : rows.length = genSize n - 1 := cofactor_length n
  let e : Fin rows.length ≃ Fin (genSize n - 1) := finCongr hlen
  have hcast : (M.det : ℚ) = ((Int.castRingHom ℚ).mapMatrix M).det :=
    RingHom.map_det (Int.castRingHom ℚ) M
  rw [hcast, ← Matrix.det_reindex_self e ((Int.castRingHom ℚ).mapMatrix M)]
  congr 1
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, Int.coe_castRingHom]
  have he_i : (e.symm i).val = i.val := rfl
  have he_j : (e.symm j).val = j.val := rfl
  dsimp only [M]
  rw [he_i, he_j]
  dsimp only [rows, cofactor]
  have hi : i.val < ((List.range (generation n).1).drop 1).length := by
    simp only [List.length_drop, List.length_range]; exact i.isLt
  have hj : j.val < ((List.range (generation n).1).drop 1).length := by
    simp only [List.length_drop, List.length_range]; exact j.isLt
  have hget_i : ((List.range (generation n).1).drop 1)[i.val]? = some (i.val + 1) := by
    rw [List.getElem?_eq_getElem hi, List.getElem_drop, List.getElem_range]
    congr 1; omega
  have hget_j : ((List.range (generation n).1).drop 1)[j.val]? = some (j.val + 1) := by
    rw [List.getElem?_eq_getElem hj, List.getElem_drop, List.getElem_range]
    congr 1; omega
  rw [List.getElem?_map, hget_i]
  simp only [Option.map_some, Option.getD_some, List.getElem?_map, hget_j]
  simp only [wLap, genEdges]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, beq_self_eq_true, Int.ofNat_eq_natCast, Int.cast_natCast, mul_one]
    have hpart := list_filter_partition_length (generation n).2.1 isBdry
      (fun x => x.1 == i.val + 1 || x.2 == i.val + 1)
    exact_mod_cast hpart.symm
  · have hne : (i.val + 1 == j.val + 1) = false :=
      beq_false_of_ne (fun h => hij (Fin.ext (by omega)))
    simp only [hij, hne, Bool.false_eq_true, ↓reduceIte, ite_self,
      apply_ite (Int.cast (R := ℚ)), Int.cast_neg, Int.cast_one, Int.cast_zero]

theorem solution : Audit.A2388.claim_1 := by
  intro n
  dsimp only
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [cofactor_det_eq_wLap_det n, wLap_det_formula n 1 1 (by norm_num)]
  simp only [printedFourfold, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
    one_pow, mul_one, one_mul]
  have h3pow : (3 : ℚ) ^ exp3 n * 3 = (3 : ℚ) ^ ((3 ^ n + 3 - 6 * n) / 4) * (3 : ℚ) ^ (2 * n) := by
    rw [← pow_succ, exp3_add_one_eq, pow_add]
  have hdiv : (1 + ((5 / 3 : ℚ) ^ n - 1) / 2) ^ 2 =
      ((3 : ℚ) ^ n + (5 : ℚ) ^ n) ^ 2 / (4 * (3 : ℚ) ^ (2 * n)) := by
    rw [div_pow, show (3 : ℚ) ^ (2 * n) = ((3 : ℚ) ^ n) ^ 2 by rw [← pow_mul, mul_comm]]
    have h3n : (3 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h3n]
    ring
  rw [hdiv]
  have h3_2n : (3 : ℚ) ^ (2 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
  calc
    4 * ((3 : ℚ) ^ exp3 n * (5 : ℚ) ^ exp5 n * 3 *
        (((3 : ℚ) ^ n + (5 : ℚ) ^ n) ^ 2 / (4 * (3 : ℚ) ^ (2 * n))))
      = ((3 : ℚ) ^ exp3 n * 3) * (5 : ℚ) ^ exp5 n *
          (4 * (((3 : ℚ) ^ n + (5 : ℚ) ^ n) ^ 2 / (4 * (3 : ℚ) ^ (2 * n)))) := by ring
    _ = ((3 : ℚ) ^ ((3 ^ n + 3 - 6 * n) / 4) * (3 : ℚ) ^ (2 * n)) * (5 : ℚ) ^ exp5 n *
          (4 * (((3 : ℚ) ^ n + (5 : ℚ) ^ n) ^ 2 / (4 * (3 : ℚ) ^ (2 * n)))) := by rw [h3pow]
    _ = (3 : ℚ) ^ ((3 ^ n + 3 - 6 * n) / 4) * (5 : ℚ) ^ ((3 ^ n - 1 - 2 * n) / 4) *
          ((3 : ℚ) ^ n + (5 : ℚ) ^ n) ^ 2 := by
        unfold exp5
        field_simp [h3_2n]

end Sub.S6173
