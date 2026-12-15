import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s45

structure UltrafilterOn.{u} (G : Type u) where
  mem : Set G → Prop
  inter : ∀ {A B : Set G}, mem A → mem B → mem (A ∩ B)
  mono : ∀ {A B : Set G}, mem A → A ⊆ B → mem B
  decide : ∀ A : Set G, mem A ∨ mem (Set.univ \ A)
  limit : (G → ℂ) → ℂ
  limit_mem : ∀ f : G → ℂ, mem {x | f x = limit f}

def BetaG.{u} (G : Type u) : Type u := UltrafilterOn G

def IsNonPrincipal {G : Type*} (p : UltrafilterOn G) : Prop :=
  ∀ g : G, ¬ p.mem {g}

structure FolnerSequence (G : Type*) where
  toFun : Nat → Finset G
  nonempty : ∀ n : Nat, (toFun n).Nonempty

noncomputable def rightTranslate {G : Type*} [Group G] (Φ : FolnerSequence G) (g : G)
    (n : Nat) : Finset G :=
  (Φ.toFun n).map ⟨fun x => x * g, fun a b h => mul_right_cancel h⟩

noncomputable def leftTranslate {G : Type*} [Group G] (Φ : FolnerSequence G) (g : G)
    (n : Nat) : Finset G :=
  (Φ.toFun n).map ⟨fun x => g * x, fun a b h => mul_left_cancel h⟩

noncomputable def symmDiffFinset {G : Type*} (s t : Finset G) : Finset G := by
  classical
  exact (s \ t) ∪ (t \ s)

noncomputable def ratio {G : Type*} (s t : Finset G) : ℝ :=
  (s.card : ℝ) / (t.card : ℝ)

def IsTwoSidedFolner {G : Type*} [Group G] (Φ : FolnerSequence G) : Prop :=
  ∀ g : G,
    Filter.Tendsto
        (fun n => ratio (symmDiffFinset (rightTranslate Φ g n) (Φ.toFun n))
          (Φ.toFun n))
        Filter.atTop (nhds 0) ∧
    Filter.Tendsto
        (fun n => ratio (symmDiffFinset (leftTranslate Φ g n) (Φ.toFun n))
          (Φ.toFun n))
        Filter.atTop (nhds 0)

def IsSubsequence {G : Type*} (Ψ Φ : FolnerSequence G) : Prop :=
  ∃ k : Nat → Nat, StrictMono k ∧
    ∀ n : Nat, Ψ.toFun n = Φ.toFun (k n)

noncomputable def indicator {G : Type*} (A : Set G) (x : G) : ℂ :=
  Set.indicator A (1 : G → ℂ) x

noncomputable def relativeRatio {G : Type*} (Φ : FolnerSequence G) (A : Set G) (n : Nat) : ℝ :=
  (∑ x ∈ Φ.toFun n, (Set.indicator A (1 : G → ℝ) x)) /
    ((Φ.toFun n).card : ℝ)

def HasDensity {G : Type*} (Φ : FolnerSequence G) (A : Set G) : Prop :=
  ∃ r : ℝ, Filter.Tendsto (relativeRatio Φ A) Filter.atTop (nhds r)

noncomputable def innerRatio {G : Type*} (Φ : FolnerSequence G) (f h : G → ℂ) (n : Nat) : ℂ :=
  (∑ x ∈ Φ.toFun n, f x * starRingEnd ℂ (h x)) /
    ((Φ.toFun n).card : ℂ)

noncomputable def innerValue {G : Type*} (Ψ : FolnerSequence G) (f h : G → ℂ) : ℂ := by
  classical
  exact if q : ∃ z : ℂ, Filter.Tendsto (innerRatio Ψ f h) Filter.atTop (nhds z) then
    Classical.choose q
  else 0

def HasInnerProduct {G : Type*} (Ψ : FolnerSequence G) (f h : G → ℂ) : Prop :=
  ∃ z : ℂ, Filter.Tendsto (innerRatio Ψ f h) Filter.atTop (nhds z)

noncomputable def shiftIndicator {G : Type*} [Group G] (A : Set G) (g : G) : G → ℂ :=
  fun x => indicator A (x * g)

noncomputable def shiftIndicatorUltrafilter {G : Type*} [Group G] (A : Set G)
    (p : UltrafilterOn G) : G → ℂ :=
  fun x => p.limit (fun g => indicator A (x * g))

noncomputable def constantOne (G : Type*) : G → ℂ :=
  fun _ => 1

def claim_1 : Prop :=
  ∀ (G : Type*) [Group G] [Countable G],
    (∃ Φ : FolnerSequence G, IsTwoSidedFolner Φ) →
    ∀ (A : Set G) (Φ : FolnerSequence G),
      IsTwoSidedFolner Φ →
      HasDensity Φ A →
      ∀ ε : ℝ, 0 < ε →
        ∃ (Ψ : FolnerSequence G) (p : BetaG G),
          IsSubsequence Ψ Φ ∧
          IsNonPrincipal p ∧
          (∀ g : G,
            HasInnerProduct Ψ (shiftIndicator A g)
              (shiftIndicatorUltrafilter A p)) ∧
          (p.limit (fun g =>
            innerValue Ψ (shiftIndicator A g)
              (shiftIndicatorUltrafilter A p))).re ≥
            (innerValue Ψ (constantOne G) (indicator A)).re ^ 2 - ε

end Audit.A3307s45
