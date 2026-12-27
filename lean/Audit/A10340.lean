import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10340

open Finset Filter
open scoped Classical

-- Relabel the finite vertex set by distinct natural numbers. Relations
-- and total colour maps are tested only on the relevant vertices / arcs.
abbrev Vert := Finset ℕ
abbrev Dig := ℕ → ℕ → Prop

def loopsFree (V : Vert) (G : Dig) := ∀ x ∈ V, ¬ G x x
def oriented (V : Vert) (G : Dig) := ∀ x ∈ V, ∀ y ∈ V, G x y → ¬ G y x

noncomputable def arcs (V : Vert) (G : Dig) :=
  (V ×ˢ V).filter (fun e => G e.1 e.2)

-- p 0,...,p d are pairwise different, and d counts edges.
def pathOn (V : Vert) (G : Dig) (d : ℕ) (p : ℕ → ℕ) : Prop :=
  (∀ i ≤ d, p i ∈ V) ∧ (∀ i j, i < j → j ≤ d → p i ≠ p j) ∧
  ∀ i < d, G (p i) (p (i+1))

noncomputable def lg (x : ℝ) := Real.logb 2 x

def acyclic (V : Vert) (G : Dig) : Prop :=
  ∃ h : ℕ → ℕ, ∀ x ∈ V, ∀ y ∈ V, G x y → h x < h y

def pseudo (V : Vert) (G : Dig) (k : ℕ) :=
  ∀ A ⊆ V, ∀ B ⊆ V, Disjoint A B → k ≤ A.card → k ≤ B.card →
    ∃ x ∈ A, ∃ y ∈ B, G x y

variable {V W : Vert} {G H : Dig} {q d t k n : ℕ} {p : ℕ → ℕ}

-- PDF pp.3–5, Lemma 3.3. The density of an oriented graph is below 1/2.
-- [REPAIR] IMPLICIT_GUARD: the proof takes ε n² to be a positive edge count
-- (the denominator uses 1/ε), hence at least 1. Use the entire interval
-- 1 ≤ ε n² ≤ n²/2 of meaningful upper budgets, not only actual densities.
-- This retains the at-most quantifier, including edgeless graphs at every
-- such budget, and all fixed 0 < ε ≤ 1/2 for sufficiently large n.
def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
    1 ≤ ε*(n:ℝ)^2 → ∀ V G, V.card = n → oriented V G → ((arcs V G).card:ℝ) ≤ ε*(n:ℝ)^2 →
    ∃ U ⊆ V, acyclic U G ∧ c*lg n/(ε*lg (1/ε)) ≤ (U.card:ℝ)


-- More generally the obstruction has m actual arcs on m² vertices.
-- The density is exactly ε = 1/m³, so the proposed size is (2c/3)m³
-- even though there are only m² vertices. In particular this does not
-- use a loose upper bound, zero edges or the singularity at ε = 1.
theorem refute_claim_1 : ¬ claim_1 := by
  rintro ⟨c,hc,h⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨k,hk⟩ := exists_nat_gt (2/c)
  let m := max k N + 20
  have mk : k ≤ m := by unfold m; omega
  have mn : N ≤ m := by unfold m; omega
  have m3 : 3 ≤ m := by unfold m; omega
  have hi : m < m^2 := by nlinarith
  have cm : 2 < (m:ℝ)*c := (div_lt_iff₀ hc).mp
    (hk.trans_le (by exact_mod_cast mk))
  have mh : 3 ≤ (m:ℝ) := by exact_mod_cast m3
  have mp : 0 < (m:ℝ) := by linarith
  let V := range (m^2)
  let G : Dig := fun x y => x = m ∧ y < m
  have ori : oriented V G := by
    intro x _ y _ a b
    exact a.2.ne b.1
  have ec : arcs V G = ({m} : Finset ℕ) ×ˢ range m := by
    ext ⟨i,j⟩
    simp only [arcs,V,G,mem_filter,mem_product,mem_range,mem_singleton]
    omega
  let ε : ℝ := 1/(m:ℝ)^3
  have ep : 0 < ε := by unfold ε; positivity
  have eu : ε ≤ 1/2 := by
    unfold ε
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [show (3:ℝ)^3 ≤ (m:ℝ)^3 by gcongr]
  have eb : ε * ((m^2:ℕ):ℝ)^2 = m := by
    unfold ε
    push_cast
    field_simp
  have b : ((arcs V G).card:ℝ) = ε * ((m^2:ℕ):ℝ)^2 := by
    rw [eb]; simp [ec]
  obtain ⟨U,u,_,s⟩ := hN (m^2) (mn.trans hi.le) ε ep eu
    (by rw [eb]; linarith) V G (card_range _) ori b.le
  have small : (U.card : ℝ) ≤ (m:ℝ)^2 := by
    have t := card_le_card u
    simp [V] at t
    exact_mod_cast t
  have lm : 0 < Real.logb 2 (m:ℝ) := Real.logb_pos (by norm_num) (by linarith)
  have bound := s.trans small
  unfold lg ε at bound
  rw [Nat.cast_pow,one_div_one_div,Real.logb_pow,Real.logb_pow] at bound
  push_cast at bound
  rw [div_le_iff₀ (by positivity)] at bound
  field_simp at bound
  nlinarith

-- PDF pp.10–11, Lemma 4.4. The lower bound is signed even for small orders.
-- [REPAIR] SAFE_GENERALIZATION: no large-n assumption beyond a nonempty
-- graph. Also exhibit the exact printed length whenever it is nonnegative.
def claim_2 : Prop :=
  ∀ V G k, V.Nonempty → oriented V G → pseudo V G k →
    (∃ d : ℕ, ∃ p, pathOn V G d p ∧ (V.card : ℤ) - 2*k + 1 ≤ d) ∧
    (0 ≤ (V.card : ℤ) - 2*k + 1 → ∃ d : ℕ, ∃ p, pathOn V G d p ∧
      (d : ℤ) = (V.card : ℤ) - 2*k + 1)

structure SearchState (V : Vert) (G : Dig) (S T : Vert) (m : ℕ) (p : ℕ → ℕ) : Prop where
  finished : S ⊆ V
  waiting : T ⊆ V
  sep : Disjoint S T
  blocked : ∀ x ∈ S, ∀ y ∈ T, ¬G x y
  count : S.card + T.card + m = V.card
  inside : ∀ i < m, p i ∈ V ∧ p i ∉ S ∧ p i ∉ T
  fresh : ∀ i j, i < j → j < m → p i ≠ p j
  link : ∀ i, i+1 < m → G (p i) (p (i+1))

theorem searchCut (δ : ℕ) {S T : Vert} {m : ℕ}
    (state : SearchState V G S T m p) (diff : T.card = S.card+δ) :
    ∃ (A B : Vert) (l : ℕ) (u : ℕ → ℕ), SearchState V G A B l u ∧ A.card = B.card := by
  induction δ generalizing S T m p with
  | zero => exact ⟨S,T,m,p,state,diff.symm⟩
  | succ δ ih =>
    by_cases next : ∃ x ∈ T, ∀ i, i+1 = m → G (p i) x
    · obtain ⟨x,hx,arc⟩ := next
      let u (j : ℕ) := if j < m then p j else x
      have here := state.waiting hx
      have out := disjoint_right.mp state.sep hx
      have cnt := card_erase_of_mem hx
      have size := state.count
      have old (i) (hi : i < m) : u i = p i := ite_eq_left hi
      have last : u m = x := ite_eq_right (by omega)
      apply ih (S:=S) (T:=T.erase x) (m:=m+1) (p:=u) _ (by omega)
      refine ⟨state.finished,(erase_subset _ _).trans state.waiting,
        state.sep.mono_right (erase_subset _ _),?_,by omega,?_,?_,?_⟩
      · exact fun a ha b hb => state.blocked a ha b (mem_erase.mp hb).2
      · intro i hi
        by_cases lt : i < m
        · rw [old i lt]
          obtain ⟨a,b,c⟩ := state.inside i lt
          exact ⟨a,b,fun h => c (mem_erase.mp h).2⟩
        rw [show i = m by omega,last]
        exact ⟨here,out,notMem_erase _ _⟩
      · intro i j ij jm
        rw [old i (by omega)]
        by_cases lt : j < m
        · rw [old j lt]
          exact state.fresh _ _ ij lt
        rw [show j = m by omega,last]
        exact ne_of_mem_of_not_mem hx (state.inside i (by omega)).2.2 |>.symm
      · intro i hi
        rw [old i (by omega)]
        by_cases lt : i+1 < m
        · rw [old _ lt];exact state.link _ lt
        rw [show i+1=m by omega,last]
        exact arc _ (by omega)
    have mp : 0 < m := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
      by_contra! bad
      exact next ⟨x,hx,fun i hi => by omega⟩
    let x := p (m-1)
    obtain ⟨here,out,fresh⟩ := state.inside (m-1) (by omega)
    have cnt : (insert x S).card = S.card+1 := card_insert_of_notMem out
    have size := state.count
    apply ih (S:=insert x S) (T:=T) (m:=m-1) (p:=p) _ (by omega)
    refine ⟨insert_subset here state.finished,state.waiting,?_,?_,by omega,?_,?_,?_⟩
    · exact disjoint_insert_left.mpr ⟨fresh,state.sep⟩
    · intro a ha b hb
      rcases mem_insert.mp ha with rfl|h
      · intro e
        apply next
        refine ⟨b,hb,?_⟩
        intro i hi
        rw [show i=m-1 by omega]
        exact e
      exact state.blocked _ h _ hb
    · intro i hi
      obtain ⟨a,b,c⟩ := state.inside i (by omega)
      exact ⟨a,fun h => b ((mem_insert.mp h).resolve_left (state.fresh _ (m-1) hi (by omega))),c⟩
    · exact fun i j ij jm => state.fresh _ _ ij (by omega)
    exact fun i hi => state.link _ (by omega)

theorem longPath (h : V.Nonempty) (ps : pseudo V G k) :
    ∃ d : ℕ, (V.card : ℤ) - 2*k + 1 ≤ d ∧ ∃ p, pathOn V G d p := by
  have init : SearchState V G ∅ V 0 (fun _ => 0) := by
    constructor <;> simp
  obtain ⟨A,B,l,u,hf,same⟩ := searchCut V.card init (by simp)
  have small : A.card < k := by
    by_contra! big
    obtain ⟨x,hx,y,hy,e⟩ := ps A hf.finished B hf.waiting hf.sep big (by omega)
    exact hf.blocked x hx y hy e
  have count := hf.count
  by_cases pos : 0 < l
  · exact ⟨l-1,by omega,u,fun i hi => (hf.inside i (by omega)).1,
      fun i j ij jl => hf.fresh i j ij (by omega),fun i hi => hf.link i (by omega)⟩
  obtain ⟨v,hv⟩ := h
  exact ⟨0,by omega,fun _ => v,fun _ _ => hv,by intros;omega,by intros;omega⟩

theorem prove_claim_2 : claim_2 := by
  intro V G k h _ ps
  obtain ⟨d,b,p,a,f,r⟩ := longPath h ps
  refine ⟨⟨d,p,⟨a,f,r⟩,b⟩,?_⟩
  intro e
  refine ⟨((V.card : ℤ) - 2*k + 1).toNat,p,?_,Int.toNat_of_nonneg e⟩
  exact ⟨fun i u => a i (by omega), fun i j q u => f i j q (by omega),
    fun i u => r i (by omega)⟩

end Audit.A10340
