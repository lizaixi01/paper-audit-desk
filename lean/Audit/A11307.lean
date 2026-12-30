import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Rev

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11307

open SimpleGraph
open scoped Classical

noncomputable def ecVertex {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  Finset.univ.sup (fun u => G.dist v u)

noncomputable def ecSum {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ v, ecVertex G v

noncomputable def ecMean {V : Type} [Fintype V] (G : SimpleGraph V) : ℚ :=
  (ecSum G : ℚ) / Fintype.card V

-- Path vertices run from 0 to D. All s extra leaves are joined to vertex 1.
def broomRel {D s : ℕ} : (Fin (D+1) ⊕ Fin s) → (Fin (D+1) ⊕ Fin s) → Prop
  | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .inl i, .inr _ => i.val = 1
  | .inr _, .inl j => j.val = 1
  | .inr _, .inr _ => False

def broom (D s : ℕ) : SimpleGraph (Fin (D+1) ⊕ Fin s) where
  Adj := broomRel
  symm := ⟨by
    intro u v
    cases u <;> cases v <;> simp only [broomRel] <;> tauto⟩
  loopless := ⟨by
    intro u
    cases u <;> simp [broomRel]⟩

def claim_1 : Prop :=
  ∀ (n Δ : ℕ), 3 ≤ Δ → Δ ≤ n - 2 →
    ∀ T : SimpleGraph (Fin n), T.IsTree → T.maxDegree = Δ →
      ¬ Nonempty (T ≃g broom (n - Δ + 1) (Δ - 2)) →
        ecMean T < ecMean (broom (n - Δ + 1) (Δ - 2))

variable {n d Δ : ℕ} {T : SimpleGraph (Fin n)} {p : ℕ → Fin n}

def rail (p : ℕ → Fin n) (d : ℕ) : Finset (Fin n) :=
  (Finset.range (d+1)).image p

def ecUpper (n d : ℕ) : ℕ :=
  (∑ i ∈ Finset.range (d+1), max i (d-i)) + (n-d-1)*d

structure EcSpine (T : SimpleGraph (Fin n)) (d : ℕ) (p : ℕ → Fin n) : Prop where
  step : ∀ i, i < d → T.Adj (p i) (p (i+1))
  root : ∀ i, i ≤ d → T.dist (p 0) (p i) = i
  levels : ∀ u v, T.Adj u v →
    T.dist (p 0) u + 1 = T.dist (p 0) v ∨ T.dist (p 0) v + 1 = T.dist (p 0) u
  cap : ∀ x, ecVertex T x ≤ d
  along : ∀ i, i ≤ d → ecVertex T (p i) ≤ max i (d-i)

theorem EcSpine.railInj (h : EcSpine T d p) :
    Set.InjOn p ↑(Finset.range (d+1)) := by
  intro i hi j hj he
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  calc
    i = T.dist (p 0) (p i) := (h.root i (by omega)).symm
    _ = T.dist (p 0) (p j) := by rw [he]
    _ = j := h.root j (by omega)

theorem EcSpine.railCard (h : EcSpine T d p) : (rail p d).card = d+1 := by
  unfold rail
  rw [Finset.card_image_of_injOn h.railInj, Finset.card_range]

-- A neighbour no farther from the root must be the predecessor on the unique path.
private theorem ecSpineParent (ht : T.IsTree) {x u v : Fin n} {w : T.Walk x u}
    (hw : w.IsPath) (huv : T.Adj u v) (hle : T.dist x v ≤ T.dist x u) :
    v = w.penultimate := by
  apply ht.isAcyclic.eq_penultimate_of_adj_end hw huv
  by_contra hv
  obtain ⟨q, hq, hlen⟩ := ht.connected.exists_path_of_dist x v
  have hu := ht.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hw huv.symm hv
  rw [ht.isAcyclic.path_concat hw hq huv hu, w.length_concat] at hlen
  have := SimpleGraph.dist_le w
  omega

-- Among any violations choose one with maximal value. Both neighbours would
-- have to be no higher, since the proposed bound changes by at most one.
private theorem ecSpineBound (f : ℕ → ℕ) (hcap : ∀ j, f j ≤ d)
    (hpeak : ∀ j, j + 2 ≤ d → f j ≤ f (j+1) → f (j+2) ≤ f (j+1) → False)
    (i : ℕ) (hi : i ≤ d) : f i ≤ max i (d-i) := by
  by_contra h
  let s := (Finset.range (d+1)).filter fun j => max j (d-j) < f j
  have hmem : ∀ j, j ∈ s ↔ j ≤ d ∧ max j (d-j) < f j := by
    intro j
    simp only [s, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  have hne : s.Nonempty := ⟨i, (hmem i).mpr ⟨hi, lt_of_not_ge h⟩⟩
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image s f hne
  have hj' := (hmem j).mp hj
  have hjd := hcap j
  cases j with
  | zero => omega
  | succ j =>
    apply hpeak j (by omega)
    · by_contra hl
      exact hl (hm j ((hmem j).mpr (by omega)))
    · by_contra hr
      exact hr (hm (j+2) ((hmem (j+2)).mpr (by omega)))

theorem findSpine (ht : T.IsTree) : ∃ (k : ℕ) (q : ℕ → Fin n), EcSpine T k q := by
  have : Nonempty (Fin n) := ht.connected.nonempty
  have hcap : ∀ x y, T.dist x y ≤ T.diam :=
    fun _ _ => dist_le_diam (connected_iff_ediam_ne_top.mp ht.connected)
  obtain ⟨u, v, huv⟩ := exists_dist_eq_diam (G := T)
  obtain ⟨w, hw⟩ := ht.connected.exists_walk_length_eq_dist u v
  have hstep : ∀ i, i < T.diam → T.Adj (w.getVert i) (w.getVert (i+1)) :=
    fun i hi => w.adj_getVert_succ (i := i) (by omega)
  have hroot : ∀ i, i ≤ T.diam → T.dist (w.getVert 0) (w.getVert i) = i := by
    intro i hi
    rw [w.getVert_zero]
    have ha := SimpleGraph.dist_le (w.take i)
    rw [w.take_length, inf_eq_left.mpr (by omega)] at ha
    have hb := SimpleGraph.dist_le (w.drop i)
    rw [w.drop_length] at hb
    have hc := ht.connected.dist_triangle (u := u) (v := w.getVert i) (w := v)
    omega
  refine ⟨T.diam, w.getVert, hstep, hroot, ?_, ?_, ?_⟩
  · intro a b hab
    rcases ht.dist_eq_dist_add_one_of_adj (w.getVert 0) hab with h | h
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  · intro x
    exact Finset.sup_le_iff.mpr fun y _ => hcap x y
  · intro i hi
    apply Finset.sup_le_iff.mpr
    intro x _
    rw [SimpleGraph.dist_comm]
    refine ecSpineBound (fun j => T.dist x (w.getVert j)) (fun _ => hcap _ _) ?_ i hi
    intro j hj hl hr
    obtain ⟨q, hq, _⟩ := ht.connected.exists_path_of_dist x (w.getVert (j+1))
    have el := ecSpineParent ht hq (hstep j (by omega)).symm hl
    have er := ecSpineParent ht hq (hstep (j+1) hj) hr
    have he := congrArg (T.dist (w.getVert 0)) (el.trans er.symm)
    rw [hroot j (by omega), hroot (j+2) hj] at he
    omega

theorem ecSumUpper (sp : EcSpine T d p) : ecSum T ≤ ecUpper n d ∧
    (ecSum T = ecUpper n d → ∀ y, y ∉ rail p d → ecVertex T y = d) := by
  have hrail : (∑ y ∈ rail p d, ecVertex T y) ≤
      ∑ i ∈ Finset.range (d+1), max i (d-i) := by
    rw [rail, Finset.sum_image sp.railInj]
    exact Finset.sum_le_sum fun i hi => sp.along i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hcap : ∀ y ∈ (rail p d)ᶜ, ecVertex T y ≤ d := fun y _ => sp.cap y
  have hout : (∑ y ∈ (rail p d)ᶜ, ecVertex T y) ≤ ∑ _y ∈ (rail p d)ᶜ, d :=
    Finset.sum_le_sum hcap
  have hsize : (∑ _y ∈ (rail p d)ᶜ, d) = (n-d-1)*d := by
    rw [Finset.sum_const, smul_eq_mul, Finset.card_compl, Fintype.card_fin, sp.railCard,
      Nat.sub_sub]
  rw [ecSum, ← Finset.sum_add_sum_compl (rail p d), ecUpper, ← hsize]
  refine ⟨Nat.add_le_add hrail hout, ?_⟩
  intro he y hy
  have heq : (∑ x ∈ (rail p d)ᶜ, ecVertex T x) = ∑ _x ∈ (rail p d)ᶜ, d := by omega
  exact (Finset.sum_eq_sum_iff_of_le hcap).mp heq y (Finset.mem_compl.mpr hy)

theorem ecStrict {D : ℕ} (hd : d < D) (hD : D < n) : ecUpper n d < ecUpper n D := by
  have hstep : ∀ k : ℕ, k+1 < n → ecUpper n k < ecUpper n (k+1) := by
    intro k hk
    have htail : (k+1) + (n-(k+1)-1)*(k+1) = (n-k-1)*(k+1) := by
      rw [Nat.add_comm, ← Nat.succ_mul, show (n-(k+1)-1).succ = n-k-1 by omega]
    unfold ecUpper
    rw [Finset.sum_range_succ _ (k+1), Nat.sub_self, max_eq_left (Nat.zero_le _),
      Nat.add_assoc, htail]
    apply Nat.add_lt_add_of_le_of_lt
    · exact Finset.sum_le_sum fun i _ =>
        max_le_max le_rfl (Nat.sub_le_sub_right (Nat.le_succ k) i)
    · exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self k) (by omega)
  induction D with
  | zero => omega
  | succ D ih =>
    by_cases he : d = D
    · subst D
      exact hstep d hD
    · exact lt_trans (ih (by omega) (by omega)) (hstep D hD)

theorem ecDegree (sp : EcSpine T d p) (ht : T.IsTree) (hmax : T.maxDegree = Δ)
    (hΔ : 3 ≤ Δ) (hn : Δ ≤ n - 2) :
    d ≤ n - Δ + 1 ∧ (d = n - Δ + 1 →
      ∃ r, 0 < r ∧ r < d ∧ ∀ y, y ∉ rail p d → T.Adj (p r) y) := by
  have := ht.connected.nonempty
  obtain ⟨w, hw⟩ := T.exists_maximal_degree_vertex
  let r := T.dist (p 0) w
  -- The only possible path neighbours are one level above or below w.
  have indexOf : ∀ y ∈ T.neighborFinset w ∩ rail p d,
      ∃ i, i ≤ d ∧ p i = y ∧ (r + 1 = i ∨ i + 1 = r) := by
    intro y hy
    obtain ⟨ha, hp⟩ := Finset.mem_inter.mp hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have hid := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have h := sp.levels w (p i) ((T.mem_neighborFinset w _).mp ha)
    rw [sp.root i hid] at h
    exact ⟨i, hid, rfl, h⟩
  have htwo : (T.neighborFinset w ∩ rail p d).card ≤ 2 := by
    have hs : T.neighborFinset w ∩ rail p d ⊆ {p (r-1), p (r+1)} := by
      intro y hy
      obtain ⟨i, _, rfl, hi⟩ := indexOf y hy
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hi with hi | hi
      · exact Or.inr (congrArg p hi.symm)
      · exact Or.inl (congrArg p (by omega))
    exact (Finset.card_le_card hs).trans Finset.card_le_two
  have hcount := Finset.card_union_add_card_inter (T.neighborFinset w) (rail p d)
  rw [T.card_neighborFinset_eq_degree w, ← hw, hmax, sp.railCard] at hcount
  have hsize := (T.neighborFinset w ∪ rail p d).card_le_univ
  rw [Fintype.card_fin] at hsize
  have hle : Δ ≤ n := hn.trans (Nat.sub_le n 2)
  have hslots : Δ - 2 + (d+1) ≤ n := by
    have hsplit := Nat.sub_add_cancel (le_trans (show 2 ≤ 3 by decide) hΔ)
    rw [← hsplit] at hcount
    omega
  refine ⟨by omega, ?_⟩
  intro heq
  have hd : d + Δ = n + 1 := by
    rw [heq, Nat.add_right_comm, Nat.sub_add_cancel hle]
  -- Equality forces both full coverage and two distinct path neighbours.
  have hcover : T.neighborFinset w ∪ rail p d = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_fin]
    omega
  have hpair : 1 < (T.neighborFinset w ∩ rail p d).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hpair
  obtain ⟨i, hi, rfl, hri⟩ := indexOf a ha
  obtain ⟨j, hj, rfl, hrj⟩ := indexOf b hb
  have hij : i ≠ j := fun e => hab (congrArg p e)
  have hwall (y : Fin n) : y ∈ T.neighborFinset w ∨ y ∈ rail p d :=
    Finset.mem_union.mp (hcover.symm ▸ Finset.mem_univ y)
  have hwpath := (hwall w).resolve_left (T.notMem_neighborFinset_self w)
  obtain ⟨k, hk, hkw⟩ := Finset.mem_image.mp hwpath
  have hrw : p r = w := by
    have hr : r = k := by
      unfold r
      rw [← hkw, sp.root k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    exact (congrArg p hr).trans hkw
  refine ⟨r, by omega, by omega, ?_⟩
  intro y hy
  rw [hrw]
  exact (T.mem_neighborFinset w y).mp ((hwall y).resolve_right hy)

theorem ecConnected (D s : ℕ) (hd : 1 ≤ D) : (broom D s).Connected := by
  have line : ∀ (i : ℕ) (hi : i < D+1),
      (broom D s).Reachable (.inl 0) (.inl ⟨i, hi⟩) := by
    intro i
    induction i with
    | zero => exact fun _ => Reachable.rfl
    | succ i ih =>
      intro hi
      have step : (broom D s).Adj (.inl ⟨i, by omega⟩) (.inl ⟨i+1, hi⟩) :=
        Or.inl rfl
      exact (ih (by omega)).trans step.reachable
  have reach : ∀ v, (broom D s).Reachable (.inl 0) v := by
    rintro (i | j)
    · exact line i.val i.isLt
    · have step : (broom D s).Adj (.inl ⟨1, by omega⟩) (.inr j) := rfl
      exact (line 1 (by omega)).trans step.reachable
  exact { preconnected := fun u v => (reach u).symm.trans (reach v)
          nonempty := ⟨.inl 0⟩ }

private def ecBrushCoord {D s : ℕ} : Fin (D+1) ⊕ Fin s → ℕ
  | .inl i => i.val
  | .inr _ => 0

private theorem ecBrushEdge {D s : ℕ} {u v : Fin (D+1) ⊕ Fin s}
    (h : (broom D s).Adj u v) :
    ecBrushCoord u ≤ ecBrushCoord v + 1 ∧ ecBrushCoord v ≤ ecBrushCoord u + 1 := by
  change broomRel u v at h
  cases u <;> cases v <;> simp only [broomRel, ecBrushCoord] at h ⊢ <;> omega

private theorem ecBrushWalk {D s : ℕ} {u v : Fin (D+1) ⊕ Fin s}
    (q : (broom D s).Walk u v) :
    ecBrushCoord u ≤ ecBrushCoord v + q.length ∧
    ecBrushCoord v ≤ ecBrushCoord u + q.length := by
  induction q with
  | nil => simp
  | cons h q ih =>
    have edge := ecBrushEdge h
    rw [Walk.length_cons]
    omega

theorem ecBrush (D s : ℕ) (hd : 1 ≤ D) :
    ecUpper (D+1+s) D ≤ ecSum (broom D s) := by
  have bound (u v : Fin (D+1) ⊕ Fin s) :
      ecBrushCoord u ≤ ecBrushCoord v + ecVertex (broom D s) u ∧
      ecBrushCoord v ≤ ecBrushCoord u + ecVertex (broom D s) u := by
    obtain ⟨q, _, hq⟩ := (ecConnected D s hd).exists_path_of_dist u v
    have walk := ecBrushWalk q
    have h : (broom D s).dist u v ≤ ecVertex (broom D s) u :=
      Finset.le_sup (f := fun w => (broom D s).dist u w) (Finset.mem_univ v)
    omega
  have lower (u : Fin (D+1) ⊕ Fin s) :
      max (ecBrushCoord u) (D - ecBrushCoord u) ≤ ecVertex (broom D s) u := by
    have h₀ := (bound u (.inl ⟨0, by omega⟩)).1
    have hD := (bound u (.inl ⟨D, by omega⟩)).2
    change ecBrushCoord u ≤ 0 + ecVertex (broom D s) u at h₀
    change D ≤ ecBrushCoord u + ecVertex (broom D s) u at hD
    omega
  unfold ecUpper ecSum
  rw [Finset.sum_range, Fintype.sum_sum_type, show D+1+s-D-1 = s by omega]
  apply Nat.add_le_add
  · exact Finset.sum_le_sum fun i _ => lower (.inl i)
  · have hc : s * D = ∑ _ : Fin s, D := by simp
    rw [hc]
    exact Finset.sum_le_sum fun j _ => by simpa [ecBrushCoord] using lower (.inr j)

-- Keep the spine or reverse it so that broom vertex 1 lands at position r.
theorem ecIsoOrder {r : ℕ} (hd : 1 ≤ d) (hr : r = 1 ∨ r = d-1) :
    ∃ σ : Equiv.Perm (Fin (d+1)),
      (∀ i j : Fin (d+1), i.val + 1 = j.val →
        (σ i).val + 1 = (σ j).val ∨ (σ j).val + 1 = (σ i).val) ∧
      (σ ⟨1, by omega⟩).val = r := by
  rcases hr with hr | hr
  · exact ⟨Equiv.refl _, fun _ _ h => Or.inl h, hr.symm⟩
  · refine ⟨Fin.revPerm, ?_, ?_⟩
    · intro i j hij
      right
      change j.rev.val + 1 = i.rev.val
      rw [Fin.val_rev, Fin.val_rev]
      omega
    · change (⟨1, by omega⟩ : Fin (d+1)).rev.val = r
      rw [Fin.val_rev]
      change d + 1 - (1 + 1) = r
      omega

-- Extend the ordered path to all vertices by matching the two complements.
theorem ecIsoNumbering (sp : EcSpine T d p) {s : ℕ} (hn : n = d+1+s)
    (σ : Equiv.Perm (Fin (d+1))) :
    ∃ f : (Fin (d+1) ⊕ Fin s) ≃ Fin n,
      (∀ i, f (.inl i) = p (σ i).val) ∧ (∀ j, f (.inr j) ∉ rail p d) := by
  let u : Fin (d+1) → {x // x ∈ rail p d} := fun i =>
    ⟨p i.val, Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩⟩
  have hu : Function.Bijective u := by
    constructor
    · intro i j hij
      exact Fin.ext (sp.railInj (Finset.mem_range.mpr i.isLt)
        (Finset.mem_range.mpr j.isLt) (congrArg Subtype.val hij))
    · intro y
      obtain ⟨i, hi, hy⟩ := Finset.mem_image.mp y.property
      exact ⟨⟨i, Finset.mem_range.mp hi⟩, Subtype.ext hy⟩
  let a := Equiv.ofBijective u hu
  have hc : Fintype.card (Fin s) = Fintype.card {x // x ∉ rail p d} := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ rail p d), ← Fintype.card_congr a,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega
  let b := Fintype.equivOfCardEq hc
  exact ⟨(Equiv.sumCongr (σ.trans a) b).trans (Equiv.sumCompl (fun x => x ∈ rail p d)),
    fun _ => rfl, fun j => (b j).property⟩

theorem ecIso (sp : EcSpine T d p) (ht : T.IsTree) {s r : ℕ} (hn : n = d+1+s)
    (hd : 1 ≤ d) (hconn : (broom d s).Connected) (hr : r = 1 ∨ r = d-1)
    (hjoin : ∀ y, y ∉ rail p d → T.Adj (p r) y) : Nonempty (T ≃g broom d s) := by
  obtain ⟨σ, hstep, hcenter⟩ := ecIsoOrder hd hr
  obtain ⟨f, hp, hout⟩ := ecIsoNumbering sp hn σ
  have hpath (i j : Fin (d+1)) (hij : i.val + 1 = j.val) :
      T.Adj (f (.inl i)) (f (.inl j)) := by
    rw [hp, hp]
    rcases hstep i j hij with h | h
    · rw [← h]
      exact sp.step _ (by omega)
    · rw [← h]
      exact (sp.step _ (by omega)).symm
  have hleaf (i : Fin (d+1)) (j : Fin s) (hi : i.val = 1) :
      T.Adj (f (.inl i)) (f (.inr j)) := by
    have he : i = ⟨1, by omega⟩ := Fin.ext hi
    rw [hp, he, hcenter]
    exact hjoin _ (hout j)
  have hsub : (broom d s).map f ≤ T := by
    rintro u v ⟨_, x, y, hxy, rfl, rfl⟩
    cases x with
    | inl i =>
      cases y with
      | inl j => exact Or.elim hxy (hpath i j) (fun h => (hpath j i h).symm)
      | inr j => exact hleaf i j hxy
    | inr i =>
      cases y with
      | inl j => exact (hleaf j i hxy).symm
      | inr _ => exact False.elim hxy
  have hm := (Iso.map f (broom d s)).connected_iff.mp hconn
  rw [← (isTree_iff_minimal_connected.mp ht).eq_of_le hm hsub]
  exact ⟨(Iso.map f (broom d s)).symm⟩

theorem ecJoinAtEnd (sp : EcSpine T d p) (ht : T.IsTree)
    (hsize : d + 1 < n) (heq : ecSum T = ecUpper n d)
    {r : ℕ} (hr : 0 < r) (hrd : r < d)
    (hj : ∀ y, y ∉ rail p d → T.Adj (p r) y) : r = 1 ∨ r = d - 1 := by
  have hpos : 0 < ((rail p d)ᶜ).card := by
    rw [Finset.card_compl, Fintype.card_fin, sp.railCard]
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  have hy' := Finset.mem_compl.mp hy
  have hfull := (ecSumUpper sp).2 heq y hy'
  have hnear : ecVertex T y ≤ 1 + ecVertex T (p r) := by
    refine Finset.sup_le fun z _ => ?_
    calc
      T.dist y z ≤ T.dist y (p r) + T.dist (p r) z := ht.connected.dist_triangle
      _ ≤ 1 + ecVertex T (p r) := by
        rw [dist_eq_one_iff_adj.mpr (hj y hy').symm]
        exact Nat.add_le_add_left (Finset.le_sup (f := fun v => T.dist (p r) v)
          (Finset.mem_univ z)) _
  have hrbound := sp.along r hrd.le
  omega

theorem prove_claim_1 : claim_1 := by
  intro n Δ hΔ hn T ht hmax hne
  have hD : 1 ≤ n - Δ + 1 := Nat.succ_pos _
  have hn' : n = (n - Δ + 1) + 1 + (Δ - 2) := by omega
  have hDlt : (n - Δ + 1) + 1 < n := by omega
  have hnp : 0 < n := by omega
  obtain ⟨d, p, sp⟩ := findSpine ht
  obtain ⟨hd, he⟩ := ecDegree sp ht hmax hΔ hn
  have hsum : ecSum T < ecUpper n (n - Δ + 1) := by
    rcases hd.eq_or_lt with h | h
    · subst d
      apply lt_of_le_of_ne (ecSumUpper sp).1
      intro hsum
      obtain ⟨r, hr, hrd, hj⟩ := he rfl
      have hside := ecJoinAtEnd sp ht hDlt hsum hr hrd hj
      exact hne (ecIso sp ht hn' hD (ecConnected _ _ hD) hside hj)
    · exact lt_of_le_of_lt (ecSumUpper sp).1 (ecStrict h (Nat.lt_of_succ_lt hDlt))
  have hb := ecBrush (n - Δ + 1) (Δ - 2) hD
  rw [← hn'] at hb
  have hlt := lt_of_lt_of_le hsum hb
  have hcard : Fintype.card (Fin (n - Δ + 1 + 1) ⊕ Fin (Δ - 2)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact hn'.symm
  unfold ecMean
  rw [Fintype.card_fin, hcard]
  exact div_lt_div_of_pos_right (by exact_mod_cast hlt) (by exact_mod_cast hnp)

end Audit.A11307
