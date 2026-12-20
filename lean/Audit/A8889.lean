import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8889

open Finset
abbrev V30 (n : ℕ) := Fin n → ℝ

noncomputable def mass30 {n : ℕ} (x : V30 n) : ℝ := ∑ i, x i ^ 2

noncomputable def q30 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ) (x : V30 n) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j then a * x i ^ 2 + (1-a) * x i * x j else 0

def pair30 {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : Prop :=
  G.Adj i j ∧ (∀ k, G.Adj i k → k = j) ∧ (∀ k, G.Adj j k → k = i)

def lower30 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a t : ℝ) : Prop :=
  ∀ x : V30 n, t * mass30 x ≤ q30 G a x

def hit30 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a t : ℝ) : Prop :=
  ∃ x : V30 n, x ≠ 0 ∧ t * mass30 x = q30 G a x

def noIso30 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := ∀ i, ∃ j, G.Adj i j

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    noIso30 G → ∀ a : ℝ, 1/2 < a → a < 1 →
      lower30 G a (2*a-1) ∧ (hit30 G a (2*a-1) ↔ ∃ i j, pair30 G i j)

theorem gap30 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hg : noIso30 G) (a : ℝ) (ha : 1/2 < a) (hb : a < 1) (x : V30 n) :
    (2*a-1) * mass30 x ≤ q30 G a x ∧
    ((2*a-1)*mass30 x = q30 G a x → ∀ i j, G.Adj i j →
      x i + x j = 0 ∧ (x i ≠ 0 → ∀ k, G.Adj i k → k = j)) := by
  let b (i : Fin n) := (2*a-1) * x i ^ 2
  let f (i j : Fin n) := if G.Adj i j then b i + (1-a)/2 * (x i+x j)^2 else 0
  let d (i j : Fin n) := f i j - (if G.Adj i j then a*x i^2+(1-a)*x i*x j else 0)
  have anti (i j : Fin n) : d i j + d j i = 0 := by
    by_cases h : G.Adj i j
    · simp only [d, f, b, ite_eq_left h, ite_eq_left h.symm]
      ring
    · have h' : ¬ G.Adj j i := fun u => h u.symm
      simp [d, f, h, h']
  have eq : (∑ i, ∑ j, f i j) = q30 G a x := by
    have zero : (∑ i, ∑ j, (d i j + d j i)) = 0 := by simp [anti]
    simp only [sum_add_distrib] at zero
    rw [sum_comm (f := fun i j => d j i)] at zero
    simp only [d, sum_sub_distrib] at zero
    unfold q30
    linarith only [zero]
  have pa : 0 < 2*a-1 := by linarith
  have pb : 0 < (1-a)/2 := by linarith
  have nonneg (i j : Fin n) : 0 ≤ f i j := by
    unfold f b
    split <;> positivity
  have edge (i j : Fin n) (hij : G.Adj i j) : b i ≤ f i j := by
    simp only [f, ite_eq_left hij]
    exact le_add_of_nonneg_right (mul_nonneg pb.le (sq_nonneg _))
  have row (i : Fin n) : b i ≤ ∑ j, f i j := by
    obtain ⟨j,hj⟩ := hg i
    exact (edge i j hj).trans (single_le_sum (f := f i) (fun k _ => nonneg i k) (mem_univ j))
  rw [← eq, mass30, mul_sum]
  refine ⟨sum_le_sum fun i _ => row i, ?_⟩
  intro he i j hij
  have hz : (∑ u, ((∑ v, f u v) - b u)) = 0 := by
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr he.symm
  have ri := (sum_eq_zero_iff_of_nonneg (fun u _ => sub_nonneg.mpr (row u))).mp hz i (mem_univ i)
  have r := sub_eq_zero.mp ri
  have le : f i j ≤ b i := (single_le_sum (f := f i) (fun k _ => nonneg i k) (mem_univ j)).trans r.le
  constructor
  · by_contra h
    have p := mul_pos pb (sq_pos_of_ne_zero h)
    simp only [f, ite_eq_left hij] at le
    exact (lt_add_of_pos_right (b i) p).not_ge le
  intro hi k hk
  by_contra hne
  have upper : f i k ≤ ∑ v ∈ univ.erase j, f i v :=
    single_le_sum (f := f i) (fun v _ => nonneg i v) (mem_erase.mpr ⟨hne,mem_univ k⟩)
  rw [← sum_erase_add _ _ (mem_univ j)] at r
  have p : 0 < b i := mul_pos pa (sq_pos_of_ne_zero hi)
  linarith only [upper, edge i k hk, edge i j hij, r, p]

theorem attain30 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ) (i j : Fin n) (h : pair30 G i j) : hit30 G a (2*a-1) := by
  let x : V30 n := fun u => if u = i then 1 else if u = j then -1 else 0
  have hi : x i = 1 := by simp [x]
  have hj : x j = -1 := by simp [x, h.1.ne.symm]
  refine ⟨x, ?_, ?_⟩
  · intro e
    exact one_ne_zero (hi.symm.trans (congrFun e i))
  unfold mass30 q30
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases e : u = i
  · subst u
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left h.1, hi, hj]
      ring
    · intro k _ hk
      exact ite_eq_right (fun he => hk (h.2.1 k he))
    · simp
  by_cases f : u = j
  · subst u
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left h.1.symm, hi, hj]
      ring
    · intro k _ hk
      exact ite_eq_right (fun he => hk (h.2.2 k he))
    · simp
  have hz : x u = 0 := by simp [x, e, f]
  simp [hz]

theorem prove_claim_1 : claim_1 := by
  intro n _ G _ h a ha hb
  refine ⟨fun x => (gap30 G h a ha hb x).1, ?_, ?_⟩
  · rintro ⟨x,hx,he⟩
    have nz : ∃ i, x i ≠ 0 := by
      by_contra! hz
      exact hx (funext hz)
    obtain ⟨i,hi⟩ := nz
    obtain ⟨j,hij⟩ := h i
    have p := (gap30 G h a ha hb x).2 he
    have hj : x j ≠ 0 := by
      intro e
      exact hi (by simpa [e] using (p i j hij).1)
    exact ⟨i,j,hij,(p i j hij).2 hi,(p j i hij.symm).2 hj⟩
  · rintro ⟨i,j,hij⟩
    exact attain30 G a i j hij

def connected30 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, G.Adj i j

def tree30 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  connected30 G ∧ (∑ i, (univ.filter (G.Adj i)).card) = 2 * (n-1)

def claim_4 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
    tree30 T → ∀ a : ℝ, 1/2 < a → a < 1 →
      lower30 T a (2*a-1) ∧ (hit30 T a (2*a-1) ↔ n = 2)

theorem prove_claim_4 : claim_4 := by
  intro n hn T _ ht a ha hb
  have h : noIso30 T := by
    intro i
    have ne : ({i} : Finset (Fin n)) ≠ univ := by
      intro e
      have t := congrArg Finset.card e
      simp at t
      omega
    obtain ⟨u,hu,v,_,huv⟩ := ht.1 {i} (by simp) ne
    rw [mem_singleton] at hu
    exact ⟨v,hu ▸ huv⟩
  obtain ⟨lo,e⟩ := prove_claim_1 n (by omega) T h a ha hb
  refine ⟨lo,e.trans ?_⟩
  constructor
  · rintro ⟨i,j,hij,hi,hj⟩
    have all : ({i,j} : Finset (Fin n)) = univ := by
      by_contra ne
      obtain ⟨u,hu,v,hv,huv⟩ := ht.1 {i,j} (by simp) ne
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl
      · exact hv (.inr (hi v huv))
      · exact hv (.inl (hj v huv))
    have t := congrArg Finset.card all
    simpa [hij.ne] using t.symm
  · rintro rfl
    obtain ⟨j,hj⟩ := h 0
    have nz := hj.ne
    refine ⟨0,j,hj,?_,?_⟩
    · intro k hk
      have := hk.ne
      omega
    · intro k hk
      have := hk.ne
      omega

def kthLower30 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ) (i : ℕ) (t : ℝ) : Prop :=
  ∃ W : Submodule ℝ (V30 n), i ≤ Module.finrank ℝ W ∧
    ∀ x ∈ W, t * mass30 x ≤ q30 G a x

def claim_2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n), G.Adj u v →
    ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      (∀ r s, H.Adj r s ↔ G.Adj r s ∧ ¬ (r = u ∧ s = v) ∧ ¬ (r = v ∧ s = u)) →
      ∀ a : ℝ, 1/2 ≤ a → a ≤ 1 → ∀ i : ℕ, 1 ≤ i → i ≤ n →
        ∀ t : ℝ, kthLower30 H a i t → kthLower30 G a i t

theorem edgeMono30 {n : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (sub : ∀ i j, H.Adj i j → G.Adj i j)
    (a : ℝ) (ha : 1/2 ≤ a) (x : V30 n) : q30 H a x ≤ q30 G a x := by
  let d : Fin n → Fin n → ℝ := fun i j =>
    (if G.Adj i j then a * x i ^ 2 + (1-a) * x i * x j else 0) -
    (if H.Adj i j then a * x i ^ 2 + (1-a) * x i * x j else 0)
  have nn (i j : Fin n) : 0 ≤ d i j + d j i := by
    by_cases h : H.Adj i j
    · have g := sub i j h
      simp [d, h, h.symm, g, g.symm]
    have h' : ¬ H.Adj j i := fun e => h e.symm
    by_cases g : G.Adj i j
    · simp only [d, ite_eq_left g, ite_eq_left g.symm, ite_eq_right h, ite_eq_right h']
      linarith only [sq_nonneg (x i + x j),
        mul_nonneg (show 0 ≤ 2*a-1 by linarith) (sq_nonneg (x i - x j))]
    · have g' : ¬ G.Adj j i := fun e => g e.symm
      simp [d, h, h', g, g']
  have hs : 0 ≤ ∑ i, ∑ j, (d i j + d j i) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => nn i j
  have hd : (∑ i, ∑ j, d i j) = q30 G a x - q30 H a x := by
    simp only [d, sum_sub_distrib, q30]
  simp only [sum_add_distrib] at hs
  rw [sum_comm (f := fun i j => d j i), hd] at hs
  linarith only [hs]

theorem prove_claim_2 : claim_2 := by
  intro n G _ u v _ H _ cut a ha _ i _ _ t h
  obtain ⟨W, hw, hW⟩ := h
  exact ⟨W, hw, fun x hx => (hW x hx).trans
    (edgeMono30 G H (fun r s e => ((cut r s).mp e).1) a ha x)⟩

theorem spaceTw30 {n : ℕ} (S : Finset (Fin n)) :
    ∃ W : Submodule ℝ (V30 n), S.card ≤ Module.finrank ℝ W ∧
      ∀ x ∈ W, ∀ i, i ∉ S → x i = 0 := by
  let f : (↥S → ℝ) →ₗ[ℝ] V30 n :=
    { toFun := fun v i => if h : i ∈ S then v ⟨i, h⟩ else 0
      map_add' := by
        intro x y
        funext i
        by_cases h : i ∈ S <;> simp [h]
      map_smul' := by
        intro c x
        funext i
        by_cases h : i ∈ S <;> simp [h] }
  have hf : Function.Injective f := by
    intro x y eq
    funext i
    simpa [f, i.property] using congrFun eq i.val
  refine ⟨LinearMap.range f, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hf]
    simp
  · rintro x ⟨v, rfl⟩ i hi
    simp [f, hi]

theorem kerTw30 {n : ℕ} (S : Finset (Fin n)) :
    ∃ W : Submodule ℝ (V30 n), S.card - 1 ≤ Module.finrank ℝ W ∧
      ∀ x ∈ W, (∑ i, x i) = 0 ∧ ∀ i, i ∉ S → x i = 0 := by
  obtain ⟨U, hu, hu'⟩ := spaceTw30 S
  let f : U →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i, x.val i
      map_add' := by intros; simp [sum_add_distrib]
      map_smul' := by intros; simp [mul_sum] }
  let g := U.subtype.comp (LinearMap.ker f).subtype
  refine ⟨LinearMap.range g, ?_, ?_⟩
  · have hg : Function.Injective g :=
      U.subtype_injective.comp (LinearMap.ker f).subtype_injective
    rw [LinearMap.finrank_range_of_inj hg]
    have h := LinearMap.finrank_range_add_finrank_ker f
    have h' : Module.finrank ℝ (LinearMap.range f) ≤ 1 := by
      simpa using (LinearMap.range f).finrank_le
    omega
  · rintro _ ⟨v,rfl⟩
    exact ⟨v.property, hu' v.val v.val.property⟩

noncomputable def actTw30 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ) (x : V30 n) (i : Fin n) : ℝ :=
  a * ((univ.filter (G.Adj i)).card : ℝ) * x i + (1-a) * ∑ j, if G.Adj i j then x j else 0

def multTw30 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a t : ℝ) (k : ℕ) : Prop :=
  ∃ W : Submodule ℝ (V30 n), k ≤ Module.finrank ℝ W ∧
    ∀ x ∈ W, ∀ i, actTw30 G a x i = t * x i

def boundStatement30 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ), 0 ≤ a → a ≤ 1 → ∀ (S : Finset (Fin n)) (d : ℕ),
    (∀ i ∈ S, (univ.filter (G.Adj i)).card = d) →
    (∀ u ∈ S, ∀ v ∈ S, ∀ i, i ≠ u → i ≠ v → (G.Adj u i ↔ G.Adj v i)) →
    ((∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j) →
      multTw30 G a (((d : ℝ)+1)*a-1) (S.card-1)) ∧
    ((∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j) →
      multTw30 G a (d*a) (S.card-1))

theorem multiplicityBound30 : boundStatement30 := by
  intro n G _ a _ _ S d hd ht
  obtain ⟨W,hw,hs⟩ := kerTw30 S
  have extzero (x : V30 n) (hx : x ∈ W) (i : Fin n) (hi : i ∉ S) :
      actTw30 G a x i = 0 := by
    have z := (hs x hx).2
    have sumz : (∑ j, if G.Adj i j then x j else 0) = 0 := by
      by_cases h : ∃ j ∈ S, G.Adj i j
      · obtain ⟨u,hu,hu'⟩ := h
        refine Eq.trans ?_ (hs x hx).1
        apply sum_congr rfl
        intro j _
        by_cases hj : j ∈ S
        · have hne : ∀ v ∈ S, i ≠ v := fun v hv e => hi (e.symm ▸ hv)
          have hij := ((ht u hu j hj i (hne u hu) (hne j hj)).mp hu'.symm).symm
          simp [hij]
        · simp [z j hj]
      · apply sum_eq_zero
        intro j _
        by_cases hj : j ∈ S
        · exact ite_eq_right (fun h' => h ⟨j,hj,h'⟩)
        · simp [z j hj]
    simp [actTw30, sumz, z i hi]
  constructor
  · intro hc
    refine ⟨W,hw,?_⟩
    intro x hx i
    by_cases hi : i ∈ S
    · have sumx : (∑ j, if G.Adj i j then x j else 0) = -x i := by
        calc
          _ = ∑ j, (x j - if i = j then x i else 0) := by
            apply sum_congr rfl
            intro j _
            by_cases e : i = j
            · subst j
              simp
            by_cases hj : j ∈ S
            · simp [hc i hi j hj e,e]
            · simp [e,(hs x hx).2 j hj]
          _ = _ := by rw [sum_sub_distrib,(hs x hx).1]; simp
      rw [actTw30,hd i hi,sumx]
      ring
    · simp [extzero x hx i hi, (hs x hx).2 i hi]
  · intro hind
    refine ⟨W,hw,?_⟩
    intro x hx i
    by_cases hi : i ∈ S
    · have sumx : (∑ j, if G.Adj i j then x j else 0) = 0 := by
        apply sum_eq_zero
        intro j _
        by_cases hj : j ∈ S
        · simp [hind i hi j hj]
        · simp [(hs x hx).2 j hj]
      rw [actTw30,hd i hi,sumx]
      ring
    · simp [extzero x hx i hi, (hs x hx).2 i hi]

theorem eigenTw30 {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {a t : ℝ} {k : ℕ} (hk : 2 ≤ k) (hm : multTw30 G a t (k-1)) :
    ∃ x : V30 n, x ≠ 0 ∧ ∀ i, actTw30 G a x i = t * x i := by
  obtain ⟨W, hw, h⟩ := hm
  have : Nontrivial W := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ W)
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  exact ⟨x, fun e => hx (Subtype.ext e), h x x.property⟩


def eigAndMult30 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a t : ℝ) (k : ℕ) : Prop :=
  (∃ x : V30 n, x ≠ 0 ∧ ∀ i, actTw30 G a x i = t * x i) ∧ multTw30 G a t k

def claim_3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ), 0 ≤ a → a ≤ 1 → ∀ (S : Finset (Fin n)) (d : ℕ),
    (∀ i ∈ S, (univ.filter (G.Adj i)).card = d) →
    (∀ u ∈ S, ∀ v ∈ S, ∀ i, i ≠ u → i ≠ v → (G.Adj u i ↔ G.Adj v i)) →
    ((∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j) →
      eigAndMult30 G a (((d : ℝ)+1)*a-1) (S.card-1)) ∧
    ((∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j) →
      eigAndMult30 G a (d*a) (S.card-1))

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  let G : SimpleGraph (Fin 1) := ⊥
  let : DecidableRel G.Adj := fun _ _ => isFalse (by simp [G])
  have base := h 1 G 0 le_rfl zero_le_one {0} 0 (by simp [G]) (by simp [G])
  obtain ⟨x,hx,he⟩ := (base.1 (by simp [G])).1
  apply hx
  funext i
  simpa [actTw30,G,eq_comm] using he i

open Polynomial in
def claim_5 : Prop :=
  ∀ n s : ℕ, 1 ≤ s → s < n → ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
    let A : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      if i = j then a * (if i.val < s then (n : ℝ) - 1 else (s : ℝ))
      else if i.val < s ∨ j.val < s then 1 - a else 0
    let b := (n : ℝ) * a + s - 1
    let d := b^2 - 4 * s * a * ((s : ℝ) - 1) +
      4 * s * ((n : ℝ) - s) * (1 - 2*a)
    0 ≤ d ∧ A.charpoly =
      (X - C ((n : ℝ)*a - 1))^(s-1) * (X - C ((s : ℝ)*a))^(n-s-1) *
      (X - C ((b + Real.sqrt d) / 2)) * (X - C ((b - Real.sqrt d) / 2))

noncomputable def val30 (a : ℝ) (p q : ℕ) : ℝ :=
  (a * ((p : ℝ) + q) - Real.sqrt (a^2 * ((p : ℝ)+q)^2 + 4*p*q*(1-2*a))) / 2

def across30 {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) : Prop :=
  (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)

def cross30 {n : ℕ} (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ i j, G.Adj i j → across30 S i j

def fullB30 {n : ℕ} (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ i j, G.Adj i j ↔ across30 S i j

def bal30 (p q : ℕ) : Prop := p ≤ q+1 ∧ q ≤ p+1

def both30 {n : ℕ} (S : Finset (Fin n)) : Prop := S.Nonempty ∧ Sᶜ.Nonempty

noncomputable def best30 (n : ℕ) (a : ℝ) : ℝ := val30 a (n/2) (n-n/2)

theorem scalar30 {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (a : ℝ)
    (ha : 1/2 < a) (hb : a < 1) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ (a * q - val30 a p q) * u = (1-a)*q*v ∧
      (a * p - val30 a p q) * v = (1-a)*p*u := by
  have ha0 : 0 < a := by linarith
  have hc : 0 < 1 - a := sub_pos.mpr hb
  let D := a^2 * ((p : ℝ)+q)^2 + 4*p*q*(1-2*a)
  have hD : (a*p-a*q)^2 < D := by
    have h : 0 < 4*(p : ℝ)*q*(1-a)^2 := by positivity
    unfold D
    linarith only [h]
  have hd0 := (sq_nonneg _).trans hD.le
  have hs := Real.sq_sqrt hd0
  have hlt : a*p-a*q < Real.sqrt D := by
    by_contra! he
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg D) he 2
    exact hD.not_ge (hs ▸ hsq)
  have hv : 0 < a*q - val30 a p q := by
    change 0 < a*q - (a*((p : ℝ)+q) - Real.sqrt D)/2
    linarith only [hlt]
  refine ⟨(1-a)*q, a*q - val30 a p q, ?_, hv, mul_comm _ _, ?_⟩
  · exact mul_pos hc (by exact_mod_cast hq)
  · unfold val30
    unfold D at hs
    linarith only [hs]

theorem bound30 {n : ℕ} (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hf : fullB30 S G) (a t u v : ℝ) (ha : a < 1) (hu : 0 < u) (hv : 0 < v)
    (e : (a * (Sᶜ.card : ℝ) - t)*u = (1-a)*Sᶜ.card*v)
    (f : (a * (S.card : ℝ) - t)*v = (1-a)*S.card*u) : lower30 G a t := by
  intro x
  let w := fun i => if i ∈ S then v else u
  let D := fun i j => if G.Adj i j then
    (1-a) * ((w i * x i)^2 + u*v*x i*x j) else 0
  have pair (i j : Fin n) : 0 ≤ D i j + D j i := by
    by_cases h : G.Adj i j
    · have prod : w i * w j = u * v := by
        rcases (hf i j).mp h with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;> simp [w, hi, hj, mul_comm]
      simp only [D, ite_eq_left h, ite_eq_left h.symm, ← prod]
      convert mul_nonneg (sub_nonneg.mpr ha.le) (sq_nonneg (w i * x i + w j * x j)) using 1
      ring
    · have h' : ¬G.Adj j i := fun z => h z.symm
      simp [D,h,h']
  have pos : 0 ≤ ∑ i, ∑ j, D i j := by
    have hh : 0 ≤ ∑ i, ∑ j, (D i j + D j i) :=
      sum_nonneg fun i _ => sum_nonneg fun j _ => pair i j
    simp only [sum_add_distrib] at hh
    rw [sum_comm (f := fun i j => D j i)] at hh
    linarith only [hh]
  let Q := fun i j => if G.Adj i j then a*x i^2 + (1-a)*x i*x j else 0
  have row (i : Fin n) : (∑ j, (u*v * Q i j - D i j)) = u*v * (t * x i^2) := by
    let c := (u*v*a - (1-a)*(w i)^2) * x i^2
    have each (j : Fin n) : u*v * Q i j - D i j = if G.Adj i j then c else 0 := by
      by_cases h : G.Adj i j
      · simp only [Q,D,ite_eq_left h,c]
        ring
      · simp [Q,D,h]
    simp_rw [each]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hi : i ∈ S
    · have he : univ.filter (G.Adj i) = Sᶜ := by
        ext j
        simp [hf i j, across30, hi]
      rw [he]
      simp only [c,w,ite_eq_left hi]
      linear_combination v * (x i)^2 * e
    · have he : univ.filter (G.Adj i) = S := by
        ext j
        simp [hf i j, across30, hi]
      rw [he]
      simp only [c,w,ite_eq_right hi]
      linear_combination u * (x i)^2 * f
  have tot := congrArg (fun z : Fin n → ℝ => ∑ i, z i) (funext row)

  simp only [sum_sub_distrib, ← mul_sum] at tot
  apply le_of_mul_le_mul_left _ (mul_pos hu hv)
  change u*v * (t * ∑ i, x i^2) ≤ u*v * ∑ i, ∑ j, Q i j
  rw [← tot]
  exact sub_le_self _ pos

theorem trial30 {n : ℕ} (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hs : both30 S) (hg : cross30 S G) (a t u v : ℝ) (ha : 1/2 < a) (hb : a < 1)
    (hu : 0 < u) (hv : 0 < v)
    (e : (a * (Sᶜ.card : ℝ) - t)*u = (1-a)*Sᶜ.card*v)
    (f : (a * (S.card : ℝ) - t)*v = (1-a)*S.card*u) :
    ∃ x : V30 n, x ≠ 0 ∧ q30 G a x ≤ t * mass30 x ∧
      (t * mass30 x ≤ q30 G a x → fullB30 S G) := by
  classical
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs.1
  have hq : 0 < (Sᶜ.card : ℝ) := by exact_mod_cast card_pos.mpr hs.2
  have ht : 0 < t := by
    rcases le_total u v with h|h
    · have d : 0 < a*v - (1-a)*u := by
        linarith only [mul_pos (show 0 < 2*a-1 by linarith) hv,
          mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr h)]
      apply pos_of_mul_pos_left _ hv.le
      linarith only [f, mul_pos hp d]
    · have d : 0 < a*u - (1-a)*v := by
        linarith only [mul_pos (show 0 < 2*a-1 by linarith) hu,
          mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr h)]
      apply pos_of_mul_pos_left _ hu.le
      linarith only [e, mul_pos hq d]
  let x : V30 n := fun i => if i ∈ S then u else -v
  let c := fun i => a * x i ^ 2 - (1-a)*u*v
  let targets := fun i => if i ∈ S then Sᶜ else S
  have row (i : Fin n) : (targets i).card * c i = t * x i ^ 2 := by
    by_cases hi : i ∈ S
    · simp only [targets, ite_eq_left hi, c, x]
      linarith only [congrArg (fun z : ℝ => z*u) e]
    · simp only [targets, ite_eq_right hi, c, x]
      linarith only [congrArg (fun z : ℝ => z*v) f]
  have cp (i : Fin n) : 0 < c i := by
    have xi : x i ≠ 0 := by
      unfold x
      split
      · exact hu.ne'
      · exact neg_ne_zero.mpr hv.ne'
    apply pos_of_mul_pos_right _ (Nat.cast_nonneg (targets i).card : (0:ℝ) ≤ _)
    rw [row]
    exact mul_pos ht (sq_pos_of_ne_zero xi)
  have mem (i j : Fin n) : j ∈ targets i ↔ across30 S i j := by
    by_cases hi : i ∈ S <;> simp [targets, hi, across30]
  let A := fun i j => if G.Adj i j then a * x i ^ 2 + (1-a)*x i*x j else 0
  let B := fun i j => if j ∈ targets i then c i else 0
  have bound (i j : Fin n) : A i j ≤ B i j := by
    by_cases h : G.Adj i j
    · have hj := (mem i j).mpr (hg i j h)
      simp only [A, B, ite_eq_left h, ite_eq_left hj, c]
      rcases hg i j h with ⟨p,q⟩|⟨p,q⟩
      · simp only [x, ite_eq_left p, ite_eq_right q]; exact le_of_eq (by ring)
      · simp only [x, ite_eq_right p, ite_eq_left q]; exact le_of_eq (by ring)
    · simp only [A, B, ite_eq_right h]
      split
      · exact (cp i).le
      · exact le_rfl
  have sumB : (∑ i, ∑ j, B i j) = t * mass30 x := by
    unfold mass30
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [B, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    exact row i
  refine ⟨x, ?_, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := hs.1
    intro hx
    have := congrFun hx i
    exact hu.ne' (by simpa [x,hi] using this)
  · rw [← sumB]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => bound i j
  · intro he i j
    refine ⟨hg i j, fun hij => ?_⟩
    by_contra h
    rw [← sumB] at he
    change (∑ i, ∑ j, B i j) ≤ ∑ i, ∑ j, A i j at he
    apply (not_lt_of_ge he)
    refine sum_lt_sum (fun k _ => sum_le_sum fun l _ => bound k l) ⟨i, mem_univ _, ?_⟩
    refine sum_lt_sum (fun l _ => bound i l) ⟨j, mem_univ _, ?_⟩
    simpa only [A,B, ite_eq_right h, ite_eq_left ((mem i j).mpr hij)] using cp i

theorem inc30 (a : ℝ) (ha : 1/2 < a) {p q u v : ℕ}
    (h : p+q = u+v) (lt : p*q < u*v) : val30 a p q < val30 a u v := by
  have he : (p : ℝ)+q = (u : ℝ)+v := by exact_mod_cast h
  have prod : (p : ℝ)*q < (u : ℝ)*v := by exact_mod_cast lt
  have hpos : 0 ≤ a^2 * ((u : ℝ)+v)^2 + 4*u*v*(1-2*a) := by
    have nn : 0 ≤ 4*(u : ℝ)*v*(a-1)^2 := by positivity
    linarith only [nn,sq_nonneg (a*((u : ℝ)-v))]
  have neg : 1-2*a < 0 := by linarith
  have gap := mul_lt_mul_of_neg_right prod neg
  unfold val30
  rw [he]
  exact div_lt_div_of_pos_right (sub_lt_sub_left
    (Real.sqrt_lt_sqrt hpos (by linarith only [gap])) _) (by norm_num)

theorem balance30 (a : ℝ) (ha : 1/2 < a) {n p q : ℕ} (h : p + q = n) :
    val30 a p q ≤ best30 n a ∧ (best30 n a ≤ val30 a p q ↔ bal30 p q) := by
  by_cases bal : bal30 p q
  · have he : val30 a p q = best30 n a := by
      unfold bal30 at bal
      unfold best30
      rcases (show (p = n/2 ∧ q = n-n/2) ∨ (q = n/2 ∧ p = n-n/2) by omega) with b|b
      · rw [b.1,b.2]
      · rw [b.1,b.2]
        unfold val30
        rw [add_comm ((↑(n-n/2)) : ℝ) (↑(n/2)), mul_right_comm (4 : ℝ) (↑(n-n/2)) (↑(n/2))]
    rw [he]
    exact ⟨le_rfl,iff_of_true le_rfl bal⟩
  · have gap : p * q < n/2 * (n-n/2) := by
      unfold bal30 at bal
      rcases (show (p < n/2 ∧ p < n-n/2) ∨ (q < n/2 ∧ q < n-n/2) by omega) with b|b
      · have e := congrArg (fun z : ℕ => p * z) (show p+q = n/2+(n-n/2) by omega)

        nlinarith
      · have e := congrArg (fun z : ℕ => q * z) (show p+q = n/2+(n-n/2) by omega)

        nlinarith
    have lt : val30 a p q < best30 n a := inc30 a ha (by omega) gap
    exact ⟨lt.le,iff_of_false lt.not_ge bal⟩

def claim_9 : Prop :=
  ∀ p q : ℕ, q + 2 ≤ p → ∀ a : ℝ, 1/2 < a → a < 1 →
    val30 a p q < val30 a (p-1) (q+1)

theorem prove_claim_9 : claim_9 := by
  intro p q h a ha _
  apply inc30 a ha (by omega)
  have e : p = p-1+1 := by omega
  nlinarith [congrArg (fun t => t*q) e]

def bip30 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ S, cross30 S G ∧ (2 ≤ n → both30 S)

def balancedGraph30 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ S, fullB30 S G ∧ bal30 S.card Sᶜ.card

def claim_6 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    bip30 G → ∀ a : ℝ, 1/2 < a → a < 1 →
      (∃ x : V30 n, x ≠ 0 ∧ q30 G a x ≤ best30 n a * mass30 x) ∧
      (lower30 G a (best30 n a) ↔ balancedGraph30 G)

theorem bcard30 {n : ℕ} (S : Finset (Fin n)) : S.card + Sᶜ.card = n := by
  rw [add_comm, card_compl_add_card, Fintype.card_fin]

theorem prove_claim_6 : claim_6 := by
  intro n hn G _ hg a ha hb
  obtain ⟨S,hs,hnon⟩ := hg
  by_cases big : 2 ≤ n
  · obtain ⟨hp,hq⟩ := hnon big
    obtain ⟨u,v,hu,hv,e,f⟩ := scalar30 (card_pos.mpr hp) (card_pos.mpr hq) a ha hb
    obtain ⟨x,hx,hval,hfull⟩ := trial30 S G ⟨hp,hq⟩ hs a _ u v ha hb hu hv e f
    have mpos : 0 < mass30 x := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      exact sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
    obtain ⟨le,iffb⟩ := balance30 a ha (bcard30 S)
    refine ⟨⟨x,hx,hval.trans (mul_le_mul_of_nonneg_right le mpos.le)⟩,?_,?_⟩
    · intro lower
      have l := lower x
      exact ⟨S,hfull ((mul_le_mul_of_nonneg_right le mpos.le).trans l),
        iffb.mp (le_of_mul_le_mul_right (l.trans hval) mpos)⟩
    · rintro ⟨T,ht,hbal⟩
      have sum := bcard30 T
      unfold bal30 at hbal
      obtain ⟨u',v',hu',hv',e',f'⟩ := scalar30 (show 0 < T.card by omega)
        (show 0 < Tᶜ.card by omega) a ha hb
      have eq := le_antisymm (balance30 a ha sum).1 ((balance30 a ha sum).2.mpr hbal)
      rw [← eq]
      exact bound30 T G ht a _ u' v' hb hu' hv' e' f'
  · have nn : n = 1 := by omega
    subst n
    have ed (i j : Fin 1) : ¬ G.Adj i j := by
      rw [Subsingleton.elim i j]
      simp
    have zero (x : V30 1) : q30 G a x = 0 := by simp [q30,ed]
    have az : 0 ≤ a := by linarith
    have val : best30 1 a = 0 := by norm_num [best30,val30,Real.sqrt_sq az]
    rw [val]
    refine ⟨⟨fun _ => 1,fun h => one_ne_zero (congrFun h 0),by simp [zero]⟩,?_,?_⟩
    · intro _
      exact ⟨∅,by simp [fullB30,ed,across30],by simp [bal30]⟩
    · intro _ x
      simp [zero]

def claim_10 : Prop :=
  ∀ (n : ℕ) (S : Finset (Fin n)), bal30 S.card Sᶜ.card →
    ∀ u v, u ∈ S → v ∉ S → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ i j, G.Adj i j ↔ across30 S i j ∧ ¬ (i=u ∧ j=v) ∧ ¬ (i=v ∧ j=u)) →
      ∀ a : ℝ, 1/2 < a → a < 1 →
        ∃ x : V30 n, x ≠ 0 ∧ q30 G a x < best30 n a * mass30 x

theorem prove_claim_10 : claim_10 := by
  intro n S bal i j hi hj G _ hg a ha hb
  have h : both30 S := ⟨⟨i,hi⟩,⟨j,mem_compl.mpr hj⟩⟩
  obtain ⟨u,v,hu,hv,e,f⟩ := scalar30 (card_pos.mpr h.1) (card_pos.mpr h.2) a ha hb
  obtain ⟨x,hx,_,full⟩ := trial30 S G h (fun i j hij => ((hg i j).mp hij).1)
    a _ u v ha hb hu hv e f
  have b := balance30 a ha (bcard30 S)
  rw [← le_antisymm b.1 (b.2.mpr bal)]
  refine ⟨x,hx,lt_of_not_ge fun le => ?_⟩
  exact ((hg i j).mp ((full le i j).mpr (.inl ⟨hi,hj⟩))).2.1 ⟨rfl,rfl⟩

theorem completeValue30 {n : ℕ} (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hs : both30 S) (hg : fullB30 S G) (a : ℝ) (ha : 1/2 < a) (hb : a < 1) :
    lower30 G a (val30 a S.card Sᶜ.card) ∧ hit30 G a (val30 a S.card Sᶜ.card) := by
  obtain ⟨u,v,hu,hv,e,f⟩ := scalar30 (card_pos.mpr hs.1) (card_pos.mpr hs.2) a ha hb
  have lo := bound30 S G hg a _ u v hb hu hv e f
  obtain ⟨x,hx,le,_⟩ := trial30 S G hs (fun i j => (hg i j).mp) a _ u v ha hb hu hv e f
  exact ⟨lo,x,hx,le_antisymm (lo x) le⟩

abbrev MatH30 (n : ℕ) := Fin n → Fin n → ℂ
abbrev VecH30 (n : ℕ) := Fin n → ℂ

def hermitianH30 {n : ℕ} (A : MatH30 n) : Prop :=
  ∀ i j, A i j = star (A j i)

noncomputable def dotH30 {n : ℕ} (x y : VecH30 n) : ℂ :=
  ∑ i, star (x i) * y i

def equationH30 {n : ℕ} (A : MatH30 n) (t : ℝ) (x : VecH30 n) : Prop :=
  ∀ i, (∑ j, A i j * x j) = (t : ℂ) * x i

-- One-based indexing, with each eigenvalue repeated according to multiplicity.
def spectrumH30 {n : ℕ} (A : MatH30 n) (a : ℕ → ℝ) : Prop :=
  (∀ i j, 1 ≤ i → i ≤ j → j ≤ n → a j ≤ a i) ∧
  ∃ e : ℕ → VecH30 n,
    (∀ i ∈ Icc 1 n, equationH30 A (a i) (e i)) ∧
    (∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n,
      dotH30 (e i) (e j) = if i = j then 1 else 0) ∧
    ∀ x : VecH30 n, ∃ c : ℕ → ℂ, ∀ j, x j = ∑ i ∈ Icc 1 n, c i * e i j

def commonH30 {n : ℕ} (A B : MatH30 n) (u v w : ℝ) (x : VecH30 n) : Prop :=
  x ≠ 0 ∧ equationH30 A u x ∧ equationH30 B v x ∧ equationH30 (A + B) w x

def claim_7 : Prop :=
  ∀ (n : ℕ) (A B : MatH30 n), hermitianH30 A → hermitianH30 B →
    ∀ a b c : ℕ → ℝ, spectrumH30 A a → spectrumH30 B b → spectrumH30 (A+B) c →
    (∀ i j, 1 ≤ j → j ≤ i → i ≤ n →
      c i ≤ a j + b (i-j+1) ∧
      (c i = a j + b (i-j+1) ↔ ∃ x, commonH30 A B (a j) (b (i-j+1)) (c i) x)) ∧
    (∀ i j, 1 ≤ i → i ≤ j → j ≤ n →
      c i ≥ a j + b (i+n-j) ∧
      (c i = a j + b (i+n-j) ↔ ∃ x, commonH30 A B (a j) (b (i+n-j)) (c i) x))

def claim_8 : Prop :=
  ∀ (n k : ℕ), 2 ≤ k → k < n → ∀ A B : MatH30 n,
    hermitianH30 A → hermitianH30 B →
    ∀ a b c : ℕ → ℝ, spectrumH30 A a → spectrumH30 B b → spectrumH30 (A+B) c →
    (∀ s ∈ Icc 2 k, a s + b n = c s) →
    ∃ x : ℕ → VecH30 n,
      (∀ s ∈ Icc 2 k, commonH30 A B (a s) (b n) (c s) (x (s-1))) ∧
      (∀ i ∈ Icc 1 (k-1), ∀ j ∈ Icc 1 (k-1), i ≠ j → dotH30 (x i) (x j) = 0)

end Audit.A8889
