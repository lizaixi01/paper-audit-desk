import Mathlib
import Audit.A3350
import Audit.A3350s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3350s3

open Audit.A3350 Audit.A3350s3 Classical Finset

theorem nb_degree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    dg G v = G.degree v := by
  rw [dg, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext u
  exact mem_nb.trans (G.mem_neighborFinset v u).symm

universe u

theorem weight_transport {V : Type} {W : Type u} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (f : ℕ → ℕ → ℝ) :
    (∑ u : V, (nb G u).sum (fun v => f (dg G u) (dg G v))) =
      ∑ x : W, (H.neighborFinset x).sum (fun y => f (H.degree x) (H.degree y)) := by
  refine sum_equiv e.toEquiv (fun _ => by simp) fun u _ => ?_
  refine sum_equiv e.toEquiv (fun v => ?_) fun v _ => ?_
  · change v ∈ nb G u ↔ e v ∈ H.neighborFinset (e u)
    rw [mem_nb, H.mem_neighborFinset, e.map_rel_iff]
  · change f (dg G u) (dg G v) = f (H.degree (e u)) (H.degree (e v))
    rw [e.degree_eq, e.degree_eq, nb_degree, nb_degree]

theorem value_match {V : Type} [Fintype V] {n : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph (Fin n)} (e : G ≃g H) :
    R G = randic H := by
  unfold R randic
  rw [weight_transport e (fun a b => 1 / Real.sqrt ((a : ℝ) * b))]
  simp only [one_div]

theorem colored_of_parts {n : ℕ} {G : SimpleGraph (Fin n)} {d D : ℕ}
    (hd : d < D) (hlo : ∃ v, G.degree v = d) (hhi : ∃ v, G.degree v = D)
    (h : Audit.A3350.IsBiregular G d D) : Audit.A3350s3.IsBiregular G d D := by
  obtain ⟨A, B, disj, cover, da, db, edges⟩ := h
  have opposite : ∀ v, v ∈ B ↔ v ∉ A := by
    intro v
    constructor
    · exact fun hb ha => disjoint_left.mp disj ha hb
    · intro ha
      have hmem : v ∈ A ∪ B := by rw [cover]; simp
      exact (mem_union.mp hmem).resolve_left ha
  let c := fun v => if v ∈ A then true else false
  have t : ∀ v, c v = true ↔ v ∈ A := by intro v; simp [c]
  have f : ∀ v, c v = false ↔ v ∈ B := by intro v; simp [c, opposite]
  simp only [nb_degree] at da db
  refine ⟨c, ?_, fun v hv => da v ((t v).mp hv), fun v hv => db v ((f v).mp hv), ?_, ?_⟩
  · intro u v adj
    rcases edges u v adj with ⟨x,y⟩ | ⟨x,y⟩
    · rw [(t u).mpr x, (f v).mpr y]
      decide
    · rw [(f u).mpr x, (t v).mpr y]
      decide
  · obtain ⟨v, hv⟩ := hlo
    refine ⟨v, (t v).mpr ?_⟩
    by_contra ha
    exact hd.ne (hv.symm.trans (db v ((opposite v).mpr ha)))
  · obtain ⟨v, hv⟩ := hhi
    refine ⟨v, (f v).mpr ((opposite v).mpr ?_)⟩
    exact fun ha => hd.ne ((da v ha).symm.trans hv)

theorem parts_of_colored {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph (Fin n)} (e : G ≃g H) {d D : ℕ}
    (h : Audit.A3350s3.IsBiregular H d D) : Audit.A3350.IsBiregular G d D := by
  obtain ⟨c, edges, da, db, _, _⟩ := h
  let A := univ.filter (fun x => c (e x) = true)
  let B := univ.filter (fun x => c (e x) = false)
  have t : ∀ x, x ∈ A ↔ c (e x) = true := by simp [A]
  have f : ∀ x, x ∈ B ↔ c (e x) = false := by simp [B]
  refine ⟨A, B, disjoint_left.mpr ?_, ?_, ?_, ?_, ?_⟩
  · intro x ha hb
    have ht := (t x).mp ha
    have hf := (f x).mp hb
    simp [ht] at hf
  · ext x
    simp only [mem_union, t, f, mem_univ, iff_true]
    cases c (e x) <;> simp
  · intro x hx
    rw [nb_degree, ← e.degree_eq x]
    exact da _ ((t x).mp hx)
  · intro x hx
    rw [nb_degree, ← e.degree_eq x]
    exact db _ ((f x).mp hx)
  · intro x y hxy
    have ne := edges (e x) (e y) (e.map_rel_iff.mpr hxy)
    simp only [t,f]
    cases hx : c (e x) <;> cases hy : c (e y) <;> simp_all

theorem solution : Audit.A3350.claim_3 ↔ Audit.A3350s3.claim_1 := by
  constructor
  · intro h n d D hd _ hlt G mm
    obtain ⟨lo, low, hi, high⟩ := mm
    have h' := h (Fin n) G d D hd hlt
    simp only [nb_degree, Fintype.card_fin] at h'
    obtain ⟨bound, equal⟩ := h' lo hi low high
    have hr : R G = randic G := value_match (show G ≃g G from SimpleGraph.Iso.refl)
    have move : (n : ℝ) * Real.sqrt ((d : ℝ) * D) / (d + (D : ℝ)) =
        (Real.sqrt ((d : ℝ) * D) / (d + (D : ℝ))) * n := by ring
    rw [move, hr] at bound equal
    exact ⟨bound, fun he => colored_of_parts hlt low high (equal he)⟩
  · intro h V inst de G d D hd hlt lo hi low high
    let n := Fintype.card V
    let f : Fin n ≃ V := (Fintype.equivFin V).symm
    let H := G.comap f
    let e : G ≃g H := (SimpleGraph.Iso.comap f G).symm
    have dgH : ∀ x : V, H.degree (e x) = dg G x := by
      intro x
      rw [nb_degree]
      exact e.degree_eq x
    have mm : HasMinMaxDegree H d D := by
      obtain ⟨u, hu⟩ := low
      obtain ⟨v, hv⟩ := high
      refine ⟨?_, ⟨e u, (dgH u).trans hu⟩, ?_, ⟨e v, (dgH v).trans hv⟩⟩
      · intro i
        obtain ⟨x, rfl⟩ := e.surjective i
        exact (lo x).trans_eq (dgH x).symm
      · intro i
        obtain ⟨x, rfl⟩ := e.surjective i
        exact (dgH x).trans_le (hi x)
    obtain ⟨bound, equal⟩ := h n d D hd (hd.trans hlt) hlt H mm
    have move : (Fintype.card V : ℝ) * Real.sqrt ((d : ℝ) * D) / (d + (D : ℝ)) =
        (Real.sqrt ((d : ℝ) * D) / (d + (D : ℝ))) * n := by unfold n; ring
    rw [move, value_match e]
    exact ⟨bound, fun he => parts_of_colored e (equal he)⟩

end Sub.S3350s3
