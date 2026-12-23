import Mathlib
import Audit.A7603

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9351

open Finset Audit.A7603
open scoped Classical

theorem auxDistLe {n : ℕ} (G : Graph n) (u v : Fin n) :
    G.dist u v ≤ ecc G u :=
  le_sup (mem_univ v)

theorem auxEccAttained {n : ℕ} (hn : 0 < n) (G : Graph n) (u : Fin n) :
    ∃ v, ecc G u = G.dist u v := by
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup univ
    ⟨⟨0, hn⟩, mem_univ _⟩ (G.dist u)
  exact ⟨v, hv⟩

theorem auxChainDist {n : ℕ} {G : Graph n} (hconn : G.Connected)
    {d : ℕ} (q : ℕ → Fin n)
    (hadj : ∀ i, i < d → G.Adj (q i) (q (i + 1))) :
    ∀ i j, i ≤ d → j ≤ d → G.dist (q i) (q j) ≤ Nat.dist i j := by
  have hstep : ∀ k i, i + k ≤ d → G.dist (q i) (q (i + k)) ≤ k := by
    intro k
    induction k with
    | zero => intro i _; simp
    | succ k ih =>
      intro i hi
      have h1 : G.dist (q i) (q (i + k)) ≤ k := ih i (by omega)
      have h2 : G.dist (q (i + k)) (q (i + k + 1)) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (hadj (i + k) (by omega))
      have htri := hconn.dist_triangle (u := q i) (v := q (i + k))
        (w := q (i + k + 1))
      have heq : i + (k + 1) = i + k + 1 := by ring
      rw [heq]
      omega
  intro i j hi hj
  rcases le_total i j with h | h
  · have := hstep (j - i) i (by omega)
    rw [Nat.add_sub_cancel' h] at this
    rwa [Nat.dist_eq_sub_of_le h]
  · have := hstep (i - j) j (by omega)
    rw [Nat.add_sub_cancel' h] at this
    rw [SimpleGraph.dist_comm, Nat.dist_comm, Nat.dist_eq_sub_of_le h]
    exact this

theorem auxGeodesic {n : ℕ} {G : Graph n} (hconn : G.Connected)
    (u v : Fin n) :
    ∃ q : ℕ → Fin n, q 0 = u ∧ q (G.dist u v) = v ∧
      (∀ i, i < G.dist u v → G.Adj (q i) (q (i + 1))) ∧
      ∀ i, i ≤ G.dist u v →
        G.dist u (q i) = i ∧ G.dist (q i) v = G.dist u v - i := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  refine ⟨p.getVert, p.getVert_zero, ?_, ?_, ?_⟩
  · rw [← hp]; exact p.getVert_length
  · intro i hi
    exact p.adj_getVert_succ (by omega)
  · intro i hi
    have hadj : ∀ k, k < G.dist u v → G.Adj (p.getVert k) (p.getVert (k + 1)) :=
      fun k hk => p.adj_getVert_succ (by omega)
    have h1 : G.dist u (p.getVert i) ≤ i := by
      have h := auxChainDist hconn p.getVert hadj 0 i (by omega) hi
      rw [p.getVert_zero, Nat.dist_eq_sub_of_le (Nat.zero_le i),
        Nat.sub_zero] at h
      exact h
    have h2 : G.dist (p.getVert i) v ≤ G.dist u v - i := by
      have h := auxChainDist hconn p.getVert hadj i (G.dist u v) hi le_rfl
      rw [show p.getVert (G.dist u v) = v from by
        rw [← hp]; exact p.getVert_length,
        Nat.dist_eq_sub_of_le hi] at h
      exact h
    have htri := hconn.dist_triangle (u := u) (v := p.getVert i) (w := v)
    constructor <;> omega

theorem auxDegLe {n : ℕ} (G : Graph n) (u : Fin n) :
    G.degree u ≤ n - 1 := by
  have hsub : G.neighborFinset u ⊆ univ.erase u := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact mem_erase.mpr ⟨fun h => by rw [h] at hw; exact G.irrefl hw, mem_univ w⟩
  have hcard := Finset.card_le_card hsub
  rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin] at hcard
  exact hcard

theorem auxDegCompl {n : ℕ} (G : Graph n) (u : Fin n) :
    G.degree u + Gᶜ.degree u = n - 1 := by
  rw [SimpleGraph.degree_compl, Fintype.card_fin]
  have h := auxDegLe G u
  omega

theorem auxEccDegLe {n : ℕ} (hn : 0 < n) {G : Graph n}
    (hconn : G.Connected) (u : Fin n) :
    ecc G u + G.degree u ≤ n := by
  obtain ⟨v, hv⟩ := auxEccAttained hn G u
  set d := ecc G u with hd
  obtain ⟨q, hq0, hqd, hadj, hdist⟩ := auxGeodesic hconn u v
  rw [← hv] at hqd hadj hdist
  set S := (Finset.Icc 2 d).image q with hS
  have hinj : Set.InjOn q (Finset.Icc 2 d) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, mem_Icc] at hi hj
    have h1 := (hdist i hi.2).1
    have h2 := (hdist j hj.2).1
    rw [hij] at h1
    omega
  have hcardS : S.card = d - 1 := by
    rw [hS, Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have hdisj : Disjoint (G.neighborFinset u) S := by
    rw [Finset.disjoint_left]
    intro w hw hwS
    rw [SimpleGraph.mem_neighborFinset] at hw
    rw [hS, mem_image] at hwS
    obtain ⟨i, hi, rfl⟩ := hwS
    rw [mem_Icc] at hi
    have h1 : G.dist u (q i) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hw
    have h2 := (hdist i hi.2).1
    omega
  have hsub : G.neighborFinset u ∪ S ⊆ univ.erase u := by
    intro w hw
    rw [mem_union] at hw
    rcases hw with hw | hw
    · rw [SimpleGraph.mem_neighborFinset] at hw
      exact mem_erase.mpr ⟨fun h => by rw [h] at hw; exact G.irrefl hw, mem_univ w⟩
    · rw [hS, mem_image] at hw
      obtain ⟨i, hi, rfl⟩ := hw
      rw [mem_Icc] at hi
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      intro h
      have h1 := (hdist i hi.2).1
      rw [h] at h1
      simp at h1
      omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hcardS,
    card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin] at hcard
  unfold SimpleGraph.degree
  omega

theorem prove_claim_8 : Audit.A7603.claim_8 := by
  intro n G hn hconn
  have hn0 : 0 < n := by omega
  haveI : Nontrivial (Fin n) :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hdegpos : ∀ u : Fin n, 0 < G.degree u :=
    fun u => hconn.preconnected.degree_pos_of_nontrivial u
  have hsum_eq : xi G + zagreb G =
      ∑ u : Fin n, G.degree u * (ecc G u + G.degree u) := by
    unfold xi zagreb
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    ring
  have hrhs : 2 * n * edges G = ∑ u : Fin n, G.degree u * n := by
    rw [← Finset.sum_mul, SimpleGraph.sum_degrees_eq_twice_card_edges]
    unfold edges
    ring
  have hterm_le : ∀ u ∈ univ, G.degree u * (ecc G u + G.degree u) ≤
      G.degree u * n :=
    fun u _ => Nat.mul_le_mul_left _ (auxEccDegLe hn0 hconn u)
  constructor
  · rw [hsum_eq, hrhs]
    exact Finset.sum_le_sum hterm_le
  · constructor
    · intro heq
      have hper : ∀ u : Fin n, ecc G u + G.degree u = n := by
        have hsum : ∑ u : Fin n, G.degree u * (ecc G u + G.degree u) =
            ∑ u : Fin n, G.degree u * n := by
          rw [← hsum_eq, ← hrhs]; exact heq
        have hall := (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum
        intro u
        have h := hall u (mem_univ u)
        exact Nat.eq_of_mul_eq_mul_left (hdegpos u) h
      by_cases hcompl : ∀ u : Fin n, Gᶜ.degree u ≤ 1
      · exact Or.inl hcompl
      · right
        push_neg at hcompl
        obtain ⟨u, hu⟩ := hcompl
        have hdegu : G.degree u + 2 < n := by
          have h1 := auxDegCompl G u
          have h2 := auxDegLe G u
          omega
        have heccu : 3 ≤ ecc G u := by
          have h := hper u
          omega
        obtain ⟨v, hv⟩ := auxEccAttained hn0 G u
        set d := ecc G u with hd
        obtain ⟨q, hq0, hqd, hadj, hdist⟩ := auxGeodesic hconn u v
        rw [← hv] at hqd hadj hdist
        set S := (Finset.Icc 2 d).image q with hS
        have hinj : Set.InjOn q (Finset.Icc 2 d) := by
          intro i hi j hj hij
          rw [Finset.mem_coe, mem_Icc] at hi hj
          have h1 := (hdist i hi.2).1
          have h2 := (hdist j hj.2).1
          rw [hij] at h1
          omega
        have hcardS : S.card = d - 1 := by
          rw [hS, Finset.card_image_of_injOn hinj, Nat.card_Icc]
          omega
        set B := univ \ insert u (G.neighborFinset u) with hB
        have hSB : S ⊆ B := by
          intro w hw
          rw [hS, mem_image] at hw
          obtain ⟨i, hi, rfl⟩ := hw
          rw [mem_Icc] at hi
          rw [hB, mem_sdiff]
          refine ⟨mem_univ _, ?_⟩
          rw [mem_insert, SimpleGraph.mem_neighborFinset]
          push_neg
          constructor
          · intro h
            have h1 := (hdist i hi.2).1
            rw [← h] at h1
            simp at h1
            omega
          · intro hadjui
            have h1 : G.dist u (q i) = 1 :=
              SimpleGraph.dist_eq_one_iff_adj.mpr hadjui
            have h2 := (hdist i hi.2).1
            omega
        have hcardB : B.card = d - 1 := by
          have hdisj : Disjoint ({u} : Finset (Fin n)) (G.neighborFinset u) := by
            rw [Finset.disjoint_left]
            intro w hw hw2
            rw [mem_singleton] at hw
            subst hw
            rw [SimpleGraph.mem_neighborFinset] at hw2
            exact G.irrefl hw2
          have hcard : (insert u (G.neighborFinset u)).card =
              G.degree u + 1 := by
            rw [Finset.insert_eq, Finset.card_union_of_disjoint hdisj,
              Finset.card_singleton]
            unfold SimpleGraph.degree
            omega
          rw [hB, Finset.card_sdiff_of_subset (Finset.subset_univ _), card_univ,
            Fintype.card_fin, hcard]
          have h := hper u
          omega
        have hSB_eq : S = B :=
          Finset.eq_of_subset_of_card_le hSB (by rw [hcardS, hcardB])
        have hdegv_le : G.degree v ≤ 1 := by
          have hsub : G.neighborFinset v ⊆ {q (d - 1)} := by
            intro w hw
            rw [SimpleGraph.mem_neighborFinset] at hw
            rw [mem_singleton]
            by_cases hwu : w = u
            · rw [hwu] at hw
              have h1 : G.dist u v = 1 :=
                SimpleGraph.dist_eq_one_iff_adj.mpr hw.symm
              omega
            by_cases hwn : w ∈ G.neighborFinset u
            · rw [SimpleGraph.mem_neighborFinset] at hwn
              have htri := hconn.dist_triangle (u := u) (v := w) (w := v)
              rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwn,
                SimpleGraph.dist_eq_one_iff_adj.mpr hw.symm] at htri
              omega
            have hwB : w ∈ B := by
              rw [hB, mem_sdiff]
              exact ⟨mem_univ w, by
                rw [mem_insert]
                push_neg
                exact ⟨hwu, hwn⟩⟩
            rw [← hSB_eq, hS, mem_image] at hwB
            obtain ⟨i, hi, rfl⟩ := hwB
            rw [mem_Icc] at hi
            have hi_lt : i < d := by
              by_contra hge
              have hid : i = d := by omega
              subst hid
              rw [hqd] at hw
              exact G.irrefl hw
            have hi_eq : i = d - 1 := by
              by_contra hne
              have htri := hconn.dist_triangle (u := u) (v := q i) (w := v)
              rw [(hdist i hi.2).1,
                SimpleGraph.dist_eq_one_iff_adj.mpr hw.symm] at htri
              omega
            rw [hi_eq]
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_singleton] at hcard
          unfold SimpleGraph.degree
          exact hcard
        have hdegv : G.degree v = 1 := by
          have h := hdegpos v
          omega
        have heccv : ecc G v = n - 1 := by
          have h := hper v
          omega
        obtain ⟨w, hw⟩ := auxEccAttained hn0 G v
        rw [heccv] at hw
        obtain ⟨r, hr0, hrw, hradj, hrdist⟩ := auxGeodesic hconn v w
        rw [← hw] at hrw hradj hrdist
        set p : Fin (n - 1 + 1) → Fin n := fun i => r i.val with hp
        have hgeo : geo G p := by
          intro i j
          have hi : i.val ≤ n - 1 := by have := i.isLt; omega
          have hj : j.val ≤ n - 1 := by have := j.isLt; omega
          have hle : G.dist (p i) (p j) ≤ Nat.dist i.val j.val :=
            auxChainDist hconn r hradj i.val j.val hi hj
          have hge : Nat.dist i.val j.val ≤ G.dist (p i) (p j) := by
            rcases le_total i.val j.val with h | h
            · have htri1 := hconn.dist_triangle (u := v) (v := p i) (w := w)
              have htri2 := hconn.dist_triangle (u := v) (v := p j) (w := w)
              have hvi : G.dist v (p i) = i.val := by
                exact (hrdist i.val hi).1
              have hjw : G.dist (p j) w = n - 1 - j.val := (hrdist j.val hj).2
              have htri := hconn.dist_triangle (u := v) (v := p i) (w := w)
              have htri' : G.dist v w ≤
                  G.dist v (p i) + G.dist (p i) (p j) + G.dist (p j) w := by
                calc G.dist v w ≤ G.dist v (p i) + G.dist (p i) w :=
                      hconn.dist_triangle
                  _ ≤ G.dist v (p i) +
                        (G.dist (p i) (p j) + G.dist (p j) w) :=
                      Nat.add_le_add_left hconn.dist_triangle _
                  _ = G.dist v (p i) + G.dist (p i) (p j) +
                        G.dist (p j) w := by ring
              rw [Nat.dist_eq_sub_of_le h]
              omega
            · have hvi : G.dist v (p j) = j.val := by
                exact (hrdist j.val hj).1
              have hiw : G.dist (p i) w = n - 1 - i.val := (hrdist i.val hi).2
              have htri' : G.dist v w ≤
                  G.dist v (p j) + G.dist (p j) (p i) + G.dist (p i) w := by
                calc G.dist v w ≤ G.dist v (p j) + G.dist (p j) w :=
                      hconn.dist_triangle
                  _ ≤ G.dist v (p j) +
                        (G.dist (p j) (p i) + G.dist (p i) w) :=
                      Nat.add_le_add_left hconn.dist_triangle _
                  _ = G.dist v (p j) + G.dist (p j) (p i) +
                        G.dist (p i) w := by ring
              rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h,
                SimpleGraph.dist_comm]
              omega
          exact le_antisymm hle hge
        have hinjp : Function.Injective p := by
          intro i j hij
          have h := hgeo i j
          rw [hij, SimpleGraph.dist_self] at h
          have hval : i.val = j.val := by
            unfold Nat.dist at h
            omega
          exact Fin.ext hval
        have hsurjp : Function.Surjective p :=
          ((Fintype.bijective_iff_injective_and_card p).mpr
            ⟨hinjp, by simp [Fintype.card_fin]; omega⟩).2
        have hn4 : n = 4 := by
          by_contra hne
          have hn5 : 5 ≤ n := by
            have h1 := hper u
            have h2 := hdegpos u
            omega
          set u2 := p ⟨2, by omega⟩ with hu2
          have hdeg2 : G.degree u2 ≤ 2 := by
            have hsub : G.neighborFinset u2 ⊆
                {p ⟨1, by omega⟩, p ⟨3, by omega⟩} := by
              intro x hx
              rw [SimpleGraph.mem_neighborFinset] at hx
              obtain ⟨j, rfl⟩ := hsurjp x
              have hdist1 : Nat.dist 2 j.val = 1 := by
                have h := hgeo ⟨2, by omega⟩ j
                rw [SimpleGraph.dist_eq_one_iff_adj.mpr hx] at h
                exact h.symm
              have hj : j.val = 1 ∨ j.val = 3 := by
                unfold Nat.dist at hdist1
                omega
              rcases hj with hj | hj
              · have : j = ⟨1, by omega⟩ := Fin.ext hj
                rw [this]
                simp
              · have : j = ⟨3, by omega⟩ := Fin.ext hj
                rw [this]
                simp
            have hcard := Finset.card_le_card hsub
            have hcard2 : ({p ⟨1, by omega⟩, p ⟨3, by omega⟩} :
                Finset (Fin n)).card ≤ 2 := Finset.card_insert_le _ _
            unfold SimpleGraph.degree
            omega
          have hecc2 : ecc G u2 ≤ n - 3 := by
            unfold ecc
            apply Finset.sup_le
            intro x _
            obtain ⟨j, rfl⟩ := hsurjp x
            have hj : j.val ≤ n - 1 := by have := j.isLt; omega
            have h2j := hgeo ⟨2, by omega⟩ j
            rw [show u2 = p ⟨2, by omega⟩ from rfl, h2j]
            have hdistle : Nat.dist 2 j.val ≤ n - 3 := by
              unfold Nat.dist
              omega
            exact hdistle
          have h := hper u2
          omega
        subst hn4
        exact ⟨rfl, p, hgeo⟩
    · intro hcase
      have hper : ∀ u : Fin n, ecc G u + G.degree u = n := by
        rcases hcase with hcompl | ⟨hn4, p, hgeo⟩
        · intro u
          have hdeg_ge : n - 2 ≤ G.degree u := by
            have h1 := auxDegCompl G u
            have h2 := hcompl u
            have h3 := auxDegLe G u
            omega
          have hdeg_le := auxDegLe G u
          rcases (by omega : G.degree u = n - 1 ∨ G.degree u = n - 2) with hd | hd
          · have hecc : ecc G u = 1 := by
              apply le_antisymm
              · unfold ecc
                apply Finset.sup_le
                intro x _
                by_cases hx : x = u
                · subst hx; simp
                · have hadj : G.Adj u x := by
                    by_contra hna
                    have hsub : G.neighborFinset u ⊆ univ.erase u := by
                      intro w hw
                      rw [SimpleGraph.mem_neighborFinset] at hw
                      exact mem_erase.mpr
                        ⟨fun h => by rw [h] at hw; exact G.irrefl hw, mem_univ w⟩
                    have hcard : (G.neighborFinset u).card =
                        (univ.erase u).card := by
                      rw [card_erase_of_mem (mem_univ u), card_univ,
                        Fintype.card_fin]
                      unfold SimpleGraph.degree at hd
                      omega
                    have heq := Finset.eq_of_subset_of_card_le hsub
                      (le_of_eq hcard.symm)
                    have hxmem : x ∈ G.neighborFinset u := by
                      rw [heq]
                      exact mem_erase.mpr ⟨hx, mem_univ x⟩
                    rw [SimpleGraph.mem_neighborFinset] at hxmem
                    exact hna hxmem
                  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
              · obtain ⟨y, hy⟩ : ∃ y : Fin n, y ≠ u := by
                  by_cases hu0 : u = ⟨0, by omega⟩
                  · exact ⟨⟨1, by omega⟩, by
                      rw [hu0]; simp⟩
                  · exact ⟨⟨0, by omega⟩, fun h => hu0 h.symm⟩
                have hle := auxDistLe G u y
                have hpos : 0 < G.dist u y := by
                  rw [Nat.pos_iff_ne_zero]
                  intro h0
                  exact hy ((hconn.dist_eq_zero_iff.mp h0).symm)
                omega
            omega
          · have hecc : ecc G u = 2 := by
              apply le_antisymm
              · unfold ecc
                apply Finset.sup_le
                intro x _
                by_cases hx : x = u
                · subst hx; simp
                by_cases hadj : G.Adj u x
                · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]; omega
                · obtain ⟨y, hy⟩ :=
                    (SimpleGraph.degree_pos_iff_exists_adj G x).mp (hdegpos x)
                  have hyu : y ≠ u := by
                    intro h
                    subst h
                    exact hadj hy.symm
                  have hadjuy : G.Adj u y := by
                    by_contra hna
                    have hmemx : x ∈ Gᶜ.neighborFinset u := by
                      rw [SimpleGraph.mem_neighborFinset,
                        SimpleGraph.compl_adj]
                      exact ⟨fun h => hx h.symm, hadj⟩
                    have hmemy : y ∈ Gᶜ.neighborFinset u := by
                      rw [SimpleGraph.mem_neighborFinset,
                        SimpleGraph.compl_adj]
                      exact ⟨fun h => hyu h.symm, hna⟩
                    have hxy : x ≠ y := by
                      intro h
                      subst h
                      exact G.irrefl hy
                    have hcard : 2 ≤ Gᶜ.degree u := by
                      unfold SimpleGraph.degree
                      have hsub : ({x, y} : Finset (Fin n)) ⊆
                          Gᶜ.neighborFinset u := by
                        intro w hw
                        simp only [mem_insert, mem_singleton] at hw
                        rcases hw with rfl | rfl
                        · exact hmemx
                        · exact hmemy
                      have h := Finset.card_le_card hsub
                      rwa [Finset.card_pair hxy] at h
                    have hle := hcompl u
                    omega
                  have htri := hconn.dist_triangle (u := u) (v := y) (w := x)
                  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadjuy,
                    SimpleGraph.dist_eq_one_iff_adj.mpr hy.symm] at htri
                  omega
              · have hex : ∃ x : Fin n, x ≠ u ∧ ¬ G.Adj u x := by
                  by_contra hcon
                  push_neg at hcon
                  have hsub : univ.erase u ⊆ G.neighborFinset u := by
                    intro w hw
                    rw [mem_erase] at hw
                    rw [SimpleGraph.mem_neighborFinset]
                    exact hcon w hw.1
                  have hcard := Finset.card_le_card hsub
                  rw [card_erase_of_mem (mem_univ u), card_univ,
                    Fintype.card_fin] at hcard
                  unfold SimpleGraph.degree at hd
                  omega
                obtain ⟨x, hxu, hxna⟩ := hex
                have hle := auxDistLe G u x
                have hge : 2 ≤ G.dist u x := by
                  by_contra hlt
                  interval_cases hdist : G.dist u x
                  · exact hxu (hconn.dist_eq_zero_iff.mp hdist).symm
                  · exact hxna
                      (SimpleGraph.dist_eq_one_iff_adj.mp hdist)
                omega
            omega
        · subst hn4
          intro u
          have hinjp : Function.Injective p := by
            intro i j hij
            have h := hgeo i j
            rw [hij, SimpleGraph.dist_self] at h
            have hval : i.val = j.val := by
              unfold Nat.dist at h
              omega
            exact Fin.ext hval
          have hsurjp : Function.Surjective p :=
            Finite.injective_iff_surjective.mp hinjp
          obtain ⟨i, rfl⟩ := hsurjp u
          have hecc : ecc G (p i) = max i.val (3 - i.val) := by
            apply le_antisymm
            · unfold ecc
              apply Finset.sup_le
              intro x _
              obtain ⟨j, rfl⟩ := hsurjp x
              rw [hgeo]
              have hi := i.isLt
              have hj := j.isLt
              unfold Nat.dist
              omega
            · apply max_le
              · have h := auxDistLe G (p i) (p 0)
                have hdist := hgeo i 0
                have h0v : (0 : Fin 4).val = 0 := rfl
                rw [h0v] at hdist
                unfold Nat.dist at hdist
                omega
              · have h := auxDistLe G (p i) (p 3)
                have hdist := hgeo i 3
                have h3v : (3 : Fin 4).val = 3 := rfl
                rw [h3v] at hdist
                have hi := i.isLt
                unfold Nat.dist at hdist
                omega
          have hdeg : G.degree (p i) =
              (@Finset.filter (Fin 4) (fun jj => Nat.dist i.val jj.val = 1)
                (fun jj => Nat.decEq _ _) univ).card := by
            have hset : G.neighborFinset (p i) =
                (@Finset.filter (Fin 4) (fun jj => Nat.dist i.val jj.val = 1)
                  (fun jj => Nat.decEq _ _) univ).image p := by
              ext x
              obtain ⟨jj, hjj⟩ := hsurjp x
              rw [← hjj]
              constructor
              · intro hadj
                rw [SimpleGraph.mem_neighborFinset] at hadj
                rw [mem_image]
                refine ⟨jj, ?_, rfl⟩
                rw [mem_filter]
                refine ⟨mem_univ jj, ?_⟩
                have h := hgeo i jj
                rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at h
                exact h.symm
              · intro hmem
                rw [mem_image] at hmem
                obtain ⟨k, hk, hpk⟩ := hmem
                rw [mem_filter] at hk
                have hkj : jj = k := (hinjp hpk).symm
                subst hkj
                rw [SimpleGraph.mem_neighborFinset]
                have h := hgeo i jj
                rw [hk.2] at h
                exact SimpleGraph.dist_eq_one_iff_adj.mp h
            unfold SimpleGraph.degree
            rw [hset, Finset.card_image_of_injOn]
            intro a _ b _ hab
            exact hinjp hab
          have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
            fin_cases i <;> simp
          rcases hi_cases with rfl | rfl | rfl | rfl <;>
            rw [hecc, hdeg] <;> decide
      rw [hsum_eq, hrhs]
      apply Finset.sum_congr rfl
      intro u _
      rw [hper u]

end Sub.S9351
