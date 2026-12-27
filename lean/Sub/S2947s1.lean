import Mathlib
import Audit.A2947
import Audit.A2947s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2947s1

open Audit.A2947 Audit.A2947s1

variable {k n : ℕ}

private def border (e : Fin k ↪o Fin n) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if h : j < k then (e ⟨j, h⟩).val + 1 else n + 1

private theorem border_at (e : Fin k ↪o Fin n) (i : Fin k) :
    border e (i.val + 1) = (e i).val + 1 := by
  simp [border, i.isLt]

private theorem axis_iff (a : ℕ → ℕ) :
    ((∀ i, 1 ≤ i → i ≤ k → 1 ≤ a i ∧ a i ≤ n) ∧
     (∀ i j, 1 ≤ i → i < j → j ≤ k → a i < a j)) ↔
    ∃ e : Fin k ↪o Fin n, ∀ i : Fin k, a (i.val + 1) = (e i).val + 1 := by
  constructor
  · rintro ⟨hb, hm⟩
    have h (i : Fin k) := hb (i.val + 1) (by omega) (by omega)
    let f : Fin k → Fin n := fun i =>
      ⟨a (i.val + 1) - 1, by
        have := h i
        omega⟩
    have hf (i : Fin k) : a (i.val + 1) = (f i).val + 1 := by
      exact (Nat.sub_add_cancel (h i).1).symm
    have hs : StrictMono f := by
      intro i j hij
      have ht := hm (i.val + 1) (j.val + 1) (by omega) (by omega) (by omega)
      rw [hf i, hf j] at ht
      exact Nat.lt_of_succ_lt_succ ht
    exact ⟨OrderEmbedding.ofStrictMono f hs, hf⟩
  · rintro ⟨e, h⟩
    constructor
    · intro i hi hi'
      let x : Fin k := ⟨i - 1, by omega⟩
      have hx : x.val + 1 = i := Nat.sub_add_cancel hi
      rw [← hx, h x]
      omega
    · intro i j hi hij hj
      let x : Fin k := ⟨i - 1, by omega⟩
      let y : Fin k := ⟨j - 1, by omega⟩
      have hx : x.val + 1 = i := Nat.sub_add_cancel hi
      have hy : y.val + 1 = j := Nat.sub_add_cancel (by omega)
      rw [← hx, ← hy, h x, h y]
      exact Nat.succ_lt_succ (e.strictMono (show x < y by omega))

private theorem borders_cond (e b : Fin k ↪o Fin n) :
    meshEmbeddingCond k n (border e) (border b) := by
  have ha := (axis_iff (k := k) (n := n) (border e)).mpr ⟨e, border_at e⟩
  have hb := (axis_iff (k := k) (n := n) (border b)).mpr ⟨b, border_at b⟩
  exact ⟨rfl, rfl, by simp [border], by simp [border], ha.1, hb.1, ha.2, hb.2⟩

private theorem box_index (S : Finset (Fin n)) (h : S.card = k) (i : Fin k) :
    (boxCoord S h (S.orderEmbOfFin h i)).val = i.val := by
  let e := S.orderEmbOfFin h
  change (S.filter (· < e i)).card = i.val
  have hf : Finset.univ.filter (fun j : Fin k => e j < e i) = Finset.Iio i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.lt_iff_lt, Finset.mem_Iio]
  calc
    _ = ((Finset.univ.image e).filter (· < e i)).card := by
      rw [show Finset.univ.image e = S from S.image_orderEmbOfFin_univ h]
    _ = i.val := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ e.injective, hf, Fin.card_Iio]

private theorem box_before (S : Finset (Fin n)) (h : S.card = k) (x : Fin n) (i : Fin k) :
    S.orderEmbOfFin h i < x ↔ i.val < (boxCoord S h x).val := by
  let y := S.orderEmbOfFin h i
  have hr : (S.filter (· < y)).card = i.val := box_index S h i
  change y < x ↔ i.val < (S.filter (· < x)).card
  rw [← hr]
  have hsub {a b : Fin n} (hab : a ≤ b) : S.filter (· < a) ⊆ S.filter (· < b) := by
    intro z hz
    obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hs, lt_of_lt_of_le ha hab⟩
  constructor
  · intro hy
    apply Finset.card_lt_card
    refine ⟨hsub hy.le, ?_⟩
    intro hs
    have hm : y ∈ S := S.orderEmbOfFin_mem h i
    exact (lt_irrefl y) (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hm, hy⟩))).2
  · intro hc
    apply lt_of_not_ge
    intro hxy
    exact (not_le_of_gt hc) (Finset.card_le_card (hsub hxy))

private theorem gap_iff (S : Finset (Fin n)) (h : S.card = k) (a : ℕ → ℕ)
    (h0 : a 0 = 0) (hk : a (k + 1) = n + 1)
    (ha : ∀ i : Fin k, a (i.val + 1) = (S.orderEmbOfFin h i).val + 1)
    (x : Fin n) (r : Fin (k + 1)) :
    (a r.val + 1 ≤ x.val + 1 ∧ x.val + 1 ≤ a (r.val + 1) - 1) ↔
      x ∉ S ∧ boxCoord S h x = r := by
  have low (j : ℕ) (hj : j ≤ k) : a j ≤ x.val ↔ j ≤ (boxCoord S h x).val := by
    cases j with
    | zero => simp [h0]
    | succ j =>
      let i : Fin k := ⟨j, hj⟩
      change a (i.val + 1) ≤ x.val ↔ i.val < (boxCoord S h x).val
      rw [ha i]
      exact box_before S h x i
  have hl := low r.val (by omega)
  constructor
  · rintro ⟨l, u⟩
    have he : (boxCoord S h x).val = r.val := by
      refine le_antisymm ?_ (hl.mp (Nat.le_of_succ_le_succ l))
      apply le_of_not_gt
      intro hr
      have := (low (r.val + 1) (by omega)).mpr hr
      omega
    refine ⟨fun hx => ?_, Fin.ext he⟩
    rw [← S.image_orderEmbOfFin_univ h] at hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    have hir : i.val = r.val := by
      rw [← box_index S h i, hi, he]
    rw [← hir, ha i, hi] at u
    omega
  · rintro ⟨hx, he⟩
    have hr := congrArg Fin.val he
    refine ⟨Nat.succ_le_succ (hl.mpr hr.ge), ?_⟩
    by_cases ht : r.val < k
    · let i : Fin k := ⟨r.val, ht⟩
      have hlt : x < S.orderEmbOfFin h i := by
        have hne : x ≠ S.orderEmbOfFin h i :=
          fun hh => hx (hh.symm ▸ S.orderEmbOfFin_mem h i)
        have hn : ¬ S.orderEmbOfFin h i < x := by
          rw [box_before S h x i, hr]
          exact lt_irrefl r.val
        exact lt_of_le_of_ne (le_of_not_gt hn) hne
      change x.val + 1 ≤ a (i.val + 1) - 1
      rw [ha i]
      omega
    · rw [show r.val = k by omega, hk]
      omega

variable (π : Equiv.Perm (Fin k)) (R : Finset (Fin (k + 1) × Fin (k + 1)))
  (τ : Equiv.Perm (Fin n))

private def plotPt (x : Fin n) : ℕ × ℕ := (x.val + 1, (τ x).val + 1)

private theorem plotPt_inj : Function.Injective (plotPt τ) := by
  intro x y h
  exact Fin.ext (Nat.succ.inj (congrArg Prod.fst h))

private theorem shade_iff (S : Finset (Fin n)) (h : S.card = k)
    (t : (S.image τ).card = k) (a b : ℕ → ℕ) (hab : meshEmbeddingCond k n a b)
    (ha : ∀ i : Fin k, a (i.val + 1) = (S.orderEmbOfFin h i).val + 1)
    (hb : ∀ i : Fin k, b (i.val + 1) = ((S.image τ).orderEmbOfFin t i).val + 1) :
    (∀ x : Fin n, x ∉ S → (boxCoord S h x, boxCoord (S.image τ) t (τ x)) ∉ R) ↔
    (∀ r : Fin (k + 1) × Fin (k + 1), r ∈ R → ∀ q : ℕ × ℕ, q ∈ meshPlot τ →
      ¬ (a r.1.val + 1 ≤ q.1 ∧ q.1 ≤ a (r.1.val + 1) - 1 ∧
         b r.2.val + 1 ≤ q.2 ∧ q.2 ≤ b (r.2.val + 1) - 1)) := by
  obtain ⟨a0, b0, ak, bk, _⟩ := hab
  have gx := gap_iff S h a a0 ak ha
  have gy := gap_iff (S.image τ) t b b0 bk hb
  constructor
  · intro H r hr q hq
    unfold meshPlot at hq
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq
    rintro ⟨xl, xu, yl, yu⟩
    obtain ⟨hx, ex⟩ := (gx x r.1).mp ⟨xl, xu⟩
    have ey := ((gy (τ x) r.2).mp ⟨yl, yu⟩).2
    apply H x hx
    rw [ex, ey]
    exact hr
  · intro H x hx hr
    have hy : τ x ∉ S.image τ := by
      intro hm
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hm
      exact hx (τ.injective he ▸ hy)
    have X := (gx x (boxCoord S h x)).mpr ⟨hx, rfl⟩
    have Y := (gy (τ x) (boxCoord (S.image τ) t (τ x))).mpr ⟨hy, rfl⟩
    exact H _ hr (plotPt τ x) (Finset.mem_image_of_mem (plotPt τ) (Finset.mem_univ x))
      ⟨X.1, X.2, Y.1, Y.2⟩

private theorem plot_image (e d : Fin k ↪o Fin n) (a b : ℕ → ℕ)
    (ha : ∀ i : Fin k, a (i.val + 1) = (e i).val + 1)
    (hb : ∀ i : Fin k, b (i.val + 1) = (d i).val + 1)
    (he : ∀ i, τ (e i) = d (π i)) :
    (Finset.univ.image e).image (plotPt τ) =
      Finset.univ.image (fun i : Fin k => (a (i.val + 1), b ((π i).val + 1))) := by
  have hf : plotPt τ ∘ e =
      (fun i : Fin k => (a (i.val + 1), b ((π i).val + 1))) := by
    funext i
    simp only [Function.comp_apply, plotPt, ha, hb, he]
  rw [Finset.image_image, hf]

private theorem to_plot (S : Finset (Fin n)) (hs : isMeshOcc π R τ S) :
    meshOccurrence π (↑R) τ (S.image (plotPt τ)) := by
  obtain ⟨h, hp, hz⟩ := hs
  have t : (S.image τ).card = k := (Finset.card_image_of_injective S τ.injective).trans h
  let e := S.orderEmbOfFin h
  let d := (S.image τ).orderEmbOfFin t
  have hm : StrictMono (fun j => τ (e (π.symm j))) := by
    intro i j hij
    apply (hp (π.symm i) (π.symm j)).mpr
    simpa only [Equiv.apply_symm_apply] using hij
  have hu := Finset.orderEmbOfFin_unique t (f := fun j => τ (e (π.symm j)))
    (fun j => Finset.mem_image_of_mem τ (S.orderEmbOfFin_mem h (π.symm j))) hm
  have he (i : Fin k) : τ (e i) = d (π i) := by
    simpa only [Equiv.symm_apply_apply] using congrFun hu (π i)
  have hc := borders_cond e d
  refine ⟨Finset.image_subset_image (Finset.subset_univ S), border e, border d, hc, ?_, ?_⟩
  · have hw := plot_image π τ e d (border e) (border d) (border_at e) (border_at d) he
    rw [show Finset.univ.image e = S from S.image_orderEmbOfFin_univ h] at hw
    exact hw
  · exact (shade_iff R τ S h t _ _ hc (border_at e) (border_at d)).mp hz

private theorem from_plot (ω : Finset (ℕ × ℕ)) (hw : meshOccurrence π (↑R) τ ω) :
    ∃ S, isMeshOcc π R τ S ∧ S.image (plotPt τ) = ω := by
  obtain ⟨hsub, a, b, hc, hω, hz⟩ := hw
  obtain ⟨ba, bb, ma, mb⟩ := hc.2.2.2.2
  obtain ⟨e, ha⟩ := (axis_iff (k := k) (n := n) a).mp ⟨ba, ma⟩
  obtain ⟨d, hb⟩ := (axis_iff (k := k) (n := n) b).mp ⟨bb, mb⟩
  have he (i : Fin k) : τ (e i) = d (π i) := by
    have hi : ((e i).val + 1, (d (π i)).val + 1) ∈ ω := by
      rw [hω, ← ha i, ← hb (π i)]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hm := hsub hi
    unfold meshPlot at hm
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
    have hx' : x = e i := Fin.ext (Nat.succ.inj (congrArg Prod.fst hx))
    rw [← hx']
    exact Fin.ext (Nat.succ.inj (congrArg Prod.snd hx))
  let S := Finset.univ.image e
  have h : S.card = k := by
    change (Finset.univ.image e).card = k
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  have t : (S.image τ).card = k := (Finset.card_image_of_injective S τ.injective).trans h
  have mem (i : Fin k) : e i ∈ S := Finset.mem_image_of_mem e (Finset.mem_univ i)
  have ex : e = S.orderEmbOfFin h := Finset.orderEmbOfFin_unique' h (f := e) mem
  have ey : d = (S.image τ).orderEmbOfFin t := by
    apply Finset.orderEmbOfFin_unique' t
    intro i
    obtain ⟨j, rfl⟩ := π.surjective i
    rw [← he]
    exact Finset.mem_image_of_mem τ (mem j)
  refine ⟨S, ⟨h, ?_, ?_⟩, (plot_image π τ e d a b ha hb he).trans hω.symm⟩
  · intro i j
    change τ (S.orderEmbOfFin h i) < τ (S.orderEmbOfFin h j) ↔ π i < π j
    rw [← ex, he, he, d.lt_iff_lt]
  · rw [ex] at ha
    rw [ey] at hb
    exact (shade_iff R τ S h t a b hc ha hb).mpr hz

private theorem mesh_count_eq : meshCount k π R n τ = meshPatternCount π (↑R) τ := by
  have mem (S : Finset (Fin n)) : S ∈ meshOccs k π R n τ ↔ isMeshOcc π R τ S := by
    unfold meshOccs
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨And.right, fun hs => ⟨⟨Finset.subset_univ S, ?_⟩, hs⟩⟩
    obtain ⟨h, _⟩ := hs
    exact h
  let f : ↥(meshOccs k π R n τ) →
      {ω : Finset (ℕ × ℕ) // meshOccurrence π (↑R) τ ω} :=
    fun S => ⟨S.val.image (plotPt τ), to_plot π R τ S.val ((mem S.val).mp S.property)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro S T h
      apply Subtype.ext
      apply Finset.image_injective (plotPt_inj τ)
      exact congrArg Subtype.val h
    · intro ω
      obtain ⟨S, hs, he⟩ := from_plot π R τ ω.val ω.property
      exact ⟨⟨S, (mem S).mpr hs⟩, Subtype.ext he⟩
  have h := Nat.card_congr (Equiv.ofBijective f hf)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
  exact h

private theorem mesh_sum_eq :
    (∑ m ∈ Finset.range (n + 1), ∑ σ : Equiv.Perm (Fin m),
      (-1 : ℂ) ^ ((m : ℤ) - (k : ℤ)) * (meshCount k π (meshCompl k R) m σ : ℂ) *
        (classicalCount m σ n τ : ℂ)) =
    ∑ m ∈ Finset.range (n + 1), ∑ σ : Equiv.Perm (Fin m),
      reciprocityCoeff π (↑R) m σ * (meshPatternCount σ ∅ τ : ℂ) := by
  have hc : (↑(meshCompl k R) : Set (Fin (k + 1) × Fin (k + 1))) =
      {r | r ∉ (↑R : Set (Fin (k + 1) × Fin (k + 1)))} := by
    ext r
    simp [meshCompl]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun σ _ => ?_
  unfold classicalCount reciprocityCoeff
  rw [mesh_count_eq π (meshCompl k R) σ, mesh_count_eq σ ∅ τ, hc, Finset.coe_empty]

theorem solution : Audit.A2947.claim_1 ↔ Audit.A2947s1.claim_1 := by
  classical
  constructor
  · intro H k π R τ
    have h := H k π R.toFinset τ.1 τ.2
    rw [mesh_count_eq, mesh_sum_eq, Set.coe_toFinset] at h
    exact h
  · intro H k π R n τ
    rw [mesh_count_eq, mesh_sum_eq]
    exact H k π (↑R) ⟨n, τ⟩

end Sub.S2947s1
