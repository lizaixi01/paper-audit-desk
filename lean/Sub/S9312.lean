import Mathlib
import Audit.A8662

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9312

open Audit.A8662

theorem w65_mem_interSet {n : ℕ} {S : Finset (Finset (Fin n))} {x : Fin n} :
    x ∈ interSet S ↔ ∀ B ∈ S, x ∈ B := by
  simp [interSet]

theorem w65_interSet_pair {n : ℕ} (B C : Finset (Fin n)) :
    interSet {B, C} = B ∩ C := by
  ext x
  simp [w65_mem_interSet]

def w65_unionFam {n s : ℕ} (B : Fin s -> Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  Finset.univ.image (fun S : Finset (Fin s) => S.biUnion B)

theorem w65_mem_unionFam {n s : ℕ} {B : Fin s -> Finset (Fin n)}
    {X : Finset (Fin n)} :
    X ∈ w65_unionFam B ↔ ∃ S : Finset (Fin s), X = S.biUnion B := by
  simp only [w65_unionFam, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨S, h⟩
    exact ⟨S, h.symm⟩
  · rintro ⟨S, h⟩
    exact ⟨S, h.symm⟩

theorem w65_block_subset_union {n s : ℕ} {B : Fin s -> Finset (Fin n)}
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hne : ∀ i, (B i).Nonempty) {S : Finset (Fin s)} {i : Fin s} :
    i ∈ S ↔ B i ⊆ S.biUnion B := by
  constructor
  · intro hi
    exact Finset.subset_biUnion_of_mem B hi
  · intro hsub
    obtain ⟨x, hx⟩ := hne i
    have hxU := hsub hx
    simp only [Finset.mem_biUnion] at hxU
    obtain ⟨j, hjS, hxj⟩ := hxU
    by_cases hij : i = j
    · rwa [hij]
    · exfalso
      have hd : Disjoint (B i) (B j) := hdisj hij
      rw [Finset.disjoint_left] at hd
      exact hd hx hxj

theorem w65_unionFam_card {n s : ℕ} {B : Fin s -> Finset (Fin n)}
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hne : ∀ i, (B i).Nonempty) :
    (w65_unionFam B).card = 2 ^ s := by
  unfold w65_unionFam
  rw [Finset.card_image_of_injOn]
  · simp
  · intro S _ T _ hST
    change S.biUnion B = T.biUnion B at hST
    ext i
    rw [w65_block_subset_union hdisj hne, w65_block_subset_union hdisj hne, hST]

theorem w65_biUnion_card_mod {n s ell : ℕ} {B : Fin s -> Finset (Fin n)}
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hcard : ∀ i, ell ∣ (B i).card) (S : Finset (Fin s)) :
    (S.biUnion B).card % ell = 0 := by
  rw [Finset.card_biUnion]
  · apply Nat.mod_eq_zero_of_dvd
    apply Finset.dvd_sum
    intro i _
    exact hcard i
  · intro i _ j _ hij
    exact hdisj hij

theorem w65_inter_unionFam_mod {n s ell : ℕ} {B : Fin s -> Finset (Fin n)}
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hcard : ∀ i, ell ∣ (B i).card)
    {T : Finset (Finset (Fin n))} (hT : T ⊆ w65_unionFam B)
    (hne : T.Nonempty) :
    (interSet T).card % ell = 0 := by
  classical
  set I := Finset.univ.filter (fun i => ∀ X ∈ T, B i ⊆ X) with hI
  have hinter : interSet T = I.biUnion B := by
    ext x
    constructor
    · intro hx
      rw [w65_mem_interSet] at hx
      obtain ⟨X0, hX0⟩ := hne
      obtain ⟨S0, rfl⟩ := w65_mem_unionFam.mp (hT hX0)
      have hxU := hx (S0.biUnion B) hX0
      simp only [Finset.mem_biUnion] at hxU
      obtain ⟨i, hiS0, hxi⟩ := hxU
      have hiI : i ∈ I := by
        simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and]
        intro X hX
        obtain ⟨S, rfl⟩ := w65_mem_unionFam.mp (hT hX)
        have hxX := hx (S.biUnion B) hX
        simp only [Finset.mem_biUnion] at hxX
        obtain ⟨j, hjS, hxj⟩ := hxX
        have hij : i = j := by
          by_contra hij
          have hd : Disjoint (B i) (B j) := hdisj hij
          rw [Finset.disjoint_left] at hd
          exact hd hxi hxj
        rw [hij]
        exact Finset.subset_biUnion_of_mem B hjS
      exact Finset.mem_biUnion.mpr ⟨i, hiI, hxi⟩
    · intro hx
      simp only [Finset.mem_biUnion] at hx
      obtain ⟨i, hiI, hxi⟩ := hx
      rw [w65_mem_interSet]
      intro X hX
      have hiI' : ∀ X ∈ T, B i ⊆ X := by
        have := Finset.mem_filter.mp hiI
        exact this.2
      exact hiI' X hX hxi
  rw [hinter]
  exact w65_biUnion_card_mod hdisj hcard I

theorem w65_strongMod_unionFam {n s ell k : ℕ}
    {B : Fin s -> Finset (Fin n)}
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hcard : ∀ i, ell ∣ (B i).card) :
    strongKwiseMod ell n k (w65_unionFam B) := by
  intro j hj1 _ T hT hTcard
  apply w65_inter_unionFam_mod hdisj hcard hT
  rw [← Finset.card_pos, hTcard]
  omega

theorem w65_kwiseEven_of_mod {n k : ℕ} {A : Finset (Finset (Fin n))}
    (h : kwiseMod 2 n k A) : kwiseEven n k A := by
  intro S hS hcard
  have := h S hS hcard
  rw [Nat.even_iff]
  exact this

def w65_block (ell n i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => i * ell ≤ x.val ∧ x.val < (i + 1) * ell)

theorem w65_mem_block {ell n i : ℕ} {x : Fin n} :
    x ∈ w65_block ell n i ↔ i * ell ≤ x.val ∧ x.val < (i + 1) * ell := by
  simp [w65_block]

theorem w65_block_card {ell n i : ℕ} (hell : 0 < ell)
    (hi : (i + 1) * ell ≤ n) : (w65_block ell n i).card = ell := by
  classical
  refine Eq.trans (Fintype.card_coe _).symm ?_
  refine Eq.trans (Fintype.card_congr ?_) (Fintype.card_fin ell)
  refine
    { toFun := fun x : (w65_block ell n i) => ⟨x.val.val - i * ell, by
        have hx := w65_mem_block.mp x.property
        rw [Nat.add_mul, one_mul] at hx
        omega⟩
      invFun := fun j : Fin ell => ⟨⟨i * ell + j.val, by
        have hj := j.isLt
        have hlt : i * ell + j.val < (i + 1) * ell := by
          rw [Nat.add_mul, one_mul]
          omega
        omega⟩, by
        rw [w65_mem_block]
        constructor
        · show i * ell ≤ i * ell + j.val
          omega
        · show i * ell + j.val < (i + 1) * ell
          have hj := j.isLt
          rw [Nat.add_mul, one_mul]
          omega⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    apply Subtype.ext
    apply Fin.ext
    show i * ell + (x.val.val - i * ell) = x.val.val
    have hx := w65_mem_block.mp x.property
    omega
  · intro j
    apply Fin.ext
    show i * ell + j.val - i * ell = j.val
    omega

theorem w65_block_disjoint {ell n i j : ℕ} (hell : 0 < ell) (hij : i ≠ j) :
    Disjoint (w65_block ell n i) (w65_block ell n j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [w65_mem_block] at hxi hxj
  apply hij
  have h1 : i < j + 1 := by
    by_contra h
    push_neg at h
    have : (j + 1) * ell ≤ i * ell :=
      Nat.mul_le_mul_right ell h
    omega
  have h2 : j < i + 1 := by
    by_contra h
    push_neg at h
    have : (i + 1) * ell ≤ j * ell :=
      Nat.mul_le_mul_right ell h
    omega
  omega

theorem w65_block_nonempty {ell n i : ℕ} (hell : 0 < ell)
    (hi : (i + 1) * ell ≤ n) : (w65_block ell n i).Nonempty := by
  refine ⟨⟨i * ell, by
    have : i * ell < (i + 1) * ell := by
      rw [Nat.add_mul, one_mul]
      omega
    omega⟩, ?_⟩
  rw [w65_mem_block]
  constructor
  · show i * ell ≤ i * ell
    exact le_refl _
  · show i * ell < (i + 1) * ell
    rw [Nat.add_mul, one_mul]
    omega

theorem w65_inter_even_blocks {n s : ℕ} {B : Fin s -> Finset (Fin n)}
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hcard : ∀ i, Even (B i).card)
    {T : Finset (Finset (Fin n))} (hne : T.Nonempty)
    (hX0 : ∃ X0 ∈ T, X0 ∈ w65_unionFam B)
    (hclosed : ∀ X ∈ T, ∀ i, (∃ x, x ∈ B i ∧ x ∈ X) -> B i ⊆ X) :
    Even (interSet T).card := by
  classical
  set I := Finset.univ.filter (fun i => ∀ X ∈ T, B i ⊆ X) with hI
  have hinter : interSet T = I.biUnion B := by
    ext x
    constructor
    · intro hx
      rw [w65_mem_interSet] at hx
      obtain ⟨X0, hX0T, hX0U⟩ := hX0
      obtain ⟨S0, rfl⟩ := w65_mem_unionFam.mp hX0U
      have hxU := hx (S0.biUnion B) hX0T
      simp only [Finset.mem_biUnion] at hxU
      obtain ⟨i, hiS0, hxi⟩ := hxU
      have hiI : i ∈ I := by
        simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and]
        intro X hX
        exact hclosed X hX i ⟨x, hxi, hx X hX⟩
      exact Finset.mem_biUnion.mpr ⟨i, hiI, hxi⟩
    · intro hx
      simp only [Finset.mem_biUnion] at hx
      obtain ⟨i, hiI, hxi⟩ := hx
      rw [w65_mem_interSet]
      intro X hX
      have hiI' : ∀ X ∈ T, B i ⊆ X := (Finset.mem_filter.mp hiI).2
      exact hiI' X hX hxi
  rw [hinter, Nat.even_iff]
  exact w65_biUnion_card_mod hdisj
    (fun i => even_iff_two_dvd.mp (hcard i)) I

theorem prove_claim_1 : claim_1 := by
  intro n k hk hn
  classical
  set B : Fin (n / 2) -> Finset (Fin n) :=
    fun i => w65_block 2 n i.val with hB
  have hbound : ∀ i : Fin (n / 2), (i.val + 1) * 2 ≤ n := by
    intro i
    have hi : i.val + 1 ≤ n / 2 := i.isLt
    calc (i.val + 1) * 2 ≤ (n / 2) * 2 := Nat.mul_le_mul_right 2 hi
      _ ≤ n := Nat.div_mul_le_self n 2
  have hcardB : ∀ i, (B i).card = 2 :=
    fun i => w65_block_card (by norm_num) (hbound i)
  have hdisj : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    apply w65_block_disjoint (by norm_num)
    intro h
    exact hij (Fin.ext h)
  have hneB : ∀ i, (B i).Nonempty :=
    fun i => w65_block_nonempty (by norm_num) (hbound i)
  have hunion_card : (w65_unionFam B).card = 2 ^ (n / 2) :=
    w65_unionFam_card hdisj hneB
  have hstrong : strongKwiseMod 2 n k (w65_unionFam B) := by
    apply w65_strongMod_unionFam hdisj
    intro i
    rw [hcardB i]
  by_cases hEven : Even n
  · refine ⟨w65_unionFam B, Or.inl ⟨B, hcardB, hdisj, rfl⟩, ?_, ?_⟩
    · exact w65_kwiseEven_of_mod (hstrong k (by omega) (le_refl k))
    · rw [if_pos hEven]
      exact hunion_card
  · have hOdd : Odd n := Nat.not_even_iff_odd.mp hEven
    have hn1 : 1 ≤ n := by
      rcases hOdd with ⟨m, hm⟩
      omega
    set i0 : Fin n := ⟨n - 1, by omega⟩ with hi0
    have hi0B : ∀ i, i0 ∉ B i := by
      intro i hi
      rw [hB] at hi
      simp only at hi
      rw [w65_mem_block] at hi
      have h1 : (i.val + 1) * 2 ≤ n - 1 := by
        have hb := hbound i
        rcases hOdd with ⟨m, hm⟩
        omega
      have h2 : i0.val = n - 1 := rfl
      omega
    have hi0U : ∀ X ∈ w65_unionFam B, i0 ∉ X := by
      intro X hX hi0X
      obtain ⟨S, rfl⟩ := w65_mem_unionFam.mp hX
      simp only [Finset.mem_biUnion] at hi0X
      obtain ⟨i, _, hi⟩ := hi0X
      exact hi0B i hi
    have hkle : k - 1 ≤ 2 ^ (n / 2) := by
      calc k - 1 ≤ 2 ^ Nat.clog 2 (k - 1) :=
            Nat.le_pow_clog (by norm_num) (k - 1)
        _ ≤ 2 ^ (n / 2) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨C, hCsub, hCcard⟩ :=
      Finset.exists_subset_card_eq (s := w65_unionFam B) (n := k - 1)
        (by rw [hunion_card]; exact hkle)
    refine ⟨w65_unionFam B ∪ C.image (fun D => insert i0 D),
      Or.inr ⟨hOdd, B, i0, C, hcardB, hdisj, hi0B, hCsub, hCcard, rfl⟩,
      ?_, ?_⟩
    · intro T hT hTcard
      by_cases hX0 : ∃ X0 ∈ T, X0 ∈ w65_unionFam B
      · have hTne : T.Nonempty :=
          Finset.card_pos.mp (by rw [hTcard]; omega)
        apply w65_inter_even_blocks hdisj _ hTne hX0
        · intro X hX i ⟨x, hxi, hxX⟩
          have hXF := hT hX
          rw [Finset.mem_union] at hXF
          rcases hXF with hXU | hXim
          · obtain ⟨S, rfl⟩ := w65_mem_unionFam.mp hXU
            have hxU := hxX
            simp only [Finset.mem_biUnion] at hxU
            obtain ⟨j, hjS, hxj⟩ := hxU
            have hij : i = j := by
              by_contra hij
              have hd : Disjoint (B i) (B j) := hdisj hij
              rw [Finset.disjoint_left] at hd
              exact hd hxi hxj
            rw [hij]
            exact Finset.subset_biUnion_of_mem B hjS
          · simp only [Finset.mem_image] at hXim
            obtain ⟨D, hDC, rfl⟩ := hXim
            have hxD : x ∈ D := by
              have hxi0 : x ≠ i0 := by
                intro h
                rw [h] at hxi
                exact hi0B i hxi
              simp only [Finset.mem_insert] at hxX
              rcases hxX with h | h
              · exact absurd h hxi0
              · exact h
            obtain ⟨S, rfl⟩ := w65_mem_unionFam.mp (hCsub hDC)
            have hxU := hxD
            simp only [Finset.mem_biUnion] at hxU
            obtain ⟨j, hjS, hxj⟩ := hxU
            have hij : i = j := by
              by_contra hij
              have hd : Disjoint (B i) (B j) := hdisj hij
              rw [Finset.disjoint_left] at hd
              exact hd hxi hxj
            rw [hij]
            exact subset_trans
              (Finset.subset_biUnion_of_mem B hjS)
              (Finset.subset_insert i0 _)
        · intro i
          rw [hcardB i]
          exact even_two
      · exfalso
        push Not at hX0
        have hTsub : T ⊆ C.image (fun D => insert i0 D) := by
          intro X hX
          have hXF := hT hX
          rw [Finset.mem_union] at hXF
          rcases hXF with hXU | hXim
          · exact absurd hXU (hX0 X hX)
          · exact hXim
        have hle := Finset.card_le_card hTsub
        rw [hTcard] at hle
        have himage : (C.image (fun D => insert i0 D)).card ≤ k - 1 := by
          calc (C.image (fun D => insert i0 D)).card ≤ C.card :=
                Finset.card_image_le
            _ = k - 1 := hCcard
        omega
    · rw [if_neg hEven]
      have hdisjF : Disjoint (w65_unionFam B)
          (C.image (fun D => insert i0 D)) := by
        rw [Finset.disjoint_left]
        intro X hXU hXim
        simp only [Finset.mem_image] at hXim
        obtain ⟨D, hDC, hXD⟩ := hXim
        have hi0X : i0 ∈ X := by
          rw [← hXD]
          exact Finset.mem_insert_self i0 D
        exact hi0U X hXU hi0X
      rw [Finset.card_union_of_disjoint hdisjF, hunion_card]
      have hinj : Set.InjOn (fun D => insert i0 D) (C : Set (Finset (Fin n))) := by
        intro D hDC E hEC hDE
        change insert i0 D = insert i0 E at hDE
        have hi0D : i0 ∉ D := hi0U D (hCsub hDC)
        have hi0E : i0 ∉ E := hi0U E (hCsub hEC)
        have h1 : (insert i0 D).erase i0 = D :=
          Finset.erase_insert hi0D
        have h2 : (insert i0 E).erase i0 = E :=
          Finset.erase_insert hi0E
        rw [hDE] at h1
        rw [h1] at h2
        exact h2
      rw [Finset.card_image_of_injOn hinj, hCcard]
      omega

theorem w65_filter_ge_card {n s : ℕ} (hs : s ≤ n) :
    (Finset.univ.filter (fun x : Fin n => s ≤ x.val)).card = n - s := by
  classical
  refine Eq.trans (Fintype.card_coe _).symm ?_
  refine Eq.trans (Fintype.card_congr ?_) (Fintype.card_fin (n - s))
  refine
    { toFun := fun x : (Finset.univ.filter (fun x : Fin n => s ≤ x.val)) =>
        ⟨x.val.val - s, by
          have hx := (Finset.mem_filter.mp x.property).2
          have hlt := x.val.isLt
          omega⟩
      invFun := fun j : Fin (n - s) => ⟨⟨s + j.val, by
        have hj := j.isLt
        omega⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        show s ≤ s + j.val
        omega⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    apply Subtype.ext
    apply Fin.ext
    show s + (x.val.val - s) = x.val.val
    have hx := (Finset.mem_filter.mp x.property).2
    omega
  · intro j
    apply Fin.ext
    show s + j.val - s = j.val
    omega

end Sub.S9312
