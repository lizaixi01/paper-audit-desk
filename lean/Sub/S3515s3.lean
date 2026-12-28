import Mathlib
import Audit.A3515
import Audit.A3515s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3515s3

open Matrix Finset Audit.A3515 Audit.A3515s3

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Matrix ι ι ℝ}

noncomputable def coord (h : A.IsHermitian) (v : ι → ℝ) :=
  (↑(star h.eigenvectorUnitary) : Matrix ι ι ℝ) *ᵥ v

lemma rebuild (h : A.IsHermitian) (v : ι → ℝ) :
    (h.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ coord h v = v := by
  rw [coord, Matrix.mulVec_mulVec, Unitary.coe_mul_star_self, Matrix.one_mulVec]

lemma hasCoord (h : A.IsHermitian) {v : ι → ℝ} (hv : v ≠ 0) :
    ∃ i, coord h v i ≠ 0 := by
  by_contra! hz
  have he : coord h v = 0 := funext hz
  apply hv
  simpa [he] using (rebuild h v).symm

lemma eigenCoord (h : A.IsHermitian) {v : ι → ℝ} {r : ℝ}
    (ev : A *ᵥ v = r • v) (i : ι) (hn : coord h v i ≠ 0) :
    h.eigenvalues i = r := by
  have D := h.conjStarAlgAut_star_eigenvectorUnitary
  simp only [Unitary.conjStarAlgAut_star_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at D
  have he := congrArg (fun M : Matrix ι ι ℝ => M *ᵥ coord h v) D
  rw [← Matrix.mulVec_mulVec, rebuild, ← Matrix.mulVec_mulVec, ev,
      Matrix.mulVec_smul] at he
  have eq := (congrFun he i).symm
  rw [Matrix.mulVec_diagonal] at eq
  apply mul_right_cancel₀ hn
  exact eq

lemma oneSlot (h : A.IsHermitian) (i : ι) (hi : 0 < h.eigenvalues i)
    (only : ∀ j, 0 < h.eigenvalues j → j = i) {v : ι → ℝ}
    (ev : A *ᵥ v = h.eigenvalues i • v) (j : ι) (hne : j ≠ i) :
    coord h v j = 0 := by
  by_contra hn
  exact hne (only j ((eigenCoord h ev j hn).symm ▸ hi))

lemma eigEq (h : A.IsHermitian) : ExactlyOnePosEig A ↔ HasExactlyOnePositiveEigenvalue A := by
  let b : ι → ι → ℝ := fun i => ⇑(h.eigenvectorBasis i)
  have nz (i : ι) : b i ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (h.eigenvectorBasis.orthonormal.ne_zero i)
  have ev (i : ι) : A *ᵥ b i = h.eigenvalues i • b i := h.mulVec_eigenvectorBasis i
  constructor
  · rintro ⟨h', hc⟩
    change (univ.filter (fun j => 0 < h.eigenvalues j)).card = 1 at hc
    obtain ⟨i,he⟩ := Finset.card_eq_one.mp hc
    have hi : 0 < h.eigenvalues i := by
      have a := Finset.mem_singleton_self i
      rw [← he] at a
      exact (Finset.mem_filter.mp a).2
    have only (j : ι) (hj : 0 < h.eigenvalues j) : j = i := by
      apply Finset.mem_singleton.mp
      rw [← he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩
    refine ⟨_, hi, ⟨b i,nz _,ev _⟩, ?_, ?_⟩
    · rintro r hr ⟨v,hv,e⟩
      obtain ⟨j,hn⟩ := hasCoord h hv
      have eq := eigenCoord h e j hn
      rw [← eq, only j (eq.symm ▸ hr)]
    · intro v w hv _ ev' ew
      have v0 : coord h v i ≠ 0 := by
        obtain ⟨j,hn⟩ := hasCoord h hv
        by_cases hj : j = i
        · exact hj ▸ hn
        · exact False.elim (hn (oneSlot h i hi only ev' j hj))
      let c := coord h w i / coord h v i
      refine ⟨c, ?_⟩
      have eq : coord h w = c • coord h v := by
        funext j
        rw [Pi.smul_apply, smul_eq_mul]
        by_cases hj : j = i
        · subst j; exact (div_mul_cancel₀ _ v0).symm
        · rw [oneSlot h i hi only ev' j hj, oneSlot h i hi only ew j hj, mul_zero]
      calc
        w = (h.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ coord h w := (rebuild h w).symm
        _ = c • v := by rw [eq, Matrix.mulVec_smul, rebuild]
  · rintro ⟨r,hr,⟨v,hv,e⟩,uniq,line⟩
    obtain ⟨i,hi⟩ := hasCoord h hv
    have ei := eigenCoord h e i hi
    refine ⟨h, Finset.card_eq_one.mpr ⟨i,?_⟩⟩
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hj
      have ej := uniq _ hj ⟨b j, nz j, ev j⟩
      obtain ⟨c,hc⟩ := line (b i) (b j) (nz i) (nz j)
        (by rw [ev,ei]) (by rw [ev,ej])
      by_contra hn
      have eq := congrArg (coord h) hc
      change coord h (b j) = coord h (c • b i) at eq
      have eb (k : ι) : coord h (b k) = Pi.single k 1 := h.star_eigenvectorUnitary_mulVec k
      rw [eb, show coord h (c • b i) = c • coord h (b i) from Matrix.mulVec_smul _ _ _, eb] at eq
      have z := congrFun eq j
      simp [hn] at z
    · rintro rfl; exact ei.symm ▸ hr

lemma counts (K V : Type) [Field K] [AddCommGroup V] [Module K V] [DecidableEq V]
    (M : Finset V) (i j : V) :
    basisCountWithin K V M {i,j} = basisCountContaining K V M i j := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro B
  simp [configBasis, Finset.insert_subset_iff, and_comm, and_assoc, and_left_comm]

lemma sameHr (K V : Type) [Field K] [AddCommGroup V] [Module K V] [DecidableEq V]
    (M : Finset V) : hrMat K V M = hrMatrix K V M := by
  ext i j
  by_cases e : i = j <;> simp [hrMat, hrMatrix, e, counts]

lemma hrH (K V : Type) [Field K] [AddCommGroup V] [Module K V] [DecidableEq V]
    (M : Finset V) : (hrMat K V M).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  by_cases e : i = j
  · subst j; rfl
  · simp [hrMat, e, Ne.symm e, Finset.pair_comm]

theorem solution : Audit.A3515.claim_3 ↔ Audit.A3515s3.claim_1 := by
  constructor
  · intro h K V _ _ _ M hr hs
    classical
    rw [← sameHr]
    exact (eigEq (hrH K V M)).mp (h K V M hs hr)
  · intro h K V _ _ _ _ M hs hr
    apply (eigEq (hrH K V M)).mpr
    rw [sameHr]
    exact h K V M hr hs

end Sub.S3515s3
