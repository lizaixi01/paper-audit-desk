import Mathlib
import Audit.A3522
import Audit.A3522s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3522s2

open Audit.A3522 Audit.A3522s2

private theorem norm2 {d : ℕ} (v : Fin d → ℝ) (h : v ⬝ᵥ v = 1) : v ≠ 0 := by
  intro hv
  simp [hv] at h

private theorem repr2 {d : ℕ} (L : Submodule ℝ (Fin d → ℝ)) (h : isOriginLine d L) :
    ∃ v ∈ L, v ⬝ᵥ v = 1 := by
  obtain ⟨v,hv,rfl⟩ := h
  have hp : 0 < v ⬝ᵥ v := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg (v i))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  let a := (Real.sqrt (v ⬝ᵥ v))⁻¹
  refine ⟨a • v, Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,?_⟩
  have hs := Real.sqrt_pos.2 hp
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  unfold a
  field_simp
  nlinarith [Real.sq_sqrt hp.le]

private theorem sign2 {d : ℕ} {L : Submodule ℝ (Fin d → ℝ)} (h : isOriginLine d L)
    {u v : Fin d → ℝ} (hu : u ∈ L) (hv : v ∈ L) (huu : u ⬝ᵥ u = 1) (hvv : v ⬝ᵥ v = 1) :
    ∃ a : ℝ, |a| = 1 ∧ v = a • u := by
  obtain ⟨w,_,rfl⟩ := h
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv
  have ha : a ≠ 0 := by intro ha; simp [ha] at huu
  have eq : b • w = (b / a) • (a • w) := by rw [smul_smul, div_mul_cancel₀ b ha]
  refine ⟨b/a,?_,eq⟩
  rw [eq, smul_dotProduct, dotProduct_smul, huu, smul_eq_mul, smul_eq_mul, mul_one, ← sq] at hvv
  rcases sq_eq_one_iff.mp hvv with e|e <;> simp [e]

private theorem dot2 {d : ℕ} {u v : Fin d → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    |u ⬝ᵥ v| ≤ 1 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simp only [sq] at h
  change (u ⬝ᵥ v) * (u ⬝ᵥ v) ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) at h
  rw [hu,hv] at h
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

private theorem angle2 {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    {L K : Submodule ℝ (Fin d → ℝ)} (hL : isOriginLine d L) (hK : isOriginLine d K)
    {u v : Fin d → ℝ} (hu : u ∈ L) (hv : v ∈ K) (huu : u ⬝ᵥ u = 1) (hvv : v ⬝ᵥ v = 1)
    (h : linePairAngle L K (Real.arccos a)) : |u ⬝ᵥ v| = a := by
  obtain ⟨x,hx,y,hy,hxx,hyy,h⟩ := h
  change x ⬝ᵥ x = 1 at hxx
  change y ⬝ᵥ y = 1 at hyy
  change Real.arccos |x ⬝ᵥ y| = Real.arccos a at h
  obtain ⟨c,hc,rfl⟩ := sign2 hL hu hx huu hxx
  obtain ⟨b,hb,rfl⟩ := sign2 hK hv hy hvv hyy
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, hc,hb,
    one_mul,one_mul] at h
  exact Real.arccos_injOn ⟨by linarith [abs_nonneg (u ⬝ᵥ v)],dot2 huu hvv⟩
    ⟨by linarith,ha'.le⟩ h

private theorem max2 (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) (d : ℕ) :
    maxEquiangular d a = N a d := by
  classical
  unfold maxEquiangular N
  congr 1
  ext m
  constructor
  · rintro ⟨v,hv,hp⟩
    let L := fun i : Fin m => Submodule.span ℝ ({v i} : Set (Fin d → ℝ))
    have hm (i : Fin m) : v i ∈ L i := Submodule.mem_span_singleton.mpr ⟨1,one_smul _ _⟩
    have hl (i : Fin m) : isOriginLine d (L i) := ⟨v i,norm2 _ (hv i),rfl⟩
    have hinj : Function.Injective L := by
      intro i j e
      by_contra h
      obtain ⟨b,hb,he⟩ := sign2 (hl i) (hm i) (e.symm ▸ hm j) (hv i) (hv j)
      have hw := hp i j h
      rw [he, dotProduct_smul, hv, smul_eq_mul, mul_one, hb] at hw
      exact ha'.ne hw.symm
    refine ⟨Finset.univ.image L,by rw [Finset.card_image_of_injective _ hinj];simp,?_,?_⟩
    · intro l h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hl i
    · intro l h q hq hne
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
      exact ⟨v i,hm i,v j,hm j,hv i,hv j,
        congrArg Real.arccos (hp i j (fun hj => hne (congrArg L hj)))⟩
  · rintro ⟨S,hs,hl,hp⟩
    let e : Fin m ≃ S := (Finset.equivFinOfCardEq hs).symm
    have h (i : Fin m) := repr2 (e i).1 (hl _ (e i).2)
    choose v hv hu using h
    refine ⟨v,hu,?_⟩
    intro i j hij
    have ne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
    exact angle2 ha ha' (hl _ (e i).2) (hl _ (e j).2) (hv i) (hv j) (hu i) (hu j)
      (hp _ (e i).2 _ (e j).2 ne)

private theorem floor2 (k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d) :
    (↑(k * (d-1) / (k-1)) : ℤ) = ⌊((k : ℝ) * ((d : ℝ) - 1)) / ((k : ℝ) - 1)⌋ := by
  have hk' : 1 ≤ k := by omega
  have h : ((k : ℝ) * ((d : ℝ) - 1)) / ((k : ℝ) - 1) =
      (((k * (d-1) : ℕ) : ℝ) / ((k-1 : ℕ) : ℝ)) := by
    simp [Nat.cast_sub hd,Nat.cast_sub hk']
  rw [h, Int.floor_div_natCast, Int.floor_natCast]
  omega

private theorem value2 (k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d) :
    (maxEquiangular d (1 / (2 * (k : ℝ) - 1)) = (k * (d - 1)) / (k - 1)) ↔
      (N (1 / (2 * (k : ℝ) - 1)) d : ℤ) =
        Int.floor (((k : ℝ) * ((d : ℝ) - 1)) / ((k : ℝ) - 1)) := by
  have hkg : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 1 < 2 * (k:ℝ) - 1 := by linarith
  have hp : 0 < 2 * (k:ℝ) - 1 := by linarith
  have hv : 1 / (2 * (k : ℝ) - 1) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  rw [max2 _ (div_nonneg one_pos.le hp.le) hv, ← floor2 k d hk hd, Int.ofNat_inj]

theorem solution : Audit.A3522.claim_2 ↔ Audit.A3522s2.claim_1 := by
  constructor
  · intro h k hk
    lift k to ℕ using (by omega)
    have hk' : 2 ≤ k := by omega
    obtain ⟨b,hb⟩ := h k hk'
    refine ⟨b,fun d hd => ?_⟩
    push_cast
    exact (value2 k d hk' (by omega)).mp (hb d hd)
  · intro h k hk
    obtain ⟨b,hb⟩ := h k (by omega)
    refine ⟨b,fun d hd => (value2 k d hk (by omega)).mpr ?_⟩
    simpa using hb d hd

end Sub.S3522s2
