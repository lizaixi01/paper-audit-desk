import Mathlib
import Audit.A3908
import Audit.A3908s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3908s8

open Audit.A3908 Audit.A3908s8
open Finset

private noncomputable def L (d) := EuclideanSpace.equiv (Fin d) ℝ

private theorem wk {N d} (p : Fin N → ℝ) (v : Fin N → Vec d) :
    L d (weightedMean p v) = weightedAverage N d p (fun i => L d (v i)) := by
  simp [weightedMean,weightedAverage,map_sum,map_smul]

private theorem weightedConst {N d} {p : Fin N → ℝ} (hp : ∑ j, p j = 1) (z : Fin d → ℝ) :
    weightedAverage N d p (fun _ => z) = z := by
  unfold weightedAverage
  rw [← sum_smul,hp,one_smul]

private theorem schemeI {N d K} (p : Fin N → ℝ) (v : Fin N → Vec d) (hp : ∑ j, p j = 1) :
    expectI p (fun s : Fin K → Fin N => sampleI v s) = weightedMean p v ↔
    schemeIExpected N K d p (fun i => L d (v i)) = weightedAverage N d p (fun i => L d (v i)) := by
  rw [← (L d).injective.eq_iff,wk]
  simp only [expectI,sampleI,schemeIExpected,schemeIWeight,schemeIBarW,weightedConst hp,schemeIAgg,
    map_sum,map_smul,one_div]

private theorem uni {N : ℕ} (hn : 0 < N) : (∑ _ : Fin N, (N:ℝ)⁻¹) = 1 := by
  have h : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [h]

private theorem schemeII {N d} (K : ℕ) (v : Fin N → Vec d) (hn : 0 < N) :
    expectII K (fun s => sampleII K v s) = weightedMean (fun _ => 1 / (N:ℝ)) v ↔
    schemeIIExpected N K d (fun _ => (N:ℝ)⁻¹) (fun i => L d (v i)) =
    weightedAverage N d (fun _ => (N:ℝ)⁻¹) (fun i => L d (v i)) := by
  rw [← (L d).injective.eq_iff,wk]
  have agg (s : Finset (Fin N)) :
      schemeIIBarW N K d (fun _ => (N:ℝ)⁻¹) (fun i => L d (v i)) s = L d (sampleII K v s) := by
    have nonzero : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    unfold schemeIIBarW schemeIIAgg sampleII
    rw [weightedConst (uni hn),← smul_sum,smul_smul,map_smul,map_sum]
    congr 1
    field_simp
  have mem (s : Finset (Fin N)) : s ∈ (univ : Finset (Fin N)).powersetCard K ↔ s.card = K := by
    simp
  simp only [schemeIIExpected,agg,expectII,card_powersetCard,card_univ,Fintype.card_fin,one_div]
  rw [map_smul,map_sum,sum_subtype _ mem]

private theorem pad (H : Audit.A3908s8.claim_1) (N K d : ℕ) (p : Fin N → ℝ) (v : Fin N → Vec d)
    (hn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) (hk : 0 < K) :
    expectI p (fun s : Fin K → Fin N => sampleI v s) = weightedMean p v := by
  let M := N+K+1
  let e : Fin N → Fin M := Fin.castLE (by unfold M;omega)
  let q : Fin M → ℝ := fun j => if h : j.val < N then p ⟨j.val,h⟩ else 0
  let w : Fin M → Vec d := fun j => if h : j.val < N then v ⟨j.val,h⟩ else 0
  have he : Function.Injective e := Fin.castLE_injective _
  have hq (i) : q (e i) = p i := by simp [q,e]
  have hw (i) : w (e i) = v i := by simp [w,e]
  have extra (i) (out : i ∉ Set.range e) : q i = 0 := by
    unfold q
    apply dif_neg
    intro lt
    exact out ⟨⟨i.val,lt⟩,Fin.ext rfl⟩
  have nq (j) : 0 ≤ q j := by unfold q; split; exact hn _;exact le_rfl
  have mq : ∑ i, q i = 1 :=
    (Fintype.sum_of_injective e he p q extra (fun i => (hq i).symm)).symm.trans hp
  have mean : weightedMean p v = weightedMean q w := by
    unfold weightedMean
    exact Fintype.sum_of_injective e he _ _ (by intro i hi;rw [extra i hi,zero_smul])
      (by intro i;rw [hq,hw])
  have est := H M K 1 0 d hk (by unfold M;omega) le_rfl ⟨1,le_rfl,rfl⟩
    q (fun i => L d (w i)) nq mq
  rw [mean,← (schemeI q w mq).mpr est.1]
  unfold expectI
  apply Fintype.sum_of_injective (fun s => e ∘ s) he.comp_left
  · intro s outside
    have any : ∃ i, s i ∉ Set.range e := by
      by_contra! no
      choose l hl using no
      exact outside ⟨l,funext hl⟩
    obtain ⟨i,hi⟩ := any
    have zero : ∏ j, q (s j) = 0 := Finset.prod_eq_zero (mem_univ i) (extra _ hi)
    rw [zero,zero_smul]
  · intro s
    simp only [sampleI,Function.comp_apply,hq,hw]

theorem solution : Audit.A3908.claim_8 ↔ Audit.A3908s8.claim_1 := by
  constructor
  · rintro ⟨first,second⟩ N K E t d hk kn _ _ p x hn hp
    let v := fun i => (L d).symm (x i)
    have eq : (fun i => L d (v i)) = x := funext fun i => (L d).apply_symm_apply (x i)
    constructor
    · rw [← eq]
      exact (schemeI p v hp).mp (first d N K p hn hp hk v)
    · intro pu
      rw [funext pu,← eq]
      exact (schemeII K v (by omega)).mp (second d N K (by omega) hk kn v)
  · intro H
    refine ⟨fun d N K p hn hp hk v => pad H N K d p v hn hp hk,?_⟩
    intro d N K hK hk kn v
    have h := H N K 1 0 d hk kn le_rfl ⟨1,le_rfl,rfl⟩ (fun _ => (N:ℝ)⁻¹)
      (fun i => L d (v i)) (fun _ => by positivity) (uni (by omega))
    exact (schemeII K v (by omega)).mpr (h.2 (fun _ => rfl))

end Sub.S3908s8
