import Mathlib
import Audit.A2443
import Audit.A2443s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2443s1

universe u v

set_option maxHeartbeats 100000 in
private theorem ncard2443 {K : Type u} [Fintype K] (p : K → Prop) [DecidablePred p] :
    {x | p x}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Set.mem_setOf_eq,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]

set_option maxHeartbeats 100000 in
private theorem deltaPoly2443 {K : Type u} [Field K] [Fintype K] [DecidableEq K]
    (P : Polynomial K) (a b : K) :
    Audit.A2443s1.ddtEntry P a b = Audit.A2443.deltaCount K (fun x => P.eval x) a b := by
  unfold Audit.A2443s1.ddtEntry Audit.A2443.deltaCount
  exact ncard2443 _

set_option maxHeartbeats 100000 in
private theorem omegaPoly2443 {K : Type u} [Field K] [Fintype K] [DecidableEq K]
    (P : Polynomial K) (i : ℕ) :
    Audit.A2443s1.omegaCount P i = Audit.A2443.omegaCount K (fun x => P.eval x) i := by
  classical
  unfold Audit.A2443s1.omegaCount Audit.A2443.omegaCount
  simp only [deltaPoly2443,ncard2443]

set_option maxHeartbeats 100000 in
private theorem n4Poly2443 {K : Type u} [Field K] [Fintype K] [DecidableEq K]
    (P : Polynomial K) :
    Audit.A2443s1.n4Count P = Audit.A2443.n4Count K (fun x => P.eval x) := by
  unfold Audit.A2443s1.n4Count Audit.A2443.n4Count
  exact ncard2443 _

set_option maxHeartbeats 100000 in
private def identities2443 (K : Type u) [Field K] [Fintype K] [DecidableEq K] (f : K → K) : Prop :=
  let q := Fintype.card K
  (∑ i ∈ Finset.range (q+1), Audit.A2443.omegaCount K f i) = q^2 ∧
  (∑ i ∈ Finset.range (q+1), i*Audit.A2443.omegaCount K f i) = q^2 ∧
  (∑ i ∈ Finset.range (q+1), i^2*Audit.A2443.omegaCount K f i) = Audit.A2443.n4Count K f

set_option maxHeartbeats 100000 in
private theorem polyIdent2443 {K : Type u} [Field K] [Fintype K] [DecidableEq K] (P : Polynomial K) :
    identities2443 K (fun x => P.eval x) ↔
      (∑ i ∈ Finset.range (Fintype.card K+1), Audit.A2443s1.omegaCount P i) = (Fintype.card K)^2 ∧
      (∑ i ∈ Finset.range (Fintype.card K+1), i*Audit.A2443s1.omegaCount P i) = (Fintype.card K)^2 ∧
      (∑ i ∈ Finset.range (Fintype.card K+1), i^2*Audit.A2443s1.omegaCount P i) = Audit.A2443s1.n4Count P := by
  unfold identities2443
  simp only [omegaPoly2443,n4Poly2443]

set_option maxHeartbeats 100000 in
private theorem countCongr2443 {K : Type u} {L : Type v} [Fintype K] [Fintype L] (e : K ≃ L)
    (p : K → Prop) (q : L → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x ↔ q (e x)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  rw [← Fintype.card_subtype p,← Fintype.card_subtype q]
  exact Fintype.card_congr (Equiv.subtypeEquiv e h)

set_option maxHeartbeats 100000 in
private theorem deltaMap2443 {K : Type u} {L : Type v} [Field K] [Field L] [Fintype K] [Fintype L]
    [DecidableEq K] [DecidableEq L] (e : K ≃+* L) (f : K → K) (g : L → L)
    (hg : ∀ x, g (e x) = e (f x)) (a b : K) :
    Audit.A2443.deltaCount K f a b = Audit.A2443.deltaCount L g (e a) (e b) := by
  unfold Audit.A2443.deltaCount
  apply countCongr2443 e.toEquiv
  intro x
  change f (x+a)-f x=b ↔ g (e x+e a)-g (e x)=e b
  rw [← map_add e,hg,hg,← map_sub e,e.injective.eq_iff]

set_option maxHeartbeats 100000 in
private theorem omegaMap2443 {K : Type u} {L : Type v} [Field K] [Field L] [Fintype K] [Fintype L]
    [DecidableEq K] [DecidableEq L] (e : K ≃+* L) (f : K → K) (g : L → L)
    (hg : ∀ x, g (e x) = e (f x)) (i : ℕ) :
    Audit.A2443.omegaCount K f i = Audit.A2443.omegaCount L g i := by
  unfold Audit.A2443.omegaCount
  apply countCongr2443 (e.toEquiv.prodCongr e.toEquiv)
  intro p
  change Audit.A2443.deltaCount K f p.1 p.2 = i ↔ Audit.A2443.deltaCount L g (e p.1) (e p.2) = i
  rw [deltaMap2443 e f g hg]

set_option maxHeartbeats 100000 in
private theorem n4Map2443 {K : Type u} {L : Type v} [Field K] [Field L] [Fintype K] [Fintype L]
    [DecidableEq K] [DecidableEq L] (e : K ≃+* L) (f : K → K) (g : L → L)
    (hg : ∀ x, g (e x) = e (f x)) :
    Audit.A2443.n4Count K f = Audit.A2443.n4Count L g := by
  unfold Audit.A2443.n4Count
  apply countCongr2443 (e.toEquiv.prodCongr (e.toEquiv.prodCongr (e.toEquiv.prodCongr e.toEquiv)))
  rintro ⟨a,b,c,d⟩
  change (a-b+c-d=0 ∧ f a-f b+f c-f d=0) ↔
    (e a-e b+e c-e d=0 ∧ g (e a)-g (e b)+g (e c)-g (e d)=0)
  simp only [hg,← map_sub e,← map_add e,← map_zero e,e.injective.eq_iff]

set_option maxHeartbeats 100000 in
private theorem transfer2443 {K : Type u} {L : Type v} [Field K] [Field L] [Fintype K] [Fintype L]
    [DecidableEq K] [DecidableEq L] (e : K ≃+* L) (f : K → K) (g : L → L)
    (hg : ∀ x, g (e x) = e (f x)) :
    identities2443 K f ↔ identities2443 L g := by
  unfold identities2443
  rw [← Fintype.card_congr e.toEquiv]
  simp only [omegaMap2443 e f g hg,n4Map2443 e f g hg]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2443.claim_1.{u} ↔ Audit.A2443s1.claim_1.{v} := by
  unfold Audit.A2443.claim_1 Audit.A2443s1.claim_1
  constructor
  · intro h K _ _ P
    classical
    let e : Shrink.{u} K ≃+* K := Shrink.ringEquiv.{u,v} K
    let f : Shrink.{u} K → Shrink.{u} K := fun x => e.symm (P.eval (e x))
    have hg : ∀ x, P.eval (e x) = e (f x) := fun x => (e.apply_symm_apply _).symm
    apply (polyIdent2443 P).mp
    exact (transfer2443 e f (fun x => P.eval x) hg).mp (h (Shrink.{u} K) f)
  · intro h K _ _ _ f
    classical
    let e : K ≃+* Shrink.{v} K := (Shrink.ringEquiv.{v,u} K).symm
    let g : Shrink.{v} K → Shrink.{v} K := fun x => e (f (e.symm x))
    have hg : ∀ x, g (e x) = e (f x) := by
      intro x
      unfold g
      rw [e.symm_apply_apply]
    let P := Lagrange.interpolate Finset.univ id g
    have he : (fun x => Polynomial.eval x P) = g := by
      funext x
      exact Lagrange.eval_interpolate_at_node g (Function.injective_id.injOn) (Finset.mem_univ x)
    have ht := (polyIdent2443 P).mpr (h (Shrink.{v} K) P)
    rw [he] at ht
    exact (transfer2443 e f g hg).mpr ht

end Sub.S2443s1
