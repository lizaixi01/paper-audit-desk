import Audit.A2889
import Audit.A2889s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2889s13

private theorem ea_agrees (q n : ℕ) (K : ℤ) (d : ℕ) (c : ℤ) :
    Audit.A2889.EA q n K d c ↔ Audit.A2889s13.quantum q n K d c := by
  unfold Audit.A2889.EA Audit.A2889.validEncoding Audit.A2889s13.quantum
  constructor
  · rintro ⟨k,t,hk,ht,U,hq,hn,hd,hdn,hU,hD⟩
    let V : Audit.A2889s13.Encoding q n k t := fun x i b => U x b i
    refine ⟨k,t,hk,ht,V,hq,hn,hd,hdn,?_,?_⟩
    · intro i j a b
      exact hU a b i j
    · intro S hS B
      obtain ⟨z,htrace,hdetect⟩ := hD S hS (Audit.A2889s13.extendOperator S B) ⟨B,fun _ _ => rfl⟩
      exact ⟨z,htrace,hdetect⟩
  · rintro ⟨k,t,hk,ht,U,hq,hn,hd,hdn,hU,hD⟩
    let V : Audit.A2889.Enc q n k t := fun x b i => U x i b
    refine ⟨k,t,hk,ht,V,hq,hn,hd,hdn,?_,?_⟩
    · intro a b i j
      exact hU i j a b
    · intro S hS E hE
      obtain ⟨B,hB⟩ := hE
      have he : E = Audit.A2889s13.extendOperator S B := funext (fun x => funext (hB x))
      rw [he]
      exact hD S hS B

private theorem quantum_agrees (q n : ℕ) (K : ℤ) (d : ℕ) (c : ℤ) :
    Audit.A2889.mdsea q n K d c ↔ Audit.A2889s13.mdsQuantum q n K d c := by
  unfold Audit.A2889.mdsea Audit.A2889.singletonEq Audit.A2889s13.mdsQuantum
  rw [ea_agrees]


private theorem classical_agrees {F : Type} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (k d : ℕ) :
    Audit.A2889.linear C k d ↔ Audit.A2889s13.classicalParameters C k d := by
  constructor
  · rintro ⟨⟨hk,hkn,hkdim⟩,hd,⟨hm,hl⟩⟩
    obtain ⟨x,hx,hn,hw⟩ := hm
    refine ⟨hk,hkn,hd,hkdim,?_,⟨x,hx,hn,hw⟩⟩
    intro w hw' hn'
    exact hl ⟨w,hw',hn',rfl⟩
  · rintro ⟨hk,hkn,hd,hkdim,hl,⟨x,hx,hn,hw⟩⟩
    refine ⟨⟨hk,hkn,hkdim⟩,hd,⟨⟨x,hx,hn,hw⟩,?_⟩⟩
    rintro w ⟨v,hv,hn',rfl⟩
    exact hl v hv hn'

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2889.claim_13 ↔ Audit.A2889s13.claim_1 := by
  unfold Audit.A2889.claim_13 Audit.A2889s13.claim_1
  dsimp only
  constructor
  · intro h q hq hq₂ F _ _ hpow hcard n k hn hnq γ w hγ hw hC hdual
    obtain ⟨β,v,hβ,⟨hind,hspan⟩,h⟩ := h q n k F hq hq₂ ⟨hpow,hcard⟩ hn hnq γ w
      ⟨hγ,hw⟩ ((classical_agrees _ _ _).mpr hC) hdual
    refine ⟨β,v,hβ.1,hβ.2,⟨hspan,hind⟩,?_⟩
    intro α hα hnorm
    obtain ⟨⟨D,⟨hind',hspan'⟩,hd⟩,hR,h1,h2⟩ := h α hα hnorm
    exact ⟨⟨D,⟨hspan',hind'⟩,(classical_agrees _ _ _).mp hd⟩,hR,
      (quantum_agrees _ _ _ _ _).mp h1,(quantum_agrees _ _ _ _ _).mp h2⟩
  · intro h q n k F _ _ hq hq₂ hpow hn hnq γ w hγ hC hdual
    obtain ⟨β,v,hβ,hv,⟨hspan,hind⟩,h⟩ := h q hq hq₂ F hpow.1 hpow.2 n k hn hnq γ w
      hγ.1 hγ.2 ((classical_agrees _ _ _).mp hC) hdual
    refine ⟨β,v,⟨hβ,hv⟩,⟨hind,hspan⟩,?_⟩
    intro α hα hnorm
    obtain ⟨⟨D,⟨hspan',hind'⟩,hd⟩,hR,h1,h2⟩ := h α hα hnorm
    exact ⟨⟨D,⟨hind',hspan'⟩,(classical_agrees _ _ _).mpr hd⟩,hR,
      (quantum_agrees _ _ _ _ _).mpr h1,(quantum_agrees _ _ _ _ _).mpr h2⟩

end Sub.S2889s13
