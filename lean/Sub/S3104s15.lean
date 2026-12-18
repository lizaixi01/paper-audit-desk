import Audit.A3104
import Audit.A3104s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3104s15

private theorem ea_agrees (q n : ℕ) (K : ℤ) (d : ℕ) (c : ℤ) :
    Audit.A3104.EA q n K d c ↔ Audit.A3104s15.quantum q n K d c := by
  unfold Audit.A3104.EA Audit.A3104.validEncoding Audit.A3104s15.quantum
  constructor
  · rintro ⟨k,t,hk,ht,U,hq,hn,hd,hdn,hU,hD⟩
    let V : Audit.A3104s15.Encoding q n k t := fun x i b => U x b i
    refine ⟨k,t,hk,ht,V,hq,hn,hd,hdn,?_,?_⟩
    · intro i j a b
      exact hU a b i j
    · intro S hS B
      obtain ⟨z,htrace,hdetect⟩ := hD S hS (Audit.A3104s15.extendOperator S B) ⟨B,fun _ _ => rfl⟩
      exact ⟨z,htrace,hdetect⟩
  · rintro ⟨k,t,hk,ht,U,hq,hn,hd,hdn,hU,hD⟩
    let V : Audit.A3104.Enc q n k t := fun x b i => U x i b
    refine ⟨k,t,hk,ht,V,hq,hn,hd,hdn,?_,?_⟩
    · intro a b i j
      exact hU i j a b
    · intro S hS E hE
      obtain ⟨B,hB⟩ := hE
      have he : E = Audit.A3104s15.extendOperator S B := funext (fun x => funext (hB x))
      rw [he]
      exact hD S hS B

private theorem css_agrees (F : Type) [Field F] [Fintype F] (q n : ℕ) (K : ℤ) (d : ℕ) :
    Audit.A3104.qpHermitian F q n K d ↔ Audit.A3104s15.css F q n K d := by
  unfold Audit.A3104.qpHermitian Audit.A3104s15.css
  constructor
  · rintro ⟨m,C,H,hC,hH,hr,hs,hK,hQ⟩
    exact ⟨m,C,H,hC,hH,hr,hs,hK,(ea_agrees _ _ _ _ _).mp hQ⟩
  · rintro ⟨m,C,H,hC,hH,hr,hs,hK,hQ⟩
    exact ⟨m,C,H,hC,hH,hr,hs,hK,(ea_agrees _ _ _ _ _).mpr hQ⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3104.claim_15 ↔ Audit.A3104s15.claim_1 := by
  unfold Audit.A3104.claim_15 Audit.A3104s15.claim_1
  constructor
  · intro h q hq F _ _ hf
    have g := h q hq F hf
    constructor
    · intro n k d hk hkn hd
      have g' := g.1 n k d hk hkn hd
      exact g'.symm.trans (css_agrees F q n _ _)
    · intro n k d hn hkn hd hcss
      obtain ⟨h1,h2⟩ := g.2 n k d hn hkn hd ((css_agrees _ _ _ _ _).mpr hcss)
      constructor
      · intro c hc
        obtain ⟨d',hdd,hQ⟩ := h1 c hc
        exact ⟨d',hdd,(ea_agrees _ _ _ _ _).mp hQ⟩
      · intro c hc hcn
        obtain ⟨d',hdd,hQ⟩ := h2 c hc hcn
        exact ⟨d',hdd,(ea_agrees _ _ _ _ _).mp hQ⟩
  · intro h q hq F _ _ hf
    have g := h q hq F hf
    constructor
    · intro n k d hk hkn hd
      exact (css_agrees F q n _ _).trans (g.1 n k d hk hkn hd).symm
    · intro n k d hn hkn hd hcss
      obtain ⟨h1,h2⟩ := g.2 n k d hn hkn hd ((css_agrees _ _ _ _ _).mp hcss)
      constructor
      · intro c hc
        obtain ⟨d',hdd,hQ⟩ := h1 c hc
        exact ⟨d',hdd,(ea_agrees _ _ _ _ _).mpr hQ⟩
      · intro c hc hcn
        obtain ⟨d',hdd,hQ⟩ := h2 c hc hcn
        exact ⟨d',hdd,(ea_agrees _ _ _ _ _).mpr hQ⟩

end Sub.S3104s15
