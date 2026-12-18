import Audit.A3635
import Audit.A3635s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3635s7

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3635.claim_7 ↔ Audit.A3635s7.claim_1 := by
  unfold Audit.A3635.claim_7 Audit.A3635s7.claim_1
  constructor
  · rintro ⟨f,hf,h⟩
    refine ⟨f,hf,?_⟩
    intro N₀ D₀ C₀ r N D C hh hr hn hd hC V H hv hm hdeg he
    obtain ⟨W,J,hsub,hl,hu,ht,hd',he',hb⟩ :=
      h N₀ D₀ C₀ r N D C hh hr hn hd hC V H hv hm hdeg he
    exact ⟨W,J,hsub,hl,hu,hb,ht,hd',he'⟩
  · rintro ⟨f,hf,h⟩
    refine ⟨f,hf,?_⟩
    intro N₀ D₀ C₀ r N D C hh hr hn hd hC V H hv hm hdeg he
    obtain ⟨W,J,hsub,hl,hu,hb,ht,hd',he'⟩ :=
      h N₀ D₀ C₀ r N D C hh hr hn hd hC V H hv hm hdeg he
    exact ⟨W,J,hsub,hl,hu,ht,hd',he',hb⟩

end Sub.S3635s7
