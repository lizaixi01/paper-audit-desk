import Mathlib
import Audit.A1724

set_option autoImplicit false

namespace Sub.S1724h1

theorem solution : ¬ Audit.A1724.claim_1 := by
  intro h
  have hb := h 5 (fun (u : Fin 5) (v : Fin 5) => ((u.val + 1) % 5 == v.val) || ((v.val + 1) % 5 == u.val)) (by decide) (by decide) (by decide)
  have hf : Audit.A1724.spectralBipartite (fun (u : Fin 5) (v : Fin 5) => ((u.val + 1) % 5 == v.val) || ((v.val + 1) % 5 == u.val)) = false := by decide
  rw [hf] at hb
  simp at hb

end Sub.S1724h1
