import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4337

variable {V : Type}

def Dominates (G : V → V → Prop) (D : List V) : Prop :=
  ∀ v, v ∈ D ∨ ∃ u, u ∈ D ∧ G v u

def TotalDominates (G : V → V → Prop) (D : List V) : Prop :=
  ∀ v, ∃ u, u ∈ D ∧ G v u

def MinimumSize (P : List V → Prop) (m : Nat) : Prop :=
  (∃ D, D.Nodup ∧ P D ∧ D.length = m) ∧
  ∀ E, E.Nodup → P E → m ≤ E.length

def Prism (G : V → V → Prop) (a b : V × Bool) : Prop :=
  (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (a.2 = b.2 ∧ G a.1 b.1)

def twoLayers : List V → List (V × Bool)
  | [] => []
  | v :: D => (v, false) :: (v, true) :: twoLayers D

@[simp] theorem mem_twoLayers (v : V) (b : Bool) (D : List V) :
    (v,b) ∈ twoLayers D ↔ v ∈ D := by
  induction D with
  | nil => simp [twoLayers]
  | cons w D ih =>
    rw [twoLayers, List.mem_cons, List.mem_cons, ih, List.mem_cons]
    cases b <;> simp

theorem nodup_twoLayers (D : List V) (h : D.Nodup) : (twoLayers D).Nodup := by
  induction D with
  | nil => simp [twoLayers]
  | cons v D ih =>
    rw [List.nodup_cons] at h
    simp [twoLayers, h.1, ih h.2]

theorem length_twoLayers (D : List V) : (twoLayers D).length = 2 * D.length := by
  induction D with
  | nil => rfl
  | cons v D ih =>
    simp only [twoLayers, List.length_cons, ih]
    omega

theorem lift_total {G : V → V → Prop} {D : List V} (h : Dominates G D) :
    TotalDominates (Prism G) (twoLayers D) := by
  rintro ⟨v,b⟩
  rcases h v with hv | ⟨u,hu,hvu⟩
  · refine ⟨(v,!b), (mem_twoLayers v (!b) D).mpr hv, Or.inl ⟨rfl, ?_⟩⟩
    cases b <;> simp
  · exact ⟨(u,b), (mem_twoLayers u b D).mpr hu, Or.inr ⟨rfl, hvu⟩⟩

theorem upper_bound {G : V → V → Prop} {g t : Nat}
    (hg : MinimumSize (Dominates G) g)
    (ht : MinimumSize (TotalDominates (Prism G)) t) : t ≤ 2 * g := by
  obtain ⟨D,hnd,hD,hsize⟩ := hg.1
  have h := ht.2 (twoLayers D) (nodup_twoLayers D hnd) (lift_total hD)
  rwa [length_twoLayers, hsize] at h

inductive Walk (G : V → V → Prop) (u : V) : V → Prop where
  | refl : Walk G u u
  | step {v w : V} : Walk G u v → G v w → Walk G u w

def SimpleConnected (G : V → V → Prop) : Prop :=
  (∀ v, ¬ G v v) ∧ (∀ u v, G u v → G v u) ∧
  Nonempty V ∧ ∀ u v, Walk G u v

def claim_1 : Prop :=
  ∀ k : Nat, 1 ≤ k → ∃ (n : Nat) (G : Fin n → Fin n → Prop) (g t : Nat),
    SimpleConnected G ∧ MinimumSize (Dominates G) g ∧
    MinimumSize (TotalDominates (Prism G)) t ∧
    (t : Int) - 2 * (g : Int) = (k : Int)

theorem refute_claim_1 : ¬ claim_1 := by
  intro hall
  obtain ⟨n,G,g,t,_,hg,ht,heq⟩ := hall 1 (by decide)
  have h := upper_bound hg ht
  omega



def IsSimple (G : V → V → Prop) : Prop :=
  (∀ v, ¬ G v v) ∧ (∀ u v, G u v → G v u)

def IsolateFree (G : V → V → Prop) : Prop := ∀ v, ∃ w, G v w

def Paired (G : V → V → Prop) (D : List V) : Prop :=
  TotalDominates G D ∧ ∃ f : V → V,
    (∀ v ∈ D, f v ∈ D ∧ G v (f v) ∧ f (f v) = v)

def Restrained (G : V → V → Prop) (D : List V) : Prop :=
  TotalDominates G D ∧ ∀ v, v ∉ D → ∃ w, w ∉ D ∧ G v w

theorem minimum_mono {P Q : List V → Prop} {p q : Nat}
    (h : ∀ D, Q D → P D) (hp : MinimumSize P p) (hq : MinimumSize Q q) : p ≤ q := by
  obtain ⟨D, hnd, hqD, rfl⟩ := hq.1
  exact hp.2 D hnd (h D hqD)

def claim_2 : Prop :=
  ∀ (n : Nat) (G : Fin n → Fin n → Prop) (g t p : Nat),
    IsSimple G → IsolateFree G →
    MinimumSize (Dominates G) g → MinimumSize (TotalDominates G) t →
    MinimumSize (Paired G) p → g ≤ t ∧ t ≤ p

theorem prove_claim_2 : claim_2 := by
  intro n G g t p _ _ hg ht hp
  exact ⟨minimum_mono (fun _ h v => Or.inr (h v)) hg ht,
    minimum_mono (fun _ h => h.1) ht hp⟩

def claim_3 : Prop :=
  ∀ (n : Nat) (G : Fin n → Fin n → Prop) (t r : Nat),
    IsSimple G → IsolateFree G →
    MinimumSize (TotalDominates G) t → MinimumSize (Restrained G) r → t ≤ r

theorem prove_claim_3 : claim_3 := by
  intro n G t r _ _ ht hr
  exact minimum_mono (fun _ h => h.1) ht hr

def Hits (E : (V → Prop) → Prop) (D : List V) : Prop :=
  ∀ H, E H → ∃ u, u ∈ D ∧ H u

def OpenEdges (G : V → V → Prop) (H : V → Prop) : Prop := ∃ v, H = G v
def ClosedEdges (G : V → V → Prop) (H : V → Prop) : Prop :=
  ∃ v, H = (fun w => w = v ∨ G v w)

theorem hits_open {G : V → V → Prop} {D : List V} :
    Hits (OpenEdges G) D ↔ TotalDominates G D := by
  constructor
  · intro h v
    exact h (G v) ⟨v, rfl⟩
  · intro h H hH
    obtain ⟨v, rfl⟩ := hH
    exact h v

theorem hits_closed {G : V → V → Prop} {D : List V} :
    Hits (ClosedEdges G) D ↔ Dominates G D := by
  constructor
  · intro h v
    obtain ⟨w, hw, he | ha⟩ := h _ ⟨v, rfl⟩
    · exact Or.inl (he ▸ hw)
    · exact Or.inr ⟨w, hw, ha⟩
  · intro h H hH
    obtain ⟨v, rfl⟩ := hH
    rcases h v with hv | ⟨w, hw, ha⟩
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨w, hw, Or.inr ha⟩

def claim_4 : Prop :=
  ∀ (n : Nat) (G : Fin n → Fin n → Prop) (g t o c : Nat),
    IsSimple G → MinimumSize (Dominates G) g → MinimumSize (TotalDominates G) t →
    MinimumSize (Hits (OpenEdges G)) o → MinimumSize (Hits (ClosedEdges G)) c →
    t = o ∧ g = c

theorem prove_claim_4 : claim_4 := by
  intro n G g t o c _ hg ht ho hc
  exact ⟨Nat.le_antisymm (minimum_mono (fun _ => hits_open.mp) ht ho)
    (minimum_mono (fun _ => hits_open.mpr) ho ht),
    Nat.le_antisymm (minimum_mono (fun _ => hits_closed.mp) hg hc)
    (minimum_mono (fun _ => hits_closed.mpr) hc hg)⟩

def Bipartite (G : V → V → Prop) : Prop :=
  ∃ c : V → Bool, ∀ v w, G v w → c v ≠ c w

def claim_5 : Prop :=
  ∀ (n : Nat) (G : Fin n → Fin n → Prop) (g t : Nat),
    SimpleConnected G → Bipartite G → 2 ≤ n →
    MinimumSize (Dominates G) g →
    MinimumSize (TotalDominates (Prism G)) t → t ≤ 2 * g

theorem prove_claim_5 : claim_5 := by
  intro n G g t _ _ _ hg ht
  exact upper_bound hg ht

def pickLayer (c : V → Bool) (p : Bool) (v : V) : Bool :=
  if p then c v else !c v

def shadow (c : V → Bool) (p : Bool) (D : List (V × Bool)) : List V :=
  D.filterMap (fun w => if w.2 = pickLayer c p w.1 then some w.1 else none)

theorem shadow_mem {c : V → Bool} {p : Bool} {D : List (V × Bool)} {v : V} :
    v ∈ shadow c p D ↔ (v, pickLayer c p v) ∈ D := by
  rw [shadow, List.mem_filterMap]
  constructor
  · rintro ⟨⟨w,b⟩, hw, h⟩
    simp only at h
    split at h
    · rename_i hb
      have h' : w = v := Option.some.inj h
      subst w
      simpa [hb] using hw
    · contradiction
  · intro hv
    exact ⟨(v,pickLayer c p v), hv, by simp⟩

theorem shadow_cons (c : V → Bool) (p : Bool) (v : V) (b : Bool)
    (D : List (V × Bool)) :
    shadow c p ((v,b)::D) =
      if b = pickLayer c p v then v :: shadow c p D else shadow c p D := by
  by_cases h : b = pickLayer c p v <;> simp [shadow, h]

theorem shadow_nodup {c : V → Bool} {p : Bool} {D : List (V × Bool)}
    (hD : D.Nodup) : (shadow c p D).Nodup := by
  induction D with
  | nil => simp [shadow]
  | cons w D ih =>
    rcases w with ⟨v,b⟩
    rw [List.nodup_cons] at hD
    rw [shadow_cons]
    split
    · rename_i hb
      rw [List.nodup_cons]
      refine ⟨?_, ih hD.2⟩
      intro h
      apply hD.1
      rw [hb]
      exact shadow_mem.mp h
    · exact ih hD.2

theorem shadows_length (c : V → Bool) (D : List (V × Bool)) :
    (shadow c false D).length + (shadow c true D).length = D.length := by
  induction D with
  | nil => rfl
  | cons w D ih =>
    rcases w with ⟨v,b⟩
    rw [shadow_cons, shadow_cons]
    cases h : c v <;> cases b <;> simp [pickLayer, h] <;> omega

theorem shadow_dominates {G : V → V → Prop} {c : V → Bool}
    (hc : ∀ v w, G v w → c v ≠ c w) {D : List (V × Bool)}
    (hD : TotalDominates (Prism G) D) (p : Bool) :
    Dominates G (shadow c p D) := by
  intro v
  obtain ⟨⟨w,b⟩, hw, ha⟩ := hD (v, !(pickLayer c p v))
  rcases ha with ⟨e, he⟩ | ⟨e, he⟩
  · change v = w at e
    subst w
    change (!(pickLayer c p v)) ≠ b at he
    have hb : b = pickLayer c p v := by
      cases h : pickLayer c p v <;> cases b <;> simp_all
    exact Or.inl (shadow_mem.mpr (by simpa [hb] using hw))
  · change (!(pickLayer c p v)) = b at e
    change G v w at he
    have hh := hc v w he
    have hb : b = pickLayer c p w := by
      cases p <;> cases hv : c v <;> cases hw' : c w <;> simp_all [pickLayer]
    exact Or.inr ⟨w, shadow_mem.mpr (by simpa [hb] using hw), he⟩

theorem bipartite_eq {G : V → V → Prop} {g t : Nat}
    (hG : Bipartite G) (hg : MinimumSize (Dominates G) g)
    (ht : MinimumSize (TotalDominates (Prism G)) t) : t = 2 * g := by
  obtain ⟨c,hc⟩ := hG
  obtain ⟨D,hnd,hD,hsz⟩ := ht.1
  have h0 := hg.2 _ (shadow_nodup (c := c) (p := false) hnd) (shadow_dominates hc hD false)
  have h1 := hg.2 _ (shadow_nodup (c := c) (p := true) hnd) (shadow_dominates hc hD true)
  have hlen := shadows_length c D
  have hup := upper_bound hg ht
  omega

def claim_6 : Prop :=
  ∀ (n : Nat) (G : Fin n → Fin n → Prop) (g t : Nat),
    IsSimple G → Bipartite G → MinimumSize (Dominates G) g →
    MinimumSize (TotalDominates (Prism G)) t → t = 2 * g

theorem prove_claim_6 : claim_6 := by
  intro n G g t _ hb hg ht
  exact bipartite_eq hb hg ht

theorem lift_paired {G : V → V → Prop} {D : List V} (h : Dominates G D) :
    Paired (Prism G) (twoLayers D) := by
  refine ⟨lift_total h, fun w => (w.1,!w.2), ?_⟩
  rintro ⟨v,b⟩ hv
  refine ⟨(mem_twoLayers v (!b) D).mpr ((mem_twoLayers v b D).mp hv), ?_, ?_⟩
  · exact Or.inl ⟨rfl, by cases b <;> simp⟩
  · cases b <;> rfl

theorem lift_restrained {G : V → V → Prop} {D : List V} (h : Dominates G D) :
    Restrained (Prism G) (twoLayers D) := by
  refine ⟨lift_total h, ?_⟩
  rintro ⟨v,b⟩ hv
  refine ⟨(v,!b), ?_, Or.inl ⟨rfl, by cases b <;> simp⟩⟩
  intro h'
  exact hv ((mem_twoLayers v b D).mpr ((mem_twoLayers v (!b) D).mp h'))

theorem bipartite_all {G : V → V → Prop} {g t p r : Nat} (hb : Bipartite G)
    (hg : MinimumSize (Dominates G) g) (ht : MinimumSize (TotalDominates (Prism G)) t)
    (hp : MinimumSize (Paired (Prism G)) p) (hr : MinimumSize (Restrained (Prism G)) r) :
    t = p ∧ t = r := by
  obtain ⟨D, hnd, hD, hlen⟩ := hg.1
  have htp := minimum_mono (fun _ h => h.1) ht hp
  have htr := minimum_mono (fun _ h => h.1) ht hr
  have hp' := hp.2 _ (nodup_twoLayers D hnd) (lift_paired hD)
  have hr' := hr.2 _ (nodup_twoLayers D hnd) (lift_restrained hD)
  rw [length_twoLayers, hlen] at hp' hr'
  have he := bipartite_eq hb hg ht
  omega

def claim_7 : Prop :=
  ∀ (n : Nat) (G : Fin n → Fin n → Prop) (g t p r : Nat),
    IsSimple G → Bipartite G → MinimumSize (Dominates G) g →
    MinimumSize (TotalDominates (Prism G)) t → MinimumSize (Paired (Prism G)) p →
    MinimumSize (Restrained (Prism G)) r → t = p ∧ p = r

theorem prove_claim_7 : claim_7 := by
  intro n G g t p r _ hb hg ht hp hr
  obtain ⟨a,b⟩ := bipartite_all hb hg ht hp hr
  exact ⟨a,a.symm.trans b⟩

def CubeVerts : Nat → Type
  | 0 => Unit
  | n+1 => CubeVerts n × Bool

def Cube : (n : Nat) → CubeVerts n → CubeVerts n → Prop
  | 0 => fun _ _ => False
  | n+1 => Prism (Cube n)

theorem prism_bipartite {G : V → V → Prop} (hb : Bipartite G) :
    Bipartite (Prism G) := by
  obtain ⟨c,hc⟩ := hb
  refine ⟨fun w => if w.2 then c w.1 else !c w.1, ?_⟩
  rintro ⟨v,b⟩ ⟨w,d⟩ (⟨e,f⟩ | ⟨e,f⟩)
  · change v = w at e
    change b ≠ d at f
    subst w
    cases b <;> cases d <;> cases h : c v <;> simp_all
  · change b = d at e
    change G v w at f
    subst d
    have h := hc v w f
    cases b <;> cases h₀ : c v <;> cases h₁ : c w <;> simp_all

theorem cube_bipartite (n : Nat) : Bipartite (Cube n) := by
  induction n with
  | zero => exact ⟨fun _ => false, by intro _ _ h; contradiction⟩
  | succ n ih => exact prism_bipartite ih

def claim_8 : Prop :=
  ∀ n : Nat, 1 ≤ n → ∀ g t : Nat, MinimumSize (Dominates (Cube n)) g →
    MinimumSize (TotalDominates (Cube (n+1))) t → t = 2 * g

theorem prove_claim_8 : claim_8 := by
  intro n _ g t hg ht
  exact bipartite_eq (cube_bipartite n) hg ht

def claim_11 : Prop :=
  ∀ n : Nat, 1 ≤ n → ∀ g t p r : Nat,
    MinimumSize (Dominates (Cube (n-1))) g → MinimumSize (TotalDominates (Cube n)) t →
    MinimumSize (Paired (Cube n)) p → MinimumSize (Restrained (Cube n)) r →
    t = p ∧ p = r

theorem prove_claim_11 : claim_11 := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    intro g t p r hg ht hp hr
    obtain ⟨a,b⟩ := bipartite_all (cube_bipartite n) hg ht hp hr
    exact ⟨a,a.symm.trans b⟩

def HalfHits (G : V → V → Prop) (c : V → Bool) (p : Bool) (D : List V) : Prop :=
  ∀ v, ∃ w, w ∈ D ∧ Prism G (v, !(pickLayer c p v)) (w, pickLayer c p w)

theorem half_hits_iff {G : V → V → Prop} {c : V → Bool} {p : Bool} {D : List V}
    (hc : ∀ v w, G v w → c v ≠ c w) :
    HalfHits G c p D ↔ Dominates G D := by
  constructor
  · intro h v
    obtain ⟨w, hw, e⟩ := h v
    rcases e with ⟨e,_⟩ | ⟨_, e⟩
    · change v = w at e
      cases e
      exact Or.inl hw
    · exact Or.inr ⟨w,hw,e⟩
  · intro h v
    rcases h v with h | ⟨w,hw,ha⟩
    · refine ⟨v,h,Or.inl ⟨rfl, ?_⟩⟩
      change (!(pickLayer c p v)) ≠ pickLayer c p v
      cases pickLayer c p v <;> decide
    · refine ⟨w,hw,Or.inr ⟨?_,ha⟩⟩
      change (!(pickLayer c p v)) = pickLayer c p w
      have e := hc v w ha
      cases p <;> cases a : c v <;> cases b : c w <;> simp_all [pickLayer]

def claim_12 : Prop :=
  ∀ (n : Nat) (G : Fin n → Fin n → Prop) (c : Fin n → Bool) (p : Bool) (t h : Nat),
    SimpleConnected G → 2 ≤ n → (∀ v w, G v w → c v ≠ c w) →
    MinimumSize (TotalDominates (Prism G)) t → MinimumSize (HalfHits G c p) h →
    t = 2 * h

theorem prove_claim_12 : claim_12 := by
  intro n G c p t h _ _ hc ht hh
  have he : MinimumSize (Dominates G) h := by
    obtain ⟨D,hd,he,hs⟩ := hh.1
    exact ⟨⟨D,hd,(half_hits_iff hc).mp he,hs⟩,
      fun E nd he' => hh.2 E nd ((half_hits_iff hc).mpr he')⟩
  exact bipartite_eq ⟨c,hc⟩ he ht

def claim_13 : Prop :=
  ∀ (n : Nat) (G : Fin n → Fin n → Prop) (c : Fin n → Bool) (p : Bool) (g h : Nat),
    SimpleConnected G → 2 ≤ n → (∀ v w, G v w → c v ≠ c w) →
    MinimumSize (Dominates G) g → MinimumSize (HalfHits G c p) h → g ≤ h

theorem prove_claim_13 : claim_13 := by
  intro n G c p g h _ _ hc hg hh
  exact minimum_mono (fun _ hh' => (half_hits_iff hc).mp hh') hg hh

abbrev SideV {W : Type} (c : W → Bool) (p : Bool) := {x : W // c x = p}

def openEdge {W : Type} (R : W → W → Prop) (c : W → Bool) (p : Bool)
    (A : Set (SideV c p)) : Prop :=
  ∃ w : SideV c (!p), A = {v | R w.val v.val}

def swapLayer (v : V × Bool) : V × Bool := (v.1,!v.2)

theorem swapLayer_sq (v : V × Bool) : swapLayer (swapLayer v) = v := by
  simp [swapLayer]

theorem swapPrism (G : V → V → Prop) (v w : V × Bool) :
    Prism G (swapLayer v) (swapLayer w) ↔ Prism G v w := by
  simp [Prism,swapLayer]

theorem crossLayer (G : V → V → Prop) (c : V × Bool → Bool)
    (hc : ∀ v w, Prism G v w → c v ≠ c w) (v : V × Bool) :
    c (swapLayer v) = !(c v) := by
  have a := hc v (swapLayer v) (Or.inl ⟨rfl,by simp [swapLayer]⟩)
  cases b : c v <;> cases d : c (swapLayer v) <;> simp_all

def claim_14 : Prop :=
  ∀ (n : Nat) (G : Fin n → Fin n → Prop),
    SimpleConnected G → 2 ≤ n → (∃ b : Fin n → Bool, ∀ v w, G v w → b v ≠ b w) →
    ∀ c : Fin n × Bool → Bool, (∀ v w, Prism G v w → c v ≠ c w) →
      ∃ f : SideV c true ≃ SideV c false,
        ∀ A : Set (SideV c true), openEdge (Prism G) c true A ↔
          openEdge (Prism G) c false (f '' A)

theorem prove_claim_14 : claim_14 := by
  intro n G _ _ _ c hc
  have d := crossLayer G c hc
  let f : SideV c true ≃ SideV c false :=
    { toFun := fun v => ⟨swapLayer v.val,by rw [d,v.property]; rfl⟩
      invFun := fun v => ⟨swapLayer v.val,by rw [d,v.property]; rfl⟩
      left_inv := fun v => Subtype.ext (swapLayer_sq v.val)
      right_inv := fun v => Subtype.ext (swapLayer_sq v.val) }
  refine ⟨f,fun A => ?_⟩
  have imageIff (v : SideV c true) : f v ∈ f '' A ↔ v ∈ A := by
    constructor
    · rintro ⟨u,hu,eq⟩
      exact f.injective eq ▸ hu
    · exact fun h => ⟨v,h,rfl⟩
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨f.symm w,?_⟩
    ext v
    obtain ⟨u,rfl⟩ := f.surjective v
    rw [imageIff]
    exact (swapPrism G w.val u.val).symm
  · rintro ⟨w,h⟩
    refine ⟨f w,?_⟩
    ext v
    rw [← imageIff,h]
    have q := (swapPrism G w.val (swapLayer v.val)).symm
    rw [swapLayer_sq] at q
    exact q


-- The vertices of the cycle here are zero-based.
def p41Cycle (k : Nat) (x y : Fin (6*k+1)) : Prop :=
  x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
  (x.val = 0 ∧ y.val = 6*k) ∨ (x.val = 6*k ∧ y.val = 0)

def claim_9 : Prop :=
  ∀ k : Nat, 1 ≤ k → ∃ d t : Nat,
    MinimumSize (Dominates (p41Cycle k)) d ∧
    MinimumSize (TotalDominates (Prism (p41Cycle k))) t ∧
    t + 1 = 2 * d

-- Proposition 4.1, p. 8: labels in the displayed set are one-based.
-- The two v-labels in this definition use k, not the bound variable i.
def p41Printed (k j : Nat) (b : Bool) : Prop :=
  (j = 6*k+1 ∧ b = false) ∨
    ∃ i : Nat, i < k ∧
      (((j = 6*i+1 ∨ j = 6*i+2) ∧ b = false) ∨
       ((j = 6*k+4 ∨ j = 6*k+5) ∧ b = true))

def claim_10 : Prop :=
  ∀ k : Nat, 1 ≤ k → ∃ S : List (Fin (6*k+1) × Bool),
    S.Nodup ∧ S.length = 4*k+1 ∧ TotalDominates (Prism (p41Cycle k)) S ∧
    ∀ (j : Nat) (b : Bool), p41Printed k j b ↔
      ∃ x : Fin (6*k+1), x.val+1 = j ∧ (x,b) ∈ S

theorem p41_bad_indices (k : Nat) (hk : 1 ≤ k) :
    p41Printed k (6*k+4) true ∧ p41Printed k (6*k+5) true ∧
    6*k+1 < 6*k+4 ∧ 6*k+1 < 6*k+5 := by
  exact ⟨Or.inr ⟨0, hk, Or.inr ⟨Or.inl rfl, rfl⟩⟩,
         Or.inr ⟨0, hk, Or.inr ⟨Or.inr rfl, rfl⟩⟩, by omega, by omega⟩

theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  obtain ⟨S, _, _, _, hs⟩ := h 2 (by decide)
  obtain ⟨x, hx, _⟩ := (hs 16 true).mp (p41_bad_indices 2 (by decide)).1
  omega

-- A one-based cyclic reading of the same two v-labels.
def p41Wrap (n j : Nat) : Nat := (j-1) % n + 1

def p41PrintedU (k j : Nat) : Prop :=
  j = 6*k+1 ∨ ∃ i : Nat, i < k ∧ (j = 6*i+1 ∨ j = 6*i+2)

def p41WrappedV (k j : Nat) : Prop :=
  ∃ i : Nat, i < k ∧
    (j = p41Wrap (6*k+1) (6*k+4) ∨ j = p41Wrap (6*k+1) (6*k+5))

-- The full open neighborhood of u₅ is {u₄,u₆,v₅} for n=6k+1 ≥ 7.
theorem p41_wrap_misses_u5 (k : Nat) (hk : 1 ≤ k) :
    ¬ (p41PrintedU k 4 ∨ p41PrintedU k 6 ∨ p41WrappedV k 5) := by
  have hm (r : Nat) (hr : r < 6*k+1) :
      (6*k+1+r) % (6*k+1) = r := by
    rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  have ha : p41Wrap (6*k+1) (6*k+4) = 3 := by
    unfold p41Wrap
    rw [show 6*k+4-1 = 6*k+1+2 by omega, hm 2 (by omega)]
  have hb : p41Wrap (6*k+1) (6*k+5) = 4 := by
    unfold p41Wrap
    rw [show 6*k+5-1 = 6*k+1+3 by omega, hm 3 (by omega)]
  unfold p41PrintedU p41WrappedV
  rw [ha, hb]
  rintro (h | h | h)
  · rcases h with h | ⟨i, hi, hi'⟩ <;> omega
  · rcases h with h | ⟨i, hi, hi'⟩ <;> omega
  · obtain ⟨i, hi, hi'⟩ := h
    omega

-- Not even the natural cyclic interpretation gives a total dominating set.
theorem p41_wrap_failure (k : Nat) (hk : 1 ≤ k) (S : List (Fin (6*k+1) × Bool))
    (hS : ∀ (v : Fin (6*k+1)) (b : Bool),
      (v,b) ∈ S ↔ if b then p41WrappedV k (v.val+1) else p41PrintedU k (v.val+1)) :
    ¬ TotalDominates (Prism (p41Cycle k)) S := by
  intro h
  let u5 : Fin (6*k+1) := ⟨4, by omega⟩
  obtain ⟨⟨y,b⟩, hy, adj⟩ := h (u5,false)
  rw [hS] at hy
  apply p41_wrap_misses_u5 k hk
  cases b
  · change p41PrintedU k (y.val+1) at hy
    have hh : y.val+1 = 4 ∨ y.val+1 = 6 := by
      simp [Prism, p41Cycle, u5] at adj
      omega
    rcases hh with h4 | h6
    · rw [h4] at hy
      exact Or.inl hy
    · rw [h6] at hy
      exact Or.inr (Or.inl hy)
  · change p41WrappedV k (y.val+1) at hy
    have h5 : y.val+1 = 5 := by
      simp [Prism, Fin.ext_iff, u5] at adj
      omega
    rw [h5] at hy
    exact Or.inr (Or.inr hy)

-- Counting and duplicate removal for finite covering lists.
theorem p41_count {A : Type} [DecidableEq A] {L M : List A}
    (hn : L.Nodup) (hs : L ⊆ M) : L.length ≤ M.length := by
  induction L generalizing M with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.nodup_cons.mp hn
    obtain ⟨ham, hsub⟩ := List.cons_subset.mp hs
    have hlen := ih (M := M.erase a) hL (by
      intro x hx
      have hne : x ≠ a := by intro h; subst x; exact ha hx
      exact (List.mem_erase_of_ne hne).mpr (hsub hx))
    rw [List.length_erase_of_mem ham] at hlen
    have := List.length_pos_of_mem ham
    rw [List.length_cons]
    omega

theorem p41_prune {A : Type} [DecidableEq A] (L : List A) :
    ∃ E : List A, E.Nodup ∧ L ⊆ E ∧ E.length ≤ L.length := by
  induction L with
  | nil => exact ⟨[], by simp⟩
  | cons a L ih =>
    obtain ⟨E, hn, hs, hl⟩ := ih
    by_cases ha : a ∈ E
    · exact ⟨E, hn, List.cons_subset.mpr ⟨ha, hs⟩, by simp; omega⟩
    · refine ⟨a :: E, List.nodup_cons.mpr ⟨ha, hn⟩, ?_, by simpa using hl⟩
      rw [List.cons_subset]
      exact ⟨by simp, fun _ h => List.mem_cons_of_mem _ (hs h)⟩

theorem p41_flat_len {A B : Type} (L : List A) (f : A → List B) (m : Nat)
    (h : ∀ x, (f x).length = m) : (L.flatMap f).length = m * L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons, Nat.mul_succ]
    exact Nat.add_comm _ _

def p41Left (k i : Nat) : Nat := if i = 0 then 6*k else i-1
def p41Right (k i : Nat) : Nat := if i = 6*k then 0 else i+1

theorem p41_neighbors {k : Nat} {x y : Fin (6*k+1)} (h : p41Cycle k x y) :
    x.val = p41Left k y.val ∨ x.val = p41Right k y.val := by
  unfold p41Cycle at h
  unfold p41Left p41Right
  split <;> split <;> omega

def p41Closed (k : Nat) (y : Fin (6*k+1)) : List Nat :=
  [y.val, p41Left k y.val, p41Right k y.val]

def p41Open (k : Nat) (w : Fin (6*k+1) × Bool) : List (Nat × Bool) :=
  [(w.1.val, !w.2), (p41Left k w.1.val, w.2), (p41Right k w.1.val, w.2)]

theorem p41_dom_lower (k : Nat) (D : List (Fin (6*k+1)))
    (hD : Dominates (p41Cycle k) D) : 2*k+1 ≤ D.length := by
  have hs : List.range (6*k+1) ⊆ D.flatMap (p41Closed k) := by
    intro x hx
    let v : Fin (6*k+1) := ⟨x, List.mem_range.mp hx⟩
    apply List.mem_flatMap.mpr
    rcases hD v with hm | ⟨y, hy, he⟩
    · exact ⟨v, hm, by simp [p41Closed, v]⟩
    · refine ⟨y, hy, ?_⟩
      have h : x = p41Left k y.val ∨ x = p41Right k y.val := p41_neighbors he
      simpa [p41Closed] using (Or.inr h : x = y.val ∨ _)
  have h := p41_count List.nodup_range hs
  rw [List.length_range, p41_flat_len D (p41Closed k) 3 (fun _ => rfl)] at h
  omega

theorem p41_total_lower (k : Nat) (D : List (Fin (6*k+1) × Bool))
    (hD : TotalDominates (Prism (p41Cycle k)) D) : 4*k+1 ≤ D.length := by
  have hs : twoLayers (List.range (6*k+1)) ⊆ D.flatMap (p41Open k) := by
    rintro ⟨x,b⟩ hx
    rw [mem_twoLayers, List.mem_range] at hx
    let v : Fin (6*k+1) := ⟨x,hx⟩
    obtain ⟨⟨y,c⟩, hy, he⟩ := hD (v,b)
    refine List.mem_flatMap.mpr ⟨(y,c), hy, ?_⟩
    change (v = y ∧ b ≠ c) ∨ (b = c ∧ p41Cycle k v y) at he
    rcases he with ⟨rfl, hne⟩ | ⟨rfl, h⟩
    · exact List.mem_cons.mpr (Or.inl (Prod.ext rfl (Bool.eq_not_of_ne hne)))
    · have hn : x = p41Left k y.val ∨ x = p41Right k y.val := p41_neighbors h
      simp only [p41Open, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inr (hn.imp (fun e => Prod.ext e rfl) (fun e => Prod.ext e rfl))
  have h := p41_count (nodup_twoLayers _ List.nodup_range) hs
  rw [length_twoLayers, List.length_range,
      p41_flat_len D (p41Open k) 3 (fun _ => rfl)] at h
  omega

-- Convert valid zero-based indices to cycle vertices; every use below
-- proves the index is in range, so the fallback is never needed.
def p41At (k j : Nat) : Fin (6*k+1) :=
  if h : j ≤ 6*k then ⟨j, by omega⟩ else ⟨0, by omega⟩

theorem p41_val (k j : Nat) (h : j ≤ 6*k) : (p41At k j).val = j := by
  simp [p41At, h]

def p41D (k : Nat) := (List.range (2*k+1)).map (fun i => p41At k (3*i))

theorem p41_dom_upper (k : Nat) : Dominates (p41Cycle k) (p41D k) := by
  intro v
  let i := (v.val+1)/3
  have hi : i < 2*k+1 := by unfold i; omega
  have hm : p41At k (3*i) ∈ p41D k :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hv := p41_val k (3*i) (by omega)
  by_cases he : v = p41At k (3*i)
  · exact Or.inl (he.symm ▸ hm)
  · refine Or.inr ⟨_, hm, ?_⟩
    rw [Fin.ext_iff] at he
    unfold p41Cycle
    unfold i at *
    omega

theorem p41_dom_min (k : Nat) : MinimumSize (Dominates (p41Cycle k)) (2*k+1) := by
  refine ⟨?_, fun E _ hE => p41_dom_lower k E hE⟩
  obtain ⟨E, hn, hs, hl⟩ := p41_prune (p41D k)
  have he : Dominates (p41Cycle k) E := by
    intro v
    rcases p41_dom_upper k v with h | ⟨y, hy, hv⟩
    · exact Or.inl (hs h)
    · exact Or.inr ⟨y, hs hy, hv⟩
  rw [p41D, List.length_map, List.length_range] at hl
  exact ⟨E, hn, he, Nat.le_antisymm hl (p41_dom_lower k E he)⟩

-- Corrected two-layer witness, with false = u and true = v.
-- Subtract one from each printed label, and replace the two k's
-- in the v-subscripts by the bound variable i.
def p41Block (k i : Nat) : List (Fin (6*k+1) × Bool) :=
  [(p41At k (6*i), false), (p41At k (6*i+1), false),
   (p41At k (6*i+3), true), (p41At k (6*i+4), true)]

def p41T (k : Nat) :=
  (p41At k (6*k), false) :: (List.range k).flatMap (p41Block k)

theorem p41_first (k i : Nat) (hi : i ≤ k) :
    (p41At k (6*i), false) ∈ p41T k := by
  rcases Nat.eq_or_lt_of_le hi with rfl | hl
  · exact List.mem_cons.mpr (Or.inl rfl)
  · exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr
      ⟨i, List.mem_range.mpr hl, by simp [p41Block]⟩))

theorem p41_rest (k i : Nat) (hi : i < k) :
    (p41At k (6*i+1), false) ∈ p41T k ∧
    (p41At k (6*i+3), true) ∈ p41T k ∧
    (p41At k (6*i+4), true) ∈ p41T k := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr
      ⟨i, List.mem_range.mpr hi, by simp [p41Block]⟩))

theorem p41_same {k j : Nat} {v : Fin (6*k+1)} {b : Bool}
    (hm : (p41At k j, b) ∈ p41T k) (hj : j ≤ 6*k)
    (he : v.val+1 = j ∨ j+1 = v.val ∨ (v.val = 6*k ∧ j = 0)) :
    ∃ w, w ∈ p41T k ∧ Prism (p41Cycle k) (v,b) w := by
  refine ⟨_, hm, Or.inr ⟨rfl, ?_⟩⟩
  change p41Cycle k v (p41At k j)
  unfold p41Cycle
  rw [p41_val k j hj]
  omega

theorem p41_cross {k j : Nat} {v : Fin (6*k+1)} {b c : Bool}
    (hm : (p41At k j, c) ∈ p41T k) (hj : v.val = j) (hb : b ≠ c) :
    ∃ w, w ∈ p41T k ∧ Prism (p41Cycle k) (v,b) w := by
  refine ⟨_, hm, Or.inl ⟨Fin.ext ?_, hb⟩⟩
  change v.val = (p41At k j).val
  rw [p41_val k j (by omega), hj]

theorem p41_total_upper (k : Nat) (hk : 1 ≤ k) :
    TotalDominates (Prism (p41Cycle k)) (p41T k) := by
  rintro ⟨v,b⟩
  by_cases last : v.val = 6*k
  · cases b
    · exact p41_same (p41_first k 0 (by omega)) (by omega) (by omega)
    · exact p41_cross (p41_first k k (by omega)) last (by decide)
  let i := v.val/6
  have hi : i < k := by unfold i; omega
  have h0 := p41_first k i (by omega)
  obtain ⟨h1,h3,h4⟩ := p41_rest k i hi
  have h6 := p41_first k (i+1) (by omega)
  have hcases : v.val = 6*i ∨ v.val = 6*i+1 ∨ v.val = 6*i+2 ∨
      v.val = 6*i+3 ∨ v.val = 6*i+4 ∨ v.val = 6*i+5 := by unfold i; omega
  cases b <;> rcases hcases with h | h | h | h | h | h
  · exact p41_same h1 (by omega) (by omega)
  · exact p41_same h0 (by omega) (by omega)
  · exact p41_same h1 (by omega) (by omega)
  · exact p41_cross h3 h (by decide)
  · exact p41_cross h4 h (by decide)
  · exact p41_same h6 (by omega) (by omega)
  · exact p41_cross h0 h (by decide)
  · exact p41_cross h1 h (by decide)
  · exact p41_same h3 (by omega) (by omega)
  · exact p41_same h4 (by omega) (by omega)
  · exact p41_same h3 (by omega) (by omega)
  · exact p41_same h4 (by omega) (by omega)

theorem p41_total_min (k : Nat) (hk : 1 ≤ k) :
    MinimumSize (TotalDominates (Prism (p41Cycle k))) (4*k+1) := by
  refine ⟨?_, fun E _ hE => p41_total_lower k E hE⟩
  obtain ⟨E, hn, hs, hl⟩ := p41_prune (p41T k)
  have he : TotalDominates (Prism (p41Cycle k)) E := by
    intro v
    obtain ⟨w, hw, hv⟩ := p41_total_upper k hk v
    exact ⟨w, hs hw, hv⟩
  rw [p41T, List.length_cons, p41_flat_len _ (p41Block k) 4 (fun _ => rfl),
      List.length_range] at hl
  exact ⟨E, hn, he, Nat.le_antisymm hl (p41_total_lower k E he)⟩

theorem prove_claim_9 : claim_9 := by
  intro k hk
  exact ⟨2*k+1, 4*k+1, p41_dom_min k, p41_total_min k hk, by omega⟩


def claim_15 : Prop :=
  ∀ k : Nat, 1 ≤ k →
    MinimumSize (Dominates (Cube (2^k-1))) (2^(2^k-k-1)) ∧
    MinimumSize (Dominates (Cube (2^k))) (2^(2^k-k))

def claim_16 : Prop :=
  ∀ k : Nat, 1 ≤ k →
    MinimumSize (TotalDominates (Cube (2^k+1))) (2^(2^k-k+1)) ∧
    MinimumSize (TotalDominates (Cube (2^k))) (2^(2^k-k))



abbrev padFiveEdge (a b : Fin 5) : Prop :=
  (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (a = 1 ∧ (b = 0 ∨ b = 3)) ∨
  (a = 2 ∧ (b = 0 ∨ b = 4)) ∨ (a = 3 ∧ (b = 1 ∨ b = 4)) ∨
  (a = 4 ∧ (b = 2 ∨ b = 3))

def padChain (k : Nat) (u v : Fin k × Fin 5) : Prop :=
  (u.1 = v.1 ∧ padFiveEdge u.2 v.2) ∨
  (u.1.val + 1 = v.1.val ∧ u.2 = 4 ∧ v.2 = 0) ∨
  (v.1.val + 1 = u.1.val ∧ v.2 = 4 ∧ u.2 = 0)

theorem padBlockHit {k : Nat} {D : List (Fin k × Fin 5)}
    (h : Dominates (padChain k) D) (i : Fin k) (a : Fin 5)
    (ha : a ≠ 0 ∧ a ≠ 4) :
    ∃ b : Fin 5, (i,b) ∈ D ∧ (a = b ∨ padFiveEdge a b) := by
  rcases h (i,a) with hm | ⟨⟨j,b⟩,hm,hg⟩
  · exact ⟨a,hm,Or.inl rfl⟩
  · simp only [padChain, ha.1, ha.2, false_and, and_false, or_false] at hg
    obtain ⟨rfl,he⟩ := hg
    exact ⟨b,hm,Or.inr he⟩

theorem padTwoInBlock {k : Nat} {D : List (Fin k × Fin 5)}
    (h : Dominates (padChain k) D) (i : Fin k) :
    ∃ a b : Fin 5, (i,a) ∈ D ∧ (i,b) ∈ D ∧ a ≠ b := by
  obtain ⟨a,ha,ha'⟩ := padBlockHit h i 1 (by decide)
  obtain ⟨b,hb,hb'⟩ := padBlockHit h i 2 (by decide)
  obtain ⟨c,hc,hc'⟩ := padBlockHit h i 3 (by decide)
  by_cases hab : a = b
  · by_cases hac : a = c
    · subst b
      subst c
      have ht : ∀ z : Fin 5, ¬ ((1 = z ∨ padFiveEdge 1 z) ∧
          (2 = z ∨ padFiveEdge 2 z) ∧ (3 = z ∨ padFiveEdge 3 z)) := by decide
      exact False.elim (ht a ⟨ha',hb',hc'⟩)
    · exact ⟨a,c,ha,hc,hac⟩
  · exact ⟨a,b,ha,hb,hab⟩

theorem padRangeMem {k : Nat} (i : Fin k) : i ∈ List.finRange k := by
  rw [List.mem_iff_getElem]
  refine ⟨i.val, by simp, ?_⟩
  rw [List.getElem_finRange]
  exact Fin.ext rfl

theorem padRangeNodup (k : Nat) : (List.finRange k).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij he
  rw [List.getElem_finRange, List.getElem_finRange] at he
  exact (Nat.ne_of_lt hij) (congrArg Fin.val he)

theorem padPartitionLength {A : Type} (p : A → Bool) (D : List A) :
    (D.filter p).length + (D.filter (fun u => !(p u))).length = D.length := by
  induction D with
  | nil => rfl
  | cons x D ih =>
    cases e : p x <;> simp only [List.filter_cons, e, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_false, ite_true, List.length_cons] <;> omega

theorem padCount {A : Type} {k m : Nat} (label : A → Fin k)
    (J : List (Fin k)) (hn : J.Nodup) (D : List A)
    (h : ∀ i ∈ J, m ≤ (D.filter (fun u => label u == i)).length) :
    m * J.length ≤ D.length := by
  induction J generalizing D with
  | nil => simp
  | cons i J ih =>
    rw [List.nodup_cons] at hn
    have hi := h i (by simp)
    have hrest : m * J.length ≤ (D.filter (fun u => !(label u == i))).length := by
      apply ih hn.2
      intro j hj
      have hji : j ≠ i := by
        intro he
        exact hn.1 (he ▸ hj)
      rw [List.filter_filter]
      have heq : D.filter (fun u => label u == j && !(label u == i)) =
          D.filter (fun u => label u == j) := by
        apply List.filter_congr
        intro x _
        by_cases hxy : label x = j
        · simp [hxy, hji]
        · simp [hxy]
      rw [heq]
      exact h j (by simp [hj])
    have hp := padPartitionLength (fun u => label u == i) D
    rw [List.length_cons, Nat.mul_succ]
    omega

theorem padMinTwo {A : Type} {a b : A} {D : List A} (ha : a ∈ D)
    (hb : b ∈ D) (hne : a ≠ b) : 2 ≤ D.length := by
  have hp := List.length_pos_of_mem ha
  by_cases he : D.length = 1
  · obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp he
    exact False.elim (hne ((List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm))
  · omega

theorem padLower {k : Nat} {D : List (Fin k × Fin 5)}
    (h : Dominates (padChain k) D) : 2*k ≤ D.length := by
  have hm : ∀ i ∈ List.finRange k, 2 ≤ (D.filter (fun u => u.1 == i)).length := by
    intro i _
    obtain ⟨a,b,ha,hb,hne⟩ := padTwoInBlock h i
    apply padMinTwo (a := (i,a)) (b := (i,b))
    · exact List.mem_filter.mpr ⟨ha,by simp⟩
    · exact List.mem_filter.mpr ⟨hb,by simp⟩
    · exact fun e => hne (congrArg Prod.snd e)
  simpa only [List.length_finRange] using padCount Prod.fst _ (padRangeNodup k) D hm

def padBaseSet {k : Nat} (J : List (Fin k)) : List (Fin k × Fin 5) :=
  J.flatMap (fun i => [(i,1),(i,2)])

theorem padBaseMem {k : Nat} {i : Fin k} {a : Fin 5} {J : List (Fin k)} :
    (i,a) ∈ padBaseSet J ↔ i ∈ J ∧ (a = 1 ∨ a = 2) := by
  rw [padBaseSet, List.mem_flatMap]
  constructor
  · rintro ⟨j,hj,h⟩
    rw [List.mem_cons, List.mem_singleton] at h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hj]
  · rintro ⟨hi,ha⟩
    exact ⟨i,hi,by simp [ha]⟩

theorem padBaseInfo {k : Nat} (J : List (Fin k)) (h : J.Nodup) :
    (padBaseSet J).Nodup ∧ (padBaseSet J).length = 2 * J.length := by
  induction J with
  | nil => simp [padBaseSet]
  | cons i J ih =>
    rw [List.nodup_cons] at h
    obtain ⟨hn,hl⟩ := ih h.2
    have he : padBaseSet (i :: J) = (i,1) :: (i,2) :: padBaseSet J := rfl
    rw [he]
    constructor
    · simp [hn, padBaseMem, h.1]
    · simp only [List.length_cons, hl]
      omega

def claim_18 : Prop :=
  ∀ k : Nat, 2 ≤ k → MinimumSize (Dominates (padChain k)) (2*k)

theorem prove_claim_18 : claim_18 := by
  intro k _
  obtain ⟨hn,hl⟩ := padBaseInfo (List.finRange k) (padRangeNodup k)
  refine ⟨⟨_,hn,?_,by simpa only [List.length_finRange] using hl⟩, ?_⟩
  · rintro ⟨i,a⟩
    have hc : ∀ b : Fin 5, (b = 1 ∨ b = 2) ∨ padFiveEdge b 1 ∨ padFiveEdge b 2 := by decide
    rcases hc a with ha | ha | ha
    · exact Or.inl (padBaseMem.mpr ⟨padRangeMem i,ha⟩)
    · exact Or.inr ⟨(i,1),padBaseMem.mpr ⟨padRangeMem i,Or.inl rfl⟩,Or.inl ⟨rfl,ha⟩⟩
    · exact Or.inr ⟨(i,2),padBaseMem.mpr ⟨padRangeMem i,Or.inr rfl⟩,Or.inl ⟨rfl,ha⟩⟩
  · intro D _ h
    exact padLower h

def padOrder {A : Type} (_G : A → A → Prop) (n : Nat) : Prop :=
  ∃ D : List A, D.Nodup ∧ (∀ v, v ∈ D) ∧ D.length = n

def claim_19 : Prop :=
  ∀ k : Nat, 2 ≤ k → SimpleConnected (padChain k) ∧ padOrder (padChain k) k

theorem refute_claim_19 : ¬ claim_19 := by
  intro h
  obtain ⟨D,_,hD,he⟩ := (h 2 (by decide)).2
  have hd : Dominates (padChain 2) D := fun v => Or.inl (hD v)
  have hl := padLower hd
  omega

abbrev padFlat {k : Nat} (v : (Fin k × Fin 5) × Bool) := (v.1.2,v.2)

abbrev padLocal (a b : Fin 5 × Bool) : Prop :=
  (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (a.2 = b.2 ∧ padFiveEdge a.1 b.1)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
theorem padNoPair : ∀ (i j : Fin 5) (c d : Bool),
    ¬ (∀ (p : Fin 5) (e : Bool), p ≠ 0 ∧ p ≠ 4 →
      padLocal (p,e) (i,c) ∨ padLocal (p,e) (j,d)) := by decide

theorem padShort {A : Type} (v : A) (L : List A) (hl : L.length < 3) :
    ∃ a b : A, ∀ u ∈ L, u = a ∨ u = b := by
  match L with
  | [] => exact ⟨v,v,by simp⟩
  | [a] => exact ⟨a,a,by simp⟩
  | [a,b] => exact ⟨a,b,by simp⟩
  | _ :: _ :: _ :: t => simp at hl; omega

theorem padPrismLower {k : Nat} {D : List ((Fin k × Fin 5) × Bool)}
    (h : TotalDominates (Prism (padChain k)) D) : 3*k ≤ D.length := by
  have hm : ∀ i ∈ List.finRange k, 3 ≤ (D.filter (fun u => u.1.1 == i)).length := by
    intro i _
    apply Nat.le_of_not_lt
    intro hl
    obtain ⟨a,b,hab⟩ := padShort ((i,0),false) _ hl
    apply padNoPair a.1.2 b.1.2 a.2 b.2
    intro p e hp
    obtain ⟨u,hu,he⟩ := h ((i,p),e)
    have hs : u.1.1 = i ∧ padLocal (p,e) (padFlat u) := by
      rcases u with ⟨⟨j,q⟩,d⟩
      rcases he with ⟨h0,h1⟩ | ⟨h0,h1⟩
      · change (i,p) = (j,q) at h0
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h0
        exact ⟨rfl,Or.inl ⟨rfl,h1⟩⟩
      · simp only [padChain, hp.1, hp.2, false_and, and_false, or_false] at h1
        exact ⟨h1.1.symm,Or.inr ⟨h0,h1.2⟩⟩
    rcases hab u (List.mem_filter.mpr ⟨hu, by simp [hs.1]⟩) with rfl | rfl
    · exact Or.inl hs.2
    · exact Or.inr hs.2
  simpa only [List.length_finRange] using padCount (fun u => u.1.1) _ (padRangeNodup k) D hm

abbrev padEven {k : Nat} (i : Fin k) : Bool := decide (i.val % 2 = 0)
abbrev padMid {k : Nat} (i : Fin k) : Fin 5 × Bool :=
  if i.val + 1 < k then (1,padEven i) else (3,!(padEven i))

def padTriples {k : Nat} : List (Fin k) → List ((Fin k × Fin 5) × Bool)
  | [] => []
  | i :: J => ((i,0),padEven i) :: ((i,(padMid i).1),(padMid i).2) ::
    ((i,4),!(padEven i)) :: padTriples J

theorem padTripleMem {k : Nat} (i : Fin k) (a : Fin 5) (c : Bool) (J : List (Fin k)) :
    ((i,a),c) ∈ padTriples J ↔ i ∈ J ∧
    ((a,c) = (0,padEven i) ∨ (a,c) = padMid i ∨ (a,c) = (4,!(padEven i))) := by
  induction J with
  | nil => simp [padTriples]
  | cons j J ih =>
    by_cases hij : i = j
    · subst j
      rw [padTriples, List.mem_cons, List.mem_cons, List.mem_cons, ih]
      simp only [Prod.mk.injEq, List.mem_cons, true_or, true_and]
      rcases he : padMid i with ⟨x,y⟩
      simp only [Prod.mk.injEq]
      grind
    · rw [padTriples, List.mem_cons, List.mem_cons, List.mem_cons, ih]
      simp [hij]

theorem padTripleInfo {k : Nat} (J : List (Fin k)) (hn : J.Nodup) :
    (padTriples J).Nodup ∧ (padTriples J).length = 3 * J.length := by
  induction J with
  | nil => simp [padTriples]
  | cons i J ih =>
    rw [List.nodup_cons] at hn
    obtain ⟨hd,hl⟩ := ih hn.2
    rw [padTriples]
    constructor
    · simp only [List.nodup_cons, List.mem_cons, padTripleMem, hn.1, false_and, or_false,
        hd, Prod.mk.injEq, true_and, and_true]
      unfold padMid
      split <;> simp
    · simp only [List.length_cons, hl]
      omega

theorem padParity {k : Nat} (i j : Fin k) (h : i.val + 1 = j.val) :
    padEven j = !(padEven i) := by
  unfold padEven
  by_cases hi : i.val % 2 = 0
  · have hj : j.val % 2 ≠ 0 := by omega
    simp [hi,hj]
  · have hj : j.val % 2 = 0 := by omega
    simp [hi,hj]

abbrev padSlot (c : Bool) (m : Fin 5 × Bool) (a : Fin 5) (b : Bool) : Prop :=
  padLocal (a,b) (0,c) ∨ padLocal (a,b) m ∨ padLocal (a,b) (4,!c)

set_option synthInstance.maxSize 2048 in
theorem padNonLast : ∀ (c : Bool) (a : Fin 5) (b : Bool),
    padSlot c (1,c) a b ∨ (a = 4 ∧ b = !c) := by decide

set_option synthInstance.maxSize 2048 in
theorem padLast : ∀ (c : Bool) (a : Fin 5) (b : Bool),
    padSlot c (3,!c) a b ∨ (a = 0 ∧ b = c) := by decide

theorem padLiftEdge {k : Nat} {i : Fin k} {a z : Fin 5} {c d : Bool}
    (h : padLocal (a,c) (z,d)) :
    Prism (padChain k) ((i,a),c) ((i,z),d) := by
  rcases h with ⟨he,hne⟩ | ⟨he,ha⟩
  · change a = z at he
    subst z
    exact Or.inl ⟨rfl,hne⟩
  · exact Or.inr ⟨he,Or.inl ⟨rfl,ha⟩⟩

theorem padPrismDom {k : Nat} (hk : 2 ≤ k) :
    TotalDominates (Prism (padChain k)) (padTriples (List.finRange k)) := by
  rintro ⟨⟨i,a⟩,b⟩
  have inner : padSlot (padEven i) (padMid i) a b →
      ∃ u ∈ padTriples (List.finRange k), Prism (padChain k) ((i,a),b) u := by
    intro hs
    rcases hs with hs | hs | hs
    · refine ⟨((i,0),padEven i),?_,padLiftEdge hs⟩
      exact (padTripleMem _ _ _ _).mpr ⟨padRangeMem i,Or.inl rfl⟩
    · refine ⟨((i,(padMid i).1),(padMid i).2),?_,padLiftEdge hs⟩
      exact (padTripleMem _ _ _ _).mpr ⟨padRangeMem i,Or.inr (Or.inl rfl)⟩
    · refine ⟨((i,4),!(padEven i)),?_,padLiftEdge hs⟩
      exact (padTripleMem _ _ _ _).mpr ⟨padRangeMem i,Or.inr (Or.inr rfl)⟩
  by_cases hj : i.val + 1 < k
  · rcases padNonLast (padEven i) a b with hs | ⟨rfl,rfl⟩
    · apply inner
      rwa [padMid, ite_eq_left hj]
    · let j : Fin k := ⟨i.val+1,hj⟩
      refine ⟨((j,0),padEven j),?_,?_⟩
      · exact (padTripleMem _ _ _ _).mpr ⟨padRangeMem j,Or.inl rfl⟩
      · exact Or.inr ⟨(padParity i j rfl).symm,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
  · rcases padLast (padEven i) a b with hs | ⟨rfl,rfl⟩
    · apply inner
      rwa [padMid, ite_eq_right hj]
    · let j : Fin k := ⟨i.val-1,by omega⟩
      have hji : j.val + 1 = i.val := by dsimp [j]; omega
      refine ⟨((j,4),!(padEven j)),?_,?_⟩
      · exact (padTripleMem _ _ _ _).mpr ⟨padRangeMem j,Or.inr (Or.inr rfl)⟩
      · exact Or.inr ⟨padParity j i hji,Or.inr (Or.inr ⟨hji,rfl,rfl⟩)⟩

def claim_17 : Prop :=
  ∀ k : Nat, 2 ≤ k → MinimumSize (TotalDominates (Prism (padChain k))) (3*k)

theorem prove_claim_17 : claim_17 := by
  intro k hk
  obtain ⟨hd,hl⟩ := padTripleInfo (List.finRange k) (padRangeNodup k)
  refine ⟨⟨_,hd,padPrismDom hk,?_⟩,fun _ _ h => padPrismLower h⟩
  simpa only [List.length_finRange] using hl


open Finset

def onStep (G : V → V → Prop) (x y : V) : Prop := ∃ z, G z x ∧ G z y

def onConnected (G : V → V → Prop) (x y : V) : Prop := Walk (onStep G) x y

def onTwoParts (G : V → V → Prop) : Prop :=
  ∃ c : V → Bool, Function.Surjective c ∧ (∀ x y, G x y → c x ≠ c y) ∧
    ∀ x y, onConnected G x y ↔ c x = c y

theorem split_walk {G : V → V → Prop} (h : SimpleConnected G) {x y : V} (p : Walk G x y) :
    onConnected G x y ∨ ∃ z, onConnected G x z ∧ G z y := by
  induction p with
  | refl => exact Or.inl Walk.refl
  | @step v w _ e ih =>
    rcases ih with hv | ⟨z,hz,ez⟩
    · exact Or.inr ⟨v,hv,e⟩
    exact Or.inl (Walk.step hz ⟨v,h.2.1 _ _ ez,e⟩)

theorem on_same_color {G : V → V → Prop} {c : V → Bool} (hc : ∀ x y, G x y → c x ≠ c y)
    {x y : V} (p : onConnected G x y) : c x = c y := by
  unfold onConnected at p
  induction p with
  | refl => rfl
  | @step u v _ e ih =>
    obtain ⟨z,hu,hv⟩ := e
    have h₁ := hc _ _ hu
    have h₂ := hc _ _ hv
    exact ih.trans (by cases hz : c z <;> cases h1 : c u <;> cases h2 : c v <;> simp_all)

theorem on_color_iff {G : V → V → Prop} (h : SimpleConnected G) {c : V → Bool}
    (hc : ∀ x y, G x y → c x ≠ c y) (x y : V) : onConnected G x y ↔ c x = c y := by
  refine ⟨on_same_color hc, fun eq => ?_⟩
  rcases split_walk h (h.2.2.2 x y) with p | ⟨z,hz,e⟩
  · exact p
  exact (hc _ _ e ((on_same_color hc hz).symm.trans eq)).elim

theorem two_parts_when_edge {G : V → V → Prop} (h : SimpleConnected G) (b : Bipartite G)
    {x y : V} (e : G x y) : onTwoParts G := by
  obtain ⟨c,hc⟩ := b
  refine ⟨c,?_,hc,on_color_iff h hc⟩
  intro i
  by_cases hx : c x = i
  · exact ⟨x,hx⟩
  refine ⟨y,?_⟩
  have hy := hc _ _ e
  cases i <;> cases h₁ : c x <;> cases h₂ : c y <;> simp_all

theorem two_parts_nontrivial {n : ℕ} (hn : 2 ≤ n) {G : Fin n → Fin n → Prop}
    (h : SimpleConnected G) (b : Bipartite G) : onTwoParts G := by
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,hn⟩
  have edge {a d : Fin n} (p : Walk G a d) : a = d ∨ ∃ y z, G y z := by
    cases p with
    | refl => exact Or.inl rfl
    | step _ e => exact Or.inr ⟨_,_,e⟩
  rcases edge (h.2.2.2 u v) with e | ⟨y,z,eyz⟩
  · have bad : (0:ℕ) = 1 := congrArg Fin.val e
    contradiction
  exact two_parts_when_edge h b eyz

theorem connected_when_odd {G : V → V → Prop} (h : SimpleConnected G)
    (hb : ¬ Bipartite G) (x y : V) : onConnected G x y := by
  classical
  by_contra hxy
  have no_edge {u v} (e : G u v) (hu : onConnected G x u) (hv : onConnected G x v) : False := by
    have all {w} (p : Walk G u w) :
        onConnected G x w ∧ ∃ z, G w z ∧ onConnected G x z := by
      induction p with
      | refl => exact ⟨hu,v,e,hv⟩
      | @step r s _ e' ih =>
        obtain ⟨hr,z,er,hz⟩ := ih
        exact ⟨Walk.step hz ⟨r,er,e'⟩,r,h.2.1 _ _ e',hr⟩
    exact hxy (all (h.2.2.2 u y)).1
  apply hb
  refine ⟨fun z => decide (onConnected G x z),?_⟩
  intro u v e
  by_cases hu : onConnected G x u
  · have hv : ¬onConnected G x v := fun hv => no_edge e hu hv
    simp [hu,hv]
  have hv : onConnected G x v := by
    obtain ⟨z,hz,ez⟩ := (split_walk h (h.2.2.2 x u)).resolve_left hu
    exact Walk.step hz ⟨u,h.2.1 _ _ ez,e⟩
  simp [hu,hv]

def claim_20 : Prop :=
  ∀ (n : ℕ) (G : Fin n → Fin n → Prop), SimpleConnected G → Bipartite G → onTwoParts G

theorem refute_claim_20 : ¬claim_20 := by
  intro hs
  let G : Fin 1 → Fin 1 → Prop := fun _ _ => False
  have h : SimpleConnected G :=
    ⟨fun _ e => e,fun _ _ e => e,inferInstance,fun u v => by rw [Subsingleton.elim v u]; exact Walk.refl⟩
  obtain ⟨c,surj,_,_⟩ := hs 1 G h ⟨fun _ => false,fun _ _ e => e.elim⟩
  obtain ⟨a,ha⟩ := surj false
  obtain ⟨b,hb⟩ := surj true
  exact Bool.false_ne_true (ha.symm.trans ((congrArg c (Subsingleton.elim a b)).trans hb))

def claim_21 : Prop :=
  ∀ (n : ℕ) (G : Fin n → Fin n → Prop), SimpleConnected G → ¬ Bipartite G →
    ∀ x y, onConnected G x y

theorem prove_claim_21 : claim_21 := fun _ _ h hb => connected_when_odd h hb

def crossGraph (x y : Fin 8) : Prop :=
  let arc := fun (a b : ℕ) => ((a = 0 ∨ a = 2) ∧ b = a+1) ∨
    (4 ≤ b ∧ (a = (b-4)/2 ∨ a = 2+(b-4)%2))
  arc x.val y.val ∨ arc y.val x.val

theorem crossSimple : IsSimple crossGraph := by
  unfold IsSimple crossGraph
  decide

theorem crossMin : MinimumSize (Dominates crossGraph) 3 := by
  refine ⟨⟨[0,1,2],by decide,?_,rfl⟩,?_⟩
  · have d : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨
        crossGraph x 0 ∨ crossGraph x 1 ∨ crossGraph x 2 := by
      unfold crossGraph
      decide
    intro v
    simpa [or_assoc] using d v
  · have miss : ∀ a b : Fin 8, ∃ x : Fin 8,
        x ≠ a ∧ x ≠ b ∧ ¬crossGraph x a ∧ ¬crossGraph x b := by
      unfold crossGraph
      decide
    intro L _ hd
    by_contra! hn
    obtain ⟨a,b,hl⟩ : ∃ a b : Fin 8, ∀ x ∈ L, x = a ∨ x = b := by
      match L with
      | [] => exact ⟨0,0,by simp⟩
      | [a] => exact ⟨a,a,by simp⟩
      | [a,b] => exact ⟨a,b,by simp⟩
      | _::_::_::_ => simp at hn; omega
    obtain ⟨x,ha,hb,ca,cb⟩ := miss a b
    rcases hd x with t | ⟨w,hw,he⟩
    · exact (hl x t).elim ha hb
    rcases hl w hw with rfl|rfl
    · exact ca he
    · exact cb he

def fourD : List (Fin 8 × Bool) := [(0,false),(1,false),(2,true),(3,true)]

theorem crossTotal : TotalDominates (Prism crossGraph) fourD := by
  intro v
  simp only [fourD,List.mem_cons,List.not_mem_nil,or_false,
    or_and_right,exists_or,exists_eq_left]
  have hd : ∀ v, Prism crossGraph v (0,false) ∨ Prism crossGraph v (1,false) ∨
      Prism crossGraph v (2,true) ∨ Prism crossGraph v (3,true) := by
    rw [Prod.forall]
    intro a b
    fin_cases a <;> cases b <;> unfold Prism crossGraph <;> decide
  exact hd v


def hardSite : Fin 4 → Fin 8 × Bool := ![(4,false),(7,false),(5,true),(6,true)]

theorem prismCrossMin : MinimumSize (TotalDominates (Prism crossGraph)) 4 := by
  refine ⟨⟨fourD,by unfold fourD; decide,crossTotal,rfl⟩,?_⟩
  intro D nd total
  choose f hf hs using fun i : Fin 4 => total (hardSite i)
  have unique : ∀ i j : Fin 4, ∀ a : Fin 8, ∀ b : Bool,
      Prism crossGraph (hardSite i) (a,b) → Prism crossGraph (hardSite j) (a,b) → i = j := by
    unfold Prism crossGraph hardSite
    decide
  have fi : Function.Injective f := by
    intro i j he
    exact unique i j (f j).1 (f j).2 (by rw [← he]; exact hs i) (hs j)
  have sub : (univ.image f) ⊆ D.toFinset := by
    rw [image_subset_iff]
    exact fun i _ => List.mem_toFinset.mpr (hf i)
  have le := card_le_card sub
  rwa [card_image_of_injective _ fi,card_univ,Fintype.card_fin,List.toFinset_card_of_nodup nd] at le

def claim_22 : Prop :=
  ∀ (n : ℕ) (G : Fin n → Fin n → Prop) (g t : ℕ), IsSimple G →
    MinimumSize (Dominates G) g → MinimumSize (TotalDominates (Prism G)) t → 3*g ≤ 2*t

theorem refute_claim_22 : ¬claim_22 := by
  intro h
  have bad := h 8 crossGraph 3 4 crossSimple crossMin prismCrossMin
  omega

def pathEdge {m : ℕ} (x y : Fin m) : Prop := x.val+1 = y.val ∨ y.val+1 = x.val

def prodGraph {W : Type} (G : V → V → Prop) (H : W → W → Prop) (x y : V × W) : Prop :=
  (x.1 = y.1 ∧ H x.2 y.2) ∨ (x.2 = y.2 ∧ G x.1 y.1)

def examplesAt (p q : ℕ) : Prop :=
  MinimumSize (Dominates (@pathEdge p)) 2 ∧
  MinimumSize (TotalDominates (prodGraph (@pathEdge p) ((· ≠ ·) : Fin 3 → Fin 3 → Prop))) 4 ∧
  MinimumSize (TotalDominates (prodGraph (@pathEdge p) (@pathEdge p))) 4 ∧
  MinimumSize (TotalDominates (prodGraph (@pathEdge p) ((· ≠ ·) : Fin 4 → Fin 4 → Prop))) 4 ∧
  MinimumSize (TotalDominates (prodGraph (@pathEdge p) (@pathEdge q))) 6

theorem three_center : Dominates (@pathEdge 3) [1] := by
  intro v
  fin_cases v <;> simp [pathEdge]

theorem disjoint_sites {m : ℕ} {G : V → V → Prop} (f : Fin m → V)
    (uniq : ∀ i j x, G (f i) x → G (f j) x → i = j)
    {D : List V} (nd : D.Nodup) (ht : TotalDominates G D) : m ≤ D.length := by
  classical
  choose g hg hs using fun i : Fin m => ht (f i)
  have gi : Function.Injective g := by
    intro i j he
    exact uniq i j (g j) (by rw [← he]; exact hs i) (hs j)
  have sub : (univ.image g) ⊆ D.toFinset := by
    rw [image_subset_iff]
    exact fun i _ => List.mem_toFinset.mpr (hg i)
  have le := card_le_card sub
  rwa [card_image_of_injective _ gi,card_univ,Fintype.card_fin,List.toFinset_card_of_nodup nd] at le

theorem no_two_cover [Inhabited V] {G : V → V → Prop} (hm : ∀ a b, ∃ w, ¬G w a ∧ ¬G w b)
    {D : List V} (h : TotalDominates G D) : 3 ≤ D.length := by
  by_contra! hsmall
  obtain ⟨a,b,hsub⟩ : ∃ a b : V, ∀ x ∈ D, x=a ∨ x=b := by
    match D with
    | [] => exact ⟨default,default,by simp⟩
    | [x] => exact ⟨x,x,by simp⟩
    | [x,y] => exact ⟨x,y,by simp⟩
    | _::_::_::_ => simp at hsmall; omega
  obtain ⟨w,ha,hb⟩ := hm a b
  obtain ⟨u,hu,e⟩ := h w
  rcases hsub _ hu with rfl | rfl
  · exact ha e
  · exact hb e

theorem four_grid_lower {D : List (Fin 4 × Fin 4)} (ht : TotalDominates
    (prodGraph (@pathEdge 4) (@pathEdge 4)) D) (nd : D.Nodup) : 6 ≤ D.length := by
  refine disjoint_sites ![(0,0),(0,1),(1,3),(2,3),(3,0),(3,1)] ?_ nd ht
  simp only [Prod.forall,prodGraph,pathEdge]
  decide

theorem path_three_exact : MinimumSize (Dominates (@pathEdge 3)) 1 := by
  refine ⟨⟨[1], by decide,three_center,rfl⟩,?_⟩
  intro D _ h
  cases D with
  | nil => simpa using h 0
  | cons _ _ => simp

def claim_23 : Prop := examplesAt 3 4

theorem refute_claim_23 : ¬claim_23 := by
  intro h
  have u := h.1.2 [1] (by decide) three_center
  change 2 ≤ 1 at u
  omega

theorem path_edge_convention : ¬examplesAt 4 5 := by
  intro h
  obtain ⟨D,nd,td,hl⟩ := h.2.2.1.1
  have u := four_grid_lower td nd
  omega
theorem product_K3 : MinimumSize
    (TotalDominates (prodGraph (@pathEdge 3) ((· ≠ ·) : Fin 3 → Fin 3 → Prop))) 3 := by
  refine ⟨⟨[(0,0),(1,0),(2,0)],by decide,?_,rfl⟩,?_⟩
  · simp only [TotalDominates,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,
      exists_eq_left,Prod.forall,prodGraph,pathEdge]
    decide
  · intro D _ h
    refine no_two_cover ?_ h
    simp only [Prod.forall,Prod.exists,prodGraph,pathEdge]
    decide

theorem product_P3 : MinimumSize
    (TotalDominates (prodGraph (@pathEdge 3) (@pathEdge 3))) 3 := by
  refine ⟨⟨[(0,1),(1,1),(2,1)],by decide,?_,rfl⟩,?_⟩
  · simp only [TotalDominates,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,
      exists_eq_left,Prod.forall,prodGraph,pathEdge]
    decide
  · intro D _ h
    refine no_two_cover ?_ h
    simp only [Prod.forall,Prod.exists,prodGraph,pathEdge]
    decide

theorem product_K4 : MinimumSize
    (TotalDominates (prodGraph (@pathEdge 3) ((· ≠ ·) : Fin 4 → Fin 4 → Prop))) 3 := by
  refine ⟨⟨[(0,0),(1,0),(2,0)],by decide,?_,rfl⟩,?_⟩
  · simp only [TotalDominates,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,
      exists_eq_left,Prod.forall,prodGraph,pathEdge]
    decide
  · intro D _ h
    refine no_two_cover ?_ h
    simp only [Prod.forall,Prod.exists,prodGraph,pathEdge]
    decide

theorem product_P4 : MinimumSize
    (TotalDominates (prodGraph (@pathEdge 3) (@pathEdge 4))) 4 := by
  refine ⟨⟨[(1,0),(1,1),(1,2),(1,3)],by decide,?_,rfl⟩,?_⟩
  · simp only [TotalDominates,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,
      exists_eq_left,Prod.forall,prodGraph,pathEdge]
    decide
  · intro D nd h
    refine disjoint_sites ![(0,0),(0,1),(1,3),(2,3)] ?_ nd h
    simp only [Prod.forall,prodGraph,pathEdge]
    decide

open scoped Classical

abbrev CWord (n : ℕ) := Fin n → Bool

def toggle {n : ℕ} (i : Fin n) (x : CWord n) : CWord n :=
  fun j => if j = i then !(x j) else x j

theorem toggle_twice {n : ℕ} (i : Fin n) (x : CWord n) :
    toggle i (toggle i x) = x := by
  funext j
  by_cases h : j = i <;> simp [toggle, h]

theorem toggle_commute {n : ℕ} (i j : Fin n) (x : CWord n) :
    toggle j (toggle i x) = toggle i (toggle j x) := by
  funext a
  unfold toggle
  split_ifs <;> rfl

def togglePerm {n : ℕ} (i : Fin n) : Equiv.Perm (CWord n) :=
  ⟨toggle i, toggle i, toggle_twice i, toggle_twice i⟩

def wordEquiv : (n : ℕ) → CubeVerts n ≃ CWord n
  | 0 => show Unit ≃ (Fin 0 → Bool) from Equiv.ofUnique _ _
  | n+1 =>
    (Equiv.prodComm (CubeVerts n) Bool).trans
      ((Equiv.prodCongr (Equiv.refl Bool) (wordEquiv n)).trans
        (Fin.consEquiv (fun _ : Fin (n+1) => Bool)))

theorem toggle_head {n : ℕ} (b : Bool) (x : CWord n) :
    toggle 0 (Fin.cons b x) = Fin.cons (!b) x := by
  funext i
  cases i using Fin.cases with
  | zero => simp [toggle]
  | succ j => simp [toggle]

theorem toggle_tail {n : ℕ} (i : Fin n) (b : Bool) (x : CWord n) :
    toggle i.succ (Fin.cons b x) = Fin.cons b (toggle i x) := by
  funext a
  cases a using Fin.cases with
  | zero => simp [toggle,Ne.symm (Fin.succ_ne_zero i)]
  | succ j => simp [toggle]

theorem word_adj (n : ℕ) (x y : CubeVerts n) :
    Cube n x y ↔ ∃ i, wordEquiv n y = toggle i (wordEquiv n x) := by
  induction n with
  | zero => simp [Cube]
  | succ n ih =>
    change CubeVerts n × Bool at x y
    obtain ⟨x,b⟩ := x
    obtain ⟨y,c⟩ := y
    change ((x = y ∧ b ≠ c) ∨ (b = c ∧ Cube n x y)) ↔
      ∃ i : Fin (n+1), Fin.cons c (wordEquiv n y) = toggle i (Fin.cons b (wordEquiv n x))
    rw [ih]
    constructor
    · rintro (⟨rfl,h⟩ | ⟨rfl,i,hi⟩)
      · refine ⟨0, ?_⟩
        rw [toggle_head]
        cases b <;> cases c <;> simp_all
      · exact ⟨i.succ, by rw [toggle_tail,hi]⟩
    · rintro ⟨i,hi⟩
      cases i using Fin.cases with
      | zero =>
        rw [toggle_head] at hi
        have hc : c = !b := by simpa using congrFun hi 0
        have he : wordEquiv n y = wordEquiv n x := by
          funext j
          simpa using congrFun hi j.succ
        exact Or.inl ⟨((wordEquiv n).injective he).symm,by rw [hc]; simp⟩
      | succ i =>
        rw [toggle_tail] at hi
        have hb : c = b := by simpa using congrFun hi 0
        refine Or.inr ⟨hb.symm,i,?_⟩
        funext j
        simpa using congrFun hi j.succ

def ballSum {n : ℕ} (f : CWord n → ℕ) (x : CWord n) : ℕ :=
  f x + ∑ i : Fin n, f (toggle i x)

theorem sum_ball {n : ℕ} (f : CWord n → ℕ) :
    ∑ x, ballSum f x = (n+1) * ∑ x, f x := by
  unfold ballSum
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := (univ : Finset (CWord n))) (t := (univ : Finset (Fin n)))]
  have ht (i : Fin n) : (∑ x, f (toggle i x)) = ∑ x, f x :=
    Equiv.sum_comp (togglePerm i) f
  simp only [ht, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem ball_swap {n : ℕ} (f g : CWord n → ℕ) :
    ∑ x, f x * ballSum g x = ∑ x, ballSum f x * g x := by
  simp only [ballSum, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, sum_add_distrib]
  congr 1
  rw [sum_comm, sum_comm (s := (univ : Finset (CWord n))) (t := (univ : Finset (Fin n)))]
  refine sum_congr rfl fun i _ => ?_
  have h := Equiv.sum_comp (togglePerm i) (fun x => f (toggle i x) * g x)
  simpa [togglePerm,toggle_twice] using h

-- Off-diagonal two-step walks pair by reversing the order of the two flips.
theorem double_ball {n : ℕ} (f : CWord n → ℕ) (x : CWord n) (hx : f x = 0) :
    ∃ a : ℕ, ballSum (ballSum f) x = 2*a := by
  let g := fun i j : Fin n => f (toggle j (toggle i x))
  let u := fun i j : Fin n => if i < j then g i j else 0
  have pair (i j : Fin n) : g i j = u i j + u j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [u,h,not_lt.mpr h.le]
    · subst j
      simp [g,u,toggle_twice,hx]
    · simp [u,h,not_lt.mpr h.le,g,toggle_commute i j x]
  have total : (∑ i, ∑ j, g i j) = 2 * ∑ i, ∑ j, u i j := by
    calc
      _ = ∑ i, ∑ j, (u i j + u j i) := by
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => pair i j
      _ = (∑ i, ∑ j, u i j) + ∑ i, ∑ j, u j i := by simp only [sum_add_distrib]
      _ = _ := by rw [sum_comm (f := fun i j => u j i),two_mul]
  refine ⟨(∑ i, f (toggle i x)) + ∑ i, ∑ j, u i j, ?_⟩
  simp only [ballSum, hx, sum_add_distrib]
  unfold g at total
  rw [total]
  ring

theorem cube_card (n : ℕ) : Fintype.card (CWord n) = 2^n := by
  simp [CWord]

theorem cube_const (n a : ℕ) : (∑ _ : CWord n, a) = 2^n*a := by
  rw [sum_const,card_univ,cube_card,smul_eq_mul]

theorem sphere_count {n : ℕ} (f : CWord n → ℕ) (hf : ∀ x, 1 ≤ ballSum f x) :
    2^n ≤ (n+1) * ∑ x, f x := by
  rw [← sum_ball, ← mul_one (2^n), ← cube_const]
  exact sum_le_sum (fun x _ => hf x)

-- At even dimension the ordinary sphere bound gains a factor (n+1)/n.
theorem even_count {n : ℕ} (hn : 0 < n) (he : Even n)
    (f : CWord n → ℕ) (hb : ∀ x, f x ≤ 1) (hf : ∀ x, 1 ≤ ballSum f x) :
    2^n ≤ n * ∑ x, f x := by
  have local1 (x : CWord n) :
      n+2+f x * ballSum (ballSum f) x ≤ ballSum (ballSum f) x + (n+2) * f x := by
    rcases Nat.eq_zero_or_pos (f x) with hx|hx
    · obtain ⟨a,ha⟩ := double_ball f x hx
      have hs : ∑ i : Fin n, 1 ≤ ∑ i : Fin n, ballSum f (toggle i x) :=
        sum_le_sum (fun i _ => hf _)
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hs
      have hh : 1+n ≤ ballSum (ballSum f) x := Nat.add_le_add (hf x) hs
      obtain ⟨m,hm⟩ := he
      rw [hx, zero_mul, mul_zero]
      omega
    · have h1 := hb x
      rw [show f x = 1 by omega,one_mul,mul_one,add_comm]
  have hA := sum_le_sum (s := univ) (fun x _ => local1 x)
  rw [sum_add_distrib, cube_const, sum_add_distrib, ← Finset.mul_sum,
      ball_swap, sum_ball (ballSum f), sum_ball f] at hA
  have local2 (x : CWord n) :
      3 * ballSum f x ≤ ballSum f x * ballSum f x + 2 := by
    have h := hf x
    by_cases h1 : ballSum f x = 1
    · simp [h1]
    · have h2 : 2 ≤ ballSum f x := by omega
      nlinarith
  have hB := sum_le_sum (s := univ) (fun x _ => local2 x)
  rw [sum_add_distrib, cube_const, ← Finset.mul_sum, sum_ball f] at hB
  apply Nat.le_of_mul_le_mul_left _ hn
  nlinarith only [hA,hB]

def indSet {n : ℕ} (S : Finset (CWord n)) (x : CWord n) : ℕ :=
  if x ∈ S then 1 else 0

theorem ind_total {n : ℕ} (S : Finset (CWord n)) :
    ∑ x, indSet S x = S.card := by
  simp [indSet]

theorem lower_list {n : ℕ} (L : List (CubeVerts n)) (hl : L.Nodup)
    (hd : Dominates (Cube n) L) :
    2^n ≤ (n+1)*L.length ∧ (0 < n → Even n → 2^n ≤ n*L.length) := by
  let S := L.toFinset.image (wordEquiv n)
  have hs : S.card = L.length := by
    unfold S
    rw [card_image_of_injective _ (wordEquiv n).injective,
      List.toFinset_card_of_nodup hl]
  have mem (v : CubeVerts n) (hv : v ∈ L) : wordEquiv n v ∈ S :=
    mem_image_of_mem _ (List.mem_toFinset.mpr hv)
  have cover (x : CWord n) : 1 ≤ ballSum (indSet S) x := by
    obtain ⟨v,rfl⟩ := (wordEquiv n).surjective x
    rcases hd v with h|⟨w,hw,hvw⟩
    · exact le_add_right (by simp [indSet,mem v h])
    · obtain ⟨i,hi⟩ := (word_adj _ _ _).mp hvw
      have h := mem w hw
      rw [hi] at h
      have hone : indSet S (toggle i (wordEquiv n v)) = 1 := by simp [indSet,h]
      unfold ballSum
      exact le_add_left (hone.ge.trans (single_le_sum
        (f := fun j => indSet S (toggle j (wordEquiv n v))) (fun _ _ => Nat.zero_le _) (mem_univ i)))
  rw [← hs, ← ind_total S]
  exact ⟨sphere_count _ cover,fun hn he => even_count hn he _ (by intro x; unfold indSet; split <;> omega) cover⟩

abbrev ParitySpace (k : ℕ) := Fin k → ZMod 2

theorem parity_cancel {k : ℕ} (a : ParitySpace k) : a+a = 0 := by
  funext j
  exact (show ∀ t : ZMod 2, t+t = 0 by decide) (a j)

theorem parity_zero {k : ℕ} (a b : ParitySpace k) : a+b = 0 ↔ a = b := by
  constructor
  · intro h
    exact add_right_cancel (h.trans (parity_cancel b).symm)
  · rintro rfl
    exact parity_cancel _

theorem column_count (k : ℕ) :
    Fintype.card {a : ParitySpace k // a ≠ 0} = 2^k-1 := by
  rw [Fintype.card_subtype_compl (fun a : ParitySpace k => a = 0)]
  simp [ParitySpace, ZMod.card]

def labelSum {n k : ℕ} (b : Fin n → ParitySpace k) (x : CWord n) : ParitySpace k :=
  ∑ i, if x i then b i else 0

theorem label_toggle {n k : ℕ} (b : Fin n → ParitySpace k) (x : CWord n) (i : Fin n) :
    labelSum b (toggle i x) = labelSum b x + b i := by
  calc
    _ = ∑ j, ((if x j then b j else 0) + (if j = i then b i else 0)) := by
      apply sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        cases h : x i <;> simp [toggle,h,parity_cancel]
      · simp [toggle,h]
    _ = _ := by simp [sum_add_distrib,labelSum]

-- Label the coordinates by the nonzero binary k-vectors. Each closed ball
-- contains exactly one word of label sum zero.
theorem perfect_words (k n : ℕ) (hn : n+1 = 2^k) :
    ∃ S : Finset (CWord n), ∀ x, ballSum (indSet S) x = 1 := by
  let e : Fin n ≃ {a : ParitySpace k // a ≠ 0} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,column_count];omega)
  let b : Fin n → ParitySpace k := fun i => (e i).val
  let S : Finset (CWord n) := univ.filter fun x => labelSum b x = 0
  have nz (i : Fin n) : b i ≠ 0 := (e i).property
  have mem (x : CWord n) : x ∈ S ↔ labelSum b x = 0 := by simp [S]
  have tm (x : CWord n) (i : Fin n) :
      toggle i x ∈ S ↔ labelSum b x = b i := by
    rw [mem,label_toggle,parity_zero]
  refine ⟨S,fun x => ?_⟩
  by_cases h : labelSum b x = 0
  · have hh (i : Fin n) : toggle i x ∉ S := fun hi =>
      nz i (((tm x i).mp hi).symm.trans h)
    simp [ballSum,indSet,(mem x).mpr h,hh]
  · obtain ⟨i,hi⟩ := e.surjective ⟨labelSum b x,h⟩
    have he : b i = labelSum b x := congrArg Subtype.val hi
    have h1 : toggle i x ∈ S := (tm x i).mpr he.symm
    have h2 : x ∉ S := mt (mem x).mp h
    unfold ballSum
    rw [sum_eq_single i]
    · simp [indSet,h1,h2]
    · intro j _ hji
      have hj : toggle j x ∉ S := by
        intro hj
        apply hji
        exact e.injective (Subtype.ext (((tm x j).mp hj).symm.trans he.symm))
      simp [indSet,hj]
    · simp

theorem perfect_minimum (n k g : ℕ) (hn : n+1 = 2^k) (hg : (n+1)*g = 2^n) :
    MinimumSize (Dominates (Cube n)) g := by
  obtain ⟨S,hs⟩ := perfect_words k n hn
  let e := wordEquiv n
  let W := S.image e.symm
  have hc : S.card = g := by
    have hsum := sum_ball (indSet S)
    rw [ind_total] at hsum
    simp only [hs,cube_const,mul_one] at hsum
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) (hsum.symm.trans hg.symm)
  have mem (v : CubeVerts n) : v ∈ W.toList ↔ e v ∈ S := by
    rw [mem_toList,show W = S.image e.symm from rfl,mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa using hx
    · exact fun h => ⟨e v,h,e.symm_apply_apply v⟩
  constructor
  · refine ⟨W.toList,W.nodup_toList,?_,?_⟩
    · intro v
      by_cases h : e v ∈ S
      · exact Or.inl ((mem v).mpr h)
      have ex : ∃ i, toggle i (e v) ∈ S := by
        by_contra! hn
        have h0 := hs (e v)
        simp [ballSum,indSet,hn,h] at h0
      obtain ⟨i,hi⟩ := ex
      refine Or.inr ⟨e.symm (toggle i (e v)),(mem _).mpr ?_,(word_adj _ _ _).mpr ⟨i,?_⟩⟩
      · simpa using hi
      · exact e.apply_symm_apply _
    · rw [length_toList]
      exact (card_image_of_injective S e.symm.injective).trans hc
  · intro L hl hd
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [hg]
    exact (lower_list L hl hd).1

theorem prism_dom {V : Type} {G : V → V → Prop} {D : List V} (h : Dominates G D) :
    Dominates (Prism G) (twoLayers D) := fun v => Or.inr (lift_total h v)

theorem even_minimum (n g : ℕ) (he : Even (n+1)) (hg : (n+1)*g = 2^n)
    (hm : MinimumSize (Dominates (Cube n)) g) :
    MinimumSize (Dominates (Cube (n+1))) (2*g) := by
  obtain ⟨D,hd,hc,hl⟩ := hm.1
  constructor
  · exact ⟨twoLayers D,nodup_twoLayers _ hd,prism_dom hc,
      (length_twoLayers D).trans (congrArg (2 * ·) hl)⟩
  · intro L hL hC
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    calc
      (n+1)*(2*g) = 2^(n+1) := by rw [pow_succ,← hg];ring
      _ ≤ _ := (lower_list L hL hC).2 (by omega) he

theorem total_minimum (n g : ℕ) (hm : MinimumSize (Dominates (Cube n)) g) :
    MinimumSize (TotalDominates (Cube (n+1))) (2*g) := by
  obtain ⟨D,hd,hc,hl⟩ := hm.1
  constructor
  · exact ⟨twoLayers D,nodup_twoLayers _ hd,lift_total hc,
      (length_twoLayers D).trans (congrArg (2 * ·) hl)⟩
  · obtain ⟨c,hc⟩ := cube_bipartite n
    intro L hL hC
    change List (CubeVerts n × Bool) at L
    have h0 := hm.2 _ (shadow_nodup (c := c) (p := false) hL) (shadow_dominates hc hC false)
    have h1 := hm.2 _ (shadow_nodup (c := c) (p := true) hL) (shadow_dominates hc hC true)
    exact (two_mul g).le.trans ((Nat.add_le_add h0 h1).trans (shadows_length c L).le)

theorem dimension_counts (k : ℕ) :
    (2^k-1)+1 = 2^k ∧ 2*(2^(2^k-k-1)) = (2:ℕ)^(2^k-k) := by
  have ht := Nat.lt_two_pow_self (n := k)
  refine ⟨by omega,?_⟩
  rw [mul_comm,← pow_succ,show 2^k-k-1+1 = 2^k-k by omega]

theorem prove_claim_15 : claim_15 := by
  intro k hk
  obtain ⟨hn,hs⟩ := dimension_counts k
  have ht := Nat.lt_two_pow_self (n := k)
  have hg : (2^k-1+1)*2^(2^k-k-1) = (2:ℕ)^(2^k-1) := by
    rw [hn,← pow_add,show k+(2^k-k-1)=2^k-1 by omega]
  have hp := perfect_minimum _ _ _ hn hg
  have he : Even (2^k-1+1) := by
    rw [hn]
    exact even_two.pow_of_ne_zero (by omega)
  have hq := even_minimum _ _ he hg hp
  rw [hn,hs] at hq
  exact ⟨hp,hq⟩

theorem prove_claim_16 : claim_16 := by
  intro k hk
  obtain ⟨hp,hq⟩ := prove_claim_15 k hk
  obtain ⟨hn,hs⟩ := dimension_counts k
  have h₁ := total_minimum _ _ hq
  have h₂ := total_minimum _ _ hp
  rw [hn,hs] at h₂
  exact ⟨by rw [pow_succ (2:ℕ) (2^k-k),mul_comm];exact h₁,h₂⟩

end Audit.A4337
