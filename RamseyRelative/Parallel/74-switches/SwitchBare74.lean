import SwitchBase74

/-! A triangle cannot pass through the new layer, including the contacts
to the core. This only concerns triangles internal to the proposed extension. -/

namespace Price58.R6.Switches
open Finset Sum

variable {M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [DecidableEq T]
  {Q : Graph (M ⊕ Fin 3)} (K : Input Q T)

private theorem common_bit {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact False.elim (ha rfl) | exact False.elim (hb rfl)

/-- A point of a pattern and a point of the first omitted group never see
the same shore at that coordinate. -/
private theorem opposite (z : Z K) (s : Shore K)
    (zero : s.1.2 = false) (sees : s.1.2 ≠ bit z.1.val s.1.1.val)
    (i : s.1.1.val = first K z.1) : False := by
  apply sees
  rw [zero,i]
  simp [bit,omitted]

private theorem part_eq {t : T} {i j : ℕ} (hi : t ∈ K.part i) (hj : t ∈ K.part j) :
    i = j := by
  by_contra ne
  exact disjoint_left.mp (K.apart i j ne) hi hj

/-- In the neighbourhood of a shore, two group points are independent.
A second shore has the opposite bit, so it cannot see any of the other
neighbours of the first shore. -/
private theorem atShore (s : Shore K) {x y : Y K}
    (a : edge K (inr (inr (inr s))) x) (b : edge K (inr (inr (inr s))) y)
    (c : edge K x y) : False := by
  rcases x with u|e|z|r <;> rcases y with v|d|w|t <;> simp only [edge] at a b c
  · exact K.free _ _ a.1 _ b.1 c
  · exact opposite K w s a.2 b (part_eq K a.1 c.1)
  · exact b.2 (a.2.trans c.2.symm)
  · exact opposite K w s a.2 b (a.1.symm.trans c)
  · exact b.2 (a.2.trans c.2.symm)
  · exact opposite K z s b.2 a (part_eq K b.1 c.1)
  · exact opposite K z s b.2 a (b.1.symm.trans c)
  · rw [b.1] at a
    exact b.2 (common_bit a c)
  · exact a.2 (b.2.trans c.2.symm)
  · exact a.2 (b.2.trans c.2.symm)
  · rw [a.1] at b
    exact a.2 (common_bit b c)
  · exact c.2 (common_bit (Ne.symm a.2) (Ne.symm b.2))

private theorem atPattern (z : Z K) {x y : Y K}
    (a : edge K (inr (inr (inl z))) x) (b : edge K (inr (inr (inl z))) y)
    (c : edge K x y) : False := by
  rcases x with u|e|p|s <;> rcases y with v|d|w|t <;> simp only [edge] at a b c
  · exact K.free _ _ a.1 _ b.1 c
  · exact opposite K z t c.2 b (part_eq K c.1 a.1)
  · exact opposite K z t c.2 b (c.1.symm.trans a)
  · exact opposite K z s c.2 a (part_eq K c.1 b.1)
  · exact opposite K z s c.2 a (c.1.symm.trans b)
  · rw [c.1] at a
    exact c.2 (common_bit a b)

private theorem original {x y z : Y K} (a : (graph K).adj x y) (b : (graph K).adj x z)
    (c : (graph K).adj y z) : ∃ t, x = inl t := by
  rcases x with u|e|p|s
  · exact ⟨u,rfl⟩
  · rcases y with v|d|w|t
    · exact False.elim a
    · exact False.elim a
    · exact False.elim (atPattern K w ((graph K).symm a) c b)
    · exact False.elim (atShore K t ((graph K).symm a) c b)
  · exact False.elim (atPattern K p a b c)
  · exact False.elim (atShore K s a b c)

theorem tf : (graph K).TriangleFree := by
  intro x y z a b c
  obtain ⟨u,rfl⟩ := original K a b c
  obtain ⟨v,rfl⟩ := original K ((graph K).symm a) c b
  obtain ⟨w,rfl⟩ := original K ((graph K).symm b) ((graph K).symm c) a
  exact K.tf a b c

/-- No private vertex can see two distinct core labels. -/
theorem unique (y : Y K) (x v : M ⊕ Fin 3) (hx : contact K y x) (hv : contact K y v) :
    x = v := by
  rcases y with t|e|z|s <;> simp only [contact] at hx hv
  · exact K.marker.injective (hx.symm.trans hv)
  · exact hx.symm.trans hv

/-- The omission of the assigned marker makes every core neighbourhood
inside the layer independent. -/
theorem fibres (u v : Y K) (x : M ⊕ Fin 3) (hu : contact K u x) (hv : contact K v x) :
    ¬ (graph K).adj u v := by
  intro h
  rcases u with t|e|z|s <;> rcases v with w|d|p|r <;>
    simp only [contact,graph,edge] at hu hv h
  · rw [hu,hv] at h
    exact K.markers x x h
  · exact h.2 (hu.trans (congrArg K.marker hv.symm))
  · exact h.2 (hv.trans (congrArg K.marker hu.symm))

end Price58.R6.Switches
