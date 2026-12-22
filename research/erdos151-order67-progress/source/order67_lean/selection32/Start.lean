import order67_lean.selection32.Basic

/-! A proper colouring of the *inherited* marked graph has an exact
three-way edge partition. Each colour difference is a nonzero two-bit xor. -/

namespace Erdos151.Order67.Selection32
open Reduction Exterior41

def Proper (G : Host) (Y : Set67) (col : V → Fin 4) : Prop :=
  ∀ x y, (inherited G Y).adj x y → col x ≠ col y

def Four (G : Host) (Y : Set67) : Prop := ∃ col, Proper G Y col

def UniqueCopy (G : Host) (Y : Set67) (c : Triple) : Prop :=
  ∀ x y, (inherited G Y).adj x y →
    (if c 0 x y then 1 else 0 : Nat) + (if c 1 x y then 1 else 0) +
      (if c 2 x y then 1 else 0) = 1

def bit (i : Fin 3) (a b : Fin 4) : Bool := decide ((a.val ^^^ b.val) = i.val + 1)

def difference (col : V → Fin 4) : Triple :=
  fun i x y => bit i (col x) (col y)

private theorem diff_symm : ∀ (i : Fin 3) (a b : Fin 4), bit i a b = bit i b a := by
  decide +kernel

private theorem diff_tri : ∀ (i : Fin 3) (a b d : Fin 4), a ≠ b → b ≠ d → d ≠ a →
    ¬ (bit i a b = bit i b d ∧ bit i b d = bit i d a) := by
  decide +kernel

private theorem diff_exact : ∀ (a b : Fin 4), a ≠ b →
    (if bit 0 a b then 1 else 0 : Nat) + (if bit 1 a b then 1 else 0) +
      (if bit 2 a b then 1 else 0) = 1 := by
  decide +kernel

private theorem diff_covered : ∀ (a b : Fin 4), a ≠ b → ∃ i, bit i a b = true := by
  decide +kernel

variable {G : Host} {Y : Set67} {col : V → Fin 4}

theorem difference_exact (h : Proper G Y col) :
    Admissible G Y (difference col) ∧ Cover G Y (difference col) ∧
      UniqueCopy G Y (difference col) :=
  ⟨fun i => ⟨fun _ _ => diff_symm _ _ _,fun x y z xy yz zx =>
    diff_tri i _ _ _ (h x y xy) (h y z yz) (h z x zx)⟩,
    fun x y e => diff_covered _ _ (h x y e),
    fun x y e => diff_exact _ _ (h x y e)⟩

theorem four_start (h : Four G Y) : ∃ c, Admissible G Y c ∧ Cover G Y c ∧ UniqueCopy G Y c := by
  obtain ⟨col,proper⟩ := h
  exact ⟨difference col,difference_exact proper⟩

/-- The centre colour may depend on the component of the link, provided it
    agrees across every chord and is absent at every incident position. -/
def Misses (G : Host) (L : Set67) (col : V → Fin 4) : Prop :=
  ∃ centre : V → Fin 4, (∀ x, L x → centre x ≠ col x) ∧
    ∀ x y, L x → L y → G.adj x y → centre x = centre y

theorem zero_spokes {L : Set67} (chords : ∀ x y, L x → L y → G.adj x y → col x ≠ col y)
    (h : Misses G L col) :
    ∃ u, Legal G L (difference col) u ∧ Spread L u ∧ copies L u = count L := by
  obtain ⟨centre,fresh,eq⟩ := h
  let u : Spokes := fun i x => bit i (centre x) (col x)
  refine ⟨u,?_,fun x hx => diff_covered _ _ (fresh x hx),?_⟩
  · intro i x y hx hy e
    dsimp only [u,difference]
    rw [← eq x y hx hy e, diff_symm i (centre x) (col y)]
    exact diff_tri i _ _ _ (fresh x hx) (chords x y hx hy e) (fun same => fresh y hy ((eq x y hx hy e).symm.trans same.symm))
  · have t : (count L : Int) = (used L u 0 : Int) + used L u 1 + used L u 2 := by
      unfold used
      rw [← indicator, ← indicator, ← indicator, ← indicator, ← total_add, ← total_add]
      apply total_congr
      intro x
      by_cases hx : L x
      · have a := diff_exact _ _ (fresh x hx)
        dsimp only [u]
        simp only [keep,hx,true_and,if_true]
        split <;> split <;> split <;> simp_all
      · simp [hx,keep]
    unfold copies
    omega

end Erdos151.Order67.Selection32
