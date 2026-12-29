import Std

/-!
For each fixed matching, use the left index also for its right mate.  These
lemmas concern anchor occupancy only.  A selected gadget already excludes
all old neighbours of both its mates.  Rows outside the anchor lists must
be handled separately in the graph argument.
-/

namespace Erdos151.Redirect91

/-- A left and a right set, both indexed by the matched pairs. -/
structure Rows (ι : Type _) where
  L : ι → Prop
  R : ι → Prop

variable {ι : Type _}

/-- The old anchor selection misses both site unions and respects the matching. -/
def Legal (sites old : Rows ι) : Prop :=
  ∀ i, (old.L i → ¬ sites.L i) ∧ (old.R i → ¬ sites.R i) ∧
    ¬ (old.L i ∧ old.R i)

/-- Forget the matching. Add exactly one unused mate per selected gadget,
    none otherwise, leaving each requested row missed. -/
def Refill (req old : Rows ι) (f : ι → Prop) (add : Rows ι) : Prop :=
  ∀ i, (f i ↔ add.L i ∨ add.R i) ∧ ¬ (add.L i ∧ add.R i) ∧
    ¬ (old.L i ∧ add.L i) ∧ ¬ (old.R i ∧ add.R i) ∧
    ((old.L i ∨ add.L i) → ¬ req.L i) ∧
    ((old.R i ∨ add.R i) → ¬ req.R i)

/-- Exact condition for one actual choice of old anchors and gadgets.
    An unselected gadget has no availability requirement. -/
theorem refill_iff (req old : Rows ι) (f : ι → Prop) :
    (∃ add, Refill req old f add) ↔
    ∀ i, (old.L i → ¬ req.L i) ∧ (old.R i → ¬ req.R i) ∧
      (f i → (¬ old.L i ∧ ¬ req.L i) ∨ (¬ old.R i ∧ ¬ req.R i)) := by
  constructor
  · rintro ⟨add, h⟩ i
    have := h i
    grind
  · intro h
    let takeLeft := fun i => f i ∧ ¬ old.L i ∧ ¬ req.L i
    refine ⟨⟨takeLeft, fun i => f i ∧ ¬ takeLeft i⟩, ?_⟩
    intro i
    have := h i
    dsimp [takeLeft]
    grind

/-- Each requested anchor has both mates excluded by the site unions.
    No pair is requested from both sides. -/
def Compatible (sites req : Rows ι) : Prop :=
  ∀ i, ((req.L i ∨ req.R i) → sites.L i ∧ sites.R i) ∧
    ¬ (req.L i ∧ req.R i)

/-- A single test selection occupies one old mate wherever possible.
    Selecting every gadget then forces both mates to be used on such pairs. -/
def full (sites : Rows ι) : Rows ι :=
  ⟨fun i => ¬ sites.L i, fun i => sites.L i ∧ ¬ sites.R i⟩

theorem full_legal (sites : Rows ι) : Legal sites (full sites) := by
  intro i
  dsimp [full]
  grind

theorem full_test (sites req : Rows ι)
    (h : ∃ add, Refill req (full sites) (fun _ => True) add) :
    Compatible sites req := by
  intro i
  have := (refill_iff ..).mp h i
  dsimp [full] at this
  grind

/-- Exact universal test for a fixed request. -/
theorem universal_refill_iff (sites req : Rows ι) :
    (∀ old, Legal sites old → ∀ f, ∃ add, Refill req old f add) ↔
    Compatible sites req := by
  constructor
  · intro h
    exact full_test sites req (h _ (full_legal sites) _)
  · intro h old ho f
    apply (refill_iff ..).mpr
    intro i
    have := h i
    have := ho i
    grind

/-- Allow any family of requests fixed independently of the old anchors and
    gadget choices. If one can choose a request after seeing each selection,
    a single request already works for every selection. -/
theorem adaptive_refill_iff (sites : Rows ι) (eligible : Rows ι → Prop) :
    (∀ old, Legal sites old → ∀ f, ∃ req, eligible req ∧ ∃ add, Refill req old f add) ↔
    ∃ req, eligible req ∧ Compatible sites req := by
  constructor
  · intro h
    obtain ⟨req, he, hr⟩ := h _ (full_legal sites) (fun _ => True)
    exact ⟨req, he, full_test sites req hr⟩
  · rintro ⟨req, he, h⟩ old ho f
    exact ⟨req, he, (universal_refill_iff ..).mpr h old ho f⟩

#print axioms refill_iff
#print axioms universal_refill_iff
#print axioms adaptive_refill_iff

end Erdos151.Redirect91
