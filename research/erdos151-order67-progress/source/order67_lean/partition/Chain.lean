import order67_lean.partition.Mask

namespace Erdos151.Order67.Partition

structure Entry where
  key : Key
  mask : Mask

/-- The subdirectory (empty for the root ledger) and the literal certificate ID. -/
structure Label where
  stage : String
  name : String
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq

structure Removal where
  item : Entry
  label : Label

def hit (k : Key) (x : Nat) (i : Entry) : Bool :=
  (i.key == k) && i.mask.testBit x

def assigned (k : Key) (x : Nat) (c : Removal) := hit k x c.item

theorem hit_iff {k : Key} {x : Nat} {i : Entry} :
    hit k x i = true ↔ i.key = k ∧ live i.mask x := by
  simp [hit, live]

/-- A cut must spend at least one currently live bit of this very key. -/
def chain (k : Key) (m : Mask) (cs : List Removal) (r : Mask) : Bool :=
  match cs with
  | [] => m == r
  | c :: tail => (c.item.key == k) && (c.item.mask != 0) && subset c.item.mask m &&
      chain k (minus m c.item.mask) tail r

variable {k : Key} {m r s : Mask} {cs ds : List Removal}

theorem chain_step {c : Removal} :
    chain k m (c :: cs) r = true ↔
      c.item.key = k ∧ c.item.mask ≠ 0 ∧ (∀ x, live c.item.mask x → live m x) ∧
        chain k (minus m c.item.mask) cs r = true := by
  simp [chain, subset_iff, and_assoc]

theorem chain_append (h : chain k m cs r = true) (g : chain k r ds s = true) :
    chain k m (cs ++ ds) s = true := by
  induction cs generalizing m with
  | nil => simp [chain] at h; subst m; exact g
  | cons _ _ ih =>
    obtain ⟨a,b,c,d⟩ := chain_step.mp h
    exact chain_step.mpr ⟨a,b,c,ih d⟩

theorem chain_shape (h : chain k m cs r = true) :
    ∀ c ∈ cs, c.item.key = k ∧ c.item.mask ≠ 0 ∧ ∀ x, live c.item.mask x → live m x := by
  induction cs generalizing m with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨a,b,d,e⟩ := chain_step.mp h
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨a,b,d⟩
    · obtain ⟨p,q,t⟩ := ih e f hf
      exact ⟨p,q,fun x hx => (live_minus.mp (t x hx)).1⟩

def unitBit (b : Bool) : Nat := if b then 1 else 0

/-- Count occurrences, including repetitions of the very same label and mask. -/
theorem chain_balance (h : chain k m cs r = true) (q : Key) (x : Nat) :
    cs.countP (assigned q x) + unitBit (hit q x ⟨k,r⟩) = unitBit (hit q x ⟨k,m⟩) := by
  induction cs generalizing m with
  | nil => simp [chain] at h; subst m; simp
  | cons c cs ih =>
    obtain ⟨a,_,d,e⟩ := chain_step.mp h
    have bal := ih e
    have part : unitBit (assigned q x c) + unitBit (hit q x ⟨k,minus m c.item.mask⟩) =
        unitBit (hit q x ⟨k,m⟩) := by
      simp only [unitBit, assigned, hit_iff, a, live_minus]
      by_cases hk : k = q
      · by_cases hx : live c.item.mask x
        · simp [hk, hx, d x hx]
        · simp [hk, hx]
      · simp [hk]
    rw [List.countP_cons]
    unfold unitBit at *
    omega

theorem chain_once (h : chain k m cs 0 = true) {x : Nat} (hx : live m x) :
    cs.countP (assigned k x) = 1 := by
  simpa [unitBit, hit_iff, hx] using chain_balance h k x

/-- Explicit saved residuals after each phase. Zero may persist through empty phases. -/
structure Phase where
  cuts : List Removal
  after : Mask

def replay (k : Key) (m : Mask) (ps : List Phase) (r : Mask) : Bool :=
  match ps with
  | [] => m == r
  | p :: tail => chain k m p.cuts p.after && replay k p.after tail r

theorem replay_chain {ps : List Phase} (ok : replay k m ps r = true) :
    chain k m (ps.flatMap Phase.cuts) r = true := by
  induction ps generalizing m with
  | nil => exact ok
  | cons p ps ih =>
    simp only [replay, Bool.and_eq_true] at ok
    rw [List.flatMap_cons]
    exact chain_append ok.1 (ih ok.2)

/-- Every saved checkpoint, including the empty one, is the exact prefix remainder. -/
theorem replay_split {ps qs : List Phase} {p : Phase}
    (ok : replay k m (ps ++ p :: qs) r = true) :
    chain k m ((ps ++ [p]).flatMap Phase.cuts) p.after = true ∧
    replay k p.after qs r = true := by
  induction ps generalizing m with
  | nil =>
    simp only [List.nil_append, replay, Bool.and_eq_true] at ok
    simpa using ok
  | cons a ps ih =>
    simp only [List.cons_append, replay, Bool.and_eq_true] at ok
    obtain ⟨left,right⟩ := ih ok.2
    rw [List.cons_append, List.flatMap_cons]
    exact ⟨chain_append ok.1 left, right⟩

structure Row where
  input : Entry
  phases : List Phase
  rest : Mask

def Row.cuts (w : Row) := w.phases.flatMap Phase.cuts
def Row.output (w : Row) : Entry := ⟨w.input.key,w.rest⟩
def Row.check (w : Row) : Bool :=
  w.input.mask != 0 && replay w.input.key w.input.mask w.phases w.rest

theorem Row.sound {w : Row} (ok : w.check = true) :
    chain w.input.key w.input.mask w.cuts w.rest = true :=
  by
    simp only [Row.check, Bool.and_eq_true] at ok
    exact replay_chain ok.2

end Erdos151.Order67.Partition
