import order67_lean.master.PrivFourCheck
import order67_lean.master.PrivLayModel
import order67_lean.private41.Matching

/-! Choose the base labels first, then order the groups by their
double-hit words and the four positions in each group by neighbourhood. -/
namespace Erdos151.Order67.Master.Priv.Four
open Reduction Exterior41 Private41
open scoped Classical

def word (f : Nat → Bool) := 32 * (f 0).toNat + 16 * (f 1).toNat +
  8 * (f 2).toNat + 4 * (f 3).toNat + 2 * (f 4).toNat + (f 5).toNat

theorem lexical {f d : Nat → Bool} {i : Nat} (h : word f ≤ word d) (hi : i < 6)
    (fi : f i = true) (di : d i = false) : ∃ j, j < i ∧ f j = false ∧ d j = true := by
  apply Classical.byContradiction
  intro no
  have low (j : Nat) (lt : j < i) : (d j).toNat ≤ (f j).toNat := by
    cases hd : d j <;> cases hf : f j
    · decide
    · decide
    · exact (no ⟨j,lt,hf,hd⟩).elim
    · decide
  have := low 0
  have := low 1
  have := low 2
  have := low 3
  have := low 4
  have := Bool.toNat_le (d 1)
  have := Bool.toNat_le (d 2)
  have := Bool.toNat_le (d 3)
  have := Bool.toNat_le (d 4)
  have := Bool.toNat_le (d 5)
  unfold word at h
  have r : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases r with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [fi,di] at h <;> omega

structure Base (M : Host) (A W I : Set67) (D : V → Set67) : Prop where
  cand : Candidate M A W D
  ten : count A = 10
  six : count W = 6
  sub : ∀ x, I x → A x
  four : count I = 4
  quads : ∀ x, I x → count (D x) = 4

noncomputable def heavy (M : Host) (D : V → Set67) (u : Nat → V) (x : V) (i : Nat) :=
  decide (2 ≤ into M (D x) (u i))

structure Pack (M : Host) (W I : Set67) (D : V → Set67) (u r : Nat → V)
    (q : Nat → Nat → V) : Prop where
  base : Labels W 6 u
  groups : Labels I 4 r
  row : ∀ i, i < 4 → Labels (D (r i)) 4 (q i)
  canonical : ∀ a b, a < b → b < 6 →
    Lay.Lex (Lay.matrix (Lay.adj M u)) (Lay.matrix (Lay.move (Lay.adj M u) a b)) 289
  outer : ∀ i j, i < j → j < 4 → word (heavy M D u (r i)) ≤ word (heavy M D u (r j))
  inner : ∀ i, i < 4 → ∀ a b, a < b → b < 4 →
    word (digit M u (q i a)) ≤ word (digit M u (q i b))

variable {M : Host} {A W I : Set67} {D : V → Set67} {u r : Nat → V} {q : Nat → Nat → V}

theorem permute (w : Labels W 6 u) {a b : Nat} (ab : a < b) (hb : b < 6) :
    Labels W 6 (fun x => u (Lay.swap a b x)) := by
  have l (x : Nat) (hx : x < 6) : Lay.swap a b x < 6 := by
    unfold Lay.swap; split; assumption; split <;> omega
  have inv (x : Nat) : Lay.swap a b (Lay.swap a b x) = x := by
    by_cases h : x = a
    · rw [h,Lay.swap_left,Lay.swap_right]
    by_cases j : x = b
    · rw [j,Lay.swap_right,Lay.swap_left]
    rw [Lay.fixed h j,Lay.fixed h j]
  refine ⟨fun _ hx => w.mem _ (l _ hx),?_⟩
  intro x y hx hy e
  have h := w.inj _ _ (l _ hx) (l _ hy) e
  rw [← inv x,h,inv]

theorem Base.assign (h : Base M A W I D) : ∃ u r q, Pack M W I D u r q := by
  obtain ⟨f,fl,_⟩ := labels _ _ h.six (fun _ => 0)
  obtain ⟨u,ul,lo⟩ := Lay.minimize 289 (Labels W 6)
    (fun u => Lay.matrix (Lay.adj M u)) ⟨f,fl⟩
  obtain ⟨r,rl,ord⟩ := labels _ _ h.four (fun x => word (heavy M D u x))
  have ex (i : Nat) (hi : i < 4) := labels _ _ (h.quads _ (rl.mem _ hi))
    (fun x => word (digit M u x))
  let q (i : Nat) := if hi : i < 4 then Classical.choose (ex i hi) else u
  have spec (i) (hi : i < 4) : Labels (D (r i)) 4 (q i) ∧
      ∀ a b, a < b → b < 4 → word (digit M u (q i a)) ≤ word (digit M u (q i b)) := by
    unfold q
    rw [dif_pos hi]
    exact Classical.choose_spec (ex i hi)
  exact ⟨u,r,q,ul,rl,fun i hi => (spec i hi).1,
    fun _ _ ab hb => lo _ (permute ul ab hb),ord,fun i hi => (spec i hi).2⟩

def idx (a : Nat) := (a-6)%4
def vertex (u : Nat → V) (q : Nat → Nat → V) (a : Nat) :=
  if a < 6 then u a else q (grp a) (idx a)

theorem index {a} (ha : a < 22) : grp a < 4 := by unfold grp; omega
theorem localIndex (a) : idx a < 4 := by unfold idx; omega
theorem owner {a} (lo : 6 ≤ a) : slot (grp a) (idx a) = a := by
  unfold slot grp idx
  omega
theorem baseVertex {a} (ha : a < 6) : vertex u q a = u a := if_pos ha
theorem rowVertex {a} (ha : 6 ≤ a) : vertex u q a = q (grp a) (idx a) :=
  if_neg (Nat.not_lt.mpr ha)
theorem entryVertex (i j) (hj : j < 4) : vertex u q (slot i j) = q i j := by
  rw [rowVertex (by unfold slot; omega)]
  have h : grp (slot i j) = i := by unfold grp slot; omega
  have e : idx (slot i j) = j := by unfold idx slot; omega
  rw [h,e]

namespace Pack
variable (w : Pack M W I D u r q)
include w

theorem assigned {a} (lo : 6 ≤ a) (hi : a < 22) :
    D (r (grp a)) (vertex u q a) := by
  rw [rowVertex lo]
  exact (w.row _ (index hi)).mem _ (localIndex _)

theorem all (h : Base M A W I D) : Labels (zone W I D) 22 (vertex u q) := by
  have active (a) (hi : a < 22) := h.sub _ (w.groups.mem (grp a) (index hi))
  constructor
  · intro a hi
    by_cases l : a < 6
    · exact .inl (by rw [baseVertex l]; exact w.base.mem a l)
    · exact .inr ⟨_,w.groups.mem _ (index hi),w.assigned (by omega) hi⟩
  intro a b ha hb e
  by_cases l : a < 6
  · by_cases t : b < 6
    · rw [baseVertex l,baseVertex t] at e
      exact w.base.inj _ _ l t e
    · have d := h.cand.dis _ _ (active b hb) (w.assigned (by omega) hb)
      rw [← e,baseVertex l] at d
      exact (d (w.base.mem a l)).elim
  by_cases t : b < 6
  · have d := h.cand.dis _ _ (active a ha) (w.assigned (by omega) ha)
    rw [e,baseVertex t] at d
    exact (d (w.base.mem b t)).elim
  have ea := w.assigned (show 6 ≤ a by omega) ha
  rw [e] at ea
  have same := h.cand.unique _ _ _ (active a ha) (active b hb) ea (w.assigned (by omega) hb)
  have eq := w.groups.inj _ _ (index ha) (index hb) same
  rw [rowVertex (by omega),rowVertex (by omega),eq] at e
  have j := (w.row _ (index hb)).inj _ _ (localIndex a) (localIndex b) e
  exact (owner (show 6 ≤ a by omega)).symm.trans (by rw [eq,j,owner (show 6 ≤ b by omega)])

end Pack
end Erdos151.Order67.Master.Priv.Four
