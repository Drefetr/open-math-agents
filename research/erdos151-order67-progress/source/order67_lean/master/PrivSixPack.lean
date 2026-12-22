import order67_lean.master.PrivSixCheck
import order67_lean.master.PrivPairPack
import order67_lean.private41.SixQuads

/-! Choose the base labels first, then order the groups by their
double-hit words and the four positions in each group by neighbourhood. -/
namespace Erdos151.Order67.Master.Priv.Six
open Reduction Exterior41 Private41
open scoped Classical

structure Base (M : Host) (A W I : Set67) (D : V → Set67) : Prop where
  cand : Candidate M A W D
  ten : count A = 10
  five : count W = 5
  sub : ∀ x, I x → A x
  six : count I = 6
  quads : ∀ x, I x → count (D x) = 4

noncomputable def heavy (M : Host) (D : V → Set67) (u : Nat → V) (x : V) (i : Nat) :=
  decide (2 ≤ into M (D x) (u i))

structure Pack (M : Host) (W I : Set67) (D : V → Set67) (u r : Nat → V)
    (q : Nat → Nat → V) : Prop where
  base : Labels W 5 u
  groups : Labels I 6 r
  row : ∀ i, i < 6 → Labels (D (r i)) 4 (q i)
  canonical : ∀ a b, a < b → b < 5 →
    Lay.Lex (Lay.matrix (Lay.adj M u)) (Lay.matrix (Lay.move (Lay.adj M u) a b)) 289
  outer : ∀ i j, i < j → j < 6 → Pair.word 5 (heavy M D u (r i)) ≤ Pair.word 5 (heavy M D u (r j))
  inner : ∀ i, i < 6 → ∀ a b, a < b → b < 4 →
    Pair.word 5 (digit M u (q i a)) ≤ Pair.word 5 (digit M u (q i b))

variable {M : Host} {A W I : Set67} {D : V → Set67} {u r : Nat → V} {q : Nat → Nat → V}

theorem permute (w : Labels W 5 u) {a b : Nat} (ab : a < b) (hb : b < 5) :
    Labels W 5 (fun x => u (Lay.swap a b x)) := by
  have l (x : Nat) (hx : x < 5) : Lay.swap a b x < 5 := by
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
  obtain ⟨f,fl,_⟩ := labels _ _ h.five (fun _ => 0)
  obtain ⟨u,ul,lo⟩ := Lay.minimize 289 (Labels W 5)
    (fun u => Lay.matrix (Lay.adj M u)) ⟨f,fl⟩
  obtain ⟨r,rl,ord⟩ := labels _ _ h.six (fun x => Pair.word 5 (heavy M D u x))
  have ex (i : Nat) (hi : i < 6) := labels _ _ (h.quads _ (rl.mem _ hi))
    (fun x => Pair.word 5 (digit M u x))
  let q (i : Nat) := if hi : i < 6 then Classical.choose (ex i hi) else u
  have spec (i) (hi : i < 6) : Labels (D (r i)) 4 (q i) ∧
      ∀ a b, a < b → b < 4 → Pair.word 5 (digit M u (q i a)) ≤ Pair.word 5 (digit M u (q i b)) := by
    unfold q
    rw [dif_pos hi]
    exact Classical.choose_spec (ex i hi)
  exact ⟨u,r,q,ul,rl,fun i hi => (spec i hi).1,
    fun _ _ ab hb => lo _ (permute ul ab hb),ord,fun i hi => (spec i hi).2⟩

def idx (a : Nat) := (a-5)%4
def vertex (u : Nat → V) (q : Nat → Nat → V) (a : Nat) :=
  if a < 5 then u a else q (grp a) (idx a)

theorem index {a} (ha : a < 29) : grp a < 6 := by unfold grp; omega
theorem localIndex (a) : idx a < 4 := by unfold idx; omega
theorem owner {a} (lo : 5 ≤ a) : slot (grp a) (idx a) = a := by
  unfold slot grp idx
  omega
theorem baseVertex {a} (ha : a < 5) : vertex u q a = u a := if_pos ha
theorem rowVertex {a} (ha : 5 ≤ a) : vertex u q a = q (grp a) (idx a) :=
  if_neg (Nat.not_lt.mpr ha)
theorem entryVertex (i j) (hj : j < 4) : vertex u q (slot i j) = q i j := by
  rw [rowVertex (by unfold slot; omega)]
  have h : grp (slot i j) = i := by unfold grp slot; omega
  have e : idx (slot i j) = j := by unfold idx slot; omega
  rw [h,e]

namespace Pack
variable (w : Pack M W I D u r q)
include w

theorem assigned {a} (lo : 5 ≤ a) (hi : a < 29) :
    D (r (grp a)) (vertex u q a) := by
  rw [rowVertex lo]
  exact (w.row _ (index hi)).mem _ (localIndex _)

theorem all (h : Base M A W I D) : Labels (zone W I D) 29 (vertex u q) := by
  have active (a) (hi : a < 29) := h.sub _ (w.groups.mem (grp a) (index hi))
  constructor
  · intro a hi
    by_cases l : a < 5
    · exact .inl (by rw [baseVertex l]; exact w.base.mem a l)
    · exact .inr ⟨_,w.groups.mem _ (index hi),w.assigned (by omega) hi⟩
  intro a b ha hb e
  by_cases l : a < 5
  · by_cases t : b < 5
    · rw [baseVertex l,baseVertex t] at e
      exact w.base.inj _ _ l t e
    · have d := h.cand.dis _ _ (active b hb) (w.assigned (by omega) hb)
      rw [← e,baseVertex l] at d
      exact (d (w.base.mem a l)).elim
  by_cases t : b < 5
  · have d := h.cand.dis _ _ (active a ha) (w.assigned (by omega) ha)
    rw [e,baseVertex t] at d
    exact (d (w.base.mem b t)).elim
  have ea := w.assigned (show 5 ≤ a by omega) ha
  rw [e] at ea
  have same := h.cand.unique _ _ _ (active a ha) (active b hb) ea (w.assigned (by omega) hb)
  have eq := w.groups.inj _ _ (index ha) (index hb) same
  rw [rowVertex (by omega),rowVertex (by omega),eq] at e
  have j := (w.row _ (index hb)).inj _ _ (localIndex a) (localIndex b) e
  exact (owner (show 5 ≤ a by omega)).symm.trans (by rw [eq,j,owner (show 5 ≤ b by omega)])

end Pack
end Erdos151.Order67.Master.Priv.Six
