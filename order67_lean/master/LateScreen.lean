import order67_lean.master.LateTicket

/-! All late thresholds expressed on the local matrix. Large-mask
intersections can prune the computation. The definitive checks use the
actual closed masks and their cost. -/
namespace Erdos151.Order67.Master.Joint
open Reduction Exterior41 Floor125 R13
open scoped Classical

variable {n : Nat} {Q : Host} {x : V} {L : Link n}

noncomputable def mass (L : Link n) : Int := ((List.finRange n).map fun i => (L.w i : Int)).sum
noncomputable def occur (L : Link n) (k : Nat) : Int :=
  ((List.finRange n).map fun i => keep (8 + L.w i = k) 1).sum

noncomputable def room (L : Link n) :=
  124 - 8 * (n : Int) - mass L + L.cost (fun _ => True)

noncomputable def lossSum (L : Link n) :=
  ((List.finRange n).map fun i =>
    max 0 (6 - (7 + (L.w i : Int) - count (L.adj i)))).sum

def full (L : Link n) (i : Fin n) := starts L i ∧ ∀ j, L.omitted i j

structure Checked (L : Link n) : Prop where
  shape : Shape L
  range : ∀ i, L.w i ≤ 4
  bounds : Caps40 n (mass L) (occur L 11) (occur L 12)
  forced : ∀ i, 4 < count (L.adj i) → 1 ≤ L.w i
  forcedFat : ∀ i, 5 < count (L.adj i) → 2 ≤ L.w i
  light : n = 8 → ∀ i, L.w i = 0 → count (L.adj i) ≤ 3
  cost : ∀ i, starts L i → L.loss (L.omitted i) ≤ 59
  partials : (n = 8 ∨ n = 9) → n ≤ count (full L) + 1 → 65 < room L
  allEight : n = 8 → count (full L) = 8 → 67 ≤ room L ∧
    (room L ≤ 68 → lossSum L ≤ room L - 65)

theorem sum_near (a : Numbering Q x L) (g : V → Int) :
    neighbours Q g x = ((List.finRange n).map fun i => g (a.f i)).sum := by
  rw [neighbours,a.all.sum_eq,show positions (fun _ : Fin n => True) = List.finRange n by
    simp [positions]]

theorem mass_eq (a : Numbering Q x L) : excess Q x = mass L := by
  rw [excess,sum_near a,mass]
  have eq (i) : weight Q (a.f i) = L.w i := by
    rw [incident_weight (a.adj i),a.label]
    omega
  simp only [eq]

theorem occur_eq (a : Numbering Q x L) (k : Nat) : mult Q x k = occur L k := by
  rw [mult,sum_near a,occur]
  simp only [a.label]

theorem pres (a : Numbering Q x L) (i : Fin n) :
    (count (prescribed Q x (a.f i)) : Int) = 7 + (L.w i : Int) - count (L.adj i) := by
  have split : into Q (complement (Q.adj x)) (a.f i) =
      count (prescribed Q x (a.f i)) + count (fun y => y = x) := by
    apply Nat.le_antisymm
    · apply count_cover_le
      intro y e
      exact (Classical.em (y = x)).elim Or.inr fun ny => .inl ⟨e.2,ny,e.1⟩
    exact count_disjoint_le (fun _ h => ⟨h.2.2,h.1⟩)
      (fun _ e => e.symm ▸ And.intro (Q.loopless x) (Q.symm (a.adj i))) (fun _ h => h.2.1)
  have part := partition_degree Q (Q.adj x) (a.f i)
  rw [count_singleton] at split
  rw [a.all.degree_into_mask,split,a.label] at part
  simp only [true_and] at part
  change count (L.adj i) + (count (prescribed Q x (a.f i)) + 1) = 8 + L.w i at part
  omega

theorem shortage_eq (a : Numbering Q x L) : shortage Q x = lossSum L := by
  rw [shortage,sum_near a,lossSum]
  simp only [pres a]

theorem room_eq (a : Numbering Q x L) : roomLeft true Q x = room L := by
  rw [roomLeft,mass_eq a,a.size,a.all.cost_eq]
  simp [room]

theorem full_eq (a : Numbering Q x L) : count (fullStarts Q x) = count (full L) := by
  apply Image.card (a := a)
  refine ⟨fun _ p => p.1.1,?_⟩
  intro i
  rw [fullStarts,starts_iff a,full]
  apply and_congr_right
  intro _
  constructor
  · exact fun h j => ((omission a i).2 j).mp (h _ (a.adj j))
  intro h z e
  obtain ⟨j,rfl⟩ := a.onto z e
  exact ((omission a i).2 j).mpr (h _)

theorem checked (k : K4Free Q) (m : Minimal Q) (caps : AllCaps40 Q) (h : Screens true Q)
    (a : Numbering Q x L) (hx : support Q x) : Checked L := by
  have cap := caps x hx
  rw [a.size,mass_eq a,occur_eq a,occur_eq a] at cap
  have asize (i) : into Q (Q.adj x) (a.f i) = count (L.adj i) := (a.neighbours i).card
  have part := h.partials x
  have full := h.allEight x
  rw [a.size,full_eq a,room_eq a] at part
  rw [a.size,full_eq a,room_eq a,shortage_eq a] at full
  refine ⟨a.shape k m hx,?_,cap,?_,?_,?_,?_,part,fun e f =>
    ⟨(full e f).1,(full e f).2 rfl⟩⟩
  · intro i
    have := (caps _ ⟨x,Q.symm (a.adj i)⟩).range.2
    rw [a.label] at this
    omega
  · intro i b
    have := ((h.labels _ hx).forced _ (a.adj i) (by rw [asize];exact b)).2
    rw [a.label] at this
    omega
  · intro i b
    have := ((h.labels _ hx).forcedFat _ (a.adj i) (by rw [asize];exact b)).2
    rw [a.label] at this
    omega
  · intro e i z
    rw [← (a.neighbours i).card]
    exact twoLight k m _ _ (a.adj i) (a.size.trans e) (by rw [a.label,z])
  · intro i st
    rw [← cost_eq (omission a i)]
    exact h.loss _ _ ((starts_iff a _).mpr st)

end Erdos151.Order67.Master.Joint
