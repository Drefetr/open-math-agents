import order67_lean.r13survival.Numbering

/-! Transport omission costs and both preliminary tests to the local link.
The counts below depend only on the adjacency matrix and excess vector. -/

namespace Erdos151.Order67.R13
open Reduction Exterior41

variable {n : Nat} {Q : Host} {x : V} {L : Link n}

/-- Number of internal edges, counting both orientations before halving. -/
noncomputable def Link.cost (L : Link n) (s : Fin n → Prop) : Int :=
  ((positions s).map fun i => (count (fun j => s j ∧ L.adj i j) : Int)).sum / 2

noncomputable def Link.loss (L : Link n) (s : Fin n → Prop) : Int :=
  (n : Int) - L.cost s + ((positions s).map fun i => 7 + (L.w i : Int)).sum

/-- At a given start the mask u need only witness both tests for that start.
In Gen.cpp this is the same u in the cut and room arrays. -/
def Link.Pre (L : Link n) (i : Fin n) : Prop :=
  let q : Int := count (fun j => 0 < L.w j)
  ∃ u : Fin n → Prop, ¬ u i ∧ (∀ j, u j → 0 < L.w j) ∧
    L.cost (fun _ => True) - L.cost (fun j => ¬ u j) - L.cost u ≤ linkLimit n - q ∧
    q ≤ 58 - (n : Int) - 7 * (count (fun j => ¬ u j) : Int) +
      L.cost (fun j => ¬ u j) + (count u : Int)

variable {a : Numbering Q x L} {P : Set67} {s : Fin n → Prop}

theorem Image.sum_eq (h : Image a P s) (g : V → Int) :
    total (fun y => keep (P y) (g y)) = ((positions s).map fun i => g (a.f i)).sum := by
  have same := sumInt_perm (h.perm.map g)
  rw [sumInt_sum,sumInt_sum,members_sum,List.map_map] at same
  exact same.symm

theorem Image.cost_eq (h : Image a P s) : edges (cut Q P) = L.cost s := by
  have totalEq : twice (cut Q P) = total (fun y => keep (P y) (into Q P y : Int)) := by
    rw [← sum_degree]
    apply total_congr
    intro y
    by_cases py : P y
    · simp [keep,py,inside_degree py]
    · have zero : degree (cut Q P) y = 0 := count_empty fun _ e => py e.2.1
      simp [keep,py,zero]
  have localEq (i) : into Q P (a.f i) = count (fun j => s j ∧ L.adj i j) := by
    have im : Image a (fun y => P y ∧ Q.adj (a.f i) y) (fun j => s j ∧ L.adj i j) :=
      ⟨fun y hy => h.1 y hy.1,fun j => and_congr (h.2 j) (a.edge i j)⟩
    exact im.card
  rw [twice_edges,h.sum_eq] at totalEq
  simp only [localEq] at totalEq
  unfold Link.cost
  omega

theorem Image.loss_eq (h : Image a P s) : loss Q x P = L.loss s := by
  have labels (i) : (degree Q (a.f i) : Int) - 1 = 7 + (L.w i : Int) := by
    rw [a.label]
    omega
  rw [loss,h.sum_eq,a.size,twice_edges,h.cost_eq]
  simp only [labels,Link.loss]
  omega

theorem Numbering.pre {i : Fin n} {S : Set67} (a : Numbering Q x L) (no : ¬ S (a.f i))
    (h : Preliminary Q x S) : L.Pre i := by
  let u := fun j => S (a.f j)
  have kept : Image a (keptAt Q x S) u :=
    ⟨fun _ hy => hy.1,fun j => and_iff_right (a.adj j)⟩
  have lost : Image a (lostAt Q x S) (fun j => ¬ u j) :=
    ⟨fun _ hy => hy.1,fun j => and_iff_right (a.adj j)⟩
  have heavy : Image a (heavyAt Q x) (fun j => 0 < L.w j) := by
    refine ⟨fun _ hy => hy.1,?_⟩
    intro j
    rw [heavyAt,and_iff_right (a.adj j),a.label]
    omega
  have cross := h.crossing
  rw [crossing_edges,a.all.cost_eq,lost.cost_eq,kept.cost_eq,a.size,heavy.card] at cross
  have room := h.room
  rw [heavy.card,a.size,lost.card,lost.cost_eq,kept.card] at room
  exact ⟨u,no,fun j uj => (heavy.2 j).mp (h.heavy _ ((kept.2 j).mpr uj)),cross,room⟩

end Erdos151.Order67.R13
