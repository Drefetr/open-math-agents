import Decision
import Signing

namespace Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Direct
open Erdos151.RamseyRelative.Repair (hits_iff)

/-- For a fixed internal layout the domain of row i excludes the rows
    of its neighbours. This theorem keeps even an empty projection. -/
def domain {α : Type} (L : Port → Port → Prop) (R : Port → α → Prop)
    (i : Port) (x : α) : Prop := ∀ j, L i j → ¬ R j x

theorem empty_projection_blocks {α : Type} {d : Enumeration α} {K : α → α → Prop}
    {C : Nat} {L : Port → Port → Prop} {R : Port → α → Prop} {i : Port} {I : α → Prop}
    (ind : Independent K I) (sz : d.card I = C) (empty : Apart I (domain L R i)) :
    ¬ Good (d.sum ports) C (graph K L R) := by
  intro ok
  obtain ⟨_,_,_,_,_,sep,t⟩ := triple_works_iff.mp ok
  obtain ⟨x, ix, rx⟩ := t.single i I (fun _ _ => trivial) ind sz
  exact empty x ix (fun j e => sep i j e x rx)

namespace Controls
open Port

def labels (n : Nat) : Enumeration (Fin n) where
  labels := List.finRange n
  nodup := List.nodup_finRange n
  covers := List.mem_finRange

/-- Two disjoint two-leaf stars. The switch adds the centre edge 45. -/
def stars (e : Bool) (x y : Fin 6) : Bool :=
  decide ((x.val < 2 ∧ y.val = 4) ∨ (y.val < 2 ∧ x.val = 4) ∨
    (2 ≤ x.val ∧ x.val < 4 ∧ y.val = 5) ∨ (2 ≤ y.val ∧ y.val < 4 ∧ x.val = 5) ∨
    (e = true ∧ ((x.val = 4 ∧ y.val = 5) ∨ (x.val = 5 ∧ y.val = 4))))

abbrev leaves (x : Fin 6) : Prop := x.val < 4
abbrev centres (x : Fin 6) : Prop := 4 ≤ x.val
abbrev rows6 (_ : Port) := leaves
abbrev noLinks (_ _ : Port) : Prop := False

theorem leaves_size : (labels 6).card leaves = 4 := by
  have h := filter_card (labels 6) (fun x => decide (leaves x))
  simp only [decide_eq_true_eq] at h
  rw [← h]; decide

theorem centres_size : (labels 6).card centres = 2 := by
  have h := filter_card (labels 6) (fun x => decide (centres x))
  simp only [decide_eq_true_eq] at h
  rw [← h]; decide

theorem leaves_free (e : Bool) : Independent (rel (stars e)) leaves := by
  intro x y hx hy h
  simp only [rel, stars, decide_eq_true_eq] at h
  unfold leaves at hx hy
  omega

theorem centres_maximal :
    Independent (rel (stars false)) centres ∧
    ∀ I, Independent (rel (stars false)) I → Inside centres I → Inside I centres := by
  constructor
  · intro x y hx hy h
    simp [rel, stars] at h
    unfold centres at hx hy
    omega
  · intro I ind sub x hx
    have l := ind x 4 hx (sub 4 (by decide))
    have r := ind x 5 hx (sub 5 (by decide))
    have a : ¬ x.val < 2 := fun h => l (decide_eq_true (.inl ⟨h, rfl⟩))
    have b : ¬ (2 ≤ x.val ∧ x.val < 4) :=
      fun h => r (decide_eq_true (.inr (.inr (.inl ⟨h.1, h.2, rfl⟩))))
    unfold centres
    omega

theorem edit_cost : distance (labels 6) (rel (stars true)) (rel (stars false)) = 1 := by
  rw [← changes_length]
  decide

theorem before : Good ((labels 6).sum ports) 4 (graph (rel (stars true)) noLinks rows6) := by
  have h := (checkGraph_iff ((labels 6).sum ports) 4 (joinBits (stars true)
    (fun _ _ => false) (fun _ x => decide (leaves x)))).mp (by decide +kernel)
  change Good _ _ (rel (joinBits _ _ _)) at h
  rw [joinBits_rel] at h
  unfold rel at h
  simp only [Bool.false_eq_true, decide_eq_true_eq] at h
  exact h

/-- Every rank above two is paid after erasure. All pairs overlap.
    The omitted rank two really is needed for existential completion. -/
theorem after :
    Good (labels 6) 4 (rel (stars false)) ∧
    (∀ i, Independent (rel (stars false)) (rows6 i)) ∧
    (∀ i, Hits (rel (stars false)) (labels 6).card 4 allV (rows6 i)) ∧
    (∀ i j, Near (labels 6) (rel (stars false)) 4 rows6 i j) ∧
    ¬ ∃ L, Good ((labels 6).sum ports) 4 (graph (rel (stars false)) L rows6) := by
  have miss (I : Fin 6 → Prop) (h : Apart I leaves) : (labels 6).card I ≤ 2 := by
    rw [← centres_size]
    exact (labels 6).mono _ _ (fun x hx => Nat.le_of_not_gt (h x hx))
  refine ⟨(checkGraph_iff _ _ (stars false)).mp (by decide +kernel),
    fun _ => leaves_free _, fun _ => hits_iff.mpr ?_, fun i j => hits_iff.mpr ?_, ?_⟩
  · intro I _ _ h
    exact Nat.lt_of_le_of_lt (miss I h) (by decide)
  · intro I _ _ h
    exact Nat.lt_of_le_of_lt (miss I (fun x hx r => h x hx (.inl r))) (by decide)
  · intro existsL
    rcases (exists_internal_iff.mp existsL).finish with ⟨i,j,_,apart⟩ | low
    · exact apart 0 (by change leaves 0; decide) (by change leaves 0; decide)
    · obtain ⟨x, hx, i, leaf⟩ := low centres (fun _ _ => trivial) centres_maximal.1 centres_size
      exact Nat.not_lt_of_le hx leaf

theorem successful_pair :
    Good ((labels 6).sum pairSites) 4
      (graph (rel (stars false)) (fun _ _ => False) (fun _ => leaves)) := by
  have old := after.1
  refine ⟨graph_host old.1 ⟨fun _ _ e => e, fun _ e => e⟩,
    triangle_iff.mpr ⟨old.2.1, fun _ _ _ _ _ _ e => e.elim,
      fun _ => leaves_free _, fun _ _ e => e.elim⟩, cap_iff.mpr ?_⟩
  intro S I _ ind away
  by_cases occ : ∃ i, S i
  · obtain ⟨i, hi⟩ := occ
    have sub : Inside I centres := fun x hx => Nat.le_of_not_gt (away i hi x hx)
    have p := (labels 6).mono _ _ sub
    have q := pairSites.mono S allV (fun _ _ => trivial)
    have all2 : pairSites.card allV = 2 := by simp [Enumeration.card, pairSites, allV]
    have n := centres_size
    omega
  · have empty : pairSites.card S = 0 := by
      have h : ∀ i, ¬ S i := fun i hi => occ ⟨i, hi⟩
      simp [pairSites, Enumeration.card, h]
    rw [empty, Nat.add_zero]
    exact old.2.2 _ (fun _ _ => trivial) ind

def third (T : Fin 6 → Prop) : Port → Fin 6 → Prop
  | a | b => leaves
  | c => T

/-- For the passing nonadjacent pair above, attach the third site only
    to the first site. The allowed domain contains 4, but the top of
    leaves has empty projection. No choice of T works in this layout. -/
theorem projected (T : Fin 6 → Prop) :
    domain (just c a) (third T) c 4 ∧ Apart leaves (domain (just c a) (third T) c) ∧
    ¬ Good ((labels 6).sum ports) 4 (graph (rel (stars false)) (just c a) (third T)) := by
  have gap : Apart leaves (domain (just c a) (third T) c) :=
    fun _ hx mem => mem a (.inl ⟨rfl, rfl⟩) hx
  refine ⟨?_, gap, empty_projection_blocks (leaves_free _) leaves_size gap⟩
  rintro _ (⟨_,rfl⟩ | ⟨bad,_⟩)
  · change ¬ leaves 4
    decide
  · contradiction

def fan (v x y : Port) : Bool := decide (x ≠ y ∧ (x = v ∨ y = v))

/-- Delete ac and insert bc. Adding bc first would create abc. -/
theorem mixed :
    Good ports 4 (rel (fan a)) ∧ distance ports (rel (fan a)) (rel (fan b)) = 2 ∧
    ¬ TriangleFreeOn (fun x y => rel (fan a) x y ∨ rel (fan b) x y) allV ∧
    Good (ports.sum ports) 4
      (graph (rel (fan b)) (rel (fan a)) (fun _ _ => False)) := by
  refine ⟨(checkGraph_iff _ _ _).mp (by decide +kernel), ?_, ?_, ?_⟩
  · rw [← changes_length]
    decide
  · exact fun tf => tf a b c trivial trivial trivial (.inl rfl) (.inr rfl) (.inl rfl)
  · have h := (checkGraph_iff (ports.sum ports) 4
      (joinBits (fan b) (fan a) (fun _ _ => false))).mp (by decide +kernel)
    change Good _ _ (rel (joinBits _ _ _)) at h
    rw [joinBits_rel] at h
    unfold rel at h
    simp only [Bool.false_eq_true] at h
    exact h

/-- Three empty rows on three independent old labels miss the very
    same near. All three forced pairs are individually legal. -/
theorem forced_triangle :
    (∀ i j, i ≠ j → LegalPair (α := Port) (fun _ _ => False) i j) ∧
    ¬ ∃ L, Good (ports.sum ports) 4 (graph noLinks L (fun _ _ => False)) := by
  refine ⟨fun _ _ ne => ⟨ne, fun _ h => h.elim⟩, ?_⟩
  have edge (i j : Port) (ne : i ≠ j) :
      Forced ports noLinks 4 (fun _ _ => False) i j := by
    exact (forced_iff i j).mpr ⟨ne, allV, fun _ _ _ _ e => e,
      by simp [ports, Enumeration.card, allV], fun _ _ e => e, fun _ _ e => e⟩
  intro ok
  exact (exists_internal_iff.mp ok).tf a b c trivial trivial trivial
    (edge a b (by decide)) (edge b c (by decide)) (edge c a (by decide))

def edgeBits (x y : Bool) := x ^^ y

theorem edge_simple : Host (rel edgeBits) := by
  constructor
  · intro x y; cases x <;> cases y <;> decide
  · intro x; cases x <;> decide

theorem search_yes : Gain pairSites (rel edgeBits) 4 2 := by
  apply (search_iff pairSites edge_simple _ _).mp
  decide +kernel

/- A small exhaustive negative regression outside the intended cap range.
    Both old graphs, all 64 cross tables and all 8 layouts are covered. -/
set_option maxHeartbeats 2000000 in
theorem search_no : ¬ Gain pairSites (rel edgeBits) 1 2 := by
  apply (search_false_iff pairSites edge_simple _ _).mp
  decide +kernel

end Controls
end Erdos151.RamseyRelative.Triple
