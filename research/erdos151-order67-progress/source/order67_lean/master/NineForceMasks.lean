import order67_lean.lowerdensity.SmallData

/-! For every nine-vertex link in the checked catalogue we record four
deletions and a two-colouring after each deletion. The check counts
vertices incident with an uncut edge. Two such vertices allow at most
one uncut edge. -/
namespace Erdos151.Order67.Master.NineForce
open LowerDensity LowerDensity.Small

private def cuts : List (List Nat × List (Nat × Nat)) := [
  (link7.rows, [(0, 30), (1, 69), (2, 67), (6, 7)]),
  (link8.rows, [(0, 30), (1, 69), (2, 65), (6, 5)]),
  (link9.rows, [(0, 30), (1, 65), (2, 65), (6, 3)]),
  (link10.rows, [(0, 62), (1, 184), (2, 184), (6, 184)]),
  (link11.rows, [(0, 62), (1, 184), (2, 184), (6, 176)]),
  (link12.rows, [(0, 62), (1, 184), (2, 184), (5, 31)]),
  (link13.rows, [(0, 62), (1, 184), (2, 184), (3, 224)]),
  (link14.rows, [(0, 62), (1, 184), (2, 184), (5, 31)]),
  (link15.rows, [(0, 62), (1, 184), (2, 184), (3, 240)]),
  (link16.rows, [(0, 62), (1, 184), (2, 184), (3, 208)]),
  (link17.rows, [(0, 62), (1, 184), (2, 184), (6, 168)]),
  (link18.rows, [(0, 62), (1, 184), (2, 184), (4, 232)]),
  (link19.rows, [(0, 224), (1, 92), (2, 225), (5, 92)]),
  (link20.rows, [(0, 224), (1, 92), (2, 225), (5, 92)]),
  (link21.rows, [(0, 224), (1, 92), (2, 224), (4, 224)]),
  (link22.rows, [(0, 224), (1, 92), (2, 224), (4, 224)]),
  (link23.rows, [(0, 224), (1, 92), (2, 224), (3, 116)]),
  (link24.rows, [(0, 30), (1, 92), (2, 161), (3, 39)]),
  (link25.rows, [(0, 224), (1, 92), (2, 224), (3, 39)]),
  (link26.rows, [(0, 30), (1, 92), (2, 161), (3, 39)]),
  (link27.rows, [(0, 224), (1, 92), (2, 224), (3, 116)]),
  (link28.rows, [(0, 224), (1, 92), (2, 224), (3, 116)]),
  (link29.rows, [(0, 224), (1, 92), (2, 224), (4, 224)]),
  (link30.rows, [(0, 30), (1, 92), (2, 161), (4, 15)]),
  (link31.rows, [(0, 224), (1, 92), (2, 225), (5, 92)]),
  (link32.rows, [(0, 224), (1, 92), (2, 225), (4, 39)]),
  (link33.rows, [(0, 30), (1, 92), (2, 161), (3, 39)]),
  (link34.rows, [(0, 224), (1, 92), (2, 225), (4, 108)]),
  (link35.rows, [(0, 108), (1, 92), (2, 225), (4, 108)]),
  (link36.rows, [(0, 224), (1, 92), (2, 225), (3, 116)]),
  (link37.rows, [(0, 100), (1, 92), (2, 225), (3, 116)]),
  (link38.rows, [(0, 224), (1, 92), (2, 225), (5, 92)]),
  (link39.rows, [(0, 100), (1, 37), (2, 225), (5, 7)]),
  (link40.rows, [(0, 30), (1, 92), (2, 161), (5, 30)]),
  (link41.rows, [(0, 224), (1, 92), (2, 224), (4, 228)]),
  (link42.rows, [(0, 224), (1, 92), (2, 224), (3, 116)]),
  (link43.rows, [(0, 224), (1, 92), (2, 225), (3, 116)]),
  (link44.rows, [(0, 224), (1, 92), (2, 225), (3, 116)]),
  (link45.rows, [(0, 30), (1, 92), (2, 161), (3, 116)]),
  (link46.rows, [(0, 100), (1, 92), (2, 225), (3, 116)]),
  (link47.rows, [(0, 30), (1, 92), (2, 161), (3, 116)]),
  (link48.rows, [(0, 30), (1, 92), (2, 161), (3, 116)]),
  (link49.rows, [(0, 224), (1, 92), (2, 225), (5, 92)]),
  (link50.rows, [(0, 100), (1, 92), (2, 225), (5, 92)]),
  (link51.rows, [(0, 30), (1, 37), (2, 35), (5, 7)]),
  (link52.rows, [(0, 30), (1, 92), (2, 161), (5, 30)]),
  (link53.rows, [(0, 30), (1, 92), (2, 161), (5, 30)]),
  (link54.rows, [(0, 30), (3, 23), (4, 15), (6, 30)]),
  (link55.rows, [(0, 30), (2, 216), (3, 23), (4, 15)]),
  (link56.rows, [(0, 30), (1, 216), (2, 216), (3, 23)]),
  (link57.rows, [(0, 22), (2, 216), (3, 23), (4, 7)]),
  (link58.rows, [(0, 22), (2, 90), (3, 23), (4, 7)]),
  (link59.rows, [(0, 30), (1, 216), (2, 216), (3, 23)]),
  (link60.rows, [(0, 22), (3, 23), (4, 7), (6, 30)]),
  (link61.rows, [(0, 22), (2, 90), (3, 23), (4, 7)]),
  (link62.rows, [(0, 22), (1, 156), (2, 90), (3, 23)]),
  (link63.rows, [(0, 14), (1, 156), (2, 90), (3, 7)]),
  (link64.rows, [(0, 14), (3, 7), (4, 7), (5, 7)]),
  (link65.rows, [(0, 30), (5, 30), (6, 30), (8, 30)]),
  (link66.rows, [(0, 30), (2, 163), (3, 163), (5, 30)]),
  (link67.rows, [(0, 30), (2, 43), (3, 39), (5, 15)])]

/-- A remaining vertex incident with an uncut edge. -/
def uncut (rows : List Nat) (i : Fin rows.length) (b : Nat) (j : Fin rows.length) : Bool :=
  j != i && (List.finRange rows.length).any (fun k =>
    k != i && (rows.get j).testBit k.val && (b.testBit j.val == b.testBit k.val))

def few (rows : List Nat) (i : Fin rows.length) (b : Nat) : Bool :=
  decide (((List.finRange rows.length).filter (uncut rows i b)).length ≤ 2)

def blocks (rows : List Nat) (i : Fin rows.length) : Bool :=
  ((cuts.find? fun r => r.1 == rows).getD ([], [])).2.any fun z =>
    i.val == z.1 && few rows i z.2

theorem has_cut {rows : List Nat} {i : Fin rows.length} (h : blocks rows i = true) :
    ∃ b, ((List.finRange rows.length).filter (uncut rows i b)).length ≤ 2 := by
  obtain ⟨z,_,ok⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, few, decide_eq_true_eq] at ok
  exact ⟨z.2,ok.2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : cases89.all (fun c => c.rows.length != 9 ||
    decide (4 ≤ ((List.finRange c.rows.length).filter (blocks c.rows)).length)) = true := by
  decide +kernel

theorem four {c : Case} (hc : c ∈ cases89) (sz : c.rows.length = 9) :
    4 ≤ ((List.finRange c.rows.length).filter (blocks c.rows)).length := by
  have h := List.all_eq_true.mp checked c hc
  simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at h
  exact h.resolve_left (fun e => e sz)

end Erdos151.Order67.Master.NineForce
