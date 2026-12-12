import Order67ThirteenHighTwelvePositiveTrace

/-! Endpoint replay with up to eleven bare neighbours for any genuine marked set. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical

def positiveElevenCap (d : Nat) : Nat :=
  min (7+d) (if d < 5 then 9 else if d < 7 then 10 else 11)

def positiveElevenCaps (a : Array Nat) (marks : Nat) : Array Nat :=
  Array.ofFn (fun j : Fin 13 => if marks.testBit j then 8 else positiveElevenCap (pop13 (row a j)))

def gradeElevenReject (a c : Array Nat) (marks root : Nat) : Bool :=
  decide (row c root < 11) || anyBelow (fun i =>
    decide (row c i < max (if marks.testBit i then 8 else 6) (pop13 (row a i)))) 13

def gradeElevenTraceRejected (a : Array Nat) (marks root : Nat) (trace : List (Fin 13)) : Bool :=
  gradeElevenReject a (capsAfter (fun a c => positiveFastRootWindow a c marks) a trace (positiveElevenCaps a marks)) marks root

theorem positive_eleven_caps_enclose_original {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ x ∈ H, 6 ≤ bareDegree G x) (h : AfterIsolation.Conclusion G H)
    (hImage : univ.map e = H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    {a : Array Nat} (hRows : RowsFor (fun i => row a i) F)
    {marks : Nat} (hMarks : marks = setWord (selectedLabels e (H.filter fun z => spokes G H z = 8)))
    (trace : List (Fin 13)) :
    let c := capsAfter (fun a c => positiveFastRootWindow a c marks) a trace (positiveElevenCaps a marks)
    ∀ i : Fin 13, max (if marks.testBit i then 8 else 6) (pop13 (row a i)) ≤ bareDegree G (e i) ∧
      bareDegree G (e i) ≤ row c i := by
  let M := selectedLabels e (H.filter fun z => spokes G H z = 8)
  let grade (i : Fin 13) := bareDegree G (e i)
  let c := capsAfter (fun a c => positiveFastRootWindow a c marks) a trace (positiveElevenCaps a marks)
  have hMem (i : Fin 13) : e i ∈ H := by rw [← hImage]; exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hd (i : Fin 13) : pop13 (row a i) = bareContacts G H (e i) :=
    ((pop13_correct _).trans (bitCount_degree hRows i)).trans
      (projected_contacts (J := H) hImage hAdj i).2
  have hBit (i : Fin 13) : marks.testBit i.val = true ↔ spokes G H (e i) = 8 := by
    rw [hMarks,setWord_test]
    simp [selectedLabels,hMem i]
  have hInit (i : Fin 13) : grade i ≤ row (positiveElevenCaps a marks) i := by
    rw [positiveElevenCaps,row_ofFn,hd]
    change bareDegree G (e i) ≤ _
    split
    next hh => exact (AfterIsolation.marked_grade h (e i) (hMem i) ((hBit i).mp hh)).le
    next hh =>
      have hNot := mt (hBit i).mpr hh
      have hCut := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) (e i)
      have hG := (h.2 (e i) (hMem i)).2
      have hT := (h.2 (e i) (hMem i)).1
      have h8 := ctx.spokesCap (e i) (hMem i)
      unfold positiveElevenCap
      apply le_min (by omega)
      split_ifs <;> omega
  have hAfter : ∀ i, grade i ≤ row c i := positive_caps_after_sound (M := M) hRows
    (fun ca x b hp => positive_fast_of_word marks x b (hMarks.symm ▸ hp))
    (fun ca hc => positive_bare_window_of_original ctx hH ha
      (fun x hx => (by decide : 5 ≤ 6).trans (hHigh x hx)) hImage hAdj hc) trace _ hInit
  have hFloor (i : Fin 13) : max (if marks.testBit i then 8 else 6) (pop13 (row a i)) ≤ grade i := by
    rw [hd]
    apply max_le
    · split
      next hh => exact (AfterIsolation.marked_grade h (e i) (hMem i) ((hBit i).mp hh)).ge
      next => exact hHigh _ (hMem i)
    · have hCut := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) (e i)
      change _ ≤ bareDegree G (e i)
      omega
  exact fun i => ⟨hFloor i,hAfter i⟩

def positiveFloorTraceRejected (a : Array Nat) (marks : Nat) (trace : List (Fin 13)) : Bool :=
  let c := capsAfter (fun a c => positiveFastRootWindow a c marks) a trace (positiveElevenCaps a marks)
  anyBelow (fun i => decide (row c i < max (if marks.testBit i then 8 else 6) (pop13 (row a i)))) 13

theorem positive_floor_trace_sound {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ x ∈ H, 6 ≤ bareDegree G x) (h : AfterIsolation.Conclusion G H)
    (hImage : univ.map e = H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    {a : Array Nat} (hRows : RowsFor (fun i => row a i) F)
    {marks : Nat} (hMarks : marks = setWord (selectedLabels e (H.filter fun z => spokes G H z = 8)))
    (trace : List (Fin 13)) : positiveFloorTraceRejected a marks trace = false := by
  have hh := positive_eleven_caps_enclose_original ctx hH ha hHigh h hImage hAdj hRows hMarks trace
  apply anyBelow_eq_false
  intro j hj
  have hb := hh ⟨j,hj⟩
  exact decide_eq_false (Nat.not_lt.mpr (hb.1.trans hb.2))

theorem grade_eleven_trace_sound {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ x ∈ H, 6 ≤ bareDegree G x) (h : AfterIsolation.Conclusion G H)
    (hImage : univ.map e = H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    {a : Array Nat} (hRows : RowsFor (fun i => row a i) F)
    {root : Fin 13} (hEleven : bareDegree G (e root) = 11)
    {marks : Nat} (hMarks : marks = setWord (selectedLabels e (H.filter fun z => spokes G H z = 8)))
    (trace : List (Fin 13)) : gradeElevenTraceRejected a marks root trace = false := by
  let c := capsAfter (fun a c => positiveFastRootWindow a c marks) a trace (positiveElevenCaps a marks)
  have hh := positive_eleven_caps_enclose_original ctx hH ha hHigh h hImage hAdj hRows hMarks trace root
  have hC : 11 ≤ row c root := hEleven ▸ hh.2
  have hf := positive_floor_trace_sound ctx hH ha hHigh h hImage hAdj hRows hMarks trace
  change (decide (row c root < 11) || positiveFloorTraceRejected a marks trace) = false
  simp only [hf,decide_eq_false (Nat.not_lt.mpr hC),Bool.false_or]

#print axioms positive_eleven_caps_enclose_original
#print axioms positive_floor_trace_sound
#print axioms grade_eleven_trace_sound
end Erdos151.Order67.RankTwelveSupport
