import Order67Generalisation12CompactCheck

/-! Complete arithmetic coverage of the three main G12 stages, with actual high counts. -/
namespace Erdos151.Order67.G12
set_option maxRecDepth 180000
set_option maxHeartbeats 0

theorem first_stage_rows : scan firstStage (-5536) (-13980)=true := by decide
theorem fourteen_stage_rows : scan fourteenStage (-8848) (-24672)=true := by decide
theorem fifteen_stage_rows : scan fifteenStage (-9648) (-23072)=true := by decide

theorem first_stage_highs : highScan firstStage (-5536) (-13980) (-38820)=true := by decide
theorem fourteen_stage_highs : highScan fourteenStage (-8848) (-24672) (-13552)=true := by decide
theorem fifteen_stage_highs : highScan fifteenStage (-9648) (-23072) (-7776)=true := by decide

theorem first_stage_low_maximum : ∃ d b k t, b<6 ∧ scoresAt firstStage d b k t=some (-5536) :=
  ⟨12,5,3,2,by decide,by decide⟩

theorem first_stage_high_maximum : ∃ d b k t, 6≤b ∧ scoresAt firstStage d b k t=some (-13980) :=
  ⟨12,12,0,5,by decide,by decide⟩
theorem fourteen_stage_low_maximum : ∃ d b k t, b<6 ∧ scoresAt fourteenStage d b k t=some (-8848) :=
  ⟨13,5,3,2,by decide,by decide⟩
theorem fourteen_stage_high_maximum : ∃ d b k t, 6≤b ∧ scoresAt fourteenStage d b k t=some (-24672) :=
  ⟨12,12,0,4,by decide,by decide⟩
theorem fifteen_stage_low_maximum : ∃ d b k t, b<6 ∧ scoresAt fifteenStage d b k t=some (-9648) :=
  ⟨13,5,3,3,by decide,by decide⟩
theorem fifteen_stage_high_maximum : ∃ d b k t, 6≤b ∧ scoresAt fifteenStage d b k t=some (-23072) :=
  ⟨12,12,0,5,by decide,by decide⟩

theorem fifteen_without_pure_eleven :
    let A := {fifteenStage with cut11:=false}
    scoresAt A 11 11 0 3 = some (-19528) ∧ globalScore A (-9648) (-19528) 15=45384 := by decide
theorem fifteen_without_pure_twelve :
    let A := {fifteenStage with cut12:=false}
    scoresAt A 12 12 0 4 = some (-15272) ∧ globalScore A (-9648) (-15272) 15=109224 := by decide

#print axioms first_stage_rows
#print axioms fourteen_stage_rows
#print axioms fifteen_stage_rows
#print axioms first_stage_highs
#print axioms fourteen_stage_highs
#print axioms fifteen_stage_highs
#print axioms first_stage_low_maximum
#print axioms first_stage_high_maximum
#print axioms fourteen_stage_low_maximum
#print axioms fourteen_stage_high_maximum
#print axioms fifteen_stage_low_maximum
#print axioms fifteen_stage_high_maximum
#print axioms fifteen_without_pure_eleven
#print axioms fifteen_without_pure_twelve
end Erdos151.Order67.G12
