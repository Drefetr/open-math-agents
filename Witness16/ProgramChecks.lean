import Witness16.ProgramsData

/-! Independent word elimination on each of the 34 remaining links. -/
namespace Erdos151.Witness16

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
set_option Elab.async false

private theorem ok3 : entry3.valid = true := by decide +kernel
private theorem ok4 : entry4.valid = true := by decide +kernel
private theorem ok6 : entry6.valid = true := by decide +kernel
private theorem ok7 : entry7.valid = true := by decide +kernel
private theorem ok19 : entry19.valid = true := by decide +kernel
private theorem ok20 : entry20.valid = true := by decide +kernel
private theorem ok21 : entry21.valid = true := by decide +kernel
private theorem ok22 : entry22.valid = true := by decide +kernel
private theorem ok27 : entry27.valid = true := by decide +kernel
private theorem ok29 : entry29.valid = true := by decide +kernel
private theorem ok31 : entry31.valid = true := by decide +kernel
private theorem ok33 : entry33.valid = true := by decide +kernel
private theorem ok34 : entry34.valid = true := by decide +kernel
private theorem ok35 : entry35.valid = true := by decide +kernel
private theorem ok36 : entry36.valid = true := by decide +kernel
private theorem ok38 : entry38.valid = true := by decide +kernel
private theorem ok40 : entry40.valid = true := by decide +kernel
private theorem ok41 : entry41.valid = true := by decide +kernel
private theorem ok42 : entry42.valid = true := by decide +kernel
private theorem ok43 : entry43.valid = true := by decide +kernel
private theorem ok46 : entry46.valid = true := by decide +kernel
private theorem ok48 : entry48.valid = true := by decide +kernel
private theorem ok49 : entry49.valid = true := by decide +kernel
private theorem ok50 : entry50.valid = true := by decide +kernel
private theorem ok52 : entry52.valid = true := by decide +kernel
private theorem ok55 : entry55.valid = true := by decide +kernel
private theorem ok56 : entry56.valid = true := by decide +kernel
private theorem ok57 : entry57.valid = true := by decide +kernel
private theorem ok59 : entry59.valid = true := by decide +kernel
private theorem ok60 : entry60.valid = true := by decide +kernel
private theorem ok62 : entry62.valid = true := by decide +kernel
private theorem ok65 : entry65.valid = true := by decide +kernel
private theorem ok66 : entry66.valid = true := by decide +kernel
private theorem ok67 : entry67.valid = true := by decide +kernel

theorem programs_checked : programs.all Program.valid = true := by
  simp only [programs,List.all_cons,List.all_nil,Bool.true_and,
    ok3,ok4,ok6,ok7,ok19,ok20,ok21,ok22,ok27,
    ok29,ok31,ok33,ok34,ok35,ok36,ok38,ok40,ok41,
    ok42,ok43,ok46,ok48,ok49,ok50,ok52,ok55,ok56,
    ok57,ok59,ok60,ok62,ok65,ok66,ok67]

end Erdos151.Witness16
