import order67_lean.failure65.Batch00
import order67_lean.failure65.Batch01
import order67_lean.failure65.Batch02
import order67_lean.failure65.Batch03
import order67_lean.failure65.Batch04
import order67_lean.failure65.Batch05
import order67_lean.failure65.Batch06
import order67_lean.failure65.Batch07
import order67_lean.failure65.Batch08
import order67_lean.failure65.Batch09
import order67_lean.failure65.Batch10
import order67_lean.failure65.Batch11
import order67_lean.failure65.Batch12
import order67_lean.failure65.Batch13
import order67_lean.failure65.Batch14
import order67_lean.failure65.Batch15
import order67_lean.failure65.Batch16
import order67_lean.failure65.Batch17
import order67_lean.failure65.Batch18
import order67_lean.failure65.Batch19

namespace Erdos151.Order67.Failure
set_option maxRecDepth 65536

private theorem append {a b : List Nat} (u : a.all checkCode = true)
    (v : b.all checkCode = true) : (a ++ b).all checkCode = true := by
  simp only [List.all_append,u,v,Bool.and_self]

theorem verified : exceptions.all checkCode = true :=
  append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append ok0 ok1) ok2) ok3) ok4) ok5) ok6) ok7) ok8) ok9) ok10) ok11) ok12) ok13) ok14) ok15) ok16) ok17) ok18) ok19) ok20) ok21) ok22) ok23) ok24) ok25) ok26) ok27) ok28) ok29) ok30) ok31) ok32) ok33) ok34) ok35) ok36) ok37) ok38) ok39) ok40) ok41) ok42) ok43) ok44) ok45) ok46) ok47) ok48) ok49) ok50) ok51) ok52) ok53) ok54) ok55) ok56) ok57) ok58) ok59) ok60) ok61) ok62) ok63) ok64) ok65) ok66) ok67) ok68) ok69) ok70) ok71) ok72) ok73) ok74) ok75) ok76) ok77) ok78) ok79) ok80) ok81) ok82) ok83) ok84) ok85) ok86) ok87) ok88) ok89) ok90) ok91) ok92) ok93) ok94) ok95) ok96) ok97) ok98

end Erdos151.Order67.Failure
