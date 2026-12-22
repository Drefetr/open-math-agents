import Order67G11SurgeLevel1

/-! The middle band of initial excess, 16 through 51.
Regenerate with python Order67G11SurgeRender.py --write. -/
namespace Erdos151.Order67.G11Core.Surge
open Tide
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def startl : Start := ⟨21,42,16,51,16,113,4,42⟩

private def startll : Start := ⟨21,42,16,33,16,113,4,42⟩

private def startlll : Start := ⟨21,42,16,33,16,64,4,33⟩

private def startllll : Start := ⟨21,42,16,24,16,64,4,33⟩

private def startlllll : Start := ⟨21,31,16,24,16,64,4,24⟩

private def startllllll : Start := ⟨21,31,16,24,16,40,4,24⟩

private def trialllllll : Guide :=
  (.cut 0 21
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,0⟩]))
 (.cut 3 14
 (.cut 1 20
 (.cut 0 26
 (.cut 2 28
 (.cut 3 5
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,0⟩]))
 (.cut 3 10
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,0⟩]))
 (.cut 2 21
 (.pay (.pop 23
 (.excess 14
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,0⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,26,0⟩]))
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,0⟩])))
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,20,0⟩])))))
 (.pay (.pop 22
 (.excess 10
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,0⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,18,0⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,18,0⟩]))))
 (.cut 3 11
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,0⟩]))
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,0⟩]))))
 (.cut 0 30
 (.pay (.excess 14
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,0⟩])
 (.pop 25
 (.excess 16
 (.choose ⟨0,1,3,25,25⟩ [⟨1,1,20,0⟩])
 (.excess 20
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,20,0⟩])
 (.pop 22
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,20,0⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,20,0⟩]))))
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,20,0⟩]))))
 (.cut 2 36
 (.pay (.excess 20
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,0⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,2305843009215791105⟩])))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,24,3458764513820540928⟩])))))
 (.cut 2 21
 (.pay (.excess 14
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,0⟩])
 (.pop 23
 (.excess 18
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,24,0⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,26,0⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,24,0⟩]))))
 (.cut 1 17
 (.pay (.excess 14
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,0⟩])
 (.choose ⟨0,1,3,25,25⟩ [⟨1,1,20,0⟩])))
 (.cut 0 26
 (.cut 3 15
 (.pay (.excess 14
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,0⟩])
 (.excess 20
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,18,0⟩])
 (.pop 22
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,20,0⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,18,0⟩])))))
 (.cut 1 21
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,0⟩]))
 (.cut 3 20
 (.pay (.pop 22
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])))
 (.cut 1 23
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,3145731⟩]))
 (.cut 2 34
 (.pay (.excess 22
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,3145732⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,32,3145732⟩,⟨0,0,36,5242885⟩])))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,7340038⟩])))))))
 (.cut 1 23
 (.pay (.excess 20
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.pop 30
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,1⟩,⟨0,0,36,3458764513820540931⟩]))))
 (.cut 3 23
 (.pay (.excess 22
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,3458764513823686659⟩])
 (.pop 30
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,34,9223372036862115841⟩]))))
 (.pay (.excess 22
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,4611686018431582212⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,32,9223372036857921540⟩,⟨0,0,36,9223372036864212998⟩]))))))))))

private theorem proofllllll : Covers startllllll :=
  Surge.covers (g := trialllllll) Level1.valid (by decide +kernel)

private def startlllllr : Start := ⟨21,31,16,24,41,64,4,24⟩

private def triallllllr : Guide :=
  (.cut 1 21
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,0⟩]))
 (.cut 3 20
 (.pay (.excess 20
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.excess 22
 (.choose ⟨0,3,2,34,32⟩ [⟨3,4,26,4⟩,⟨0,2,28,9223372036862115847⟩,⟨0,0,32,11529215046078955530⟩])
 (.pop 22
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.pop 30
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨0,3,2,31,29⟩ [⟨0,0,30,11529215046078955531⟩]))))))
 (.pay (.choose ⟨0,4,1,37,37⟩ [⟨1,3,26,8070450532255268871⟩,⟨0,0,28,6917529027647373318⟩]))))

private theorem prooflllllr : Covers startlllllr :=
  Surge.covers (g := triallllllr) Level1.valid (by decide +kernel)

private theorem prooflllll : Covers startlllll :=
  Surge.join 2 40 proofllllll prooflllllr (by decide +kernel)

private def startllllr : Start := ⟨32,42,16,24,16,64,4,24⟩

private def startllllrl : Start := ⟨32,42,16,24,16,64,4,4⟩

private def trialllllrl : Guide :=
  .empty

private theorem proofllllrl : Covers startllllrl :=
  Surge.covers (g := trialllllrl) Level1.valid (by decide +kernel)

private def startllllrr : Start := ⟨32,42,16,24,16,64,5,24⟩

private def startllllrrl : Start := ⟨32,42,16,24,16,40,5,24⟩

private def startllllrrll : Start := ⟨32,42,16,24,16,40,5,14⟩

private def startllllrrlll : Start := ⟨32,42,16,20,16,40,5,14⟩

private def startllllrrllll : Start := ⟨32,37,16,20,16,40,5,14⟩

private def trialllllrrllll : Guide :=
  (.cut 2 17
 (.pay (.excess 14
 (.choose ⟨0,1,0,26,25⟩ [⟨0,0,36,0⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨1,1,26,0⟩])))
 (.cut 2 29
 (.cut 1 17
 (.pay (.excess 14
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,0⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨1,1,22,0⟩])))
 (.cut 3 9
 (.cut 0 34
 (.cut 2 23
 (.cut 0 32
 (.pay (.excess 16
 (.choose ⟨0,2,5,25,25⟩ [⟨1,1,22,0⟩])
 (.excess 18
 (.choose ⟨0,1,2,25,24⟩ [⟨2,2,24,0⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨3,3,24,0⟩]))))
 (.cut 1 19
 (.cut 3 8
 (.pay (.excess 16
 (.choose ⟨0,1,4,25,23⟩ [⟨1,1,20,0⟩])
 (.choose ⟨0,1,4,25,19⟩ [⟨3,3,22,0⟩])))
 (.cut 2 19
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,36,15211821709848588193510534938624⟩]))
 (.pay (.choose ⟨0,1,0,26,25⟩ [⟨0,0,36,2535318125417933407801852297229⟩]))))
 (.pay (.choose ⟨0,1,0,26,25⟩ [⟨0,0,36,2535318125417933407801852297229⟩]))))
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,2535303618308098032251755823119⟩])))
 (.cut 3 5
 (.pay (.choose ⟨0,1,0,26,25⟩ [⟨0,0,36,2535318125417933407801852297216⟩]))
 (.cut 2 23
 (.cut 1 19
 (.cut 3 8
 (.pay (.excess 16
 (.choose ⟨0,1,2,25,25⟩ [⟨1,1,22,0⟩])
 (.choose ⟨0,1,4,25,19⟩ [⟨3,3,22,0⟩])))
 (.cut 2 19
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,36,15211821709848588193510534938624⟩]))
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,36,2535303618308098032251755823104⟩]))))
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,36,2535303618308098032251755823104⟩])))
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,2535303618308098032251755823119⟩])))))
 (.cut 2 19
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,15211821709848588193510534938640⟩]))
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,2535303618308098032251755823119⟩])))))
 (.cut 2 38
 (.pay (.pop 33
 (.excess 16
 (.choose ⟨0,1,4,25,25⟩ [⟨1,1,20,0⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,2535303618308098032251755823119⟩,⟨0,0,36,22817714430885588070828181815313⟩]))
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,2535303618308098032251755823119⟩,⟨0,0,36,3802955427462147048377633734673⟩])))
 (.pay (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,5070610863393654908391035764755⟩])))))

private theorem proofllllrrllll : Covers startllllrrllll :=
  Surge.covers (g := trialllllrrllll) Level1.valid (by decide +kernel)

private def startllllrrlllr : Start := ⟨38,42,16,20,16,40,5,14⟩

private def trialllllrrlllr : Guide :=
  (.cut 2 28
 (.cut 1 18
 (.cut 3 6
 (.pay (.choose ⟨0,1,5,25,17⟩ [⟨3,3,22,0⟩]))
 (.cut 3 10
 (.cut 0 40
 (.cut 1 17
 (.pay (.choose ⟨0,2,5,25,25⟩ [⟨1,1,22,0⟩]))
 (.cut 3 7
 (.pay (.excess 16
 (.choose ⟨0,1,3,25,24⟩ [⟨1,1,22,0⟩])
 (.choose ⟨0,1,4,25,19⟩ [⟨3,3,22,0⟩])))
 (.cut 2 19
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,36,15211831381255145110543932588032⟩]))
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,2535303618308098032251755823104⟩])))))
 (.cut 2 22
 (.cut 1 17
 (.cut 0 41
 (.pay (.choose ⟨0,1,2,25,25⟩ [⟨1,1,22,0⟩]))
 (.cut 2 19
 (.cut 3 8
 (.cut 1 16
 (.cut 2 17
 (.cut 3 7
 (.cut 2 16
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,36,29243042527930753996701186756934893568⟩]))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,36,15950751161226193213598502683802599424⟩])))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,36,15950751161226193213598502683802599424⟩])))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,36,30572259114860267815540380346886389760⟩])))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,36,30572259114860267815540380346886389760⟩])))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,36,15950751161226193213598502683802599424⟩])))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,36,31901474434139181406150172440134680576⟩]))))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,36,31901474434141599257789401698484092928⟩])))
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,36,31901474434141599257789401698484092928⟩]))))
 (.cut 0 40
 (.cut 1 17
 (.pay (.choose ⟨0,2,5,25,25⟩ [⟨1,1,22,0⟩]))
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,2535303618308098032251755823104⟩])))
 (.cut 2 19
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,36,30572259114884446331932672930380513280⟩]))
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,31901474434141599257789401698484092928⟩]))))))
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,2658458526873450053905646372316512269⟩])))
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,3987687790310175080858469558474768384⟩])))

private theorem proofllllrrlllr : Covers startllllrrlllr :=
  Surge.covers (g := trialllllrrlllr) Level1.valid (by decide +kernel)

private theorem proofllllrrlll : Covers startllllrrlll :=
  Surge.join 0 37 proofllllrrllll proofllllrrlllr (by decide +kernel)

private def startllllrrllr : Start := ⟨32,42,21,24,16,40,5,14⟩

private def trialllllrrllr : Guide :=
  (.cut 2 23
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,31901474434141599260095244707697786897⟩]))
 (.cut 0 37
 (.cut 3 9
 (.cut 1 23
 (.pay (.excess 16
 (.choose ⟨0,1,5,25,24⟩ [⟨1,1,20,0⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,3802955427465605812891454275601⟩])))
 (.cut 0 32
 (.pay (.choose ⟨0,1,0,27,25⟩ [⟨0,0,32,21760668211827838968397849⟩]))
 (.cut 2 25
 (.pay (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,32958915605933964438914283339776⟩,⟨4,4,28,15211821709848588193510534938624⟩,⟨2,2,30,2535303618308098032251755823104⟩,⟨0,0,34,35494249447392164522913834205184⟩]))
 (.cut 2 29
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,1,32,35494249447392164522913834205184⟩,⟨0,0,36,38029553065700262555165590028288⟩]))
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,1,32,38029553065700262555165609951232⟩,⟨0,0,36,41832508493162409603543256268800⟩]))))))
 (.cut 1 23
 (.pay (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,3802955427465605812891454275601⟩]))
 (.cut 2 29
 (.pay (.excess 22
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,2535309662941807791416056741905⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨5,5,26,15211807202738752817960438464512⟩,⟨1,1,28,2535303618310403875260969517071⟩])))
 (.pay (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,2535303618308098032251755823121⟩,⟨0,0,34,7605910854931211625782941057058⟩])))))
 (.cut 1 23
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,3987687790310175080858469558474768384⟩]))
 (.cut 2 29
 (.pay (.excess 22
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,10633832839838364284114725475864018957⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨5,5,26,30572259114860267815540380346886389760⟩,⟨1,1,28,31901474434141599257789401698484092941⟩])))
 (.pay (.choose ⟨0,2,1,27,27⟩ [⟨0,0,34,46522987458382910486303637406541152290⟩]))))))

private theorem proofllllrrllr : Covers startllllrrllr :=
  Surge.covers (g := trialllllrrllr) Level1.valid (by decide +kernel)

private theorem proofllllrrll : Covers startllllrrll :=
  Surge.join 1 20 proofllllrrlll proofllllrrllr (by decide +kernel)

private def startllllrrlr : Start := ⟨32,42,16,24,16,40,15,24⟩

private def trialllllrrlr : Guide :=
  (.cut 1 20
 (.cut 0 37
 (.cut 1 17
 (.pay (.choose ⟨0,1,5,25,25⟩ [⟨1,1,20,0⟩]))
 (.cut 2 31
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,2535303618308098032251755823119⟩]))
 (.pay (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,8873562664078343112881145380883⟩]))))
 (.cut 2 19
 (.pay (.choose ⟨0,1,0,26,25⟩ [⟨0,0,36,15950751161250371729990795267296722944⟩]))
 (.cut 2 38
 (.pay (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,2658458526873450053905646372316512256⟩,⟨0,0,36,3987687790310175080858469558474768401⟩]))
 (.pay (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,10633832839877049910342393609454616610⟩])))))
 (.cut 1 23
 (.pay (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,3987687790310175084317234072295309329⟩]))
 (.cut 2 34
 (.pay (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,10633829036886563602885285499574943763⟩,⟨0,0,36,10633830304538372798439475791339192357⟩]))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,10633831572190181953641413421816610850⟩])))))

private theorem proofllllrrlr : Covers startllllrrlr :=
  Surge.covers (g := trialllllrrlr) Level1.valid (by decide +kernel)

private theorem proofllllrrl : Covers startllllrrl :=
  Surge.join 3 14 proofllllrrll proofllllrrlr (by decide +kernel)

private def startllllrrr : Start := ⟨32,42,16,24,41,64,5,24⟩

private def trialllllrrr : Guide :=
  (.cut 1 23
 (.pay (.choose ⟨0,3,1,31,31⟩ [⟨1,2,30,10633832839841991061573569363388137491⟩,⟨0,0,32,13292292634367250281057446907651031059⟩]))
 (.pay (.choose ⟨0,1,0,28,27⟩ [⟨0,0,28,7975375580620350207833799301255921698⟩])))

private theorem proofllllrrr : Covers startllllrrr :=
  Surge.covers (g := trialllllrrr) Level1.valid (by decide +kernel)

private theorem proofllllrr : Covers startllllrr :=
  Surge.join 2 40 proofllllrrl proofllllrrr (by decide +kernel)

private theorem proofllllr : Covers startllllr :=
  Surge.join 3 4 proofllllrl proofllllrr (by decide +kernel)

private theorem proofllll : Covers startllll :=
  Surge.join 0 31 prooflllll proofllllr (by decide +kernel)

private def startlllr : Start := ⟨21,42,25,33,16,64,4,33⟩

private def startlllrl : Start := ⟨21,21,25,33,25,64,5,33⟩

private def triallllrl : Guide :=
  (.pay (.choose ⟨0,4,1,37,37⟩ [⟨0,0,26,0⟩]))

private theorem prooflllrl : Covers startlllrl :=
  Surge.covers (g := triallllrl) Level1.valid (by decide +kernel)

private def startlllrr : Start := ⟨22,42,25,33,25,64,5,33⟩

private def startlllrrl : Start := ⟨22,32,25,33,25,64,5,33⟩

private def startlllrrll : Start := ⟨22,32,25,33,25,64,5,18⟩

private def startlllrrlll : Start := ⟨22,32,25,33,25,27,5,18⟩

private def triallllrrlll : Guide :=
  (.pay (.excess 22
 (.choose ⟨0,3,2,28,28⟩ [⟨0,0,32,2417853945072267565203458⟩])
 (.pop 23
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.pop 31
 (.choose ⟨1,1,0,25,25⟩ [⟨3,3,26,0⟩,⟨0,0,32,2305845208239046656⟩])
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,21760680893968787688128553⟩])))))

private theorem prooflllrrlll : Covers startlllrrlll :=
  Surge.covers (g := triallllrrlll) Level1.valid (by decide +kernel)

private def startlllrrllr : Start := ⟨22,32,25,33,28,64,5,18⟩

private def startlllrrllrl : Start := ⟨22,32,25,33,28,46,5,18⟩

private def startlllrrllrll : Start := ⟨22,32,25,33,28,46,5,5⟩

private def triallllrrllrll : Guide :=
  (.pay (.pop 30
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,24,0⟩])
 (.excess 18
 (.choose ⟨0,1,3,26,22⟩ [⟨2,2,22,0⟩,⟨0,0,36,9671406556917033397649419⟩])
 (.excess 22
 (.choose ⟨0,1,2,26,22⟩ [⟨4,4,26,0⟩,⟨0,0,36,9671411168603051825037323⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,9671411168603051829231627⟩])))))

private theorem prooflllrrllrll : Covers startlllrrllrll :=
  Surge.covers (g := triallllrrllrll) Level1.valid (by decide +kernel)

private def startlllrrllrlr : Start := ⟨22,32,25,33,28,46,6,18⟩

private def startlllrrllrlrl : Start := ⟨22,32,25,29,28,46,6,18⟩

private def startlllrrllrlrll : Start := ⟨22,27,25,29,28,46,6,18⟩

private def triallllrrllrlrll : Guide :=
  (.cut 1 25
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩]))
 (.cut 3 12
 (.cut 0 23
 (.pay (.excess 20
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,18,0⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,18,0⟩])))
 (.cut 2 37
 (.cut 1 27
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,0⟩,⟨0,0,30,3298534883328⟩])))
 (.cut 2 32
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,20,0⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,2,26,0⟩,⟨0,0,34,2199023255552⟩])))
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,0⟩,⟨1,2,30,2199023255552⟩,⟨0,0,32,3298534883328⟩])))))
 (.cut 1 27
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,4398052802602⟩]))
 (.cut 2 44
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.pop 24
 (.excess 26
 (.choose ⟨2,1,0,25,25⟩ [⟨1,3,22,0⟩,⟨0,2,28,3298534883328⟩,⟨0,0,32,8796093022208⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,0⟩,⟨2,3,26,14680064⟩,⟨0,0,30,38482911166464⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,0⟩,⟨2,3,26,14680064⟩,⟨0,0,30,4398050705408⟩]))))
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,4,22,0⟩,⟨0,0,26,4398046511104⟩])))))))
 (.cut 0 23
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩]))
 (.cut 2 29
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,0⟩,⟨0,0,30,2199023255552⟩])))
 (.cut 1 27
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,2⟩,⟨2,2,26,4194308⟩,⟨1,1,34,6291462⟩])))
 (.cut 2 33
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,0⟩,⟨0,0,26,2199037935616⟩])))
 (.cut 2 35
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.pop 24
 (.excess 26
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,0⟩,⟨0,0,24,26388281163776⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,24,26388281163776⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,24,2199025352704⟩]))))
 (.cut 2 39
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.pop 24
 (.excess 26
 (.choose ⟨0,1,3,25,23⟩ [⟨2,2,22,2097154⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,14680064⟩,⟨0,0,24,3298538029056⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,14680064⟩,⟨0,0,24,3298538029056⟩]))))
 (.cut 3 17
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.pop 25
 (.excess 26
 (.choose ⟨0,1,1,26,26⟩ [⟨3,3,26,4⟩,⟨1,1,32,6291462⟩,⟨0,0,36,47279046131755⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨2,5,20,2097152⟩,⟨1,4,22,3298538029056⟩,⟨0,0,24,4398050705408⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨2,5,20,2097152⟩,⟨1,4,22,3298538029056⟩,⟨0,0,24,4398050705408⟩]))))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,2199023255552⟩,⟨0,0,20,4398046511104⟩])))))))))))

private theorem prooflllrrllrlrll : Covers startlllrrllrlrll :=
  Surge.covers (g := triallllrrllrlrll) Level1.valid (by decide +kernel)

private def startlllrrllrlrlr : Start := ⟨28,32,25,29,28,46,6,18⟩

private def triallllrrllrlrlr : Guide :=
  (.cut 1 25
 (.pay (.excess 22
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,42312408298198039546298372⟩])
 (.pop 30
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,42312408298198039546298379⟩]))))
 (.cut 3 12
 (.cut 1 27
 (.pay (.excess 22
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,9671411168603051829231620⟩])
 (.choose ⟨0,5,4,30,30⟩ [⟨4,4,28,3626777458843887524118531⟩,⟨2,2,30,42312408298198039546298372⟩,⟨0,0,34,42312408298202437592809517⟩])))
 (.cut 2 40
 (.pay (.excess 22
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,3626780917608401347805187⟩])
 (.pop 30
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,0⟩,⟨1,2,30,2199023255552⟩,⟨0,0,32,3298534883328⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,42312408298202437592809518⟩]))))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,42312408298202437592809517⟩]))))
 (.cut 2 37
 (.pay (.excess 22
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,21760669364749343576293380⟩])
 (.pop 31
 (.excess 26
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,0⟩,⟨2,3,28,27670116110566424576⟩,⟨0,0,30,20752590381461274624⟩])
 (.pop 30
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,0⟩,⟨0,0,30,3298534883328⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,0⟩,⟨0,0,30,20752590381461274624⟩])))
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,42312408298202437600149551⟩]))))
 (.pay (.excess 24
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,2417851639229258349412354⟩,⟨2,4,24,21760664753063325144711171⟩,⟨1,1,28,9671411168603051829231620⟩,⟨0,0,36,58028443953188218817478692⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,2417853945072267565203456⟩,⟨2,4,24,21760668211827838968397824⟩,⟨0,0,26,42312408298202437592809472⟩]))))))

private theorem prooflllrrllrlrlr : Covers startlllrrllrlrlr :=
  Surge.covers (g := triallllrrllrlrlr) Level1.valid (by decide +kernel)

private theorem prooflllrrllrlrl : Covers startlllrrllrlrl :=
  Surge.join 0 27 prooflllrrllrlrll prooflllrrllrlrlr (by decide +kernel)

private def startlllrrllrlrr : Start := ⟨22,32,30,33,28,46,6,18⟩

private def triallllrrllrlrr : Guide :=
  (.cut 0 23
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩]))
 (.cut 0 28
 (.cut 2 31
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.pop 24
 (.excess 26
 (.choose ⟨2,1,0,25,25⟩ [⟨1,3,22,0⟩,⟨0,0,28,2199023255552⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,0⟩,⟨0,0,28,2199023255552⟩]))
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,0⟩,⟨0,0,28,2199023255552⟩]))))
 (.cut 3 12
 (.cut 2 37
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.excess 30
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,0⟩,⟨2,3,28,2199023255552⟩,⟨0,0,30,3298534883328⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,4,26,0⟩,⟨0,0,30,3298534883328⟩]))))
 (.cut 3 10
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,20,0⟩])
 (.excess 28
 (.choose ⟨2,1,0,25,25⟩ [⟨2,4,22,0⟩,⟨1,3,26,3298534883328⟩,⟨0,0,28,4398046511104⟩])
 (.pop 24
 (.excess 30
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,0⟩,⟨0,0,28,38482906972160⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,0⟩,⟨3,4,26,19791209299968⟩,⟨0,0,28,38482906972160⟩]))
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,0⟩,⟨3,4,26,3298534883328⟩,⟨0,0,28,4398046511104⟩])))))
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,4398052802609⟩,⟨0,0,36,4398099988530⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,5,22,2199023255552⟩,⟨0,0,24,4398046511104⟩])))))
 (.cut 2 36
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.pop 25
 (.excess 28
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,22,2199025352704⟩])
 (.pop 24
 (.excess 30
 (.choose ⟨1,1,0,25,25⟩ [⟨1,2,24,19791223980032⟩,⟨0,1,32,8796098265088⟩,⟨0,0,36,8796099313664⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,22,2199023255552⟩]))
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,22,2199023255552⟩])))
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,22,2199023255552⟩]))))
 (.cut 3 16
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.excess 26
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,4194311⟩,⟨0,0,34,4398052802603⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,5,18,2199023255552⟩,⟨0,4,20,3298534883328⟩,⟨0,0,24,4398046511104⟩]))))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,2199023255552⟩,⟨0,0,20,4398046511104⟩]))))))
 (.cut 3 7
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,9671411168607449875742772⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,29014221976594109406642176⟩,⟨4,4,28,21760668211827838965252096⟩,⟨2,2,30,42312408298202437588615168⟩,⟨0,0,34,9671467661764474141933568⟩])))
 (.cut 3 10
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,9671411168607449875742774⟩])
 (.pop 31
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,9223383032018239543⟩])
 (.excess 30
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,29014219670751100192948224⟩,⟨1,1,28,42312408298202437588615168⟩,⟨0,0,36,70117763254235827374391296⟩])
 (.choose ⟨0,1,4,25,17⟩ [⟨4,5,24,29014235811652164689854489⟩,⟨3,3,28,42312408298202437591760955⟩])))))
 (.cut 2 38
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,42312405992359428379115580⟩,⟨0,0,36,42312408298202437653626941⟩])
 (.pop 31
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,55340243216309944383⟩])
 (.excess 30
 (.choose ⟨1,1,0,25,25⟩ [⟨1,1,26,42312405992359428386455552⟩,⟨0,0,36,70117704455184116855341056⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,4,24,21760680893964389641617433⟩,⟨2,2,30,42312405992359428386455599⟩])))))
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,42312453262141117322756139⟩])
 (.pop 31
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,55340243216312041522⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨2,3,24,42312408298202437600149504⟩,⟨1,2,30,70117704455184116855341056⟩,⟨0,0,32,9671456132548328606924800⟩])))))))))

private theorem prooflllrrllrlrr : Covers startlllrrllrlrr :=
  Surge.covers (g := triallllrrllrlrr) Level1.valid (by decide +kernel)

private theorem prooflllrrllrlr : Covers startlllrrllrlr :=
  Surge.join 1 29 prooflllrrllrlrl prooflllrrllrlrr (by decide +kernel)

private theorem prooflllrrllrl : Covers startlllrrllrl :=
  Surge.join 3 5 prooflllrrllrll prooflllrrllrlr (by decide +kernel)

private def startlllrrllrr : Start := ⟨22,32,25,33,47,64,5,18⟩

private def triallllrrllrr : Guide :=
  (.cut 1 27
 (.pay (.excess 24
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,70117709066863538207719430⟩])
 (.choose ⟨0,1,4,25,23⟩ [⟨2,2,20,9671414627367565652918279⟩,⟨1,1,34,58028514281399999837241350⟩])))
 (.cut 0 23
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩]))
 (.cut 0 28
 (.cut 3 6
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,20,0⟩])
 (.excess 28
 (.choose ⟨2,1,0,25,25⟩ [⟨2,4,22,0⟩,⟨1,3,26,72567767433216⟩,⟨0,2,28,7696581394432⟩,⟨0,0,32,10995116277760⟩])
 (.choose ⟨0,1,4,26,13⟩ [⟨5,5,26,4⟩,⟨0,0,36,75866373619779⟩]))))
 (.cut 3 7
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,20,0⟩])
 (.excess 30
 (.choose ⟨0,1,2,27,22⟩ [⟨4,4,26,4194311⟩,⟨0,0,32,76965885247555⟩])
 (.choose ⟨0,1,5,26,9⟩ [⟨5,5,26,4194311⟩,⟨0,0,36,75866373619762⟩]))))
 (.cut 1 30
 (.cut 3 8
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.pop 24
 (.excess 28
 (.choose ⟨0,1,5,27,13⟩ [⟨4,4,24,4⟩,⟨0,0,32,63771680702535⟩])
 (.choose ⟨0,1,5,26,13⟩ [⟨4,4,24,4194308⟩,⟨0,0,36,52776610562120⟩]))
 (.choose ⟨0,1,4,27,16⟩ [⟨4,4,24,4194308⟩,⟨0,0,32,10995122569289⟩]))))
 (.cut 3 9
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨0,2,3,29,24⟩ [⟨4,4,24,4194311⟩,⟨3,3,30,6291462⟩,⟨0,0,32,10995122569290⟩])))
 (.cut 2 55
 (.cut 3 11
 (.pay (.excess 26
 (.choose ⟨0,1,1,27,27⟩ [⟨2,3,24,4194311⟩,⟨1,2,30,6291462⟩,⟨0,0,32,83562890002507⟩])
 (.choose ⟨0,2,3,29,23⟩ [⟨4,4,26,4194311⟩,⟨3,3,30,6291462⟩,⟨0,0,32,83562890002507⟩])))
 (.pay (.excess 26
 (.choose ⟨0,1,1,27,27⟩ [⟨3,4,24,7⟩,⟨1,2,28,6291462⟩,⟨0,0,32,4398052802603⟩])
 (.choose ⟨0,4,3,33,30⟩ [⟨3,3,28,6291462⟩,⟨0,0,32,10995122569293⟩]))))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,4398046511104⟩,⟨0,0,20,10995116277760⟩])))))
 (.cut 2 62
 (.pay (.excess 26
 (.choose ⟨0,1,2,27,27⟩ [⟨2,4,20,4194311⟩,⟨1,3,26,6291462⟩,⟨0,0,30,10995122569259⟩])
 (.pop 24
 (.excess 28
 (.choose ⟨0,5,3,35,35⟩ [⟨2,3,28,6291462⟩,⟨0,0,30,52776564424781⟩])
 (.choose ⟨0,2,1,29,29⟩ [⟨0,0,30,52776603222093⟩]))
 (.choose ⟨0,2,1,29,29⟩ [⟨0,0,30,10995161366605⟩]))))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,10995116277760⟩]))))))
 (.cut 3 10
 (.pay (.excess 28
 (.choose ⟨0,3,2,31,31⟩ [⟨2,3,26,9671414627367565652918326⟩,⟨0,0,30,70117704455184116850098254⟩])
 (.pop 31
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,55340243216328818767⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨2,3,24,9671414627375262234312704⟩,⟨1,2,30,70117704455184116855341056⟩,⟨0,1,32,70117792077300930419097600⟩,⟨0,0,36,70117755183778698139533312⟩]))))
 (.cut 0 31
 (.pay (.excess 28
 (.choose ⟨0,3,2,31,31⟩ [⟨2,3,26,9223372036864212998⟩,⟨0,0,30,55340243216297361458⟩])
 (.choose ⟨0,3,1,31,31⟩ [⟨0,0,30,55340243216297361458⟩])))
 (.cut 3 17
 (.pay (.excess 28
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,42312408298202437588615168⟩,⟨0,0,20,70117709066874533317705728⟩])
 (.excess 30
 (.choose ⟨2,1,0,25,25⟩ [⟨1,4,20,70117705608106720962281472⟩,⟨0,0,24,70117704455184116843806720⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,42312408298202437600149504⟩,⟨1,3,24,70117704455184116855341056⟩,⟨0,0,28,70117747113279787342233600⟩]))))
 (.pay (.excess 30
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,18,70117704455184116855341056⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨2,5,20,9671413474455956654915584⟩,⟨0,0,22,70117747113279787342233600⟩])))))))))

private theorem prooflllrrllrr : Covers startlllrrllrr :=
  Surge.covers (g := triallllrrllrr) Level1.valid (by decide +kernel)

private theorem prooflllrrllr : Covers startlllrrllr :=
  Surge.join 2 46 prooflllrrllrl prooflllrrllrr (by decide +kernel)

private theorem prooflllrrll : Covers startlllrrll :=
  Surge.join 2 27 prooflllrrlll prooflllrrllr (by decide +kernel)

private def startlllrrlr : Start := ⟨22,32,25,33,25,64,19,32⟩

private def startlllrrlrl : Start := ⟨22,32,25,33,25,26,19,32⟩

private def triallllrrlrl : Guide :=
  (.pay (.excess 24
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,32,9671408862760042613440516⟩,⟨0,0,36,9671410015681547221336069⟩])
 (.pop 25
 (.choose ⟨0,3,4,25,24⟩ [⟨2,2,26,2097154⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,9671408862760042613440595⟩,⟨0,0,36,9671408862763341151469652⟩]))))

private theorem prooflllrrlrl : Covers startlllrrlrl :=
  Surge.covers (g := triallllrrlrl) Level1.valid (by decide +kernel)

private def startlllrrlrr : Start := ⟨22,32,25,33,27,64,19,32⟩

private def startlllrrlrrl : Start := ⟨22,32,25,33,27,27,19,32⟩

private def triallllrrlrrl : Guide :=
  (.pay (.excess 24
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,3626777458843887524118530⟩,⟨0,0,34,9671410015681547221336069⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨2,2,26,3626779764686896739909635⟩,⟨1,1,34,9671410015681547221336069⟩])))

private theorem prooflllrrlrrl : Covers startlllrrlrrl :=
  Surge.covers (g := triallllrrlrrl) Level1.valid (by decide +kernel)

private def startlllrrlrrr : Start := ⟨22,32,25,33,28,64,19,32⟩

private def startlllrrlrrrl : Start := ⟨22,32,25,33,28,46,19,32⟩

private def startlllrrlrrrll : Start := ⟨22,32,25,25,28,46,19,32⟩

private def triallllrrlrrrll : Guide :=
  (.pay (.excess 22
 (.choose ⟨0,3,1,31,31⟩ [⟨0,0,30,8462488807752936478212103⟩])
 (.choose ⟨0,3,4,28,28⟩ [⟨4,5,24,2417851639229258349412354⟩,⟨3,4,26,3626777458843887524118531⟩,⟨1,1,28,4835707890144535130406916⟩,⟨0,0,36,7253561835216802695610374⟩])))

private theorem prooflllrrlrrrll : Covers startlllrrlrrrll :=
  Surge.covers (g := triallllrrlrrrll) Level1.valid (by decide +kernel)

private def startlllrrlrrrlr : Start := ⟨22,32,26,33,28,46,19,32⟩

private def startlllrrlrrrlrl : Start := ⟨22,32,26,27,28,46,19,32⟩

private def triallllrrlrrrlrl : Guide :=
  (.pay (.excess 22
 (.choose ⟨0,3,1,31,31⟩ [⟨0,0,30,8462488807752936478212103⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,2417851639229258349412354⟩,⟨2,2,26,4835707890144535130406916⟩,⟨1,1,34,7253562988138307303505926⟩])))

private theorem prooflllrrlrrrlrl : Covers startlllrrlrrrlrl :=
  Surge.covers (g := triallllrrlrrrlrl) Level1.valid (by decide +kernel)

private def startlllrrlrrrlrr : Start := ⟨22,32,28,33,28,46,19,32⟩

private def startlllrrlrrrlrrl : Start := ⟨22,22,28,33,28,46,19,32⟩

private def triallllrrlrrrlrrl : Guide :=
  (.pay (.choose ⟨0,3,1,31,31⟩ [⟨0,0,30,8⟩]))

private theorem prooflllrrlrrrlrrl : Covers startlllrrlrrrlrrl :=
  Surge.covers (g := triallllrrlrrrlrrl) Level1.valid (by decide +kernel)

private def startlllrrlrrrlrrr : Start := ⟨23,32,28,33,28,46,19,32⟩

private def startlllrrlrrrlrrrl : Start := ⟨23,32,28,33,28,29,19,32⟩

private def triallllrrlrrrlrrrl : Guide :=
  (.pay (.excess 24
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,9671410015681547221336069⟩])
 (.pop 23
 (.excess 26
 (.choose ⟨0,4,5,25,25⟩ [⟨3,3,26,14⟩,⟨1,1,32,8388613⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨3,3,26,3145742⟩,⟨2,2,32,8388613⟩]))
 (.choose ⟨0,4,5,25,25⟩ [⟨3,3,26,3626780917608401359339523⟩,⟨2,2,32,9671410015681547223433221⟩,⟨1,1,34,9671410015684845758316629⟩]))))

private theorem prooflllrrlrrrlrrrl : Covers startlllrrlrrrlrrrl :=
  Surge.covers (g := triallllrrlrrrlrrrl) Level1.valid (by decide +kernel)

private def startlllrrlrrrlrrrr : Start := ⟨23,32,28,33,30,46,19,32⟩

private def startlllrrlrrrlrrrrl : Start := ⟨23,27,28,33,30,46,19,32⟩

private def startlllrrlrrrlrrrrll : Start := ⟨23,27,28,30,30,46,19,27⟩

private def triallllrrlrrrlrrrrll : Guide :=
  (.cut 2 38
 (.cut 3 23
 (.cut 0 25
 (.cut 1 29
 (.cut 2 32
 (.pay (.excess 24
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,5242885⟩])
 (.excess 26
 (.choose ⟨0,4,5,25,25⟩ [⟨3,3,26,2⟩,⟨1,1,32,5242885⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,3145731⟩,⟨2,2,32,5242885⟩]))))
 (.cut 3 20
 (.pay (.excess 26
 (.choose ⟨0,1,2,26,26⟩ [⟨2,3,22,2097154⟩,⟨1,2,30,2097157⟩,⟨1,1,34,2097158⟩,⟨0,0,36,47279004188715⟩])
 (.choose ⟨0,1,2,26,24⟩ [⟨3,3,24,2097154⟩,⟨2,2,32,2097158⟩,⟨0,0,36,47279004188749⟩])))
 (.pay (.excess 26
 (.choose ⟨0,1,2,26,26⟩ [⟨2,3,22,3145731⟩,⟨1,2,30,5242886⟩,⟨0,0,34,3298542223403⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,5242886⟩,⟨0,0,34,7696588734507⟩])))))
 (.cut 3 20
 (.pay (.excess 26
 (.choose ⟨0,1,2,26,26⟩ [⟨2,3,22,2097154⟩,⟨1,2,30,2097158⟩,⟨0,0,34,71468259999787⟩])
 (.excess 28
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,2097158⟩,⟨0,0,34,71468259999821⟩])
 (.pop 23
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,34,71468262096973⟩])))))
 (.cut 2 31
 (.pay (.excess 26
 (.choose ⟨0,3,4,28,28⟩ [⟨3,4,24,2⟩,⟨1,1,28,5242885⟩,⟨0,0,36,94558005231659⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨5,5,26,2⟩,⟨3,3,28,5242885⟩,⟨2,2,32,3298540126295⟩,⟨1,1,34,47279005237291⟩])))
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,47279007334443⟩])
 (.choose ⟨0,3,4,25,25⟩ [⟨4,5,24,3145731⟩,⟨3,3,28,5242886⟩,⟨1,1,32,47279007334443⟩]))))))
 (.cut 2 36
 (.pay (.excess 26
 (.choose ⟨0,3,4,28,28⟩ [⟨2,3,24,3145731⟩,⟨1,2,30,40894469⟩,⟨0,0,34,3298541174872⟩])
 (.choose ⟨0,3,4,25,25⟩ [⟨4,4,24,3145731⟩,⟨3,3,30,40894469⟩,⟨2,2,32,5497564430425⟩,⟨1,1,34,5497564430426⟩])))
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,7696587685931⟩])
 (.choose ⟨0,3,4,25,25⟩ [⟨4,5,24,3145731⟩,⟨3,3,28,9437273⟩,⟨1,1,32,7696587685931⟩])))))
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,6597076058155⟩])
 (.choose ⟨0,3,4,25,25⟩ [⟨4,5,24,2097156⟩,⟨3,3,28,2097158⟩,⟨1,1,32,6597076058155⟩]))))
 (.cut 1 29
 (.pay (.excess 26
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,30,6291462⟩,⟨0,0,32,47279045083179⟩])
 (.choose ⟨0,2,1,29,28⟩ [⟨0,0,32,47279045083179⟩])))
 (.pay (.excess 28
 (.choose ⟨0,3,1,31,31⟩ [⟨0,0,30,47279045083179⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨3,4,24,4194310⟩,⟨1,1,28,6597076058155⟩])))))

private theorem prooflllrrlrrrlrrrrll : Covers startlllrrlrrrlrrrrll :=
  Surge.covers (g := triallllrrlrrrlrrrrll) Level1.valid (by decide +kernel)

private def startlllrrlrrrlrrrrlr : Start := ⟨23,27,31,33,30,46,19,27⟩

private def triallllrrlrrrlrrrrlr : Guide :=
  (.cut 3 20
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,2199023255552⟩,⟨0,0,20,4398046511104⟩]))
 (.cut 2 36
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,6597076058155⟩])
 (.excess 30
 (.choose ⟨0,4,5,25,25⟩ [⟨4,4,26,3145733⟩,⟨1,1,30,6597076058155⟩])
 (.pop 23
 (.choose ⟨0,2,3,25,24⟩ [⟨4,4,24,8388613⟩,⟨2,2,30,8388651⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,5242885⟩,⟨3,4,26,3298540126293⟩,⟨2,2,30,6597076058155⟩])))))
 (.cut 1 31
 (.pay (.excess 28
 (.choose ⟨0,3,1,31,31⟩ [⟨0,0,30,7696626483243⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨3,4,24,6291462⟩,⟨1,1,28,6597076058155⟩])))
 (.cut 2 38
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,7696588734507⟩])
 (.excess 30
 (.choose ⟨0,3,4,25,25⟩ [⟨4,5,24,3145734⟩,⟨1,1,28,7696587685931⟩])
 (.pop 23
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,8388614⟩,⟨2,2,26,8388651⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,3298541174869⟩,⟨2,2,26,6597076058155⟩])))))
 (.cut 2 40
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,7696588734507⟩])
 (.pop 23
 (.excess 30
 (.choose ⟨0,2,3,25,25⟩ [⟨1,1,24,8388651⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨2,2,24,8388651⟩]))
 (.choose ⟨0,2,3,25,25⟩ [⟨2,2,24,6597076058155⟩,⟨1,1,34,7696587685979⟩]))))
 (.cut 0 25
 (.cut 3 23
 (.cut 0 24
 (.cut 2 43
 (.cut 1 32
 (.cut 3 22
 (.cut 2 42
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,8796099313707⟩])
 (.pop 23
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,8388608⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,8796096168028⟩,⟨2,2,26,8796139159595⟩]))))
 (.pay (.excess 30
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,8796098265088⟩,⟨0,0,20,8796099313664⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨2,2,22,8796138111019⟩]))))
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,8796099313707⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨2,2,22,8796138111019⟩]))))
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,8796099313707⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨2,2,22,8796138111019⟩]))))
 (.pay (.excess 28
 (.choose ⟨0,3,1,31,31⟩ [⟨0,0,30,8796099313707⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨2,2,22,8796138111019⟩]))))
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,94558045077547⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨2,2,22,47279045083179⟩]))))
 (.pay (.excess 30
 (.choose ⟨0,1,3,26,26⟩ [⟨1,1,20,47279046131755⟩,⟨0,0,36,6597076058205⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨2,2,24,94558046126123⟩,⟨1,1,34,6597076058205⟩]))))
 (.pay (.excess 30
 (.choose ⟨0,1,3,26,26⟩ [⟨2,5,20,3298541174872⟩,⟨1,1,24,7696590831659⟩,⟨0,0,36,47279099609182⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨2,2,24,7696590831659⟩,⟨1,1,34,47279006285920⟩])))))))))

private theorem prooflllrrlrrrlrrrrlr : Covers startlllrrlrrrlrrrrlr :=
  Surge.covers (g := triallllrrlrrrlrrrrlr) Level1.valid (by decide +kernel)

private theorem prooflllrrlrrrlrrrrl : Covers startlllrrlrrrlrrrrl :=
  Surge.join 1 30 prooflllrrlrrrlrrrrll prooflllrrlrrrlrrrrlr (by decide +kernel)

private def startlllrrlrrrlrrrrr : Start := ⟨28,32,28,33,30,46,19,32⟩

private def triallllrrlrrrlrrrrr : Guide :=
  (.cut 1 31
 (.pay (.excess 26
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,9671413474452658114789412⟩])
 (.pop 31
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,9223378633930833956⟩,⟨0,0,34,9223378633930833984⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨3,4,24,9671422697818097894555659⟩,⟨2,3,28,9671410015691442832277601⟩,⟨1,1,32,9671413474452658146246754⟩]))))
 (.cut 0 31
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,9223378633969631296⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨3,4,24,9223375335399096382⟩,⟨1,1,30,9223378633969631296⟩])))
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,9671456132589010537152611⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,34,9671456132589010595872868⟩])))))

private theorem prooflllrrlrrrlrrrrr : Covers startlllrrlrrrlrrrrr :=
  Surge.covers (g := triallllrrlrrrlrrrrr) Level1.valid (by decide +kernel)

private theorem prooflllrrlrrrlrrrr : Covers startlllrrlrrrlrrrr :=
  Surge.join 0 27 prooflllrrlrrrlrrrrl prooflllrrlrrrlrrrrr (by decide +kernel)

private theorem prooflllrrlrrrlrrr : Covers startlllrrlrrrlrrr :=
  Surge.join 2 29 prooflllrrlrrrlrrrl prooflllrrlrrrlrrrr (by decide +kernel)

private theorem prooflllrrlrrrlrr : Covers startlllrrlrrrlrr :=
  Surge.join 0 22 prooflllrrlrrrlrrl prooflllrrlrrrlrrr (by decide +kernel)

private theorem prooflllrrlrrrlr : Covers startlllrrlrrrlr :=
  Surge.join 1 27 prooflllrrlrrrlrl prooflllrrlrrrlrr (by decide +kernel)

private theorem prooflllrrlrrrl : Covers startlllrrlrrrl :=
  Surge.join 1 25 prooflllrrlrrrll prooflllrrlrrrlr (by decide +kernel)

private def startlllrrlrrrr : Start := ⟨22,32,25,33,47,64,19,32⟩

private def triallllrrlrrrr : Guide :=
  (.cut 1 27
 (.pay (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,51983859819101031651868715⟩]))
 (.cut 1 29
 (.pay (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,51983859819101031651868715⟩]))
 (.cut 1 31
 (.pay (.excess 28
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,51983859819101031651868715⟩])
 (.choose ⟨0,2,5,25,25⟩ [⟨3,5,22,7253561835216802695610374⟩,⟨1,1,24,51983859819101031651868715⟩])))
 (.cut 3 21
 (.pay (.excess 28
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,70117709066874533328191488⟩])
 (.excess 30
 (.choose ⟨0,1,3,25,24⟩ [⟨1,1,22,70117772477552888654069803⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨2,2,22,70117772477552888654069803⟩]))))
 (.cut 2 57
 (.pay (.excess 28
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,51983859819101031651868715⟩])
 (.pop 25
 (.pop 23
 (.choose ⟨0,1,5,25,21⟩ [⟨2,2,20,45088811⟩])
 (.excess 30
 (.choose ⟨0,1,2,25,25⟩ [⟨1,1,22,94558046126123⟩])
 (.choose ⟨0,1,5,25,21⟩ [⟨2,2,20,47279046131755⟩])))
 (.choose ⟨0,1,2,25,25⟩ [⟨2,2,22,51983859819061449197617195⟩,⟨1,1,34,9671456132589010537152606⟩]))))
 (.pay (.excess 30
 (.choose ⟨0,1,3,27,27⟩ [⟨1,2,20,51983859819101031651868715⟩,⟨0,1,32,122101557356749523784826981⟩,⟨0,0,36,58028558092464453936218214⟩])
 (.choose ⟨0,3,2,31,31⟩ [⟨2,3,26,51983859819101031651868715⟩,⟨1,2,30,125728334815593411308945512⟩,⟨0,1,32,122101557356749523784826981⟩,⟨0,0,36,70117816288610745683279974⟩]))))))))

private theorem prooflllrrlrrrr : Covers startlllrrlrrrr :=
  Surge.covers (g := triallllrrlrrrr) Level1.valid (by decide +kernel)

private theorem prooflllrrlrrr : Covers startlllrrlrrr :=
  Surge.join 2 46 prooflllrrlrrrl prooflllrrlrrrr (by decide +kernel)

private theorem prooflllrrlrr : Covers startlllrrlrr :=
  Surge.join 2 27 prooflllrrlrrl prooflllrrlrrr (by decide +kernel)

private theorem prooflllrrlr : Covers startlllrrlr :=
  Surge.join 2 26 prooflllrrlrl prooflllrrlrr (by decide +kernel)

private theorem prooflllrrl : Covers startlllrrl :=
  Surge.join 3 18 prooflllrrll prooflllrrlr (by decide +kernel)

private def startlllrrr : Start := ⟨33,42,25,33,25,64,5,33⟩

private def startlllrrrl : Start := ⟨33,42,25,33,25,25,5,33⟩

private def triallllrrrl : Guide :=
  (.pay (.excess 22
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,10633829036886563602885285499574943763⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨5,5,26,30572259114860267815540380346886389760⟩,⟨1,1,28,31901474434141599260095244707697786893⟩])))

private theorem prooflllrrrl : Covers startlllrrrl :=
  Surge.covers (g := triallllrrrl) Level1.valid (by decide +kernel)

private def startlllrrrr : Start := ⟨33,42,25,33,26,64,5,33⟩

private def startlllrrrrl : Start := ⟨33,42,25,33,26,64,5,19⟩

private def startlllrrrrll : Start := ⟨33,42,25,33,26,45,5,19⟩

private def startlllrrrrlll : Start := ⟨33,42,25,29,26,45,5,19⟩

private def startlllrrrrllll : Start := ⟨33,42,25,29,26,45,5,12⟩

private def startlllrrrrlllll : Start := ⟨33,42,25,29,26,26,5,12⟩

private def triallllrrrrlllll : Guide :=
  (.pay (.excess 24
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,30572259114860267815540380346886389760⟩,⟨1,1,28,31901474434141599260095244707697786880⟩,⟨0,0,36,23926238295219047126020915340407472128⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨5,5,26,30572259114884446331932672930380513280⟩,⟨3,3,28,31901474434141599257789401698484092941⟩])))

private theorem prooflllrrrrlllll : Covers startlllrrrrlllll :=
  Surge.covers (g := triallllrrrrlllll) Level1.valid (by decide +kernel)

private def startlllrrrrllllr : Start := ⟨33,42,25,29,27,45,5,12⟩

private def triallllrrrrllllr : Guide :=
  (.cut 3 5
 (.pay (.choose ⟨0,2,3,27,23⟩ [⟨5,5,26,2535301200456458802993406410752⟩,⟨3,3,28,3802955427462147048377633734656⟩,⟨0,0,36,138174045988870134829109945041003⟩]))
 (.cut 2 27
 (.pay (.excess 24
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,23926110262387531527477546394218135589⟩])
 (.choose ⟨0,1,2,25,23⟩ [⟨4,5,24,30572259114884446331932672930380513296⟩,⟨3,3,28,23926106459432104020366559336802025485⟩])))
 (.cut 0 37
 (.cut 2 36
 (.cut 1 27
 (.cut 3 7
 (.pay (.excess 24
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,2535336259309839313257900277773⟩,⟨0,0,36,38029553065700262555165609951343⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,2535303618308098032251755823104⟩,⟨2,2,32,141976872061269583112165885214720⟩,⟨0,0,34,38029553065700262559563636539392⟩])))
 (.cut 3 10
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,1,32,143244654434415609314537913712640⟩,⟨0,0,36,41832508493222361647127125295104⟩]))
 (.pay (.excess 24
 (.choose ⟨0,1,0,27,25⟩ [⟨0,1,32,6338393236540833990486229254259⟩,⟨0,0,36,148315158912385560796973633634338⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,2535303618308098032251755823104⟩,⟨2,2,32,6338393236546598598009243566080⟩,⟨0,0,34,41832508493164715571896763023360⟩])))))
 (.cut 3 6
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,150850564080410625032150166011904⟩]))
 (.cut 0 35
 (.cut 3 9
 (.cut 2 29
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,1,32,35494249447392164564695276060672⟩,⟨0,0,36,38029663077949847528201930145792⟩]))
 (.cut 0 34
 (.cut 2 33
 (.cut 3 7
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,141977002625258101496514799992832⟩]))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,38029554274626082211576206589952⟩])))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,38029554274626082173093299617792⟩])))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,38029553065700262596947031883776⟩]))))
 (.cut 3 10
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,1,32,143244654434412150550024091074560⟩,⟨0,0,36,41832508493162409645324683444224⟩]))
 (.cut 2 28
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,1,32,134371091770333807405257090662400⟩,⟨0,0,36,153385761313246596977034547691520⟩]))
 (.pay (.excess 24
 (.choose ⟨0,1,0,27,25⟩ [⟨0,1,32,6338393236552363205532297724019⟩,⟨0,0,36,148315158912345208544312393990178⟩])
 (.pop 33
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,22817715639827548586521852379136⟩,⟨2,2,32,10141345037237051410022387417088⟩,⟨0,0,34,44367809693618868448318072029184⟩])
 (.choose ⟨1,0,0,25,25⟩ [⟨0,1,32,147047609861913496929558460366848⟩,⟨0,0,36,41832508493289231010831432417280⟩])))))))
 (.cut 3 10
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,1,32,143244654434412150550024073248768⟩,⟨0,0,36,41832508493162409645324665618432⟩]))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,1,32,147047609861874297598401706983424⟩,⟨0,0,36,41832617296486174961950389174272⟩]))))))
 (.cut 1 27
 (.pay (.excess 24
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,155921085483293628416200864170018⟩])
 (.choose ⟨0,1,5,25,18⟩ [⟨3,3,22,5070606027690376449874336940045⟩,⟨2,2,32,41832508493214291071250531876877⟩])))
 (.cut 3 8
 (.pay (.pop 33
 (.excess 26
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,22817714430889046835342002356224⟩,⟨1,2,30,44367920914794272952420703141888⟩,⟨0,0,32,73523885928969368805872098082816⟩])
 (.choose ⟨0,1,4,25,17⟩ [⟨3,3,24,22817714430889046835342002356241⟩]))
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,158456476144260738743534628110336⟩])))
 (.cut 3 9
 (.pay (.excess 24
 (.choose ⟨0,1,0,27,25⟩ [⟨0,0,32,160991778553643017119375779954722⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,2535306036159737261510105235456⟩,⟨4,4,28,38029553065695650869147162640384⟩,⟨3,3,30,162259288918481935831411218972672⟩,⟨0,0,32,160991778553702969079396765270016⟩])))
 (.cut 2 42
 (.pay (.excess 24
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,41832508493214291071250564382754⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,2535306036159737261510105235456⟩,⟨4,4,28,6338393236536222304467781943296⟩,⟨0,0,30,41832508493164715488333899235328⟩])))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,155921085483295934300991487213568⟩])))))))
 (.cut 1 25
 (.pay (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,46522988726031092852517516103433322509⟩,⟨0,0,34,46522987458430058593268607944354693154⟩]))
 (.cut 2 36
 (.cut 1 27
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,1,32,10633971013803355163534705587736543232⟩,⟨0,0,36,10633987493261158097082201411279650816⟩]))
 (.cut 3 10
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,1,32,10633967210851554478846542879068782592⟩,⟨0,0,36,10633987493261158130516966826320068608⟩]))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,46523143379453886698919757453889372160⟩]))))
 (.cut 3 9
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,1,32,77095386014856351514043194710035529728⟩,⟨0,0,36,77095388550157551970501997703441940480⟩]))
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,46523144647104486893714435317029666816⟩]))))))))

private theorem prooflllrrrrllllr : Covers startlllrrrrllllr :=
  Surge.covers (g := triallllrrrrllllr) Level1.valid (by decide +kernel)

private theorem prooflllrrrrllll : Covers startlllrrrrllll :=
  Surge.join 2 26 prooflllrrrrlllll prooflllrrrrllllr (by decide +kernel)

private def startlllrrrrlllr : Start := ⟨33,42,25,29,26,45,13,19⟩

private def startlllrrrrlllrl : Start := ⟨33,42,25,25,26,45,13,19⟩

private def triallllrrrrlllrl : Guide :=
  (.pay (.choose ⟨0,3,4,28,28⟩ [⟨4,5,24,31901474434141599257789401698484092928⟩,⟨3,4,26,23926107727083913174415575462679937041⟩,⟨1,1,28,46522984923079292172440997631751094285⟩,⟨0,0,36,10633831572190181917900846779004354594⟩]))

private theorem prooflllrrrrlllrl : Covers startlllrrrrlllrl :=
  Surge.covers (g := triallllrrrrlllrl) Level1.valid (by decide +kernel)

private def startlllrrrrlllrr : Start := ⟨33,42,26,29,26,45,13,19⟩

private def startlllrrrrlllrrl : Start := ⟨33,42,26,29,26,27,13,19⟩

private def triallllrrrrlllrrl : Guide :=
  (.pay (.excess 24
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,31901478237098235656132358246786662434⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨3,3,26,23926106459432104020366559336802025485⟩,⟨2,2,32,10633830304534745986392986765569818637⟩])))

private theorem prooflllrrrrlllrrl : Covers startlllrrrrlllrrl :=
  Surge.covers (g := triallllrrrrlllrrl) Level1.valid (by decide +kernel)

private def startlllrrrrlllrrr : Start := ⟨33,42,26,29,28,45,13,19⟩

private def triallllrrrrlllrrr : Guide :=
  (.cut 0 37
 (.cut 2 36
 (.cut 1 27
 (.pay (.excess 24
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,7605910854934670390296761597986⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,8873562664078343112881145380864⟩,⟨1,1,30,6338259045778315531161657409536⟩,⟨0,0,36,97609148201394283647737745375232⟩])))
 (.cut 0 33
 (.pay (.excess 24
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,30423620450116980002608223617061⟩,⟨0,0,36,22817718057673423208257179090978⟩])
 (.excess 26
 (.choose ⟨0,2,3,25,25⟩ [⟨3,3,24,30423616823329144865179226341391⟩,⟨1,1,32,30423620450116980002608223617061⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,30423616823331450708188440035345⟩,⟨2,2,32,10141210846465309578660972331045⟩]))))
 (.cut 3 16
 (.cut 0 35
 (.cut 2 32
 (.cut 3 14
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,1,32,153385880996914268041468437331968⟩,⟨0,0,36,169865341217868934226628024729600⟩]))
 (.cut 2 29
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,1,32,171132994235894615514780718333952⟩,⟨0,0,36,169865232414550933625277474930688⟩]))
 (.pay (.excess 26
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,2535318125417933407801852297216⟩,⟨1,2,28,6338259045774856766647816945664⟩,⟨0,0,32,169865341217870087116246780739584⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,2535306036159737261510105235456⟩,⟨3,3,28,6338269926112997905833423536128⟩,⟨0,0,32,169865341217870087116246780739584⟩])))))
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,6338259045774856766647816945664⟩,⟨0,0,32,7606064388507996840678882541568⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,2535306036159737261510105235456⟩,⟨3,3,28,6338269926112997905833423536128⟩,⟨2,2,32,169865341217721360232256892829696⟩,⟨0,0,34,174935834815363546920725501706240⟩]))))
 (.cut 3 14
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,176203580920678491520600942575616⟩]))
 (.pay (.excess 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,6338259045774856766647816945664⟩,⟨0,0,32,7606064388513761448201916776448⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,2535306036159737261510105235456⟩,⟨3,3,28,6338261463626495995906166358016⟩,⟨2,2,32,169865288024991061796096239992832⟩,⟨0,0,34,97609156663869256482256890888192⟩])))))
 (.cut 2 31
 (.pay (.excess 24
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,6338260254706440988800045809698⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,8873557828375064654364446556160⟩,⟨3,3,28,6338259045780621374170851180544⟩,⟨2,2,32,177471186790657159746559760400384⟩,⟨0,0,34,97609189304868691920253821648896⟩])))
 (.pay (.excess 24
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609103471138957896562676596770⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,3,26,6338265090409719447316724711424⟩,⟨0,0,32,97609189304868691920253835280384⟩])))))))
 (.cut 1 27
 (.pay (.excess 24
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609103471138957896562689179682⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,12676518091540490161258779115520⟩,⟨2,3,26,7605910854934670390296729092096⟩,⟨0,0,30,97609148201394283647737745375232⟩])))
 (.cut 2 39
 (.pay (.excess 24
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609103471138957896562689179682⟩])
 (.excess 26
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,8873562664078343112881145380864⟩,⟨1,2,28,7605910854934670390296729092096⟩,⟨0,0,32,97609148201394283647737725452288⟩])
 (.pop 33
 (.choose ⟨0,1,3,25,23⟩ [⟨3,4,22,30423616823331450708188440035341⟩,⟨2,2,28,10141212055391129193290147037218⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,3,26,6338261463632260603429200592896⟩,⟨0,0,32,97609189304868691920253835280384⟩])))))
 (.cut 3 14
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,2,28,180006555690956058246054591594496⟩,⟨0,0,32,97609189304919420466456542838784⟩]))
 (.pay (.excess 24
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609103471138957896562689179682⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,7605910854934670390296729092096⟩,⟨0,0,28,97609189304868691920253841571840⟩])))))))
 (.cut 2 36
 (.cut 1 27
 (.pay (.excess 24
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,23926111530075608567948387342086045730⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,10633832839838364284114725475864018944⟩,⟨1,1,28,10633830304538372763851830653093937152⟩,⟨0,0,36,63802998306695293199550454528514981888⟩])))
 (.cut 3 17
 (.pay (.excess 24
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,23926111530075608567948387342086045730⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,46522988726031092852517516103433322496⟩,⟨3,3,28,46522986190729892396058713110026911744⟩,⟨2,2,32,46523149717658530773847414355376734208⟩,⟨0,0,34,46523034361499849332538414682674823168⟩])))
 (.pay (.excess 26
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,10633830304538372753475537111632314368⟩,⟨0,0,30,63802998306695293053129423443445415936⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,4,26,10633830304538372753475537111632314368⟩,⟨0,0,30,10633878475307120764135624055105519616⟩])))))
 (.cut 2 43
 (.pay (.excess 26
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,10633832839841991061573569363388137472⟩,⟨1,2,28,10633831572190181917900846778971848704⟩,⟨0,0,32,63802998306695293053129423443459047424⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,10633832839839573209934340105038725120⟩,⟨3,3,28,10633831572190181907524553237510225920⟩,⟨0,0,32,10633878475307120764135624055119151104⟩])))
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,10633878475307120764135624055141171200⟩])))))

private theorem prooflllrrrrlllrrr : Covers startlllrrrrlllrrr :=
  Surge.covers (g := triallllrrrrlllrrr) Level1.valid (by decide +kernel)

private theorem prooflllrrrrlllrr : Covers startlllrrrrlllrr :=
  Surge.join 2 27 prooflllrrrrlllrrl prooflllrrrrlllrrr (by decide +kernel)

private theorem prooflllrrrrlllr : Covers startlllrrrrlllr :=
  Surge.join 1 25 prooflllrrrrlllrl prooflllrrrrlllrr (by decide +kernel)

private theorem prooflllrrrrlll : Covers startlllrrrrlll :=
  Surge.join 3 12 prooflllrrrrllll prooflllrrrrlllr (by decide +kernel)

private def startlllrrrrllr : Start := ⟨33,42,30,33,26,45,5,19⟩

private def startlllrrrrllrl : Start := ⟨33,37,30,33,30,45,6,19⟩

private def triallllrrrrllrl : Guide :=
  (.cut 3 6
 (.pay (.excess 28
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,138174045988870134870891386896384⟩])
 (.pop 33
 (.choose ⟨0,1,4,25,13⟩ [⟨5,5,26,22817713221959768456199007109137⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,138174045989030390960031738626048⟩]))))
 (.cut 3 13
 (.cut 2 31
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,182541831503969152220330817748992⟩]))
 (.cut 2 38
 (.cut 3 9
 (.pay (.excess 28
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,162259431571729803320939900829696⟩])
 (.pop 33
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,10141359544478319844794307706880⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,162259431571865848058483490947072⟩]))))
 (.cut 3 12
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,147047609862003424806917673844736⟩,⟨0,0,32,41832645101831907566128715530240⟩]))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,163527083381021049996113975705600⟩,⟨0,0,32,183809512327394753563016220901376⟩]))))
 (.cut 3 12
 (.pay (.excess 30
 (.choose ⟨1,0,0,25,25⟩ [⟨0,2,28,41832508493164715488333914963968⟩,⟨0,0,32,185077164136548802579142134464512⟩])
 (.pop 33
 (.choose ⟨1,0,0,25,25⟩ [⟨0,2,28,10141244696414775989480927002624⟩,⟨0,0,32,10141383722930148580398910668800⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,41832508493289231010831418785792⟩,⟨0,0,32,97609189305033559695412600766464⟩]))))
 (.pay (.excess 30
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,97609189304919420466456558567424⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,148315181881930016614743646666752⟩,⟨0,0,28,97609189304919420466456522915840⟩]))))))
 (.cut 2 31
 (.pay (.excess 26
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,8873556619449245039735271849984⟩,⟨1,2,26,6338259045776009688152439521280⟩,⟨0,0,32,97609148201394283647737741180928⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,6338255418992786236741865439232⟩,⟨4,4,28,190147592452096425747305291841536⟩,⟨3,3,30,177471091285517410190854958612480⟩,⟨0,0,32,97609189304868691920253821648896⟩])))
 (.cut 2 38
 (.cut 3 14
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,176203580920847970981778135449600⟩,⟨0,0,32,97609189304919420466456522915840⟩]))
 (.cut 3 17
 (.pay (.excess 24
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609103471133193289039654944802⟩])
 (.excess 30
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,6338260254696064695258564263936⟩,⟨4,4,28,169865187684148033781874739380224⟩,⟨0,0,30,97609189304868691920253857300480⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,171132838284376263183371442585600⟩,⟨4,4,28,169865187684142269174351705145344⟩,⟨0,0,30,97609189304911350015924274987008⟩]))))
 (.cut 2 37
 (.pay (.excess 26
 (.choose ⟨1,1,0,25,25⟩ [⟨1,3,22,6338259045778315531161653215232⟩,⟨0,0,28,97609148201394283647737745375232⟩])
 (.excess 30
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,6338260254696064695258564263936⟩,⟨0,0,28,97609189304868691920253857300480⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,177471091285517410190854958612480⟩,⟨0,0,28,97609189304911350015924274987008⟩]))))
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,97609189304868691920253857300632⟩,⟨0,0,36,196485903481844088024690803605657⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,26,97609189304911350015924274987008⟩]))))))
 (.cut 3 15
 (.pay (.excess 28
 (.choose ⟨2,1,0,25,25⟩ [⟨3,5,22,7605910854934670390296729092096⟩,⟨2,4,24,148315127480262369348907750653952⟩,⟨0,0,26,97609189304919420466456522915840⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,148315127480262369348907750653952⟩,⟨0,0,26,97609189304919420466456522915840⟩])))
 (.cut 2 40
 (.pay (.excess 26
 (.choose ⟨1,1,0,25,25⟩ [⟨2,4,22,6338260254706440988800025886720⟩,⟨0,0,26,97609148201394283647737745375232⟩])
 (.excess 28
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,6338260254696064695258564263936⟩,⟨0,0,26,97609189304868691920253821648896⟩])
 (.excess 30
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,26,97609189304868691920253857300480⟩])
 (.pop 34
 (.choose ⟨1,1,0,25,25⟩ [⟨1,1,26,82397376057543498985180021915648⟩,⟨0,0,36,82397376057543498981881614958592⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,26,97609189304911350015924274987008⟩]))))))
 (.pay (.excess 26
 (.choose ⟨1,1,0,25,25⟩ [⟨1,4,20,7605910854934670390296761597952⟩,⟨0,0,24,97609148201394283647737745375232⟩])
 (.excess 30
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,24,97609189304868691920253857300480⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,24,97609189304911350015924274987008⟩]))))))))))

private theorem prooflllrrrrllrl : Covers startlllrrrrllrl :=
  Surge.covers (g := triallllrrrrllrl) Level1.valid (by decide +kernel)

private def startlllrrrrllrr : Start := ⟨38,42,30,33,30,45,6,19⟩

private def triallllrrrrllrr : Guide :=
  (.cut 3 6
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,77095382212039950556892387633723867136⟩]))
 (.cut 3 13
 (.cut 2 37
 (.cut 0 41
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,1,32,163527083380941498544237498597376⟩,⟨0,0,36,183809512327386683136673228783616⟩]))
 (.cut 3 8
 (.pay (.excess 30
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,77095311223608755620767590854913163264⟩])
 (.choose ⟨0,1,2,25,22⟩ [⟨4,4,26,10633967210827376051229164368860020896⟩])))
 (.cut 2 31
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,77095287138250978061867806305245200545⟩]))
 (.cut 1 31
 (.pay (.excess 28
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,46523186479576712281535579094255665152⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨3,3,24,10634031860991062618773571450020298789⟩])))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,1,32,102350619058169215501351309473528938496⟩,⟨0,0,36,102350619058089426399562586957212024832⟩]))))))
 (.cut 0 41
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,183809512327378612686140980854784⟩,⟨0,0,32,97609156663914220420936557920256⟩]))
 (.cut 1 31
 (.pay (.excess 28
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,46523034361650964942392137709428670464⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,77095430382776057382496505013773271040⟩,⟨0,0,36,77095439256246843278404683886053294080⟩])))
 (.pay (.excess 30
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,77095439256246843122760280764128952320⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,2,26,10633887349012437947383782872293834752⟩,⟨0,0,34,102350619058089426399562610046956208128⟩]))))))
 (.cut 2 31
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,102350771176249705377687377254350323883⟩]))
 (.cut 1 31
 (.pay (.excess 28
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,10633878475307120764135624055141171200⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,10633831572226449682112992112751411200⟩,⟨1,1,28,10633878475307120764135624055119151104⟩,⟨0,0,36,10634039467001049484487568927974490112⟩])))
 (.cut 2 43
 (.pay (.excess 28
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,10633878475307120764135624055119151104⟩])
 (.pop 39
 (.excess 30
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,97609173588875695025745039458304⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,26,97609156663914220420936557920256⟩]))
 (.choose ⟨2,1,0,25,25⟩ [⟨2,2,26,10634039466933349749269498687691685888⟩,⟨1,1,34,102350771176160244714850127444422164480⟩,⟨0,0,36,102350771176250914285060119166919376896⟩]))))
 (.pay (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,102350771176160244714850292371201982639⟩,⟨0,0,34,102350771176256958939522594057189589168⟩])))))))

private theorem prooflllrrrrllrr : Covers startlllrrrrllrr :=
  Surge.covers (g := triallllrrrrllrr) Level1.valid (by decide +kernel)

private theorem prooflllrrrrllr : Covers startlllrrrrllr :=
  Surge.join 0 37 prooflllrrrrllrl prooflllrrrrllrr (by decide +kernel)

private theorem prooflllrrrrll : Covers startlllrrrrll :=
  Surge.join 1 29 prooflllrrrrlll prooflllrrrrllr (by decide +kernel)

private def startlllrrrrlr : Start := ⟨33,42,25,33,46,64,5,19⟩

private def startlllrrrrlrl : Start := ⟨33,42,25,27,46,64,5,19⟩

private def triallllrrrrlrl : Guide :=
  (.pay (.excess 24
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,63802951403586816834053129190218137634⟩])
 (.choose ⟨0,2,5,25,25⟩ [⟨1,1,22,77095231361435975563091199793021583394⟩])))

private theorem prooflllrrrrlrl : Covers startlllrrrrlrl :=
  Surge.covers (g := triallllrrrrlrl) Level1.valid (by decide +kernel)

private def startlllrrrrlrr : Start := ⟨33,42,28,33,46,64,5,19⟩

private def startlllrrrrlrrl : Start := ⟨33,37,28,33,46,64,6,19⟩

private def triallllrrrrlrrl : Guide :=
  (.cut 3 7
 (.pay (.excess 30
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,88735624223009037682143240650752⟩])
 (.pop 33
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,88735626640861829797721870958592⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,88735624223009037682143204999168⟩]))))
 (.cut 3 13
 (.cut 2 46
 (.pay (.excess 28
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,155921085483295934300991507136512⟩])
 (.excess 30
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,228177115294646586250723086827520⟩,⟨0,0,30,97609189304919420466456558567424⟩])
 (.pop 33
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,10141383722905937180423655260160⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,4,26,228177115294640821643200052592640⟩,⟨0,0,30,97609189304919420466456522915840⟩])))))
 (.cut 1 30
 (.cut 3 9
 (.pay (.pop 33
 (.excess 26
 (.choose ⟨2,1,0,25,25⟩ [⟨2,4,22,10141213264311184200396275974144⟩,⟨1,3,26,73523742066802599268125295771648⟩,⟨0,0,28,60847312226921880953959575715840⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,73523739648945195431343912124416⟩,⟨3,4,26,73523742066802599268125295771648⟩,⟨0,0,28,73523818229204174976623189164032⟩]))
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,87467980876343796526705973133312⟩])))
 (.cut 2 53
 (.pay (.excess 26
 (.choose ⟨2,1,0,25,25⟩ [⟨3,5,22,5070610863393654908391035764736⟩,⟨1,3,24,7605910854928905782773694857216⟩,⟨0,0,28,97609148201441553474506582917120⟩])
 (.pop 33
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,44367778261547558426178087813120⟩,⟨0,0,28,73523821855979327943416639127552⟩])
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,97609156663922290871468841500672⟩]))))
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,97609189304868691920253857300480⟩]))))
 (.cut 3 11
 (.pay (.excess 28
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,7605910854928905782773694857216⟩,⟨2,4,24,96341452870910728495065985974272⟩,⟨0,0,26,97609189304868691920253841571840⟩])
 (.pop 34
 (.pop 33
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,44367778261629415853005328089088⟩,⟨0,0,26,73523813393498590592634058702848⟩])
 (.excess 30
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,96341536286868374723783060094976⟩,⟨0,0,26,82397376057500840926892928270336⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,96341536286868374723783060094976⟩,⟨0,0,26,82397376057543499022563381608448⟩])))
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,96341536286868374723783060094976⟩,⟨0,0,26,97609189304911350015924274987008⟩]))))
 (.pay (.excess 30
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,97609189304868691920253857300480⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,22,97609189304911350015924274987008⟩]))))))
 (.cut 1 30
 (.cut 2 55
 (.cut 0 35
 (.cut 3 16
 (.cut 1 29
 (.pay (.excess 24
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,174935790085060951387861584707618⟩])
 (.pop 33
 (.choose ⟨2,1,0,25,25⟩ [⟨2,4,22,44367778261547558426178087813120⟩,⟨0,0,26,73523813393422497776628387545088⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,7605910854924294096755267469312⟩,⟨0,0,26,174935875918790685271914776100864⟩]))))
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,174935875918790685271914776100864⟩])))
 (.cut 2 53
 (.pay (.excess 26
 (.choose ⟨1,1,0,25,25⟩ [⟨1,4,20,7605910854934670390296761597952⟩,⟨0,0,24,97609148201394283647737745375232⟩])
 (.excess 28
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,7605910854934670390296729092096⟩,⟨0,0,24,97609189304868691780615864844288⟩])
 (.pop 33
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,60847236064520305253158417858560⟩,⟨0,0,24,73523813393465155872298995023872⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,24,97609189304868691780615880572928⟩])))))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,174935843277844284223129760301237⟩]))))
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,97609189304868691920253857300480⟩])))
 (.pay (.excess 26
 (.choose ⟨1,1,0,25,25⟩ [⟨1,5,18,7605910854934670390296761597952⟩,⟨0,0,20,97609148201394283647737745375232⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,20,97609189304868691920253857300480⟩]))))
 (.cut 2 55
 (.pay (.excess 26
 (.choose ⟨0,1,3,26,26⟩ [⟨1,1,20,7605910854934670390296761597986⟩,⟨0,0,36,54509036256115221438892036063414⟩])
 (.excess 30
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,22,97609189304868691920253857300480⟩])
 (.pop 33
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,22,73523813393465155869000460140544⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,22,97609189304911350015924274987008⟩])))))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,97609189304911350015924274987008⟩]))))))

private theorem prooflllrrrrlrrl : Covers startlllrrrrlrrl :=
  Surge.covers (g := triallllrrrrlrrl) Level1.valid (by decide +kernel)

private def startlllrrrrlrrr : Start := ⟨38,42,28,33,46,64,6,19⟩

private def triallllrrrrlrrr : Guide :=
  (.cut 3 12
 (.cut 1 30
 (.cut 2 55
 (.cut 0 41
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,185077208866753399774218861674496⟩,⟨0,0,32,97609156663914220420936557920256⟩]))
 (.cut 3 11
 (.pay (.excess 28
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,77095278264704030019179700095912247296⟩])
 (.choose ⟨0,1,5,25,17⟩ [⟨3,5,22,77095383479541852902391626629436669986⟩,⟨3,3,26,77095278264678642576967755499812421666⟩])))
 (.pay (.excess 28
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,77095278264704030019179700095876595712⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,77095287138278783511363362390886318264⟩])))))
 (.cut 0 41
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936593571840⟩]))
 (.pay (.excess 28
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,77095278264552914291727871449038323712⟩])
 (.choose ⟨0,1,2,26,23⟩ [⟨3,3,24,77095278264678642576967755499812421666⟩,⟨0,0,36,77095287138281201363002591649078444218⟩])))))
 (.cut 0 41
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,24,97609156663914220420936557920256⟩]))
 (.cut 2 57
 (.pay (.excess 28
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,77095278264704030019179700095876595712⟩])
 (.excess 30
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,77095287138282410302657264333692600504⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨2,2,26,102350619058171633201957844718161231872⟩,⟨1,1,34,102350619058192185096535696536055578624⟩,⟨0,0,36,102350619058195811887829598479019147264⟩]))))
 (.pay (.choose ⟨1,1,0,25,25⟩ [⟨2,3,24,102350619058171633201957844718161231872⟩,⟨0,0,30,102350619058199438675664735908010131456⟩])))))
 (.cut 1 29
 (.pay (.excess 26
 (.choose ⟨1,1,0,25,25⟩ [⟨1,4,20,10633831572190181917900846778971848704⟩,⟨0,0,24,63802998306703755680287756932773576704⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,5,22,10633831572190181907524553237510225920⟩,⟨0,0,24,77095278264552914409325977069122748416⟩])))
 (.cut 0 41
 (.pay (.excess 30
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,20,97609156663914220420936593571840⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,22,97609156663914220420936557920256⟩])))
 (.cut 2 59
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,102350619058195811887829598478861861048⟩,⟨0,0,36,102350619058194602948174925794404991168⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,32,102350619058195811887829598478861861048⟩,⟨0,0,36,102350619058204274383554880443140538560⟩])))
 (.pay (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,102350619058204274383554863950466121924⟩]))))))

private theorem prooflllrrrrlrrr : Covers startlllrrrrlrrr :=
  Surge.covers (g := triallllrrrrlrrr) Level1.valid (by decide +kernel)

private theorem prooflllrrrrlrr : Covers startlllrrrrlrr :=
  Surge.join 0 37 prooflllrrrrlrrl prooflllrrrrlrrr (by decide +kernel)

private theorem prooflllrrrrlr : Covers startlllrrrrlr :=
  Surge.join 1 27 prooflllrrrrlrl prooflllrrrrlrr (by decide +kernel)

private theorem prooflllrrrrl : Covers startlllrrrrl :=
  Surge.join 2 45 prooflllrrrrll prooflllrrrrlr (by decide +kernel)

private def startlllrrrrr : Start := ⟨33,42,25,33,26,64,20,33⟩

private def startlllrrrrrl : Start := ⟨33,42,25,25,26,64,20,33⟩

private def triallllrrrrrl : Guide :=
  (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,7975375580620350172093232658443665442⟩]))

private theorem prooflllrrrrrl : Covers startlllrrrrrl :=
  Surge.covers (g := triallllrrrrrl) Level1.valid (by decide +kernel)

private def startlllrrrrrr : Start := ⟨33,42,26,33,26,64,20,33⟩

private def startlllrrrrrrl : Start := ⟨33,42,26,33,26,28,20,33⟩

private def triallllrrrrrrl : Guide :=
  (.pay (.excess 24
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,10633831572188973026668877288041349157⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,10633827769234754445377504859876491264⟩,⟨4,4,28,10634073693451198721881395220298334208⟩,⟨3,3,30,10633830304538372763851830653093937152⟩,⟨2,2,32,10634014113875405891702692813280903168⟩,⟨1,1,34,10634001437468535526617087334201425920⟩,⟨0,0,36,10633878475307120652302238108280160256⟩])))

private theorem prooflllrrrrrrl : Covers startlllrrrrrrl :=
  Surge.covers (g := triallllrrrrrrl) Level1.valid (by decide +kernel)

private def startlllrrrrrrr : Start := ⟨33,42,26,33,29,64,20,33⟩

private def startlllrrrrrrrl : Start := ⟨33,42,26,33,29,29,20,33⟩

private def triallllrrrrrrrl : Guide :=
  (.pay (.excess 24
 (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,10633831572188973026668877288019329061⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,10634073693451198721881395220298334208⟩,⟨3,3,28,10633830304538372763851830653093937152⟩,⟨2,2,32,10634001437369403609408677846248849408⟩,⟨0,0,34,10633878475307120652302238108280160256⟩])))

private theorem prooflllrrrrrrrl : Covers startlllrrrrrrrl :=
  Surge.covers (g := triallllrrrrrrrl) Level1.valid (by decide +kernel)

private def startlllrrrrrrrr : Start := ⟨33,42,26,33,30,64,20,33⟩

private def startlllrrrrrrrrl : Start := ⟨33,42,26,33,30,47,20,33⟩

private def startlllrrrrrrrrll : Start := ⟨33,42,26,27,30,47,20,33⟩

private def triallllrrrrrrrrll : Guide :=
  (.pay (.excess 24
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,57156858327779176169347690546409242658⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,22,10633829036886563599426520985754402835⟩,⟨1,1,28,10633831572190181917900846778987577378⟩])))

private theorem prooflllrrrrrrrrll : Covers startlllrrrrrrrrll :=
  Surge.covers (g := triallllrrrrrrrrll) Level1.valid (by decide +kernel)

private def startlllrrrrrrrrlr : Start := ⟨33,42,28,33,30,47,20,33⟩

private def startlllrrrrrrrrlrl : Start := ⟨33,37,28,33,30,47,20,33⟩

private def startlllrrrrrrrrlrll : Start := ⟨33,37,28,33,30,47,20,26⟩

private def triallllrrrrrrrrlrll : Guide :=
  (.cut 1 30
 (.cut 2 38
 (.cut 0 35
 (.cut 3 23
 (.cut 1 29
 (.cut 2 35
 (.pay (.excess 24
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,7605910854934670390296761597986⟩])
 (.excess 26
 (.choose ⟨1,1,0,25,25⟩ [⟨2,3,24,6338259045780621374170851180544⟩,⟨0,0,30,54509027793634483996849836392448⟩])
 (.pop 33
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,10141210846460697892642533408768⟩,⟨0,0,30,10141256785642996179951383740416⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,6338355759835814250963366051840⟩,⟨0,0,30,54509027793631025232336031580160⟩])))))
 (.pay (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,54508983063379158245674780196898⟩,⟨1,1,34,54509027793634483996849836392600⟩,⟨0,0,36,54509027793729023560227595747481⟩])))
 (.cut 2 33
 (.pay (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,54509027793673683328006467092678⟩,⟨0,0,36,254798012431044950374502779322520⟩]))
 (.cut 2 37
 (.pay (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,54509027793631025232336013754520⟩,⟨0,0,36,256065665449222817263880319795353⟩]))
 (.pay (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,256065665449222817263880319795353⟩,⟨0,0,36,196485955465581697259317285093529⟩])))))
 (.cut 2 33
 (.pay (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,54509027793673683328006591873222⟩,⟨0,0,36,254798013639970769989131954028696⟩]))
 (.pay (.choose ⟨0,3,2,28,28⟩ [⟨1,1,32,54509027793631025232336138535064⟩,⟨0,0,36,196486030418982513366326116876441⟩]))))
 (.cut 1 29
 (.pay (.excess 24
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,7605955585189996131576213143586⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,7605908437083031161038379679744⟩,⟨0,0,28,54509027793631025371974008307712⟩])))
 (.cut 2 37
 (.pay (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,54509027793673683467644603203736⟩,⟨0,0,36,256065531258401499807820798754969⟩]))
 (.pay (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,196485953047674717937475748102348⟩])))))
 (.cut 0 35
 (.cut 3 23
 (.cut 1 29
 (.cut 2 43
 (.pay (.excess 26
 (.choose ⟨0,1,5,25,25⟩ [⟨2,5,20,6338259045780621374170851180561⟩,⟨1,1,22,7605910854934670390296761597986⟩])
 (.pop 33
 (.choose ⟨1,1,0,25,25⟩ [⟨2,4,22,10141212055391129193290147037184⟩,⟨0,0,26,10141256785685654275621939838976⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,6338260254696064695258564263936⟩,⟨0,0,26,54509027793631025232336031580160⟩]))))
 (.pay (.excess 26
 (.choose ⟨0,2,3,27,27⟩ [⟨1,1,22,7605910854934670390296761597986⟩,⟨0,0,36,54509088239925464822866567495862⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,54508983063379158245674780197033⟩,⟨0,0,34,54509027793634484136487808925901⟩]))))
 (.pay (.excess 26
 (.choose ⟨0,2,3,27,27⟩ [⟨1,1,22,7605910854934670390296761597986⟩,⟨0,0,36,54509088239925464822866567495862⟩])
 (.pop 33
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,10141256785685654275621939839132⟩,⟨1,1,34,10141256785685654275621940887757⟩,⟨0,0,36,10141453840594251460177491394765⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,54509027793634484136487970406605⟩,⟨0,0,36,117891618251436086192178054824141⟩])))))
 (.pay (.excess 26
 (.choose ⟨0,2,3,27,27⟩ [⟨1,1,22,7605910854934670390296744820770⟩,⟨0,0,36,54509088239925464822866567495862⟩])
 (.pop 33
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,10141256785685654275621939839132⟩,⟨1,1,34,10141256785685654275621940887757⟩,⟨0,0,36,10141317231976635007080749596877⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,54509027793634484136487970406605⟩,⟨0,0,36,117891618251436086192178054824141⟩])))))
 (.cut 1 29
 (.pay (.excess 26
 (.choose ⟨0,1,1,26,26⟩ [⟨1,1,26,7605955585229195462732861669410⟩,⟨0,0,36,54509027793673683467644441723085⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,7605910854934670390296729092096⟩,⟨0,0,24,54509027793673683467644461645824⟩])))
 (.pay (.choose ⟨0,1,1,26,26⟩ [⟨3,3,26,54509027793673683318110880268322⟩,⟨2,2,32,54509027793673683388479766003916⟩,⟨0,0,34,117891620669227773503196888039629⟩])))))
 (.cut 2 31
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,254798014849122562149394976604313⟩]))
 (.cut 2 37
 (.pay (.excess 30
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,34,256065665449350791550891679809689⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨4,4,26,54508983063413745890812968828965⟩,⟨3,3,30,54509027793634483996849832198342⟩,⟨2,2,32,254798012431044950305233523703960⟩,⟨1,1,34,256065665449350791550891679809689⟩])))
 (.cut 2 41
 (.pay (.excess 30
 (.choose ⟨0,1,1,26,26⟩ [⟨3,3,26,54508983063379158245674763419682⟩,⟨1,1,32,54509027793631025371974115262617⟩,⟨0,0,36,117891618251333476178268045443277⟩])
 (.choose ⟨0,3,4,25,25⟩ [⟨4,4,24,54508983063379158245674763419682⟩,⟨3,3,30,54509027793634483996849959075992⟩,⟨2,2,32,256065665449350791550891679809689⟩,⟨1,1,34,263671576304049113032743928725709⟩])))
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,117891618251376134273938498781389⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,117891618251333476178268045443277⟩,⟨0,0,36,267474531731553918176792135336145⟩])))))))

private theorem prooflllrrrrrrrrlrll : Covers startlllrrrrrrrrlrll :=
  Surge.covers (g := triallllrrrrrrrrlrll) Level1.valid (by decide +kernel)

private def startlllrrrrrrrrlrlr : Start := ⟨33,37,28,33,30,47,27,33⟩

private def triallllrrrrrrrrlrlr : Guide :=
  (.cut 2 37
 (.pay (.excess 30
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,34,256065665449350791550891679809689⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨4,4,26,54508983063413745890812969877541⟩,⟨3,3,30,54509027793632178151641595248838⟩,⟨2,2,32,254798012431046103226738130550936⟩,⟨1,1,34,256065665449350791550891679809689⟩])))
 (.cut 1 31
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,54509027793634484136487808925901⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,34,117891618251376134273938498781389⟩])))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,267474531731553918176792135336145⟩]))))

private theorem prooflllrrrrrrrrlrlr : Covers startlllrrrrrrrrlrlr :=
  Surge.covers (g := triallllrrrrrrrrlrlr) Level1.valid (by decide +kernel)

private theorem prooflllrrrrrrrrlrl : Covers startlllrrrrrrrrlrl :=
  Surge.join 3 26 prooflllrrrrrrrrlrll prooflllrrrrrrrrlrlr (by decide +kernel)

private def startlllrrrrrrrrlrr : Start := ⟨38,42,28,33,30,47,20,33⟩

private def triallllrrrrrrrrlrr : Guide :=
  (.cut 2 31
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,10634092708447151835398450223355265195⟩]))
 (.cut 3 26
 (.cut 1 30
 (.cut 2 37
 (.pay (.choose ⟨0,1,0,26,26⟩ [⟨0,0,36,10634080031820256921567311356871311573⟩]))
 (.pay (.excess 28
 (.choose ⟨0,5,4,30,30⟩ [⟨2,2,28,10633878475298658283398172117301198882⟩,⟨0,0,34,57156858327779176315768871164953231535⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,10633878475307120764135624055141171375⟩,⟨0,0,36,10633941857904832111431995483419050159⟩]))))
 (.cut 2 41
 (.pay (.excess 30
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,10633878475515056028167770365327573167⟩,⟨0,0,36,10633941857904832111432031767302766767⟩])
 (.choose ⟨0,3,4,25,25⟩ [⟨4,4,24,10633878475298658283398172117301198882⟩,⟨3,3,30,10633878475298658283398172117321122005⟩,⟨2,2,32,10634080031820256921567311356871311573⟩,⟨1,1,34,10634087637864093686019017321356460207⟩])))
 (.pay (.choose ⟨0,5,4,30,30⟩ [⟨4,4,28,10633878475298658306456602209438138543⟩,⟨1,1,30,10633941857904832111431995483419050159⟩,⟨0,0,36,10633951999253496068296210447063843032⟩]))))
 (.cut 2 43
 (.pay (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,10633941858045067439637881484371558575⟩,⟨0,0,36,10634102849676132153414603183878045872⟩]))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,10633951999253496068296210447063843032⟩])))))

private theorem prooflllrrrrrrrrlrr : Covers startlllrrrrrrrrlrr :=
  Surge.covers (g := triallllrrrrrrrrlrr) Level1.valid (by decide +kernel)

private theorem prooflllrrrrrrrrlr : Covers startlllrrrrrrrrlr :=
  Surge.join 0 37 prooflllrrrrrrrrlrl prooflllrrrrrrrrlrr (by decide +kernel)

private theorem prooflllrrrrrrrrl : Covers startlllrrrrrrrrl :=
  Surge.join 1 27 prooflllrrrrrrrrll prooflllrrrrrrrrlr (by decide +kernel)

private def startlllrrrrrrrrr : Start := ⟨33,42,26,33,48,64,20,33⟩

private def triallllrrrrrrrrr : Guide :=
  (.cut 1 27
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,57156858327779176169347700441871286272⟩]))
 (.cut 0 37
 (.cut 3 26
 (.cut 1 30
 (.cut 2 56
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,54509027793634484136487935803597⟩,⟨0,0,36,54509027793634484136488013398198⟩])
 (.choose ⟨0,5,4,30,30⟩ [⟨3,3,28,54509027793634483986954354426025⟩,⟨1,1,32,54509027793634484136487935803597⟩,⟨0,0,36,280151049823094408338050914451638⟩])))
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,54509027793634484136487825703134⟩])
 (.choose ⟨0,2,3,27,26⟩ [⟨3,4,24,54509027793634483986954354426025⟩,⟨2,3,28,54509027793634484136487935803574⟩,⟨1,1,32,54509027793634484136487825703134⟩,⟨0,0,36,285221655850784784787925265023199⟩]))))
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,54509027793634484136487935803614⟩])
 (.pop 34
 (.excess 30
 (.choose ⟨0,2,3,27,26⟩ [⟨3,4,24,54509027793634483986954354426025⟩,⟨2,3,28,54509027793634484136487935803573⟩,⟨1,1,32,54509027793634484136487935803614⟩,⟨0,0,36,130568283831866617520012209946842⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,26,54509029002560303601583386525865⟩,⟨3,3,28,54509027793634484136487935803573⟩,⟨2,2,32,131835714407556477627786831331538⟩,⟨1,1,34,128032832724608526263307601969375⟩,⟨0,0,36,130568283831866617520012209946842⟩]))
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,26,54508986690303038120647341375657⟩,⟨3,3,28,54509027793780905167573005369551⟩,⟨2,2,32,131835714407556477627786921509086⟩,⟨1,1,34,128032832724608526402945577648351⟩,⟨0,0,36,285221659477773228267155841089764⟩])))))
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,54509027793634484136487825703135⟩])
 (.pop 34
 (.excess 30
 (.choose ⟨0,3,4,28,28⟩ [⟨3,4,24,54508983063379158245674763419817⟩,⟨2,3,28,54509027793634484136487802634421⟩,⟨1,2,30,54509027793634484136487802634450⟩,⟨1,1,34,128032762606871789423296812941535⟩,⟨0,0,36,130568283831866617520012209946842⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,26,54508983063379158245674747691177⟩,⟨3,3,28,54509027793634484136487802634421⟩,⟨2,2,32,131835714407556477627786721231058⟩,⟨1,1,34,128032832724608526263307601969375⟩,⟨0,0,36,130568283831866617520012209946842⟩]))
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,26,54508986690303038120647341375503⟩,⟨3,3,28,54509027793634484136487825703119⟩,⟨2,2,32,131835714407556477627786922557663⟩,⟨1,1,34,128032985049261797936381545152735⟩,⟨0,0,36,285221659477773228357315795615940⟩])))))
 (.cut 2 60
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,57156858327779176169347840079867936954⟩])
 (.choose ⟨0,4,3,29,29⟩ [⟨3,3,30,10633878475307120617714443436474499247⟩,⟨2,2,32,10634104117113961242548059383226433722⟩,⟨1,1,34,10633955802218594937000175857903337658⟩,⟨0,0,36,134252155607250672248350267053135888600⟩])))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,77095353056159561403613114212324212932⟩])))))

private theorem prooflllrrrrrrrrr : Covers startlllrrrrrrrrr :=
  Surge.covers (g := triallllrrrrrrrrr) Level1.valid (by decide +kernel)

private theorem prooflllrrrrrrrr : Covers startlllrrrrrrrr :=
  Surge.join 2 47 prooflllrrrrrrrrl prooflllrrrrrrrrr (by decide +kernel)

private theorem prooflllrrrrrrr : Covers startlllrrrrrrr :=
  Surge.join 2 29 prooflllrrrrrrrl prooflllrrrrrrrr (by decide +kernel)

private theorem prooflllrrrrrr : Covers startlllrrrrrr :=
  Surge.join 2 28 prooflllrrrrrrl prooflllrrrrrrr (by decide +kernel)

private theorem prooflllrrrrr : Covers startlllrrrrr :=
  Surge.join 1 25 prooflllrrrrrl prooflllrrrrrr (by decide +kernel)

private theorem prooflllrrrr : Covers startlllrrrr :=
  Surge.join 3 19 prooflllrrrrl prooflllrrrrr (by decide +kernel)

private theorem prooflllrrr : Covers startlllrrr :=
  Surge.join 2 25 prooflllrrrl prooflllrrrr (by decide +kernel)

private theorem prooflllrr : Covers startlllrr :=
  Surge.join 0 32 prooflllrrl prooflllrrr (by decide +kernel)

private theorem prooflllr : Covers startlllr :=
  Surge.join 0 21 prooflllrl prooflllrr (by decide +kernel)

private theorem prooflll : Covers startlll :=
  Surge.join 1 24 proofllll prooflllr (by decide +kernel)

private def startllr : Start := ⟨21,42,16,33,65,113,4,33⟩

private def startllrl : Start := ⟨21,42,16,21,65,113,4,33⟩

private def trialllrl : Guide :=
  (.pay (.pop 28
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,180775179827394603665583953317522833544⟩])))

private theorem proofllrl : Covers startllrl :=
  Surge.covers (g := trialllrl) Level1.valid (by decide +kernel)

private def startllrr : Start := ⟨21,42,22,33,65,113,4,33⟩

private def startllrrl : Start := ⟨21,42,22,25,65,113,5,33⟩

private def trialllrrl : Guide :=
  (.pay (.excess 22
 (.choose ⟨0,1,4,29,29⟩ [⟨0,0,18,180775179827394603822381277944196628616⟩])
 (.choose ⟨0,1,5,25,25⟩ [⟨1,1,20,57156858327779176208547021702944522376⟩])))

private theorem proofllrrl : Covers startllrrl :=
  Surge.covers (g := trialllrrl) Level1.valid (by decide +kernel)

private def startllrrr : Start := ⟨21,42,26,33,65,113,5,33⟩

private def startllrrrl : Start := ⟨21,42,26,27,65,113,6,33⟩

private def trialllrrrl : Guide :=
  (.pay (.excess 22
 (.choose ⟨0,1,4,29,29⟩ [⟨0,0,18,57156858327779176208547021702944522376⟩])
 (.pop 26
 (.choose ⟨0,1,5,25,25⟩ [⟨1,1,20,45088811⟩])
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,57156858327779176315768768910478802944⟩]))))

private theorem proofllrrrl : Covers startllrrrl :=
  Surge.covers (g := trialllrrrl) Level1.valid (by decide +kernel)

private def startllrrrr : Start := ⟨21,42,28,33,65,113,6,33⟩

private def startllrrrrl : Start := ⟨21,21,28,33,65,113,6,33⟩

private def trialllrrrrl : Guide :=
  (.pay (.choose ⟨0,1,3,29,29⟩ [⟨0,0,18,0⟩]))

private theorem proofllrrrrl : Covers startllrrrrl :=
  Surge.covers (g := trialllrrrrl) Level1.valid (by decide +kernel)

private def startllrrrrr : Start := ⟨22,42,28,33,65,113,6,33⟩

private def startllrrrrrl : Start := ⟨22,32,28,33,65,113,6,33⟩

private def trialllrrrrrl : Guide :=
  (.cut 3 19
 (.cut 0 23
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩]))
 (.cut 2 70
 (.pay (.pop 31
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,9223379733436170240⟩,⟨0,0,20,66869458262313402368⟩])
 (.excess 28
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,9671414627375262226972672⟩,⟨0,0,20,70117709066873433806077952⟩])
 (.excess 30
 (.choose ⟨0,1,3,25,24⟩ [⟨2,2,22,70117709066873433815515283⟩,⟨1,1,34,70117772477556187227750443⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨3,5,22,9671413474455956652818579⟩,⟨2,4,24,70117704455187415390224552⟩,⟨2,2,28,70117772477556187227750443⟩])))))
 (.cut 3 10
 (.pay (.excess 22
 (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,58028538492751596620873809⟩])
 (.pop 31
 (.choose ⟨0,1,5,29,19⟩ [⟨0,0,22,55340381754762461234⟩])
 (.excess 30
 (.choose ⟨0,1,5,25,25⟩ [⟨2,5,20,58028490070137463613948135⟩,⟨1,1,22,58028496987632406362062891⟩])
 (.choose ⟨0,1,5,25,21⟩ [⟨2,5,20,58028490070137463613948135⟩,⟨2,2,24,58028496987632406452240427⟩])))))
 (.cut 0 31
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,55340381754710032384⟩]))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,93087337685998423546789888⟩]))))))
 (.cut 1 31
 (.pay (.excess 28
 (.choose ⟨0,1,4,29,29⟩ [⟨0,0,18,51983859819101031651868715⟩])
 (.choose ⟨0,1,4,25,25⟩ [⟨1,1,20,51983859819101031651868715⟩])))
 (.cut 2 81
 (.pay (.excess 28
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,51983859819101031651868715⟩])
 (.pop 26
 (.excess 30
 (.choose ⟨0,1,2,26,26⟩ [⟨1,1,22,47279045083179⟩,⟨0,0,36,47279045083368⟩])
 (.choose ⟨0,1,5,25,22⟩ [⟨2,2,20,47279045083179⟩,⟨1,1,34,47279045083369⟩]))
 (.choose ⟨0,1,2,26,26⟩ [⟨2,3,22,51983859819101031616217131⟩,⟨1,1,30,58028488917174177525399786⟩,⟨0,0,36,58028488917174177525399787⟩]))))
 (.cut 2 107
 (.pay (.excess 28
 (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,51983859819101031651868715⟩])
 (.pop 26
 (.excess 30
 (.choose ⟨0,1,4,25,25⟩ [⟨1,1,20,47279045083179⟩])
 (.choose ⟨0,1,5,25,23⟩ [⟨2,3,20,47279045083179⟩,⟨1,2,30,259484991619308⟩,⟨1,1,34,47279045083373⟩]))
 (.choose ⟨0,1,4,25,25⟩ [⟨2,5,20,51983859819101031651868715⟩,⟨1,1,24,58028488917174177525399790⟩]))))
 (.pay (.choose ⟨0,1,4,29,29⟩ [⟨0,0,18,288933320463781655353491693⟩]))))))

private theorem proofllrrrrrl : Covers startllrrrrrl :=
  Surge.covers (g := trialllrrrrrl) Level1.valid (by decide +kernel)

private def startllrrrrrr : Start := ⟨33,42,28,33,65,113,6,33⟩

private def trialllrrrrrr : Guide :=
  (.cut 3 6
 (.pay (.excess 28
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,20,63802998306703755680287906466319302656⟩])
 (.pop 41
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,20,97609156663914220420936557920256⟩])
 (.choose ⟨0,1,5,25,19⟩ [⟨2,2,22,102350619058020517592103972157790355456⟩]))))
 (.cut 3 20
 (.cut 2 89
 (.cut 0 37
 (.cut 3 13
 (.pay (.excess 24
 (.choose ⟨1,1,0,25,25⟩ [⟨1,5,18,172400646045107463517745927159808⟩,⟨0,0,20,97609189304950549197547469012992⟩])
 (.pop 34
 (.pop 33
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,20,97609189304950549244826371489792⟩])
 (.excess 28
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,20,97609189304950549244826326401024⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,20,97609189304950549244826326401024⟩])))
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,20,97609189304950549347080907784192⟩]))))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,97609189304950549347080907784192⟩])))
 (.cut 0 41
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,97609156663914220420936557920256⟩]))
 (.cut 1 29
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,20,63802998306703755680287906466461908992⟩]))
 (.cut 2 80
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,63803007180498533637053786132978860272⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨2,4,22,77095287138107116006931787546187792384⟩,⟨1,3,26,63803007180432042633964633196461031424⟩,⟨0,2,28,63803007180441714069344587845196578816⟩,⟨0,0,32,63803007180498533637053786132978860032⟩])))
 (.pay (.choose ⟨0,2,1,29,29⟩ [⟨1,2,30,326990150345907040773340811570219843827⟩,⟨0,0,32,313697870388071180231777266402158706935⟩]))))))
 (.cut 0 41
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,97609156663914220420936557920256⟩]))
 (.pay (.excess 30
 (.choose ⟨0,1,0,29,27⟩ [⟨0,3,24,63803007180493697938387013634711617779⟩,⟨0,0,28,63803007180508205048222389184808091891⟩])
 (.choose ⟨0,1,1,27,27⟩ [⟨1,2,24,63803007180493697938387013634711617779⟩,⟨0,0,32,313697870388074807013847796308110213371⟩])))))
 (.cut 1 29
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,57156858327779176315768871164917579776⟩]))
 (.cut 2 85
 (.pay (.excess 28
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,57156858327779176169347840079848013824⟩])
 (.choose ⟨0,3,2,31,31⟩ [⟨5,5,26,77095278264552914262904796450471804947⟩,⟨2,3,28,63803239160317798897453159754878681318⟩,⟨1,2,30,63803237892923491225447828272136061158⟩,⟨0,1,32,342941149966673848320850979103641174272⟩,⟨0,0,36,345599608493544880523117396217614565623⟩])))
 (.cut 2 110
 (.pay (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,317685793961389371001986608963370615031⟩,⟨0,0,28,317685791426073663437998135990132146427⟩]))
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,315027335434503831692190663706571440128⟩])))))))

private theorem proofllrrrrrr : Covers startllrrrrrr :=
  Surge.covers (g := trialllrrrrrr) Level1.valid (by decide +kernel)

private theorem proofllrrrrr : Covers startllrrrrr :=
  Surge.join 0 32 proofllrrrrrl proofllrrrrrr (by decide +kernel)

private theorem proofllrrrr : Covers startllrrrr :=
  Surge.join 0 21 proofllrrrrl proofllrrrrr (by decide +kernel)

private theorem proofllrrr : Covers startllrrr :=
  Surge.join 1 27 proofllrrrl proofllrrrr (by decide +kernel)

private theorem proofllrr : Covers startllrr :=
  Surge.join 1 25 proofllrrl proofllrrr (by decide +kernel)

private theorem proofllr : Covers startllr :=
  Surge.join 1 21 proofllrl proofllrr (by decide +kernel)

private theorem proofll : Covers startll :=
  Surge.join 2 64 prooflll proofllr (by decide +kernel)

private def startlr : Start := ⟨21,42,34,51,16,113,4,42⟩

private def startlrl : Start := ⟨21,21,34,51,34,113,7,42⟩

private def triallrl : Guide :=
  (.pay (.choose ⟨0,1,3,29,29⟩ [⟨0,0,18,0⟩]))

private theorem prooflrl : Covers startlrl :=
  Surge.covers (g := triallrl) Level1.valid (by decide +kernel)

private def startlrr : Start := ⟨22,42,34,51,34,113,7,42⟩

private def startlrrl : Start := ⟨22,42,34,51,34,73,7,42⟩

private def startlrrll : Start := ⟨22,42,34,51,34,73,7,24⟩

private def startlrrlll : Start := ⟨22,42,34,42,34,73,7,24⟩

private def startlrrllll : Start := ⟨22,32,34,42,34,73,7,24⟩

private def startlrrlllll : Start := ⟨22,32,34,42,34,53,7,24⟩

private def startlrrllllll : Start := ⟨22,22,34,42,34,53,7,24⟩

private def triallrrllllll : Guide :=
  (.pay (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,58⟩]))

private theorem prooflrrllllll : Covers startlrrllllll :=
  Surge.covers (g := triallrrllllll) Level1.valid (by decide +kernel)

private def startlrrlllllr : Start := ⟨23,32,34,42,34,53,7,24⟩

private def startlrrlllllrl : Start := ⟨23,32,34,42,34,53,7,7⟩

private def triallrrlllllrl : Guide :=
  (.pay (.excess 26
 (.choose ⟨0,1,1,27,27⟩ [⟨2,3,24,42312408298198039546298372⟩,⟨1,2,30,70117709066863538208768266⟩,⟨0,0,32,70117709066867936255279371⟩])
 (.pop 26
 (.excess 32
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,76965887344710⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,2,24,4398046511104⟩,⟨0,0,32,76965813944320⟩]))
 (.choose ⟨0,1,5,25,13⟩ [⟨4,4,24,42312408298202437592809740⟩]))))

private theorem prooflrrlllllrl : Covers startlrrlllllrl :=
  Surge.covers (g := triallrrlllllrl) Level1.valid (by decide +kernel)

private def startlrrlllllrr : Start := ⟨23,32,34,42,34,53,8,24⟩

private def startlrrlllllrrl : Start := ⟨23,32,34,38,34,53,8,24⟩

private def startlrrlllllrrll : Start := ⟨23,32,34,38,34,53,8,16⟩

private def triallrrlllllrrll : Guide :=
  (.cut 0 23
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩]))
 (.cut 2 36
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,42312405992359428381212805⟩])
 (.pop 25
 (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,2199023255552⟩,⟨0,0,30,6597069766656⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,2,26,2199023255552⟩,⟨0,0,34,71468255805440⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,21760667058910732412256256⟩,⟨3,3,28,9671412321532253018521600⟩,⟨2,2,32,9671561048406347435999232⟩,⟨0,0,34,70117772477630954025779200⟩]))))
 (.cut 3 10
 (.pay (.excess 28
 (.choose ⟨0,1,0,28,27⟩ [⟨0,0,28,9671413474452658114789432⟩])
 (.excess 30
 (.choose ⟨2,1,0,25,25⟩ [⟨1,3,22,9671414627375262226972672⟩,⟨0,0,28,70117704455184116843806720⟩])
 (.pop 24
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,8796168519752⟩])
 (.excess 34
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,9671411168607449878888448⟩,⟨2,3,28,70117704455184116902526976⟩,⟨0,0,30,70118007673539828503281664⟩])
 (.pop 31
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,9223379733436170240⟩,⟨2,3,28,9223378633924542464⟩,⟨0,0,30,66869743035824996352⟩])
 (.choose ⟨1,0,0,25,25⟩ [⟨0,2,28,70117763254235827432062976⟩,⟨0,0,32,70117780548051799490166784⟩])))))))
 (.cut 2 43
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,42312453262141117261938731⟩])
 (.excess 30
 (.choose ⟨1,1,0,25,25⟩ [⟨2,4,22,9671408862764440665194496⟩,⟨0,0,26,70117704455185216361725952⟩])
 (.pop 24
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,38482982469704⟩])
 (.excess 34
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,9671408862764440665194496⟩,⟨2,3,26,70117704455185216361725952⟩,⟨0,0,30,70117772477630954018439168⟩])
 (.pop 31
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,20752594779504640000⟩,⟨2,3,26,40352259258309410816⟩,⟨0,0,30,9223456699250114560⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,4,26,70117704455184116843806720⟩,⟨0,0,30,70117780548081486221279232⟩])))))))
 (.cut 3 14
 (.pay (.excess 28
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,42312411756970249944039424⟩])
 (.pop 29
 (.pop 25
 (.pop 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,38482906972160⟩])
 (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨2,5,20,4398046511104⟩,⟨0,0,22,6597069766656⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,4,22,6597069766656⟩,⟨0,0,26,47278999994368⟩])))
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,10995254689792⟩,⟨2,4,24,6597226004480⟩,⟨0,0,26,84662447767552⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,70117704455184116881555456⟩,⟨0,0,26,70117772477630954025779200⟩]))))
 (.pay (.excess 28
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,42312411756970249944039424⟩])
 (.pop 27
 (.excess 36
 (.choose ⟨0,1,3,25,23⟩ [⟨2,2,22,10995161366605⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,5,20,6597069766656⟩,⟨0,0,22,84662395338752⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,22,70117772477630954256465920⟩])))))))))

private theorem prooflrrlllllrrll : Covers startlrrlllllrrll :=
  Surge.covers (g := triallrrlllllrrll) Level1.valid (by decide +kernel)

private def startlrrlllllrrlr : Start := ⟨23,32,34,38,34,53,17,24⟩

private def startlrrlllllrrlrl : Start := ⟨23,27,34,38,34,53,17,24⟩

private def startlrrlllllrrlrll : Start := ⟨23,27,34,38,34,43,17,24⟩

private def startlrrlllllrrlrlll : Start := ⟨23,27,34,38,34,43,17,18⟩

private def triallrrlllllrrlrlll : Guide :=
  (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,4398046511104⟩])
 (.pop 24
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,38482975129672⟩])
 (.excess 36
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,2199029547008⟩,⟨0,0,28,84662476079104⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,2199023255552⟩,⟨0,0,28,84662395338752⟩])))))

private theorem prooflrrlllllrrlrlll : Covers startlrrlllllrrlrlll :=
  Surge.covers (g := triallrrlllllrrlrlll) Level1.valid (by decide +kernel)

private def startlrrlllllrrlrllr : Start := ⟨23,27,34,38,34,43,19,24⟩

private def startlrrlllllrrlrllrl : Start := ⟨23,27,34,38,34,43,19,20⟩

private def triallrrlllllrrlrllrl : Guide :=
  (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,4398046511104⟩])
 (.pop 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,8796093022208⟩])
 (.excess 34
 (.choose ⟨1,1,0,25,25⟩ [⟨2,4,22,2199029547008⟩,⟨0,0,26,84662476079104⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,2199029547008⟩,⟨0,0,26,84662476079104⟩])))))

private theorem prooflrrlllllrrlrllrl : Covers startlrrlllllrrlrllrl :=
  Surge.covers (g := triallrrlllllrrlrllrl) Level1.valid (by decide +kernel)

private def startlrrlllllrrlrllrr : Start := ⟨23,27,34,38,34,43,21,24⟩

private def startlrrlllllrrlrllrrl : Start := ⟨23,27,34,38,34,35,21,24⟩

private def triallrrlllllrrlrllrrl : Guide :=
  (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,5497563381960⟩,⟨0,0,36,47279045083338⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨3,3,24,5497563381803⟩,⟨2,2,32,5497563381960⟩])))

private theorem prooflrrlllllrrlrllrrl : Covers startlrrlllllrrlrllrrl :=
  Surge.covers (g := triallrrlllllrrlrllrrl) Level1.valid (by decide +kernel)

private def startlrrlllllrrlrllrrr : Start := ⟨23,27,34,38,36,43,21,24⟩

private def startlrrlllllrrlrllrrrl : Start := ⟨23,27,34,36,36,43,21,24⟩

private def triallrrlllllrrlrllrrrl : Guide :=
  (.cut 0 25
 (.cut 1 35
 (.cut 2 37
 (.pay (.excess 30
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,5242886⟩,⟨1,1,24,47279007334443⟩,⟨0,0,36,6597114855626⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,47279005237291⟩,⟨2,2,32,6597075009736⟩])))
 (.cut 2 41
 (.pay (.excess 28
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,94558045077547⟩])
 (.excess 32
 (.choose ⟨0,2,3,25,25⟩ [⟨2,2,24,94558007328811⟩,⟨1,1,34,6597114855632⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,94558007328811⟩,⟨2,2,32,6597114855626⟩]))))
 (.pay (.excess 30
 (.choose ⟨0,1,3,26,26⟩ [⟨1,1,20,47279007334443⟩,⟨0,0,36,6597114855517⟩])
 (.excess 32
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,94558045077547⟩,⟨1,1,34,6597114855517⟩,⟨0,0,36,6597114855644⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,94558007328811⟩,⟨2,2,32,6597114855632⟩]))))))
 (.cut 0 23
 (.pay (.excess 30
 (.choose ⟨0,1,3,26,26⟩ [⟨1,1,20,8388651⟩,⟨0,0,36,8388814⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,8388879⟩,⟨0,0,34,8388814⟩])))
 (.cut 2 39
 (.cut 3 22
 (.pay (.excess 32
 (.choose ⟨0,1,2,26,26⟩ [⟨2,3,22,94558046126123⟩,⟨1,1,30,6597076058203⟩,⟨0,0,36,6597167284444⟩])
 (.excess 34
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,22,47279045083136⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨1,2,24,47279045083136⟩,⟨0,0,32,47279218098176⟩]))))
 (.cut 0 24
 (.cut 2 37
 (.cut 3 23
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,8796184248320⟩,⟨0,0,20,8796138110976⟩])
 (.excess 34
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,8796378235100⟩,⟨0,0,36,8796309029137⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,8796099313664⟩,⟨0,0,28,8796304834560⟩]))))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,8796309029084⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨3,3,26,8796138111067⟩,⟨2,2,32,8796309029084⟩]))))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,8796309029084⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨3,3,26,8796302737499⟩,⟨2,2,32,8796309029084⟩,⟨1,1,34,8796309029137⟩]))))
 (.cut 2 38
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,5497647267840⟩,⟨0,0,20,47279045083136⟩])
 (.excess 34
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,6597114855698⟩,⟨0,0,36,6597114855699⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨1,3,22,47279045083136⟩,⟨0,0,28,47279095414784⟩]))))
 (.pay (.excess 34
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,47279045083136⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨3,3,26,6597114855623⟩,⟨2,2,32,6597114855698⟩]))))))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,6597167284444⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,94558046126123⟩,⟨3,3,26,6597281579099⟩,⟨2,2,32,6597167284444⟩]))))))
 (.cut 1 35
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,47279006286100⟩,⟨0,0,36,47279099609184⟩])
 (.pop 26
 (.excess 32
 (.choose ⟨0,2,3,25,25⟩ [⟨2,2,24,7696590831659⟩,⟨1,1,34,47279161475348⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,7696590831659⟩,⟨2,2,32,47279045083412⟩]))
 (.choose ⟨0,1,3,25,23⟩ [⟨2,2,22,7696587686165⟩]))))
 (.cut 2 41
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,5497701793792⟩,⟨0,0,20,7696626483200⟩])
 (.excess 34
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,47279161475292⟩,⟨0,0,36,47279161475347⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨1,3,22,6597114855424⟩,⟨0,2,28,222101444231168⟩,⟨0,0,32,47279161475072⟩]))))
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,47279099609363⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,47279161475347⟩,⟨0,0,36,47279238021398⟩]))))))

private theorem prooflrrlllllrrlrllrrrl : Covers startlrrlllllrrlrllrrrl :=
  Surge.covers (g := triallrrlllllrrlrllrrrl) Level1.valid (by decide +kernel)

private def startlrrlllllrrlrllrrrr : Start := ⟨23,27,37,38,36,43,21,24⟩

private def triallrrlllllrrlrllrrrr : Guide :=
  (.cut 0 23
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,8388814⟩]))
 (.cut 0 25
 (.cut 2 40
 (.cut 3 21
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,6597076058266⟩])
 (.pop 24
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,18,63771742568448⟩])
 (.excess 36
 (.choose ⟨1,1,0,25,25⟩ [⟨1,3,22,47279045083136⟩,⟨0,2,28,47279095414784⟩,⟨0,0,32,47279161475072⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,22,47278999994368⟩])))))
 (.cut 3 23
 (.pay (.excess 34
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,6597114855424⟩])
 (.excess 36
 (.choose ⟨0,3,4,25,24⟩ [⟨3,3,26,6597281579099⟩,⟨2,2,32,6597167284444⟩])
 (.pop 24
 (.choose ⟨1,1,0,25,25⟩ [⟨2,4,22,8796138110976⟩,⟨0,2,26,8796378234880⟩,⟨0,0,32,8796309028864⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,47279045083136⟩,⟨1,2,26,47279095414784⟩,⟨0,0,32,47279230681088⟩])))))
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,6597167284497⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,4,24,6597279481947⟩,⟨3,3,30,6597167284444⟩,⟨2,2,32,6597167284497⟩])))))
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,6597167284497⟩])
 (.excess 36
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,32,6597167284497⟩,⟨0,0,36,47279097512214⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,4,24,6597281579099⟩,⟨3,3,30,6597167284444⟩,⟨2,2,32,6597167284497⟩])))))
 (.cut 2 41
 (.pay (.excess 34
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,6597114855424⟩])
 (.excess 36
 (.choose ⟨1,1,0,25,25⟩ [⟨1,3,22,6597114855424⟩,⟨0,0,28,47279161475072⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,5497701793792⟩,⟨1,2,26,222101444231168⟩,⟨0,0,32,47279230681088⟩]))))
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,47279099609363⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨4,4,26,47279161475348⟩,⟨2,2,30,47279161475347⟩,⟨1,1,34,47279161475350⟩]))))))

private theorem prooflrrlllllrrlrllrrrr : Covers startlrrlllllrrlrllrrrr :=
  Surge.covers (g := triallrrlllllrrlrllrrrr) Level1.valid (by decide +kernel)

private theorem prooflrrlllllrrlrllrrr : Covers startlrrlllllrrlrllrrr :=
  Surge.join 1 36 prooflrrlllllrrlrllrrrl prooflrrlllllrrlrllrrrr (by decide +kernel)

private theorem prooflrrlllllrrlrllrr : Covers startlrrlllllrrlrllrr :=
  Surge.join 2 35 prooflrrlllllrrlrllrrl prooflrrlllllrrlrllrrr (by decide +kernel)

private theorem prooflrrlllllrrlrllr : Covers startlrrlllllrrlrllr :=
  Surge.join 3 20 prooflrrlllllrrlrllrl prooflrrlllllrrlrllrr (by decide +kernel)

private theorem prooflrrlllllrrlrll : Covers startlrrlllllrrlrll :=
  Surge.join 3 18 prooflrrlllllrrlrlll prooflrrlllllrrlrllr (by decide +kernel)

private def startlrrlllllrrlrlr : Start := ⟨23,27,34,38,44,53,17,24⟩

private def triallrrlllllrrlrlr : Guide :=
  (.cut 3 17
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,10995116277760⟩])
 (.excess 36
 (.choose ⟨0,1,3,25,23⟩ [⟨2,2,22,10995197018189⟩])
 (.choose ⟨0,1,5,25,17⟩ [⟨3,3,22,10995197018189⟩]))))
 (.cut 3 20
 (.pay (.excess 34
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,6597069766656⟩])
 (.excess 36
 (.choose ⟨0,1,3,25,23⟩ [⟨2,2,22,84662476079181⟩])
 (.pop 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,63771674411008⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,20,84662476079104⟩])))))
 (.cut 1 36
 (.cut 0 25
 (.cut 2 48
 (.cut 0 23
 (.pay (.excess 30
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,30,8388651⟩,⟨0,0,32,8388814⟩])
 (.choose ⟨0,2,1,29,28⟩ [⟨0,0,32,8388814⟩])))
 (.cut 1 35
 (.cut 2 45
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,6597076058205⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨3,3,24,94558046126123⟩,⟨2,2,32,6597076058205⟩,⟨1,1,34,6597167284444⟩])))
 (.pay (.excess 30
 (.choose ⟨0,3,1,31,31⟩ [⟨0,0,30,47279006285917⟩])
 (.pop 24
 (.excess 32
 (.choose ⟨0,5,4,30,30⟩ [⟨4,4,28,3145771⟩,⟨1,1,30,8796099313757⟩,⟨0,0,36,8796385575013⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨3,3,24,8796139159595⟩,⟨2,2,32,8796099313757⟩,⟨1,1,34,8796309029075⟩]))
 (.choose ⟨0,4,3,29,29⟩ [⟨2,2,30,6597114855519⟩,⟨1,1,34,6597114855635⟩,⟨0,0,36,47279045083416⟩])))))
 (.pay (.excess 32
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,30,6597076058205⟩,⟨0,1,32,6597167284435⟩,⟨0,0,36,47279097512161⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,94558046126123⟩,⟨3,4,26,6597076058266⟩,⟨3,3,30,6597076058205⟩,⟨2,2,32,6597167284435⟩,⟨1,1,34,6597167284505⟩])))))
 (.cut 1 35
 (.pay (.excess 30
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,47279045083229⟩,⟨0,0,32,47279045083357⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,26,45088774⟩,⟨2,2,28,47279045083229⟩,⟨1,1,34,47279045083237⟩,⟨0,0,36,47279045083361⟩])))
 (.pay (.excess 32
 (.choose ⟨0,1,1,27,27⟩ [⟨4,5,24,45088774⟩,⟨1,2,26,47279045083229⟩,⟨0,0,32,47279045083237⟩])
 (.excess 34
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,47279045083229⟩,⟨0,0,34,47279045083361⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,94558045077547⟩,⟨3,3,26,47279045083229⟩,⟨2,2,32,47279045083237⟩,⟨1,1,34,47279045083361⟩]))))))
 (.cut 1 35
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,6597114855424⟩]))
 (.cut 2 51
 (.pay (.excess 34
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,6597114855424⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,47279009431828⟩,⟨3,4,26,47279006285920⟩,⟨2,2,30,47279099609370⟩,⟨1,1,34,47279238021403⟩])))
 (.pay (.choose ⟨0,3,1,31,31⟩ [⟨1,2,30,47279238021403⟩,⟨0,1,32,47279238021404⟩,⟨0,0,36,47279238021405⟩])))))
 (.cut 3 21
 (.pay (.excess 34
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,6597114855424⟩])
 (.pop 24
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,63771742568448⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,47278999994368⟩]))))
 (.cut 1 37
 (.pay (.excess 32
 (.choose ⟨0,1,1,27,27⟩ [⟨4,5,24,45088774⟩,⟨1,2,26,47279045083229⟩,⟨0,0,32,47279045083237⟩])
 (.excess 34
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,47279045083229⟩,⟨0,0,34,47279045083361⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,47279045083179⟩,⟨3,3,26,47279045083229⟩,⟨2,2,32,47279045083237⟩,⟨1,1,34,47279045083361⟩]))))
 (.cut 2 47
 (.pay (.excess 34
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,30,47279045083347⟩,⟨0,0,32,47279045083417⟩])
 (.choose ⟨0,3,4,25,25⟩ [⟨4,4,24,47279045083344⟩,⟨2,2,30,47279045083422⟩,⟨1,1,34,47279097512214⟩])))
 (.pay (.excess 34
 (.choose ⟨0,1,1,27,27⟩ [⟨2,3,24,47279045083229⟩,⟨0,0,30,47279045083361⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,47279045083229⟩,⟨3,4,26,47279045083347⟩,⟨2,2,30,47279045083361⟩,⟨1,1,34,47279109046559⟩])))))))))

private theorem prooflrrlllllrrlrlr : Covers startlrrlllllrrlrlr :=
  Surge.covers (g := triallrrlllllrrlrlr) Level1.valid (by decide +kernel)

private theorem prooflrrlllllrrlrl : Covers startlrrlllllrrlrl :=
  Surge.join 2 43 prooflrrlllllrrlrll prooflrrlllllrrlrlr (by decide +kernel)

private def startlrrlllllrrlrr : Start := ⟨28,32,34,38,34,53,17,24⟩

private def triallrrlllllrrlrr : Guide :=
  (.cut 2 39
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,9671456132549428118552675⟩])
 (.excess 34
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,9671412321527854973059072⟩,⟨0,0,24,70117747113279787342233600⟩])
 (.pop 29
 (.excess 36
 (.choose ⟨2,1,0,25,25⟩ [⟨1,4,20,6597069766656⟩,⟨0,0,24,47278999994368⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,24,47278999994368⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨2,2,26,70117747113279787364253696⟩,⟨1,1,34,328828055825370345170272256⟩,⟨0,0,36,21760977194838352902225920⟩])))))
 (.cut 3 21
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,70117747113280887091888307⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,20,70117772477593570861121536⟩])))
 (.cut 2 51
 (.pay (.excess 34
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,70117747113279787297144832⟩])
 (.pop 31
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,66869494546197118976⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,70117804759355017943580961⟩,⟨1,1,34,70117804759395699875905827⟩,⟨0,0,36,337290625337628604359508261⟩]))))
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,70117747113279787542511842⟩])
 (.choose ⟨0,4,3,29,29⟩ [⟨2,2,30,70117747113279787542511910⟩,⟨0,0,34,337290644937294182606700839⟩]))))))

private theorem prooflrrlllllrrlrr : Covers startlrrlllllrrlrr :=
  Surge.covers (g := triallrrlllllrrlrr) Level1.valid (by decide +kernel)

private theorem prooflrrlllllrrlr : Covers startlrrlllllrrlr :=
  Surge.join 0 27 prooflrrlllllrrlrl prooflrrlllllrrlrr (by decide +kernel)

private theorem prooflrrlllllrrl : Covers startlrrlllllrrl :=
  Surge.join 3 16 prooflrrlllllrrll prooflrrlllllrrlr (by decide +kernel)

private def startlrrlllllrrr : Start := ⟨23,32,39,42,34,53,8,24⟩

private def startlrrlllllrrrl : Start := ⟨23,32,39,42,39,53,8,15⟩

private def triallrrlllllrrrl : Guide :=
  (.pay (.excess 28
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,42312411756970249944039424⟩])
 (.pop 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,63771674411008⟩])
 (.excess 32
 (.choose ⟨1,1,0,25,25⟩ [⟨1,4,20,70117704455185216361725952⟩,⟨0,0,24,70117772477630954025779200⟩])
 (.excess 36
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,70117704455185216361725952⟩,⟨0,0,24,70117772477630954025779200⟩])
 (.pop 29
 (.excess 38
 (.choose ⟨0,1,3,25,21⟩ [⟨3,3,24,10995168706610⟩])
 (.excess 40
 (.choose ⟨2,1,0,25,25⟩ [⟨3,5,22,6597069766656⟩,⟨0,0,24,84662395338752⟩])
 (.pop 25
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,24,71468331302912⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,24,84662395338752⟩]))))
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,24,70117772477630953973350400⟩])))))))

private theorem prooflrrlllllrrrl : Covers startlrrlllllrrrl :=
  Surge.covers (g := triallrrlllllrrrl) Level1.valid (by decide +kernel)

private def startlrrlllllrrrr : Start := ⟨23,32,39,42,39,53,16,24⟩

private def startlrrlllllrrrrl : Start := ⟨23,32,39,42,39,53,16,19⟩

private def triallrrlllllrrrrl : Guide :=
  (.pay (.excess 32
 (.choose ⟨0,1,1,27,27⟩ [⟨2,3,24,9671456132549428080803883⟩,⟨0,0,30,93087337686035806987223337⟩])
 (.pop 26
 (.pop 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,63771674411008⟩])
 (.excess 38
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,18,84662476079104⟩])
 (.pop 25
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,20,71468331302912⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,18,84662395338752⟩]))))
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,18,70117772477630953973350400⟩]))))

private theorem prooflrrlllllrrrrl : Covers startlrrlllllrrrrl :=
  Surge.covers (g := triallrrlllllrrrrl) Level1.valid (by decide +kernel)

private def startlrrlllllrrrrr : Start := ⟨23,32,39,42,39,53,20,24⟩

private def triallrrlllllrrrrr : Guide :=
  (.cut 3 20
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,70117772477630953973350400⟩]))
 (.cut 0 23
 (.pay (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,60817614⟩,⟨0,0,32,292552983⟩]))
 (.cut 2 39
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,70117747113279787342233873⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨4,4,26,9671413474679157510111447⟩,⟨3,3,30,9671456132549428118552874⟩,⟨2,2,32,70117747113279787342233873⟩])))
 (.cut 0 28
 (.cut 2 46
 (.cut 1 39
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,47279097512217⟩])
 (.choose ⟨0,3,4,25,25⟩ [⟨4,4,24,47279006285978⟩,⟨2,2,30,47279097512209⟩,⟨1,1,34,47279097512214⟩])))
 (.cut 2 41
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,47279097512214⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,5497603227802⟩,⟨3,3,28,47279097512209⟩,⟨2,2,32,47279097512214⟩])))
 (.cut 3 21
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,47279097512214⟩,⟨0,0,36,47279097512235⟩])
 (.excess 38
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,47279097512090⟩,⟨2,2,28,47279097512209⟩])
 (.pop 25
 (.pop 24
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,8796161179648⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,71468255805440⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,47279225438208⟩,⟨1,2,28,102254869741568⟩,⟨0,0,32,231997268033536⟩])))))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,47279097512235⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,47279097512156⟩,⟨3,4,26,47279097512209⟩,⟨2,2,30,47279097512214⟩])))
 (.cut 3 23
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,47279097512235⟩])
 (.excess 40
 (.choose ⟨0,4,5,25,25⟩ [⟨5,5,26,47279097512090⟩,⟨2,2,28,47279097512214⟩,⟨1,1,34,47279235924269⟩])
 (.pop 24
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,8796378234880⟩,⟨0,0,20,8796309028864⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,47279095414784⟩,⟨1,3,24,102254867644416⟩,⟨0,2,28,231997244964864⟩,⟨0,0,32,332052825112576⟩])))))
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,47279235924269⟩,⟨0,0,36,47279235924271⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,47279097512209⟩,⟨3,3,28,47279097512214⟩,⟨2,2,32,47279235924269⟩]))))))))
 (.cut 1 39
 (.pay (.excess 34
 (.choose ⟨0,3,2,31,31⟩ [⟨2,3,26,47279097512029⟩,⟨0,0,30,47279234875617⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,47279097512029⟩,⟨3,4,26,47279097512147⟩,⟨2,2,30,47279097512161⟩,⟨1,1,34,47279234875679⟩])))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,3,2,31,31⟩ [⟨5,5,26,47279097512217⟩,⟨1,2,28,47279097512161⟩,⟨0,0,32,47279234875679⟩])
 (.excess 38
 (.choose ⟨0,5,4,30,30⟩ [⟨2,2,28,47279097512161⟩,⟨1,1,34,47279234875679⟩,⟨0,0,36,47279235924271⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,47279097512147⟩,⟨3,4,26,47279097512217⟩,⟨2,2,30,47279097512235⟩]))))
 (.cut 2 48
 (.pay (.excess 36
 (.choose ⟨0,3,1,31,31⟩ [⟨0,0,30,47279097512235⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,47279097512209⟩,⟨3,3,26,47279097512214⟩,⟨2,2,32,47279235924269⟩])))
 (.pay (.excess 38
 (.choose ⟨0,3,2,31,31⟩ [⟨1,2,26,47279097512235⟩,⟨0,0,32,47279235924271⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,47279097512217⟩,⟨3,3,26,47279097512235⟩,⟨2,2,32,47279235924271⟩])))))))
 (.cut 1 41
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,70117747113279787537268962⟩])
 (.pop 29
 (.excess 38
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,47278999994368⟩])
 (.choose ⟨0,3,4,25,25⟩ [⟨4,5,24,7696648503584⟩,⟨3,3,28,6597388534064⟩,⟨2,2,32,247390356373809⟩,⟨1,1,34,47279228584231⟩]))
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,70118038802461134999781682⟩,⟨0,0,34,337290422423639506627330355⟩]))))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,337290422423736263650574644⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨1,3,22,337290625337683579953479680⟩,⟨0,0,28,337290625337828715478908928⟩]))))))))

private theorem prooflrrlllllrrrrr : Covers startlrrlllllrrrrr :=
  Surge.covers (g := triallrrlllllrrrrr) Level1.valid (by decide +kernel)

private theorem prooflrrlllllrrrr : Covers startlrrlllllrrrr :=
  Surge.join 3 19 prooflrrlllllrrrrl prooflrrlllllrrrrr (by decide +kernel)

private theorem prooflrrlllllrrr : Covers startlrrlllllrrr :=
  Surge.join 3 15 prooflrrlllllrrrl prooflrrlllllrrrr (by decide +kernel)

private theorem prooflrrlllllrr : Covers startlrrlllllrr :=
  Surge.join 1 38 prooflrrlllllrrl prooflrrlllllrrr (by decide +kernel)

private theorem prooflrrlllllr : Covers startlrrlllllr :=
  Surge.join 3 7 prooflrrlllllrl prooflrrlllllrr (by decide +kernel)

private theorem prooflrrlllll : Covers startlrrlllll :=
  Surge.join 0 22 prooflrrllllll prooflrrlllllr (by decide +kernel)

private def startlrrllllr : Start := ⟨22,32,34,42,54,73,7,24⟩

private def startlrrllllrl : Start := ⟨22,32,34,42,54,73,7,8⟩

private def triallrrllllrl : Guide :=
  (.pay (.excess 28
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,70117709066874533317705728⟩])
 (.excess 34
 (.choose ⟨0,1,5,25,16⟩ [⟨3,3,22,70117709066874533642764598⟩])
 (.pop 31
 (.choose ⟨0,1,5,25,12⟩ [⟨4,4,24,55340243216325673029⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,5,22,70118054943321517325287424⟩,⟨0,0,24,70117772477601267159400448⟩])))))

private theorem prooflrrllllrl : Covers startlrrllllrl :=
  Surge.covers (g := triallrrllllrl) Level1.valid (by decide +kernel)

private def startlrrllllrr : Start := ⟨22,32,34,42,54,73,9,24⟩

private def startlrrllllrrl : Start := ⟨22,22,34,42,54,73,9,24⟩

private def triallrrllllrrl : Guide :=
  (.pay (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,58⟩]))

private theorem prooflrrllllrrl : Covers startlrrllllrrl :=
  Surge.covers (g := triallrrllllrrl) Level1.valid (by decide +kernel)

private def startlrrllllrrr : Start := ⟨23,32,34,42,54,73,9,24⟩

private def startlrrllllrrrl : Start := ⟨23,32,34,42,54,73,9,9⟩

private def triallrrllllrrrl : Guide :=
  (.pay (.excess 28
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,70117709066874533317705728⟩])
 (.pop 26
 (.excess 38
 (.choose ⟨0,1,5,25,17⟩ [⟨3,3,22,151732685373517⟩])
 (.pop 25
 (.choose ⟨1,1,0,25,25⟩ [⟨2,5,20,75866374668288⟩,⟨0,0,22,71468400508928⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,5,20,75866302316544⟩,⟨0,0,22,151732604633088⟩])))
 (.choose ⟨2,1,0,25,25⟩ [⟨2,5,20,70117777089308176307716096⟩,⟨0,0,22,70117772477630953973350400⟩]))))

private theorem prooflrrllllrrrl : Covers startlrrllllrrrl :=
  Surge.covers (g := triallrrllllrrrl) Level1.valid (by decide +kernel)

private def startlrrllllrrrr : Start := ⟨23,32,34,42,54,73,10,24⟩

private def startlrrllllrrrrl : Start := ⟨23,32,34,42,54,73,10,10⟩

private def triallrrllllrrrrl : Guide :=
  (.pay (.excess 30
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,70117704455184116843806720⟩])
 (.pop 27
 (.excess 38
 (.choose ⟨0,1,5,25,17⟩ [⟨3,3,22,10995197018189⟩])
 (.excess 40
 (.choose ⟨0,1,5,25,13⟩ [⟨4,4,24,10995197018189⟩])
 (.pop 23
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,20,84662395338752⟩]))))
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,20,70117772477630953973350400⟩]))))

private theorem prooflrrllllrrrrl : Covers startlrrllllrrrrl :=
  Surge.covers (g := triallrrllllrrrrl) Level1.valid (by decide +kernel)

private def startlrrllllrrrrr : Start := ⟨23,32,34,42,54,73,11,24⟩

private def triallrrllllrrrrr : Guide :=
  (.cut 1 38
 (.cut 3 14
 (.pay (.excess 30
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,70117704455184116843806720⟩])
 (.pop 28
 (.excess 36
 (.choose ⟨0,1,5,25,19⟩ [⟨2,2,22,10995197018189⟩])
 (.choose ⟨0,1,5,25,17⟩ [⟨3,3,22,10995197018189⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,20,70117772477630954025779200⟩]))))
 (.cut 3 21
 (.pay (.excess 34
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,70117772477593570623094784⟩])
 (.pop 24
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,63771742568448⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,70117772477593570578006016⟩]))))
 (.cut 0 27
 (.cut 2 63
 (.cut 1 35
 (.pay (.excess 30
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,47279045083240⟩,⟨0,0,32,47279045083360⟩])
 (.choose ⟨0,5,3,35,35⟩ [⟨2,3,28,47279045083240⟩,⟨1,2,30,47279045083237⟩,⟨0,0,32,47279045083361⟩])))
 (.cut 1 37
 (.pay (.excess 32
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,47279045083237⟩,⟨0,0,32,47279045083361⟩])
 (.choose ⟨0,3,4,28,28⟩ [⟨3,4,24,47279045083357⟩,⟨2,3,28,47279045083237⟩,⟨1,2,30,47279045083361⟩,⟨0,0,34,47279316664607⟩])))
 (.pay (.excess 34
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,47279045083361⟩])
 (.choose ⟨0,2,3,27,26⟩ [⟨4,5,24,47279045083357⟩,⟨2,2,26,47279045083361⟩,⟨1,1,34,47279105900831⟩,⟨0,0,36,47279316664631⟩])))))
 (.cut 1 37
 (.pay (.excess 32
 (.choose ⟨0,3,2,34,34⟩ [⟨2,4,24,47279045083179⟩,⟨1,3,26,47279045083360⟩,⟨0,0,28,47279045083448⟩])
 (.choose ⟨0,1,1,27,27⟩ [⟨4,5,24,47279045083179⟩,⟨3,4,26,47279045083360⟩,⟨1,2,28,47279045083238⟩,⟨0,0,32,47279316664629⟩])))
 (.pay (.excess 36
 (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,47279244312863⟩,⟨0,0,28,47279316664629⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,47279045083361⟩,⟨1,1,26,47279316664629⟩])))))
 (.pay (.excess 34
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,70117747113320469227372544⟩])
 (.pop 31
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,66869494546197118976⟩])
 (.choose ⟨0,2,3,27,26⟩ [⟨4,5,24,70117704455187415384981817⟩,⟨3,4,26,70117747113283085877117242⟩,⟨2,2,28,70117747113320469472739643⟩,⟨0,0,34,70118057249205208715624764⟩])))))))
 (.cut 3 20
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,70117772477630953973350400⟩]))
 (.cut 0 23
 (.pay (.excess 8
 (.choose ⟨0,1,0,29,27⟩ [⟨0,0,24,0⟩])
 (.choose ⟨0,2,1,31,31⟩ [⟨1,3,26,60817511⟩,⟨0,0,28,60817725⟩])))
 (.cut 0 28
 (.cut 2 63
 (.cut 1 39
 (.pay (.excess 34
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,47279234875494⟩])
 (.choose ⟨0,2,3,27,26⟩ [⟨4,5,24,47279006286045⟩,⟨2,2,26,47279234875617⟩,⟨1,1,34,47279234875679⟩,⟨0,0,36,47279235924279⟩])))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,47279234875679⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨3,4,24,47279234875617⟩,⟨2,2,28,47279234875679⟩,⟨1,1,34,47279235924279⟩])))
 (.cut 2 59
 (.pay (.excess 38
 (.choose ⟨0,2,3,29,29⟩ [⟨2,4,22,47279234875617⟩,⟨1,2,26,47279234875679⟩,⟨0,0,32,47279235924279⟩])
 (.excess 40
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,47279234875679⟩,⟨1,1,34,47279235924279⟩,⟨0,0,36,259484980085054⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,47279097512161⟩,⟨3,3,26,47279234875679⟩,⟨2,2,32,47279235924279⟩]))))
 (.pay (.excess 38
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,47279235924279⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,4,22,47279234875679⟩,⟨2,2,28,47279235924279⟩]))))))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,4,1,37,37⟩ [⟨0,0,26,47279334490421⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,47279234875494⟩,⟨2,2,26,47279334490421⟩,⟨1,1,34,47279327150400⟩])))
 (.pay (.excess 38
 (.choose ⟨0,4,1,37,37⟩ [⟨1,3,26,47279234875701⟩,⟨0,0,28,47279327150400⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,47279234875679⟩,⟨2,2,26,47279327150391⟩,⟨1,1,34,259485081796929⟩])))))
 (.pay (.excess 38
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,70118045720282632740143427⟩])
 (.choose ⟨0,2,3,27,26⟩ [⟨4,5,24,70117816288570063953330402⟩,⟨3,4,26,124519478171269058745336093⟩,⟨2,3,28,70117816288903215977595203⟩,⟨1,1,32,70118045720282632834515268⟩,⟨0,0,36,297396107878283449863242054⟩])))))))

private theorem prooflrrllllrrrrr : Covers startlrrllllrrrrr :=
  Surge.covers (g := triallrrllllrrrrr) Level1.valid (by decide +kernel)

private theorem prooflrrllllrrrr : Covers startlrrllllrrrr :=
  Surge.join 3 10 prooflrrllllrrrrl prooflrrllllrrrrr (by decide +kernel)

private theorem prooflrrllllrrr : Covers startlrrllllrrr :=
  Surge.join 3 9 prooflrrllllrrrl prooflrrllllrrrr (by decide +kernel)

private theorem prooflrrllllrr : Covers startlrrllllrr :=
  Surge.join 0 22 prooflrrllllrrl prooflrrllllrrr (by decide +kernel)

private theorem prooflrrllllr : Covers startlrrllllr :=
  Surge.join 3 8 prooflrrllllrl prooflrrllllrr (by decide +kernel)

private theorem prooflrrllll : Covers startlrrllll :=
  Surge.join 2 53 prooflrrlllll prooflrrllllr (by decide +kernel)

private def startlrrlllr : Start := ⟨33,42,34,42,34,73,7,24⟩

private def startlrrlllrl : Start := ⟨33,42,34,42,34,53,7,24⟩

private def startlrrlllrll : Start := ⟨33,42,34,42,34,53,7,7⟩

private def triallrrlllrll : Guide :=
  (.pay (.excess 28
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,77095616727585958540413174926385610752⟩])
 (.excess 30
 (.choose ⟨0,1,4,25,16⟩ [⟨4,4,24,10633982422609191219795788105269641235⟩])
 (.excess 32
 (.choose ⟨0,1,5,25,10⟩ [⟨4,4,26,10633982422925929790299428472109400098⟩])
 (.choose ⟨0,1,5,25,9⟩ [⟨5,5,26,77095382212171723435489781486126628898⟩])))))

private theorem prooflrrlllrll : Covers startlrrlllrll :=
  Surge.covers (g := triallrrlllrll) Level1.valid (by decide +kernel)

private def startlrrlllrlr : Start := ⟨33,42,34,42,34,53,8,24⟩

private def startlrrlllrlrl : Start := ⟨33,42,34,38,34,53,8,24⟩

private def startlrrlllrlrll : Start := ⟨33,42,34,38,34,53,8,16⟩

private def startlrrlllrlrlll : Start := ⟨33,37,34,38,34,53,8,16⟩

private def startlrrlllrlrllll : Start := ⟨33,37,34,38,34,43,8,16⟩

private def startlrrlllrlrlllll : Start := ⟨33,37,34,36,34,43,8,16⟩

private def startlrrlllrlrllllll : Start := ⟨33,37,34,36,34,43,8,12⟩

private def startlrrlllrlrlllllll : Start := ⟨33,34,34,36,34,43,8,12⟩

private def triallrrlllrlrlllllll : Guide :=
  (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,82397376057550416551591022690304⟩]))

private theorem prooflrrlllrlrlllllll : Covers startlrrlllrlrlllllll :=
  Surge.covers (g := triallrrlllrlrlllllll) Level1.valid (by decide +kernel)

private def startlrrlllrlrllllllr : Start := ⟨35,37,34,36,34,43,8,12⟩

private def startlrrlllrlrllllllrl : Start := ⟨35,37,34,36,34,38,8,12⟩

private def triallrrlllrlrllllllrl : Guide :=
  (.cut 1 35
 (.cut 3 8
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,162259337275553919789516281872384⟩])
 (.choose ⟨0,1,4,25,13⟩ [⟨5,5,26,158456462846115922271988893089907⟩])))
 (.cut 2 34
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,1,32,147047530072815166971556051025920⟩,⟨0,0,36,147047864945267200405256816033792⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,147047530072815166971555843407872⟩,⟨0,0,36,415789792193651833522557735141376⟩])))
 (.cut 0 36
 (.cut 3 10
 (.cut 2 37
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,41832530253872126647329477361664⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,41832530253924008115036785475584⟩,⟨0,0,36,418325095811959931554809490964480⟩])))
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,1,32,41832530253924008115036944859136⟩,⟨0,0,36,41832530254140757357903219785728⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨5,5,26,96341611240285331731856403464307⟩,⟨4,4,28,182541852055804931043527930937676⟩,⟨3,3,30,147047649756524343209056261898573⟩]))))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,41832530253872126647329477361664⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨5,5,26,41832635430471467467498165633139⟩,⟨4,4,28,182541852055804931043527930937676⟩,⟨3,3,30,147047649756524343209056261898573⟩]))))
 (.cut 3 10
 (.cut 2 37
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,41832796217595100069170505580544⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,41832796217595100069170505580544⟩,⟨0,0,36,424663354857891585646083839098880⟩])))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,41832796217595100069170505580544⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨5,5,26,96341780489889701486399384977523⟩,⟨4,4,28,182542021305409300788175551070540⟩,⟨3,3,30,147047804499018877588049162666182⟩]))))
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,1,32,41832796217574347482087934656512⟩,⟨0,0,36,41832796217574347482087796244480⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨5,5,26,41832804680055084634958223900787⟩,⟨4,4,28,182542021305388548201092627824972⟩,⟨3,3,30,147047804498998125000966239420614⟩])))))))
 (.cut 2 36
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,41832530253872126647329636745216⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,147047530072815166971555843407872⟩,⟨2,2,32,427198312723253864702327251795968⟩,⟨1,1,34,415789792193651833522557735141376⟩,⟨0,0,36,429733962094544675081087025676288⟩])))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,41832530253872126647329477361664⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨5,5,26,182541824250458045517844997734732⟩,⟨3,3,28,147047530072815166971556051026118⟩])))))

private theorem prooflrrlllrlrllllllrl : Covers startlrrlllrlrllllllrl :=
  Surge.covers (g := triallrrlllrlrllllllrl) Level1.valid (by decide +kernel)

private def startlrrlllrlrllllllrr : Start := ⟨35,37,34,36,39,43,8,12⟩

private def triallrrlllrlrllllllrr : Guide :=
  (.cut 1 35
 (.cut 2 39
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,41832530253872126647329477361664⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,41832607625124581941815232430195⟩,⟨4,4,28,182541824250458045517844997734732⟩,⟨3,3,30,147047649756471308819844259905869⟩,⟨2,2,32,41832530253872126647329636745552⟩])))
 (.cut 3 8
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,97609156663914220420936557920256⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,41832530253872126647329477361664⟩,⟨0,0,36,431001615112426241342792072691712⟩])))
 (.cut 0 36
 (.cut 3 10
 (.cut 1 34
 (.cut 0 35
 (.cut 2 41
 (.cut 3 9
 (.cut 2 40
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,87467951862088385101210792755200⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,87467951862088385101210792755200⟩,⟨0,0,36,174936195075518352565660595257344⟩])))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,87467951862088385101210792755200⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨5,5,26,38029553065798260883057187750220⟩,⟨3,3,28,87467926474698054661705445671254⟩]))))
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,1,32,174935843277836213804483474358272⟩,⟨0,0,36,174935843278182090255865715097600⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,169865346053522637018665189376332⟩,⟨4,4,28,174935920649140550576572086616397⟩,⟨2,2,30,174935843277836213804483349578064⟩]))))
 (.cut 2 42
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,174935843277836213912235453448192⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,174935843277836213804483313926144⟩,⟨0,0,36,174936198702373057150356778123264⟩])))
 (.cut 3 9
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,87467951862088385208962932277248⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,87467951862088385101210792755200⟩,⟨0,0,36,174936199911014105153348061626368⟩])))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,174935843277836213912235453448192⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,174935843277836213804483313926144⟩,⟨0,0,36,174936201119939924767977236332544⟩]))))))
 (.cut 2 42
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156664175933602482312183808⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,41832530254133839936627371147264⟩,⟨0,0,36,439875172941063019178702273511424⟩])))
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,97609156664175933602482526093312⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,41832530254133839936627371147264⟩,⟨0,0,36,438607525967702176498452428488704⟩])))))
 (.cut 2 42
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,41832530253872126647329477361664⟩,⟨0,0,36,439875174149788230451529856843776⟩])))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,41832530253872126647329477361664⟩,⟨0,0,36,438607529594189099139671701585920⟩])))))
 (.cut 2 41
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,41832530253872126647329477361664⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,41832635430471467467498165633356⟩,⟨4,4,28,147047607444119503743644616098125⟩,⟨2,2,30,41832530253872126647329654571344⟩])))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,41832530253872126647329477361664⟩,⟨0,0,36,443678133204027836343795014696960⟩])))))
 (.cut 2 41
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,1,32,41832796217713850984145171251200⟩,⟨0,0,36,41832796217713850984145224728576⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,41832804680055084634958223901004⟩,⟨4,4,28,147047804498998124959184797565126⟩,⟨2,2,30,41832804680055084784492157600080⟩])))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609422627755944649999951855616⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,41832796217713850984145010819072⟩,⟨0,0,36,443678133204128140514695810383872⟩])))))))
 (.cut 2 41
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,41832530253872126647329477361664⟩])
 (.excess 34
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,41832607625124581941815232430412⟩,⟨4,4,28,147047607444067622275937307984205⟩,⟨2,2,30,41832530253872126647329654571344⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨5,5,26,182541824250458045517844997734732⟩,⟨4,4,28,147047649756471308819844259905869⟩,⟨3,3,30,41832530253872126647329654571344⟩]))))
 (.cut 3 10
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,41832530253872126647329477361664⟩,⟨2,2,32,444945421126449076323281096671232⟩,⟨1,1,34,447481087422503058937799310835712⟩,⟨0,0,36,448748734396012628362401067040768⟩])))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨0,1,2,25,23⟩ [⟨4,5,24,147047649756471308819844259905869⟩,⟨3,3,28,41832530253872126647329637794128⟩]))))))

private theorem prooflrrlllrlrllllllrr : Covers startlrrlllrlrllllllrr :=
  Surge.covers (g := triallrrlllrlrllllllrr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrlrllllllr : Covers startlrrlllrlrllllllr :=
  Surge.join 2 38 prooflrrlllrlrllllllrl prooflrrlllrlrllllllrr (by decide +kernel)

private theorem prooflrrlllrlrllllll : Covers startlrrlllrlrllllll :=
  Surge.join 0 34 prooflrrlllrlrlllllll prooflrrlllrlrllllllr (by decide +kernel)

private def startlrrlllrlrlllllr : Start := ⟨33,37,34,36,34,43,13,16⟩

private def triallrrlllrlrlllllr : Guide :=
  (.cut 0 34
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,24,82397376057543498981881451380736⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,26,82397376057582698353720014405632⟩])))
 (.cut 2 35
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,169865240876970565938403978772517⟩,⟨4,4,28,97609156663914220281298619990371⟩,⟨2,2,30,97609156663914220420936765538502⟩])))
 (.cut 2 37
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.excess 34
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,169865240876923296156715098046819⟩,⟨2,2,28,97609156663914220420936593572038⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨5,5,26,97609156663914220281298619990371⟩,⟨3,3,28,97609156663914220420936765538502⟩]))))
 (.cut 1 35
 (.cut 2 39
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,24,97609156663914220420936557920256⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,169865240876923296156715098046820⟩,⟨4,4,28,97609156663914220281298788810950⟩,⟨2,2,30,97609156663914220420936735129936⟩])))
 (.cut 2 40
 (.pay (.excess 32
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,196486102954476350151493581537484⟩,⟨0,0,36,97609427463297814097872039182693⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,97609156663914220281298601116004⟩,⟨2,2,28,97609156663914220420936735129936⟩])))
 (.cut 0 36
 (.cut 3 14
 (.cut 2 41
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936557920256⟩,⟨0,0,36,455086998277695983761620648067072⟩])))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936557920256⟩,⟨0,0,36,456354548536873659278066618204160⟩]))))
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,2,28,97609156664182851131510113697792⟩,⟨0,0,32,97609156663975325260681067888640⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936557920256⟩,⟨0,0,36,456354548536873659278066618204160⟩]))))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609422627618746990951737065472⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609422627618746990951737065472⟩,⟨0,0,36,456354548536836765773426524684288⟩]))))))
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,2,28,97609156663914220420936718352384⟩,⟨0,0,32,97609156663914220420936904998912⟩])
 (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936557920256⟩,⟨0,0,36,456354548536812554292087408820224⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨4,5,24,97609156663914220420936571551942⟩,⟨3,3,26,97609156663914220420936593572176⟩]))))))))

private theorem prooflrrlllrlrlllllr : Covers startlrrlllrlrlllllr :=
  Surge.covers (g := triallrrlllrlrlllllr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrlrlllll : Covers startlrrlllrlrlllll :=
  Surge.join 3 12 prooflrrlllrlrllllll prooflrrlllrlrlllllr (by decide +kernel)

private def startlrrlllrlrllllr : Start := ⟨33,37,37,38,34,43,8,16⟩

private def triallrrlllrlrllllr : Guide :=
  (.cut 0 34
 (.pay (.excess 12
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,0⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,22,82397376057582698353720014405632⟩])))
 (.cut 2 37
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.excess 34
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,169865240876923296156715098046819⟩,⟨2,2,28,97609156663914220420936593572038⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨5,5,26,97609156663914220281298619990371⟩,⟨3,3,28,97609156663914220420936765538502⟩]))))
 (.cut 3 9
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,97609156663914220420936904998912⟩])
 (.excess 36
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,162259337275553919789516281872384⟩,⟨2,2,32,432268915124166782308314064617472⟩,⟨1,1,34,458889953704889500082932212039680⟩,⟨0,0,36,461425257323256396982176544980992⟩])
 (.choose ⟨0,1,4,25,13⟩ [⟨5,5,26,162259456959210061637804698370381⟩]))))
 (.cut 3 13
 (.cut 2 38
 (.pay (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨1,2,24,163526987875782149191012985077760⟩,⟨0,1,32,463960560941505696135341095780352⟩,⟨0,0,36,466495864559813794167592851603456⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,163527107559438291147053420511232⟩,⟨3,3,28,427198312723253864702327251795968⟩,⟨2,2,32,467763512742190384339831205396480⟩,⟨1,1,34,466495868186650051890567580745728⟩,⟨0,0,36,471566471796696314982012800729088⟩])))
 (.cut 1 37
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨4,5,24,163527107559438291147053434142918⟩,⟨3,3,26,183809397479433819722712411537744⟩])))
 (.cut 2 42
 (.pay (.excess 36
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,163526987875782149298765283983360⟩,⟨2,3,28,463960180129872517453484131352576⟩,⟨1,2,30,466495864559813794167593012035584⟩,⟨0,1,32,474101775414796887143435539054592⟩,⟨0,0,36,476637079033104985175687294877696⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,163527107559438291147053420511232⟩,⟨4,4,28,463960180129872517453483784273920⟩,⟨2,2,30,466495864559813794167592851603456⟩,⟨0,0,34,479172382651620609078768068198400⟩])))
 (.pay (.excess 36
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,163526987875782149298765285031936⟩,⟨2,3,28,466495864559813794167593198682112⟩,⟨1,2,30,474101775414738088146700535332864⟩,⟨0,0,32,476637079033104985175687294877696⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨4,4,26,463960180129872517453484131352912⟩,⟨3,3,30,466495864559813794167593198682469⟩]))))))
 (.cut 1 37
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609427463297814097872039182693⟩])
 (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936557920256⟩,⟨0,0,36,456354548536812554421829780897792⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨3,3,24,97609156663914220420936735129936⟩]))))
 (.cut 2 40
 (.pay (.excess 34
 (.choose ⟨1,1,0,25,25⟩ [⟨1,2,24,97609156663914220420936718352384⟩,⟨0,0,32,456354548536812554292087806230528⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,4,26,481707288533067729074437629149184⟩,⟨3,3,30,482974939133295958475934332354560⟩,⟨2,2,32,484242861741833601125014879338496⟩,⟨0,0,34,485510642906316673908167051051008⟩])))
 (.pay (.excess 34
 (.choose ⟨0,4,3,29,29⟩ [⟨1,1,30,267474607893880553854449803592037⟩,⟨0,0,36,488045843765663779824977126097280⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,97609356136674456834750384439296⟩,⟨4,4,28,482975138606056194845767693762560⟩,⟨3,3,30,456354547327886734677458234114048⟩,⟨1,1,32,490581248933799524487212155535360⟩,⟨0,0,36,493116552552259808158072015159296⟩])))))))))

private theorem prooflrrlllrlrllllr : Covers startlrrlllrlrllllr :=
  Surge.covers (g := triallrrlllrlrllllr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrlrllll : Covers startlrrlllrlrllll :=
  Surge.join 1 36 prooflrrlllrlrlllll prooflrrlllrlrllllr (by decide +kernel)

private def startlrrlllrlrlllr : Start := ⟨33,37,34,38,44,53,8,16⟩

private def startlrrlllrlrlllrl : Start := ⟨33,34,34,38,44,53,8,16⟩

private def triallrrlllrlrlllrl : Guide :=
  (.pay (.excess 30
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,82397376057543498985180021915648⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,22,82397376057582698353720014405632⟩])))

private theorem prooflrrlllrlrlllrl : Covers startlrrlllrlrlllrl :=
  Surge.covers (g := triallrrlllrlrlllrl) Level1.valid (by decide +kernel)

private def startlrrlllrlrlllrr : Start := ⟨35,37,34,38,44,53,8,16⟩

private def startlrrlllrlrlllrrl : Start := ⟨35,37,34,36,44,53,8,16⟩

private def startlrrlllrlrlllrrll : Start := ⟨35,37,34,36,44,53,8,12⟩

private def startlrrlllrlrlllrrlll : Start := ⟨35,37,34,36,44,48,8,12⟩

private def triallrrlllrlrlllrrlll : Guide :=
  (.cut 1 35
 (.cut 3 10
 (.cut 0 36
 (.cut 1 34
 (.cut 2 46
 (.cut 3 9
 (.cut 0 35
 (.cut 2 45
 (.cut 3 8
 (.cut 2 44
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,87467951862088385208963341221888⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,87467951862088385208962932277248⟩,⟨0,0,36,174936193866385007080202188095488⟩])))
 (.pay (.choose ⟨1,0,0,25,25⟩ [⟨0,1,32,174936255521540702456803910221824⟩,⟨0,0,36,174936256730466522201175507337216⟩])))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,87467951862088385208962932277248⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,87467951862088385208962932277248⟩,⟨0,0,36,174936256730466522201175109926912⟩]))))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,87467951862088385208962932277248⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,87467951862088385208962932277248⟩,⟨0,0,36,174936256730466522201175109926912⟩]))))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156664175933602482312183808⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156664175933602482312183808⟩,⟨0,0,36,498187159789016660641739515625472⟩]))))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936557920256⟩,⟨0,0,36,438607525967626083695641051004928⟩]))))
 (.cut 3 9
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936557920256⟩,⟨0,0,36,498187159788665019582834427297792⟩])))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936557920256⟩,⟨0,0,36,499454812806744888213589479915520⟩])))))
 (.cut 2 47
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936557920256⟩,⟨0,0,36,438607525967626083695641051004928⟩])))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936557920256⟩,⟨0,0,36,499454812806744888213589479915520⟩])))))
 (.cut 2 47
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609422627637193735025446617088⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609422627637193735025446617088⟩,⟨0,0,36,438607528385363583679450648150016⟩])))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609422627637193735025446617088⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609422627637193735025446617088⟩,⟨0,0,36,499454812806906297224234438492160⟩])))))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936557920256⟩,⟨0,0,36,499454812806744888213589479915520⟩]))))
 (.cut 2 44
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨4,5,24,147047649756471308819844259905869⟩,⟨3,4,26,41832530253872126647329636745552⟩,⟨3,3,30,41832530253872126647329824440524⟩])))
 (.cut 3 8
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨0,1,5,25,10⟩ [⟨4,4,26,41832649937528268495617950482827⟩])))
 (.cut 2 47
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420936904999269⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,41832530253872126647329477361664⟩,⟨2,2,32,443677770526220847029536532987904⟩,⟨1,1,34,456354548536812554421829780897792⟩,⟨0,0,36,501990116425111785246974231445504⟩])))
 (.cut 3 11
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420936904999269⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,97609156663914220420936557920256⟩,⟨2,2,32,448748643726517358312458479992832⟩,⟨1,1,34,499454812806744888213589479915520⟩,⟨0,0,36,501990116425111785246974231445504⟩])))
 (.pay (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,41832530253872126647329824440320⟩,⟨2,3,28,503257348736947628855901465608192⟩,⟨1,2,30,456354548536812554421830178308096⟩,⟨0,0,32,501990116425111785246974446403584⟩])))))))

private theorem prooflrrlllrlrlllrrlll : Covers startlrrlllrlrlllrrlll :=
  Surge.covers (g := triallrrlllrlrlllrrlll) Level1.valid (by decide +kernel)

private def startlrrlllrlrlllrrllr : Start := ⟨35,37,34,36,49,53,8,12⟩

private def triallrrlllrlrlllrrllr : Guide :=
  (.cut 1 35
 (.cut 2 49
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936557920256⟩,⟨0,0,36,499454812806744888213589479915520⟩])))
 (.cut 3 8
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936557920256⟩,⟨0,0,36,504525420043361084278092991561728⟩])))
 (.cut 2 51
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936904998912⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,41832607625124581941815393910784⟩,⟨1,1,28,97609156663914220420936904998912⟩,⟨0,0,36,505793071852515133298617313394688⟩])))
 (.cut 3 10
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,96341605195603199269498776453120⟩,⟨1,1,28,97609156663914220420936904998912⟩,⟨0,0,36,507060723661669182314743191306240⟩])))
 (.cut 2 52
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420936955330961⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936904998912⟩,⟨0,0,36,488045967076097380521550829060096⟩])))
 (.cut 3 11
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,97609156663914220420936904999313⟩,⟨0,0,36,285221872248506495896707490906340⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936904998912⟩,⟨0,0,36,488045968285023200136180003766272⟩])))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420936791752932⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,488045967076097380521550829060500⟩])))))))))
 (.cut 3 8
 (.pay (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨1,2,24,97609156663914220420936557920256⟩,⟨0,0,32,504525420043361084278092991561728⟩])
 (.choose ⟨0,1,4,25,14⟩ [⟨5,5,26,87468050994005593463419900526997⟩,⟨4,4,28,97609276347570362161473061388492⟩])))
 (.cut 2 52
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420936955330961⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,3,26,97609156663914220420936904998912⟩,⟨2,2,32,499454396936262940781153728069632⟩,⟨1,1,34,505793071852515133298617313394688⟩,⟨0,0,36,514666634516652275408233225519104⟩])))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420936791752932⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨3,3,24,97609156663914220420936904999116⟩]))))))

private theorem prooflrrlllrlrlllrrllr : Covers startlrrlllrlrlllrrllr :=
  Surge.covers (g := triallrrlllrlrlllrrllr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrlrlllrrll : Covers startlrrlllrlrlllrrll :=
  Surge.join 2 48 prooflrrlllrlrlllrrlll prooflrrlllrlrlllrrllr (by decide +kernel)

private def startlrrlllrlrlllrrlr : Start := ⟨35,37,34,36,44,53,13,16⟩

private def triallrrlllrlrlllrrlr : Guide :=
  (.cut 2 48
 (.cut 1 35
 (.cut 2 45
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,24,97609156663914220420936557920256⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936557920256⟩,⟨0,0,36,456354548536812554421829780897792⟩])))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420936955330917⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,97609156663914220271403136974848⟩,⟨1,1,28,97609156663914220420936904998912⟩,⟨0,0,36,515934286325747525427624336687104⟩]))))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420936955330917⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,97609156663914220420936718352537⟩,⟨3,3,26,97609156663914220420936904999116⟩,⟨2,2,32,456354547327886734677458581193061⟩]))))
 (.cut 2 49
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420936955330769⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,97609156663914220420936718352537⟩,⟨3,3,26,97609156663914220420936904999116⟩,⟨2,2,32,456354547327886734721439046304101⟩])))
 (.cut 1 35
 (.cut 0 36
 (.cut 3 14
 (.cut 2 50
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420936955330769⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936772878336⟩,⟨0,0,36,488045967076518196870732328206336⟩])))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420936791752932⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,488045967076097380521550829060505⟩]))))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420936955330788⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨2,2,24,97609156663914220420936772878540⟩,⟨1,1,34,285221657059710604492714556784868⟩]))))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609422627602606089887475040484⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,488045754305161198797348328702362⟩]))))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,285221657059710604492714556784868⟩])
 (.choose ⟨0,1,3,25,22⟩ [⟨3,3,22,97609156663914220420936735129804⟩,⟨2,2,32,515934066301248355565114540163300⟩]))))))

private theorem prooflrrlllrlrlllrrlr : Covers startlrrlllrlrlllrrlr :=
  Surge.covers (g := triallrrlllrlrlllrrlr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrlrlllrrl : Covers startlrrlllrlrlllrrl :=
  Surge.join 3 12 prooflrrlllrlrlllrrll prooflrrlllrlrlllrrlr (by decide +kernel)

private def startlrrlllrlrlllrrr : Start := ⟨35,37,37,38,44,53,8,16⟩

private def triallrrlllrlrlllrrr : Guide :=
  (.cut 3 12
 (.cut 2 48
 (.cut 3 9
 (.pay (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨1,2,24,97609156663914220420936557920256⟩,⟨0,0,32,498187159788665019582834427297792⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,162259456959210061637804577783808⟩,⟨4,4,28,432268915124166782308314064617472⟩,⟨3,3,30,458889577728959599847496971452416⟩,⟨2,2,32,461425292382046366939430034341888⟩,⟨1,1,34,523540195971804799118690725396480⟩,⟨0,0,36,524807848989833938991037332586496⟩])))
 (.cut 0 36
 (.cut 1 37
 (.cut 2 47
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156664189768660537941426533⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,41832530254140757357902872707072⟩,⟨2,2,32,443678041325665545631977737027584⟩,⟨1,1,34,456354548537088102677923491741696⟩,⟨0,0,36,501990116425328534489840318676992⟩])))
 (.pay (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,41832655982425997279337389228032⟩,⟨2,3,28,503257348737008733825388000575488⟩,⟨1,2,30,456354548536873659278067015614464⟩,⟨0,0,32,501990116425473802599420996354048⟩])))
 (.cut 2 47
 (.pay (.excess 34
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,256065559063963981515227218837504⟩,⟨1,2,26,97609156663975325260681067888640⟩,⟨0,0,32,499454812807020436453190913753088⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,41832655982425997279337042149376⟩,⟨4,4,28,526075185269609628651077666603008⟩,⟨3,3,30,455086998277695983745127973650432⟩,⟨2,2,32,476637079033107291148438665691136⟩,⟨1,1,34,501990116425328534489840318676992⟩,⟨0,0,36,528610803208637744213854580113408⟩])))
 (.pay (.excess 36
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,41832655982425997279337389228032⟩,⟨2,3,28,503257619536392327502323134758912⟩,⟨1,2,30,456354548536873659278067015614464⟩,⟨0,0,32,501990116425473802599421000548352⟩])
 (.choose ⟨0,1,2,25,23⟩ [⟨4,5,24,529878137070294316855568123297996⟩,⟨3,3,28,503257619536392327502323134759269⟩])))))
 (.cut 2 47
 (.pay (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨1,2,24,97609422627755944649999951855616⟩,⟨0,0,32,499454812806906297224234438492160⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,41832804680055084784491805278208⟩,⟨4,4,28,526075333967378219658289858215936⟩,⟨3,3,30,503257614700789353214706884542464⟩,⟨2,2,32,476637079033207595319339461378048⟩,⟨1,1,34,501990116425214395252088147804160⟩,⟨0,0,36,532413758635832413464367332327424⟩])))
 (.pay (.excess 36
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,41832796217713850984145010819072⟩,⟨2,3,28,503257614700789353214706884542464⟩,⟨1,2,30,456354548536973963432474739474432⟩,⟨0,0,32,501990116425214395252088147804160⟩])
 (.choose ⟨0,1,2,25,23⟩ [⟨4,5,24,529878285767923404360722753257676⟩,⟨3,3,28,503257614700789353214707098452325⟩]))))))
 (.cut 3 8
 (.pay (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,97609184469208071557407576162304⟩,⟨0,0,30,504525420043361084278092991561728⟩])
 (.excess 36
 (.choose ⟨0,1,4,25,14⟩ [⟨4,4,26,97609276347570362161473061388492⟩])
 (.choose ⟨0,1,4,25,13⟩ [⟨5,5,26,97609276347570362354987107877068⟩]))))
 (.cut 3 11
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420936791752932⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,97609276347570362269225200910336⟩,⟨4,4,28,448748427328795647293836554665984⟩,⟨3,3,30,499454396936262940781153728069632⟩,⟨2,2,32,501990114007201347016583283736576⟩,⟨0,0,34,533681389893450443225404377399296⟩])))
 (.pay (.excess 34
 (.choose ⟨1,0,0,25,25⟩ [⟨0,2,28,499454812806744888213589877325824⟩,⟨0,0,32,488045967076097380521550829060096⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,97609276347570362269225200910336⟩,⟨4,4,28,456354330930165023788578680864768⟩,⟨2,2,30,501990114007201347016583283736576⟩,⟨0,0,34,534949063463269245304855400022016⟩]))))))
 (.cut 1 37
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420936955330788⟩])
 (.excess 34
 (.choose ⟨0,3,5,25,25⟩ [⟨2,2,24,97609156663914220420936735129804⟩,⟨1,1,34,285221657059710604492714556784868⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,97609156663914220420936735129804⟩,⟨2,2,32,515933854739229922914849013104849⟩]))))
 (.cut 2 44
 (.pay (.excess 34
 (.choose ⟨0,5,4,30,30⟩ [⟨1,1,28,97609427463297814097872039182693⟩,⟨0,0,36,488045843766101889996727727948160⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,97609356136674456834750384439296⟩,⟨4,4,28,537484114415870059110125931593728⟩,⟨3,3,30,456354547327886734807200606191616⟩,⟨1,1,32,538752018890579206714624690880512⟩,⟨0,0,36,493116552552486933694479564013568⟩])))
 (.cut 2 50
 (.pay (.excess 34
 (.choose ⟨0,3,4,28,28⟩ [⟨4,5,24,97609211065576102934114231910607⟩,⟨1,1,26,97609156663914220420936955330917⟩,⟨0,0,36,488045753096665418903937671496064⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,97609211065576103035269301665792⟩,⟨3,3,28,456354547327886734677458581192704⟩,⟨2,2,32,540019427705584714193551901065216⟩,⟨0,0,34,493116552552259808158072234311680⟩])))
 (.pay (.excess 36
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,97609211065576103079249766777036⟩,⟨2,4,24,456354547327886734721439046304101⟩,⟨2,3,28,515934066301248355565114540163429⟩,⟨1,2,30,488045753096227308732187069645184⟩,⟨1,1,34,488045825632214595781688153866667⟩,⟨0,0,36,363816066809468803491992358093228⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,4,24,456354547327886734721439046304101⟩,⟨2,2,30,545090030106497631799538713887104⟩])))))))

private theorem prooflrrlllrlrlllrrr : Covers startlrrlllrlrlllrrr :=
  Surge.covers (g := triallrrlllrlrlllrrr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrlrlllrr : Covers startlrrlllrlrlllrr :=
  Surge.join 1 36 prooflrrlllrlrlllrrl prooflrrlllrlrlllrrr (by decide +kernel)

private theorem prooflrrlllrlrlllr : Covers startlrrlllrlrlllr :=
  Surge.join 0 34 prooflrrlllrlrlllrl prooflrrlllrlrlllrr (by decide +kernel)

private theorem prooflrrlllrlrlll : Covers startlrrlllrlrlll :=
  Surge.join 2 43 prooflrrlllrlrllll prooflrrlllrlrlllr (by decide +kernel)

private def startlrrlllrlrllr : Start := ⟨38,42,34,38,34,53,8,16⟩

private def startlrrlllrlrllrl : Start := ⟨38,42,34,38,34,43,8,16⟩

private def startlrrlllrlrllrll : Start := ⟨38,42,34,36,34,43,8,16⟩

private def triallrrlllrlrllrll : Guide :=
  (.cut 3 12
 (.cut 2 34
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,102350720470538808334398176035608723456⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,77095439256181561099678189512965488640⟩,⟨1,1,32,77095388550625406749225841890282176512⟩,⟨0,0,36,77095773916409085056783547801115033600⟩])))
 (.cut 0 40
 (.cut 1 35
 (.cut 2 39
 (.cut 3 8
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,183809512327400518194728510947328⟩])
 (.choose ⟨0,1,4,25,13⟩ [⟨5,5,26,340998108175522688855700515323938⟩])))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,183809512327386683136673228783616⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,185077062586794942780317731127330⟩,⟨4,4,28,185077062586794942780317751050675⟩,⟨2,2,30,163527148662939216498726788923828⟩]))))
 (.cut 2 41
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,1,32,183809512327386683136673687011328⟩,⟨0,0,36,183809512327386683136673688059904⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,185077062586794942780317731127731⟩,⟨4,4,28,185077062586794942780317751050676⟩,⟨2,2,30,183809558266590886922674040209621⟩])))
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,97609156663914220420937017196544⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,183809512327386683136673228783616⟩,⟨0,0,36,443678133204133905072740821368832⟩])))))
 (.cut 2 41
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,1,32,183809512327386683136673687011328⟩,⟨0,0,36,183809512327386683136673688059904⟩])
 (.excess 34
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,185077062586794942780317731127731⟩,⟨4,4,28,185077062586794942780317751050676⟩,⟨2,2,30,183809558266590886922674040209621⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨5,5,26,185077062586794942780317751050675⟩,⟨3,3,28,163527148662939216498726788923828⟩]))))
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,97609156663914220420937017196544⟩])
 (.choose ⟨0,1,2,25,23⟩ [⟨4,5,24,163527148662939216498726766903732⟩,⟨3,3,28,183809558266590886922674462785749⟩])))))
 (.cut 2 36
 (.pay (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,77095439256182770141942702384608182272⟩,⟨3,3,28,77095439256323005537018020259750215680⟩,⟨2,2,32,77095780254660877272110769131865767936⟩,⟨1,1,34,361550565014381081858198110267262369792⟩,⟨0,0,36,361550573887943745550312707121562517504⟩]))
 (.cut 2 41
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,102350720470226905155884052701721395200⟩])
 (.excess 34
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,77095387282465848271323186060997951930⟩,⟨4,4,28,77095439256182770037026845465391399355⟩,⟨2,2,30,77095388550222833993584204403549667541⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨5,5,26,77095439256182770141942702384614474170⟩,⟨3,3,28,77095388550303832023498384558067286459⟩]))))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,102350771176391149834626891171433021440⟩])
 (.choose ⟨0,1,2,25,23⟩ [⟨4,5,24,77095388550158760905545069031880393147⟩,⟨3,3,28,361550179648194830950643318425467748796⟩])))))))
 (.cut 2 37
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,102350771176249705377687377254314672128⟩,⟨0,0,32,102350771176250914285060247809779826688⟩])
 (.excess 34
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,77095278264506975081759440541832970401⟩,⟨2,2,28,77095439256336303792515043109023776939⟩])
 (.choose ⟨0,2,3,25,23⟩ [⟨3,3,26,77095439256323005456313643579998208161⟩]))))
 (.cut 2 41
 (.pay (.excess 32
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,102350771176160245003080668522913726639⟩,⟨0,0,36,102350771176250914310424557195199774896⟩])
 (.excess 34
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,77095439256170680803042050770388123809⟩,⟨2,2,28,77095439256246843129677921941991719125⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨4,5,24,77095439256323005456313643579976188065⟩,⟨3,4,26,77095439256336303792515043109023776939⟩,⟨3,3,30,361550230354218839931092632841985458389⟩]))))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,25⟩ [⟨0,0,32,102350771176256958939522630341073305776⟩])
 (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,77095439256337512699887913664453279744⟩,⟨0,0,36,77095680110071239744980659176801828864⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨3,3,24,77095439256246843129677921941991719125⟩])))))))

private theorem prooflrrlllrlrllrll : Covers startlrrlllrlrllrll :=
  Surge.covers (g := triallrrlllrlrllrll) Level1.valid (by decide +kernel)

private def startlrrlllrlrllrlr : Start := ⟨38,42,37,38,34,43,8,16⟩

private def triallrrlllrlrllrlr : Guide :=
  (.cut 3 9
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,77095439256343557483477468427644305408⟩])
 (.excess 36
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,77095439256181561099678015790128300032⟩,⟨3,3,28,77095388550222834000501862073827852288⟩,⟨2,2,32,77095789127903175845694208371855458304⟩,⟨1,1,34,77095791663534412827241069520112058368⟩,⟨0,0,36,77095792931185013150010337859785981952⟩])
 (.choose ⟨0,1,4,25,13⟩ [⟨5,5,26,77095388550157551970501997703455572139⟩]))))
 (.cut 1 37
 (.pay (.excess 32
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,34,102350771176256958939522630341073305776⟩])
 (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,77095278264506975081759440541832970240⟩,⟨1,1,28,77095439256337512699887913664453279744⟩,⟨0,0,36,77095680110071239744980659176801828864⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨4,5,24,77095439256336303792515043109001756843⟩,⟨3,3,26,77095439256246843129677921941991719125⟩]))))
 (.cut 3 12
 (.pay (.excess 36
 (.choose ⟨1,0,0,25,25⟩ [⟨0,1,32,77095795466489840383927984740902109184⟩,⟨0,0,36,77095725745709245682949893086551998464⟩])
 (.choose ⟨0,1,4,25,16⟩ [⟨4,5,24,77095780254258304523386924555153965227⟩,⟨4,4,28,77095782789559505268076103700272120021⟩])))
 (.cut 2 40
 (.pay (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨1,2,24,77095439256337512699887913664453279744⟩,⟨0,0,32,77095680110071239744980659176801828864⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,4,26,77095798001366708006828921660674932736⟩,⟨3,3,30,77095706730614160881655938854063964160⟩,⟨2,2,32,77095707998384444766027492104272347136⟩,⟨0,0,34,77095709266255069811633091382261841920⟩])))
 (.pay (.excess 34
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,77095439256337512725252223049873227952⟩,⟨0,0,36,77095680110071239744980659177281028552⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,77095439256246843417908334377551527936⟩,⟨4,4,28,77095706730523491574312050181927862272⟩,⟨3,3,30,77095680109951556088838507423296651264⟩,⟨1,1,32,77095762507580279135554772698042204160⟩,⟨0,0,36,77095806875356123093186912569511641088⟩])))))))

private theorem prooflrrlllrlrllrlr : Covers startlrrlllrlrllrlr :=
  Surge.covers (g := triallrrlllrlrllrlr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrlrllrl : Covers startlrrlllrlrllrl :=
  Surge.join 1 36 prooflrrlllrlrllrll prooflrrlllrlrllrlr (by decide +kernel)

private def startlrrlllrlrllrr : Start := ⟨38,42,34,38,44,53,8,16⟩

private def startlrrlllrlrllrrl : Start := ⟨38,42,34,36,44,53,8,16⟩

private def triallrrlllrlrllrrl : Guide :=
  (.cut 3 12
 (.cut 0 40
 (.cut 2 48
 (.cut 1 35
 (.cut 3 9
 (.pay (.excess 32
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,97609156663955725595102863687680⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156663928055478991840083968⟩,⟨0,0,36,585655134620335906820207826436096⟩])))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936557920256⟩,⟨0,0,36,499454812807056176970355305349120⟩]))))
 (.cut 2 47
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,25⟩ [⟨0,0,32,97609156663914220420937017196720⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,183809558266567828492581867618304⟩,⟨2,2,32,443677770526220847065820416704512⟩,⟨1,1,34,499454771703578310072963365339136⟩,⟨0,0,36,501990197423394189247632952524800⟩])))
 (.pay (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨1,2,24,97609156663914220420936557920256⟩,⟨0,0,32,499454812807056176970355305349120⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,97609317451048229166616793841664⟩,⟨2,2,32,499454396936262940731675357741056⟩,⟨0,0,34,501990184125210173486712030756864⟩])))))
 (.cut 3 8
 (.pay (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨1,2,24,97609156663955725595102404411392⟩,⟨0,0,32,504525420043402589402780814802944⟩])
 (.choose ⟨0,1,4,25,14⟩ [⟨5,5,26,185077084347450472471606034694608⟩,⟨4,4,28,97609317451062064224672535281839⟩])))
 (.cut 1 35
 (.cut 2 51
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,25⟩ [⟨0,0,32,97609156663914220420937017196720⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936557920256⟩,⟨0,0,36,505793135925894861626330954334208⟩])))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420937037119953⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936557920256⟩,⟨0,0,36,285221948411144420370713042485248⟩]))))
 (.pay (.excess 34
 (.choose ⟨1,1,0,25,25⟩ [⟨1,2,24,97609156663914220420937017196544⟩,⟨0,1,32,505793135925894861626331413610496⟩,⟨0,0,36,591993393666375935532915697385472⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,97609317451048229166616793841664⟩,⟨2,2,32,499454396936262940731675357741056⟩,⟨0,0,34,514666707052453942106487508697088⟩]))))))
 (.cut 2 45
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,32,102350771176391149834626914261177204736⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨4,5,24,77095388550158760905544963478764126651⟩,⟨3,3,26,77095388550222833993584204403361972668⟩])))
 (.cut 2 50
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,25⟩ [⟨0,0,32,102350771176267839401026222085540675760⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨4,5,24,77095388550158760905544956881694359996⟩,⟨3,4,26,77095388550222833993584197806292206036⟩,⟨3,3,30,77095439256246843417908185943665279151⟩])))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,25⟩ [⟨0,0,32,102350771176255750349203025118419222993⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,77095439256477748249454580115850657792⟩,⟨2,2,32,77095723210214617224479744635718074368⟩,⟨1,1,34,370855116616934026148240903925223391232⟩,⟨0,0,36,370855125490698580838459873183800492032⟩]))))))
 (.cut 0 40
 (.cut 2 48
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420937017196720⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156663914220420936557920256⟩,⟨0,0,36,515934149717137979371183375646720⟩])))
 (.pay (.excess 34
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,26,97609171171047114077045209956527⟩,⟨1,1,28,97609156663914220420937017196720⟩,⟨0,0,36,591993398501960463076457890972104⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,97609173588875695025745003806720⟩,⟨1,1,32,515934161806412316722004827832320⟩,⟨0,0,36,591993398501775995700591502295040⟩]))))
 (.pay (.excess 34
 (.choose ⟨0,3,4,28,28⟩ [⟨3,4,24,97609173588875695025745039458479⟩,⟨1,1,28,97609156663914220420937017196720⟩,⟨0,0,36,591993385203591979874799873688008⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,3,26,97609156663914220420936593571840⟩,⟨2,2,32,515933854739229922951132958687232⟩,⟨1,1,34,285221658268644494503999991447552⟩,⟨0,0,36,591993385203591979939671059726336⟩]))))
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,102350771176255750013702867277826752977⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨1,1,26,77095439256343557483477356277641773056⟩,⟨0,0,36,77095508977183389472370585358882045952⟩])))
 (.pay (.excess 34
 (.choose ⟨1,1,0,25,25⟩ [⟨1,2,24,77095439256343557483477356277641773056⟩,⟨0,0,32,77095508977183389420489117651573932032⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,77095439256477748249454580115850657792⟩,⟨2,2,32,77095739689672420191461947600185327616⟩,⟨0,0,34,370855193943837037791945629350670368768⟩]))))))

private theorem prooflrrlllrlrllrrl : Covers startlrrlllrlrllrrl :=
  Surge.covers (g := triallrrlllrlrllrrl) Level1.valid (by decide +kernel)

private def startlrrlllrlrllrrr : Start := ⟨38,42,37,38,44,53,8,16⟩

private def triallrrlllrlrllrrr : Guide :=
  (.cut 3 8
 (.pay (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,77095439256181561099678015790128300032⟩,⟨1,2,26,77095311223988358833106332076430327808⟩,⟨0,0,32,77095728281037042507440153050430308352⟩])
 (.excess 36
 (.choose ⟨0,1,4,25,14⟩ [⟨5,5,26,77095439256181561099678015790141931995⟩,⟨4,4,28,77095311223470938048508614156721586351⟩])
 (.choose ⟨0,1,4,25,13⟩ [⟨5,5,26,77095311223470938048508506404560044507⟩]))))
 (.cut 3 12
 (.cut 1 37
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,102350771176256958939522594057483190737⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,77095439256343557483477468427644305408⟩,⟨2,2,32,77095723210078008477736195173195448320⟩,⟨1,1,34,370855116617127454279379393027246129152⟩,⟨0,0,36,370855125490698580893800105404929146880⟩])))
 (.cut 2 51
 (.pay (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨1,2,24,77095439256343557483477468427644305408⟩,⟨0,0,32,77095729548661046367638032705289977856⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,77095388550157551970502129644837273600⟩,⟨4,4,28,77095667433354884499200603784128495616⟩,⟨3,3,30,77095723210078008606863403689162309632⟩,⟨1,1,32,77095725745709245682949893086366400512⟩,⟨0,0,36,77095806875356122825709123500723142656⟩])))
 (.pay (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,77095667433354884499200603784314093568⟩,⟨3,4,26,77095723210078008606863403689641508864⟩,⟨1,2,28,77095725745709245682949893086551998464⟩,⟨0,0,32,77095806875356122825709123501202341888⟩]))))
 (.cut 2 50
 (.pay (.excess 34
 (.choose ⟨0,3,4,28,28⟩ [⟨4,5,24,77095439256170681091272426922099867823⟩,⟨1,1,26,77095439256343557354350259911863042224⟩,⟨0,0,36,77095508977465069459277495973551538652⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,77095439256246843417908334377551527936⟩,⟨3,3,28,77095680109957600717936544285286465536⟩,⟨2,2,32,77095763775036242305672993927801602048⟩,⟨0,0,34,77095806875356122825709123500723142656⟩])))
 (.pay (.excess 36
 (.choose ⟨0,3,4,28,28⟩ [⟨4,5,24,77095439256246843417908334377571451055⟩,⟨2,3,26,77095739689535811444718450914406432944⟩,⟨1,2,30,77095739689674837950867621417210347976⟩,⟨0,0,34,370855193943822531027986702984083931613⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,77095739689439097508276489096246853632⟩,⟨0,0,30,77095806875356122825709123501202341888⟩]))))))

private theorem prooflrrlllrlrllrrr : Covers startlrrlllrlrllrrr :=
  Surge.covers (g := triallrrlllrlrllrrr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrlrllrr : Covers startlrrlllrlrllrr :=
  Surge.join 1 36 prooflrrlllrlrllrrl prooflrrlllrlrllrrr (by decide +kernel)

private theorem prooflrrlllrlrllr : Covers startlrrlllrlrllr :=
  Surge.join 2 43 prooflrrlllrlrllrl prooflrrlllrlrllrr (by decide +kernel)

private theorem prooflrrlllrlrll : Covers startlrrlllrlrll :=
  Surge.join 0 37 prooflrrlllrlrlll prooflrrlllrlrllr (by decide +kernel)

private def startlrrlllrlrlr : Start := ⟨33,42,34,38,34,53,17,24⟩

private def startlrrlllrlrlrl : Start := ⟨33,37,34,38,34,53,17,24⟩

private def startlrrlllrlrlrll : Start := ⟨33,37,34,38,34,43,17,24⟩

private def startlrrlllrlrlrlll : Start := ⟨33,37,34,36,34,43,17,24⟩

private def triallrrlllrlrlrlll : Guide :=
  (.cut 3 20
 (.cut 0 34
 (.pay (.excess 26
 (.choose ⟨1,1,0,25,25⟩ [⟨2,5,20,6338260254706440988800025886720⟩,⟨0,0,22,54509062852522452152252535668736⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,22,82397376057582698353720014405632⟩])))
 (.cut 2 35
 (.pay (.excess 32
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,196486102954476350151493394890904⟩,⟨0,0,36,97609156663914220420936718352863⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨2,2,26,97609156663914220420936765538502⟩])))
 (.cut 1 35
 (.cut 2 38
 (.pay (.excess 32
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,196486102954476350151493394891083⟩,⟨0,0,36,97609427463297814097871852536287⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,54509036256154420620515275178182⟩,⟨2,2,28,97609156663914220420936735129752⟩])))
 (.pay (.excess 32
 (.choose ⟨0,4,3,29,29⟩ [⟨1,1,30,97609156663914220420936904999243⟩,⟨0,0,36,267474607893880553854449853923807⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨2,2,26,97609156663914220420936735129600⟩,⟨1,1,34,97609427463297814097872089513984⟩,⟨0,0,36,456354548536812554292087806230528⟩]))))
 (.cut 0 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,174936114077280912289277171204575⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,97609156663914220420936735129936⟩,⟨2,2,32,174936114077488438160106508517855⟩])))
 (.cut 3 17
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609437134966084196451061072229⟩])
 (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,97609156664175933602482312183808⟩,⟨0,0,36,456354709324208276353453817593856⟩])
 (.choose ⟨0,1,5,25,17⟩ [⟨3,5,22,97609156664175933602482347835590⟩,⟨3,3,26,97609429881411166508675956211865⟩]))))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,267474617565548823997009290592613⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,3,26,97609429881411166508675956211712⟩,⟨1,1,32,456354548537074267603375932571648⟩,⟨0,0,36,540019670699936169915561607692288⟩]))))))))
 (.cut 0 33
 (.pay (.excess 34
 (.choose ⟨0,3,4,28,28⟩ [⟨4,5,24,10141256785685654275621848613062⟩,⟨3,4,26,10141256785685654275621848613016⟩,⟨2,3,28,10141449004890973001660626895001⟩,⟨1,2,30,10141532420772526411073771798818⟩,⟨0,0,34,73523983852005721531714042331616⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,73523983852270893518455772807649⟩])))
 (.cut 0 35
 (.cut 2 38
 (.cut 1 35
 (.cut 0 34
 (.pay (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,343533578625708032983013622022623⟩,⟨0,0,36,353674847500602307770333647602146⟩]))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,278883398014208989892860449915237⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,254798011222213670253982094721024⟩,⟨2,2,32,278883318224888146180126128734208⟩,⟨0,0,34,362548404120192209486518325084160⟩]))))
 (.cut 2 37
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,267474606685082708526831831613919⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,196485895019343750954453824438477⟩,⟨4,4,28,612275291894202994747627057184973⟩,⟨3,3,30,613543076685197201328981687665119⟩,⟨2,2,32,362548401702199913639084572017119⟩])))
 (.pay (.excess 34
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,356210148701058766774537567601119⟩,⟨0,0,36,356210148701058766774537598009829⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,196485895019343750954453824438477⟩,⟨4,4,28,278883184034178662110013649060045⟩,⟨2,2,30,362548401702199913639084572017119⟩])))))
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,267474606685014686062402516025553⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,256065473229922958974463780061337⟩,⟨2,2,32,267474462822910174385960028996063⟩])))
 (.cut 2 42
 (.pay (.excess 34
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,26,54509027793801657605122381840589⟩,⟨1,1,28,278883398014068333469298389418463⟩,⟨0,0,36,356210148701142930044373897839077⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,196485895019363350620032140836864⟩,⟨4,4,28,278883184034198261775591965458432⟩,⟨1,1,30,362548401702199913577511951269888⟩,⟨0,0,36,616078527792559055424343942103040⟩])))
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,356210148701142930044373897839077⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,278883184034198261775591788249088⟩,⟨2,3,26,362548401702199913543426870607872⟩,⟨0,0,30,352407202945087339913029441552384⟩]))))))
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,278883398013940359321925033394533⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,254797877031356612149916060352664⟩,⟨3,3,26,256065473229962158305620412858521⟩,⟨2,2,32,278883465713786257741158816940389⟩])))
 (.pay (.excess 34
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,32,267474617565287110901225443295589⟩,⟨0,0,36,285221727177628350148586433937893⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,196485949420858059681067569250304⟩,⟨4,4,28,278883465713786257741158615613440⟩,⟨1,1,30,362548404119923578711073958658048⟩,⟨0,0,36,616078781666989245233975413178368⟩])))))))

private theorem prooflrrlllrlrlrlll : Covers startlrrlllrlrlrlll :=
  Surge.covers (g := triallrrlllrlrlrlll) Level1.valid (by decide +kernel)

private def startlrrlllrlrlrllr : Start := ⟨33,37,37,38,34,43,17,24⟩

private def triallrrlllrlrlrllr : Guide :=
  (.cut 0 33
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,73523983852063367647626540351977⟩,⟨0,0,36,73523983852270893720765912318433⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,73523976598450803847237426216960⟩,⟨3,4,26,73524063641109816100538005061632⟩,⟨1,2,28,22818038423182794750435457499136⟩,⟨0,0,32,73523983852209788678711281713152⟩])))
 (.cut 0 34
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,362548401702199913580810769269218⟩,⟨0,0,36,353674847500990842317386354262506⟩])
 (.excess 36
 (.choose ⟨0,4,5,25,25⟩ [⟨3,3,26,343533498836603938417488091414681⟩,⟨1,1,32,362548401702199913580810769269218⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,4,24,344801073274377557810335441748121⟩,⟨3,3,30,344801229225936262384510325227999⟩,⟨2,2,32,343533642698776472558360021959138⟩]))))
 (.cut 2 37
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,267474607893880553854449671471583⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,196486102954476350011855472689357⟩,⟨4,4,28,612275499829335593842412100780237⟩,⟨3,3,30,613543150429563823199928626184671⟩,⟨2,2,32,362548402910997759084350443356639⟩])))
 (.cut 3 20
 (.cut 1 37
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,267474607893880553854449853923807⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,3,26,97609356136674456834750544871424⟩,⟨1,1,32,456354548536812554292087806230528⟩,⟨0,0,36,540019518375079984287474902892544⟩])))
 (.cut 0 35
 (.pay (.excess 34
 (.choose ⟨0,4,3,29,29⟩ [⟨1,1,30,174936114077488438255764023280095⟩,⟨0,0,36,174936121330835830215646359060965⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,174935843278104844483170872066048⟩,⟨2,2,32,174936121331043355943538566103040⟩,⟨1,1,34,174936145509559748379058571837440⟩,⟨0,0,36,174936251895038791995453587062784⟩])))
 (.cut 3 17
 (.pay (.excess 34
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,32,267474617565548824082771214336357⟩,⟨0,0,36,488045974330171113187665144447461⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,97609205020902041067423879135232⟩,⟨4,4,28,482975212350792904563673570213888⟩,⟨3,3,30,456354556999555004905779758104576⟩,⟨1,1,32,490581248934002438672022960603136⟩,⟨0,0,36,493116680698704517646263190028288⟩])))
 (.pay (.excess 34
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,267474610311993906394996149322085⟩,⟨0,0,34,456354709324208276353454051426789⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,97609205021208718187649300430848⟩,⟨3,3,28,456354556999555004905779758104576⟩,⟨2,2,32,540019648939271416847838182637568⟩,⟨0,0,34,493116552552310536704274716426240⟩]))))))
 (.cut 1 37
 (.pay (.excess 34
 (.choose ⟨0,4,3,29,29⟩ [⟨1,1,30,267474607893880553854449671471583⟩,⟨0,0,36,285221729595697891837984110543333⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨5,5,26,196486102954476350011855290237135⟩,⟨2,2,28,362548402910997758966702411874783⟩,⟨1,1,34,285221717506439695691692363481573⟩])))
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,285221717506001585519941761630693⟩])
 (.pop 35
 (.excess 36
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,278883318224888146180126128734208⟩,⟨2,3,26,362548402911266389871889150377984⟩,⟨0,0,30,352407202944936307195925944598528⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,362548257839951286873522600673280⟩,⟨1,1,30,352407202945143833066755682467840⟩,⟨0,0,36,627487410999970381857038945746944⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,362548405329114570271762710265856⟩,⟨1,1,30,352407202945095410354765830291456⟩,⟨0,0,36,627487410999916194833294684061696⟩])))))))))

private theorem prooflrrlllrlrlrllr : Covers startlrrlllrlrlrllr :=
  Surge.covers (g := triallrrlllrlrlrllr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrlrlrll : Covers startlrrlllrlrlrll :=
  Surge.join 1 36 prooflrrlllrlrlrlll prooflrrlllrlrlrllr (by decide +kernel)

private def startlrrlllrlrlrlr : Start := ⟨33,37,34,38,44,53,17,24⟩

private def triallrrlllrlrlrlr : Guide :=
  (.cut 1 36
 (.cut 0 33
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,10141562643918016776803365945522⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,73524092655329486851638526214322⟩,⟨1,1,34,73524072103590553399644021326305⟩,⟨0,0,36,353674854754099579382878377607664⟩])))
 (.cut 3 20
 (.cut 2 49
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,97609156663974172339176304804049⟩])
 (.excess 34
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,97609148201394283685121298006169⟩,⟨3,4,26,97609156663875021089780102332747⟩,⟨1,1,30,97609156663974172339176304804319⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,97609189304872150684767819399321⟩,⟨3,3,26,97609156663922290871468983058763⟩,⟨2,2,32,456354471165620050918040439620063⟩]))))
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,285221657059920436206552796365028⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨1,2,24,97609156663974172339176328921088⟩,⟨0,0,32,285221657059920436206552820482048⟩])))
 (.pay (.excess 34
 (.choose ⟨0,1,2,26,26⟩ [⟨2,4,22,97609208647784415768230803538125⟩,⟨1,1,28,97609156663922290871468996690148⟩,⟨0,0,36,285221904889713457205533635248555⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,97609208647784415768230803537920⟩,⟨1,2,28,515934286325807477345863710277632⟩,⟨0,0,32,545090277936500484512357811224576⟩])))))
 (.cut 0 35
 (.cut 2 48
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,128032832724820664059848752627921⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,196485895019363350620032140837069⟩,⟨3,4,26,117891557805213127829491123486925⟩,⟨1,1,30,267474531731613869989478544703697⟩])))
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,285221724759768640477591915987429⟩,⟨0,0,36,285221657059922742058358132441515⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,278883318224964238999430357843968⟩,⟨1,2,28,356210158372397301118290028920832⟩,⟨0,0,32,616078553180001267331556610932736⟩]))))
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,285221657059922742058358102032612⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,32,285221657059922742058358102032612⟩,⟨0,0,36,285221657059922742058358132441515⟩])))
 (.pay (.excess 34
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,117891557805145105460719319515341⟩,⟨2,4,24,267474402376551171329709954826445⟩,⟨1,1,28,285221657059922742058358102032612⟩,⟨0,0,36,285221657059922742058358132441515⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨3,3,24,267474389078367155568789033058509⟩,⟨2,2,32,285221657059922742058358102032612⟩,⟨1,1,34,285221657059922742058358132441515⟩])))))
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,285221658268856632024563505430756⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨3,4,24,117891557805085153542479601991885⟩,⟨2,3,28,267474617565287110815463536328909⟩,⟨1,1,32,285221658268856632024563505430756⟩])))
 (.cut 2 51
 (.pay (.excess 34
 (.choose ⟨0,3,4,28,28⟩ [⟨3,4,24,117891621878153593117825861419365⟩,⟨1,1,28,128033052749327904272835266216145⟩,⟨0,0,36,285221728386554170069979352793515⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,278883248107138727107907369828352⟩,⟨1,2,28,356210160790409196632401813438464⟩,⟨0,1,32,631290342248860796371815583711232⟩,⟨0,0,36,391704378805725439720935631355904⟩])))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,391704378805725439720935631356403⟩,⟨0,0,36,391704642351554115789260554502644⟩])))))))
 (.cut 0 33
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,353674854754237930165741338755568⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,73524072103590553642636091064801⟩,⟨0,0,34,353674641983294830912511198364151⟩])))
 (.cut 3 20
 (.cut 2 48
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,285221877084269726273463702782161⟩])
 (.excess 36
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,97609208647784415768230803537920⟩,⟨1,2,28,456354651295567173453807029846016⟩,⟨0,1,32,540019670699734408652255409471488⟩,⟨0,0,36,545090277936350604716758921117696⟩])
 (.pop 34
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,82397376057551569473095629537280⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,97609356136674456790770079760384⟩,⟨3,3,28,456354547327886734677458631524352⟩,⟨2,2,32,540019488151875694790870217785344⟩,⟨0,0,34,493116552552259808158072234311680⟩])))))
 (.cut 2 52
 (.pay (.excess 34
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,117891618251436086192178054824315⟩,⟨1,1,24,97609156663974172339176304804049⟩,⟨0,0,36,285221904889713457205533635248555⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,456354651295567173453807005728768⟩,⟨2,3,28,540019647730143835974301071179776⟩,⟨0,0,30,493116552552258655236567647387648⟩])))
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,285221904889713457205533635248555⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,545090250131056753580287884001707⟩,⟨1,1,34,545090277936500484512357811225075⟩,⟨0,0,36,641431814223282390123295363039736⟩])))))
 (.cut 2 50
 (.pay (.excess 36
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,278883244480421220138278896795853⟩,⟨2,4,24,362548401702131891314293234204881⟩,⟨2,3,28,285221724759616454696047271215332⟩,⟨1,2,30,285221724759616455125956341793253⟩,⟨1,1,34,285221657059770556717717674525099⟩,⟨0,0,36,391704382432342642475682803745267⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,4,24,362548401702131891314293234204881⟩,⟨2,2,30,616078531419184328916595878396389⟩])))
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,391704382432492522271281693852147⟩,⟨0,0,36,391704382432492522350446531052027⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,32,391704382432492522271281693852147⟩,⟨0,0,36,394239702975762094987506738004475⟩])))))))

private theorem prooflrrlllrlrlrlr : Covers startlrrlllrlrlrlr :=
  Surge.covers (g := triallrrlllrlrlrlr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrlrlrl : Covers startlrrlllrlrlrl :=
  Surge.join 2 43 prooflrrlllrlrlrll prooflrrlllrlrlrlr (by decide +kernel)

private def startlrrlllrlrlrr : Start := ⟨38,42,34,38,34,53,17,24⟩

private def triallrrlllrlrlrr : Guide :=
  (.cut 2 43
 (.cut 1 36
 (.cut 3 20
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,34,10634102849627775120630018016889798832⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,77095278264544451928588525131318427648⟩,⟨1,1,28,77095439256337512699887913664453279744⟩,⟨0,0,36,77095586303926822856004948420764631040⟩])))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,10634091440772373066565404546560950448⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,361550230354218840064831527376344055808⟩,⟨1,1,32,77095586303926822856004948420764631040⟩,⟨0,0,36,77095576162981940136727113940829470720⟩]))))
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,10634102849676132153414603183878045872⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,3,26,77095479821066050566757664370888540160⟩,⟨2,2,32,77095502638776854674886927595429953536⟩,⟨0,0,34,77095586303926822856004948421266898944⟩])))
 (.pay (.excess 34
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,34,77095586303926822856004948421243830757⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨5,5,26,361550270918961885041536504099278684373⟩,⟨2,2,28,77095586303861540861745454980306829488⟩,⟨1,1,34,77095586303926822856004948421243830757⟩])))))
 (.cut 1 37
 (.pay (.excess 34
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,77095491230066523790657202911882248408⟩,⟨0,0,36,77095586303926822856004948421243830757⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,361550270918961885041536504099278684160⟩,⟨4,4,28,361550293736748851476301638495407964160⟩,⟨1,1,30,77095586303926822856004948421266898944⟩,⟨0,0,36,77095576162748617721019040985378717696⟩])))
 (.cut 3 20
 (.pay (.excess 34
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,34,77095586303926822856004948421243830757⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,77095439256246843263416852760234033152⟩,⟨3,3,28,77095586303807139174498523565908819968⟩,⟨2,2,32,77095576162722021030169736447138988032⟩,⟨0,0,34,77095849975278267018570049046280404992⟩])))
 (.pay (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,77095576162748617721019040985378718204⟩,⟨0,0,36,77095607854013623426754363176173699581⟩])))))
 (.cut 1 36
 (.cut 3 18
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,102350683708365543237810787252867956952⟩])
 (.excess 34
 (.choose ⟨0,3,5,25,25⟩ [⟨2,2,24,77095439256343557483477468427679957167⟩,⟨1,1,34,77095508977126569953084238698738876632⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,77095439256343557483477468427679957167⟩,⟨2,2,32,77095739689535811490835311098722255064⟩]))))
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,10634109187927924414858856222535188696⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,77095341647150625756622348497436278784⟩,⟨2,3,28,77095491229921452687691761392298229760⟩,⟨1,2,30,77095351788499289759603423645354950656⟩,⟨0,0,32,77095508977183389475829498307056500736⟩])))
 (.cut 2 52
 (.pay (.excess 34
 (.choose ⟨0,3,4,28,28⟩ [⟨3,4,24,77095341647150625756622348497420550319⟩,⟨1,1,28,77095351788499289759603423645354950872⟩,⟨0,0,36,77095508977266805685965536533062615550⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,77095502638776854741756374862611349504⟩,⟨3,4,26,77095491229921452687691761392298229760⟩,⟨2,3,28,77095579965607330840895693051931918336⟩,⟨1,2,30,77095508977265596431563293090936520704⟩,⟨0,1,32,370855242114347075843228730581743304704⟩,⟨0,0,36,370855259861455479099545466157658013696⟩])))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,370855259861455479099545466157658014195⟩,⟨0,0,36,370855259861455479099545491446425453057⟩])))))
 (.cut 3 18
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,77095508977266805357382907720111227356⟩,⟨0,0,36,77095508977266805685965536533062615550⟩])
 (.pop 39
 (.excess 36
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,655375984124312429469516029755906⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,456354293453464615685595914567680⟩,⟨3,3,28,515933854739229922951132726951936⟩,⟨0,0,32,656643367551397262616817997709312⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,77095439256337512699887798215915864064⟩,⟨3,3,28,77095739689534602518898671358485463040⟩,⟨0,0,32,77095880398907179283092748956493414400⟩]))))
 (.cut 2 50
 (.pay (.excess 36
 (.choose ⟨0,3,4,28,28⟩ [⟨4,5,24,77095491229921452687691761392282501295⟩,⟨2,3,26,77095579965607330840895693051931918552⟩,⟨1,2,30,77095579965699209479887565975104520677⟩,⟨1,1,34,77095508977265596699041082159725019646⟩,⟨0,0,36,370855242114347075843228730581743305203⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,4,24,77095586303861540861745454980306829488⟩,⟨2,2,30,77095855045879459005667690759700087269⟩])))
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,370855259861455479099545466157658014195⟩,⟨0,0,36,370855259861455479099545491446425453057⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,370855259861455479108768838194512790003⟩,⟨0,0,36,77095882934193873013639343098094944763⟩])))))))

private theorem prooflrrlllrlrlrr : Covers startlrrlllrlrlrr :=
  Surge.covers (g := triallrrlllrlrlrr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrlrlr : Covers startlrrlllrlrlr :=
  Surge.join 0 37 prooflrrlllrlrlrl prooflrrlllrlrlrr (by decide +kernel)

private theorem prooflrrlllrlrl : Covers startlrrlllrlrl :=
  Surge.join 3 16 prooflrrlllrlrll prooflrrlllrlrlr (by decide +kernel)

private def startlrrlllrlrr : Start := ⟨33,42,39,42,34,53,8,24⟩

private def startlrrlllrlrrl : Start := ⟨33,42,39,42,39,53,8,16⟩

private def startlrrlllrlrrll : Start := ⟨33,33,39,42,39,53,8,16⟩

private def triallrrlllrlrrll : Guide :=
  (.pay (.choose ⟨2,1,0,25,25⟩ [⟨0,0,18,73523821855979327943416639127552⟩]))

private theorem prooflrrlllrlrrll : Covers startlrrlllrlrrll :=
  Surge.covers (g := triallrrlllrlrrll) Level1.valid (by decide +kernel)

private def startlrrlllrlrrlr : Start := ⟨34,42,39,42,39,53,8,16⟩

private def startlrrlllrlrrlrl : Start := ⟨34,38,39,42,39,53,8,16⟩

private def startlrrlllrlrrlrll : Start := ⟨34,38,39,42,39,53,8,12⟩

private def startlrrlllrlrrlrlll : Start := ⟨34,38,39,42,39,40,8,12⟩

private def triallrrlllrlrrlrlll : Guide :=
  (.pay (.excess 36
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,163526986666864400134668197822464⟩,⟨2,3,28,550160420945400187205791850168320⟩,⟨1,2,30,529878580745999787276465550131200⟩,⟨0,1,32,661714060621936883223117302857728⟩,⟨0,0,36,503257920558920258493740310593536⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,556498672737615514598646191489024⟩,⟨4,4,28,664248974965940833340495138652160⟩,⟨2,2,30,429733962094544675081087025676288⟩,⟨1,1,34,471566471796696314982012800729088⟩,⟨0,0,36,666784850406421016386902605955072⟩])))

private theorem prooflrrlllrlrrlrlll : Covers startlrrlllrlrrlrlll :=
  Surge.covers (g := triallrrlllrlrrlrlll) Level1.valid (by decide +kernel)

private def startlrrlllrlrrlrllr : Start := ⟨34,38,39,42,41,53,8,12⟩

private def startlrrlllrlrrlrllrl : Start := ⟨34,38,39,42,41,42,8,12⟩

private def triallrrlllrlrrlrllrl : Guide :=
  (.pay (.excess 36
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,163526986666864400134668318408704⟩,⟨1,2,28,529878580745809555228205580812288⟩,⟨0,0,32,503257920558920258493740525551616⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,664248974965940833340495138652160⟩,⟨3,3,28,429733962094354443032826895925248⟩,⟨2,2,32,471566471796438060564980867006464⟩,⟨1,1,34,666784850406421016386902605955072⟩,⟨0,0,36,669320154024932028738105585434624⟩])))

private theorem prooflrrlllrlrrlrllrl : Covers startlrrlllrlrrlrllrl :=
  Surge.covers (g := triallrrlllrlrrlrllrl) Level1.valid (by decide +kernel)

private def startlrrlllrlrrlrllrr : Start := ⟨34,38,39,42,43,53,8,12⟩

private def triallrrlllrlrrlrllrr : Guide :=
  (.cut 0 36
 (.cut 1 40
 (.cut 2 48
 (.cut 0 34
 (.pay (.excess 38
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,82397376057551569473095933624320⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,82397376057551569473095629537280⟩,⟨0,0,36,174935949663581582350015161958400⟩])))
 (.cut 3 9
 (.pay (.excess 36
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,41832530253872126647329477361664⟩,⟨2,3,28,439874818725597263664790586261504⟩,⟨1,2,30,461425292382107471649431825154048⟩,⟨0,0,32,671855457642828533805307324792832⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,432269040852720652940321629405184⟩,⟨4,4,28,458889953705158130793505607385088⟩,⟨2,2,30,461425258532184522439814933381120⟩,⟨0,0,34,524807848990246684889686583803904⟩])))
 (.cut 2 46
 (.pay (.excess 36
 (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,503257920558921411415244917440512⟩,⟨0,0,32,501990116425328534489840318676992⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,4,26,466495864560082424878166246948864⟩,⟨2,2,30,479172380233563749821689700024320⟩,⟨1,1,34,528610803208637744213854580113408⟩,⟨0,0,36,673123110661270419776414299455488⟩])))
 (.pay (.excess 38
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,466495607058882846962152381612032⟩,⟨2,3,26,503257920558921411544987686928384⟩,⟨1,2,30,501990116425114091089983660097536⟩,⟨0,0,32,528610803208783012323435261984768⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,503257920558921411544987289518080⟩,⟨2,2,32,528610803208423300813997706575872⟩,⟨0,0,34,673123110661270419776414299455488⟩]))))))
 (.cut 3 9
 (.pay (.excess 34
 (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,498187160997650791132195832463360⟩,⟨0,0,32,507060723661881319871590453739520⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,534949063463473312411171131752980⟩])))
 (.cut 0 35
 (.pay (.excess 34
 (.choose ⟨1,0,0,25,25⟩ [⟨0,2,28,174936259148378113365165909999616⟩,⟨0,0,32,174936268819936855917508876566528⟩])
 (.excess 38
 (.choose ⟨0,1,3,25,21⟩ [⟨4,5,24,174935842069013004311516465332429⟩,⟨3,3,26,174935843277896165690837222556127⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,4,26,174935843277958423452085802500096⟩,⟨2,2,30,174936261566381938230833119756288⟩,⟨0,0,34,174936292998655009473398348709888⟩]))))
 (.pay (.excess 36
 (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,501990116425314699431785036513280⟩,⟨0,0,32,545090404874067796793344437256192⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,456354332139352556498991355789312⟩,⟨3,3,28,501990130932424534807335132987392⟩,⟨0,0,32,534949063463624345128274069815296⟩]))))))
 (.cut 2 46
 (.pay (.excess 36
 (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,503257920558920258493740310593536⟩,⟨0,0,32,501990116425265123807086942093312⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,466495459570035463809883311177728⟩,⟨4,4,28,471566653135676478876317443424256⟩,⟨3,3,30,479172559154904412043583653150720⟩,⟨2,2,32,669320154024844406703755465064448⟩,⟨1,1,34,679461369706916149334546149539840⟩,⟨0,0,36,681996672116298428047937358528512⟩])))
 (.cut 3 11
 (.pay (.excess 36
 (.choose ⟨1,0,0,25,25⟩ [⟨0,2,28,501990116425112938168479072124928⟩,⟨0,0,32,545090277936502790355367024918528⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,476637060899541661899043983327232⟩,⟨3,3,28,683264152257749742582507396661248⟩,⟨1,1,32,534949063463473312411170572861440⟩,⟨0,0,36,685799627543743280977977261686784⟩])))
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,545090277936502790355367024919070⟩,⟨0,0,36,363816242103865985941338466550303⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,476637060899541661899044217159680⟩,⟨4,4,28,528610792328241956999438865006592⟩,⟨1,1,30,534949063463472159489666524905472⟩,⟨0,0,36,685799627543743280977977832112128⟩]))))))
 (.cut 3 8
 (.pay (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,97609422627637193735025446617088⟩,⟨0,0,30,504525420043369154724227192979456⟩])
 (.excess 36
 (.choose ⟨0,1,4,25,14⟩ [⟨4,4,26,97609422627637193735025462345932⟩])
 (.choose ⟨0,1,4,25,13⟩ [⟨5,5,26,431001530487661526328658603540684⟩]))))
 (.cut 2 46
 (.pay (.excess 36
 (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,503257920559021715586145713127424⟩,⟨0,0,32,501990116425214395252088147804160⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,429733879887412544340078763180032⟩,⟨4,4,28,471566653135464341319469783580672⟩,⟨3,3,30,666784847988463308379220426620928⟩,⟨2,2,32,669320154024469707214758239797248⟩,⟨1,1,34,679461380587317701147689039691776⟩,⟨0,0,36,680729021516258124555922943508480⟩])))
 (.cut 2 48
 (.pay (.excess 38
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,529878277305442667058318530314240⟩,⟨2,3,26,503257920559021715586146087469056⟩,⟨1,2,30,501990116425214395252088381636608⟩,⟨0,0,32,532413758635832413464367551479808⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,661713939729178524813975449763840⟩,⟨3,3,28,692137859993027896409154490728448⟩,⟨2,2,32,679461228262307024037984904151040⟩,⟨0,0,34,680729021516266195006455191437312⟩])))
 (.cut 1 41
 (.pay (.excess 38
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,443678036490062571258600140832768⟩,⟨3,4,26,499454662900104664924455085015040⟩,⟨1,2,28,501990116425214395252088381636608⟩,⟨0,0,32,534949198862758127949716069023744⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,443678036490062571258599926923264⟩,⟨3,3,28,501990114007362756022829798391808⟩,⟨0,0,32,534949198863237743295632278290432⟩])))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,680729021516266195006455191437312⟩,⟨0,0,32,685799627544009605845541443338240⟩])))))))

private theorem prooflrrlllrlrrlrllrr : Covers startlrrlllrlrrlrllrr :=
  Surge.covers (g := triallrrlllrlrrlrllrr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrlrrlrllr : Covers startlrrlllrlrrlrllr :=
  Surge.join 2 42 prooflrrlllrlrrlrllrl prooflrrlllrlrrlrllrr (by decide +kernel)

private theorem prooflrrlllrlrrlrll : Covers startlrrlllrlrrlrll :=
  Surge.join 2 40 prooflrrlllrlrrlrlll prooflrrlllrlrrlrllr (by decide +kernel)

private def startlrrlllrlrrlrlr : Start := ⟨34,38,39,42,39,53,13,16⟩

private def startlrrlllrlrrlrlrl : Start := ⟨34,38,39,42,39,40,13,16⟩

private def triallrrlllrlrrlrlrl : Guide :=
  (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,267474606685014686158060028690911⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,693405064499665581544613611569152⟩,⟨4,4,28,694672589371608571024676145332224⟩,⟨3,3,30,695940640126283092824449211170816⟩,⟨2,2,32,484242991097094602389128950579200⟩,⟨0,0,34,485510642906317826829671657897984⟩])))

private theorem prooflrrlllrlrrlrlrl : Covers startlrrlllrlrrlrlrl :=
  Surge.covers (g := triallrrlllrlrrlrlrl) Level1.valid (by decide +kernel)

private def startlrrlllrlrrlrlrr : Start := ⟨34,38,39,42,41,53,13,16⟩

private def startlrrlllrlrrlrlrrl : Start := ⟨34,38,39,42,41,41,13,16⟩

private def triallrrlllrlrrlrlrrl : Guide :=
  (.pay (.excess 34
 (.choose ⟨0,4,3,29,29⟩ [⟨1,1,30,267474606685153036782593315439071⟩,⟨0,0,36,362548401702131891700221839671781⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,574245908078212017803923510263808⟩,⟨4,4,28,695940239971836800426172848537600⟩,⟨3,3,30,484242859324180264740895070355456⟩,⟨2,2,32,485510844796860527394673167171584⟩,⟨0,0,34,699743797444426291152521594404864⟩])))

private theorem prooflrrlllrlrrlrlrrl : Covers startlrrlllrlrrlrlrrl :=
  Surge.covers (g := triallrrlllrlrrlrlrrl) Level1.valid (by decide +kernel)

private def startlrrlllrlrrlrlrrr : Start := ⟨34,38,39,42,42,53,13,16⟩

private def startlrrlllrlrrlrlrrrl : Start := ⟨34,36,39,42,42,53,13,16⟩

private def triallrrlllrlrrlrlrrrl : Guide :=
  (.cut 1 40
 (.cut 2 42
 (.pay (.excess 34
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,26,54509085822311327319103768625483⟩,⟨1,1,28,97609156663974172339176303755743⟩,⟨0,0,36,490581217501881553362735185527269⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,481707338099224635773026169782272⟩,⟨4,4,28,695940239971836800382192383426560⟩,⟨3,3,30,701011217139753798523223355162624⟩,⟨1,1,32,485510642906445801116683017912320⟩,⟨0,0,36,673123138466439755686156406095872⟩])))
 (.cut 0 34
 (.pay (.excess 38
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,82397376057551569473095933624320⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,2,24,82397376057551569473095629537280⟩,⟨0,0,32,174935949663518171667261785374720⟩])))
 (.cut 2 45
 (.pay (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨1,3,22,97609156664182851131509953265664⟩,⟨0,0,28,456354548537088102677923491741696⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,482975064861633079821095344799744⟩,⟨4,4,28,701011113172203640023130394591232⟩,⟨3,3,30,490581248934009356213145229590528⟩,⟨2,2,32,699743597971667207448006630572032⟩,⟨0,0,34,673123110661270419776414299455488⟩])))
 (.cut 2 50
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,673123110661270419776414696866176⟩])
 (.excess 38
 (.choose ⟨1,1,0,25,25⟩ [⟨3,3,26,456354547327947839663437790576640⟩,⟨0,0,32,673123110661270419776414518607872⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,456354402257057011778765711212544⟩,⟨4,4,28,490581113534110033503848430043136⟩,⟨3,3,30,540019488151936799776849029758976⟩,⟨0,0,32,673123110661270419776414299455488⟩]))))
 (.pay (.excess 36
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,97609211065637207918993929666764⟩,⟨2,4,24,456354547328162283063294664114533⟩,⟨2,3,28,488045753096502856971787927814501⟩,⟨1,2,30,673123110661270419776414696866176⟩,⟨1,1,34,704814078271081567580481188266411⟩,⟨0,0,36,704814078271396315151238490489260⟩])
 (.excess 38
 (.choose ⟨0,1,2,25,24⟩ [⟨3,4,24,456354547328162283063294664114533⟩,⟨2,2,30,673123110661270419776414696866176⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,456354490508434317775866451460096⟩,⟨4,4,28,540019518375296733542435490103296⟩,⟨1,1,30,493116552552326677605339451359232⟩,⟨0,0,36,704814358742186465513210301644800⟩]))))))))
 (.cut 0 34
 (.pay (.excess 38
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,82397376057551569473095933624320⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,174935869874212315782354963529728⟩,⟨1,2,30,174935949663518171667261785374720⟩,⟨0,0,32,353674604506951828524335064154112⟩])))
 (.cut 2 44
 (.pay (.excess 38
 (.choose ⟨1,0,0,25,25⟩ [⟨0,2,28,485510642906325897280204408094720⟩,⟨0,0,32,673123110661125151666834055888896⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,701011113171986890780264307359744⟩,⟨2,2,28,485510642906325897280203905826816⟩,⟨1,1,34,673123110661270419776414299455488⟩,⟨0,0,36,704814408308065518424956772286464⟩])))
 (.cut 0 35
 (.pay (.excess 36
 (.choose ⟨0,1,2,26,26⟩ [⟨2,3,22,174935843277836213772597874131301⟩,⟨1,2,30,174936424771576264988210337153408⟩,⟨1,1,34,174936172105937003264141763281323⟩,⟨0,0,36,174936461039526097727782961283500⟩])
 (.excess 38
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,174935897679559201512547059499008⟩,⟨2,3,26,174936121331050273606706625773568⟩,⟨0,0,30,174936338937633240644496182476800⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,174936121331050273618801651089408⟩,⟨2,2,30,174936424771576264988210158895104⟩,⟨0,0,34,712420315536291904974670439383040⟩]))))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,2,3,27,27⟩ [⟨3,5,22,97609212274763635875424565723493⟩,⟨2,3,26,515934135210281786780523089101009⟩,⟨1,2,30,673122961963492605504917795242368⟩,⟨0,0,34,363816395637751754119469075530291⟩])
 (.excess 38
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,456354556999555004910178038448128⟩,⟨0,0,30,583119832211430937959368788803584⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,456354332139352556589151543099392⟩,⟨4,4,28,540019496614618145408960450002944⟩,⟨1,1,30,493116552552567638199802282377216⟩,⟨0,0,36,704814410725922922251843000074240⟩]))))
 (.cut 2 51
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,704814077062396708328317542990387⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,490581123205717198746190978482176⟩,⟨1,1,28,673123110661368418104306284101632⟩,⟨0,0,36,704814416770552020419546873593856⟩])))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,704814410725922922251843000074806⟩,⟨0,0,36,704814410725922922251843146875447⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,655376033690244516463710578933760⟩,⟨0,0,36,704814422815181118498189856473088⟩])))))))))

private theorem prooflrrlllrlrrlrlrrrl : Covers startlrrlllrlrrlrlrrrl :=
  Surge.covers (g := triallrrlllrlrrlrlrrrl) Level1.valid (by decide +kernel)

private def startlrrlllrlrrlrlrrrr : Start := ⟨37,38,39,42,42,53,13,16⟩

private def triallrrlllrlrrlrlrrrr : Guide :=
  (.cut 1 40
 (.cut 2 45
 (.pay (.excess 36
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,97609422627616441147942737281024⟩,⟨1,2,28,362548404119947790058272674807808⟩,⟨0,0,32,540019670699698668076816504193024⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,482975205096998179202940297805824⟩,⟨4,4,28,723828819140361765568677767282688⟩,⟨3,3,30,538751837551671676866314186522624⟩,⟨2,2,32,699743494003802301222124861259776⟩,⟨0,0,34,725096788897349943840649433317376⟩])))
 (.cut 2 50
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,285221981051838331655069369369149⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,362548398075318691985126781353984⟩,⟨4,4,28,538751831507042578711804666445824⟩,⟨3,3,30,540019428914534745150981562957824⟩,⟨0,0,32,725096788897464083069605913821184⟩])))
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,391704631471009601380792438620734⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,731435092673555370417277403923007⟩])))))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,2,3,27,27⟩ [⟨3,5,22,97609422627618746990951950975153⟩,⟨2,3,26,515934120702918308583799532814793⟩,⟨1,2,30,285221658268644494549079722820157⟩,⟨0,0,34,391704631471009601380792438620734⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,362548398075318691903762920898560⟩,⟨4,4,28,540019482107270808113301389574144⟩,⟨1,1,30,583119832210920193724031862571008⟩,⟨0,0,36,731435092673555370417277403922432⟩])))
 (.cut 2 47
 (.pay (.excess 36
 (.choose ⟨1,0,0,25,25⟩ [⟨0,2,28,540019518375045396633540491214848⟩,⟨0,0,32,616078787711406205445708905971712⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,4,26,485510512342086042003452651896832⟩,⟨1,1,30,725096788897349943840649433317376⟩,⟨0,0,36,732702745691574134597514961092608⟩])))
 (.pay (.excess 38
 (.choose ⟨2,1,0,25,25⟩ [⟨3,5,22,362548398075318691903762706989056⟩,⟨2,4,24,540019428914534745150981329125376⟩,⟨0,0,26,583119872105472241006794388799488⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,616078787711422346346773381906432⟩,⟨1,1,28,655376056659795889801712779657216⟩,⟨0,0,36,737773351719325615892631627235328⟩]))))))

private theorem prooflrrlllrlrrlrlrrrr : Covers startlrrlllrlrrlrlrrrr :=
  Surge.covers (g := triallrrlllrlrrlrlrrrr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrlrrlrlrrr : Covers startlrrlllrlrrlrlrrr :=
  Surge.join 0 36 prooflrrlllrlrrlrlrrrl prooflrrlllrlrrlrlrrrr (by decide +kernel)

private theorem prooflrrlllrlrrlrlrr : Covers startlrrlllrlrrlrlrr :=
  Surge.join 2 41 prooflrrlllrlrrlrlrrl prooflrrlllrlrrlrlrrr (by decide +kernel)

private theorem prooflrrlllrlrrlrlr : Covers startlrrlllrlrrlrlr :=
  Surge.join 2 40 prooflrrlllrlrrlrlrl prooflrrlllrlrrlrlrr (by decide +kernel)

private theorem prooflrrlllrlrrlrl : Covers startlrrlllrlrrlrl :=
  Surge.join 3 12 prooflrrlllrlrrlrll prooflrrlllrlrrlrlr (by decide +kernel)

private def startlrrlllrlrrlrr : Start := ⟨39,42,39,42,39,53,8,16⟩

private def triallrrlllrlrrlrr : Guide :=
  (.cut 2 40
 (.pay (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨1,2,24,77095439256337512699887913664453279744⟩,⟨0,0,32,77095680110071239744980659176801828864⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,77095917160599291498798044120954699776⟩,⟨4,4,28,77095918428263190063228808862799757312⟩,⟨3,3,30,77095919696409449884417773632657293312⟩,⟨2,2,32,77095707998760420695927641777605967872⟩,⟨0,0,34,370855096334836325676237597384233713664⟩])))
 (.cut 3 8
 (.pay (.excess 36
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,32,370855352400165693098079652629708800000⟩])
 (.choose ⟨0,1,4,25,13⟩ [⟨5,5,26,77095654757437628951555374884364222639⟩])))
 (.cut 2 41
 (.pay (.excess 36
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,77095680110406112197013667366797574731⟩,⟨0,0,36,77095762507580279079061618972490203724⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,77095798001442870045234303430853394432⟩,⟨4,4,28,77095919696409449884417773632657293312⟩,⟨3,3,30,77095707998760420695927641777605967872⟩,⟨2,2,32,370855096334836325358031262112743948288⟩,⟨0,0,34,370855310567788972909960168614075039744⟩])))
 (.cut 3 12
 (.cut 2 46
 (.pay (.excess 36
 (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,77095795466489840383927984740716511232⟩,⟨0,0,32,77095725745709245682949893086366400512⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,77095782789667099872394755021410926592⟩,⟨4,4,28,77095970402272671879585391285758853120⟩,⟨3,3,30,77095971669923272107814792782462058496⟩,⟨2,2,32,77095972937573872336043950187583897600⟩,⟨1,1,34,77095974205243815432727417972211056640⟩,⟨0,0,36,77095904484615545808143205876168130560⟩])))
 (.cut 1 41
 (.pay (.excess 38
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,77095667433462478809524271430740475904⟩,⟨3,4,26,77095723210088889145612884676543774720⟩,⟨1,2,28,77095725745709245682949893086549901312⟩,⟨0,0,32,77095806875356122770368891280082075648⟩])
 (.choose ⟨0,1,1,26,24⟩ [⟨0,0,36,370855266200072366912396196647568147027⟩])))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,77095904484615545808143205876168130560⟩,⟨0,0,32,77095981811305786413055977684826324992⟩]))))
 (.cut 1 39
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,77095508977465069136459474683350221256⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,77095439256342348428530529833965322240⟩,⟨3,3,28,77095739689535811444718450914404335616⟩,⟨0,0,32,77095806875356122770368891279820980224⟩])))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,3,4,28,28⟩ [⟨4,5,24,77095439256342348428530529833965322415⟩,⟨2,3,26,77095739689535811444718450914404335792⟩,⟨1,2,30,77095739689674837913974133269507080648⟩,⟨0,0,34,370855193943612177589497300628071776733⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,370855067178327294564108770557333340160⟩,⟨4,4,28,370855150843363623692818439673721389056⟩,⟨3,3,30,370855193943623057921873772916721582080⟩,⟨0,0,32,370855266200072366583813567834616758272⟩])))
 (.cut 2 51
 (.pay (.excess 40
 (.choose ⟨1,0,0,25,25⟩ [⟨0,2,28,370855335920689756722265638147071148032⟩,⟨0,0,32,370855266200072367006935760025329598464⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,77095762507240570923749604709005000704⟩,⟨1,1,28,77095948852223348810524277824636846080⟩,⟨0,0,36,77095939978838396827664890365638344704⟩])))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,370855266200072366979265643914765271640⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,77095879131605959095194399702895296512⟩,⟨0,0,36,77095986881580568532621254746584383488⟩]))))))))))

private theorem prooflrrlllrlrrlrr : Covers startlrrlllrlrrlrr :=
  Surge.covers (g := triallrrlllrlrrlrr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrlrrlr : Covers startlrrlllrlrrlr :=
  Surge.join 0 38 prooflrrlllrlrrlrl prooflrrlllrlrrlrr (by decide +kernel)

private theorem prooflrrlllrlrrl : Covers startlrrlllrlrrl :=
  Surge.join 0 33 prooflrrlllrlrrll prooflrrlllrlrrlr (by decide +kernel)

private def startlrrlllrlrrr : Start := ⟨33,42,39,42,39,53,17,24⟩

private def startlrrlllrlrrrl : Start := ⟨33,42,39,42,39,39,17,24⟩

private def triallrrlllrlrrrl : Guide :=
  (.pay (.excess 34
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,77095491230534378146259226543345631835⟩,⟨0,0,34,77095586303720096650378435949665190373⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,23926716199420379802276967260493971935⟩,⟨3,3,28,23926466472932760347311540713923019231⟩,⟨2,2,32,23926456331727958521476844411246608987⟩])))

private theorem prooflrrlllrlrrrl : Covers startlrrlllrlrrrl :=
  Surge.covers (g := triallrrlllrlrrrl) Level1.valid (by decide +kernel)

private def startlrrlllrlrrrr : Start := ⟨33,42,39,42,40,53,17,24⟩

private def startlrrlllrlrrrrl : Start := ⟨33,37,39,42,40,53,17,24⟩

private def startlrrlllrlrrrrll : Start := ⟨33,37,39,42,40,53,17,20⟩

private def triallrrlllrlrrrrll : Guide :=
  (.cut 0 33
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,73523821855979327943416639127552⟩]))
 (.cut 2 46
 (.cut 0 34
 (.pay (.excess 38
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,82397376057551569473095629537280⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,82397376057671473309574741622784⟩,⟨0,0,32,353674604506680891970752455114752⟩])))
 (.cut 0 35
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,174936121331050273615502937948645⟩])
 (.excess 36
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,174935843278104844483170872066048⟩,⟨0,0,30,174936297834219937351362225897472⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,174936115286414258065006756102144⟩,⟨3,3,30,174936297834213019822335090229248⟩,⟨1,1,32,174936452576870116133477559566336⟩,⟨0,0,36,174936520276808248273080020893696⟩]))))
 (.cut 2 41
 (.pay (.excess 36
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,456354709324208276349056004915685⟩,⟨0,0,36,540019745653731285177145981141603⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,456354549746000087218004709867520⟩,⟨4,4,28,777070158857297043484445669064704⟩,⟨3,3,30,540019648939271416847838182637568⟩,⟨0,0,32,702279102271603715729239673143296⟩])))
 (.cut 1 39
 (.pay (.excess 36
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,456354556999555004820018068193637⟩,⟨1,1,34,456354709324208276353454051426789⟩,⟨0,0,36,540019745653731285177145981141606⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,3,26,456354556999555004905779975159808⟩,⟨0,0,32,493116680698447416150736102227968⟩])))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,97609429881411166508676012834816⟩,⟨1,3,24,456354548537074267603375932571648⟩,⟨0,0,28,540019745653336986022570439475200⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,456354549746000087218004926922752⟩,⟨4,4,28,540019496614618145404562386714624⟩,⟨0,0,30,702279029736281664387897248186368⟩])))
 (.pay (.excess 40
 (.choose ⟨0,1,1,26,26⟩ [⟨3,3,26,540019648939271416847838416470501⟩,⟨2,2,32,493116673445286797617536590414438⟩,⟨0,0,34,702279029736499566552268079628903⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨4,4,26,493116576730826928992460397871589⟩,⟨3,3,30,493116673445286797321767962542691⟩,⟨2,2,32,702279029736499566552267672781309⟩]))))))))
 (.cut 0 34
 (.pay (.excess 38
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,82397376057551569473095629537280⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,353674604506392661393390115487744⟩,⟨0,0,30,353674604506830771766351345221632⟩])))
 (.cut 2 50
 (.pay (.excess 36
 (.choose ⟨0,3,4,28,28⟩ [⟨2,3,24,456354547327886734677458631524831⟩,⟨1,2,30,515934156971122936834053244977637⟩,⟨0,0,34,545090102642484918849039619850739⟩])
 (.pop 35
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,174936121331043355943538566103040⟩,⟨3,4,26,174936297834005493951505352359936⟩,⟨2,3,28,174936251895038791995453587062784⟩,⟨0,0,30,174936520276573052286139585527808⟩])
 (.excess 38
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,493116756861168351017054045733368⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,540019496614618145404562386714624⟩,⟨2,2,28,702278901589968387951230984388608⟩,⟨1,1,34,655376033690381714408632264687616⟩,⟨0,0,36,716223272172743282692065496924160⟩])))))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,545090102642484918849039639773683⟩,⟨0,0,36,545090102642575999647903989629545⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,540019518375021185290739606618112⟩,⟨0,0,28,655375985332903901836813562544128⟩])))
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,641431828730711584755621965070953⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,2,24,655375985333131027373221111398400⟩,⟨0,0,32,737773397658490620347475162038272⟩]))))))))

private theorem prooflrrlllrlrrrrll : Covers startlrrlllrlrrrrll :=
  Surge.covers (g := triallrrlllrlrrrrll) Level1.valid (by decide +kernel)

private def startlrrlllrlrrrrlr : Start := ⟨33,37,39,42,40,53,21,24⟩

private def triallrrlllrlrrrrlr : Guide :=
  (.cut 0 33
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,353674641983294830912511198364151⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,73523983852063367647626540351969⟩,⟨2,2,32,353674641983294830912511198364151⟩])))
 (.cut 2 46
 (.cut 1 39
 (.pay (.excess 36
 (.choose ⟨0,3,4,28,28⟩ [⟨2,3,24,362548401702131891314293234204881⟩,⟨1,1,30,285221724759616455125956341793253⟩,⟨0,0,36,616078553179849081916149367570931⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,362548401702131891314293234204881⟩,⟨2,2,32,616078521747777771999562480746981⟩])))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,3,4,28,28⟩ [⟨3,4,24,267474386660653866876103040172237⟩,⟨1,1,28,285221724759616455125956341793253⟩,⟨0,0,36,787211772275848147477941055390312⟩])
 (.excess 38
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,787211772275998027273539950740072⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,3,26,352407196900306056192479586156544⟩,⟨1,1,32,627487410999961158771974351093760⟩,⟨0,0,36,787211772275998027273540363878400⟩]))))
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,787211772275998027273539950740072⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,789746653979183550289394959122917⟩,⟨4,4,28,627487377149970186897816948834789⟩,⟨3,3,30,627487383194460934686178702000627⟩,⟨2,2,32,787211772276054520427265686241896⟩])))))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,391704382432492522271281693852147⟩,⟨0,0,36,391704382432492522350446531052020⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,352407206571712612975372541100260⟩,⟨3,4,26,616078531419184328916595878396389⟩,⟨3,3,30,616078463719338430508357211128235⟩,⟨2,2,32,384098493338083101442252680987123⟩,⟨1,1,34,394239702975762095056775970554472⟩])))
 (.cut 2 52
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,394239702975762094987506738004475⟩])
 (.pop 35
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,792282009581382596264820291404400⟩,⟨0,0,36,796085336149071365004354565177970⟩])
 (.excess 40
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,34,798620638558612746891978585670256⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨5,5,26,627487388030324468938067107905893⟩,⟨3,3,28,384098721825223264464310098723315⟩,⟨2,2,32,799888135625045136061972831273576⟩,⟨1,1,34,798620638558612746891978585670256⟩])))))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,798620262582454568284393094251120⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,384098493338083101442252680986624⟩,⟨1,2,28,799888291576464337134090713038848⟩,⟨0,1,32,796085336149471429138088071266304⟩,⟨0,0,36,803691247004395723310709641052160⟩])))))))

private theorem prooflrrlllrlrrrrlr : Covers startlrrlllrlrrrrlr :=
  Surge.covers (g := triallrrlllrlrrrrlr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrlrrrrl : Covers startlrrlllrlrrrrl :=
  Surge.join 3 20 prooflrrlllrlrrrrll prooflrrlllrlrrrrlr (by decide +kernel)

private def startlrrlllrlrrrrr : Start := ⟨38,42,39,42,40,53,17,24⟩

private def triallrrlllrlrrrrr : Guide :=
  (.cut 3 20
 (.cut 2 41
 (.pay (.excess 36
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,77095586303926822856004948421243830757⟩,⟨0,0,36,77095576162981940404204903010157986300⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,370854973372182877649768786699762008064⟩,⟨4,4,28,370855415782333026738301006237283647488⟩,⟨3,3,30,370854963231188428941911096769095139328⟩,⟨0,0,32,370855237043942938764728208552888369152⟩])))
 (.cut 0 40
 (.cut 1 40
 (.cut 2 52
 (.pay (.excess 36
 (.choose ⟨0,3,4,28,28⟩ [⟨4,5,24,456354293453464615685595914567855⟩,⟨2,3,26,356209879110473018362548123074776⟩,⟨1,2,30,807493787770101133754176371688060⟩,⟨1,1,34,807494056151433632781556171932158⟩,⟨0,0,36,807494056151433632781556232749694⟩])
 (.excess 38
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,456354276528503141044503565041664⟩,⟨2,3,28,540019523210748675046976979468288⟩,⟨0,0,30,807493788978556561394925473628160⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,456354293453464615685595930296320⟩,⟨4,4,28,540019216144253422796315768651776⟩,⟨1,1,30,807493788979026953368805272715264⟩,⟨0,0,36,641431827521535581460366019788800⟩]))))
 (.pay (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,799888152550064256647453920461440⟩])))
 (.pay (.excess 38
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,456354276528503141080787676299264⟩,⟨2,4,24,540019523210748675046977458667520⟩,⟨1,3,26,545090119567016353982218837688320⟩,⟨0,0,28,655375984124046104601951513608192⟩])
 (.pop 38
 (.excess 40
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,799888303665791708476100758733440⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,702279208657166922569291979030528⟩,⟨1,1,30,641431827521535581165696811270144⟩,⟨0,0,36,737773424254608467902817994014720⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,702278800040241045746135239491584⟩,⟨1,1,30,641431827521560945453091900096512⟩,⟨0,0,36,737773427881411291019806865620992⟩])))))
 (.cut 2 51
 (.pay (.excess 40
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,26,370854973372182877727015050876139077818⟩,⟨3,3,28,370854963231211398532483812106993402341⟩,⟨2,2,32,370855266199721778164148158139719484038⟩,⟨1,1,34,370855266199722987089967345058870985351⟩,⟨0,0,36,370855252255979837209752131772885238408⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,77095576162742572820984690233812451328⟩,⟨4,4,28,77095849975274639918293175072746110976⟩,⟨1,1,30,77095879131256579178225956149077737472⟩,⟨0,0,36,77095939978898842763545459755883429888⟩])))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,370855252255566384579443928595135726218⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,1,26,77095865187099976667702539685342478336⟩,⟨0,0,36,77095961528961464495084514458187333632⟩]))))))
 (.cut 1 39
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,77095508977266805685965536533062615550⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨3,3,24,77095579965607330840895693051931918552⟩,⟨2,2,32,370855242114345866917409051081656238590⟩,⟨1,1,34,370855259861455479099545466157658014195⟩])))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,370855259861455479099545466157658014195⟩,⟨0,0,36,370855259861455479099545491446425453057⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,370854963231123146993768463512953159896⟩,⟨3,4,26,370854963231213816439462932738162557413⟩,⟨3,3,30,370855242114345866917409051081656238590⟩,⟨2,2,32,370854994922480031338495438724618256883⟩,⟨1,1,34,136910867664334837768530605295347434088⟩])))
 (.cut 2 52
 (.pay (.excess 40
 (.choose ⟨0,3,4,28,28⟩ [⟨3,4,24,370854963231213816706940721806951055845⟩,⟨2,3,28,370854994922480031338495438724915003891⟩,⟨1,2,30,63803327896164464697716377235765592680⟩,⟨0,0,34,63803742418342325916661231785203466864⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨5,5,26,370854963231123146993768463512953159896⟩,⟨3,3,28,370854994922480031338495438724915003891⟩,⟨2,2,32,370855410711876906197739499079176553064⟩,⟨1,1,34,370855409444657892487112450928945398384⟩])))
 (.pay (.choose ⟨0,3,4,28,28⟩ [⟨4,5,24,370854994922453434647646134187154473445⟩,⟨1,1,26,370855409444657892557440662709963063920⟩,⟨0,0,36,370855442403577125259640573475061498509⟩]))))))

private theorem prooflrrlllrlrrrrr : Covers startlrrlllrlrrrrr :=
  Surge.covers (g := triallrrlllrlrrrrr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrlrrrr : Covers startlrrlllrlrrrr :=
  Surge.join 0 37 prooflrrlllrlrrrrl prooflrrlllrlrrrrr (by decide +kernel)

private theorem prooflrrlllrlrrr : Covers startlrrlllrlrrr :=
  Surge.join 2 39 prooflrrlllrlrrrl prooflrrlllrlrrrr (by decide +kernel)

private theorem prooflrrlllrlrr : Covers startlrrlllrlrr :=
  Surge.join 3 16 prooflrrlllrlrrl prooflrrlllrlrrr (by decide +kernel)

private theorem prooflrrlllrlr : Covers startlrrlllrlr :=
  Surge.join 1 38 prooflrrlllrlrl prooflrrlllrlrr (by decide +kernel)

private theorem prooflrrlllrl : Covers startlrrlllrl :=
  Surge.join 3 7 prooflrrlllrll prooflrrlllrlr (by decide +kernel)

private def startlrrlllrr : Start := ⟨33,42,34,42,54,73,7,24⟩

private def startlrrlllrrl : Start := ⟨33,42,34,42,54,73,7,15⟩

private def startlrrlllrrll : Start := ⟨33,33,34,42,54,73,7,15⟩

private def triallrrlllrrll : Guide :=
  (.pay (.excess 34
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,18,73523813393498590633315879878656⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,20,73523821855979327943416639127552⟩])))

private theorem prooflrrlllrrll : Covers startlrrlllrrll :=
  Surge.covers (g := triallrrlllrrll) Level1.valid (by decide +kernel)

private def startlrrlllrrlr : Start := ⟨34,42,34,42,54,73,7,15⟩

private def startlrrlllrrlrl : Start := ⟨34,42,34,38,54,73,7,15⟩

private def startlrrlllrrlrll : Start := ⟨34,34,34,38,54,73,7,15⟩

private def triallrrlllrrlrll : Guide :=
  (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,82397376057582698353720014405632⟩]))

private theorem prooflrrlllrrlrll : Covers startlrrlllrrlrll :=
  Surge.covers (g := triallrrlllrrlrll) Level1.valid (by decide +kernel)

private def startlrrlllrrlrlr : Start := ⟨35,42,34,38,54,73,7,15⟩

private def startlrrlllrrlrlrl : Start := ⟨35,38,34,38,54,73,7,15⟩

private def startlrrlllrrlrlrll : Start := ⟨35,38,34,38,54,63,7,15⟩

private def startlrrlllrrlrlrlll : Start := ⟨35,38,34,38,54,63,7,7⟩

private def triallrrlllrrlrlrlll : Guide :=
  (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨0,1,5,25,10⟩ [⟨4,4,26,97609184469208071455153171989137⟩])))

private theorem prooflrrlllrrlrlrlll : Covers startlrrlllrrlrlrlll :=
  Surge.covers (g := triallrrlllrrlrlrlll) Level1.valid (by decide +kernel)

private def startlrrlllrrlrlrllr : Start := ⟨35,38,34,38,54,63,8,15⟩

private def startlrrlllrrlrlrllrl : Start := ⟨35,38,34,36,54,63,8,15⟩

private def startlrrlllrrlrlrllrll : Start := ⟨35,38,34,36,54,63,8,11⟩

private def triallrrlllrrlrlrllrll : Guide :=
  (.cut 0 36
 (.cut 2 58
 (.cut 3 8
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.excess 34
 (.choose ⟨2,1,0,25,25⟩ [⟨1,2,24,97609156663914220420936557920256⟩,⟨0,1,32,504525420043361084294585665978368⟩,⟨0,0,36,834114890423413828475219295076352⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,3,26,97609184469208071557407753371648⟩,⟨1,1,32,504525420043361084294586356989952⟩,⟨0,0,36,834114890423625966032067645931520⟩]))))
 (.cut 1 35
 (.cut 3 9
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,28,97609156663914220420936557920256⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,488045967076097380521550829060756⟩])))
 (.cut 1 34
 (.cut 2 56
 (.cut 0 35
 (.cut 2 55
 (.cut 3 10
 (.cut 2 54
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,174935843277836213772597874131345⟩,⟨0,0,36,174936268819724718361760741982869⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,174936268819724718361760741982869⟩])))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,174935843277836213772597710553316⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,174936268819724718361760741982870⟩]))))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,174935843277836213772597710553316⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,174936268819724718351865137332886⟩]))))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,174935843277836213772597710553316⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,174936268819724718351865137332886⟩]))))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420936791752932⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,488045754305373336354196448870804⟩]))))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420936791752932⟩])
 (.choose ⟨0,1,2,26,22⟩ [⟨4,4,26,185077102481323931929856531497167⟩,⟨0,0,36,488045967076097380521550829060759⟩]))))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420936791752932⟩])
 (.choose ⟨0,1,2,26,22⟩ [⟨4,4,26,185077102481323931929856531497167⟩,⟨0,0,36,488045967076097380521550829060759⟩])))))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420936791752932⟩])
 (.choose ⟨0,1,4,25,18⟩ [⟨3,3,24,97609156663914220420936772878540⟩])))))
 (.cut 3 10
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,24,97609156663914220420936557920256⟩])
 (.choose ⟨0,1,4,25,18⟩ [⟨4,5,24,97609156663914220420936735129804⟩,⟨3,3,26,97609156663914220420936593572047⟩])))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,24,97609156663914220420936557920256⟩])
 (.choose ⟨0,1,4,25,19⟩ [⟨3,5,22,97609156663914220420936772878540⟩,⟨3,3,26,97609156663914220420936735129807⟩])))))
 (.cut 2 58
 (.cut 3 8
 (.pay (.excess 34
 (.choose ⟨1,1,0,25,25⟩ [⟨2,3,24,97609422627637193735025623826432⟩,⟨0,1,30,504525420043369154724227410034688⟩,⟨0,0,36,488046283814670190004926850007040⟩])
 (.choose ⟨0,1,5,25,10⟩ [⟨4,4,26,97609422627637193735025462345932⟩])))
 (.cut 1 35
 (.cut 2 55
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,97609422627602606089887475040713⟩,⟨0,0,36,488046283814670189914766896529636⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨1,1,26,97609422627602606089887455117312⟩,⟨0,0,36,488046283814670190004926850007040⟩])))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663922290871469039681764⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,488046283814670190004926850007705⟩]))))
 (.pay (.excess 34
 (.choose ⟨0,1,2,26,26⟩ [⟨2,3,22,97609422627602606089887455117516⟩,⟨1,2,30,97609156663922290871469039681764⟩,⟨0,0,34,488046283814670190004926850007705⟩])
 (.choose ⟨0,1,5,25,14⟩ [⟨3,3,24,97609422627602606089887458263244⟩])))))
 (.pay (.excess 32
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,488046283814670189914766896529636⟩])
 (.choose ⟨0,1,4,25,19⟩ [⟨3,5,22,97609422627602606089887455117516⟩,⟨3,3,26,97609156663922290871469022904527⟩])))))

private theorem prooflrrlllrrlrlrllrll : Covers startlrrlllrrlrlrllrll :=
  Surge.covers (g := triallrrlllrrlrlrllrll) Level1.valid (by decide +kernel)

private def startlrrlllrrlrlrllrlr : Start := ⟨35,38,34,36,54,63,12,15⟩

private def triallrrlllrrlrlrllrlr : Guide :=
  (.cut 2 54
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,97609156663914220420936791752932⟩])
 (.excess 34
 (.choose ⟨0,3,5,25,25⟩ [⟨2,2,24,97609156663914220420936772878540⟩,⟨1,1,34,488045967076097380521550829060324⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,97609156663914220420936772878540⟩,⟨2,2,32,844255360198341337902494979719396⟩]))))
 (.cut 0 36
 (.cut 1 35
 (.cut 2 56
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,97609156663914220420936791752932⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨2,2,24,97609156663914220420936772878540⟩,⟨1,1,34,285221871039580676282078316200164⟩])))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,285221871039580676282078316200164⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,97609156663914220568271148548096⟩,⟨1,2,26,97609156663914220420937248931840⟩,⟨0,0,32,488045967076097380521550829060096⟩]))))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,285221871039580676282078316200164⟩])
 (.choose ⟨0,1,5,25,18⟩ [⟨3,3,22,97609156663914220420936593572047⟩,⟨2,2,32,488045967076097380521550829060324⟩]))))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,24,97609156663922290871468805849088⟩])
 (.choose ⟨0,1,5,25,18⟩ [⟨3,5,22,97609422627602606089887455117516⟩,⟨3,3,26,97609156663922290871469022904527⟩,⟨2,2,32,488045754305161198707188375224548⟩])))))

private theorem prooflrrlllrrlrlrllrlr : Covers startlrrlllrrlrlrllrlr :=
  Surge.covers (g := triallrrlllrrlrlrllrlr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrrlrlrllrl : Covers startlrrlllrrlrlrllrl :=
  Surge.join 3 11 prooflrrlllrrlrlrllrll prooflrrlllrrlrlrllrlr (by decide +kernel)

private def startlrrlllrrlrlrllrr : Start := ⟨35,38,37,38,54,63,8,15⟩

private def triallrrlllrrlrlrllrr : Guide :=
  (.cut 1 37
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,488045967076097380521550829060324⟩])
 (.choose ⟨0,1,5,25,18⟩ [⟨3,5,22,97609156663914220420936735129804⟩,⟨3,3,26,97609156663914220420936748761295⟩,⟨2,2,32,488045967076097380521550829060324⟩])))
 (.cut 3 9
 (.pay (.excess 34
 (.choose ⟨0,1,1,27,25⟩ [⟨0,1,32,488045967076097380521550829060756⟩,⟨0,0,36,488045967076097380521550829060763⟩])
 (.pop 36
 (.pop 35
 (.choose ⟨0,1,5,25,13⟩ [⟨4,4,24,174935843277836213912235850858703⟩])
 (.excess 36
 (.choose ⟨0,1,2,26,22⟩ [⟨4,4,26,97609148201433483118532552032463⟩,⟨0,0,36,363816531037144944288243474498204⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,849326710924557957982985409004188⟩])))
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,849326704879715569431487268782751⟩]))))
 (.cut 2 54
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,488045967076097380521550829060768⟩,⟨0,0,36,488045967076097380521550829060769⟩])
 (.excess 36
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,856932621779319690379588516446882⟩])
 (.pop 35
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,174935843277836213772597874131301⟩,⟨2,2,32,174936424771576264988210173575552⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,267474328631971258980410913193984⟩,⟨3,3,28,844255360198603051084040717205504⟩,⟨0,0,32,583119832211123107917638760660992⟩])))))
 (.cut 3 10
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,488045967076097380521550829060763⟩])
 (.choose ⟨0,1,2,26,22⟩ [⟨4,4,26,507060300537632317104371870466255⟩,⟨0,0,36,731435218402028537058533750866597⟩])))
 (.cut 2 55
 (.pay (.excess 34
 (.choose ⟨1,1,0,25,25⟩ [⟨1,3,22,97609156663914220420936955330560⟩,⟨0,0,28,488045967076097380521550829060096⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,456354330930165023702816604029132⟩,⟨3,4,26,844255360198341337902494979719396⟩,⟨2,2,30,856932291742512136357091461825184⟩])))
 (.cut 0 36
 (.cut 3 13
 (.cut 0 35
 (.pay (.excess 34
 (.choose ⟨1,1,0,25,25⟩ [⟨1,3,22,174935843277836213772598167732224⟩,⟨0,0,28,285221871039580676282078316199936⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,174935843277836213772597476720640⟩,⟨2,3,28,174936268819724718351864903499776⟩,⟨1,2,30,174936606110239375477543792541696⟩,⟨0,0,32,174936607319165195092172967247872⟩])))
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,488046303158131246010455721771681⟩])
 (.choose ⟨0,2,3,27,23⟩ [⟨3,3,26,488045754305373336264036035068132⟩,⟨0,0,36,704814410726060119910891005149867⟩]))))
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,488046307993178512078975049663137⟩])
 (.choose ⟨0,5,4,30,30⟩ [⟨4,4,28,488045755514671549614813118202079⟩,⟨2,2,30,363816208254323500828241834279585⟩,⟨1,1,34,704814560632938997811841257702061⟩,⟨0,0,36,704814560632938997811841287062190⟩]))))
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,488046220950527570330082788508321⟩])
 (.choose ⟨0,3,4,28,24⟩ [⟨3,3,26,488045754305161198707188375224548⟩,⟨2,2,32,856932502095612820038973131850401⟩,⟨0,0,36,731435136194347615417449809183407⟩])))))))))

private theorem prooflrrlllrrlrlrllrr : Covers startlrrlllrrlrlrllrr :=
  Surge.covers (g := triallrrlllrrlrlrllrr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrrlrlrllr : Covers startlrrlllrrlrlrllr :=
  Surge.join 1 36 prooflrrlllrrlrlrllrl prooflrrlllrrlrlrllrr (by decide +kernel)

private theorem prooflrrlllrrlrlrll : Covers startlrrlllrrlrlrll :=
  Surge.join 3 7 prooflrrlllrrlrlrlll prooflrrlllrrlrlrllr (by decide +kernel)

private def startlrrlllrrlrlrlr : Start := ⟨35,38,34,38,64,73,7,15⟩

private def triallrrlllrrlrlrlr : Guide :=
  (.cut 3 7
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,24,97609156663914220420936557920256⟩])
 (.choose ⟨0,1,3,26,17⟩ [⟨5,5,26,87467979667382236195900546351792⟩,⟨0,0,36,875947398916571626694010518635185⟩])))
 (.cut 1 36
 (.cut 2 68
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,97609156663914220420936796995780⟩])
 (.excess 34
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,26,97609156663914220271403009048783⟩,⟨1,1,28,97609156663914220420936791752932⟩,⟨0,0,36,382831297293903095223086082949793⟩])
 (.choose ⟨0,1,4,25,20⟩ [⟨3,5,22,97609156663914220420936593572047⟩,⟨3,4,26,97609156663914220420936735130288⟩,⟨2,2,30,488045967076097380521550829060324⟩]))))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,97609156663914220420936557920256⟩])
 (.choose ⟨0,1,4,25,21⟩ [⟨3,4,22,97609156663914220420936735130288⟩,⟨2,3,28,488045541534208876081921379008708⟩,⟨2,2,32,382830541715265836154618682278084⟩]))))
 (.cut 1 37
 (.pay (.excess 32
 (.choose ⟨0,1,0,28,26⟩ [⟨0,2,28,97609156663914220420936796995780⟩,⟨0,0,32,382831297293903095223086118600960⟩])
 (.choose ⟨0,1,4,25,21⟩ [⟨3,4,22,97609156663914220420936735130288⟩,⟨2,2,28,129300421669619955458354377130180⟩])))
 (.cut 2 72
 (.pay (.excess 34
 (.choose ⟨1,1,0,25,25⟩ [⟨1,4,20,97609156663914220420936790704128⟩,⟨0,3,24,488045967076097380521550829060096⟩,⟨0,0,28,382830870543088771333754238009344⟩])
 (.pop 35
 (.choose ⟨0,1,5,25,18⟩ [⟨3,3,22,174935843277836213772597710553316⟩,⟨2,2,32,174936172105659149702699644093089⟩])
 (.choose ⟨0,1,2,26,24⟩ [⟨3,3,24,488045754305373336264036527898852⟩,⟨2,2,32,879750337419292507129566936957601⟩,⟨0,0,36,882285638619750118879353249989303⟩]))))
 (.pay (.excess 36
 (.choose ⟨1,1,0,25,25⟩ [⟨2,5,20,488045967076097380521550829060096⟩,⟨0,3,22,856932629033026793473974229532672⟩,⟨0,0,28,879750332584102278686724219469824⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,4,22,856932291742512136357091227992064⟩,⟨0,0,26,731435093882670269399454699225088⟩])))))))

private theorem prooflrrlllrrlrlrlr : Covers startlrrlllrrlrlrlr :=
  Surge.covers (g := triallrrlllrrlrlrlr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrrlrlrl : Covers startlrrlllrrlrlrl :=
  Surge.join 2 63 prooflrrlllrrlrlrll prooflrrlllrrlrlrlr (by decide +kernel)

private def startlrrlllrrlrlrr : Start := ⟨39,42,34,38,54,73,7,15⟩

private def triallrrlllrrlrlrr : Guide :=
  (.cut 2 63
 (.cut 3 7
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,2,28,77095311224261576328899498311061340160⟩,⟨0,0,32,102350643144176186397169589316533354496⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,77095508977712898975597393222066766525⟩])))
 (.cut 3 8
 (.pay (.excess 34
 (.choose ⟨1,1,0,25,25⟩ [⟨2,3,24,77095311224124967101387569277333143552⟩,⟨1,2,30,77095311223631725377361094115674030080⟩,⟨0,1,32,77096057870468737090754061645482295296⟩,⟨0,0,36,77095353056689070903381009127572504576⟩])
 (.excess 36
 (.choose ⟨0,1,4,25,15⟩ [⟨4,5,24,77095311223510832785023222207861489839⟩,⟨4,4,28,77095311223510832785023222208020873400⟩])
 (.choose ⟨0,1,4,25,14⟩ [⟨5,5,26,77095311223510832785023222208009339055⟩,⟨4,4,28,77095728281172442188860661692847095992⟩]))))
 (.cut 1 36
 (.cut 3 11
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,102350771176886809448339140483752132824⟩])
 (.excess 34
 (.choose ⟨0,1,3,26,19⟩ [⟨4,5,24,77095439256179143484387694976218169519⟩,⟨4,4,28,77095503906359755072205703600773529784⟩,⟨0,0,36,77095353056689070912604321790799381183⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨4,5,24,77095439256343557395855318628838670511⟩,⟨3,3,26,77095439256354438022226949414877921464⟩]))))
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,3,24,102350771176267839607399283560168816640⟩,⟨0,0,28,102350771176886809448339140483557097472⟩])
 (.choose ⟨0,1,5,25,18⟩ [⟨3,5,22,77095439256343557395855434077559586991⟩,⟨3,3,26,77095439256505553403802326679662100669⟩,⟨2,2,32,136910768788077634696455242653601104088⟩]))))
 (.cut 3 12
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,77095353056159561403613114212278076095⟩])
 (.pop 39
 (.excess 36
 (.choose ⟨0,2,3,27,23⟩ [⟨3,3,26,97609474611550047214273887731901⟩,⟨0,0,36,591993454112900959669558501704384⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,731435020138006193834195794526912⟩]))
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,77095955190311936154343205072676061889⟩]))))
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,136911215000587211007143964890242220739⟩,⟨0,0,36,136911382330466441159941876685557727940⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,32,77095955190265996726472647177626714819⟩,⟨0,0,36,77096106040733363313641702804357644996⟩])))))))
 (.cut 1 35
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,63803159298560890159898155869676765424⟩])
 (.choose ⟨0,2,3,27,26⟩ [⟨2,2,24,77095439256505553403802326679662100669⟩,⟨1,1,34,77095439256411257369728140322908668610⟩,⟨0,0,36,77095955190311935907618003086311686856⟩])))
 (.cut 1 37
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,77095955190311935907618003086311686856⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,77095439256505553403802326679662100480⟩,⟨1,2,28,136910612866480775684284431924904067072⟩,⟨0,0,32,326990818397876120013533730419016466432⟩])))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,77095955190311936154343205072683401924⟩,⟨0,0,36,77096131393745367658022031023290712778⟩])))))

private theorem prooflrrlllrrlrlrr : Covers startlrrlllrrlrlrr :=
  Surge.covers (g := triallrrlllrrlrlrr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrrlrlr : Covers startlrrlllrrlrlr :=
  Surge.join 0 38 prooflrrlllrrlrlrl prooflrrlllrrlrlrr (by decide +kernel)

private theorem prooflrrlllrrlrl : Covers startlrrlllrrlrl :=
  Surge.join 0 34 prooflrrlllrrlrll prooflrrlllrrlrlr (by decide +kernel)

private def startlrrlllrrlrr : Start := ⟨34,42,39,42,54,73,7,15⟩

private def startlrrlllrrlrrl : Start := ⟨34,38,39,42,54,73,8,15⟩

private def startlrrlllrrlrrll : Start := ⟨34,38,39,42,54,63,8,15⟩

private def triallrrlllrrlrrll : Guide :=
  (.cut 0 34
 (.pay (.excess 38
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,82397376057551569473095629537280⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨2,3,24,174935869874212315782355150176256⟩,⟨1,2,30,174935949663722238918712969134080⟩,⟨0,0,32,130568098866951780400588651495424⟩])))
 (.cut 3 8
 (.pay (.excess 38
 (.choose ⟨1,0,0,25,25⟩ [⟨0,2,28,834114890423421898925751782080512⟩,⟨0,0,32,849326710924547581689443947380736⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,731435218402029689980038843204302⟩])))
 (.cut 3 9
 (.pay (.excess 38
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,849326710924547581689443947380736⟩])
 (.choose ⟨0,1,5,25,10⟩ [⟨5,5,26,524807408940827528725325771964644⟩,⟨4,4,28,849326388141142759948111242592916⟩])))
 (.cut 1 40
 (.cut 3 10
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,488045967076097380521550829060763⟩])
 (.pop 35
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,174935843277836213772597476720640⟩,⟨3,4,26,174936266401873079132502158737408⟩,⟨2,3,28,174936653258346340448081606082560⟩,⟨1,2,30,174936654467272160062710780788736⟩,⟨0,0,32,174936655676197979677339955494912⟩])
 (.choose ⟨0,1,2,26,22⟩ [⟨5,5,26,507060353730630093329601351647436⟩,⟨4,4,28,916511657182514873969921701708004⟩,⟨0,0,36,731435272803673125674375615349460⟩]))))
 (.cut 2 54
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,488045967076097380521550829060768⟩,⟨0,0,36,488045967076097380521550829060769⟩])
 (.excess 38
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,456354330930165023702816604029132⟩,⟨3,4,26,844255360198341337902494979719396⟩,⟨2,2,30,856932291742512136357091461825184⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,456354330930165023702816604028928⟩,⟨4,4,28,540019641685454785982915660480512⟩,⟨1,1,30,583120046190993179707002683654144⟩,⟨0,0,36,731435006840010103992653265764352⟩]))))
 (.cut 3 11
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,856932621779995302381287676838614⟩,⟨0,0,36,856932621779994149459783099351725⟩])
 (.pop 35
 (.choose ⟨0,1,4,25,17⟩ [⟨4,5,24,174935843277836213772597710553316⟩,⟨3,3,28,174936268819724718351865137332886⟩])
 (.choose ⟨0,1,2,26,22⟩ [⟨4,4,26,916511657182514873969921701708004⟩,⟨0,0,36,731435272803673125674375621640919⟩]))))
 (.cut 2 55
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,856932621779319690379588040393378⟩,⟨0,0,36,856932621779319690379588516446893⟩])
 (.pop 36
 (.pop 35
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,174936121331050273606706625773568⟩,⟨2,3,28,174936424771576264988209939742720⟩,⟨0,0,30,174936407846786575696384007077888⟩])
 (.excess 38
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,704814410725922922251842790359768⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,488045822005260739947595618582528⟩,⟨1,1,28,583119832211430937959368788803584⟩,⟨0,0,36,704814410725922922251843256975360⟩])))
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,731435092673555370737235544507097⟩]))))
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,488045967076097380521550829060769⟩])
 (.excess 38
 (.choose ⟨0,5,4,30,30⟩ [⟨4,4,28,488045967076097380521550772437199⟩,⟨2,2,30,856932291742512136357091461825185⟩,⟨1,1,34,856932621779994149459783069991597⟩,⟨0,0,36,731435278848319517516214090859182⟩])
 (.choose ⟨0,2,3,27,23⟩ [⟨4,4,26,856932291742512136357091461824740⟩,⟨3,3,30,856932291742512136357091461825185⟩,⟨0,0,36,731435278848319517595379426132654⟩]))))))))
 (.cut 1 41
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,488045967076097380521550829060769⟩])
 (.excess 38
 (.choose ⟨0,5,4,30,30⟩ [⟨4,4,28,488045967076097380521550772437199⟩,⟨2,2,30,856932291742512136357091461825185⟩,⟨1,1,34,856932621779994149459783069991597⟩,⟨0,0,36,731435278848319517516214090859182⟩])
 (.choose ⟨0,2,3,27,23⟩ [⟨4,4,26,856932291742512136357091461824740⟩,⟨3,3,30,856932291742512136357091461825185⟩,⟨0,0,36,731435278848319517595379426132654⟩]))))
 (.cut 2 57
 (.pay (.excess 36
 (.choose ⟨1,1,0,25,25⟩ [⟨2,4,22,844255360198341337902494979719168⟩,⟨0,0,26,856932452529857129738115207921664⟩])
 (.excess 40
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,731435278848319517284217635472046⟩])
 (.pop 35
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,930456426710791795025207741121244⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,583119787480918510722561972633600⟩,⟨1,1,30,655376182388349760728389559255040⟩,⟨0,0,36,935527033947610905064515459612672⟩])))))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,731435278848319517595379426132654⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,583119762093214585633803335630848⟩,⟨1,2,26,731435006840011256914157166919680⟩,⟨0,0,32,935526891294298474087276273991680⟩])))))))))

private theorem prooflrrlllrrlrrll : Covers startlrrlllrrlrrll :=
  Surge.covers (g := triallrrlllrrlrrll) Level1.valid (by decide +kernel)

private def startlrrlllrrlrrlr : Start := ⟨34,38,39,42,64,73,8,15⟩

private def triallrrlllrrlrrlr : Guide :=
  (.cut 3 9
 (.pay (.excess 36
 (.choose ⟨2,0,0,25,25⟩ [⟨0,3,24,938062337565128098633444357046272⟩,⟨0,0,28,941865292992590246256866572107776⟩])
 (.excess 40
 (.choose ⟨0,1,2,26,22⟩ [⟨4,4,26,938061930157126888503412714898127⟩,⟨0,0,36,882285700275479969294991714419432⟩])
 (.choose ⟨0,1,5,25,10⟩ [⟨4,4,26,944400183158268035510896230925007⟩]))))
 (.cut 1 39
 (.pay (.excess 34
 (.choose ⟨0,5,3,35,35⟩ [⟨1,2,28,382830854827061186794107212660932⟩,⟨0,0,32,382830854827061186794107756872426⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,488045967076105450972083076988928⟩,⟨1,3,24,856932629032823879289163458019328⟩,⟨0,0,28,731435093881943928851552654065664⟩])))
 (.cut 1 41
 (.pay (.excess 34
 (.choose ⟨1,0,0,25,25⟩ [⟨0,4,20,488045967076105450972083076988928⟩,⟨0,0,24,382830870543096841784286485938176⟩])
 (.choose ⟨0,1,2,26,24⟩ [⟨4,5,24,856932291742520206807623709753540⟩,⟨3,4,26,856932291742520206807623709754017⟩,⟨2,2,30,731434769889824272130933803451053⟩,⟨0,0,36,882285700275537615370222056768236⟩])))
 (.pay (.excess 40
 (.choose ⟨0,5,3,35,35⟩ [⟨2,3,28,882285641037388467319097522127533⟩,⟨1,2,30,882285566083987651444085643805421⟩,⟨0,0,32,882285700275537615370222056768236⟩])
 (.pop 35
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,930456449680525329566212681630446⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨2,3,24,731435218401516639690585922338816⟩,⟨1,2,30,882285639829202823621588261273600⟩,⟨0,0,32,935527033947610905064515478487040⟩])))))))

private theorem prooflrrlllrrlrrlr : Covers startlrrlllrrlrrlr :=
  Surge.covers (g := triallrrlllrrlrrlr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrrlrrl : Covers startlrrlllrrlrrl :=
  Surge.join 2 63 prooflrrlllrrlrrll prooflrrlllrrlrrlr (by decide +kernel)

private def startlrrlllrrlrrr : Start := ⟨39,42,39,42,54,73,8,15⟩

private def triallrrlllrrlrrr : Guide :=
  (.cut 2 63
 (.cut 3 10
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,136911397542273643581641280879113274098⟩,⟨0,0,36,136911365851008638166442462622458577620⟩])
 (.excess 40
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,77095955190836609960056259798782444244⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,77096184634907372221115065760210747392⟩,⟨4,4,28,77096185903133420859321164498238177280⟩,⟨1,1,30,77096137732526669065286912024288165888⟩,⟨0,0,36,77096188438547051954266135191380557824⟩]))))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,136911365851008638166442742997923660483⟩,⟨0,0,36,136911382330466441159941876686112424644⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,77096106040687423885771425285308154563⟩,⟨1,1,34,136911365851054577594313020516994122436⟩,⟨0,0,36,63803675232463986351124774387824198346⟩])))
 (.pay (.excess 40
 (.choose ⟨2,0,0,25,25⟩ [⟨0,3,24,370855266200072366583813567834138607616⟩,⟨0,0,28,77095955190743522671945627687305871360⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,77095806875145769677755880932009574400⟩,⟨1,2,26,77095955190743522671945627687305871360⟩,⟨0,0,32,77096159282559068239325874010948894720⟩])))))
 (.cut 1 41
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,63803675232894363942907557085252158154⟩]))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,63803675232466404283468508968652899018⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,77095955190265996726472366801966596096⟩,⟨0,0,28,77096159282559068239325874010948894720⟩])))))

private theorem prooflrrlllrrlrrr : Covers startlrrlllrrlrrr :=
  Surge.covers (g := triallrrlllrrlrrr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrrlrr : Covers startlrrlllrrlrr :=
  Surge.join 0 38 prooflrrlllrrlrrl prooflrrlllrrlrrr (by decide +kernel)

private theorem prooflrrlllrrlr : Covers startlrrlllrrlr :=
  Surge.join 1 38 prooflrrlllrrlrl prooflrrlllrrlrr (by decide +kernel)

private theorem prooflrrlllrrl : Covers startlrrlllrrl :=
  Surge.join 0 33 prooflrrlllrrll prooflrrlllrrlr (by decide +kernel)

private def startlrrlllrrr : Start := ⟨33,42,34,42,54,73,16,24⟩

private def startlrrlllrrrl : Start := ⟨33,42,34,38,54,73,16,24⟩

private def startlrrlllrrrll : Start := ⟨33,37,34,38,54,73,16,24⟩

private def startlrrlllrrrlll : Start := ⟨33,37,34,38,54,63,16,24⟩

private def triallrrlllrrrlll : Guide :=
  (.cut 1 36
 (.cut 0 33
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,130568136343125303327586826322637⟩]))
 (.cut 3 16
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,285221657059922742049562052002020⟩])
 (.excess 34
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,97609156663875021089780102332621⟩,⟨2,2,26,97609156663922290871468841501331⟩])
 (.choose ⟨0,1,4,25,20⟩ [⟨3,5,22,97609156663922290871468983058637⟩,⟨3,3,26,97609156663922290871468996690579⟩,⟨2,2,32,488045753096439446289034564862180⟩]))))
 (.cut 3 20
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,285221657059922742049562052002020⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,22,97609156663875021089780102332795⟩,⟨1,1,28,97609156663922290871469038633188⟩])))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,382830828231515187998286300577988⟩])
 (.excess 34
 (.choose ⟨1,1,0,25,25⟩ [⟨1,3,22,97609156663922290871468996689920⟩,⟨0,0,28,285221657059922742049562052001792⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,4,22,97609156663922290871468983058614⟩,⟨2,2,28,285221657059922742049562052002020⟩])))))
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,382830791963129551468733210296576⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨1,1,26,285221657059922741959402098524388⟩,⟨0,0,36,285222004021639889283926613557979⟩])))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,382830791963129551468733210296576⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,128032977795664222062776033476831⟩,⟨2,2,26,285221657060540707885871368503524⟩,⟨1,1,34,285222004021639889283926613557979⟩])))))))
 (.cut 0 33
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,130568136343197937971715290170061⟩])
 (.choose ⟨0,5,4,30,30⟩ [⟨1,1,28,130568136343125303327586826322637⟩,⟨0,0,36,73523859332893026669887209079548⟩])))
 (.cut 3 20
 (.cut 2 59
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,285221995559152234145730969731694⟩])
 (.pop 35
 (.pop 34
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,82397376057582698353720014405632⟩])
 (.excess 36
 (.choose ⟨2,1,0,25,25⟩ [⟨2,4,22,174935843277836213772597476720640⟩,⟨1,3,26,174936054839854646571297073528832⟩,⟨0,2,28,174936302669706466567012837490688⟩,⟨0,0,32,174936619408805008256489580658688⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,174935843277836213772597874130944⟩,⟨1,2,28,174936302669706466567013076566016⟩,⟨0,0,32,174936393339676740320834149679104⟩])))
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,515934287534935058133639131824128⟩,⟨3,4,26,285221658268898137198729351921664⟩,⟨1,2,28,545090277936510860805899272847360⟩,⟨0,0,32,641431877087871190992168320761856⟩]))))
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,285222004021639888977162869408475⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,285221657059920436206552796364800⟩,⟨1,3,24,545090277936502790355367024918528⟩,⟨0,0,28,641431814223284695966304576733184⟩]))))
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,285222004021639889283926613557979⟩])
 (.excess 36
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,285221657060540707885871368503524⟩,⟨1,1,34,285222004021639889283926613557979⟩,⟨0,0,36,391704382432494828114290907546227⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,4,22,285221657059922741959402056581348⟩,⟨2,2,28,391704307479094012007282074714734⟩])))))))

private theorem prooflrrlllrrrlll : Covers startlrrlllrrrlll :=
  Surge.covers (g := triallrrlllrrrlll) Level1.valid (by decide +kernel)

private def startlrrlllrrrllr : Start := ⟨33,37,34,38,64,73,16,24⟩

private def triallrrlllrrrllr : Guide :=
  (.cut 1 36
 (.cut 3 17
 (.pay (.excess 32
 (.choose ⟨0,1,0,28,27⟩ [⟨0,2,28,97609156664224356305676038832356⟩,⟨0,0,32,382830541715572512877920465715456⟩])
 (.pop 35
 (.choose ⟨0,1,4,25,22⟩ [⟨3,5,22,174935843277844284223129760301279⟩,⟨2,2,24,174935843277844284223129963725028⟩])
 (.excess 34
 (.choose ⟨1,1,0,25,25⟩ [⟨1,3,22,97609156663922290871469039681536⟩,⟨0,2,28,129300634440784416031895139123200⟩,⟨0,0,32,969753102075756651003228463300608⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,4,22,97609156663922290871469039681759⟩,⟨2,2,28,129300634440784416031895139123396⟩])))))
 (.cut 2 72
 (.pay (.excess 32
 (.choose ⟨0,1,0,28,27⟩ [⟨0,2,28,382830858454140710675278033060068⟩,⟨0,0,32,382830858454137252603456564232939⟩])
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,22,128032832724565868307274927177951⟩,⟨2,4,24,285221657059710604402554439729380⟩,⟨2,2,28,129300738408494830375937391984868⟩,⟨1,1,34,649037496591323623064056244470491⟩])))
 (.pay (.excess 34
 (.choose ⟨0,1,0,28,27⟩ [⟨0,0,28,391704424744993054560225493779163⟩])
 (.choose ⟨0,2,3,27,26⟩ [⟨2,2,24,391704412655734857721241134956772⟩,⟨1,1,34,649037496591323623064056244470491⟩,⟨0,0,36,300434120709476085777074781946623⟩])))))
 (.cut 1 37
 (.pay (.excess 34
 (.choose ⟨0,4,3,33,33⟩ [⟨2,3,26,382830752068665125823396838375652⟩,⟨0,0,30,391704424744993054560225493779163⟩])
 (.choose ⟨0,1,3,25,24⟩ [⟨2,2,22,129300738408184694491198150148324⟩,⟨1,1,34,649037496591323623064056244470491⟩])))
 (.cut 3 19
 (.pay (.excess 34
 (.choose ⟨0,4,3,33,33⟩ [⟨2,3,26,382830752068665126519387698757860⟩,⟨0,0,30,969753098449065661642722155430619⟩])
 (.excess 36
 (.choose ⟨1,1,0,25,25⟩ [⟨1,4,20,488045946524366518129218013888512⟩,⟨0,3,24,363816069227571779983088972464128⟩,⟨0,0,28,969753082733030006652542860132352⟩])
 (.pop 34
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,82397376057551569473095629537280⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,488045755514289932596788280164352⟩,⟨2,4,24,363816644676162765297179915452416⟩,⟨0,0,26,969753536080230808512021433155584⟩])))))
 (.pay (.excess 36
 (.choose ⟨0,4,3,33,33⟩ [⟨1,2,26,649037496591323623064056244470491⟩,⟨0,1,32,391704963925908602684837412733698⟩,⟨0,0,36,300434120709476085777074781946623⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,285221657059991917249678510391524⟩,⟨2,2,26,391704424744993054560225493779163⟩,⟨1,1,34,300434120709476085777074781946626⟩]))))))

private theorem prooflrrlllrrrllr : Covers startlrrlllrrrllr :=
  Surge.covers (g := triallrrlllrrrllr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrrrll : Covers startlrrlllrrrll :=
  Surge.join 2 63 prooflrrlllrrrlll prooflrrlllrrrllr (by decide +kernel)

private def startlrrlllrrrlr : Start := ⟨38,42,34,38,54,73,16,24⟩

private def triallrrlllrrrlr : Guide :=
  (.cut 2 63
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,77095508977183389475829498306782822596⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,77095503906359755034159443482313228474⟩,⟨1,1,26,77095351788357845438708475748030611672⟩])))
 (.cut 3 16
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,77095353056159561694149673122306982643⟩])
 (.choose ⟨0,3,4,28,24⟩ [⟨3,3,26,77095508977173718060049209236552417496⟩,⟨2,2,32,77095872793242945571876768310698705651⟩,⟨0,0,36,77096106040953387275550449832199979779⟩])))
 (.cut 1 37
 (.pay (.excess 12
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,0⟩])
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,370854738856978995809243684703767101626⟩,⟨2,3,24,136910768787494932340720526949167923416⟩,⟨1,2,30,136910612866480775684284771673997050366⟩,⟨1,1,34,136910612867044135653486635305031172869⟩,⟨0,0,36,136911382330958473651471922657023230465⟩])))
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,77095353056722921372815317592415666949⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,22,370854896045640125971790569558508568792⟩,⟨2,2,28,77095872792905654977668067609695748606⟩,⟨1,1,34,77096122520637259370800604944407724545⟩]))))))
 (.cut 1 37
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,77095553345074081234139992974154531589⟩])
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,22,136910768787514275163057696768742391994⟩,⟨2,2,24,136910612866480775684284395641056002244⟩,⟨1,1,34,326990416552638265340055720306859311877⟩])))
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,326990985727684023340060499946941448966⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,77095872793469014946869931240729871109⟩,⟨1,1,34,77096122520637259412305779110317130502⟩,⟨0,0,36,77096131393742949530834562163423576839⟩])))))

private theorem prooflrrlllrrrlr : Covers startlrrlllrrrlr :=
  Surge.covers (g := triallrrlllrrrlr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrrrl : Covers startlrrlllrrrl :=
  Surge.join 0 37 prooflrrlllrrrll prooflrrlllrrrlr (by decide +kernel)

private def startlrrlllrrrr : Start := ⟨33,42,39,42,54,73,16,24⟩

private def startlrrlllrrrrl : Start := ⟨33,37,39,42,54,73,16,24⟩

private def startlrrlllrrrrll : Start := ⟨33,37,39,42,54,63,16,24⟩

private def triallrrlllrrrrll : Guide :=
  (.cut 3 20
 (.cut 0 34
 (.pay (.excess 38
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,82397376057551569473095629537280⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,82397376057551569473095816183808⟩,⟨1,3,24,174935949663518171813497068847104⟩,⟨0,0,28,130568098866497529328872612429824⟩])))
 (.cut 1 39
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,285222307462012541798553472729819⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,285221657059710604492714556784640⟩,⟨1,3,24,545090277936501637433862423314432⟩,⟨0,0,28,641431814223283543044799999246336⟩])))
 (.cut 2 58
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,1,2,26,26⟩ [⟨2,4,22,285221657059710604492714556784868⟩,⟨1,1,28,285222307462012541798553443369582⟩,⟨0,0,36,641432086231592956336364687721224⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,641431548259451042187773430727433⟩,⟨1,1,34,641432086231911162671636177486441⟩,⟨0,0,36,641432086231592956722293269070391⟩])))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,641432086231592956722293269070391⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨2,3,24,655375985333131027373221350473728⟩,⟨0,0,30,737773397658753486450526171168768⟩]))))
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,641432086231592956336364308136712⟩])
 (.excess 40
 (.choose ⟨0,4,3,29,29⟩ [⟨3,3,30,545090640614247521822615244112603⟩,⟨1,1,32,641432086231592956336364278776584⟩,⟨0,0,36,737773592295866937559549152854794⟩])
 (.pop 35
 (.choose ⟨0,4,3,29,29⟩ [⟨3,3,30,174936665347989612376912688054890⟩,⟨2,2,32,174936069347560542364729148965640⟩,⟨1,1,34,174936665347989612376912806544141⟩,⟨0,0,36,930456483530305316439988961805070⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨1,2,24,641431877087871190992168733900800⟩,⟨0,0,32,737773397658617441712982728900608⟩]))))))))
 (.cut 1 39
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,285221657059991917942371127395035⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,285221657059920436116392885879012⟩,⟨2,2,26,391704307479091706538106801881710⟩,⟨1,1,34,391704382432564003775102736925299⟩])))
 (.cut 0 33
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,60847612041030125169238311174927⟩])
 (.choose ⟨0,4,3,29,29⟩ [⟨1,1,30,60847353330904727638594924053264⟩,⟨0,0,36,311842999081670666033559934862097⟩])))
 (.cut 2 54
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,798620262582454568284393094251120⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,627487386821238393530066207244773⟩,⟨3,4,26,384098493338083101442252680987123⟩,⟨2,2,30,799887895048795503535720996274792⟩])))
 (.cut 0 35
 (.cut 2 57
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,798620262583074839751505880285808⟩,⟨0,0,36,798620262583074839751506055398164⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,32,798620262583074839751505880285808⟩,⟨0,0,36,1002712581041650593685247821349654⟩])))
 (.cut 2 62
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,391704382432494827891090047107699⟩])
 (.excess 40
 (.choose ⟨0,4,3,29,29⟩ [⟨2,2,30,394239683632951286694083453518451⟩,⟨1,1,34,300433568230281981734427604026132⟩,⟨0,0,36,1006514964647316508085991049790232⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,384098403877724635375100982460843⟩,⟨3,4,26,394239683632951286694083453518601⟩,⟨3,3,30,394239683632951286694083453518324⟩,⟨2,2,32,798620254119976136522631963738907⟩,⟨1,1,34,1006515538887046237389710829814548⟩]))))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,1012853794306073611271590969869085⟩,⟨0,0,36,831579764518076281224249750848288⟩]))))
 (.cut 2 62
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,391704354627209047428352137233011⟩])
 (.excess 40
 (.choose ⟨0,4,3,29,29⟩ [⟨2,2,30,394240097085589665570994311398003⟩,⟨1,1,34,300433952668701842860907723490084⟩,⟨0,0,36,1006515535260287225737398247752485⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,384098643245044989820177486971307⟩,⟨3,4,26,394239681215107718138558212473609⟩,⟨3,3,30,394240097085589665570994311397876⟩,⟨2,2,32,798620638558395997649112083202843⟩,⟨1,1,34,1006515336996452808793078061073188⟩]))))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1006515553394174519956835948036902⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,32,1006515535260287225592262792577829⟩,⟨0,0,36,1029333267825095848594306942108457⟩])))))))))

private theorem prooflrrlllrrrrll : Covers startlrrlllrrrrll :=
  Surge.covers (g := triallrrlllrrrrll) Level1.valid (by decide +kernel)

private def startlrrlllrrrrlr : Start := ⟨33,37,39,42,64,73,16,24⟩

private def triallrrlllrrrrlr : Guide :=
  (.cut 1 39
 (.pay (.excess 34
 (.choose ⟨0,1,0,28,27⟩ [⟨0,0,28,391704424744993054560225493779163⟩])
 (.excess 36
 (.choose ⟨0,2,3,27,26⟩ [⟨2,2,24,391704412655734857721241134956772⟩,⟨1,1,34,649037496591323623064056244470491⟩,⟨0,0,36,300434120709476085777074781946623⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,22,129300708185349340010208024330468⟩,⟨2,2,28,391704424744993054560225493779163⟩,⟨1,1,34,391704963925908602684837412733698⟩]))))
 (.cut 3 17
 (.pay (.excess 38
 (.choose ⟨0,4,3,33,33⟩ [⟨2,3,26,363816069227568321218575443428059⟩,⟨0,0,30,969753457500034086970983252493039⟩])
 (.pop 35
 (.choose ⟨0,2,1,29,28⟩ [⟨0,0,32,930456426710502411862791558267693⟩])
 (.pop 36
 (.excess 40
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,737773531849052530390232208507696⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,3,22,731435006839932858537716924547072⟩,⟨0,0,28,737773397658700452061313608187904⟩]))
 (.choose ⟨2,1,0,25,25⟩ [⟨1,3,22,731435136194995557303038618107904⟩,⟨0,0,28,737773397658753486450525523148800⟩])))))
 (.cut 3 19
 (.pay (.excess 40
 (.choose ⟨0,4,3,33,33⟩ [⟨3,4,26,363816187702298643452234273129179⟩,⟨2,3,28,969753056136661975133999284093746⟩,⟨1,2,30,969753457500034086970983580697395⟩,⟨0,0,32,737773397658268106497086894113546⟩])
 (.pop 35
 (.choose ⟨0,2,1,29,28⟩ [⟨0,0,32,930456426711091554751645657072398⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,969753536080561696983843568877568⟩,⟨1,3,24,882285659171923703735286508814336⟩,⟨0,2,28,737773397658581701146339698540544⟩,⟨0,0,32,737773558445992411053125786402816⟩]))))
 (.cut 0 33
 (.pay (.choose ⟨0,4,3,33,33⟩ [⟨1,2,26,60847612041030125815751148307215⟩,⟨0,0,32,311842999081670666680072771994385⟩]))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,1,0,28,27⟩ [⟨0,2,28,391704409029540777480841582347010⟩,⟨0,0,32,300434142470053216514678968025855⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,22,391704654440811159009649682809563⟩,⟨2,2,28,907638203322430143889999786935042⟩,⟨1,1,34,300433580320218096027794429444918⟩])))
 (.cut 2 67
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,1006514964647281920888354076885798⟩,⟨0,0,36,1029332675451390049970159199716151⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,394239683632951286917284313956852⟩,⟨3,4,26,394239683632951286917284313956979⟩,⟨2,3,28,1006514952557405758670456997544760⟩,⟨2,2,32,1006514952558058312242064472933174⟩])))
 (.pay (.excess 40
 (.choose ⟨0,5,3,35,35⟩ [⟨1,2,28,300433568230959899881502138172214⟩,⟨0,0,32,1029332675451462684024949431075641⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,1049615072965843476166053732549435⟩,⟨1,1,34,1052151001598812997098139911455549⟩,⟨0,0,36,1029333293212402015618840426185535⟩])))))))))

private theorem prooflrrlllrrrrlr : Covers startlrrlllrrrrlr :=
  Surge.covers (g := triallrrlllrrrrlr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrrrrl : Covers startlrrlllrrrrl :=
  Surge.join 2 63 prooflrrlllrrrrll prooflrrlllrrrrlr (by decide +kernel)

private def startlrrlllrrrrr : Start := ⟨38,42,39,42,54,73,16,24⟩

private def triallrrlllrrrrr : Guide :=
  (.cut 2 63
 (.cut 1 39
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,77095353056722921372815317592415666949⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,22,370854896045640125971790569558508568792⟩,⟨2,2,28,77095872792905654977668067609695748606⟩,⟨1,1,34,77096122520637259370800604944407724545⟩])))
 (.cut 3 20
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,77096106040953387275550449832199979841⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,77095879131242072328950773570398584832⟩,⟨1,2,26,77095865187339343911964140169554034688⟩,⟨0,1,32,77095961528922779338096242847397183488⟩,⟨0,0,36,77095961528922778844645764109076267008⟩])))
 (.cut 2 62
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,77095882934849111183723250949013111619⟩,⟨0,0,36,77095882934225304797871868809595323206⟩])
 (.excess 40
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,32,63803602976999952454685180346209665859⟩,⟨0,0,36,63803950313268041770458575643852407623⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,370854994922480031399600213597868786174⟩,⟨3,4,26,370855270002921408902417463321787630345⟩,⟨3,3,30,370855270003091867605545058184986624513⟩,⟨2,2,32,370855409444657892710779591158734521155⟩,⟨1,1,34,326991093478677757824494620042481107785⟩]))))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,63803950313270459624403647911415513927⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,32,326991093478681384605412228443825767239⟩,⟨0,0,36,326990918542903388817645111569444504395⟩]))))))
 (.cut 3 20
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,63804016230832080438497900416936706893⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,77096106041179456403818360198498615296⟩,⟨1,3,24,77096106040953387275550449832199979008⟩,⟨0,0,28,77095961528922778844645764109076267008⟩])))
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,77096131393742949530834562163423576839⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,326990746142238000341359449400206688769⟩,⟨3,4,26,326990994601238224823527081467260699398⟩,⟨2,3,28,326991093477985042625420766546506023750⟩,⟨2,2,32,326991136578174359198443257126887359239⟩,⟨1,1,34,326991136578763106145229636325820334903⟩])))))

private theorem prooflrrlllrrrrr : Covers startlrrlllrrrrr :=
  Surge.covers (g := triallrrlllrrrrr) Level1.valid (by decide +kernel)

private theorem prooflrrlllrrrr : Covers startlrrlllrrrr :=
  Surge.join 0 37 prooflrrlllrrrrl prooflrrlllrrrrr (by decide +kernel)

private theorem prooflrrlllrrr : Covers startlrrlllrrr :=
  Surge.join 1 38 prooflrrlllrrrl prooflrrlllrrrr (by decide +kernel)

private theorem prooflrrlllrr : Covers startlrrlllrr :=
  Surge.join 3 15 prooflrrlllrrl prooflrrlllrrr (by decide +kernel)

private theorem prooflrrlllr : Covers startlrrlllr :=
  Surge.join 2 53 prooflrrlllrl prooflrrlllrr (by decide +kernel)

private theorem prooflrrlll : Covers startlrrlll :=
  Surge.join 0 32 prooflrrllll prooflrrlllr (by decide +kernel)

private def startlrrllr : Start := ⟨22,42,43,51,34,73,7,24⟩

private def startlrrllrl : Start := ⟨22,22,43,51,43,73,9,24⟩

private def triallrrllrl : Guide :=
  (.pay (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,48⟩]))

private theorem prooflrrllrl : Covers startlrrllrl :=
  Surge.covers (g := triallrrllrl) Level1.valid (by decide +kernel)

private def startlrrllrr : Start := ⟨23,42,43,51,43,73,9,24⟩

private def startlrrllrrl : Start := ⟨23,32,43,51,43,73,9,24⟩

private def startlrrllrrll : Start := ⟨23,32,43,47,43,73,9,24⟩

private def startlrrllrrlll : Start := ⟨23,32,43,47,43,58,9,24⟩

private def startlrrllrrllll : Start := ⟨23,32,43,47,43,58,9,16⟩

private def triallrrllrrllll : Guide :=
  (.cut 0 26
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,151732604633088⟩]))
 (.cut 2 51
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,70117772477630953973350400⟩])
 (.pop 28
 (.excess 44
 (.choose ⟨2,1,0,25,25⟩ [⟨1,2,24,84662395338752⟩,⟨0,1,32,447501232504832⟩,⟨0,0,36,423311976693760⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,2,26,84662395338752⟩,⟨1,1,34,447501232504832⟩,⟨0,0,36,472789999943680⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,70117772477630954025779200⟩,⟨3,3,30,70117772477630954350837760⟩,⟨2,2,32,70117772477630954458841088⟩,⟨1,1,34,58028514281847501556285440⟩,⟨0,0,36,58028558092930647302602752⟩]))))
 (.cut 2 57
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,70117772477630953973350400⟩])
 (.pop 28
 (.excess 44
 (.choose ⟨2,1,0,25,25⟩ [⟨1,3,22,84662395338752⟩,⟨0,0,28,247390116249600⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,84662395338752⟩,⟨0,0,30,472789999943680⟩]))
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,70117772477630953973350400⟩,⟨0,0,30,58028558092930646821306368⟩]))))
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,70117772477630953973350400⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,4,22,70117772477630953973350400⟩,⟨1,3,26,58028514281647389947199488⟩,⟨0,0,28,58028558092930646821306368⟩]))))))

private theorem prooflrrllrrllll : Covers startlrrllrrllll :=
  Surge.covers (g := triallrrllrrllll) Level1.valid (by decide +kernel)

private def startlrrllrrlllr : Start := ⟨23,32,43,47,43,58,17,24⟩

private def startlrrllrrlllrl : Start := ⟨23,23,43,47,43,58,17,24⟩

private def triallrrllrrlllrl : Guide :=
  (.pay (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,292552983⟩]))

private theorem prooflrrllrrlllrl : Covers startlrrllrrlllrl :=
  Surge.covers (g := triallrrllrrlllrl) Level1.valid (by decide +kernel)

private def startlrrllrrlllrr : Start := ⟨24,32,43,47,43,58,17,24⟩

private def startlrrllrrlllrrl : Start := ⟨24,28,43,47,43,58,17,24⟩

private def startlrrllrrlllrrll : Start := ⟨24,28,43,45,43,58,17,24⟩

private def triallrrllrrlllrrll : Guide :=
  (.cut 2 50
 (.cut 3 20
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,84662395338752⟩])
 (.pop 24
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,63771742568520⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,47279097511936⟩,⟨2,3,26,102254958870528⟩,⟨1,2,30,231997400154112⟩,⟨0,0,32,247390523097088⟩]))))
 (.cut 3 21
 (.pay (.excess 36
 (.choose ⟨0,1,0,28,27⟩ [⟨0,0,28,47279234875691⟩])
 (.excess 40
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,47279097512217⟩,⟨2,2,32,47279097512235⟩])
 (.pop 24
 (.choose ⟨0,1,1,28,25⟩ [⟨0,2,28,63771742569296⟩,⟨0,0,32,63771742569010⟩])
 (.excess 42
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,47279286255616⟩,⟨1,3,24,102254876033024⟩,⟨0,0,28,247390429773824⟩])
 (.pop 25
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,71468255805440⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,4,20,241892558110720⟩,⟨0,3,24,308962767405056⟩,⟨0,0,28,247390116249600⟩])))))))
 (.cut 2 43
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,47279235924269⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨3,3,26,47279097512214⟩,⟨2,2,32,47279235924269⟩])))
 (.cut 1 43
 (.pay (.excess 38
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,30,47279097512235⟩,⟨0,0,32,47279235924271⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,47279097512214⟩,⟨2,2,32,47279235924271⟩])))
 (.cut 0 26
 (.cut 0 25
 (.cut 2 47
 (.cut 3 23
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,47279235924271⟩])
 (.excess 42
 (.choose ⟨0,2,3,25,24⟩ [⟨3,3,24,47279097512214⟩,⟨2,2,32,47279235924269⟩])
 (.pop 24
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,63771890417664⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨1,2,24,325455733325824⟩,⟨0,0,32,306764061868032⟩])))))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,325455677751916⟩,⟨0,0,36,325455677751614⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,6597167284497⟩,⟨3,3,28,47279235924269⟩,⟨2,2,32,325455677751916⟩]))))
 (.pay (.excess 40
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,30,47279235924588⟩,⟨0,0,32,325455677751927⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,4,24,47279097512214⟩,⟨2,2,30,325455677751916⟩]))))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,259485037757265⟩,⟨0,0,36,687195105001974⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,308963282256360⟩,⟨3,3,28,308963094561069⟩,⟨2,2,32,102254874985297⟩]))))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,259485040902994⟩,⟨0,0,36,259485041951222⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,47279289401767⟩,⟨3,3,28,47279295693651⟩,⟨2,2,32,102254878130796⟩]))))))))
 (.cut 3 20
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,84662395338752⟩])
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,151732604633088⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨2,4,22,114349637107712⟩,⟨1,3,26,247390567137280⟩,⟨0,0,28,247390700306432⟩]))))
 (.cut 1 43
 (.pay (.excess 38
 (.choose ⟨0,2,3,29,29⟩ [⟨2,4,22,47279234875617⟩,⟨1,2,26,47279234875679⟩,⟨0,0,32,47279235924279⟩])
 (.pop 25
 (.excess 40
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,47279234875679⟩,⟨1,1,34,283674235896119⟩,⟨0,0,36,283674235896126⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,4,24,47279234875890⟩,⟨2,2,30,325455677751599⟩]))
 (.choose ⟨0,2,3,25,25⟩ [⟨3,3,24,47279238021543⟩,⟨2,2,32,47279298839160⟩,⟨1,1,34,259485544219126⟩]))))
 (.cut 2 53
 (.pay (.excess 40
 (.choose ⟨0,3,2,31,31⟩ [⟨5,5,26,47279097512217⟩,⟨1,2,28,47279235924271⟩,⟨0,0,32,259484980085367⟩])
 (.excess 42
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,47279097512235⟩,⟨2,2,32,47279235924271⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,47279097512214⟩,⟨3,3,28,47279235924271⟩,⟨2,2,32,259484980085367⟩]))))
 (.pay (.excess 40
 (.choose ⟨0,2,3,29,29⟩ [⟨2,4,22,47279234875679⟩,⟨1,2,26,47279235924271⟩,⟨0,0,32,259484980085054⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,47279097512235⟩,⟨3,3,26,47279235924271⟩,⟨2,2,32,259484980085054⟩])))))))

private theorem prooflrrllrrlllrrll : Covers startlrrllrrlllrrll :=
  Surge.covers (g := triallrrllrrlllrrll) Level1.valid (by decide +kernel)

private def startlrrllrrlllrrlr : Start := ⟨24,28,46,47,43,58,17,24⟩

private def triallrrllrrlllrrlr : Guide :=
  (.cut 3 17
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,84662395338752⟩])
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,151732604633088⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,4,22,84662395338752⟩,⟨0,0,26,513471930171392⟩]))))
 (.cut 3 20
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,84662395338752⟩])
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,151732604633088⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,114349637107712⟩,⟨2,4,24,247390414045184⟩,⟨0,0,26,315560421228544⟩]))))
 (.cut 2 47
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,102254817313399⟩])
 (.excess 44
 (.choose ⟨0,3,4,25,24⟩ [⟨3,3,26,47279235924269⟩,⟨2,2,32,102254817313399⟩])
 (.pop 24
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,63772006810452⟩,⟨0,0,36,63772006810453⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,47279286255616⟩,⟨1,2,26,247390431870976⟩,⟨0,0,32,534363312750592⟩])))))
 (.cut 3 21
 (.pay (.excess 40
 (.choose ⟨0,2,3,29,29⟩ [⟨2,4,22,47279234875691⟩,⟨1,3,26,47279235924271⟩,⟨0,0,30,259484980085590⟩])
 (.excess 44
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,47279097512235⟩,⟨3,4,26,47279235924271⟩,⟨2,2,30,259484980085590⟩])
 (.pop 25
 (.pop 24
 (.choose ⟨0,2,1,29,28⟩ [⟨0,0,32,113249765819102⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,306763744149504⟩]))
 (.choose ⟨0,2,3,25,24⟩ [⟨3,3,24,114349508133719⟩,⟨2,2,32,332052810433082⟩])))))
 (.cut 2 48
 (.pay (.excess 40
 (.choose ⟨0,3,1,31,31⟩ [⟨0,0,30,259484980085367⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,47279235924269⟩,⟨3,3,28,102254817313388⟩,⟨2,2,32,332052803093336⟩])))
 (.cut 0 26
 (.cut 2 53
 (.cut 0 24
 (.pay (.excess 42
 (.choose ⟨0,3,2,31,31⟩ [⟨2,3,26,8796385575215⟩,⟨1,2,30,8796385575543⟩,⟨0,1,32,259484852159321⟩,⟨0,0,36,259484852159317⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,259484852159321⟩,⟨0,0,34,306764076548949⟩])))
 (.pay (.excess 42
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,308963058909184⟩,⟨0,0,20,247390417190912⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,308963053667155⟩,⟨3,3,28,943381513503570⟩,⟨2,2,32,687195080884852⟩]))))
 (.pay (.excess 42
 (.choose ⟨0,2,3,29,29⟩ [⟨2,4,22,47279235924271⟩,⟨1,3,26,259484980085367⟩,⟨1,2,30,259484980085054⟩,⟨0,1,32,332052812530455⟩,⟨0,0,36,878510091535139⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,285873259151663⟩,⟨3,3,26,259484980085367⟩,⟨2,2,32,937883719435031⟩]))))
 (.cut 2 56
 (.pay (.excess 42
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,231997465165824⟩,⟨0,0,20,332052812529664⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,47279295693432⟩,⟨3,4,26,259485040902994⟩,⟨3,3,30,259485041951222⟩,⟨2,2,32,332053171143515⟩])))
 (.pay (.excess 44
 (.choose ⟨0,5,3,35,35⟩ [⟨1,2,28,332053171143515⟩,⟨0,0,32,247390775804707⟩])
 (.choose ⟨0,4,3,29,29⟩ [⟨1,1,30,247390775804764⟩,⟨0,0,36,260584915338077⟩]))))))))))

private theorem prooflrrllrrlllrrlr : Covers startlrrllrrlllrrlr :=
  Surge.covers (g := triallrrllrrlllrrlr) Level1.valid (by decide +kernel)

private theorem prooflrrllrrlllrrl : Covers startlrrllrrlllrrl :=
  Surge.join 1 45 prooflrrllrrlllrrll prooflrrllrrlllrrlr (by decide +kernel)

private def startlrrllrrlllrrr : Start := ⟨29,32,43,47,43,58,17,24⟩

private def triallrrllrrlllrrr : Guide :=
  (.cut 2 48
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,337290422423736263649526622⟩])
 (.pop 29
 (.excess 44
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,231997272227840⟩,⟨0,0,28,247390789435392⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,3,22,314460325543936⟩,⟨0,0,28,534362651099136⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,21760977194838352902225920⟩,⟨1,2,26,337290625337890288490774528⟩,⟨0,0,32,337290625337896885794373632⟩]))))
 (.cut 3 22
 (.pay (.excess 40
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,70118038802656847829401600⟩,⟨0,0,20,337290625337695674262618112⟩])
 (.excess 44
 (.choose ⟨0,4,3,29,29⟩ [⟨2,2,30,337290625337921074687377716⟩,⟨0,0,34,70117816288903216272245380⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,337290644937489895747747840⟩,⟨2,4,24,70118019202995667873038336⟩,⟨0,0,26,58028761006917546074439680⟩]))))
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,337290625337692375727734784⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,337290422423736263650574644⟩,⟨2,2,32,337290625337921074682134854⟩])))))

private theorem prooflrrllrrlllrrr : Covers startlrrllrrlllrrr :=
  Surge.covers (g := triallrrllrrlllrrr) Level1.valid (by decide +kernel)

private theorem prooflrrllrrlllrr : Covers startlrrllrrlllrr :=
  Surge.join 0 28 prooflrrllrrlllrrl prooflrrllrrlllrrr (by decide +kernel)

private theorem prooflrrllrrlllr : Covers startlrrllrrlllr :=
  Surge.join 0 23 prooflrrllrrlllrl prooflrrllrrlllrr (by decide +kernel)

private theorem prooflrrllrrlll : Covers startlrrllrrlll :=
  Surge.join 3 16 prooflrrllrrllll prooflrrllrrlllr (by decide +kernel)

private def startlrrllrrllr : Start := ⟨23,32,43,47,59,73,9,24⟩

private def startlrrllrrllrl : Start := ⟨23,32,43,47,59,73,9,10⟩

private def triallrrllrrllrl : Guide :=
  (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,70117772477630953973350400⟩])
 (.pop 23
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨0,1,5,26,9⟩ [⟨5,5,26,124519434360289266887557840⟩,⟨0,0,36,70117772478180710552699743⟩]))))

private theorem prooflrrllrrllrl : Covers startlrrllrrllrl :=
  Surge.covers (g := triallrrllrrllrl) Level1.valid (by decide +kernel)

private def startlrrllrrllrr : Start := ⟨23,32,43,47,59,73,11,24⟩

private def startlrrllrrllrrl : Start := ⟨23,23,43,47,59,73,11,24⟩

private def triallrrllrrllrrl : Guide :=
  (.pay (.excess 8
 (.choose ⟨0,1,0,29,27⟩ [⟨0,0,24,0⟩])
 (.choose ⟨0,2,1,31,31⟩ [⟨1,3,26,108003431⟩,⟨0,0,28,60817725⟩])))

private theorem prooflrrllrrllrrl : Covers startlrrllrrllrrl :=
  Surge.covers (g := triallrrllrrllrrl) Level1.valid (by decide +kernel)

private def startlrrllrrllrrr : Start := ⟨24,32,43,47,59,73,11,24⟩

private def startlrrllrrllrrrl : Start := ⟨24,32,43,47,59,73,11,11⟩

private def triallrrllrrllrrrl : Guide :=
  (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,70117772477630953973350400⟩])
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,151732604633088⟩])
 (.choose ⟨0,1,4,25,16⟩ [⟨4,5,24,70117772477630954210329240⟩,⟨4,4,28,70117772477630954210329440⟩]))))

private theorem prooflrrllrrllrrrl : Covers startlrrllrrllrrrl :=
  Surge.covers (g := triallrrllrrllrrrl) Level1.valid (by decide +kernel)

private def startlrrllrrllrrrr : Start := ⟨24,32,43,47,59,73,12,24⟩

private def triallrrllrrllrrrr : Guide :=
  (.cut 0 28
 (.cut 3 18
 (.cut 0 26
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,151732604633088⟩]))
 (.cut 2 65
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,84662395338752⟩])
 (.excess 44
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,111050911384128⟩,⟨0,0,34,423312693920325⟩])
 (.choose ⟨0,1,3,25,21⟩ [⟨4,5,24,47279236973037⟩,⟨3,3,26,114349446267456⟩]))))
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,84662395338752⟩])
 (.choose ⟨0,1,2,26,24⟩ [⟨3,3,24,332052748567140⟩,⟨2,2,32,332052788412997⟩,⟨0,0,36,841127242498913⟩])))))
 (.cut 3 20
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,84662395338752⟩])
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,151732604633088⟩])
 (.choose ⟨0,1,2,26,24⟩ [⟨3,3,24,332052748567140⟩,⟨2,2,32,332052788412997⟩,⟨0,0,36,260585163850593⟩]))))
 (.cut 3 21
 (.pay (.excess 40
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,247390352179200⟩,⟨0,0,20,256186546913280⟩])
 (.pop 26
 (.pop 24
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,63771742568448⟩])
 (.excess 44
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,247390116249600⟩,⟨0,0,20,332052511588352⟩])
 (.pop 25
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,71468255805440⟩])
 (.choose ⟨0,1,2,26,24⟩ [⟨3,4,24,332052849230384⟩,⟨2,2,30,332052760101434⟩,⟨0,0,36,807042443903796⟩]))))
 (.choose ⟨0,1,3,25,23⟩ [⟨3,4,22,332052748567140⟩,⟨2,2,28,332053237203525⟩]))))
 (.cut 1 43
 (.pay (.excess 38
 (.choose ⟨0,4,1,37,37⟩ [⟨0,2,26,47279327150391⟩,⟨0,0,32,47279327150400⟩])
 (.pop 24
 (.excess 40
 (.choose ⟨0,1,2,25,25⟩ [⟨2,2,22,52776892629301⟩,⟨1,1,34,52777383362880⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,52776666136863⟩,⟨2,2,26,52777383362871⟩]))
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,47279269479092⟩,⟨2,2,26,47279536866059⟩,⟨1,1,34,259485281026916⟩]))))
 (.cut 2 61
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,259484980085054⟩,⟨0,0,32,259484980085532⟩])
 (.excess 44
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,26,47279234875617⟩,⟨2,2,28,259484980085054⟩,⟨1,1,34,332052812530462⟩,⟨0,0,36,247390451794723⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,47279235924271⟩,⟨3,4,26,259484980085367⟩,⟨3,3,30,259484980085054⟩,⟨2,2,32,332052812530455⟩]))))
 (.cut 2 65
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,259484980085532⟩,⟨0,0,32,259485045096769⟩])
 (.excess 44
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,26,47279234875617⟩,⟨2,2,28,259484980085532⟩,⟨1,1,34,332052812530467⟩,⟨0,0,36,562950288966501⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,47279235924279⟩,⟨3,3,26,259484980085054⟩,⟨2,2,32,332052812530462⟩]))))
 (.cut 1 45
 (.pay (.excess 38
 (.choose ⟨0,4,1,37,37⟩ [⟨0,0,26,47279327150400⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,22,47279300935991⟩,⟨2,3,28,259485045097242⟩,⟨2,2,32,259485081796929⟩,⟨1,1,34,332053316895376⟩])))
 (.cut 3 23
 (.pay (.excess 44
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,247390442356736⟩,⟨0,0,20,339749428527104⟩])
 (.pop 24
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,270480118382592⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨2,2,24,332053335769868⟩,⟨1,1,34,562950823740262⟩]))))
 (.pay (.excess 42
 (.choose ⟨0,4,1,37,37⟩ [⟨1,3,26,259485045096769⟩,⟨0,2,28,332053316895376⟩,⟨0,0,32,332053316895552⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,4,22,259485045097242⟩,⟨2,2,28,332053316895376⟩])))))))))))
 (.cut 3 18
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,70117772477630953973350400⟩])
 (.pop 30
 (.excess 44
 (.choose ⟨0,3,2,31,29⟩ [⟨3,3,30,283674052395513⟩,⟨0,0,32,339749858443883⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,84662447768068⟩,⟨3,3,26,283674236944889⟩,⟨2,2,32,283674765427307⟩]))
 (.choose ⟨0,1,5,25,17⟩ [⟨3,3,22,70117816288618442456564183⟩]))))
 (.pay (.excess 44
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,124519478171333929686007808⟩,⟨0,0,20,70117981156678374510297088⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨3,3,26,58028558092756924709732676⟩,⟨0,0,32,70117981157118180069475175⟩])))))

private theorem prooflrrllrrllrrrr : Covers startlrrllrrllrrrr :=
  Surge.covers (g := triallrrllrrllrrrr) Level1.valid (by decide +kernel)

private theorem prooflrrllrrllrrr : Covers startlrrllrrllrrr :=
  Surge.join 3 11 prooflrrllrrllrrrl prooflrrllrrllrrrr (by decide +kernel)

private theorem prooflrrllrrllrr : Covers startlrrllrrllrr :=
  Surge.join 0 23 prooflrrllrrllrrl prooflrrllrrllrrr (by decide +kernel)

private theorem prooflrrllrrllr : Covers startlrrllrrllr :=
  Surge.join 3 10 prooflrrllrrllrl prooflrrllrrllrr (by decide +kernel)

private theorem prooflrrllrrll : Covers startlrrllrrll :=
  Surge.join 2 58 prooflrrllrrlll prooflrrllrrllr (by decide +kernel)

private def startlrrllrrlr : Start := ⟨23,32,48,51,43,73,9,24⟩

private def startlrrllrrlrl : Start := ⟨23,23,48,51,48,73,10,24⟩

private def triallrrllrrlrl : Guide :=
  (.pay (.excess 8
 (.choose ⟨0,1,0,29,27⟩ [⟨0,0,24,0⟩])
 (.choose ⟨0,2,1,31,31⟩ [⟨1,3,26,108003431⟩,⟨0,0,28,60817725⟩])))

private theorem prooflrrllrrlrl : Covers startlrrllrrlrl :=
  Surge.covers (g := triallrrllrrlrl) Level1.valid (by decide +kernel)

private def startlrrllrrlrr : Start := ⟨24,32,48,51,48,73,10,24⟩

private def startlrrllrrlrrl : Start := ⟨24,32,48,51,48,73,10,17⟩

private def triallrrllrrlrrl : Guide :=
  (.cut 2 57
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,70117772477630953973350400⟩])
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,151732604633088⟩])
 (.pop 29
 (.excess 46
 (.choose ⟨2,1,0,25,25⟩ [⟨2,4,22,84662395338752⟩,⟨1,3,26,247390116249600⟩,⟨0,0,28,513471930171392⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,447501232504832⟩,⟨2,3,28,700388906893312⟩,⟨0,0,30,568447511560192⟩]))
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,58028514281847501063454720⟩,⟨2,3,28,58028558092930646821306368⟩,⟨0,0,30,58028558092985622402695168⟩])))))
 (.cut 1 49
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,70117772477630953973350400⟩])
 (.excess 46
 (.choose ⟨0,1,2,26,24⟩ [⟨3,3,24,70117816288648129371177465⟩,⟨2,2,32,70117772477630954887709424⟩,⟨0,0,36,70117772478180710702646113⟩])
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,151732604633088⟩])
 (.choose ⟨0,2,3,27,24⟩ [⟨4,4,24,70117816288648129270514169⟩,⟨2,2,30,70117772477886041436455531⟩,⟨0,0,36,70117981157125876531331946⟩])))))
 (.pay (.excess 46
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,58028558092930646821306368⟩,⟨0,0,20,58028514282034418040176640⟩])
 (.choose ⟨0,1,1,27,26⟩ [⟨3,3,26,70117772477886041586401899⟩,⟨0,0,32,58029285586848655134950250⟩])))))

private theorem prooflrrllrrlrrl : Covers startlrrllrrlrrl :=
  Surge.covers (g := triallrrllrrlrrl) Level1.valid (by decide +kernel)

private def startlrrllrrlrrr : Start := ⟨24,32,48,51,48,73,18,24⟩

private def startlrrllrrlrrrl : Start := ⟨24,32,48,51,48,48,18,24⟩

private def triallrrllrrlrrrl : Guide :=
  (.pay (.excess 40
 (.choose ⟨0,3,1,31,31⟩ [⟨0,0,30,58028558092756924321759863⟩])
 (.excess 46
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,21760977195130823020380461⟩,⟨3,3,28,337290625337921074483954284⟩,⟨2,2,32,337290625337921074951619416⟩])
 (.pop 24
 (.choose ⟨0,3,2,28,28⟩ [⟨0,0,32,306764569379441⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨2,2,26,337290625337921074464030720⟩,⟨0,0,34,124519478171563728274718720⟩])))))

private theorem prooflrrllrrlrrrl : Covers startlrrllrrlrrrl :=
  Surge.covers (g := triallrrllrrlrrrl) Level1.valid (by decide +kernel)

private def startlrrllrrlrrrr : Start := ⟨24,32,48,51,49,73,18,24⟩

private def startlrrllrrlrrrrl : Start := ⟨24,28,48,51,49,73,18,24⟩

private def startlrrllrrlrrrrll : Start := ⟨24,28,48,51,49,61,18,24⟩

private def startlrrllrrlrrrrlll : Start := ⟨24,28,48,51,49,61,18,19⟩

private def triallrrllrrlrrrrlll : Guide :=
  (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,84662395338752⟩])
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,151732604633088⟩])
 (.excess 46
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,114349793346053⟩,⟨2,2,32,332053095645765⟩])
 (.excess 48
 (.choose ⟨2,1,0,25,25⟩ [⟨2,5,20,247390116249600⟩,⟨1,4,22,472789999943680⟩,⟨0,3,24,568447511560192⟩,⟨0,0,28,841126395248640⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,4,22,472789999943680⟩,⟨0,0,26,556352883654656⟩]))))))

private theorem prooflrrllrrlrrrrlll : Covers startlrrllrrlrrrrlll :=
  Surge.covers (g := triallrrllrrlrrrrlll) Level1.valid (by decide +kernel)

private def startlrrllrrlrrrrllr : Start := ⟨24,28,48,51,49,61,20,24⟩

private def startlrrllrrlrrrrllrl : Start := ⟨24,28,48,51,49,61,20,20⟩

private def triallrrllrrlrrrrllrl : Guide :=
  (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,84662395338752⟩])
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,151732604633088⟩])
 (.excess 48
 (.choose ⟨0,2,3,27,24⟩ [⟨4,4,24,114349793346148⟩,⟨2,2,30,247390700307013⟩,⟨0,0,36,556353701544810⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,5,20,472789999943680⟩,⟨1,4,22,568447511560192⟩,⟨0,0,24,556352883654656⟩])))))

private theorem prooflrrllrrlrrrrllrl : Covers startlrrllrrlrrrrllrl :=
  Surge.covers (g := triallrrllrrlrrrrllrl) Level1.valid (by decide +kernel)

private def startlrrllrrlrrrrllrr : Start := ⟨24,28,48,51,49,61,21,24⟩

private def startlrrllrrlrrrrllrrl : Start := ⟨24,28,48,51,49,49,21,24⟩

private def triallrrllrrlrrrrllrrl : Guide :=
  (.pay (.excess 42
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,30,102254817313086⟩,⟨0,0,32,332052812530292⟩])
 (.excess 46
 (.choose ⟨0,3,4,25,24⟩ [⟨3,3,26,102254817313389⟩,⟨2,2,32,332052803093108⟩])
 (.pop 24
 (.choose ⟨0,3,2,28,28⟩ [⟨0,0,32,306764569379441⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,102254867644416⟩,⟨1,2,26,682797370966016⟩,⟨0,0,32,690493960749056⟩])))))

private theorem prooflrrllrrlrrrrllrrl : Covers startlrrllrrlrrrrllrrl :=
  Surge.covers (g := triallrrllrrlrrrrllrrl) Level1.valid (by decide +kernel)

private def startlrrllrrlrrrrllrrr : Start := ⟨24,28,48,51,50,61,21,24⟩

private def startlrrllrrlrrrrllrrrl : Start := ⟨24,26,48,51,50,61,21,24⟩

private def triallrrllrrlrrrrllrrrl : Guide :=
  (.cut 1 49
 (.cut 0 24
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,52776666137452⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨4,4,26,8796201026167⟩,⟨3,3,30,259484852159317⟩,⟨2,2,32,63772499641197⟩,⟨0,0,34,63772499641119⟩])))
 (.cut 2 52
 (.pay (.excess 42
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,308963058909184⟩,⟨0,0,20,332052812529664⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,4,24,308963304276588⟩,⟨3,3,30,943381626749556⟩,⟨2,2,32,943381294351214⟩])))
 (.cut 2 58
 (.pay (.excess 42
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,332052812529664⟩])
 (.excess 46
 (.choose ⟨0,5,4,30,30⟩ [⟨4,4,28,285873292706424⟩,⟨2,2,30,937884242674455⟩,⟨1,1,34,878510632600355⟩,⟨0,0,36,878510712292189⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,943381513503570⟩,⟨3,3,28,332052812530292⟩,⟨2,2,32,937883736212336⟩]))))
 (.pay (.excess 44
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,247390433968128⟩,⟨0,0,20,247390442356736⟩])
 (.choose ⟨0,5,4,30,30⟩ [⟨4,4,28,937883955364720⟩,⟨2,2,30,878510116700963⟩,⟨1,1,34,878510712292209⟩,⟨0,0,36,878510632600434⟩]))))))
 (.cut 0 24
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,52776666137452⟩])
 (.excess 48
 (.choose ⟨0,1,1,26,26⟩ [⟨4,4,26,8796201026167⟩,⟨3,3,30,259484852159317⟩,⟨2,2,32,63772499641197⟩,⟨0,0,34,63772499641119⟩])
 (.choose ⟨0,4,3,29,29⟩ [⟨3,3,30,63772499641173⟩,⟨2,2,32,113250030060397⟩,⟨0,0,34,52777383363359⟩]))))
 (.cut 3 21
 (.pay (.excess 46
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,970868767326208⟩,⟨0,0,20,617925534810112⟩])
 (.choose ⟨0,2,1,29,28⟩ [⟨0,0,32,617926394643252⟩])))
 (.cut 2 52
 (.pay (.excess 44
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,30,943381800813422⟩,⟨0,0,32,937883736212336⟩])
 (.excess 48
 (.choose ⟨0,3,4,25,24⟩ [⟨4,4,26,308963304276824⟩,⟨2,2,30,943381294351214⟩])
 (.pop 25
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,306764394266624⟩,⟨1,3,24,113250597339136⟩,⟨0,0,28,306764638584832⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨2,3,24,943381626748928⟩,⟨1,2,30,943381897281536⟩,⟨0,0,32,937884341239808⟩])))))
 (.cut 3 22
 (.pay (.excess 42
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,617925835751424⟩])
 (.pop 25
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,113250286960640⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,617925534810112⟩]))))
 (.cut 2 54
 (.pay (.excess 44
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,308963083026432⟩,⟨0,0,20,247390433968128⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,308963417523032⟩,⟨3,3,28,943381294351214⟩,⟨2,2,32,687195609367412⟩])))
 (.pay (.excess 44
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,247390433968128⟩,⟨0,0,20,247390442356736⟩])
 (.excess 48
 (.choose ⟨0,5,4,30,30⟩ [⟨4,4,28,937883955364720⟩,⟨2,2,30,878510116700963⟩,⟨1,1,34,878510712292209⟩,⟨0,0,36,878510632600434⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,937883719434868⟩,⟨4,4,28,937884242674544⟩,⟨3,3,30,937883744600867⟩,⟨2,2,32,878510712292189⟩]))))))))))

private theorem prooflrrllrrlrrrrllrrrl : Covers startlrrllrrlrrrrllrrrl :=
  Surge.covers (g := triallrrllrrlrrrrllrrrl) Level1.valid (by decide +kernel)

private def startlrrllrrlrrrrllrrrr : Start := ⟨27,28,48,51,50,61,21,24⟩

private def triallrrllrrlrrrrllrrrr : Guide :=
  (.cut 2 51
 (.pay (.excess 42
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,332052809384795⟩])
 (.excess 46
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,47279295693651⟩,⟨3,3,28,102254878130678⟩,⟨2,2,32,332052809384795⟩])
 (.excess 48
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,102254878130176⟩,⟨1,2,26,534363542388736⟩,⟨0,0,32,690493960749056⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨2,2,26,534363542388736⟩,⟨1,1,34,260584914288640⟩,⟨0,0,36,690494224990208⟩])))))
 (.cut 3 21
 (.pay (.excess 46
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,970868767326208⟩,⟨0,0,20,339749092982784⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,332052809384821⟩,⟨3,3,28,247390642635333⟩,⟨2,2,32,260584915338102⟩])))
 (.cut 1 49
 (.pay (.excess 44
 (.choose ⟨0,1,1,27,27⟩ [⟨2,3,24,259485270540790⟩,⟨1,2,30,332053171143449⟩,⟨0,0,32,247390947771171⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,259485041951222⟩,⟨3,3,26,332053171143515⟩,⟨2,2,32,247390775804707⟩])))
 (.cut 2 55
 (.pay (.excess 44
 (.choose ⟨0,3,1,31,31⟩ [⟨0,0,30,247390775804764⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,332053023294327⟩,⟨4,4,28,332052809384795⟩,⟨3,3,30,247390775804764⟩,⟨2,2,32,260584915338104⟩])))
 (.pay (.excess 46
 (.choose ⟨0,1,1,27,27⟩ [⟨2,3,24,332053171143515⟩,⟨1,2,30,247390775804714⟩,⟨0,0,32,260585087304561⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,332052809384795⟩,⟨3,4,26,247390775804764⟩,⟨2,2,30,260584915338077⟩])))))))

private theorem prooflrrllrrlrrrrllrrrr : Covers startlrrllrrlrrrrllrrrr :=
  Surge.covers (g := triallrrllrrlrrrrllrrrr) Level1.valid (by decide +kernel)

private theorem prooflrrllrrlrrrrllrrr : Covers startlrrllrrlrrrrllrrr :=
  Surge.join 0 26 prooflrrllrrlrrrrllrrrl prooflrrllrrlrrrrllrrrr (by decide +kernel)

private theorem prooflrrllrrlrrrrllrr : Covers startlrrllrrlrrrrllrr :=
  Surge.join 2 49 prooflrrllrrlrrrrllrrl prooflrrllrrlrrrrllrrr (by decide +kernel)

private theorem prooflrrllrrlrrrrllr : Covers startlrrllrrlrrrrllr :=
  Surge.join 3 20 prooflrrllrrlrrrrllrl prooflrrllrrlrrrrllrr (by decide +kernel)

private theorem prooflrrllrrlrrrrll : Covers startlrrllrrlrrrrll :=
  Surge.join 3 19 prooflrrllrrlrrrrlll prooflrrllrrlrrrrllr (by decide +kernel)

private def startlrrllrrlrrrrlr : Start := ⟨24,28,48,51,62,73,18,24⟩

private def triallrrllrrlrrrrlr : Guide :=
  (.cut 3 21
 (.pay (.excess 42
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,332052835598336⟩])
 (.pop 26
 (.choose ⟨0,1,1,28,26⟩ [⟨5,5,26,247390352180089⟩,⟨0,0,28,807042441806644⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,4,22,562950770262597⟩,⟨2,2,28,260585163850614⟩]))))
 (.cut 3 22
 (.pay (.excess 42
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,332052835598336⟩])
 (.excess 46
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,259484980085625⟩,⟨2,2,26,332053425947514⟩])
 (.pop 25
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,113250631942144⟩,⟨0,0,20,270480630087680⟩])
 (.pop 26
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,979664860348416⟩,⟨0,0,20,807041534787584⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,332052788413308⟩,⟨2,2,26,260585163850614⟩]))))))
 (.cut 2 62
 (.pay (.excess 44
 (.choose ⟨0,1,2,27,27⟩ [⟨2,5,20,259484980085367⟩,⟨2,4,24,259484980085054⟩,⟨1,3,26,332052812530455⟩,⟨0,0,30,247390451794723⟩])
 (.excess 48
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,259484980085054⟩,⟨3,4,26,332052812530455⟩,⟨2,2,30,247390451794723⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,332052812530292⟩,⟨4,4,28,332052812530298⟩,⟨3,3,30,247390451794723⟩,⟨2,2,32,260584916386653⟩]))))
 (.cut 0 26
 (.cut 1 49
 (.cut 2 72
 (.pay (.excess 42
 (.choose ⟨0,4,1,37,37⟩ [⟨1,3,26,259485045096769⟩,⟨0,0,28,332053316895376⟩])
 (.pop 24
 (.choose ⟨0,3,1,34,33⟩ [⟨0,2,28,63772499641213⟩,⟨0,0,32,63772499641214⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨4,5,24,259485281026841⟩,⟨3,4,26,332053335769890⟩,⟨2,3,28,562950875120485⟩,⟨2,2,32,562950875120511⟩,⟨1,1,34,260585177482112⟩]))))
 (.pay (.excess 46
 (.choose ⟨0,4,1,37,37⟩ [⟨0,2,26,260585126101889⟩,⟨0,0,32,260585126101890⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,332052812530467⟩,⟨2,2,26,562950288966529⟩]))))
 (.cut 2 71
 (.pay (.excess 42
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,332053316895376⟩])
 (.excess 48
 (.choose ⟨0,3,5,25,25⟩ [⟨4,5,24,878510026523420⟩,⟨3,4,26,332052812530467⟩,⟨2,3,28,562950288966501⟩,⟨1,1,32,260585126101889⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,878510091535134⟩,⟨3,4,26,247390451794723⟩,⟨3,3,30,562950288966501⟩,⟨2,2,32,260585126101889⟩]))))
 (.pay (.excess 48
 (.choose ⟨0,4,1,37,37⟩ [⟨1,3,26,260585126101889⟩,⟨0,0,28,260585107227522⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨2,2,24,260585126101889⟩])))))
 (.cut 1 49
 (.pay (.excess 44
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,339749369806848⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,332053328429849⟩,⟨2,2,26,562950800671619⟩])))
 (.pay (.excess 44
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,339749369806848⟩])
 (.excess 48
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,332053328429849⟩,⟨2,2,26,562950800671619⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,562950800671530⟩,⟨2,2,32,260585103033215⟩])))))))))

private theorem prooflrrllrrlrrrrlr : Covers startlrrllrrlrrrrlr :=
  Surge.covers (g := triallrrllrrlrrrrlr) Level1.valid (by decide +kernel)

private theorem prooflrrllrrlrrrrl : Covers startlrrllrrlrrrrl :=
  Surge.join 2 61 prooflrrllrrlrrrrll prooflrrllrrlrrrrlr (by decide +kernel)

private def startlrrllrrlrrrrr : Start := ⟨29,32,48,51,49,73,18,24⟩

private def triallrrllrrlrrrrr : Guide :=
  (.cut 2 53
 (.pay (.excess 46
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,337290625337886989285851136⟩,⟨0,0,20,337290625337896884890501120⟩])
 (.pop 29
 (.excess 48
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,231997626646528⟩,⟨0,0,28,341948788375552⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,231997626646528⟩,⟨1,1,28,341948788375552⟩,⟨0,0,36,692693269217280⟩]))
 (.choose ⟨2,1,0,25,25⟩ [⟨3,5,22,337290625337921074146312192⟩,⟨1,3,24,337290625337914477076545536⟩,⟨0,0,28,337290625338275116890456064⟩]))))
 (.cut 3 20
 (.pay (.excess 44
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,70117772477658441764044800⟩,⟨0,0,20,70117981156678374510297088⟩])
 (.choose ⟨0,3,2,31,29⟩ [⟨3,3,30,70117981156678375039828612⟩,⟨0,0,32,58029285586816769509557098⟩])))
 (.cut 3 23
 (.pay (.excess 46
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,124519478171537339337146368⟩,⟨0,0,20,70117981156901575370735616⟩])
 (.excess 48
 (.choose ⟨0,3,5,25,25⟩ [⟨2,2,24,70117981156678375327138436⟩,⟨1,1,34,70117981156901576217985895⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,70117981156678375327138436⟩,⟨2,2,32,70117981156901576217985895⟩]))))
 (.cut 1 49
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,124519478171563727616212992⟩,⟨0,0,20,70117981157125875742801920⟩]))
 (.pay (.excess 48
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,124519478171563727616212992⟩,⟨0,0,20,70117981157125875742801920⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨2,2,24,70117981157118180008657767⟩])))))))

private theorem prooflrrllrrlrrrrr : Covers startlrrllrrlrrrrr :=
  Surge.covers (g := triallrrllrrlrrrrr) Level1.valid (by decide +kernel)

private theorem prooflrrllrrlrrrr : Covers startlrrllrrlrrrr :=
  Surge.join 0 28 prooflrrllrrlrrrrl prooflrrllrrlrrrrr (by decide +kernel)

private theorem prooflrrllrrlrrr : Covers startlrrllrrlrrr :=
  Surge.join 2 48 prooflrrllrrlrrrl prooflrrllrrlrrrr (by decide +kernel)

private theorem prooflrrllrrlrr : Covers startlrrllrrlrr :=
  Surge.join 3 17 prooflrrllrrlrrl prooflrrllrrlrrr (by decide +kernel)

private theorem prooflrrllrrlr : Covers startlrrllrrlr :=
  Surge.join 0 23 prooflrrllrrlrl prooflrrllrrlrr (by decide +kernel)

private theorem prooflrrllrrl : Covers startlrrllrrl :=
  Surge.join 1 47 prooflrrllrrll prooflrrllrrlr (by decide +kernel)

private def startlrrllrrr : Start := ⟨33,42,43,51,43,73,9,24⟩

private def startlrrllrrrl : Start := ⟨33,42,43,47,43,73,9,24⟩

private def startlrrllrrrll : Start := ⟨33,42,43,47,43,58,9,24⟩

private def startlrrllrrrlll : Start := ⟨33,42,43,47,43,58,9,16⟩

private def startlrrllrrrllll : Start := ⟨33,33,43,47,43,58,9,16⟩

private def triallrrllrrrllll : Guide :=
  (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,73523821856055420762720691027968⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,60847315853697033928449607073792⟩,⟨1,2,30,60847566101341694349103306113024⟩,⟨0,0,32,60847566101341694689951910723584⟩])))

private theorem prooflrrllrrrllll : Covers startlrrllrrrllll :=
  Surge.covers (g := triallrrllrrrllll) Level1.valid (by decide +kernel)

private def startlrrllrrrlllr : Start := ⟨34,42,43,47,43,58,9,16⟩

private def startlrrllrrrlllrl : Start := ⟨34,42,43,47,43,43,9,16⟩

private def triallrrllrrrlllrl : Guide :=
  (.pay (.excess 36
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,361550230354458207426690848651065950208⟩,⟨2,4,24,77095706730762859224401711324944400384⟩,⟨1,3,26,77095680110071239854508164731559215104⟩,⟨0,2,28,77095709266369917764496443770965852160⟩,⟨0,0,32,77095763775042286935924338223616098304⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,4,26,77095707998384444875554997658527465472⟩,⟨1,1,30,77095923499322565261084911342479998976⟩,⟨0,0,36,77095931105649290488623690882668822528⟩])))

private theorem prooflrrllrrrlllrl : Covers startlrrllrrrlllrl :=
  Surge.covers (g := triallrrllrrrlllrl) Level1.valid (by decide +kernel)

private def startlrrllrrrlllrr : Start := ⟨34,42,43,47,44,58,9,16⟩

private def triallrrllrrrlllrr : Guide :=
  (.cut 0 38
 (.cut 1 45
 (.cut 2 51
 (.cut 3 11
 (.pay (.excess 38
 (.choose ⟨1,0,0,25,25⟩ [⟨0,2,28,1144689582457238088261962675781632⟩,⟨0,0,32,583120046190992026785498076807168⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,692137557761471535659455411650560⟩,⟨3,3,28,1145957233057724572080491093557248⟩,⟨2,2,32,1148492537884901996573646288584704⟩,⟨0,0,34,1152295493312839148039485454811136⟩])))
 (.cut 0 35
 (.pay (.excess 36
 (.choose ⟨0,1,2,26,26⟩ [⟨2,3,22,174935843277896165690837222556127⟩,⟨1,2,30,174936274864916442128055231579022⟩,⟨0,0,34,174936461039142174643547668480555⟩])
 (.excess 38
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,174936218044900246259966052139008⟩,⟨0,0,30,174936251894973075469690996785152⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,174936112868421962217572528029696⟩,⟨4,4,28,174936297834156526668609083146240⟩,⟨2,2,30,681996664863009834940754912346112⟩,⟨0,0,34,712420315536438326005755879096320⟩]))))
 (.cut 3 15
 (.pay (.excess 38
 (.choose ⟨2,1,0,25,25⟩ [⟨3,5,22,456354547328148447902984453488640⟩,⟨2,4,24,1157365330463285126635450454245376⟩,⟨1,3,26,540019670699936169915561373859840⟩,⟨0,0,28,583119832211173836463841222852608⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,699743404543529151578311036502016⟩,⟨3,3,28,725096699436735529431471981854720⟩,⟨2,2,32,1158633682240975265682685599678464⟩,⟨0,0,34,1161169057185891733478985355493376⟩])))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,731435429963524696051708277555766⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,725096813075762573502383032107008⟩,⟨2,2,32,732703080563752925453204531970048⟩,⟨0,0,34,737773397658640500143074052145152⟩]))))))
 (.cut 3 12
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,731435049152247769808010941039135⟩,⟨0,0,36,731435428754955129112733589439381⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,534949376574905492776708146724864⟩,⟨1,1,30,685799627544031511354129543856128⟩,⟨0,0,36,737773397658753486834255800565760⟩])))
 (.cut 2 55
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,731434762636471115521746999968663⟩,⟨0,0,36,731435144656828352745142799565367⟩])
 (.pop 35
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,930456449680525329457361030480792⟩])
 (.pop 36
 (.excess 40
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,704814410725922922251843146875447⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,673122961963492605504917795241984⟩,⟨2,2,28,704814407099145463407955609124864⟩,⟨0,0,34,737773397658480244053934666153984⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨3,3,26,725096739331033933974425366953984⟩,⟨2,2,32,716223285470750901073554533515264⟩,⟨0,0,34,737773351719325615892631984799744⟩])))))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,731435428754955128848850798772791⟩])
 (.pop 36
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,704814344234763035488406695051264⟩,⟨0,0,30,737773397658700452061313608187904⟩])
 (.pop 37
 (.excess 42
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,731434992332175081276577780072448⟩,⟨0,0,30,737773351719325615892631019061248⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,731434992332175081276578370420736⟩,⟨0,0,30,737773351719325615892631627235328⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,725096698228093328498180428398592⟩,⟨0,0,30,737773397658506761248540332130304⟩]))))))))
 (.cut 3 14
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,731435512170277515513247073043354⟩])
 (.excess 42
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,583119762093274537552042891673600⟩,⟨1,2,26,655375985332902748915308955697152⟩,⟨0,0,32,1171310270450032284841502004215808⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,725096966609139903001213627531264⟩,⟨3,3,28,1172577415718910509350414419230720⟩,⟨2,2,32,1175113222250828806431939948969984⟩,⟨0,0,34,1176380878895799120672530093834240⟩]))))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,731435428754955128848850798772791⟩])
 (.pop 35
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,930456531887591743758368674677656⟩])
 (.excess 42
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,655376393949881660413550337720320⟩,⟨0,0,30,737773397658528666757127187988480⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,725096654706480203976065754857472⟩,⟨4,4,28,716223622760836671685392330653696⟩,⟨1,1,30,737773397658753486450526488887296⟩,⟨0,0,36,1177648453333805630055376260956160⟩])))))))
 (.cut 3 11
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,370855266200072367121074988981464073122⟩,⟨0,0,36,370855342258779553269758761812387431331⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,63804091022015603122677184305494491136⟩,⟨3,3,28,63804092289683128790843609524926939136⟩,⟨2,2,32,136911667552228677378806198289718837248⟩,⟨0,0,34,136911670087938495248828394944451313664⟩])))
 (.cut 2 48
 (.pay (.excess 40
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,28,370855335920689756722265638147071148032⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,4,26,370855798613268851797119691286319726592⟩,⟨3,3,30,136911190915436159895983974583407476736⟩,⟨1,1,32,136911216269028448853987812672144408576⟩,⟨0,0,36,136911676425785297322655325462886088704⟩])))
 (.cut 3 15
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,370855342258779552850095063655592755914⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,136911138941551196967503143330813837312⟩,⟨4,4,28,136911644734186627212179696424031617024⟩,⟨3,3,30,136911677693432270373361353514851237888⟩,⟨0,0,32,136911659946745782693871195334376423424⟩])))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,370855810021851037066743987240656962136⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,136911208662334209520120225649490132992⟩,⟨4,4,28,136911199788825947103659771081206530048⟩,⟨1,1,30,136911221339274216718141066105181962240⟩,⟨0,0,36,136911661214306922015997139346712952832⟩])))))))

private theorem prooflrrllrrrlllrr : Covers startlrrllrrrlllrr :=
  Surge.covers (g := triallrrllrrrlllrr) Level1.valid (by decide +kernel)

private theorem prooflrrllrrrlllr : Covers startlrrllrrrlllr :=
  Surge.join 2 43 prooflrrllrrrlllrl prooflrrllrrrlllrr (by decide +kernel)

private theorem prooflrrllrrrlll : Covers startlrrllrrrlll :=
  Surge.join 0 33 prooflrrllrrrllll prooflrrllrrrlllr (by decide +kernel)

private def startlrrllrrrllr : Start := ⟨33,42,43,47,43,58,17,24⟩

private def startlrrllrrrllrl : Start := ⟨33,37,43,47,43,58,17,24⟩

private def startlrrllrrrllrll : Start := ⟨33,37,43,45,43,58,17,24⟩

private def triallrrllrrrllrll : Guide :=
  (.cut 2 50
 (.cut 0 33
 (.pay (.excess 42
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,73523983852133696311306837033449⟩,⟨2,3,24,353674854754303646691503930082227⟩,⟨1,2,30,353674854754303646691503903867828⟩,⟨0,0,34,353674641983366312045796800857013⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨3,3,26,353674854754303646691503930082227⟩,⟨2,2,32,353674854754303646691503903867828⟩])))
 (.cut 3 20
 (.cut 0 36
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,545090277936502790355367024919027⟩])
 (.pop 35
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,174936297834072363398772549484544⟩,⟨3,4,26,174936251895059544582536510308352⟩,⟨0,0,28,174936461039476521879883420270592⟩])
 (.excess 38
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,493116760487945809860941569852009⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨2,2,26,681996620132612700141380894195712⟩,⟨1,1,34,716223272172743282692065614364672⟩,⟨0,0,36,737773397658617441712982562177024⟩])))))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,655376100181191112748794934985654⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,3,26,702279029736534154197405639114752⟩,⟨2,2,32,716223328992291392140111989702656⟩,⟨0,0,34,737773351719469731080706874933248⟩]))))
 (.cut 1 43
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,394239702975762095056775970554472⟩])
 (.pop 35
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,1087644599434560046813552138257008⟩,⟨0,0,36,792282384348386676799864455561842⟩])
 (.excess 40
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,796085337358658961864993764541040⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨4,4,26,627487389239250288552696299389413⟩,⟨2,2,30,787211786783119391864136115683944⟩,⟨1,1,34,798620485025033655903342630535792⟩])))))
 (.cut 2 48
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,798620262582454568353662326801008⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,627487377149970186897816948834304⟩,⟨3,3,28,787211772276054520427265686241280⟩,⟨2,2,32,1205536470351371375842682764001280⟩,⟨1,1,34,796085336149471429053425675927552⟩,⟨0,0,36,1112998288437983683596168230600704⟩])))
 (.pay (.excess 42
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,627487383194460934686178702000627⟩,⟨2,4,24,787211772276054520427265686241896⟩,⟨1,1,28,798620262582454568353662326801008⟩,⟨0,0,36,796085645634481250483156796048313⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨3,3,26,787211772276054520427265686241896⟩,⟨2,2,32,796085326477595633084017461429019⟩])))))))
 (.cut 0 33
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,60847612041030125169238311174928⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,353674900693751116953459658588944⟩,⟨1,1,34,353675468889305999218365756867211⟩,⟨0,0,36,130568963249137625144284225209274⟩])))
 (.cut 3 17
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,731435428755179948880898715288119⟩])
 (.pop 36
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,704814344234763035488406695051264⟩,⟨0,0,30,737773397658700452061313608187904⟩])
 (.excess 42
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,731434992332175081276577780072448⟩,⟨0,0,30,737773351719325615892631019061248⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,731434992332175081276578013904896⟩,⟨0,0,30,737773351719325615892631627235328⟩])))))
 (.cut 3 21
 (.cut 0 34
 (.pay (.excess 42
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,130568691240091494420838817465275⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,130569070842896851597155722331067⟩,⟨0,0,34,930456219984104246765258589340604⟩])))
 (.cut 1 44
 (.cut 2 54
 (.cut 3 20
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,641432086231911162982797968146999⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,702279057541575515228599129997312⟩,⟨2,3,28,716223214144086038645062865256448⟩,⟨0,0,30,737773397658490620347475162038272⟩])))
 (.pay (.excess 42
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,627487409791207124461531596587507⟩,⟨2,4,24,1213142388460021220094556875260520⟩,⟨1,1,28,798620640976464386121237047280240⟩,⟨0,0,36,1072433471648382101686053140169657⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨3,3,24,1213142388460021220094556875260520⟩,⟨2,2,32,796085519905955049897990672089883⟩]))))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1072433350756119499479912008385307⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,1213141968962761813818233252217448⟩,⟨3,3,26,799888292785618435137362397757947⟩,⟨2,2,32,1002712567743247523140817235477275⟩]))))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1072433350756119499479912008385307⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,1213141968962761813818233252217448⟩,⟨3,3,26,799888292785618435137362397757947⟩,⟨2,2,32,1002712567743247523140817235477275⟩])))))
 (.cut 2 56
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,798620262583074840053871577924379⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,787211772275848147477941055390312⟩,⟨3,4,26,799887895048795503535720996274792⟩,⟨2,2,30,796084961381998109481399687840368⟩])))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,798620262583109427699009783333822⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,798620244448567274064955060519419⟩,⟨2,2,32,803690864983367485890379907072795⟩]))))))))

private theorem prooflrrllrrrllrll : Covers startlrrllrrrllrll :=
  Surge.covers (g := triallrrllrrrllrll) Level1.valid (by decide +kernel)

private def startlrrllrrrllrlr : Start := ⟨33,37,46,47,43,58,17,24⟩

private def triallrrllrrrllrlr : Guide :=
  (.cut 0 33
 (.pay (.excess 42
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,353675468889305999218365756867211⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,130568963249137624554945992721035⟩,⟨1,1,34,130568963249137625144284225209274⟩,⟨0,0,36,353674900694170780853927227163583⟩])))
 (.cut 3 17
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,731435428755179948880898715288119⟩])
 (.pop 35
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,930456531887591743758368674677656⟩])
 (.excess 42
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,731435069703938280839385794478080⟩,⟨0,0,30,737773397658575936538816068714496⟩])
 (.pop 36
 (.excess 44
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,704814407099145463407955027165184⟩,⟨0,0,30,737773397658575936538816068714496⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,704814410725922922251842790359040⟩,⟨1,1,30,737773397658575936538816715685888⟩,⟨0,0,36,1177648398931861281628434946064384⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,731434992332857610807305267314688⟩,⟨4,4,28,716223185129436328458617580683264⟩,⟨1,1,30,737773351719325615892631627235328⟩,⟨0,0,36,1177648478720896200903684102553600⟩]))))))
 (.cut 3 18
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,641432236138975661374632787706651⟩])
 (.pop 36
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,704814358741872871244388466950144⟩,⟨1,2,28,737773397658700452061314615869440⟩,⟨0,1,32,1220748692216190836285314446655488⟩,⟨0,0,36,1177648398932096477615374743896064⟩])
 (.excess 44
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,655375956318481317186775587749888⟩,⟨0,0,28,737773351719325615892631019061248⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,655375956319163846431630037090304⟩,⟨1,1,28,737773351719325615892632029888512⟩,⟨0,0,36,1177648478720896200903684089970688⟩])))))
 (.cut 2 46
 (.pay (.excess 42
 (.choose ⟨0,3,4,28,28⟩ [⟨4,5,24,789746653979183550289394959122917⟩,⟨2,3,26,787211772276054520427265686241896⟩,⟨1,1,30,787211772276055673348770706227824⟩,⟨0,0,36,796085533204380026237981322904517⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,787211772275986498058493877027432⟩,⟨3,3,28,1225818879955023046266630015288262⟩,⟨2,2,32,1228354466462001757159723828773832⟩])))
 (.cut 2 50
 (.pay (.excess 42
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,627487383194460934686178702000627⟩,⟨2,4,24,787211772276054520427265686241896⟩,⟨1,1,28,798620262582454568353662326801008⟩,⟨0,0,36,796085645634481250483156796048313⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,787211772275848147477941055389696⟩,⟨3,3,28,1205536470351371375842682764001280⟩,⟨1,1,32,1112998288437983683596168230600704⟩,⟨0,0,36,1229622150912534552949391175450624⟩])))
 (.cut 0 35
 (.pay (.excess 42
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1012853794306073611271590969869085⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,1087644581300672752594114094039656⟩,⟨3,4,26,792282009581382596264820291404400⟩,⟨2,2,30,1081306918255331577525668433363734⟩])))
 (.cut 2 53
 (.pay (.excess 42
 (.choose ⟨0,2,3,27,27⟩ [⟨3,5,22,627487637069043309847445742027368⟩,⟨1,1,26,798620638558612746891978585670256⟩,⟨0,0,36,1232157342101004292779044510893003⟩])
 (.excess 44
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,787211629622762842047005560143872⟩,⟨1,2,28,796085336149733142319633168072704⟩,⟨0,0,32,803691544400409061691031715577856⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,787211612698553072178538616979456⟩,⟨3,3,28,796085337358658961934262997090304⟩,⟨1,1,32,803691544400409061691032369889280⟩,⟨0,0,36,1091448207682626563152829867884544⟩]))))
 (.cut 3 20
 (.pay (.excess 44
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,655376033690381714408632056021609⟩,⟨2,3,24,737773322705216625505918338990647⟩,⟨1,2,30,737773608011710054658459127776205⟩,⟨0,0,34,737773629772374807721784272487374⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,737773322705216625505917525295104⟩,⟨0,0,28,1177648453333564669460912835395584⟩])))
 (.pay (.excess 44
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,798620638558395997649112083202672⟩,⟨2,3,24,796085337358658961864993764541040⟩,⟨1,2,30,803691439223862755073158827475897⟩,⟨1,1,34,1232157342101005445845684652606411⟩,⟨0,0,36,1232157363861612553210911943295951⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,796085337358658961934262997090304⟩,⟨1,2,28,803691544400409061691032369889280⟩,⟨0,0,32,1091448207682570069999104132382720⟩])))))))))))

private theorem prooflrrllrrrllrlr : Covers startlrrllrrrllrlr :=
  Surge.covers (g := triallrrllrrrllrlr) Level1.valid (by decide +kernel)

private theorem prooflrrllrrrllrl : Covers startlrrllrrrllrl :=
  Surge.join 1 45 prooflrrllrrrllrll prooflrrllrrrllrlr (by decide +kernel)

private def startlrrllrrrllrr : Start := ⟨38,42,43,47,43,58,17,24⟩

private def triallrrllrrrllrr : Guide :=
  (.cut 2 43
 (.pay (.excess 40
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,370854994922480031338495723498129850877⟩,⟨0,0,36,370855398035802490433047837458616550000⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,370854963231123146993768463512953159896⟩,⟨3,3,28,370855849318984585165112047502875427324⟩,⟨2,2,32,370855398035370903915445399449749160445⟩])))
 (.cut 2 44
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,26⟩ [⟨0,1,32,370855398036041857745331542831301395398⟩,⟨0,0,36,370855398036196600250242191176407974512⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,370855849318957988474262742965114896869⟩,⟨4,4,28,370855851854285785621570850496281838076⟩,⟨3,3,30,370855398035370903915445399449749160445⟩,⟨2,2,32,370855836643306697069254362483322258374⟩])))
 (.cut 1 45
 (.cut 3 18
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,370855720018877236531499213737509782104⟩])
 (.pop 39
 (.excess 42
 (.choose ⟨2,1,0,25,25⟩ [⟨1,2,24,655375984124312429469515489738752⟩,⟨0,0,32,737773397658506761248539657895936⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,3,26,655375984124312429469516029755392⟩,⟨0,0,32,737773397658506761248540332130304⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨3,3,26,77095865187099976544339930996363231232⟩,⟨0,0,32,77095961528953002437469748392690188288⟩]))))
 (.cut 2 48
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,26⟩ [⟨0,0,32,63803742418342325846333020004185801328⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,370854994922453434647646134186675273728⟩,⟨3,3,28,370855398035370903915445399449543639040⟩,⟨2,2,32,370855816360500565748750331370134306816⟩,⟨1,1,34,136911279651605608216777959043449749504⟩,⟨0,0,36,136911596564259292051587688379682127872⟩])))
 (.cut 2 52
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,63803742418342325916661231785203466864⟩])
 (.pop 39
 (.excess 42
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,384098488503007012061240035901440⟩,⟨1,2,28,799888316963975724331579140472832⟩,⟨0,0,32,796085588814567664764217118949376⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,3,26,787211379375175827893996977389568⟩,⟨1,1,32,796085588814567664764217773260800⟩,⟨0,0,36,803691568578307488057146625490944⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨3,3,26,136911270777240217071392795763312427008⟩,⟨1,1,32,136911279651210289629408463088670212096⟩,⟨0,0,36,136911287257487449500168060540671754240⟩]))))
 (.cut 2 56
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,63803742418342326069999791898059866953⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,136911270777225710284375072067193668083⟩,⟨3,4,26,136911283453731712566669456469835907688⟩,⟨2,2,30,136911279651211498469911817107216007792⟩])))
 (.pay (.excess 42
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,370854994922480031338495438724618256883⟩,⟨1,2,24,370855409444657892548217290673108288112⟩,⟨0,0,34,370855442403577125422202650760161788557⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,136911282186081112338440054973132701696⟩,⟨1,2,28,136911486278482986938709595430450102272⟩,⟨0,0,32,136911501490070165340854628166192332800⟩])))))))
 (.cut 3 20
 (.pay (.excess 42
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,77095879131242072267846273575389495795⟩,⟨2,4,24,77095865187085469757322951669654225512⟩,⟨1,1,28,77095865187339344403108701132070847447⟩,⟨0,0,36,77095961528922779291979307896532894680⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,136911199788792097503528957687218831360⟩,⟨1,2,26,136911221339243993410088768225499152384⟩,⟨0,0,32,136911661214299668519878448305984765952⟩])))
 (.cut 2 54
 (.pay (.excess 42
 (.choose ⟨0,2,3,27,27⟩ [⟨3,5,22,370854994922480031338495438724915003891⟩,⟨1,1,26,370855409444657892557440662709963063920⟩,⟨0,0,36,370855442403577125259640573475061498509⟩])
 (.pop 39
 (.excess 44
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,799887885377458121908963770368000⟩,⟨1,2,28,796085588814567664764217118949376⟩,⟨0,0,32,803691568578307488057145939722240⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,799887885377866256121595248508928⟩,⟨3,3,28,796085365163291036127089685168128⟩,⟨1,1,32,803691568578307488057146625490944⟩,⟨0,0,36,1091448357588811382361882868318208⟩]))
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,370855398035384201776642881795362127872⟩,⟨3,3,28,370855406908939612778531073261417005056⟩,⟨1,1,32,370855414515632643131238103150012399616⟩,⟨0,0,36,370855702272351535936441837889578336256⟩]))))
 (.pay (.excess 44
 (.choose ⟨0,1,2,26,26⟩ [⟨2,3,22,136911279651211498469911817107216007792⟩,⟨1,2,30,136911315145431931628570530865720853133⟩,⟨0,0,34,136911501490070165340854821680590095324⟩])
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,77096340556901967937467336113525883870⟩]))))))))

private theorem prooflrrllrrrllrr : Covers startlrrllrrrllrr :=
  Surge.covers (g := triallrrllrrrllrr) Level1.valid (by decide +kernel)

private theorem prooflrrllrrrllr : Covers startlrrllrrrllr :=
  Surge.join 0 37 prooflrrllrrrllrl prooflrrllrrrllrr (by decide +kernel)

private theorem prooflrrllrrrll : Covers startlrrllrrrll :=
  Surge.join 3 16 prooflrrllrrrlll prooflrrllrrrllr (by decide +kernel)

private def startlrrllrrrlr : Start := ⟨33,42,43,47,59,73,9,24⟩

private def startlrrllrrrlrl : Start := ⟨33,42,43,47,59,73,9,9⟩

private def triallrrllrrrlrl : Guide :=
  (.pay (.excess 40
 (.choose ⟨0,4,3,33,33⟩ [⟨3,4,26,77095955190310726723544537673715680224⟩,⟨2,3,28,77095955191125542725964799936490898402⟩,⟨0,0,30,77095955190803969316873832807435076328⟩])
 (.choose ⟨0,1,5,25,10⟩ [⟨4,4,26,77095955191130378429243256254166467552⟩])))

private theorem prooflrrllrrrlrl : Covers startlrrllrrrlrl :=
  Surge.covers (g := triallrrllrrrlrl) Level1.valid (by decide +kernel)

private def startlrrllrrrlrr : Start := ⟨33,42,43,47,59,73,10,24⟩

private def startlrrllrrrlrrl : Start := ⟨33,42,43,47,59,73,10,17⟩

private def triallrrllrrrlrrl : Guide :=
  (.cut 0 34
 (.pay (.excess 38
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,82397376057551569473095629537280⟩])
 (.excess 40
 (.choose ⟨2,1,0,25,25⟩ [⟨1,5,18,82397376057551569473095629537280⟩,⟨0,4,20,130568098866610515636323784589312⟩,⟨0,0,24,82397376057865164425813901180928⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,130568098866610515636324021567488⟩,⟨2,4,24,130568098866497529328872612429824⟩,⟨1,3,26,130568098866748866806215639826432⟩,⟨0,2,28,130568098867048626319348342980608⟩,⟨0,0,32,930456427919785637050390564306944⟩]))))
 (.cut 3 10
 (.pay (.excess 40
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,77095955190743522248823655399970308096⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,136911448248775178409565619548846030848⟩,⟨3,4,26,63804216519700660859600794932305985536⟩,⟨0,0,28,77096499013072254368213349599941754880⟩])))
 (.cut 0 38
 (.cut 1 45
 (.cut 3 12
 (.pay (.excess 40
 (.choose ⟨0,3,1,31,31⟩ [⟨0,0,30,882285700275478816373487398028271⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,731435006840011257146154826072064⟩,⟨2,3,28,1279060338146914619041955210854400⟩,⟨0,0,30,737773397658694687453791630917632⟩])))
 (.cut 2 71
 (.pay (.excess 40
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,30,882285700274956542668017415226120⟩,⟨0,0,32,882285700275070681896973493076784⟩])
 (.pop 36
 (.pop 35
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,930456449680041102534277870912301⟩])
 (.excess 42
 (.choose ⟨2,1,0,25,25⟩ [⟨1,3,22,731435006839932858537716924547072⟩,⟨0,0,28,737773397658700452061313608187904⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,731435073330811432168155920728064⟩,⟨2,3,26,704814410726060119910891532582912⟩,⟨0,0,30,737773397658216225029379519938560⟩])))
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,731435136194347615417449809182720⟩,⟨2,3,28,737773389196228938056180057505792⟩,⟨0,0,30,737773397658625512163514950615040⟩]))))
 (.pay (.excess 42
 (.choose ⟨0,1,4,26,26⟩ [⟨2,5,20,731435278847797243889909235712735⟩,⟨1,4,22,882285700274956542668017415226354⟩,⟨1,1,26,882285700275627542983698600166192⟩,⟨0,0,36,1029333335524939440761513144484851⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,22,737773558445350233775058968379392⟩])))))
 (.cut 0 36
 (.pay (.excess 40
 (.choose ⟨0,3,1,31,31⟩ [⟨0,0,30,737773531849052530464999203668784⟩])
 (.pop 35
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,930456531887624025560497633887021⟩])
 (.excess 44
 (.choose ⟨2,1,0,25,25⟩ [⟨2,4,22,704814410726060119910890766073856⟩,⟨0,0,26,737773397658700452061313608187904⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,704814410726060119910891532582912⟩,⟨1,2,28,737773558445715709892020126351360⟩,⟨0,0,32,1177648398932143747397063624622080⟩])))))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,882285810287743389284302190543861⟩])
 (.excess 44
 (.choose ⟨2,1,0,25,25⟩ [⟨3,5,22,731435136194347615417449570107392⟩,⟨0,0,24,737773397658753486450525523148800⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨2,3,24,737773351719312933756080951918592⟩,⟨0,0,30,1177648453333572739911446145531904⟩]))))))
 (.cut 1 45
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,63804052992345271792003457473015972854⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,77095955190311935617081503549885513728⟩,⟨0,0,28,77095961528922779695501909275595243520⟩])))
 (.pay (.excess 42
 (.choose ⟨1,1,0,25,25⟩ [⟨2,5,20,77095955190311935617081503549885513728⟩,⟨0,0,22,77095961528922779338096242847472680960⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,3,22,77095961528922779438400413747518636032⟩,⟨0,0,28,77096401403985708040850020354282749952⟩])))))))

private theorem prooflrrllrrrlrrl : Covers startlrrllrrrlrrl :=
  Surge.covers (g := triallrrllrrrlrrl) Level1.valid (by decide +kernel)

private def startlrrllrrrlrrr : Start := ⟨33,42,43,47,59,73,18,24⟩

private def triallrrllrrrlrrr : Guide :=
  (.cut 0 37
 (.cut 1 45
 (.cut 0 33
 (.pay (.excess 42
 (.choose ⟨0,4,3,33,33⟩ [⟨1,2,26,60847612041030125815751148307215⟩,⟨0,0,32,311842999081670666680072771994385⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,311842430886219547312098382971663⟩,⟨0,0,34,73524686238226277789640406598647⟩])))
 (.cut 3 20
 (.pay (.excess 40
 (.choose ⟨0,5,3,35,35⟩ [⟨2,3,28,737773022891749405761549975421698⟩,⟨0,0,30,737773877602303873458308648010506⟩])
 (.pop 35
 (.choose ⟨0,2,1,29,28⟩ [⟨0,0,32,930456531887534097750208509117198⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,882285759512766731438345691332608⟩,⟨2,4,24,737773531849383418936821074100224⟩,⟨1,3,26,737773397658617441712982728900608⟩,⟨0,0,28,737773558445350233775059821920256⟩]))))
 (.cut 2 63
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1006514964647316508533492282295078⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,799887895048795503466451763724795⟩,⟨3,4,26,798620254119976136824997671863289⟩,⟨2,3,28,1002712009219819773694840793989915⟩,⟨2,2,32,1011585563421451967150455921836990⟩])))
 (.cut 2 67
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1006514964647281920743218542019383⟩])
 (.choose ⟨0,5,4,30,30⟩ [⟨4,4,28,1006515526797176993148342653420147⟩,⟨2,2,30,1017923820049370573146962611143462⟩,⟨1,1,34,1029333293212606082870291376112425⟩,⟨0,0,36,1137083820301163825892286856692687⟩])))
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,27⟩ [⟨0,2,28,1049615085055041720394106451002167⟩,⟨0,0,32,1052151001598812997098139911455549⟩])
 (.pop 35
 (.pop 34
 (.choose ⟨0,1,0,28,27⟩ [⟨0,2,28,130569091394537787503011730293537⟩,⟨0,0,32,311843281969679502589574651052833⟩])
 (.excess 42
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,1049614983505324753930597386158887⟩,⟨0,0,34,1029333522908441481099404028937023⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨3,4,24,1006514863097564954279709477176123⟩,⟨2,2,28,831579843098261473704173747831607⟩,⟨1,1,34,1029333522908441481099404028937023⟩])))
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,1006515518334698561688947614810766⟩,⟨3,4,26,1006515553393547330513194288415527⟩,⟨2,2,28,831579770562817212985708192465719⟩]))))))))
 (.cut 3 20
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,27⟩ [⟨0,0,28,737773397658268106497086894113546⟩])
 (.excess 44
 (.choose ⟨1,1,0,25,25⟩ [⟨2,5,20,737773397658242742223985286578176⟩,⟨1,4,22,737773397658268106497087113265152⟩,⟨0,0,24,737773397658625512163515016675328⟩])
 (.pop 35
 (.choose ⟨0,1,1,28,25⟩ [⟨0,0,28,930456426711091554616405689107214⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨2,4,22,737773397658617441712982728900608⟩,⟨0,0,26,1177648453333805630055376482205696⟩])))))
 (.cut 2 67
 (.pay (.excess 42
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,30,1006515536468645807971760750986022⟩,⟨0,1,32,1029333269033444054535127904027433⟩,⟨0,0,36,1029333269033444054535127904027648⟩])
 (.pop 35
 (.choose ⟨0,3,5,25,25⟩ [⟨4,5,24,1002712011637088034379984672916245⟩,⟨2,3,26,1012853794306065540822158470546205⟩,⟨1,1,32,1232157558498094203101214279730177⟩])
 (.excess 44
 (.choose ⟨0,4,3,29,29⟩ [⟨2,2,30,831579774189492061815685707203366⟩,⟨0,0,34,1137083670394264195350377389884367⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,1002712385195140931290081299268379⟩,⟨3,3,26,1011586155795087437417687223894821⟩,⟨2,2,32,1232157363861612552833779454968617⟩])))))
 (.pay (.excess 42
 (.choose ⟨0,4,3,33,33⟩ [⟨2,3,26,1029332674241940804360774809027578⟩,⟨0,0,30,1029333269033444054535127904027650⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,1017924391870699872585231079834406⟩,⟨3,4,26,1029333269033444054535127904027433⟩,⟨2,3,28,1137083570052843553662347676484608⟩,⟨2,2,32,1137083570052843553662347676484610⟩]))))))
 (.cut 3 20
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,63804016230832080438497900416936706893⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,136911221339106175538069996920650072064⟩,⟨1,3,24,77095961528922778844646325959518060544⟩,⟨0,0,28,77096401403978454485932332580296720384⟩])))
 (.cut 2 62
 (.pay (.excess 42
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,326990918542894926328837358632973632141⟩,⟨0,0,36,326990918543081100908516776039698924363⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,370855406908925105583379437100852052803⟩,⟨3,3,26,370855613536404529455712863792035529545⟩,⟨2,2,32,370855628748215358971924670775532978829⟩])))
 (.cut 2 67
 (.pay (.excess 42
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,326990918542903388817645111569562993483⟩,⟨0,0,36,326990918542903388817644966434301805571⟩])
 (.excess 44
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,136911315145884070248276676128217760583⟩,⟨0,0,34,77096530704539150500203266527118492675⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,370855613536404529455712863792035529539⟩,⟨3,3,26,136911495152040815693085424810549314375⟩,⟨2,2,32,136911715723250091112891574907568128843⟩]))))
 (.cut 2 72
 (.pay (.excess 42
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,326990918542903388817644966434028127039⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨4,5,24,136911501489666383667463810089217950534⟩,⟨3,4,26,136911315145658001138455484546459632439⟩,⟨2,3,28,136911715723206569114690975585425949515⟩,⟨2,2,32,77096531971964890525984201862002246660⟩,⟨1,1,34,77096531972197004503558363178994762761⟩])))
 (.pay (.excess 44
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,77096531972197004503558363178997908493⟩])
 (.choose ⟨0,5,4,30,30⟩ [⟨2,2,28,77096531971964890525984201861728568127⟩,⟨1,1,34,77096531972197004503558363178997908493⟩,⟨0,0,36,77096362107020200698277406508292506638⟩]))))))))

private theorem prooflrrllrrrlrrr : Covers startlrrllrrrlrrr :=
  Surge.covers (g := triallrrllrrrlrrr) Level1.valid (by decide +kernel)

private theorem prooflrrllrrrlrr : Covers startlrrllrrrlrr :=
  Surge.join 3 17 prooflrrllrrrlrrl prooflrrllrrrlrrr (by decide +kernel)

private theorem prooflrrllrrrlr : Covers startlrrllrrrlr :=
  Surge.join 3 9 prooflrrllrrrlrl prooflrrllrrrlrr (by decide +kernel)

private theorem prooflrrllrrrl : Covers startlrrllrrrl :=
  Surge.join 2 58 prooflrrllrrrll prooflrrllrrrlr (by decide +kernel)

private def startlrrllrrrr : Start := ⟨33,42,48,51,43,73,9,24⟩

private def startlrrllrrrrl : Start := ⟨33,42,48,51,48,73,10,17⟩

private def triallrrllrrrrl : Guide :=
  (.cut 2 50
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,370855342259443252759586910820035986448⟩])
 (.pop 33
 (.choose ⟨0,1,1,26,25⟩ [⟨0,0,36,60847612040522840260265992258578⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,63804265957862508004980786241797619712⟩,⟨4,4,28,63804267225991842679074747677623189504⟩,⟨3,3,30,63804269761467128837481429579174248448⟩,⟨2,2,32,63804272296770747505290937183405867008⟩,⟨0,0,34,63804274832074365926375276886632693760⟩]))))
 (.cut 3 10
 (.pay (.excess 40
 (.choose ⟨0,4,3,33,33⟩ [⟨2,3,26,77095955191125542725964803235025781787⟩,⟨0,0,30,63803675232954810587834951864620680220⟩])
 (.excess 46
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,136911448248868266653447959077386715136⟩,⟨3,4,26,77096496477548611620897373079052746752⟩,⟨2,3,28,77096499013310412816935192797238001664⟩,⟨0,0,30,77096499013310412819241035806446452736⟩])
 (.pop 35
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,704814405890233479164741948538880⟩,⟨0,0,28,174936668975116407355887159607296⟩])
 (.choose ⟨0,1,5,25,9⟩ [⟨5,5,26,63803908480659207599000090791805715156⟩])))))
 (.cut 2 56
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,370855342259443252759586910820035986448⟩])
 (.excess 44
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,77095879131706299599263866503447969792⟩,⟨0,0,28,77095961528922779695501909274845511680⟩])
 (.pop 36
 (.pop 35
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,681996673325325705388290633367552⟩,⟨0,0,28,930456426710859817671055827271680⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,1348780915641863458212168425537536⟩,⟨3,3,28,704814482052546279615019945558016⟩,⟨0,0,32,1220748692216458314074383254028288⟩]))
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,63804292578525112863514743435155210240⟩,⟨4,4,28,63804136657639102334734517226530930688⟩,⟨3,3,30,63804274831554527211739280367180316672⟩,⟨2,2,32,63804293846728192353870439802311016448⟩,⟨0,0,34,63804121446140176262209019330030469120⟩])))))
 (.cut 3 13
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,27⟩ [⟨0,0,28,63803675232954810587834951864372167722⟩])
 (.excess 46
 (.choose ⟨0,1,3,25,21⟩ [⟨3,3,24,77096159282550606061806663436321424277⟩])
 (.pop 34
 (.choose ⟨0,1,1,27,24⟩ [⟨0,0,32,930456426711013155995874114929707⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,63804297649265331628851470542473003008⟩,⟨2,3,28,63804300185100877631927559696643260416⟩,⟨0,0,30,63804121446140176262209019330030469120⟩])))))
 (.cut 3 15
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,27⟩ [⟨0,0,28,63803675232954810587834951864640603183⟩])
 (.excess 46
 (.choose ⟨1,1,0,25,25⟩ [⟨1,3,22,77095961528922779695501909275630895104⟩,⟨0,0,28,77096401403978454658870558271117197312⟩])
 (.pop 36
 (.pop 35
 (.choose ⟨0,1,5,25,14⟩ [⟨3,3,24,930456426711013156002470904726254⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,704814642839817486019748681482240⟩,⟨0,0,28,1177648398932143747397063624622080⟩]))
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,63804120178323952873874087781754470400⟩,⟨3,4,26,63804303987679119310252648833698758656⟩,⟨0,0,28,63804121446140176262209019330030469120⟩])))))
 (.cut 2 63
 (.pay (.excess 42
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,77095986882095571479414537581598082098⟩])
 (.excess 48
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,136911221339404781195497825360113827840⟩,⟨1,2,28,136911661214299668939541875983732703232⟩,⟨0,0,32,136911661214310549271918407646576640000⟩])
 (.pop 36
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,704814482052560114673074699239424⟩,⟨0,0,28,1177648464214362826280436573929472⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,63803681571317823415941460237436846080⟩,⟨2,2,28,63804121446129295723459538343894712320⟩,⟨0,0,34,63804121446140176061600677529568411648⟩])))))
 (.pay (.excess 44
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,77095961528922779695501909274845511680⟩])
 (.pop 34
 (.choose ⟨0,1,1,27,25⟩ [⟨0,0,32,930456426711091554658187445535787⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,22,63804121446140176262209019330030469120⟩]))))))))))

private theorem prooflrrllrrrrl : Covers startlrrllrrrrl :=
  Surge.covers (g := triallrrllrrrrl) Level1.valid (by decide +kernel)

private def startlrrllrrrrr : Start := ⟨33,42,48,51,48,73,18,24⟩

private def startlrrllrrrrrl : Start := ⟨33,42,48,51,48,49,18,24⟩

private def triallrrllrrrrrl : Guide :=
  (.pay (.excess 42
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,370855406909632327830031342503929578437⟩,⟨0,0,36,370855406909877739778331209701846418487⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,370855816360099202946181506556541009920⟩,⟨3,3,28,370855839178733626523458576757923250176⟩,⟨2,2,32,370855986225956631194695991367046266880⟩,⟨1,1,34,370855840446142441594682717787068039168⟩,⟨0,0,36,136911860235707450676327052582573834240⟩])))

private theorem prooflrrllrrrrrl : Covers startlrrllrrrrrl :=
  Surge.covers (g := triallrrllrrrrrl) Level1.valid (by decide +kernel)

private def startlrrllrrrrrr : Start := ⟨33,42,48,51,50,73,18,24⟩

private def startlrrllrrrrrrl : Start := ⟨33,37,48,51,50,73,18,24⟩

private def startlrrllrrrrrrll : Start := ⟨33,37,48,51,50,61,18,24⟩

private def triallrrllrrrrrrll : Guide :=
  (.cut 0 33
 (.pay (.excess 46
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,130568395054002406190507463017407⟩,⟨0,0,36,130568977756247460441769671394367⟩])
 (.choose ⟨0,3,4,25,25⟩ [⟨4,4,24,353674641983366312045796824974261⟩,⟨3,3,30,353675468889305999807703989355450⟩,⟨2,2,32,130568395054002406190507463017407⟩,⟨1,1,34,130568395053913631330310247416895⟩])))
 (.cut 3 18
 (.pay (.excess 42
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,737773725277708248090263068607437⟩,⟨0,0,36,737773725277708248090263337042994⟩])
 (.pop 36
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,704814482052766487622400332529664⟩,⟨2,3,28,1220748692216190836285314446655488⟩,⟨0,0,30,1177648398932064195813245752180736⟩])
 (.excess 48
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,737773351719469731080706874933248⟩,⟨2,3,28,1220748691007018291607237038178304⟩,⟨0,0,30,1177648464213905116443107655680000⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,737773345674840632932795221540864⟩,⟨2,2,28,1220748691007018291607237632720896⟩,⟨0,0,34,1177648464213905116443108797579264⟩])))))
 (.cut 1 49
 (.cut 3 20
 (.pay (.excess 42
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,737773725277708248090263337042994⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,737773397658640500143074709602304⟩,⟨1,2,28,1177648453333758360273687601479680⟩,⟨0,0,32,1177648464214090736805350484213760⟩])))
 (.cut 0 35
 (.pay (.excess 44
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1012853800350713085638278309217346⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,1081306346433418899806068622230128⟩,⟨3,3,26,1081306918255800816578043420082966⟩,⟨2,2,32,1012853800350713085638278309217346⟩])))
 (.cut 2 58
 (.pay (.excess 44
 (.choose ⟨0,1,2,26,26⟩ [⟨2,3,22,796085337358658961864993764541040⟩,⟨1,2,30,1232157342101004292779044510893003⟩,⟨0,0,34,1232157363861612552833779454968783⟩])
 (.excess 46
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,1232157363861670198909009797317583⟩,⟨0,0,36,1091448231861086462668820114834499⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,1112997987415716312308438798435099⟩,⟨3,3,28,803691439223862755073158827475897⟩,⟨2,2,32,1091448147236335582421371134673988⟩]))))
 (.pay (.excess 46
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,1137083653469302721122701430228037⟩,⟨0,0,36,1137083654678228540737330907972678⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,803691240960028338273974175662080⟩,⟨2,3,26,1091448147236335582421371134672896⟩,⟨0,0,30,1118068895674805099714880230916096⟩]))))))
 (.cut 2 53
 (.pay (.excess 44
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,1232157354190000775888926324819000⟩,⟨0,0,36,1232157354190000776396900631839695⟩])
 (.excess 48
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,796085326477652126237743196930664⟩,⟨3,3,28,1112998290855835322398816068436933⟩,⟨2,2,32,1229622150912535706363477278852152⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨5,5,26,1228354181155479505069622769483776⟩,⟨4,4,28,1375401965103362427114103693639680⟩,⟨3,3,30,1229622150912535706221639146405888⟩,⟨2,2,32,1376669620539009164015589111365632⟩,⟨1,1,34,1389346382833561757567427360587776⟩,⟨0,0,36,1390614034642993660681556651409408⟩]))))
 (.cut 3 20
 (.pay (.excess 44
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,737773620101161941617525137605706⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨3,5,22,1393148757976635100716869609324544⟩,⟨0,0,24,1177648464214058455003220366327808⟩])))
 (.cut 0 35
 (.pay (.excess 46
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1137083672812106610801879087580236⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,1012853588788098592660290983166578⟩,⟨3,4,26,1012853800350713085638278296634439⟩,⟨3,3,30,1012853800350713085638278309217346⟩,⟨2,2,32,1012853913989740129455202173453388⟩])))
 (.cut 2 55
 (.pay (.excess 46
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,796085337358691243667122756256548⟩,⟨2,4,24,803691439223862755142427868136389⟩,⟨1,2,28,1232157363861669045987505190470712⟩,⟨0,0,34,1091448207682626563529962356212803⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨4,5,24,1375401859926826497446179862740992⟩,⟨3,4,26,1229622062661212587535255147118592⟩,⟨2,3,28,1376669620539272030118639472476160⟩,⟨1,2,30,1389346382833828082434991542239232⟩,⟨0,1,32,1390614034642983284388015189786624⟩,⟨0,0,36,1396952292479827709517564846538752⟩])))
 (.cut 2 60
 (.pay (.excess 46
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1137083654678228540737330604934213⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,1229622040900547834045320337032121⟩,⟨3,4,26,1091448147236335582421371134673976⟩,⟨3,3,30,1091448147236335582798503623001156⟩,⟨2,2,32,1118068870287420533882897730372675⟩])))
 (.pay (.excess 46
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1137083654678228540737330907972678⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,1091448125475670829282179687645184⟩,⟨1,2,26,1118068895674805099714880230916096⟩,⟨0,0,32,1398219945497849932278699378343936⟩])))))))))))

private theorem prooflrrllrrrrrrll : Covers startlrrllrrrrrrll :=
  Surge.covers (g := triallrrllrrrrrrll) Level1.valid (by decide +kernel)

private def startlrrllrrrrrrlr : Start := ⟨33,37,48,51,62,73,18,24⟩

private def triallrrllrrrrrrlr : Guide :=
  (.cut 3 20
 (.pay (.excess 44
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,737773397658625512163514163134464⟩])
 (.pop 35
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,930456426710859817671055827271680⟩,⟨0,0,20,930456426710859817846977687715840⟩])
 (.pop 36
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,22,1177648398932143747397063624622080⟩])
 (.excess 46
 (.choose ⟨2,1,0,25,25⟩ [⟨2,5,20,737773351719312933756080343744512⟩,⟨0,0,22,1177648453333572739911445083324416⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,22,1177648464214138006587038238769152⟩]))))))
 (.cut 0 34
 (.pay (.excess 48
 (.choose ⟨0,4,3,33,33⟩ [⟨2,3,26,1132013065575579190241886924178209⟩,⟨1,2,30,130569096230981241439942765184082⟩,⟨0,0,32,311843388356155822709320324219987⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨3,3,26,1132013065575579190241886924178209⟩,⟨1,1,32,311843388356155822709320324219987⟩,⟨0,0,36,311843391982691168968526759199830⟩])))
 (.cut 1 49
 (.cut 2 71
 (.pay (.excess 44
 (.choose ⟨0,1,0,28,27⟩ [⟨0,2,28,1137083670394261889507368191919055⟩,⟨0,1,32,1137083670394261889507368191919193⟩,⟨0,0,36,1412163854270565128476040311604237⟩])
 (.excess 46
 (.choose ⟨0,1,3,25,23⟩ [⟨3,4,22,1017924390662341290350868576600870⟩,⟨2,2,28,1137083670394261889507368134247375⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,1232157731375025974969270138831653⟩,⟨3,4,26,1232157731375025975114405564646185⟩,⟨2,2,30,1137083670394261889507368191919108⟩]))))
 (.pay (.excess 46
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,30,1137083670394261889507368191919196⟩,⟨0,0,32,1138351589376022073356541687235598⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,1232157731375025975114405564646185⟩,⟨2,2,26,1137083670394261889507368191919196⟩]))))
 (.cut 2 66
 (.pay (.excess 44
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1137083638962190579527009649558532⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,1091448514749373152291495279068107⟩,⟨3,3,26,1137083559173053050237850520388559⟩,⟨2,2,32,1417234453044700587238139583530054⟩])))
 (.pay (.excess 46
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,30,1137083670394261889507368191919196⟩,⟨0,0,32,1138351589376022073356541687235598⟩])
 (.excess 48
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,1232157731375025975114405564646185⟩,⟨2,2,26,1137083670394261889507368191919193⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,1137083670394261889507368191919108⟩,⟨2,2,32,1138351320994490118908864902464607⟩]))))))))

private theorem prooflrrllrrrrrrlr : Covers startlrrllrrrrrrlr :=
  Surge.covers (g := triallrrllrrrrrrlr) Level1.valid (by decide +kernel)

private theorem prooflrrllrrrrrrl : Covers startlrrllrrrrrrl :=
  Surge.join 2 61 prooflrrllrrrrrrll prooflrrllrrrrrrlr (by decide +kernel)

private def startlrrllrrrrrrr : Start := ⟨38,42,48,51,50,73,18,24⟩

private def triallrrllrrrrrrr : Guide :=
  (.cut 2 61
 (.cut 3 20
 (.pay (.excess 44
 (.choose ⟨1,1,0,25,25⟩ [⟨2,5,20,77095939978724757706081457287994540032⟩,⟨0,0,22,77095961528922779438400413748192870400⟩])
 (.excess 48
 (.choose ⟨2,1,0,25,25⟩ [⟨3,4,24,136911221339243993410088693458708463616⟩,⟨0,0,28,136911661214310549271918407645449420800⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,63803681570935802866166584166000361472⟩,⟨2,2,28,63804121446129295510169059991628021760⟩,⟨0,0,34,63804121446140176061600677529613500416⟩]))))
 (.cut 2 53
 (.pay (.excess 44
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,136911287257118726616747215110639977527⟩,⟨0,0,36,136911287257118726607524036588182963297⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,370855839178605479674073912029269196800⟩,⟨4,4,28,370855986226075106148684485646841020416⟩,⟨3,3,30,370855840446259706679762668686403436544⟩,⟨2,2,32,370855987493852643658302288097781481472⟩,⟨1,1,34,370856000170405794414190312067949395968⟩,⟨0,0,36,370856001438057603574003636649736536064⟩])))
 (.cut 1 49
 (.pay (.excess 44
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,136911715723427803203763432892220310492⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,136911287257338751106693560448046858240⟩,⟨1,2,28,136911575014203924098632742602808492032⟩,⟨0,0,32,136911601635034569797126043869167747072⟩])))
 (.cut 2 60
 (.pay (.excess 46
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,77096340556901968150757814465792574430⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,370855840445865596862567803695705097145⟩,⟨3,4,26,370855702271950172055891397471608243255⟩,⟨3,3,30,1062054260080106425956647890294930408545⟩,⟨2,2,32,1062054286701167976432500081502916183006⟩])))
 (.pay (.excess 48
 (.choose ⟨0,1,2,26,26⟩ [⟨2,4,22,136911575013804978415597982825412822113⟩,⟨1,1,28,136911600367223182659707590090563781598⟩,⟨0,0,36,136911601635034569797126043869167748197⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,3,24,1062054286701167976432499887987832651776⟩,⟨0,0,30,1187001998455903177683776758780109258752⟩])))))))
 (.cut 3 20
 (.pay (.excess 46
 (.choose ⟨1,1,0,25,25⟩ [⟨1,5,18,136911221339243993125317643672133566464⟩,⟨0,0,20,77096401403978454485932332580296720384⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,22,63804121446140176262209019330030469120⟩])))
 (.cut 2 62
 (.pay (.excess 46
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,77096340556901968379036272377948275678⟩,⟨0,0,36,77096340556901968379036272377989170279⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,370855702271950172055891252336073376397⟩,⟨3,4,26,1062054260080106425956647696780532647009⟩,⟨2,2,30,1062054286701175229987417769277964420062⟩])))
 (.cut 2 68
 (.pay (.excess 44
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,77096531972305807827324207570293359625⟩])
 (.excess 48
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,136911501490070165340854628166192332800⟩,⟨1,3,24,136911600367223182434887703178008068096⟩,⟨0,2,28,77096640990259845086483623913675816960⟩,⟨0,0,32,77096621975498423811403706456313167872⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,1062054285433118430683797658864162177677⟩,⟨3,3,26,1187001717037306722028895280799303074780⟩,⟨2,2,32,1187002017470664599181370526627671311463⟩]))))
 (.pay (.excess 46
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,77096362107020200698277406508292506638⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,1187001717037126592086384387070699241472⟩,⟨2,4,24,1187002017470384128171011731765185216512⟩,⟨1,3,26,1187001738587533757676514138853767905280⟩,⟨0,2,28,1187001998455903177907443530675007782912⟩,⟨0,1,32,77096658737371875280515370582801383424⟩,⟨0,0,36,77096661272675493588613402834557206528⟩])))))))

private theorem prooflrrllrrrrrrr : Covers startlrrllrrrrrrr :=
  Surge.covers (g := triallrrllrrrrrrr) Level1.valid (by decide +kernel)

private theorem prooflrrllrrrrrr : Covers startlrrllrrrrrr :=
  Surge.join 0 37 prooflrrllrrrrrrl prooflrrllrrrrrrr (by decide +kernel)

private theorem prooflrrllrrrrr : Covers startlrrllrrrrr :=
  Surge.join 2 49 prooflrrllrrrrrl prooflrrllrrrrrr (by decide +kernel)

private theorem prooflrrllrrrr : Covers startlrrllrrrr :=
  Surge.join 3 17 prooflrrllrrrrl prooflrrllrrrrr (by decide +kernel)

private theorem prooflrrllrrr : Covers startlrrllrrr :=
  Surge.join 1 47 prooflrrllrrrl prooflrrllrrrr (by decide +kernel)

private theorem prooflrrllrr : Covers startlrrllrr :=
  Surge.join 0 32 prooflrrllrrl prooflrrllrrr (by decide +kernel)

private theorem prooflrrllr : Covers startlrrllr :=
  Surge.join 0 22 prooflrrllrl prooflrrllrr (by decide +kernel)

private theorem prooflrrll : Covers startlrrll :=
  Surge.join 1 42 prooflrrlll prooflrrllr (by decide +kernel)

private def startlrrlr : Start := ⟨22,42,34,51,34,73,25,42⟩

private def startlrrlrl : Start := ⟨25,42,34,42,34,73,25,42⟩

private def startlrrlrll : Start := ⟨25,33,34,42,34,73,25,42⟩

private def startlrrlrlll : Start := ⟨25,33,34,42,34,35,25,33⟩

private def triallrrlrlll : Guide :=
  (.pay (.excess 32
 (.choose ⟨0,3,4,28,28⟩ [⟨4,5,24,54509027793673683318110885511208⟩,⟨3,4,26,54509027793673683325807466906735⟩,⟨1,1,28,10141447796147315207960189206727⟩,⟨0,0,36,10141562644101331333418966843666⟩])
 (.pop 32
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,51983859819057051182563371⟩,⟨2,2,32,9671413474679157510111431⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,34,344801212301030128011922948228208⟩]))))

private theorem prooflrrlrlll : Covers startlrrlrlll :=
  Surge.covers (g := triallrrlrlll) Level1.valid (by decide +kernel)

private def startlrrlrllr : Start := ⟨25,33,34,42,36,73,25,33⟩

private def startlrrlrllrl : Start := ⟨25,33,34,42,36,54,25,33⟩

private def triallrrlrllrl : Guide :=
  (.cut 1 38
 (.cut 0 29
 (.cut 2 45
 (.cut 1 35
 (.pay (.excess 30
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,7696626483295⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,7696626483295⟩,⟨1,1,34,7696626483420⟩,⟨0,0,36,231996998549779⟩])))
 (.cut 1 37
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,7696626483474⟩])
 (.choose ⟨0,3,4,25,25⟩ [⟨4,5,24,7696588734507⟩,⟨3,3,28,7696626483415⟩,⟨2,2,32,7696626483474⟩,⟨1,1,34,231997062512915⟩])))
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,231997062512915⟩])
 (.choose ⟨0,3,4,25,25⟩ [⟨4,4,24,228698630389975⟩,⟨2,2,30,231997062512915⟩,⟨1,1,34,231997062512940⟩])))))
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,5,3,35,35⟩ [⟨1,2,28,7696626483295⟩,⟨0,0,32,47279045083237⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,7696626483295⟩,⟨0,0,34,47279045083361⟩])))
 (.cut 2 52
 (.pay (.excess 34
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,30,7696626483301⟩,⟨0,0,32,47279045083361⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,7696626483295⟩,⟨3,4,26,7696626483474⟩,⟨3,3,30,231997062513094⟩,⟨2,2,32,247390222156001⟩,⟨1,1,34,247390443405611⟩])))
 (.pay (.excess 36
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,247390222156075⟩,⟨0,0,32,47279327150772⟩])
 (.choose ⟨0,5,4,30,30⟩ [⟨2,2,28,247390222156001⟩,⟨0,0,34,47279327150712⟩]))))))
 (.cut 1 37
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,10141562643918016814186478174386⟩])
 (.pop 32
 (.pop 30
 (.excess 34
 (.choose ⟨0,3,5,25,25⟩ [⟨1,1,24,7696648503584⟩])
 (.choose ⟨0,1,5,25,21⟩ [⟨2,2,20,7696648503584⟩]))
 (.choose ⟨0,3,5,25,25⟩ [⟨3,4,24,9671413474453757657874531⟩,⟨2,3,28,9671456132589010537152802⟩,⟨1,1,32,70118038802461134946304292⟩]))
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,73524092655329486851638504194226⟩,⟨1,1,34,73524072103590553440325929533921⟩,⟨0,0,36,353674854754099579382878236049904⟩]))))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,353674854754239082884935706477137⟩,⟨0,0,36,130568349114070708221515942330879⟩]))))
 (.cut 2 41
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,353674854754099579382878158455084⟩])
 (.pop 27
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,47279211806919⟩,⟨3,3,28,222101457862942⟩,⟨2,2,32,222101457862956⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨5,5,26,344801292089950908244033560117447⟩,⟨3,3,28,353674863216693302992734030659857⟩,⟨1,1,32,353674854754222941983871219008625⟩]))))
 (.cut 1 39
 (.pay (.excess 34
 (.choose ⟨0,5,3,35,35⟩ [⟨2,3,28,10141562643988345025967495839971⟩,⟨0,0,30,130568136342986952544723582059559⟩])
 (.pop 27
 (.excess 36
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,26,114349318340712⟩,⟨2,2,28,114349254377573⟩,⟨0,0,34,114349536444701⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,7696626483421⟩,⟨3,4,26,114349318340819⟩,⟨2,2,30,114349315195943⟩,⟨1,1,34,114349536444701⟩]))
 (.choose ⟨0,4,3,29,29⟩ [⟨2,2,30,353674641983155327208143538094306⟩,⟨0,0,34,353674854754239082884935714865663⟩]))))
 (.cut 2 43
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,353674854754099579382878158455083⟩])
 (.pop 27
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,221001946235166⟩,⟨3,3,28,222101457862956⟩,⟨2,2,32,114349536445554⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨5,5,26,353674875305950346217521169826065⟩,⟨2,2,28,353674854754222941983871219008625⟩,⟨1,1,34,353674854754327857895766023472084⟩]))))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,353674854754099579382878155309355⟩,⟨0,0,32,353674891021874167821753617744564⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨3,4,24,353674854754099579382878158455238⟩,⟨2,2,30,353674854754099579382878376558891⟩,⟨1,1,34,353674854754239082884935805043320⟩])))
 (.pay (.excess 38
 (.choose ⟨0,5,3,35,35⟩ [⟨1,2,28,353674854754099579382878376558891⟩,⟨0,0,32,130568349114070708221516040897144⟩])
 (.pop 28
 (.excess 40
 (.choose ⟨0,2,3,25,25⟩ [⟨3,3,24,114349315195943⟩,⟨1,1,32,114349478773368⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,114349318341062⟩,⟨3,3,26,114349536444715⟩,⟨2,2,32,114349478773368⟩]))
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,353674854754099579382878289527010⟩,⟨2,2,26,353674854754239082884935706477002⟩,⟨1,1,34,130568349114159483373084236317191⟩])))))))))

private theorem prooflrrlrllrl : Covers startlrrlrllrl :=
  Surge.covers (g := triallrrlrllrl) Level1.valid (by decide +kernel)

private def startlrrlrllrr : Start := ⟨25,33,34,42,55,73,25,33⟩

private def triallrrlrllrr : Guide :=
  (.cut 1 35
 (.pay (.pop 25
 (.excess 30
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,47279045084275⟩])
 (.choose ⟨0,4,3,33,33⟩ [⟨2,3,26,47279045083627⟩,⟨1,2,30,113249742750008⟩,⟨0,0,32,332052556677442⟩]))
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,130568136342916624332942564393186⟩,⟨0,0,32,382830846364572378541992268792133⟩])))
 (.cut 1 37
 (.pay (.excess 34
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,130568136342916624332942846460667⟩,⟨0,0,32,311842412751791532058176889291444⟩])
 (.choose ⟨0,3,2,31,31⟩ [⟨5,5,26,73523859332856132979429366300899⟩,⟨1,2,28,130568136342916624332942846460667⟩,⟨0,0,32,391704409028869776740748937396916⟩])))
 (.cut 1 39
 (.pay (.excess 36
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,391704409028869776740748937396916⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,22,130568136342916624332942564393187⟩,⟨1,1,28,391704409028869776740748937396916⟩])))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,60847602369301902950110328783540⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,130568136343126456046781292610299⟩,⟨2,2,26,130568385381854520032428136858292⟩,⟨1,1,34,1446389621376419291632491663720712⟩])))
 (.pay (.excess 38
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,130568387800027824361471796577035⟩,⟨0,0,32,1446389621376126449570321524588808⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,130568385381845296660391282082484⟩,⟨2,2,26,130568387800027824361471796577035⟩,⟨1,1,34,1446389632256751668373060587619172⟩])))))))

private theorem prooflrrlrllrr : Covers startlrrlrllrr :=
  Surge.covers (g := triallrrlrllrr) Level1.valid (by decide +kernel)

private theorem prooflrrlrllr : Covers startlrrlrllr :=
  Surge.join 2 54 prooflrrlrllrl prooflrrlrllrr (by decide +kernel)

private theorem prooflrrlrll : Covers startlrrlrll :=
  Surge.join 2 35 prooflrrlrlll prooflrrlrllr (by decide +kernel)

private def startlrrlrlr : Start := ⟨34,42,34,42,34,73,25,42⟩

private def startlrrlrlrl : Start := ⟨34,42,34,42,34,35,25,42⟩

private def triallrrlrlrl : Guide :=
  (.pay (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,370854878298628436905558765408543048159⟩,⟨0,0,36,370854973372393230877274027602865029723⟩]))

private theorem prooflrrlrlrl : Covers startlrrlrlrl :=
  Surge.covers (g := triallrrlrlrl) Level1.valid (by decide +kernel)

private def startlrrlrlrr : Start := ⟨34,42,34,42,36,73,25,42⟩

private def startlrrlrlrrl : Start := ⟨34,42,34,42,36,54,25,42⟩

private def startlrrlrlrrll : Start := ⟨34,42,34,42,36,54,25,33⟩

private def triallrrlrlrrll : Guide :=
  (.cut 2 37
 (.pay (.excess 32
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,34,10634102849771637349657276330848289247⟩])
 (.pop 37
 (.excess 34
 (.choose ⟨0,4,5,25,25⟩ [⟨4,4,26,254797822629733928801868966789325⟩,⟨1,1,30,278883398014206684145508693311967⟩])
 (.pop 34
 (.choose ⟨0,2,3,25,24⟩ [⟨3,3,24,344801207465323390960416316194969⟩,⟨2,2,32,362548326748850978999784049738207⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,254797822629733928801869166018560⟩,⟨4,4,28,612275291894094620126194051317760⟩,⟨3,3,30,613543131086930565120580499013632⟩,⟨1,1,32,362548417418373919327464721481728⟩,⟨0,0,36,352407229541454218504570800177152⟩])))
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,361550283595476350933277974480655745024⟩,⟨4,4,28,361550627128996946895709529112632623104⟩,⟨3,3,30,361550293736889086871376935479689609216⟩,⟨1,1,32,370854973372393230877273851680873512960⟩,⟨0,0,36,370854963232232941955709859294509793280⟩]))))
 (.cut 1 38
 (.cut 0 38
 (.cut 1 36
 (.cut 2 46
 (.cut 1 35
 (.pay (.choose ⟨0,3,4,28,28⟩ [⟨3,4,24,263671376831292335383443837812941⟩,⟨2,3,28,278883244480361268220039378501837⟩,⟨1,1,30,267474531731624246344592701522399⟩,⟨0,0,36,285221657059922742345330680922597⟩]))
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,285221657059922742345330680922597⟩])
 (.choose ⟨0,3,4,25,25⟩ [⟨3,3,24,278883244480361268220039378501837⟩,⟨1,1,32,285221657059922742345330680922597⟩]))))
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,128033087808786568573018371522756⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨3,4,24,267474543820812114323083881349325⟩,⟨2,2,28,285221507153121109835544389484772⟩,⟨1,1,34,129300484533974713372842814079403⟩]))))
 (.cut 2 41
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,362548343673844735836629576450533⟩])
 (.excess 36
 (.choose ⟨0,4,5,25,25⟩ [⟨2,2,26,362548337629073827988508014281183⟩,⟨1,1,34,362548343674895047327326414045669⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,613543002940793685969887692849357⟩,⟨3,3,26,362548337629269824644291178267103⟩,⟨2,2,32,352407138872018900624655950807525⟩]))))
 (.cut 2 53
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,129300484533974713372842814079403⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,362548197393604965759209360589005⟩,⟨3,3,26,285221507153121109835544389484772⟩,⟨2,2,32,631290270922229368964925772267947⟩,⟨1,1,34,649037726287134810058120044216819⟩])))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,659178678423464345743326950982139⟩])))))
 (.cut 1 35
 (.pay (.choose ⟨0,3,4,28,28⟩ [⟨3,4,24,77095503906359754887738412397407240378⟩,⟨1,1,28,77095351788499289713486563461037031640⟩,⟨0,0,36,136910612866825319487534428392184087038⟩]))
 (.cut 1 37
 (.pay (.excess 34
 (.choose ⟨0,3,4,28,28⟩ [⟨4,5,24,77095503906584615285030318168878350511⟩,⟨1,1,26,77095351788499289713486563461037031640⟩,⟨0,0,36,326990216264068289312778838012273361406⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨3,4,24,370854878298545020914477849341267542202⟩,⟨2,2,28,370854896045640125925673709374190649560⟩,⟨1,1,34,370854740124970513118604471001524732414⟩])))
 (.pay (.excess 36
 (.choose ⟨0,3,4,28,28⟩ [⟨2,3,24,370854896045640125925673709374190649560⟩,⟨1,2,30,370854896045930268122381279749759566334⟩,⟨0,0,34,370855259861716606692659390314071458569⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,370855259861716606692659390314071458569⟩,⟨0,0,36,136911142744776214887424254014155391483⟩]))))))
 (.cut 2 41
 (.pay (.excess 38
 (.choose ⟨0,4,3,29,29⟩ [⟨2,2,30,370854963231188428998404296674560181162⟩,⟨0,0,34,370854994922487284627088543709059351037⟩])
 (.pop 34
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,353674881350707418778889249358333⟩,⟨0,0,36,353675268206981224675271223805046⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,370854963231189637923070603870511038464⟩,⟨1,1,30,370855849320003709363569675601579081728⟩,⟨0,0,36,370855398036041857477853753762512896000⟩]))))
 (.cut 1 39
 (.pay (.excess 34
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,326990216263839802389365587686081954307⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,370855242114379717537876591221153989123⟩,⟨1,1,34,370855259862027300725145756399019492105⟩,⟨0,0,36,136911142744524758373437870535826473467⟩])))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,370855259862027300684793503737752584969⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,370854994923051852984848590926782661385⟩,⟨1,1,34,136911142744921286042271468905130099195⟩,⟨0,0,36,136911282186108918329808632463053816432⟩])))
 (.cut 2 52
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,370855270002669952004507913145167118843⟩])
 (.excess 40
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,34,136911282186108918329808632463053816432⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨5,5,26,370855242114367627933803137028202692804⟩,⟨3,3,28,370854994922484866775449314450709938675⟩,⟨2,2,32,370855410711886577337971479279222915579⟩,⟨1,1,34,370855409444254111960878675072394461808⟩]))))
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,136911282186108918329808632463053816432⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,34,370855613536680164588701859428655170489⟩])))))))))

private theorem prooflrrlrlrrll : Covers startlrrlrlrrll :=
  Surge.covers (g := triallrrlrlrrll) Level1.valid (by decide +kernel)

private def startlrrlrlrrlr : Start := ⟨34,42,34,42,36,54,34,42⟩

private def triallrrlrlrrlr : Guide :=
  (.cut 1 37
 (.pay (.excess 32
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,136910612866584744269766553106446811332⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨3,4,24,370854878298393905027922816775119438303⟩,⟨2,2,28,370854896045498682625114293054418714820⟩,⟨1,1,34,136910612866596833527963807705506775555⟩])))
 (.cut 2 52
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,370855270003066479713693764175710388731⟩])
 (.excess 40
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,34,370855409444254111960878675072394461808⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨5,5,26,370855242114301136695518383080277541120⟩,⟨3,3,28,370854994922484867075208905648490152435⟩,⟨2,2,32,370855410712283105047157330309766185467⟩,⟨1,1,34,370855409444254111960878675072394461808⟩]))))
 (.pay (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,370855613536680164588701859428655170489⟩]))))

private theorem prooflrrlrlrrlr : Covers startlrrlrlrrlr :=
  Surge.covers (g := triallrrlrlrrlr) Level1.valid (by decide +kernel)

private theorem prooflrrlrlrrl : Covers startlrrlrlrrl :=
  Surge.join 3 33 prooflrrlrlrrll prooflrrlrlrrlr (by decide +kernel)

private def startlrrlrlrrr : Start := ⟨34,42,34,42,55,73,25,42⟩

private def triallrrlrlrrr : Guide :=
  (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,136910612866584743923890101724392718532⟩,⟨0,0,32,345599608494612362681308214413990298297⟩])
 (.choose ⟨0,3,4,28,28⟩ [⟨4,5,24,136910768787283370081327196459351670980⟩,⟨1,2,26,136910612866584743923890101724392718532⟩,⟨0,0,34,345599927941574718224425297641773990735⟩])))
 (.cut 1 37
 (.pay (.excess 34
 (.choose ⟨0,5,3,35,35⟩ [⟨2,3,28,345599608493611372375909698049567359172⟩,⟨0,0,30,345599927941574718224425297641773990735⟩])
 (.choose ⟨0,2,5,25,25⟩ [⟨2,3,22,136910612866584744269766553106446811332⟩,⟨1,1,30,680565382879373518196184676832420823887⟩])))
 (.cut 1 39
 (.pay (.excess 34
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,680565382879373518196184676832420823887⟩])
 (.pop 37
 (.excess 36
 (.choose ⟨0,3,4,28,28⟩ [⟨4,5,24,382830791963129551468733210296576⟩,⟨1,1,26,649037726287141727513480433500891⟩,⟨0,0,36,300434142470053216514678968025855⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,382830791963129551468733210296576⟩,⟨2,2,26,649037726287141727513480433500891⟩,⟨1,1,34,300434142470053216514678968025855⟩]))
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,413390555727052730791533117491657048837⟩,⟨1,1,34,77095524189553951688028272666404193023⟩,⟨0,0,36,77095524189105440208951245242588201735⟩]))))
 (.cut 2 63
 (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,77095524189003890440103616391912883000⟩,⟨0,0,36,77095524189105440208951245242588201787⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨3,4,24,370855270003232102550980968372645135113⟩,⟨2,3,28,370855409444254111037388549881379947513⟩,⟨2,2,32,77096230270388217563880250055598277432⟩,⟨1,1,34,77096230270489768256218004096753337278⟩])))
 (.cut 1 41
 (.pay (.choose ⟨0,5,3,35,35⟩ [⟨1,2,28,77095524189105440208951245242588201787⟩,⟨0,1,32,77096273370610175588283776775925793591⟩,⟨0,0,36,77096273370610175588283776775522091833⟩]))
 (.pay (.excess 40
 (.choose ⟨0,5,3,35,35⟩ [⟨1,2,28,77095524189105440208951245242588201787⟩,⟨0,0,32,77096273370610175588283776775522091833⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,77096273370610175092527529794182579003⟩,⟨1,1,34,77096273370610175588283776775522091833⟩,⟨0,0,36,77096531971996322422050113519889679167⟩]))))))))

private theorem prooflrrlrlrrr : Covers startlrrlrlrrr :=
  Surge.covers (g := triallrrlrlrrr) Level1.valid (by decide +kernel)

private theorem prooflrrlrlrr : Covers startlrrlrlrr :=
  Surge.join 2 54 prooflrrlrlrrl prooflrrlrlrrr (by decide +kernel)

private theorem prooflrrlrlr : Covers startlrrlrlr :=
  Surge.join 2 35 prooflrrlrlrl prooflrrlrlrr (by decide +kernel)

private theorem prooflrrlrl : Covers startlrrlrl :=
  Surge.join 0 33 prooflrrlrll prooflrrlrlr (by decide +kernel)

private def startlrrlrr : Start := ⟨25,42,43,51,34,73,25,42⟩

private def startlrrlrrl : Start := ⟨25,42,43,51,43,43,25,42⟩

private def triallrrlrrl : Guide :=
  (.pay (.excess 38
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,370854994922489703537110437675875172861⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨4,4,26,370855849318751263276290351198160028586⟩,⟨3,3,30,370854994922489703539416282884315546109⟩,⟨2,2,32,370855398035380576114060113627494482429⟩,⟨1,1,34,370855410712283106065187726963830162374⟩])))

private theorem prooflrrlrrl : Covers startlrrlrrl :=
  Surge.covers (g := triallrrlrrl) Level1.valid (by decide +kernel)

private def startlrrlrrr : Start := ⟨25,42,43,51,44,73,25,42⟩

private def startlrrlrrrl : Start := ⟨25,33,43,51,44,73,25,42⟩

private def startlrrlrrrll : Start := ⟨25,33,43,51,44,45,25,33⟩

private def triallrrlrrrll : Guide :=
  (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,353674854754327858036503612490578⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,353674854754212565690329629458732⟩,⟨3,3,28,353674854754222941983871309185875⟩,⟨2,2,32,353674854754327857895766124135250⟩])))

private theorem prooflrrlrrrll : Covers startlrrlrrrll :=
  Surge.covers (g := triallrrlrrrll) Level1.valid (by decide +kernel)

private def startlrrlrrrlr : Start := ⟨25,33,43,51,46,73,25,33⟩

private def startlrrlrrrlrl : Start := ⟨25,33,43,47,46,73,25,33⟩

private def triallrrlrrrlrl : Guide :=
  (.cut 2 59
 (.cut 1 43
 (.pay (.excess 38
 (.choose ⟨0,2,3,29,29⟩ [⟨3,5,22,73524092655399815100802656108771⟩,⟨1,3,24,353674854754099579382878376558877⟩,⟨0,0,30,130568387799696935889649631494923⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨3,3,24,353674854754099579382878376558877⟩,⟨2,2,32,130568387799696935889649631494923⟩,⟨1,1,34,130568349114159483244440987894908⟩])))
 (.cut 0 29
 (.cut 2 52
 (.cut 1 45
 (.pay (.excess 40
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,30,247390653121144⟩,⟨0,0,32,242992407380599⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,231997062512940⟩,⟨3,4,26,231997280617299⟩,⟨2,2,30,247390653121362⟩])))
 (.pay (.excess 42
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,30,247390653121362⟩,⟨0,0,32,692693130805876⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,231997490332499⟩,⟨3,3,26,231997490332268⟩,⟨2,2,32,247390653121140⟩]))))
 (.pay (.excess 42
 (.choose ⟨0,2,3,29,29⟩ [⟨2,4,22,562950490292856⟩,⟨1,3,26,242992407380599⟩,⟨1,2,30,692692663141500⟩,⟨0,1,32,111051007853335⟩,⟨0,0,36,111050922918681⟩])
 (.pop 28
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,47279269479032⟩,⟨3,3,26,259485281026679⟩,⟨2,2,32,247390940431127⟩])
 (.choose ⟨0,4,3,29,29⟩ [⟨2,2,30,692693009171581⟩,⟨1,1,34,112151129752452⟩,⟨0,0,36,260585133442174⟩])))))
 (.pay (.excess 42
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,130568349114401596757110430892869⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨3,4,24,353674854754327858036503810671532⟩,⟨2,2,30,353674854754706016158073608995467⟩,⟨1,1,34,130568136343140291169708117328832⟩])))))
 (.cut 2 66
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,130568136343215231211543239591039⟩,⟨0,0,32,130568309219849549619482660438884⟩])
 (.pop 27
 (.excess 44
 (.choose ⟨0,1,1,26,26⟩ [⟨5,5,26,114349478773499⟩,⟨2,2,28,111051211277439⟩,⟨1,1,34,247390940431451⟩,⟨0,0,36,562950290015077⟩])
 (.pop 25
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,283674269451019⟩,⟨3,4,26,283674536837438⟩,⟨3,3,30,283674536838271⟩,⟨2,2,32,283674824147737⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,114349447316235⟩,⟨3,3,26,114350009352821⟩,⟨2,2,32,247390841864985⟩,⟨1,1,34,562951122584363⟩])))
 (.choose ⟨0,3,5,25,25⟩ [⟨3,4,24,353674854754327857907860651377292⟩,⟨2,3,28,130568349114401596757109830058821⟩,⟨2,2,32,130568136343140291169708250497864⟩,⟨1,1,34,130568136343140291169707710481226⟩]))))
 (.cut 1 45
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,1446389632256434614959293704701015⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,130568387799696935889649631494923⟩,⟨2,2,26,73524032209579226552131016196964⟩,⟨1,1,34,73524032209262173165851834844158⟩])))
 (.pay (.excess 44
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,1132012110523441518802903069885446⟩,⟨0,0,32,311842345052169300926507990910080⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨4,5,24,73524110789426612822297908609803⟩,⟨2,2,26,1132012110523441518523627028350081⟩,⟨1,1,34,311842345052169300926507990910080⟩]))))))

private theorem prooflrrlrrrlrl : Covers startlrrlrrrlrl :=
  Surge.covers (g := triallrrlrrrlrl) Level1.valid (by decide +kernel)

private def startlrrlrrrlrr : Start := ⟨25,33,48,51,46,73,25,33⟩

private def triallrrlrrrlrr : Guide :=
  (.cut 2 49
 (.pay (.excess 44
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,353674641983308665968367445738626⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨3,3,26,353674854754553830650307510535299⟩,⟨2,2,32,792281749662276038886226754798722⟩])))
 (.cut 0 29
 (.cut 2 61
 (.cut 0 27
 (.cut 1 49
 (.cut 2 60
 (.pay (.excess 42
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,247390940431127⟩,⟨0,0,32,247390940431129⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,259485281026679⟩,⟨3,4,26,247390921556596⟩,⟨3,3,30,247390940431216⟩,⟨2,2,32,332052845036323⟩])))
 (.pay (.excess 46
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,260584592376669⟩,⟨0,0,32,260585126101874⟩])
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,30,260584592376669⟩,⟨0,0,32,260585168044914⟩]))))
 (.cut 2 50
 (.pay (.excess 44
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,30,231997777642350⟩,⟨0,0,32,332052829307760⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,102255118254936⟩,⟨3,3,28,332052829308036⟩,⟨2,2,32,260585085207613⟩])))
 (.cut 2 54
 (.pay (.excess 44
 (.choose ⟨0,5,3,35,35⟩ [⟨2,3,28,259485281026926⟩,⟨0,0,30,332052829307760⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,231997490332504⟩,⟨3,3,28,332052829307758⟩,⟨2,2,32,260584589230964⟩])))
 (.pay (.excess 44
 (.choose ⟨0,2,3,29,29⟩ [⟨2,4,22,259485281026679⟩,⟨1,3,26,247390940431127⟩,⟨0,0,30,332052760101667⟩])
 (.excess 48
 (.choose ⟨0,5,4,30,30⟩ [⟨4,4,28,259485281026928⟩,⟨2,2,30,332052845036323⟩,⟨1,1,34,260584592376689⟩,⟨0,0,36,260585168044914⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,247390653121140⟩,⟨4,4,28,247390940431216⟩,⟨3,3,30,332052845036323⟩,⟨2,2,32,260584592376669⟩])))))))
 (.cut 1 49
 (.pay (.excess 44
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,112151002874756⟩,⟨0,0,32,112151002874698⟩])
 (.choose ⟨0,4,3,29,29⟩ [⟨2,2,30,112151002874756⟩,⟨1,1,34,1068726210266079⟩,⟨0,0,36,1068726133719922⟩])))
 (.cut 2 55
 (.pay (.excess 44
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,692693142340484⟩])
 (.excess 48
 (.choose ⟨0,4,5,25,25⟩ [⟨3,3,26,247390393074501⟩,⟨2,2,32,562950770262916⟩,⟨1,1,34,692693233566681⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,231997190439564⟩,⟨3,3,28,247390933091285⟩,⟨2,2,32,562950861489285⟩]))))
 (.pay (.excess 48
 (.choose ⟨0,5,3,35,35⟩ [⟨1,2,28,260585163850713⟩,⟨0,0,32,1068726133719922⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨3,3,26,692693142340484⟩,⟨1,1,32,1068726133719922⟩]))))))
 (.cut 1 49
 (.pay (.excess 44
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,562950290015238⟩,⟨0,0,32,562950201934976⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,112150434546457⟩,⟨3,4,26,283674248479589⟩,⟨2,2,28,562950290015238⟩])))
 (.pay (.excess 44
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,562950290015238⟩,⟨0,0,32,562950201934976⟩])
 (.excess 48
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,112150434546457⟩,⟨3,4,26,283674248479589⟩,⟨2,2,28,562950290015238⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,112150434546457⟩,⟨3,4,26,112150522626917⟩,⟨2,2,30,260584592376703⟩,⟨1,1,34,260585470034818⟩]))))))
 (.cut 1 49
 (.pay (.excess 44
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,130568136343140291620507537638481⟩,⟨0,0,32,311842345052169300926508078990390⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨4,5,24,130568136343215231211543627563609⟩,⟨3,4,26,130568136343140291341231973205127⟩,⟨2,2,28,130568136343140291620507537638481⟩,⟨1,1,34,130568136343821667927365228954760⟩])))
 (.cut 2 68
 (.pay (.excess 46
 (.choose ⟨0,1,1,27,27⟩ [⟨3,4,24,130568136343215231211543627563609⟩,⟨1,2,28,130568136343140291169707770250321⟩,⟨0,0,32,130569091395219163484413075915739⟩])
 (.pop 30
 (.excess 48
 (.choose ⟨0,5,4,30,30⟩ [⟨2,2,28,112150522627153⟩,⟨1,1,34,260585334768603⟩,⟨0,0,36,260585140782217⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,111051358077765⟩,⟨3,3,26,112151002874816⟩,⟨2,2,32,260585138684891⟩]))
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,353674854754569971592053761508165⟩,⟨3,3,26,130568136343140291169708063851456⟩,⟨2,2,32,1132013065575520390666808915395547⟩,⟨1,1,34,1132013065575686411363472244737162⟩]))))
 (.pay (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,311842345053085873870116946445451⟩]))))))

private theorem prooflrrlrrrlrr : Covers startlrrlrrrlrr :=
  Surge.covers (g := triallrrlrrrlrr) Level1.valid (by decide +kernel)

private theorem prooflrrlrrrlr : Covers startlrrlrrrlr :=
  Surge.join 1 47 prooflrrlrrrlrl prooflrrlrrrlrr (by decide +kernel)

private theorem prooflrrlrrrl : Covers startlrrlrrrl :=
  Surge.join 2 45 prooflrrlrrrll prooflrrlrrrlr (by decide +kernel)

private def startlrrlrrrr : Start := ⟨34,42,43,51,44,73,25,42⟩

private def startlrrlrrrrl : Start := ⟨34,42,43,51,44,46,25,42⟩

private def triallrrlrrrrl : Guide :=
  (.pay (.excess 42
 (.choose ⟨0,3,4,28,28⟩ [⟨4,5,24,370854994922484867075208905648490152435⟩,⟨2,3,26,370855398035380575380801337407680020989⟩,⟨1,1,30,370855410711904712189108076569097667184⟩,⟨0,0,36,370855613536680164588701844035492381637⟩])
 (.pop 38
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,1475545664970769204180299304403453⟩,⟨3,3,28,1225818881164218649537526329508806⟩,⟨2,2,32,1228354581310195581168147388957640⟩])
 (.excess 44
 (.choose ⟨0,4,5,25,25⟩ [⟨3,3,26,370855398035629614099641951017404203517⟩,⟨2,2,32,830768702902603714425058604318272259213⟩,⟨1,1,34,136911486278482986912192385431448323214⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,370855398035629614074277653726797758963⟩,⟨3,3,28,370855836643289772166578754409808790470⟩,⟨2,2,32,830768725720314517894469326502829753485⟩])))))

private theorem prooflrrlrrrrl : Covers startlrrlrrrrl :=
  Surge.covers (g := triallrrlrrrrl) Level1.valid (by decide +kernel)

private def startlrrlrrrrr : Start := ⟨34,42,43,51,47,73,25,42⟩

private def startlrrlrrrrrl : Start := ⟨34,42,43,51,47,47,25,42⟩

private def triallrrlrrrrrl : Guide :=
  (.pay (.excess 42
 (.choose ⟨0,3,4,28,28⟩ [⟨3,4,24,370854994922484867075208905648490152435⟩,⟨1,1,28,370855410711904712189108076569097667184⟩,⟨0,0,36,370855613536680164588701859428655170489⟩])
 (.pop 40
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,1479348616771453892384789414019581⟩,⟨3,4,26,1225818881164218649537526329508806⟩,⟨3,3,30,1205536105256682354385695907250800⟩,⟨2,2,32,1228354581310195581168147388957840⟩])
 (.excess 44
 (.choose ⟨0,4,5,25,25⟩ [⟨5,5,26,370854994922738741513468624852488290803⟩,⟨2,2,28,830768702901677677247233528990098522736⟩,⟨1,1,34,136911486278534970957631547438571455429⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,370855398035629614074277399739611742707⟩,⟨3,3,28,830768702902461061178343808695308124784⟩,⟨2,2,32,830768725720015913192812883324191114382⟩])))))

private theorem prooflrrlrrrrrl : Covers startlrrlrrrrrl :=
  Surge.covers (g := triallrrlrrrrrl) Level1.valid (by decide +kernel)

private def startlrrlrrrrrr : Start := ⟨34,42,43,51,48,73,25,42⟩

private def startlrrlrrrrrrl : Start := ⟨34,42,43,51,48,73,25,33⟩

private def startlrrlrrrrrrll : Start := ⟨34,42,43,47,48,73,25,33⟩

private def triallrrlrrrrrrll : Guide :=
  (.cut 2 48
 (.pay (.excess 42
 (.choose ⟨0,2,3,27,27⟩ [⟨3,4,22,370854994922484866775449314450709938675⟩,⟨1,1,28,370855409444254111258749478766824653424⟩,⟨0,0,36,370855406909632326934211264155541832633⟩])
 (.excess 44
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,370855398035942725561798266878429233929⟩,⟨2,2,28,370855816360096784520387359208553579120⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨5,5,26,370855398035942725561798266878429233929⟩,⟨3,3,28,830768702901677676545104602065552802416⟩,⟨2,2,32,830768610363834261796608114694986663057⟩]))))
 (.cut 0 38
 (.cut 2 61
 (.cut 0 34
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,130568971710979643950729116254997⟩,⟨0,0,36,130568977755608742023874646901906⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,130568968084104186778950010143510⟩,⟨1,1,34,130568977755510743695983407793299⟩,⟨0,0,36,1012853795514999431494250245653650⟩])))
 (.cut 1 43
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1006515968055730647629507257697061⟩])
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,32,1006515968055730647629507257697061⟩,⟨0,0,36,1011586572874495204609887992546251⟩])))
 (.cut 1 45
 (.pay (.excess 40
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1006515968055730647629507257697061⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨3,3,24,798620819897258563549946856866416⟩,⟨2,2,32,1002713012628268500581129623962405⟩,⟨1,1,34,1011586572874495204609887992546251⟩])))
 (.cut 2 58
 (.pay (.excess 44
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,798620642185163080199458175058544⟩,⟨2,3,24,796085964790429542545119415108208⟩,⟨1,2,30,803691544400316827825528437212089⟩,⟨1,1,34,1232157777314207120470314350281675⟩,⟨0,0,36,1232157628616331307870925926433743⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,796085964790429542545119415108208⟩,⟨2,2,32,803691874437065582619293131998155⟩])))
 (.pay (.excess 44
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1232157628616331307870925926433743⟩])
 (.choose ⟨0,3,4,25,25⟩ [⟨4,4,24,803691244586713563397492574257776⟩,⟨1,1,30,1232157628616331307870925926433743⟩])))))))
 (.cut 1 45
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,1049615085055041720394106751943479⟩,⟨0,0,32,1049615085055114354448896579601209⟩])
 (.pop 35
 (.pop 34
 (.choose ⟨0,2,1,31,28⟩ [⟨0,2,28,130569091394537786863096052056865⟩,⟨0,0,32,311843281969679502058510288421665⟩])
 (.excess 42
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,1049614983504653753614916201218875⟩,⟨0,0,34,1404558100575370194643922027807551⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨3,4,24,1049614983504653753614916201218875⟩,⟨2,2,28,831579843097590473388492562891575⟩,⟨1,1,34,1404558100575370194643922027807551⟩])))
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,1006515518334729690569571966124686⟩,⟨3,4,26,1049615016145650883512269615924027⟩,⟨2,2,28,831579840679738834461599837717303⟩,⟨1,1,34,1404558100575370194837436038644543⟩]))))
 (.cut 2 72
 (.pay (.excess 44
 (.choose ⟨0,2,1,29,29⟩ [⟨1,2,30,1404557916819139063817773073302335⟩,⟨0,1,32,1306948820601071949643691296031833⟩,⟨0,0,36,1306948820601071949643691296031893⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨4,5,24,1017923820048718019430219102815035⟩,⟨2,3,26,1232157176477974467828713585115945⟩,⟨1,1,32,1306948820601071949643691296031833⟩])))
 (.pay (.choose ⟨0,5,3,35,35⟩ [⟨1,2,28,1137083640171082964418005439611993⟩,⟨0,0,32,1489490874548362670820887667672078⟩])))))
 (.cut 2 54
 (.pay (.excess 42
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,370855613536628180673542573454525465529⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨3,3,26,830768293450776797077006548234497163888⟩,⟨2,2,32,370855414515483944832303166435267445689⟩,⟨1,1,34,370855414515489989461401384716684231735⟩])))
 (.cut 2 67
 (.pay (.excess 42
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,77096055335334368833206711884383781707⟩,⟨0,0,36,77096628313410508172331228313559237784⟩])
 (.excess 44
 (.choose ⟨0,3,2,28,28⟩ [⟨2,2,32,136911501490293816663600049612376769351⟩,⟨0,0,34,326991393912103334907031506562155807896⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨4,5,24,370855613536404529396913867056627057294⟩,⟨3,3,26,136911495152072247488846859903947506505⟩,⟨2,2,32,136911715723245255234368902555212186443⟩,⟨1,1,34,136911790514860365144044858190836270232⟩]))))
 (.pay (.excess 44
 (.choose ⟨0,1,3,26,26⟩ [⟨2,5,20,136911501490325248629994318187230921543⟩,⟨2,4,24,136911315145655583113878029597005579083⟩,⟨1,3,26,326990918542903389118557624271950054552⟩,⟨1,2,30,326991491521319235760985276309664957449⟩,⟨0,0,34,326991395179761188659049715209522381977⟩])
 (.choose ⟨0,4,3,29,29⟩ [⟨2,2,30,136911790514980048362076951443428869129⟩,⟨1,1,34,326991393912110588430820313712819176601⟩,⟨0,0,36,326991576453800648073312973125657297934⟩])))))))

private theorem prooflrrlrrrrrrll : Covers startlrrlrrrrrrll :=
  Surge.covers (g := triallrrlrrrrrrll) Level1.valid (by decide +kernel)

private def startlrrlrrrrrrlr : Start := ⟨34,42,48,51,48,73,25,33⟩

private def startlrrlrrrrrrlrl : Start := ⟨34,42,48,51,48,49,25,33⟩

private def triallrrlrrrrrrlrl : Guide :=
  (.pay (.excess 44
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,370855414515540764390789137822008738871⟩])
 (.choose ⟨0,3,4,25,24⟩ [⟨3,3,26,830768610363834261796608114694986663057⟩,⟨2,2,32,1062054544034117721232228884180933542967⟩])))

private theorem prooflrrlrrrrrrlrl : Covers startlrrlrrrrrrlrl :=
  Surge.covers (g := triallrrlrrrrrrlrl) Level1.valid (by decide +kernel)

private def startlrrlrrrrrrlrr : Start := ⟨34,42,48,51,50,73,25,33⟩

private def startlrrlrrrrrrlrrl : Start := ⟨34,38,48,51,50,73,25,33⟩

private def triallrrlrrrrrrlrrl : Guide :=
  (.cut 2 51
 (.pay (.excess 44
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,803691247004395723310710116058168⟩])
 (.excess 48
 (.choose ⟨0,2,3,25,24⟩ [⟨4,5,24,1228353816060088354416330995139528⟩,⟨3,3,28,1375401965102694885562937527763909⟩,⟨2,2,32,1229621848681080802213602393064504⟩])
 (.pop 34
 (.choose ⟨0,2,1,27,27⟩ [⟨0,0,34,1012853795515087053624257877640346⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨5,5,26,1228354459208999088888048732078080⟩,⟨3,3,28,1375401962685396649167162704920576⟩,⟨2,2,32,1494561230328125921273893945868288⟩,⟨1,1,34,1389346382834167041357346803548160⟩,⟨0,0,36,1497096785403193578768350893309952⟩])))))
 (.cut 2 62
 (.cut 1 49
 (.pay (.excess 44
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1232157435188200169530258333107151⟩])
 (.excess 46
 (.choose ⟨0,2,3,25,25⟩ [⟨3,3,24,1002712012846597232538728329642942⟩,⟨1,1,32,1232157435188200169530258333107151⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,803690864984333634111240991146608⟩,⟨3,4,26,803691544400216523654628035789753⟩,⟨3,3,30,1232157339682960115803652170449705⟩,⟨2,2,32,1137083640171082964418005592703951⟩]))))
 (.cut 0 34
 (.pay (.excess 48
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1132013066784405858624711944045726⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨5,5,26,130568977755608742023874487517973⟩,⟨1,1,28,1012853795514999431494250245653663⟩])))
 (.cut 2 53
 (.pay (.excess 44
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,803691725739189770165040243016655⟩])
 (.excess 48
 (.choose ⟨0,4,5,25,25⟩ [⟨2,2,26,1229622477322676481281950446781496⟩,⟨1,1,34,1137084014938187349616531396887712⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,1375401962685396649167162977550336⟩,⟨2,3,26,1494561230328125921273893945868288⟩,⟨0,1,30,1497096785403193578768350893309952⟩,⟨0,0,36,1503435045657896561106986197843968⟩]))))
 (.cut 3 29
 (.cut 0 35
 (.pay (.excess 46
 (.choose ⟨0,1,3,26,26⟩ [⟨2,4,20,1081306918255728182562835607323250⟩,⟨1,1,26,1012853880139617724783506855298114⟩,⟨0,0,36,1137083670394244595279079276545187⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,4,24,1012853596042050115345650786763847⟩,⟨2,2,30,1012853911571689034805646826931364⟩])))
 (.cut 2 57
 (.pay (.excess 46
 (.choose ⟨0,1,2,26,26⟩ [⟨2,4,22,803691239751010284938976261309369⟩,⟨1,1,28,1232157433979274349915628583781327⟩,⟨0,0,36,1137084027027445545441765723473061⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,4,24,1229622132778817891112635177369600⟩,⟨1,2,28,1118068895674785499843693240123392⟩,⟨0,1,32,1396952292480030623702376673968128⟩,⟨0,0,36,1508505652894512756736083104890880⟩])))
 (.pay (.excess 46
 (.choose ⟨0,1,3,26,26⟩ [⟨2,4,20,803691439223770521352790087828409⟩,⟨1,1,26,1232157433979274349915628773573583⟩,⟨0,0,36,1137083844479646783461236554073183⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨4,5,24,1116800938007382947108661953037259⟩,⟨3,3,26,1137083638962157144803376033170383⟩,⟨2,2,32,1417234453044767456685406779606181⟩])))))
 (.cut 2 56
 (.pay (.excess 48
 (.choose ⟨0,1,2,26,26⟩ [⟨2,3,22,1229621848681250281674779599569976⟩,⟨1,2,30,1137084028236371364884871109412000⟩,⟨1,1,34,1137084028236371364884871109411935⟩,⟨0,0,36,1138351682463754059069192173257896⟩])
 (.choose ⟨0,2,3,25,24⟩ [⟨3,3,24,1229622327415874849067932499051576⟩,⟨2,2,32,1417234810886810063222572936332448⟩])))
 (.pay (.excess 46
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1137084028236371364884871109411935⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,1137083833599214102758673186030543⟩,⟨2,2,32,1138351678836599594286367812617311⟩]))))))))
 (.cut 1 49
 (.pay (.excess 44
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,1306948820601665704218563822224473⟩,⟨0,0,32,1308216838714749341892457109914773⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨2,3,24,1137083640171082964418005592703951⟩,⟨2,2,32,1137083640171082964418005439611993⟩,⟨1,1,34,1489490874548082510895268203856910⟩])))
 (.cut 2 66
 (.pay (.excess 46
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1137084007684634737279184559670367⟩])
 (.excess 48
 (.choose ⟨0,2,3,25,25⟩ [⟨2,2,24,1137083640171082964418005592703951⟩,⟨1,1,34,1137084007684634737279184559670367⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,1137083640171082964418005592703951⟩,⟨2,2,32,1138351658285189243466485000569951⟩]))))
 (.pay (.excess 46
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,1137084007684634737279184559670367⟩,⟨0,0,32,1489490874548362670820887514580139⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,4,22,1137083640171082964418005592703951⟩,⟨2,2,28,1138351658284862966680681262875743⟩])))))))

private theorem prooflrrlrrrrrrlrrl : Covers startlrrlrrrrrrlrrl :=
  Surge.covers (g := triallrrlrrrrrrlrrl) Level1.valid (by decide +kernel)

private def startlrrlrrrrrrlrrr : Start := ⟨39,42,48,51,50,73,25,33⟩

private def triallrrlrrrrrrlrrr : Guide :=
  (.cut 2 51
 (.pay (.excess 44
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,370855414515662865853606769269876458551⟩])
 (.excess 48
 (.choose ⟨0,2,3,25,24⟩ [⟨4,4,24,830768610363811292423937601110973351054⟩,⟨2,2,30,1062054398254298694940883773380078076983⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,3,26,1062054544034444131158560895378117361664⟩,⟨1,1,32,1062054557978562048109726583556855037952⟩,⟨0,0,36,1062054687279013941181849378332455469056⟩]))))
 (.cut 2 53
 (.pay (.excess 44
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,370855414515830906551756275694852637793⟩])
 (.excess 48
 (.choose ⟨1,1,0,25,25⟩ [⟨4,5,24,830768610363811292423937310839903617024⟩,⟨1,2,26,1062054398254298695340947535478495641600⟩,⟨0,0,32,1062054286701336017120273593453555744768⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨4,4,26,1062054544034117721187264784972240650240⟩,⟨1,1,30,1062054557978562048109726583556855037952⟩,⟨0,0,36,1062054672067206738443096261304854249472⟩]))))
 (.cut 2 63
 (.cut 1 49
 (.pay (.excess 44
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,136911790514980048362076951443437257880⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,1062053972323640198751506209817901401017⟩,⟨3,4,26,1187001832393328794828376480176684401483⟩,⟨2,2,28,1187001717037126591806224461451362305176⟩])))
 (.cut 2 60
 (.pay (.excess 46
 (.choose ⟨0,1,2,26,26⟩ [⟨2,4,22,370855414515483944832303166435267445815⟩,⟨1,1,28,370855917772778280077697150944711541912⟩,⟨0,0,36,136912004747822683403860043225682150575⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,1062054285433344499753266597785009914977⟩,⟨2,2,32,1187002017470491722288797701656103879857⟩])))
 (.pay (.excess 46
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,136912004747822683403860043225682150575⟩])
 (.pop 39
 (.excess 48
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,32,1521181976348908666736170664723631⟩,⟨0,0,36,1138351644987016757538535454540978⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,1116801196717717023576774872663192⟩,⟨2,2,32,1138351495079983387484166296700079⟩]))
 (.choose ⟨0,3,4,25,25⟩ [⟨3,3,24,1187001717037269245466837807847904904344⟩,⟨2,2,32,1187001738587362090343867228279576462511⟩,⟨1,1,34,1187001738587574861288120020939861656755⟩]))))))
 (.cut 1 49
 (.pay (.excess 46
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,326991576453950554972944132960437666996⟩])
 (.choose ⟨0,4,3,29,29⟩ [⟨1,1,30,326991576453800648073312973125657297934⟩,⟨0,0,36,326991614483468561819826177861540119730⟩])))
 (.pay (.excess 46
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,326991576453950554972944132960437666996⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,4,22,1187002121417902596863738976530198430872⟩,⟨2,2,28,1187001738587424954653660807164637217967⟩])))))))

private theorem prooflrrlrrrrrrlrrr : Covers startlrrlrrrrrrlrrr :=
  Surge.covers (g := triallrrlrrrrrrlrrr) Level1.valid (by decide +kernel)

private theorem prooflrrlrrrrrrlrr : Covers startlrrlrrrrrrlrr :=
  Surge.join 0 38 prooflrrlrrrrrrlrrl prooflrrlrrrrrrlrrr (by decide +kernel)

private theorem prooflrrlrrrrrrlr : Covers startlrrlrrrrrrlr :=
  Surge.join 2 49 prooflrrlrrrrrrlrl prooflrrlrrrrrrlrr (by decide +kernel)

private theorem prooflrrlrrrrrrl : Covers startlrrlrrrrrrl :=
  Surge.join 1 47 prooflrrlrrrrrrll prooflrrlrrrrrrlr (by decide +kernel)

private def startlrrlrrrrrrr : Start := ⟨34,42,43,51,48,73,34,42⟩

private def triallrrlrrrrrrr : Guide :=
  (.cut 1 43
 (.pay (.excess 40
 (.choose ⟨0,5,3,35,35⟩ [⟨1,2,28,77095524189105440208951245242588201787⟩,⟨0,0,32,77096273370610175588283776775522091833⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,77096273370610175092527529794182579003⟩,⟨1,1,34,77096273370610175588283776775522091833⟩,⟨0,0,36,77096531971996322422050113519889679167⟩])))
 (.cut 1 45
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,77096273370610175588283776775925793591⟩,⟨0,0,32,77096273370610175588283776775522091833⟩])
 (.pop 35
 (.pop 34
 (.choose ⟨0,3,1,31,31⟩ [⟨0,0,30,311843281969679502462031055815457⟩])
 (.excess 42
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,1049615085054464106720298458415931⟩,⟨0,0,34,1308216471201793629304023805854527⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨3,4,24,1049615085054464106720298458415931⟩,⟨2,2,28,831579181815704405909846451290935⟩,⟨1,1,34,1308216471201793629304023805854527⟩])))
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,136911490081364669638782696780904530574⟩,⟨3,4,26,136911533180931389373198847507396821819⟩,⟨2,2,28,1187001431815111690207505614676658488119⟩,⟨1,1,34,326991395179560506527965840852594459455⟩]))))
 (.cut 2 49
 (.pay (.excess 46
 (.choose ⟨0,1,0,27,27⟩ [⟨0,1,32,1187001717037177367244051090669515572406⟩,⟨0,0,36,1187001717037569059141583861750316401847⟩])
 (.choose ⟨0,2,1,27,27⟩ [⟨1,1,34,1062054285433395275191093227003163182262⟩,⟨0,0,36,1062054585866979221178994152802623685815⟩])))
 (.cut 0 38
 (.cut 2 61
 (.cut 1 49
 (.pay (.excess 44
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1417234546131330379385455756969145⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,4,22,803691544400216523654628035789753⟩,⟨2,2,28,1137083763480985068296557494797497⟩])))
 (.cut 2 56
 (.pay (.excess 46
 (.choose ⟨0,1,3,26,26⟩ [⟨2,4,20,1112998183261438529694190265172933⟩,⟨1,1,26,1232157558498102273408810235200698⟩,⟨0,0,36,1137083939984158190796930830828639⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,1229622150912534552949391462761528⟩,⟨2,2,32,1417234436119177639860587833853115⟩])))
 (.pay (.excess 46
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1417234821766514096927294565123167⟩])
 (.excess 48
 (.choose ⟨0,3,2,28,28⟩ [⟨1,1,32,1417234821766514096927294565123167⟩,⟨0,0,36,1138351609927832488576240232432828⟩])
 (.choose ⟨0,1,2,25,24⟩ [⟨3,3,24,1137083763480985068296557494797497⟩,⟨2,2,32,1138351689716303628598019859940447⟩]))))))
 (.cut 1 49
 (.pay (.excess 46
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,1137084039116075399196523156735071⟩,⟨0,0,32,1489490875756377682446877280175275⟩])
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,1137083836016537703938821806097598⟩,⟨1,1,34,1489490875756377682446877280175275⟩,⟨0,0,36,1437517151581694627329462188901567⟩])))
 (.pay (.excess 46
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,1137084039116075399196523156735071⟩,⟨0,0,32,1489490875756377682446877280175275⟩])
 (.excess 48
 (.choose ⟨0,1,1,26,26⟩ [⟨2,2,26,1137083836016537703938821806097598⟩,⟨1,1,34,1489490875756377682446877280175275⟩,⟨0,0,36,1437517151581694627329462188901567⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,4,22,1417234546131427224791842732115129⟩,⟨2,2,28,1138351689716303628598019859940447⟩]))))))
 (.cut 1 47
 (.pay (.excess 42
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,77096531971996322422050113520030188351⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨3,4,24,1187001431815739122707885607218471502667⟩,⟨2,2,28,1192318820435540739788344237095239287615⟩,⟨1,1,34,326991629695275764558578794611291980992⟩])))
 (.cut 1 49
 (.pay (.excess 46
 (.choose ⟨0,1,3,26,26⟩ [⟨2,4,20,1187001832393328794828376480176684401483⟩,⟨1,2,26,1192318820435853851675929158802734056457⟩,⟨0,0,34,326991576453950554972944132960437666996⟩])
 (.choose ⟨0,4,3,29,29⟩ [⟨2,2,30,1187002121418015026526853382007751181321⟩,⟨1,1,34,1601721224411684877087695103769288115380⟩,⟨0,0,36,1601721172438010267730289642404462986418⟩])))
 (.cut 2 58
 (.pay (.excess 48
 (.choose ⟨0,1,2,26,26⟩ [⟨2,3,22,1062054285433517376698874304549488690273⟩,⟨1,1,30,1062054585866709630883781723578799490225⟩,⟨0,0,36,1187002017470664599328944903628629476546⟩])
 (.choose ⟨0,4,5,25,25⟩ [⟨3,3,26,1062054285433517376698874304549488690273⟩,⟨2,2,32,1187002017470491722936739587245151880369⟩,⟨1,1,34,1187002017470664599328944479217141155011⟩])))
 (.pay (.excess 48
 (.choose ⟨0,1,0,27,27⟩ [⟨0,0,32,1601721172438010267730289642404462986418⟩])
 (.choose ⟨0,2,3,25,25⟩ [⟨3,3,24,1187002121418015026526853382007751181321⟩,⟨1,1,32,77096661272711761509622944262907757746⟩]))))))))))

private theorem prooflrrlrrrrrrr : Covers startlrrlrrrrrrr :=
  Surge.covers (g := triallrrlrrrrrrr) Level1.valid (by decide +kernel)

private theorem prooflrrlrrrrrr : Covers startlrrlrrrrrr :=
  Surge.join 3 33 prooflrrlrrrrrrl prooflrrlrrrrrrr (by decide +kernel)

private theorem prooflrrlrrrrr : Covers startlrrlrrrrr :=
  Surge.join 2 47 prooflrrlrrrrrl prooflrrlrrrrrr (by decide +kernel)

private theorem prooflrrlrrrr : Covers startlrrlrrrr :=
  Surge.join 2 46 prooflrrlrrrrl prooflrrlrrrrr (by decide +kernel)

private theorem prooflrrlrrr : Covers startlrrlrrr :=
  Surge.join 0 33 prooflrrlrrrl prooflrrlrrrr (by decide +kernel)

private theorem prooflrrlrr : Covers startlrrlrr :=
  Surge.join 2 43 prooflrrlrrl prooflrrlrrr (by decide +kernel)

private theorem prooflrrlr : Covers startlrrlr :=
  Surge.join 1 42 prooflrrlrl prooflrrlrr (by decide +kernel)

private theorem prooflrrl : Covers startlrrl :=
  Surge.join 3 24 prooflrrll prooflrrlr (by decide +kernel)

private def startlrrr : Start := ⟨22,42,34,51,74,113,7,42⟩

private def startlrrrl : Start := ⟨22,22,34,51,74,113,7,42⟩

private def triallrrrl : Guide :=
  (.pay (.choose ⟨0,1,3,29,29⟩ [⟨0,0,18,48⟩]))

private theorem prooflrrrl : Covers startlrrrl :=
  Surge.covers (g := triallrrrl) Level1.valid (by decide +kernel)

private def startlrrrr : Start := ⟨23,42,34,51,74,113,7,42⟩

private def startlrrrrl : Start := ⟨23,42,34,51,74,113,7,24⟩

private def startlrrrrll : Start := ⟨23,42,34,42,74,113,7,24⟩

private def startlrrrrlll : Start := ⟨23,32,34,42,74,113,7,24⟩

private def triallrrrrlll : Guide :=
  (.cut 3 20
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,58028514281484662226288640⟩]))
 (.cut 2 93
 (.cut 1 38
 (.cut 3 21
 (.pay (.excess 34
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,58028514281447278876033024⟩])
 (.pop 24
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,52776626290688⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,58028514281447278830944256⟩]))))
 (.cut 2 83
 (.pay (.excess 32
 (.choose ⟨0,1,2,28,28⟩ [⟨2,5,20,58028488917174177525399595⟩,⟨1,4,22,58028488917174177525399871⟩,⟨0,0,26,297396049078994244589322497⟩])
 (.choose ⟨0,2,5,25,25⟩ [⟨3,5,22,70117747113320469272461624⟩,⟨2,4,24,365095647099289987900768578⟩,⟨2,3,28,297396049078994244589323380⟩,⟨1,1,30,297396049078994245287674624⟩])))
 (.pay (.excess 36
 (.choose ⟨0,5,1,45,45⟩ [⟨1,4,22,297396049078994244589323380⟩,⟨0,3,24,857128705867142837134426880⟩,⟨0,0,28,865592293409097360519201088⟩])
 (.choose ⟨0,2,5,25,25⟩ [⟨3,5,22,297396049078994244589322497⟩,⟨1,1,24,857128678197026726570099456⟩])))))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨0,5,1,45,45⟩ [⟨1,4,22,314321012859680656272131188⟩,⟨0,3,24,857128705867142837134426880⟩,⟨0,0,28,865592293409097360519201088⟩])
 (.choose ⟨0,2,5,25,25⟩ [⟨3,5,22,297396049079232838612550772⟩,⟨2,4,24,297396051384837254501368576⟩,⟨1,1,28,865592293409089663937806656⟩])))
 (.pay (.excess 38
 (.choose ⟨0,5,1,45,45⟩ [⟨1,4,22,297396051384837254501368576⟩,⟨0,0,24,865592293409097360519201088⟩])
 (.pop 25
 (.excess 40
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,22,283674272597108⟩,⟨1,1,24,1341405465149760⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨3,5,22,283674247430912⟩,⟨2,2,24,1341405465149760⟩]))
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,22,297396049078994245398823680⟩,⟨2,4,24,865591186603712966735954184⟩,⟨1,1,28,1379385766745307063208903464⟩]))))))
 (.cut 1 39
 (.pay (.excess 34
 (.choose ⟨0,1,3,29,29⟩ [⟨1,5,18,285306765518574851491627257⟩,⟨0,0,22,1474890325422432142720237888⟩])
 (.choose ⟨0,1,4,25,24⟩ [⟨2,5,20,1474889772019585463887070405⟩,⟨1,1,24,865591712336659038668325184⟩])))
 (.pay (.excess 38
 (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,865591160086731665918918976⟩])
 (.pop 24
 (.pop 23
 (.choose ⟨0,1,4,25,23⟩ [⟨1,1,20,1279263861⟩])
 (.excess 40
 (.choose ⟨0,1,5,25,22⟩ [⟨1,1,20,52777754558784⟩])
 (.choose ⟨0,1,5,25,21⟩ [⟨2,2,20,52777754558784⟩])))
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,1379384633423475730823512064⟩])))))))

private theorem prooflrrrrlll : Covers startlrrrrlll :=
  Surge.covers (g := triallrrrrlll) Level1.valid (by decide +kernel)

private def startlrrrrllr : Start := ⟨33,42,34,42,74,113,7,24⟩

private def startlrrrrllrl : Start := ⟨33,42,34,42,74,93,7,24⟩

private def startlrrrrllrll : Start := ⟨33,42,34,42,74,93,7,15⟩

private def triallrrrrllrll : Guide :=
  (.cut 0 33
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,60847315853697033928449607073792⟩]))
 (.cut 1 38
 (.cut 0 34
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,82397376057551569473095629537280⟩]))
 (.cut 0 38
 (.cut 2 83
 (.cut 3 7
 (.pay (.choose ⟨1,1,0,25,25⟩ [⟨1,3,22,97609156663922290871470087208960⟩,⟨0,0,28,875947398916579697144542766563328⟩]))
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,97609156663922290871468805849088⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨3,5,22,97609156663914220420936700527285⟩,⟨2,2,24,97609156663922290871470089307335⟩])))
 (.cut 1 37
 (.pay (.excess 32
 (.choose ⟨0,1,0,28,27⟩ [⟨0,0,28,327053915305231812542372354457856⟩])
 (.choose ⟨0,1,5,26,18⟩ [⟨3,3,22,97609156663922290871470089307335⟩,⟨2,2,32,329589216506413459373085202317559⟩,⟨0,0,36,898765158078512668040210938856177⟩])))
 (.pay (.excess 34
 (.choose ⟨0,2,3,29,29⟩ [⟨3,5,22,382830541715265836154619760214709⟩,⟨1,2,24,327053915305231812542372327194880⟩,⟨0,0,32,329590038576037666768191199642353⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,382830541715265836154618717929472⟩,⟨1,3,24,879750332583377091060326023036928⟩,⟨0,0,28,1199198350331810979121264694657024⟩]))))))
 (.cut 1 37
 (.pay (.excess 32
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,97609156663922290871468805849088⟩])
 (.choose ⟨0,1,4,26,21⟩ [⟨3,4,22,97609156663922290871469047021798⟩,⟨2,3,28,329589216505688271345366223291065⟩,⟨2,2,32,1546533792725308464782100260716791⟩,⟨0,0,36,1546534051435433862312743647839433⟩])))
 (.pay (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,907638738875932973500850666210506⟩,⟨0,0,32,907638148919886276359827544343541⟩]))))
 (.cut 1 37
 (.pay (.excess 32
 (.choose ⟨0,2,3,29,29⟩ [⟨3,5,22,102350610184466316657428026830549418224⟩,⟨1,2,24,102350771177525123333712998394094420198⟩,⟨0,0,32,102352113618915972688377773504280396023⟩])
 (.excess 34
 (.choose ⟨0,1,3,26,23⟩ [⟨3,5,22,63803159298560890159898155869676765424⟩,⟨2,2,26,63803159299762563019502593645964427494⟩,⟨0,0,36,1621659712801074815417429644726458385614⟩])
 (.choose ⟨0,1,5,26,18⟩ [⟨3,5,22,63803159298560890159898155869676765424⟩,⟨3,3,26,63803159299762563019502593645964427494⟩,⟨2,2,32,942424206954982804363583835601458168055⟩,⟨0,0,36,951728152620712044837310230761372124366⟩]))))
 (.pay (.excess 34
 (.choose ⟨0,2,3,29,29⟩ [⟨3,5,22,326990302463974232994851953805184991472⟩,⟨1,3,24,345599494405665441236605188678729335497⟩,⟨0,0,30,1621659712801074815417429644726458385614⟩])
 (.choose ⟨0,2,1,29,29⟩ [⟨1,2,30,951728152620148685132127416974136313038⟩,⟨0,0,32,951728152620148685706282326268346106870⟩]))))))
 (.cut 3 8
 (.pay (.excess 34
 (.choose ⟨0,1,0,28,27⟩ [⟨0,2,28,942424206955582431841049646576465609935⟩,⟨0,0,32,1621659712801674442894895054380755584209⟩])
 (.choose ⟨0,1,3,27,17⟩ [⟨5,5,26,326990416553623540460654915570065474233⟩,⟨0,0,32,63804142996026294501266012319482119377⟩])))
 (.cut 2 80
 (.pay (.excess 36
 (.choose ⟨0,2,3,29,29⟩ [⟨2,4,22,326990818397862822076242795450983252224⟩,⟨1,3,26,326991644906559502016221232684886655722⟩,⟨0,0,30,326990985728247383336932454399237686482⟩])
 (.excess 40
 (.choose ⟨0,3,1,31,31⟩ [⟨1,2,30,63803851436388242099584466940656091884⟩,⟨0,0,32,63803826083376237443915638143682872522⟩])
 (.pop 35
 (.choose ⟨0,2,1,29,28⟩ [⟨0,0,32,930456449680578363888354894808276⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,3,22,63803675232894363942907557084502425600⟩,⟨0,0,28,326991022490123252345241601343653675008⟩])))))
 (.cut 2 90
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,63804142996026294501266012319484216522⟩,⟨0,0,32,1516650342388939343585127129205410104141⟩])
 (.pop 35
 (.choose ⟨0,1,1,28,25⟩ [⟨0,2,28,763126570450477447163891422332116⟩,⟨0,0,32,763126652656870555264426686022414⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨2,5,20,326990969248727925153149863565159563264⟩,⟨1,4,22,326991286161439637336219810253697449984⟩,⟨0,3,24,326991022490123252345241601343653675008⟩,⟨0,0,28,63803706924246411814204205236907671552⟩]))))
 (.pay (.excess 40
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,63804142996026294501266012318189223936⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,5,18,326991286161439637336219810253697449984⟩,⟨0,0,20,63803706924246412750376466977667416064⟩]))))))))

private theorem prooflrrrrllrll : Covers startlrrrrllrll :=
  Surge.covers (g := triallrrrrllrll) Level1.valid (by decide +kernel)

private def startlrrrrllrlr : Start := ⟨33,42,34,42,74,93,16,24⟩

private def startlrrrrllrlrl : Start := ⟨33,42,34,38,74,93,16,24⟩

private def triallrrrrllrlrl : Guide :=
  (.cut 0 37
 (.cut 2 83
 (.cut 1 35
 (.pay (.excess 32
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,327054165554133157210632978694891⟩])
 (.choose ⟨0,2,5,25,25⟩ [⟨3,5,22,295362641836998070420861422141670⟩,⟨2,4,24,382830866916554578530415085093094⟩,⟨1,1,28,327054165554133157210632978694891⟩])))
 (.cut 1 37
 (.pay (.excess 32
 (.choose ⟨0,1,0,29,27⟩ [⟨0,0,24,327054165553111668757551312274155⟩])
 (.choose ⟨0,1,3,26,24⟩ [⟨3,5,22,382830866916617989213168461676774⟩,⟨2,2,24,329589466753568127560544718684907⟩,⟨0,0,34,898765204017750306841216160891647⟩])))
 (.cut 2 81
 (.pay (.excess 34
 (.choose ⟨0,1,2,27,27⟩ [⟨1,2,20,327054165553111668757551312273664⟩,⟨0,0,32,898765653738155203483269151589119⟩])
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,22,391704412655734858413933486670571⟩,⟨2,4,24,391704424744993054560225493779163⟩,⟨2,3,28,898764664836834758716604241937396⟩,⟨1,1,32,898765204017750306841216160891647⟩])))
 (.pay (.excess 36
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,391704409028957399570045697261568⟩,⟨0,0,20,898765204017750306841215635554304⟩])
 (.choose ⟨0,1,2,26,25⟩ [⟨3,5,22,391704412655734858413933486670571⟩,⟨1,1,26,898765204017750306841216160891647⟩,⟨0,0,36,1052150385046598877145412932732052⟩]))))))
 (.cut 1 37
 (.pay (.excess 34
 (.choose ⟨0,1,3,27,27⟩ [⟨1,3,20,329589470380352503933459883885291⟩,⟨0,0,30,1546535208377771815877794268709631⟩])
 (.choose ⟨0,1,1,27,27⟩ [⟨2,3,24,1546534033301875150458236194259691⟩,⟨0,0,30,1546534119135608343096907858445055⟩])))
 (.pay (.excess 36
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,898765204018158441053846459383808⟩,⟨0,0,20,1546534119135608343096907333107712⟩])
 (.choose ⟨0,1,3,26,24⟩ [⟨3,5,22,898764576585249926848674228339435⟩,⟨1,1,24,1546534660734375530450778126811903⟩,⟨0,0,36,907638216620580725374788767319253⟩])))))
 (.cut 1 37
 (.pay (.excess 32
 (.choose ⟨0,1,0,29,27⟩ [⟨0,3,24,345599608494219461777251323381535474377⟩,⟨0,0,28,313698109974034623658823289944599953655⟩])
 (.pop 39
 (.excess 34
 (.choose ⟨0,1,2,26,26⟩ [⟨2,4,22,327054142583502649335523283304701⟩,⟨1,1,28,302968794477350306468006837879031⟩,⟨0,0,36,907638719533089883707664638149375⟩])
 (.choose ⟨0,1,3,26,24⟩ [⟨3,5,22,327054142583502649335523283304701⟩,⟨2,4,24,329590141334822261487708645884617⟩,⟨2,2,28,898764576584618125171457344405751⟩,⟨0,0,34,907638148920103025602694670713599⟩]))
 (.choose ⟨0,1,3,26,24⟩ [⟨3,5,22,326990414017231888255432745068821217536⟩,⟨2,4,24,326990416553230639556598024538092995273⟩,⟨2,2,28,942423547776081938810142868147639681271⟩,⟨0,0,34,951728152620148685676306101067793302271⟩]))))
 (.cut 3 20
 (.pay (.choose ⟨0,1,0,28,27⟩ [⟨0,0,28,951728152620148685676306735485508649805⟩]))
 (.pay (.excess 36
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,326990985728293322518077810307617521664⟩,⟨0,0,20,951728152620148685676306367148309086208⟩])
 (.choose ⟨0,1,4,26,22⟩ [⟨3,5,22,326990416553230639556598425859354788553⟩,⟨2,2,24,951727545416168831456114458324886356735⟩,⟨0,0,36,951728152620148685129821573965467878615⟩]))))))

private theorem prooflrrrrllrlrl : Covers startlrrrrllrlrl :=
  Surge.covers (g := triallrrrrllrlrl) Level1.valid (by decide +kernel)

private def startlrrrrllrlrr : Start := ⟨33,42,39,42,74,93,16,24⟩

private def triallrrrrllrlrr : Guide :=
  (.cut 0 33
 (.pay (.excess 40
 (.choose ⟨0,1,3,27,27⟩ [⟨2,5,20,311842999082078800904798746968312⟩,⟨1,3,22,60848180236889379408451512304636⟩,⟨0,0,30,1446390286285935980411592651048152⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨2,2,22,60848180235862125713428008928252⟩])))
 (.cut 0 38
 (.cut 2 83
 (.cut 1 39
 (.pay (.excess 36
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,391704409029398968135774701092864⟩,⟨0,0,20,898765204017783741273478652755968⟩])
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,22,391704409029553459617392801874617⟩,⟨2,4,24,898765225778448494336804580754420⟩,⟨1,1,28,898765225778448494336804580754175⟩])))
 (.cut 3 17
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,27⟩ [⟨0,0,28,1109195503469175087758193143579402⟩])
 (.pop 35
 (.choose ⟨0,1,1,28,25⟩ [⟨0,0,28,763126652657407816685573460984590⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨1,4,20,882285700275537615370221290258432⟩,⟨0,0,24,763126570449914821466343451131904⟩]))))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,391704409029540777480841343270912⟩,⟨0,0,20,898765225778448494336803797467136⟩])
 (.choose ⟨0,1,2,26,25⟩ [⟨3,5,22,391704409028903211888794540180468⟩,⟨2,2,26,907638779979408534555233916814079⟩,⟨1,1,34,907639331250219844418185169208537⟩,⟨0,0,36,1052151499676250678470495565775677⟩])))
 (.pay (.excess 38
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,907638116279771131715864589501450⟩,⟨0,0,32,1052151499676237996188809334621403⟩])
 (.excess 40
 (.choose ⟨0,2,1,29,29⟩ [⟨1,2,30,907638116279771131715864589501450⟩,⟨0,0,32,1052151499676250678470495565775677⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,22,907638779980046100147281503191807⟩,⟨2,3,28,1114265164116972524159827211977738⟩,⟨1,1,32,1052151499676250678470495565775677⟩])))))))
 (.cut 1 41
 (.pay (.excess 36
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,1546534682494421164930011660025856⟩])
 (.choose ⟨0,1,3,26,24⟩ [⟨2,2,22,907638779979955019348417583252223⟩,⟨1,1,34,907638116279133566123817024095447⟩,⟨0,0,36,1579494152997867805401597007103196⟩])))
 (.cut 2 90
 (.pay (.excess 38
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,907638216620523078931221365915648⟩])
 (.choose ⟨0,2,3,27,27⟩ [⟨3,4,22,907638779979408534555233916814079⟩,⟨2,3,28,1052150385046632311500710255527131⟩,⟨1,2,30,1583297108425433715385389257065695⟩,⟨1,1,34,1579494156624749027035763612583132⟩,⟨0,0,36,1489490874547386146306485243610338⟩])))
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,1579494152997867805401597007103196⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨3,5,22,907638779979408534555233916814079⟩,⟨2,4,24,1052150385046644993637260930843867⟩,⟨2,2,28,1579492934400095148917069722944732⟩]))))))
 (.cut 2 82
 (.pay (.excess 38
 (.choose ⟨0,2,1,29,29⟩ [⟨1,2,30,326990985728341678915602646436980720383⟩,⟨0,1,32,326990994601895880513208456913903158499⟩,⟨0,0,36,326990994601939402511409056236163826916⟩])
 (.excess 40
 (.choose ⟨0,1,3,26,23⟩ [⟨3,5,22,63803842562342007128463965132757664726⟩,⟨2,2,26,63803851436482537678254658978394931967⟩,⟨0,0,36,63804058063573896877847847398869566269⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,22,326990994601238224867338098642862998486⟩,⟨2,3,28,326991136578763106074901424544662160135⟩,⟨2,2,32,326991201228943717714600900876525634787⟩,⟨1,1,34,326991201228987239712801645334377792313⟩]))))
 (.cut 1 41
 (.pay (.excess 38
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,951728152620216385522204786382092632064⟩])
 (.choose ⟨0,1,2,26,25⟩ [⟨2,2,22,63803851436482537678254658978451555071⟩,⟨0,0,34,1516650722684488134773653715127639213285⟩])))
 (.pay (.excess 40
 (.choose ⟨0,2,3,29,29⟩ [⟨2,4,22,63803851436482537678254658978394931967⟩,⟨1,3,26,63803851436482537678254658978394932452⟩,⟨0,0,30,1516650722684488134773653715127639213285⟩])
 (.choose ⟨0,1,2,26,25⟩ [⟨3,4,22,1516650050829395586762115775864811553535⟩,⟨2,3,28,1516650726487165508408386773607620019428⟩,⟨1,1,32,1516650722684488134773653569992104346853⟩,⟨0,0,36,1516650670711079489096563327045708285158⟩])))))))

private theorem prooflrrrrllrlrr : Covers startlrrrrllrlrr :=
  Surge.covers (g := triallrrrrllrlrr) Level1.valid (by decide +kernel)

private theorem prooflrrrrllrlr : Covers startlrrrrllrlr :=
  Surge.join 1 38 prooflrrrrllrlrl prooflrrrrllrlrr (by decide +kernel)

private theorem prooflrrrrllrl : Covers startlrrrrllrl :=
  Surge.join 3 15 prooflrrrrllrll prooflrrrrllrlr (by decide +kernel)

private def startlrrrrllrr : Start := ⟨33,42,34,42,94,113,7,24⟩

private def triallrrrrllrr : Guide :=
  (.cut 3 8
 (.pay (.excess 32
 (.choose ⟨1,1,0,25,25⟩ [⟨0,1,18,102350771177561391142889082408616853504⟩,⟨0,0,36,102351463314791532449095558574038319104⟩])
 (.choose ⟨0,1,4,27,16⟩ [⟨4,5,24,63804542306603679826955710563683926263⟩,⟨4,4,28,63804542306603679826955710563683926267⟩,⟨0,0,32,1516650744234822763911868746488209212237⟩])))
 (.cut 1 38
 (.cut 3 16
 (.pay (.excess 32
 (.choose ⟨0,1,0,29,28⟩ [⟨0,0,24,102352157987320457518807436930394882299⟩])
 (.excess 36
 (.choose ⟨0,1,4,27,22⟩ [⟨3,5,22,63804501740564666074169953642290872567⟩,⟨2,3,24,63804546109557897204597032182264889595⟩,⟨0,0,32,951728152620216385914198466285091685119⟩])
 (.pop 33
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,60847315853671669655348256440320⟩])
 (.choose ⟨0,1,5,27,18⟩ [⟨3,5,22,63804501740564666074169953642278289655⟩,⟨3,4,26,951728847293881700304340148449513046267⟩,⟨0,0,30,951728152621057797348477986449914856269⟩])))))
 (.cut 1 37
 (.pay (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,951728152620216385914198466285091685119⟩]))
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,951728152620216385914198466284815908864⟩]))))
 (.cut 3 19
 (.pay (.excess 40
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,63804052993006554131169125911740022784⟩,⟨0,0,20,63804544841909714828007629600730382336⟩])
 (.choose ⟨0,1,5,25,20⟩ [⟨2,2,22,1516650744233683956739799085601677902669⟩])))
 (.cut 1 41
 (.pay (.excess 38
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,951728152620216385914198466284815908864⟩])
 (.choose ⟨0,1,5,25,22⟩ [⟨2,2,20,1516650050828805631898316466904238129919⟩,⟨1,1,34,1516650050828805631898316466904626103537⟩])))
 (.cut 2 109
 (.pay (.excess 38
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,951728152620216385914198466284815908864⟩])
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,1516650050828805631898316466904238129919⟩,⟨2,4,24,1516650722683623752859899260157324952818⟩,⟨2,3,28,1516650750571936957880946093084795471091⟩,⟨1,2,30,1516650750573086646559066154122808919285⟩,⟨0,0,34,1516650758178992665780081792361377563896⟩])))
 (.pay (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,1516650758178992665780081792361377563896⟩,⟨0,0,28,1516650761981948093242228840739011298555⟩])))))))

private theorem prooflrrrrllrr : Covers startlrrrrllrr :=
  Surge.covers (g := triallrrrrllrr) Level1.valid (by decide +kernel)

private theorem prooflrrrrllr : Covers startlrrrrllr :=
  Surge.join 2 93 prooflrrrrllrl prooflrrrrllrr (by decide +kernel)

private theorem prooflrrrrll : Covers startlrrrrll :=
  Surge.join 0 32 prooflrrrrlll prooflrrrrllr (by decide +kernel)

private def startlrrrrlr : Start := ⟨23,42,43,51,74,113,7,24⟩

private def startlrrrrlrl : Start := ⟨23,32,43,51,74,113,9,24⟩

private def startlrrrrlrll : Start := ⟨23,32,43,51,74,113,9,9⟩

private def triallrrrrlrll : Guide :=
  (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,58028514281484662226288640⟩])
 (.pop 23
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])
 (.choose ⟨0,1,5,27,10⟩ [⟨4,4,26,58028514281484662278718672⟩,⟨0,0,32,58029264834689281921385726⟩]))))

private theorem prooflrrrrlrll : Covers startlrrrrlrll :=
  Surge.covers (g := triallrrrrlrll) Level1.valid (by decide +kernel)

private def startlrrrrlrlr : Start := ⟨23,32,43,51,74,113,10,24⟩

private def startlrrrrlrlrl : Start := ⟨23,32,43,51,74,93,10,24⟩

private def startlrrrrlrlrll : Start := ⟨23,32,43,51,74,93,10,11⟩

private def triallrrrrlrlrll : Guide :=
  (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,58028514281484662226288640⟩])
 (.excess 46
 (.choose ⟨0,1,5,25,14⟩ [⟨4,5,24,297395826565181238996370404⟩,⟨3,3,28,58028739101178061850149594⟩])
 (.excess 48
 (.pop 25
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,71468255805440⟩])
 (.choose ⟨0,1,5,25,12⟩ [⟨4,4,24,297395826565181240013488853⟩]))
 (.choose ⟨0,1,5,26,10⟩ [⟨5,5,26,297396051384874638441972442⟩,⟨4,4,28,297395826565181239810065663⟩,⟨0,0,36,58029133401288112681780074⟩])))))

private theorem prooflrrrrlrlrll : Covers startlrrrrlrlrll :=
  Surge.covers (g := triallrrrrlrlrll) Level1.valid (by decide +kernel)

private def startlrrrrlrlrlr : Start := ⟨23,32,43,51,74,93,12,24⟩

private def startlrrrrlrlrlrl : Start := ⟨23,23,43,51,74,93,12,24⟩

private def triallrrrrlrlrlrl : Guide :=
  (.pay (.choose ⟨0,5,1,45,45⟩ [⟨1,4,22,257949942⟩,⟨0,0,24,50332435⟩]))

private theorem prooflrrrrlrlrlrl : Covers startlrrrrlrlrlrl :=
  Surge.covers (g := triallrrrrlrlrlrl) Level1.valid (by decide +kernel)

private def startlrrrrlrlrlrr : Start := ⟨24,32,43,51,74,93,12,24⟩

private def startlrrrrlrlrlrrl : Start := ⟨24,32,43,51,74,93,12,12⟩

private def triallrrrrlrlrlrrl : Guide :=
  (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,58028514281484662226288640⟩])
 (.excess 48
 (.choose ⟨0,1,5,25,15⟩ [⟨4,5,24,297396051384874638348649178⟩,⟨3,3,26,58028514281484663031596288⟩])
 (.choose ⟨0,1,5,27,10⟩ [⟨4,4,26,297395826565181239623419136⟩,⟨0,0,32,58029133401288112614671210⟩]))))

private theorem prooflrrrrlrlrlrrl : Covers startlrrrrlrlrlrrl :=
  Surge.covers (g := triallrrrrlrlrlrrl) Level1.valid (by decide +kernel)

private def startlrrrrlrlrlrrr : Start := ⟨24,32,43,51,74,93,13,24⟩

private def triallrrrrlrlrlrrr : Guide :=
  (.cut 1 47
 (.cut 3 20
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,58028514281484662226288640⟩])
 (.pop 24
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,52776558133248⟩])
 (.choose ⟨0,1,1,27,27⟩ [⟨3,4,24,58028739101178061756826330⟩,⟨1,2,28,58028712585288575241683696⟩,⟨0,0,32,58029754825199542119433057⟩]))))
 (.cut 3 22
 (.pay (.excess 42
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,297396035244668464811474944⟩,⟨0,0,20,58029754825726208038141952⟩])
 (.pop 25
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,270481203658752⟩,⟨0,0,20,1254544111566848⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,58028722960971887414345728⟩,⟨0,0,20,58029754825726207123783680⟩]))))
 (.cut 1 43
 (.pay (.pop 24
 (.excess 38
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,52777383362880⟩])
 (.choose ⟨0,1,5,25,21⟩ [⟨2,2,20,52777383362880⟩]))
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,297396569046831417060753408⟩,⟨0,0,20,1379384633423475730823512064⟩])))
 (.cut 3 23
 (.pay (.excess 42
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,58029845906000604932603904⟩])
 (.pop 24
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,52777383362560⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨2,2,22,1379384633423475730736481123⟩]))))
 (.cut 2 80
 (.pay (.excess 40
 (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,58028739101872952247845185⟩,⟨0,0,28,58028739101872953105581274⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,22,58028787524136341084307777⟩,⟨2,3,28,297396569046831417060754240⟩,⟨1,1,32,1379384633422974353521247366⟩])))
 (.cut 2 88
 (.pay (.excess 40
 (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,58028739101872953105581274⟩,⟨0,0,28,58028739101872953190515936⟩])
 (.pop 25
 (.excess 44
 (.choose ⟨0,1,4,25,22⟩ [⟨3,5,22,283674261062511⟩,⟨2,2,24,283675195344090⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,4,22,283675195343727⟩,⟨2,3,28,283674805273684⟩,⟨2,2,32,283675165984003⟩]))
 (.choose ⟨0,1,4,25,22⟩ [⟨2,2,22,1379384633422974353462526760⟩]))))
 (.pay (.excess 40
 (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,58028739101872953190515936⟩,⟨0,0,28,1379385766745314760298857693⟩])
 (.pop 25
 (.excess 44
 (.choose ⟨0,1,4,25,22⟩ [⟨3,5,22,283674261062874⟩,⟨2,2,24,1341405466199264⟩])
 (.choose ⟨0,1,1,27,27⟩ [⟨3,4,24,285874218599648⟩,⟨2,3,28,285874189239556⟩,⟨1,2,30,1341405533308054⟩,⟨0,0,32,260585603204358⟩]))
 (.choose ⟨0,1,4,25,22⟩ [⟨2,2,22,1379384633423475730764792616⟩]))))))))))
 (.cut 3 21
 (.pay (.excess 46
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,58029754825199542403597153⟩])
 (.pop 26
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,1416171883594548⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,58028712584678346229547829⟩,⟨2,2,26,58029754825199541901329249⟩]))))
 (.cut 3 22
 (.pay (.excess 44
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,58028712584686042869661696⟩])
 (.pop 26
 (.pop 25
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,1254544111566848⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,1416170976575488⟩]))
 (.choose ⟨0,1,3,25,23⟩ [⟨2,2,22,58029754825199541901329673⟩]))))
 (.cut 2 76
 (.pay (.excess 44
 (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,70117981156678374845842427⟩,⟨0,0,28,1379384633422974353521247366⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,70117981156678374845842277⟩,⟨3,4,26,70117981156678374845842427⟩,⟨2,3,28,70117981157118180029629312⟩,⟨2,2,32,70117981157118180029629706⟩])))
 (.cut 2 83
 (.pay (.excess 42
 (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,297396024867881242628982027⟩,⟨0,0,28,297396024867881242628982019⟩])
 (.excess 48
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,297396107878283450391724864⟩,⟨3,4,26,297396569046831417060754699⟩,⟨2,2,28,1379384633422974353521247500⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨4,5,24,297396107878283450391724864⟩,⟨3,4,26,1379384633422974353521247366⟩,⟨2,3,28,1379384643799761576289895690⟩,⟨2,2,32,1379384643799761576289895574⟩,⟨1,1,34,1379384643799769273111414022⟩]))))
 (.cut 2 90
 (.pay (.excess 42
 (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,1379384633422974353991009539⟩,⟨0,0,28,1379384633423475731293275286⟩])
 (.pop 25
 (.excess 48
 (.choose ⟨0,1,1,27,27⟩ [⟨4,5,24,283675195343727⟩,⟨2,3,26,285874189239489⟩,⟨0,0,30,260585603204358⟩])
 (.choose ⟨0,3,4,28,28⟩ [⟨4,5,24,283674805273684⟩,⟨3,4,26,285874189239489⟩,⟨2,3,28,260585421800598⟩,⟨1,2,30,260585421800710⟩,⟨0,0,34,1254544114713869⟩]))
 (.choose ⟨0,2,3,27,27⟩ [⟨3,5,22,1379384633422974353462526988⟩,⟨3,4,26,1379384633422974353462527246⟩,⟨2,3,28,1379385675663989230365836303⟩,⟨1,2,30,1379385675664515896437638416⟩,⟨0,0,34,1379385675665098637597213970⟩]))))
 (.pay (.excess 48
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,1379385675664515896341169414⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨2,2,22,1379385675663989230314456214⟩])))))))))

private theorem prooflrrrrlrlrlrrr : Covers startlrrrrlrlrlrrr :=
  Surge.covers (g := triallrrrrlrlrlrrr) Level1.valid (by decide +kernel)

private theorem prooflrrrrlrlrlrr : Covers startlrrrrlrlrlrr :=
  Surge.join 3 12 prooflrrrrlrlrlrrl prooflrrrrlrlrlrrr (by decide +kernel)

private theorem prooflrrrrlrlrlr : Covers startlrrrrlrlrlr :=
  Surge.join 0 23 prooflrrrrlrlrlrl prooflrrrrlrlrlrr (by decide +kernel)

private theorem prooflrrrrlrlrl : Covers startlrrrrlrlrl :=
  Surge.join 3 11 prooflrrrrlrlrll prooflrrrrlrlrlr (by decide +kernel)

private def startlrrrrlrlrr : Start := ⟨23,32,43,51,94,113,10,24⟩

private def triallrrrrlrlrr : Guide :=
  (.cut 3 21
 (.pay (.excess 40
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,58029896635673807463383040⟩])
 (.excess 42
 (.choose ⟨0,1,5,25,21⟩ [⟨2,2,20,865591712336659038668325184⟩])
 (.choose ⟨0,1,5,25,20⟩ [⟨2,2,22,58029414713882348991021921⟩]))))
 (.cut 3 22
 (.pay (.excess 48
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,58029924305187385692389376⟩])
 (.pop 25
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,1416172327141376⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,58029924305828399609282560⟩]))))
 (.cut 1 43
 (.pay (.excess 38
 (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,865591160086731665918918976⟩])
 (.choose ⟨0,1,5,25,22⟩ [⟨2,2,20,865591160086731665918918976⟩,⟨1,1,34,1379384633423475731238749460⟩])))
 (.cut 0 23
 (.pay (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,1196426357⟩]))
 (.cut 1 47
 (.cut 3 23
 (.pay (.excess 44
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,1379384633423475730823512064⟩])
 (.pop 24
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,787251521912832⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨2,2,22,1379384633423475730823512931⟩]))))
 (.cut 2 96
 (.pay (.excess 40
 (.choose ⟨0,5,1,45,45⟩ [⟨0,0,22,1379384633423475731768280285⟩])
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,22,58028739101872953190515936⟩,⟨2,4,24,1379384633423475731293275396⟩,⟨1,1,28,1379384633423475730823513350⟩])))
 (.cut 1 45
 (.pay (.excess 40
 (.choose ⟨0,1,3,29,29⟩ [⟨1,4,18,865591160086731665416651072⟩,⟨0,3,24,1379384633423475730823513365⟩,⟨0,0,28,1379384633423475730823513366⟩])
 (.choose ⟨0,1,5,25,21⟩ [⟨2,5,20,1379384633423475731768280285⟩,⟨2,4,24,1379384633423475730823513365⟩,⟨2,2,28,1379384633423475730823513366⟩])))
 (.cut 2 105
 (.pay (.excess 42
 (.choose ⟨0,1,5,28,28⟩ [⟨1,3,18,1379384633423475731768280285⟩,⟨0,0,28,1379384633423475730823513367⟩])
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,22,1379384633423475731768280285⟩,⟨2,4,24,1379384633423475730823513368⟩,⟨1,1,28,1379384633423475730823513367⟩])))
 (.pay (.excess 42
 (.choose ⟨0,1,3,29,29⟩ [⟨1,5,18,1379384633423475731768280285⟩,⟨0,3,22,1379384633423475730823513367⟩,⟨0,0,28,1379384633423475730823513369⟩])
 (.choose ⟨0,1,5,25,21⟩ [⟨2,5,20,1379384633423475730823513370⟩,⟨2,2,24,1379384633423475730823513367⟩])))))))
 (.cut 2 104
 (.pay (.excess 42
 (.choose ⟨0,1,5,28,28⟩ [⟨1,3,18,1379384633423475731768280285⟩,⟨0,0,28,1379384633423475730823513367⟩])
 (.pop 24
 (.excess 48
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,22,259485940581659⟩,⟨2,4,24,1341405382313244⟩,⟨1,1,28,787251521914141⟩])
 (.choose ⟨0,3,2,34,34⟩ [⟨2,4,24,787251521914140⟩,⟨1,3,26,787251521914142⟩,⟨0,0,28,1254543963718941⟩]))
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,22,1379384633423475731819660575⟩,⟨2,4,24,1379385675664515896383112285⟩,⟨2,3,28,1379385675665172304824894752⟩,⟨1,1,32,1379385675664515896447075618⟩]))))
 (.pay (.excess 46
 (.choose ⟨0,1,0,30,30⟩ [⟨0,4,20,1379385675665172304852157731⟩,⟨0,0,24,1379385675665172304882566436⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨2,2,22,1379385675665172304882566437⟩])))))))))

private theorem prooflrrrrlrlrr : Covers startlrrrrlrlrr :=
  Surge.covers (g := triallrrrrlrlrr) Level1.valid (by decide +kernel)

private theorem prooflrrrrlrlr : Covers startlrrrrlrlr :=
  Surge.join 2 93 prooflrrrrlrlrl prooflrrrrlrlrr (by decide +kernel)

private theorem prooflrrrrlrl : Covers startlrrrrlrl :=
  Surge.join 3 9 prooflrrrrlrll prooflrrrrlrlr (by decide +kernel)

private def startlrrrrlrr : Start := ⟨33,42,43,51,74,113,9,24⟩

private def startlrrrrlrrl : Start := ⟨33,42,43,51,74,93,9,24⟩

private def startlrrrrlrrll : Start := ⟨33,42,43,51,74,93,9,9⟩

private def triallrrrrlrrll : Guide :=
  (.pay (.excess 40
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,1516650342388939343888345221034799007014⟩])
 (.choose ⟨0,1,5,25,13⟩ [⟨4,4,24,63804142996072233985629460055909729576⟩])))

private theorem prooflrrrrlrrll : Covers startlrrrrlrrll :=
  Surge.covers (g := triallrrrrlrrll) Level1.valid (by decide +kernel)

private def startlrrrrlrrlr : Start := ⟨33,42,43,51,74,93,10,24⟩

private def startlrrrrlrrlrl : Start := ⟨33,42,43,47,74,93,10,24⟩

private def triallrrrrlrrlrl : Guide :=
  (.cut 3 13
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,1516650342388939343888345221034799007014⟩])
 (.pop 38
 (.pop 35
 (.choose ⟨0,1,1,28,25⟩ [⟨0,0,28,1177648453333700713633308282454798⟩])
 (.excess 44
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,1199198358795082620575829214625792⟩,⟨2,4,24,763126543853546790208385783431168⟩,⟨0,0,26,763127206344895939928972081496064⟩])
 (.choose ⟨0,1,5,25,15⟩ [⟨3,3,24,763126543853546790208385783432492⟩])))
 (.choose ⟨2,1,0,25,25⟩ [⟨3,5,22,63803879324709909510287803408145448960⟩,⟨1,3,24,63803879324728042853403974270869045248⟩,⟨0,0,28,63804121446129295655437169571028533248⟩]))))
 (.cut 3 15
 (.pay (.excess 40
 (.choose ⟨0,1,0,29,27⟩ [⟨0,3,24,63804142996026294804484104148123386927⟩,⟨0,0,28,1516650342388939343888345221034079683405⟩])
 (.pop 37
 (.pop 35
 (.choose ⟨0,1,1,28,25⟩ [⟨0,0,28,1072433453514861436244496532636430⟩])
 (.excess 44
 (.choose ⟨2,1,0,25,25⟩ [⟨1,4,20,935527035156529807150116222533632⟩,⟨0,0,24,763126570449914822017198776647680⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨3,5,22,935527035156536724679144653193216⟩,⟨2,4,24,763126553524953347125419080417280⟩,⟨0,0,26,1177648453333756054430678634201088⟩])))
 (.choose ⟨1,1,0,25,25⟩ [⟨2,4,22,63803879324728042853402808789932965888⟩,⟨0,0,26,63804121446129295655437169572090740736⟩]))))
 (.cut 3 16
 (.pay (.excess 40
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,63804142996026294804484104146999312384⟩])
 (.excess 44
 (.choose ⟨0,1,5,25,18⟩ [⟨3,5,22,63804142995530635307217694260674430254⟩,⟨2,2,26,63803706924219816293569989281760412493⟩])
 (.choose ⟨0,1,5,25,17⟩ [⟨3,5,22,63803706924219816293569989282488124718⟩,⟨3,3,26,63803706924219816293569989281760412493⟩]))))
 (.cut 3 18
 (.pay (.excess 40
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,63804052993006554131169125911740022784⟩])
 (.pop 35
 (.choose ⟨0,1,1,29,25⟩ [⟨0,0,24,1177648453333804476568722898682638⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨2,5,20,63803706924246411814204205237764358144⟩,⟨0,0,22,63804121446129295655437169572090740736⟩]))))
 (.cut 3 19
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,63803706924246412750376466977667416064⟩])
 (.pop 36
 (.pop 35
 (.choose ⟨0,1,1,29,25⟩ [⟨0,0,24,1072433453514861436244496532636430⟩])
 (.excess 44
 (.choose ⟨0,1,3,25,23⟩ [⟨2,2,22,763126638150387909184084163691509⟩])
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,20,1177648453333756054430678387785728⟩])))
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,20,63804121446129295655437169572090740736⟩]))))
 (.cut 0 33
 (.pay (.excess 44
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,1446390286285398719511613600169984⟩])
 (.choose ⟨0,5,3,35,35⟩ [⟨2,3,28,1446390286285935981031717284611288⟩,⟨1,2,30,1446390286285398719511614447420720⟩,⟨0,1,32,1446390286286468630148920113104177⟩,⟨0,0,36,1446390286286465171384406530590002⟩])))
 (.cut 0 38
 (.cut 2 83
 (.cut 0 34
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,311843110302213117312231033275193⟩,⟨0,0,32,1446390843600105869449945868665661⟩])
 (.choose ⟨0,2,1,29,29⟩ [⟨1,2,30,311843128436100411531669463369011⟩,⟨0,1,32,311843388355891804282899851642164⟩,⟨0,0,36,1446390679187459156750932859946293⟩])))
 (.cut 1 45
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,1052151499676229925883412707541821⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,22,1049615016146321883827950838612775⟩,⟨2,3,28,1692314795290286195723233613841213⟩,⟨2,2,32,1412164012639847497847326670587192⟩,⟨1,1,34,1697385771249277374104499876005177⟩])))
 (.pay (.excess 42
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,1412164386197925758912877189662008⟩,⟨0,0,32,1697385721683318769904703713051964⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,1029333630502839426994914563457849⟩,⟨3,4,26,1692314795290286195723233548829501⟩,⟨2,2,28,1412164386197925758912877189662008⟩])))))
 (.cut 3 21
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,1072433453515399850992866905030656⟩]))
 (.cut 1 45
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,1579494152997867805401597007103196⟩])
 (.choose ⟨0,5,3,35,35⟩ [⟨2,3,28,1542732289218130374392359219627228⟩,⟨1,2,30,1489490874547386146306485243610338⟩,⟨0,0,32,1527520527953924825189854399694141⟩])))
 (.pay (.excess 44
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,1527520527953924825189854399694141⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨3,5,22,1697385655192419443687181962445629⟩,⟨2,4,24,1542732332740002906547679333975353⟩,⟨2,2,28,1527520392555475877588216985945314⟩]))))))
 (.cut 2 82
 (.pay (.excess 42
 (.choose ⟨0,2,1,29,29⟩ [⟨1,2,30,326991201229210890968677619513301140281⟩,⟨0,0,32,326991629694890117074547213464434115897⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,77096055334712980538802745433413125082⟩,⟨3,4,26,77096530704537941553630919679431148345⟩,⟨2,3,28,1516650451407028780880807393280937427775⟩,⟨2,2,32,1516650685922389823323454532415403328831⟩])))
 (.cut 2 91
 (.pay (.excess 44
 (.choose ⟨0,1,0,28,27⟩ [⟨0,2,28,1516650632681608630356646397818455459136⟩,⟨0,0,32,1516650670711129055055167671977901032769⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,1516650547749081278966935718657629619005⟩,⟨3,4,26,1516650685922620728155000926587711390949⟩,⟨1,1,28,1516650632681608630356646397818455459136⟩])))
 (.pay (.excess 44
 (.choose ⟨0,1,0,29,27⟩ [⟨0,3,24,1516650632681300354272644667378905384256⟩,⟨0,0,28,1516650670711129055055167671977901032769⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨3,5,22,1516650685922620728155000926587711390949⟩,⟨2,2,24,1516650632681561482249681427280146990400⟩]))))))))))))

private theorem prooflrrrrlrrlrl : Covers startlrrrrlrrlrl :=
  Surge.covers (g := triallrrrrlrrlrl) Level1.valid (by decide +kernel)

private def startlrrrrlrrlrr : Start := ⟨33,42,48,51,74,93,10,24⟩

private def triallrrrrlrrlrr : Guide :=
  (.cut 3 16
 (.pay (.excess 42
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,63803706924246412750376466977667416064⟩])
 (.pop 37
 (.pop 35
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,930456426711013156368607491391488⟩,⟨0,0,20,1177648464214362826280436573929472⟩])
 (.pop 36
 (.choose ⟨1,1,0,25,25⟩ [⟨0,0,20,1177648464214362826280437393915904⟩])
 (.excess 44
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,20,1177648635880962214586315033280512⟩])
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,20,1177648464214362826280436573929472⟩]))))
 (.choose ⟨2,1,0,25,25⟩ [⟨0,0,20,63804121446140176262209019330030469120⟩]))))
 (.cut 3 20
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,63804121446140176262209019330030469120⟩]))
 (.cut 0 34
 (.pay (.excess 40
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,1446390841182887183526384154707267⟩])
 (.choose ⟨0,3,2,31,31⟩ [⟨5,5,26,311843051066006641707198830347412⟩,⟨2,3,28,1446390679187360004903402130638133⟩,⟨1,2,30,1446390888331441482042908678817092⟩,⟨0,0,32,1446390888331570610385021192635717⟩])))
 (.cut 2 78
 (.pay (.excess 44
 (.choose ⟨0,1,0,28,27⟩ [⟨0,0,28,1516650632681608629467743917766361482556⟩])
 (.excess 48
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,77096531972338447935550649604741530628⟩,⟨2,2,26,1516650281542220698781814425836765316109⟩])
 (.choose ⟨0,1,4,25,20⟩ [⟨3,5,22,1187002121417895342276956542132076676100⟩,⟨3,4,26,1187002121418042831226949526891607884892⟩,⟨2,2,30,77096751275848767337192195004776317966⟩]))))
 (.cut 2 80
 (.pay (.excess 44
 (.choose ⟨0,1,0,28,27⟩ [⟨0,0,28,1516650632681608629467743917766146524476⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,1187002121418042831226949526891607884892⟩,⟨3,4,26,326991225314720992532907106885856920589⟩,⟨2,3,28,77096751275848767337192195004776317966⟩,⟨2,2,32,326991524480220335238820416071553516870⟩])))
 (.cut 1 49
 (.pay (.excess 44
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,1516650670711147189243374404117908686145⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨3,5,22,1516650685922937465830837479379605390649⟩,⟨2,4,24,1516650632681608629467743917766576440636⟩,⟨2,2,28,1516650670711126636314625962667672601921⟩])))
 (.cut 3 22
 (.pay (.excess 44
 (.choose ⟨0,1,0,29,27⟩ [⟨0,0,24,63804471318234140159513287231492064577⟩])
 (.excess 48
 (.choose ⟨0,1,3,25,23⟩ [⟨2,2,22,1516650632681608629467743917766576440647⟩])
 (.choose ⟨0,1,5,25,18⟩ [⟨3,3,22,63804433288695580383882800880159819079⟩,⟨2,2,32,63804562588842825040671032164603659592⟩]))))
 (.pay (.excess 46
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,1516650858323201491469966662800463889736⟩,⟨0,0,32,1516650858323201491412320587570121540938⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,4,22,1516650632681608629467743917766576440636⟩,⟨2,2,28,1516650761981755874124532149051020281160⟩]))))))))))

private theorem prooflrrrrlrrlrr : Covers startlrrrrlrrlrr :=
  Surge.covers (g := triallrrrrlrrlrr) Level1.valid (by decide +kernel)

private theorem prooflrrrrlrrlr : Covers startlrrrrlrrlr :=
  Surge.join 1 47 prooflrrrrlrrlrl prooflrrrrlrrlrr (by decide +kernel)

private theorem prooflrrrrlrrl : Covers startlrrrrlrrl :=
  Surge.join 3 9 prooflrrrrlrrll prooflrrrrlrrlr (by decide +kernel)

private def startlrrrrlrrr : Start := ⟨33,42,43,51,94,113,9,24⟩

private def triallrrrrlrrr : Guide :=
  (.cut 3 20
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,63804121446140176262209019330030469120⟩]))
 (.cut 1 43
 (.pay (.excess 40
 (.choose ⟨0,1,2,28,28⟩ [⟨2,5,20,1516650050828805631898316466904238129919⟩,⟨1,4,22,1516650050828805631898316466904626103539⟩,⟨1,3,26,1516650050828805631898316466904626103541⟩,⟨0,2,28,1516650862126374525492022310078757471563⟩,⟨0,0,32,1516650862126374525492022310078757471565⟩])
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,1516650050828805631898316466904238129919⟩,⟨2,4,24,1516650750571936957880946093084795471091⟩,⟨1,1,28,1516650862126374525492022310078757471563⟩,⟨0,0,36,1516650761981948093242228840739011298555⟩])))
 (.cut 0 33
 (.pay (.excess 46
 (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,1446390714246269878567392590693710⟩,⟨0,0,28,1446390714246271031488897246823759⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨3,5,22,1446390714246234138000749547750736⟩,⟨2,4,24,1446390714246269878567392590693710⟩,⟨2,2,28,1446390714246271031488897197540687⟩])))
 (.cut 1 45
 (.pay (.excess 40
 (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,1516650750573122913173815559363702555893⟩,⟨0,0,28,1516650862126376942183822505702759335249⟩])
 (.choose ⟨0,3,2,34,32⟩ [⟨3,4,26,1516650750573085436471101258230318236915⟩,⟨0,2,28,1516650758179028932394831197602793391442⟩,⟨0,0,32,1516650761981996449115174392272276948301⟩])))
 (.cut 0 34
 (.pay (.excess 42
 (.choose ⟨0,1,2,28,28⟩ [⟨1,4,20,1446390907674474803882156466636116⟩,⟨0,2,26,1446390917345881361207108679238998⟩,⟨0,0,32,1446390988672432084415439755543895⟩])
 (.choose ⟨0,3,1,34,34⟩ [⟨0,2,26,1446390917345809880853376798819670⟩,⟨0,0,32,1446390988672445920222262456223063⟩])))
 (.cut 1 47
 (.pay (.excess 44
 (.choose ⟨0,1,0,29,28⟩ [⟨0,3,24,1516650758179028932394831197602793391442⟩,⟨0,0,28,1516650761981994031263535163013933827405⟩])
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,22,1516650879873533703654667689169353966837⟩,⟨2,4,24,1516650758179039813970057111230884087121⟩,⟨1,1,28,1516650761981994031263535163013933827405⟩])))
 (.cut 1 49
 (.pay (.excess 44
 (.choose ⟨0,1,0,29,28⟩ [⟨0,3,24,1516650758179028932394831197602902443346⟩,⟨0,0,28,1516650881141150452717098903704035132749⟩])
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,22,1516650758179039813970057111230884087121⟩,⟨2,2,24,1516650882408787754761312544279816570194⟩,⟨1,1,34,1516650761981994032460267684795832599882⟩])))
 (.pay (.excess 46
 (.choose ⟨2,0,0,25,25⟩ [⟨0,5,16,1516650858323437232000179829469773561856⟩,⟨0,0,20,1516650761981994032474102742849687650304⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨3,5,22,1516650858323437230757330447505028023634⟩,⟨2,2,24,1516650761981994032506384544980106478922⟩]))))))))))

private theorem prooflrrrrlrrr : Covers startlrrrrlrrr :=
  Surge.covers (g := triallrrrrlrrr) Level1.valid (by decide +kernel)

private theorem prooflrrrrlrr : Covers startlrrrrlrr :=
  Surge.join 2 93 prooflrrrrlrrl prooflrrrrlrrr (by decide +kernel)

private theorem prooflrrrrlr : Covers startlrrrrlr :=
  Surge.join 0 32 prooflrrrrlrl prooflrrrrlrr (by decide +kernel)

private theorem prooflrrrrl : Covers startlrrrrl :=
  Surge.join 1 42 prooflrrrrll prooflrrrrlr (by decide +kernel)

private def startlrrrrr : Start := ⟨23,42,34,51,74,113,25,42⟩

private def startlrrrrrl : Start := ⟨25,42,34,42,74,113,25,42⟩

private def triallrrrrrl : Guide :=
  (.cut 0 33
 (.cut 2 75
 (.pay (.excess 36
 (.choose ⟨0,4,1,37,37⟩ [⟨0,0,26,60848085939629748801780211253984⟩])
 (.pop 25
 (.excess 40
 (.choose ⟨0,1,2,25,25⟩ [⟨2,2,22,332052778975924⟩,⟨1,1,34,283674824147181⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,113250024817332⟩,⟨2,3,26,283674536837899⟩,⟨2,2,32,283674536837357⟩]))
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,130568385381854520032428047729332⟩,⟨2,3,26,130568387800027824361472324010763⟩,⟨2,2,32,1446389621376419291632491322933512⟩,⟨1,1,34,1446389632256434614959294233183074⟩]))))
 (.cut 2 94
 (.cut 1 39
 (.pay (.excess 34
 (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,60847543131967870952499176276794⟩,⟨0,0,28,1546535207168215348175955628655328⟩])
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,311842359559055469014493202219823⟩,⟨2,3,24,60847543131967870952499176276794⟩,⟨0,0,30,300433478769785165324217641599240⟩])))
 (.pay (.excess 38
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,300433478769785165322018605760776⟩])
 (.pop 25
 (.choose ⟨0,1,5,25,21⟩ [⟨2,2,20,1341404446982381⟩])
 (.choose ⟨0,1,5,25,22⟩ [⟨2,2,20,1446389621376104544277237849915656⟩,⟨1,1,34,1446390714245043170059002570605890⟩])))))
 (.cut 1 41
 (.pay (.excess 38
 (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,300433478769782859479009392066824⟩])
 (.choose ⟨0,1,3,25,25⟩ [⟨1,1,20,300433478769782859479009392066824⟩])))
 (.pay (.excess 40
 (.choose ⟨0,1,5,28,28⟩ [⟨1,3,18,300433478769782859479009392066824⟩,⟨0,2,28,1446390714246352888886037485454654⟩,⟨0,0,32,1446390714246283713595761074636054⟩])
 (.choose ⟨0,1,3,25,25⟩ [⟨2,3,20,1446389621376102238432029089726728⟩,⟨1,2,30,1446390714246283713595761074636094⟩,⟨1,1,34,1446390714246283713595761074636054⟩]))))))
 (.cut 2 93
 (.cut 1 37
 (.pay (.excess 34
 (.choose ⟨0,1,3,27,27⟩ [⟨1,3,20,345599608494612362681308214413990298297⟩,⟨0,0,30,315027335434503831689885080183124263679⟩])
 (.choose ⟨0,4,3,33,33⟩ [⟨2,3,26,1621659053623251103143964264302860305081⟩,⟨0,0,30,315027335434503831689885080183124263679⟩])))
 (.cut 2 83
 (.pay (.excess 38
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,326990387396568074546019343724617663498⟩,⟨0,0,32,326990387397783044994732046045197370173⟩])
 (.pop 37
 (.excess 40
 (.choose ⟨0,2,1,29,29⟩ [⟨1,2,30,300433478769811682806895652897802⟩,⟨0,0,32,1052151001598746127650872714330941⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,22,300434142470053216514678968025855⟩,⟨2,3,28,1114265164116334958567779110749194⟩,⟨1,1,32,1052151001598746127650872714330941⟩]))
 (.choose ⟨0,2,5,25,25⟩ [⟨3,5,22,77095524189553951688028272666404193023⟩,⟨2,4,24,77096273370610175092527529794182578951⟩,⟨2,3,28,326991201228253421069295104608470828042⟩,⟨1,2,30,326991201229210890968677619513099813689⟩,⟨1,1,34,326991670260316204898374010741667660605⟩]))))
 (.pay (.excess 38
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,315027335434503831689885080182089319639⟩])
 (.choose ⟨0,2,3,27,27⟩ [⟨3,4,22,326990387397210014156234711817416344185⟩,⟨2,3,28,1516650726486475211763080977339164656855⟩,⟨1,1,30,1516650722684745635732270891543345235294⟩,⟨0,0,36,1516650670711116966150918282464949437670⟩])))))
 (.cut 1 39
 (.pay (.excess 36
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,315028775486959031117301422524472492665⟩])
 (.choose ⟨0,1,3,25,25⟩ [⟨1,1,20,315028775486959031117301422524472492665⟩])))
 (.cut 2 111
 (.pay (.excess 38
 (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,1516649443625316601166588315129313494259⟩,⟨0,0,28,1516650807617362447903569202225662133489⟩])
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,1516650722684772231450054684787590825202⟩,⟨2,4,24,1516650886211699660891647218377561212147⟩,⟨2,3,28,1516650750573085436471101258230318236915⟩,⟨1,1,30,1516650862126376943426671483049183544651⟩,⟨0,0,36,1516650761981983152127891153133159581009⟩])))
 (.pay (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,1516650761981983152127891153133159581009⟩]))))))

private theorem prooflrrrrrl : Covers startlrrrrrl :=
  Surge.covers (g := triallrrrrrl) Level1.valid (by decide +kernel)

private def startlrrrrrr : Start := ⟨25,42,43,51,74,113,25,42⟩

private def startlrrrrrrl : Start := ⟨25,33,43,51,74,113,25,42⟩

private def triallrrrrrrl : Guide :=
  (.cut 2 93
 (.cut 1 43
 (.pay (.excess 38
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,300433478769785165322018605760776⟩])
 (.choose ⟨0,1,4,25,23⟩ [⟨2,2,20,1446389621376104544275038303420680⟩,⟨1,1,34,1446390714245043170059002047366415⟩])))
 (.cut 1 47
 (.cut 2 79
 (.pay (.excess 40
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,1446389632256978793909468047344645⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,22,73524032209579226552131016196964⟩,⟨2,3,28,311842345052169300647232037454846⟩,⟨1,1,32,311842345052852983595343641838720⟩])))
 (.cut 2 88
 (.pay (.excess 40
 (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,1446389632256978793936955838039392⟩,⟨0,0,28,1446390714245043170059002047366415⟩])
 (.pop 27
 (.excess 44
 (.choose ⟨0,1,3,25,24⟩ [⟨2,3,22,283674248479599⟩,⟨1,1,32,262783527552273⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,22,255086946157423⟩,⟨2,3,28,912595521373498⟩,⟨1,1,32,779553992606990⟩]))
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,22,311842345052713479569918706844677⟩,⟨2,3,24,311842345052169300647232065766220⟩,⟨1,1,32,1446390714245043170575772540732686⟩]))))
 (.pay (.excess 42
 (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,1446390714245043170059002047366417⟩,⟨0,0,28,1446390714245043170059002047366497⟩])
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,22,311843427041461538192575259739407⟩,⟨2,4,24,311842345052169300626341316527377⟩,⟨1,1,28,1446390714245043170056803024110879⟩])))))
 (.cut 2 76
 (.pay (.excess 44
 (.choose ⟨0,4,1,37,37⟩ [⟨1,3,26,73524032209262173165851834844158⟩,⟨0,0,28,311842345052852983595343641838720⟩])
 (.choose ⟨0,3,5,25,25⟩ [⟨3,4,24,130568136343140291620507537638406⟩,⟨2,3,28,1132012110524125200952770204533927⟩,⟨1,1,32,311842345053173495254655822726314⟩])))
 (.cut 1 49
 (.pay (.excess 40
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,1446390714245043170059002047366415⟩])
 (.pop 25
 (.excess 42
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,22,283674870284525⟩,⟨1,1,24,1341404434400527⟩])
 (.choose ⟨0,1,1,27,27⟩ [⟨4,5,24,283674870285583⟩,⟨3,4,26,285873271735569⟩,⟨2,3,28,285873271735566⟩,⟨1,2,30,260585564406934⟩,⟨0,0,32,260585604252944⟩]))
 (.choose ⟨0,1,1,27,27⟩ [⟨3,4,24,311842345052169300626341344838825⟩,⟨2,3,28,1446390714245043170575772540732686⟩,⟨1,2,30,1446390755349684334752344382112783⟩,⟨0,0,32,1446390791617411654592605340042512⟩]))))
 (.cut 2 90
 (.pay (.excess 44
 (.choose ⟨0,1,2,28,28⟩ [⟨2,5,20,311843427041461538163987957417312⟩,⟨1,4,22,311842345052852983099463897711930⟩,⟨0,0,26,1446390714245043170056803024110862⟩])
 (.pop 25
 (.excess 48
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,22,283674870285626⟩,⟨1,1,28,260585564406934⟩])
 (.choose ⟨0,3,4,28,28⟩ [⟨4,5,24,283674870285626⟩,⟨3,4,26,285873893541134⟩,⟨2,3,28,260585564406934⟩,⟨1,2,30,260585602155792⟩,⟨0,0,34,1254544134636813⟩]))
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,311842345052852983595343670150156⟩,⟨3,4,26,1446390714245726853028004400989454⟩,⟨2,3,28,311843468145422479177308833842191⟩,⟨1,1,32,1446390791617411654592605340042512⟩]))))
 (.pay (.choose ⟨0,1,3,28,28⟩ [⟨1,4,18,1446390791617411654592605242524944⟩,⟨0,0,26,1446390714246159199324507803223394⟩])))))))
 (.cut 1 43
 (.pay (.excess 40
 (.choose ⟨0,1,5,28,28⟩ [⟨1,3,18,300433478769782859479009392066824⟩,⟨0,2,28,1446390714246283713595761074636094⟩,⟨0,0,32,1446390714246283713595761074636054⟩])
 (.choose ⟨0,1,3,25,25⟩ [⟨2,3,20,1446389621376102238432029089726728⟩,⟨1,1,30,1446390714246283713595761074636054⟩])))
 (.cut 1 45
 (.pay (.excess 40
 (.choose ⟨0,1,5,28,28⟩ [⟨1,3,18,300433478769782859479009392066824⟩,⟨0,0,28,1446390714246283713595761074636054⟩])
 (.pop 27
 (.pop 26
 (.choose ⟨0,1,4,25,23⟩ [⟨2,5,20,262784718734646⟩,⟨2,2,24,260585587475797⟩,⟨1,1,34,260585587475746⟩])
 (.excess 42
 (.choose ⟨0,1,4,25,23⟩ [⟨2,5,20,260585654583560⟩,⟨1,1,24,260584532608355⟩])
 (.choose ⟨0,1,2,26,26⟩ [⟨3,5,22,260585654583560⟩,⟨2,3,24,260585687090531⟩,⟨0,0,30,1443659044095332⟩])))
 (.choose ⟨0,1,3,25,25⟩ [⟨2,5,20,1446390714246352888888235453842443⟩,⟨1,1,24,1446390714246352888886036430587111⟩]))))
 (.cut 2 104
 (.pay (.excess 44
 (.choose ⟨0,1,1,29,29⟩ [⟨2,5,20,1446390714246206467857151439144207⟩,⟨1,4,22,1446390714246206467857151439144289⟩,⟨0,3,24,1446390714246283714778835586123109⟩,⟨0,0,28,1446390970538557473080220623832352⟩])
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,22,1446390714246206468964359648314655⟩,⟨2,4,24,1446390714246355195912121243141213⟩,⟨2,3,28,1446390970538628954213506280850720⟩,⟨1,1,32,1446390878660150218429723713733922⟩])))
 (.pay (.excess 46
 (.choose ⟨0,1,0,30,30⟩ [⟨0,4,20,1446390970538505591612513348224288⟩,⟨0,0,24,1446390970538607048704918754952482⟩])
 (.choose ⟨0,1,4,25,23⟩ [⟨2,5,20,1446390970538628954213506280850720⟩,⟨1,1,24,1446390878660153677194237536372002⟩])))))))

private theorem prooflrrrrrrl : Covers startlrrrrrrl :=
  Surge.covers (g := triallrrrrrrl) Level1.valid (by decide +kernel)

private def startlrrrrrrr : Start := ⟨34,42,43,51,74,113,25,42⟩

private def startlrrrrrrrl : Start := ⟨34,42,43,51,74,93,25,42⟩

private def triallrrrrrrrl : Guide :=
  (.cut 1 43
 (.pay (.excess 38
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,315027335434503831689885080182089319639⟩])
 (.choose ⟨0,2,3,27,27⟩ [⟨3,4,22,326990387397210014156234711817416344185⟩,⟨2,3,28,1516650726486475211763080977339164656855⟩,⟨1,1,30,1516650722684745635732270891543345235294⟩,⟨0,0,36,1516650670711116966150918282464949437670⟩])))
 (.cut 3 33
 (.cut 1 47
 (.cut 2 79
 (.pay (.excess 42
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,1516650547749015996324734788228476831039⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,136911315145028150695355463882676110135⟩,⟨2,2,26,326991395179908677214743545393145971519⟩,⟨1,1,34,326991629695289061706117706176167675238⟩])))
 (.cut 2 91
 (.pay (.excess 42
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,1516650685922921749795182634335728567609⟩,⟨0,0,32,1516650670711116966150918282464949437670⟩])
 (.excess 44
 (.choose ⟨0,5,3,35,35⟩ [⟨1,2,28,1516650685922921749795182634335728567609⟩,⟨0,0,32,1516650670711138725572822108959447975233⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,326991491521463097987706311182929363773⟩,⟨2,2,26,1516650685922921749795182634335728567609⟩,⟨1,1,34,1516650670711138725572822108959447975233⟩]))))
 (.pay (.excess 44
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,1516650670711138725572822108959447975233⟩])
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,22,1516650670711071026374865430178513814878⟩,⟨1,1,24,1516650670711138725572822108959447975233⟩])))))
 (.cut 2 76
 (.pay (.excess 46
 (.choose ⟨0,1,1,27,27⟩ [⟨2,3,24,326991393912258076935785452558206632767⟩,⟨0,1,30,326991576453963853002467794338870985742⟩,⟨0,0,36,326991576453963853002467794338870986054⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,4,22,1187002121417701914739572776337011639468⟩,⟨2,3,28,1187001738587588159366066385511763674287⟩,⟨2,2,32,77096751275917675837973675285023818766⟩])))
 (.cut 2 80
 (.pay (.excess 44
 (.choose ⟨1,0,0,25,25⟩ [⟨0,4,16,326991393911909905806286180520260796416⟩,⟨0,0,24,326991629695289061706117706176167673856⟩])
 (.excess 48
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,1187001907185098646704548620559589573439⟩,⟨2,2,26,326991576453963852120482843314633049446⟩,⟨1,1,34,326991576453963853002467794338870986056⟩])
 (.choose ⟨0,1,3,25,23⟩ [⟨3,5,22,1187002121417701914145818201464485446846⟩,⟨2,3,26,77096751275917675743434111907262366734⟩,⟨2,2,32,326991524480289243645062332974039565638⟩]))))
 (.cut 2 82
 (.pay (.excess 46
 (.choose ⟨0,2,3,29,29⟩ [⟨2,4,22,326991395179908677214743400258274853695⟩,⟨1,2,26,326991629695446222062667607968978044225⟩,⟨0,0,32,1516650632681463559651438875388355282248⟩])
 (.choose ⟨0,1,4,25,22⟩ [⟨3,5,22,326991576453596338671319996045522371776⟩,⟨2,4,24,77096751275917675743434111907262366734⟩,⟨2,3,28,326991524480289243645062332974039565638⟩,⟨2,2,32,326991705754325076281866747002597934408⟩])))
 (.cut 1 49
 (.pay (.excess 44
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,1516650670711138725572822108959447975233⟩])
 (.choose ⟨0,1,3,25,24⟩ [⟨3,5,22,326991629695422044737243084508821980473⟩,⟨2,2,24,1516650670711138725572822108959447975233⟩,⟨1,1,34,1516650670711116966096731116884055819594⟩])))
 (.pay (.excess 46
 (.choose ⟨1,0,0,25,25⟩ [⟨0,5,16,1516650632681463559558052233515200675840⟩,⟨0,0,20,1516650670711116966096731116884055818240⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,5,22,326991576454121012477032745107443418433⟩,⟨2,2,26,1516650761981960182529248024646686606664⟩,⟨1,1,34,1516650761982079866279930262045892543847⟩]))))))))
 (.cut 1 47
 (.pay (.excess 44
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,1601721262441373342681515142783571068225⟩])
 (.choose ⟨0,1,3,25,24⟩ [⟨2,4,22,326991629695422044737243084508821980473⟩,⟨1,1,28,1561844422567825866494400930975160730945⟩])))
 (.cut 1 49
 (.pay (.excess 46
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,1561844384538321157831534646995079660872⟩,⟨0,0,32,1516650882408755114960915471073908098378⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨2,2,22,1601721224411855335834633097882474906945⟩,⟨1,1,34,1516650882408755114960915471073908098378⟩])))
 (.cut 2 83
 (.pay (.excess 46
 (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,326991576454134311903897887994639549768⟩])
 (.choose ⟨0,1,2,25,25⟩ [⟨3,4,22,77096713246556829613966399740919678273⟩,⟨2,2,28,1507345984737464997685073096158754112840⟩,⟨1,1,34,1516650761982083492965155388863403787626⟩])))
 (.pay (.excess 48
 (.choose ⟨0,1,0,28,28⟩ [⟨0,2,28,1601721353712318108827540279506060182893⟩,⟨0,0,32,1516650761982083493058542037333750842735⟩])
 (.choose ⟨0,5,3,35,35⟩ [⟨1,2,28,1516650761982083492961696627648118130029⟩,⟨0,1,32,1516650912832513382698578117845655225714⟩,⟨0,0,36,1516650912832513382698578123343213364597⟩]))))))))

private theorem prooflrrrrrrrl : Covers startlrrrrrrrl :=
  Surge.covers (g := triallrrrrrrrl) Level1.valid (by decide +kernel)

private def startlrrrrrrrr : Start := ⟨34,42,43,51,94,113,25,42⟩

private def triallrrrrrrrr : Guide :=
  (.cut 1 45
 (.pay (.excess 42
 (.choose ⟨0,1,2,28,28⟩ [⟨2,5,20,1516650886211699660891647218377561212147⟩,⟨1,4,22,1516650750573122914416664536710128862583⟩,⟨0,2,26,1516650758179028933637680579568974431569⟩,⟨0,0,32,1516650761981983152127891153133159581009⟩])
 (.choose ⟨0,3,1,34,34⟩ [⟨1,3,26,1516650758179028933637680579568974431569⟩,⟨0,2,28,1516650882408751488229573487370647373133⟩,⟨0,0,32,1516650881141139573581454893823271372027⟩])))
 (.cut 1 49
 (.pay (.excess 44
 (.choose ⟨0,1,0,29,29⟩ [⟨0,3,24,1516650882408751488229573487370647373133⟩,⟨0,0,28,1516650881141139573581454893823271372027⟩])
 (.choose ⟨0,2,5,25,25⟩ [⟨3,5,22,1516650858323426351667803297808527656273⟩,⟨2,3,24,1516650882408751488229573487370647373133⟩,⟨1,1,30,1516650917902971921351338712981597848906⟩])))
 (.cut 2 106
 (.pay (.excess 46
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,1516650882408755114960915471073908098378⟩])
 (.excess 48
 (.choose ⟨0,1,1,27,27⟩ [⟨1,2,24,1516650882408755114960915471073908098378⟩,⟨0,1,32,1516650761982083492982449223527257081209⟩,⟨0,0,36,1516650761982083492982449229024815220090⟩])
 (.choose ⟨0,1,3,25,24⟩ [⟨2,2,22,1516650761981948093279122328887103587658⟩,⟨1,1,34,1516650761982083492982449223527257081209⟩]))))
 (.pay (.excess 48
 (.choose ⟨0,1,2,28,28⟩ [⟨1,3,20,1516650882408755114960915471073908098378⟩,⟨0,0,28,1516650917903107321046595162587061552506⟩])
 (.choose ⟨0,1,4,25,23⟩ [⟨2,2,20,1516650761981948093279122328887103587658⟩,⟨1,1,34,1516650917903107321046595162587061552506⟩]))))))

private theorem prooflrrrrrrrr : Covers startlrrrrrrrr :=
  Surge.covers (g := triallrrrrrrrr) Level1.valid (by decide +kernel)

private theorem prooflrrrrrrr : Covers startlrrrrrrr :=
  Surge.join 2 93 prooflrrrrrrrl prooflrrrrrrrr (by decide +kernel)

private theorem prooflrrrrrr : Covers startlrrrrrr :=
  Surge.join 0 33 prooflrrrrrrl prooflrrrrrrr (by decide +kernel)

private theorem prooflrrrrr : Covers startlrrrrr :=
  Surge.join 1 42 prooflrrrrrl prooflrrrrrr (by decide +kernel)

private theorem prooflrrrr : Covers startlrrrr :=
  Surge.join 3 24 prooflrrrrl prooflrrrrr (by decide +kernel)

private theorem prooflrrr : Covers startlrrr :=
  Surge.join 0 22 prooflrrrl prooflrrrr (by decide +kernel)

private theorem prooflrr : Covers startlrr :=
  Surge.join 2 73 prooflrrl prooflrrr (by decide +kernel)

private theorem prooflr : Covers startlr :=
  Surge.join 0 21 prooflrl prooflrr (by decide +kernel)

private theorem proofl : Covers startl :=
  Surge.join 1 33 proofll prooflr (by decide +kernel)

private def startr : Start := ⟨21,42,16,51,114,210,4,42⟩

private def startrl : Start := ⟨23,42,16,29,114,210,4,42⟩

private def trialrl : Guide :=
  (.pay (.excess 22
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,57156858327779176208547021702944522240⟩])
 (.pop 28
 (.choose ⟨0,1,5,26,26⟩ [⟨0,0,18,47279045083179⟩])
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,57156858327779176315768871165060186112⟩]))))

private theorem proofrl : Covers startrl :=
  Surge.covers (g := trialrl) Level1.valid (by decide +kernel)

private def startrr : Start := ⟨23,42,30,51,114,210,4,42⟩

private def startrrl : Start := ⟨23,42,30,51,114,210,6,6⟩

private def trialrrl : Guide :=
  (.pay (.pop 41
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,215500807556237908515630920761344⟩])
 (.choose ⟨0,1,5,29,17⟩ [⟨0,0,22,63803159299976541757405465485722518908⟩])))

private theorem proofrrl : Covers startrrl :=
  Surge.covers (g := trialrrl) Level1.valid (by decide +kernel)

private def startrrr : Start := ⟨23,42,30,51,114,210,7,42⟩

private def startrrrl : Start := ⟨23,42,30,51,114,162,7,42⟩

private def startrrrll : Start := ⟨23,42,30,51,114,162,7,7⟩

private def trialrrrll : Guide :=
  (.pay (.excess 28
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,63802998306703755680287906466319302656⟩])
 (.pop 34
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,82397455846647593588088912216064⟩])
 (.choose ⟨0,1,5,27,19⟩ [⟨2,3,22,63803159299981378801531633861659723134⟩,⟨0,0,32,1621659062496727932842325916266193224447⟩]))))

private theorem proofrrrll : Covers startrrrll :=
  Surge.covers (g := trialrrrll) Level1.valid (by decide +kernel)

private def startrrrlr : Start := ⟨23,42,30,51,114,162,8,42⟩

private def startrrrlrl : Start := ⟨23,42,30,40,114,162,8,42⟩

private def trialrrrlrl : Guide :=
  (.cut 3 24
 (.cut 0 32
 (.cut 3 20
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,58028514281484662226288640⟩]))
 (.pay (.excess 38
 (.choose ⟨0,1,3,31,31⟩ [⟨0,0,16,865591712336659038668325184⟩])
 (.choose ⟨0,1,5,25,24⟩ [⟨1,1,20,865591160087258331988623680⟩]))))
 (.cut 1 35
 (.pay (.excess 30
 (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,63803851435892582814454580359682065622⟩])
 (.choose ⟨0,1,5,28,24⟩ [⟨2,5,20,1621659062495813985857716455008245908694⟩,⟨0,0,24,1621659062495813985857716596845245891327⟩])))
 (.cut 3 22
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,1516650789870274596223624258072732499968⟩]))
 (.pay (.excess 38
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,951728152620216385914198243083955470336⟩])
 (.choose ⟨0,1,5,27,23⟩ [⟨2,3,20,1516650050828805631898316243703765664377⟩,⟨1,2,30,1516650050828805631898316243703765665107⟩,⟨0,0,32,1516650881141133528915463332529305552258⟩]))))))
 (.cut 1 39
 (.pay (.excess 36
 (.choose ⟨0,1,5,30,30⟩ [⟨0,0,18,1825031778698623463589188970051431039609⟩])
 (.choose ⟨0,1,5,25,25⟩ [⟨1,1,20,315028775486959031970464149572959601273⟩])))
 (.cut 2 159
 (.pay (.excess 36
 (.choose ⟨0,1,5,30,30⟩ [⟨0,0,18,1516650883676522981075505732066391097977⟩])
 (.pop 33
 (.choose ⟨0,1,5,25,25⟩ [⟨1,1,20,1446390922181524688495053743588598⟩])
 (.excess 38
 (.choose ⟨0,1,5,25,25⟩ [⟨1,1,20,1516650807617486967262989913650273190521⟩])
 (.choose ⟨0,1,4,25,25⟩ [⟨2,4,20,1516650807617486967262989913650273190521⟩,⟨1,3,26,1516650807617362447903569202224999433561⟩,⟨1,1,30,1516650807617362447903569202224999433604⟩])))))
 (.pay (.choose ⟨0,1,4,29,29⟩ [⟨0,0,18,1516650881141271346577651170649773704581⟩])))))

private theorem proofrrrlrl : Covers startrrrlrl :=
  Surge.covers (g := trialrrrlrl) Level1.valid (by decide +kernel)

private def startrrrlrr : Start := ⟨23,42,41,51,114,162,8,42⟩

private def trialrrrlrr : Guide :=
  (.cut 3 20
 (.pay (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,63804738792637725665327979468827918336⟩]))
 (.cut 0 23
 (.pay (.choose ⟨0,1,3,29,29⟩ [⟨0,0,18,1196426357⟩]))
 (.cut 0 33
 (.cut 3 22
 (.pay (.excess 48
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,60848785908895638599404069322752⟩])
 (.pop 25
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,1416172327141376⟩])
 (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,60848785908895639240417998798848⟩]))))
 (.cut 1 41
 (.pay (.excess 38
 (.choose ⟨0,1,3,31,31⟩ [⟨0,0,16,300433478769782860728055792403702⟩])
 (.choose ⟨0,1,5,25,24⟩ [⟨1,1,20,300433478769782860728055792403702⟩])))
 (.cut 2 138
 (.cut 1 43
 (.pay (.excess 38
 (.choose ⟨0,1,3,30,30⟩ [⟨0,0,18,300433478769782860728055792403702⟩])
 (.choose ⟨0,1,4,25,25⟩ [⟨2,5,20,1446389621376102239615104792397046⟩,⟨1,1,24,1446390714246283714778835694126358⟩])))
 (.cut 1 45
 (.pay (.excess 40
 (.choose ⟨0,1,3,30,30⟩ [⟨0,0,18,1446390714246283714778835694126358⟩])
 (.choose ⟨0,1,5,25,23⟩ [⟨2,5,20,1446390714246283714778835694126358⟩,⟨1,1,24,1446390714246283714778835694126361⟩])))
 (.cut 2 119
 (.pay (.excess 46
 (.choose ⟨0,1,3,29,29⟩ [⟨1,5,18,1446390970538557473080220626978185⟩,⟨0,0,22,1446390970538607048704918749709676⟩])
 (.choose ⟨0,1,4,25,23⟩ [⟨2,5,20,1446390970538607048704918721398154⟩,⟨1,1,24,1446390878660153677194237505963369⟩])))
 (.pay (.excess 48
 (.choose ⟨0,1,3,30,30⟩ [⟨1,5,18,1446390970538607048704918749709676⟩,⟨0,0,20,1446390878660153677194237505963369⟩])
 (.choose ⟨0,1,5,25,22⟩ [⟨1,1,20,1446390878660153677194237505963369⟩]))))))
 (.pay (.excess 48
 (.choose ⟨0,1,3,30,30⟩ [⟨0,0,18,1446390878660153677194237536372073⟩])
 (.choose ⟨0,1,4,25,24⟩ [⟨1,1,20,1446390878660153677194237536372073⟩]))))))
 (.cut 1 41
 (.pay (.excess 38
 (.choose ⟨0,1,3,29,29⟩ [⟨1,5,18,1516650807617362446744883090095752610425⟩,⟨0,3,22,1516650807617362447903569202224999433561⟩,⟨0,0,28,1516650807617362447903569202224999433604⟩])
 (.choose ⟨0,1,5,25,25⟩ [⟨2,5,20,1516650807617362446744883090095752610425⟩,⟨1,4,22,1516650807617362447903569202224999433561⟩,⟨1,1,26,1516650807617362447903569202224999433604⟩])))
 (.cut 2 138
 (.cut 1 45
 (.pay (.excess 40
 (.choose ⟨0,4,1,41,41⟩ [⟨1,4,22,1516650807617401133566690358506009134425⟩,⟨0,0,24,1516650881141135946803995645314795046283⟩])
 (.choose ⟨0,1,1,28,28⟩ [⟨3,5,22,1516650862126376943380554622864246965593⟩,⟨2,4,24,1516650881141135946803995645314795046283⟩,⟨0,0,26,1516650881141139573581454893823271372027⟩])))
 (.cut 1 49
 (.pay (.excess 46
 (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,1516650917902971921351338712981597848906⟩])
 (.choose ⟨0,1,3,25,25⟩ [⟨1,1,20,1516650917902971921351338712981597848906⟩])))
 (.pay (.excess 46
 (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,1516650917902971921351338712981597848906⟩])
 (.pop 36
 (.excess 48
 (.choose ⟨0,1,3,25,25⟩ [⟨1,1,20,1774712382910368094857201724687690⟩])
 (.choose ⟨0,1,5,25,22⟩ [⟨2,2,20,1774712382910368094857201724687690⟩,⟨1,1,34,1774712532817173186702148494165388⟩]))
 (.choose ⟨0,1,3,25,25⟩ [⟨2,3,20,1516650917902971921351338712981748843850⟩,⟨1,1,30,1516650935650080324550009967063449208206⟩]))))))
 (.cut 1 49
 (.pay (.excess 46
 (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,1516650917902971921447031197864088831306⟩])
 (.choose ⟨0,1,4,25,25⟩ [⟨1,1,20,1516650917902971921447031197864088831306⟩])))
 (.pay (.choose ⟨0,1,3,29,29⟩ [⟨1,4,18,1516650935650080324550009969262595147152⟩,⟨0,0,24,1516650935650247156405350510656275613074⟩]))))))))

private theorem proofrrrlrr : Covers startrrrlrr :=
  Surge.covers (g := trialrrrlrr) Level1.valid (by decide +kernel)

private theorem proofrrrlr : Covers startrrrlr :=
  Surge.join 1 40 proofrrrlrl proofrrrlrr (by decide +kernel)

private theorem proofrrrl : Covers startrrrl :=
  Surge.join 3 7 proofrrrll proofrrrlr (by decide +kernel)

private def startrrrr : Start := ⟨23,42,30,51,163,210,7,42⟩

private def trialrrrr : Guide :=
  (.cut 1 39
 (.pay (.excess 36
 (.choose ⟨0,1,5,30,30⟩ [⟨0,0,18,315028699427923018320509858685740122745⟩])
 (.choose ⟨0,1,5,26,26⟩ [⟨1,1,18,315028699427923018320509858685740122745⟩,⟨0,0,36,315028699427805752353445712127728813424⟩])))
 (.cut 1 47
 (.pay (.excess 44
 (.choose ⟨0,1,5,30,30⟩ [⟨0,0,18,1516650881141104514695792581429946221936⟩])
 (.choose ⟨0,1,5,25,25⟩ [⟨1,1,20,1516650881141104514695792581429946221936⟩])))
 (.cut 3 35
 (.pay (.excess 46
 (.choose ⟨0,1,5,30,30⟩ [⟨0,0,18,1516650917902971921447031197864110851461⟩])
 (.pop 35
 (.pop 34
 (.choose ⟨0,1,5,25,23⟩ [⟨1,1,20,1618791508989100970152027736769941⟩])
 (.excess 48
 (.choose ⟨0,1,4,25,25⟩ [⟨1,1,20,1774712382910497222892550518474117⟩])
 (.choose ⟨0,1,5,25,23⟩ [⟨2,4,20,1774712382910497222892550518474117⟩,⟨1,1,28,1774712382910497222892550518474134⟩])))
 (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,1516650935650247156405350506258229100544⟩]))))
 (.pay (.choose ⟨0,1,3,30,30⟩ [⟨0,0,18,1516650935650247156405350506258229101975⟩])))))

private theorem proofrrrr : Covers startrrrr :=
  Surge.covers (g := trialrrrr) Level1.valid (by decide +kernel)

private theorem proofrrr : Covers startrrr :=
  Surge.join 2 162 proofrrrl proofrrrr (by decide +kernel)

private theorem proofrr : Covers startrr :=
  Surge.join 3 6 proofrrl proofrrr (by decide +kernel)

private theorem proofr : Covers startr :=
  Surge.join 1 29 proofrl proofrr (by decide +kernel)

theorem all_covered : Covers first :=
  Surge.join 2 113 proofl proofr (by decide +kernel)

#print axioms all_covered
end Erdos151.Order67.G11Core.Surge
