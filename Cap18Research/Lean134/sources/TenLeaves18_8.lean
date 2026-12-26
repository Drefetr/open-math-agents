import TenAtlas18
namespace Erdos151.Order67.Master.TenReplay
open TenTree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def block241 : Plan :=
  (.reject 650793726480)
theorem ok241 : test tenAtlas 594850165077720454149196218368 664126384113321910307886467073 block241 = true := by decide +kernel

def block242 : Plan :=
  (.fork 4 3
 (.fork 9 2
 (.reject 654820254480)
 (.fork 8 2
 (.reject 654820254480)
 (.fork 7 2
 (.reject 654820254480)
 (.fork 6 2
 (.reject 645729042960)
 (.fork 5 2
 (.reject 654804529680)
 (.fork 4 2
 (.fork 3 2
 (.triangle 3 2 4)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 311169717840)
 (.fork 3 1
 (.fork 2 1
 (.reject 288441330000)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 645729042720)
 (.near 486 4 3)))))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 484 4 3))
 (.near 538 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.near 486 4 3)))))))))))))))))
 (.fork 3 2
 (.reject 645729042960)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 484 4 3))
 (.near 482 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 542 4 3)))))))))))))))))))))
 (.fork 9 2
 (.reject 654820254480)
 (.fork 8 2
 (.reject 654820254480)
 (.fork 7 2
 (.reject 654820254480)
 (.fork 6 2
 (.reject 645729042960)
 (.fork 5 2
 (.reject 654804529680)
 (.fork 4 2
 (.fork 3 2
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 311151900240)
 (.near 486 3 0))))))))
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 311151887955)
 (.near 486 3 0)))))))))
 (.fork 3 1
 (.reject 645729042960)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 538 2 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 538 2 0))))))))))))))
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 311151887955)
 (.near 486 3 0)))))))))
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 645729042720)
 (.near 486 2 1))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.near 486 3 0))))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 538 2 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 538 2 0)))))))))))))))
 (.fork 3 2
 (.reject 645729042960)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 542 5 0)))))))))))))))))))))
theorem ok242 : test tenAtlas 594850155642219867611655569408 664126393558054876184615847937 block242 = true := by decide +kernel

def block243 : Plan :=
  (.fork 9 2
 (.reject 654820254480)
 (.fork 8 2
 (.reject 654820254480)
 (.fork 7 2
 (.reject 654820254480)
 (.fork 6 2
 (.fork 5 2
 (.reject 654820254480)
 (.fork 4 2
 (.reject 311169738000)
 (.fork 3 2
 (.triangle 3 2 6)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.triangle 3 1 6)
 (.fork 2 1
 (.triangle 2 1 6)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 451811510100)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 4)
 (.fork 2 0
 (.fork 1 0
 (.profile 242487530640 778)
 (.tiny 1))
 (.fork 1 0
 (.reject 654820258080)
 (.tiny 2))))
 (.near 430 9 6))
 (.near 542 4 3))))))))))
 (.fork 5 1
 (.fork 4 1
 (.fork 3 1
 (.triangle 3 1 4)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.fork 4 0
 (.reject 654804521010)
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 5)
 (.profile 353152472580 353))
 (.fork 1 0
 (.triangle 1 0 5)
 (.profile 353152472580 347)))
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 5)
 (.profile 637350741810 158))
 (.fork 1 0
 (.triangle 1 0 5)
 (.tiny 0)))))
 (.fork 4 0
 (.reject 311168688210)
 (.fork 3 0
 (.reject 311137227360)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.tiny 0))
 (.fork 1 0
 (.reject 311137227360)
 (.tiny 0))))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.fork 4 0
 (.reject 654804521010)
 (.fork 3 0
 (.reject 654804521010)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 5)
 (.profile 637100328720 148))
 (.fork 1 0
 (.triangle 1 0 5)
 (.tiny 2)))))
 (.fork 4 0
 (.reject 311168688210)
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.reject 311168688210)
 (.profile 637101311760 157))
 (.fork 1 0
 (.reject 311168688210)
 (.tiny 2)))
 (.fork 2 0
 (.fork 1 0
 (.profile 108487792755 361)
 (.tiny 0))
 (.fork 1 0
 (.tiny 2)
 (.tiny 2))))))))))))
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 232263948405)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 428 9 6))
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 428 9 6)))))
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 4)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.profile 108213597540 74))
 (.near 594 9 6)))
 (.fork 3 0
 (.reject 232263948405)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 428 9 6))
 (.near 594 9 6)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.fork 2 0
 (.reject 654820258305)
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 488 6 3)))
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 428 9 6))
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 488 6 3)))))
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 4)
 (.near 534 6 3))
 (.fork 3 0
 (.fork 2 0
 (.reject 231996561525)
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 488 6 3)))
 (.near 534 6 3)))))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 428 9 6))
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 428 9 6)))))
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 4)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.profile 430190392065 36))
 (.near 594 9 6)))
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 428 9 6))
 (.fork 1 0
 (.profile 417576997380 51)
 (.near 428 9 6)))
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 428 9 6))
 (.near 594 9 6)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.reject 654820258305)
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 480 4 3)))))
 (.near 542 4 3)))))))))
 (.fork 4 1
 (.fork 3 1
 (.triangle 3 1 4)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 311168688210)
 (.fork 3 0
 (.reject 311168688165)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 532 6 3))
 (.near 482 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 311168688210)
 (.near 430 9 6)))))))))
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 232263948405)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 428 9 6))
 (.near 482 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.fork 2 0
 (.reject 654820258305)
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 488 6 3)))
 (.near 534 6 3)))))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 532 6 3))
 (.near 482 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 542 4 3)))))))))))))))))
 (.fork 5 2
 (.fork 4 2
 (.fork 3 2
 (.triangle 3 2 4)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654804525840)
 (.fork 4 1
 (.reject 311169738000)
 (.fork 3 1
 (.reject 311169738000)
 (.fork 2 1
 (.reject 654804525840)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.reject 654820258305)
 (.fork 1 0
 (.tiny 1)
 (.tiny 1)))))))))))))))))))
 (.fork 3 2
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 5)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 352606972020)
 (.fork 4 0
 (.reject 311167640145)
 (.fork 3 0
 (.reject 233036617845)
 (.near 534 6 3)))))))))
 (.fork 2 1
 (.triangle 2 1 5)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.triangle 2 0 5)
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 424 9 6)))))
 (.fork 4 0
 (.reject 311167640145)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 3)
 (.fork 1 0
 (.profile 314360492130 369)
 (.near 424 9 6)))
 (.near 534 6 3)))))))))))
 (.fork 4 1
 (.reject 311168688720)
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 3)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 233036617845)
 (.near 534 6 3)))))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 532 6 3))
 (.near 426 9 6)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.near 534 6 3))))))))))))))))
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.triangle 2 1 5)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.triangle 2 0 5)
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 480 4 3)))))
 (.near 542 4 3)))))))))
 (.fork 4 1
 (.fork 3 1
 (.triangle 3 1 4)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 311168688720)
 (.fork 3 0
 (.reject 311168688720)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 532 6 3))
 (.near 482 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 311168688210)
 (.fork 3 0
 (.reject 311168688210)
 (.fork 2 0
 (.fork 1 0
 (.profile 245418718800 37)
 (.near 532 6 3))
 (.near 482 4 3)))))))))))
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 540 4 3))
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 540 4 3)))
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 540 4 3))
 (.near 482 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.fork 2 0
 (.reject 654820258305)
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 424 9 6)))
 (.near 534 6 3)))))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 532 6 3))
 (.near 482 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 542 4 3))))))))))))))))
 (.fork 4 2
 (.fork 3 2
 (.triangle 3 2 4)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 311169738000)
 (.fork 3 1
 (.reject 311169738000)
 (.fork 2 1
 (.reject 311169738000)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.near 430 9 6))))))))))))))))
 (.fork 3 2
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 3)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 233036617845)
 (.near 486 4 3)))))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 484 4 3))
 (.near 426 9 6)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.near 486 4 3))))))))))))))))
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 484 4 3))
 (.near 482 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 542 4 3)))))))))))))))))))))
theorem ok243 : test tenAtlas 594850155642210869191313981440 664126393558063883418230327297 block243 = true := by decide +kernel

def block244 : Plan :=
  (.fork 9 2
 (.reject 654820254480)
 (.fork 8 2
 (.reject 654820254480)
 (.fork 7 2
 (.reject 654820254480)
 (.fork 6 2
 (.fork 5 2
 (.reject 654820254480)
 (.fork 4 2
 (.reject 654820254480)
 (.fork 3 2
 (.triangle 3 2 6)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.triangle 3 1 6)
 (.fork 2 1
 (.triangle 2 1 6)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 451811510100)
 (.near 542 5 0)))))))))
 (.fork 5 1
 (.fork 4 1
 (.reject 654804521760)
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 428 9 6))
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 428 9 6)))
 (.fork 2 0
 (.reject 654820254480)
 (.near 482 5 1))))
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 540 5 1))
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 540 5 1)))
 (.fork 2 0
 (.reject 654820254480)
 (.near 594 9 6)))
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 428 9 6))
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 428 9 6)))
 (.fork 2 0
 (.reject 654820254480)
 (.near 450 9 5)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654804521010)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 428 9 6))
 (.near 482 5 1))))
 (.near 542 3 1)))))))
 (.fork 2 1
 (.reject 654820254480)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 542 5 0))))))))
 (.fork 4 1
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0)))))))
 (.fork 2 1
 (.reject 654820254480)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0))))))))
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0)))))))
 (.fork 2 1
 (.reject 654820254480)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 542 5 0))))))))))))))))
 (.fork 5 2
 (.fork 4 2
 (.reject 654804525840)
 (.fork 3 2
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654804525840)
 (.fork 4 1
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 3)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.fork 3 0
 (.reject 311134074450)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 4)
 (.near 540 3 2))
 (.fork 1 0
 (.triangle 1 0 4)
 (.near 536 5 2))))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 3)
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 536 5 2)))
 (.near 454 9 5)))))))))
 (.fork 2 1
 (.reject 654804525840)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.reject 654820258305)
 (.fork 1 0
 (.triangle 1 0 4)
 (.near 536 5 2))))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 3)
 (.near 426 9 6))
 (.near 454 9 5))))))))))
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 3)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 3)
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 424 9 6)))
 (.near 454 9 5)))))))))
 (.fork 2 1
 (.reject 654804525840)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 542 3 2))))))))))))))
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654804525840)
 (.fork 4 1
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0)))))))
 (.fork 2 1
 (.reject 654804525840)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0))))))))
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0)))))))
 (.fork 2 1
 (.reject 654804525840)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 542 5 0)))))))))))))))
 (.fork 4 2
 (.fork 3 2
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.fork 3 1
 (.reject 311151900240)
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 311151900240)
 (.near 486 3 0)))))))))
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 3)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.near 486 3 0))))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 538 2 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 538 2 0))))))))))))))
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 311151887955)
 (.near 486 3 0)))))))))
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 428 9 6))
 (.near 538 3 1))
 (.near 486 2 1))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.near 486 3 0))))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 538 2 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 538 2 0)))))))))))))))
 (.fork 3 2
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 3)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.near 486 3 0))))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 538 2 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 538 2 0))))))))))))))
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 542 5 0))))))))))))))))))))
theorem ok244 : test tenAtlas 594850155642210860378041090048 664126393558063892231503218689 block244 = true := by decide +kernel

def block247 : Plan :=
  (.fork 5 3
 (.reject 654804529680)
 (.fork 4 3
 (.fork 9 2
 (.reject 654820254480)
 (.fork 8 2
 (.reject 654820254480)
 (.fork 7 2
 (.reject 654820254480)
 (.fork 6 2
 (.reject 654820254480)
 (.fork 5 2
 (.reject 654820254480)
 (.fork 4 2
 (.fork 3 2
 (.triangle 3 2 4)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 311169738000)
 (.fork 3 1
 (.reject 311169738000)
 (.fork 2 1
 (.reject 654820254480)
 (.fork 9 0
 (.reject 654820258305)
 (.near 494 4 0)))))))))))
 (.fork 3 2
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 3)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 534 3 0)))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.near 490 2 0)))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 534 3 0))))))))))))))
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.near 492 1 0)))))))
 (.fork 9 0
 (.reject 654820258305)
 (.near 494 4 0)))))))))))))))))
 (.fork 9 2
 (.reject 654820254480)
 (.fork 8 2
 (.reject 654820254480)
 (.fork 7 2
 (.reject 654820254480)
 (.fork 6 2
 (.reject 654820254480)
 (.fork 5 2
 (.reject 654820254480)
 (.fork 4 2
 (.reject 654820254480)
 (.fork 3 2
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 3)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 534 3 0)))))))
 (.fork 2 1
 (.reject 654820254480)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 538 2 0))))))))))))))
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.reject 654820254480)
 (.fork 9 0
 (.reject 654820258305)
 (.near 494 4 0)))))))))))))))))))
theorem ok247 : test tenAtlas 594850155632987488272466837504 664126393567278248290190100481 block247 = true := by decide +kernel

def block254 : Plan :=
  (.reject 654568600080)
theorem ok254 : test tenAtlas 594850136761968230498851356672 654213211263483158441396013057 block254 = true := by decide +kernel

def block255 : Plan :=
  (.reject 654804529680)
theorem ok255 : test tenAtlas 594850136743539465639279198208 654213211281929972883849742337 block255 = true := by decide +kernel

def block256 : Plan :=
  (.reject 654820196880)
theorem ok256 : test tenAtlas 604753657057804458805346435072 654213211281948022466731313153 block256 = true := by decide +kernel

def block257 : Plan :=
  (.reject 654820196880)
theorem ok257 : test tenAtlas 594859817594811299241402564608 664116731596231065215680120833 block257 = true := by decide +kernel

def block258 : Plan :=
  (.reject 654820196880)
theorem ok258 : test tenAtlas 594859808159301705470247436288 664116741040964031092409501697 block258 = true := by decide +kernel

def block259 : Plan :=
  (.reject 654820196880)
theorem ok259 : test tenAtlas 594859808150087340598287663104 664116741050187403197983754241 block259 = true := by decide +kernel

def block260 : Plan :=
  (.triangle 4 3 8)
theorem ok260 : test tenAtlas 594859808150078342177946075136 664116741050196410431598233601 block260 = true := by decide +kernel

def block261 : Plan :=
  (.reject 654820254480)
theorem ok261 : test tenAtlas 599811568307219854464806551552 664116741050196419244871124993 block261 = true := by decide +kernel

def block262 : Plan :=
  (.fork 7 2
 (.reject 654820254480)
 (.fork 6 2
 (.reject 654820254480)
 (.fork 5 2
 (.reject 654820254480)
 (.fork 4 2
 (.triangle 4 2 8)
 (.fork 3 2
 (.triangle 3 2 8)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 589537174800)
 (.fork 7 1
 (.fork 6 1
 (.reject 650793534240)
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.fork 3 1
 (.reject 589537174800)
 (.fork 2 1
 (.reject 654820254480)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.reject 654820258305)
 (.fork 1 0
 (.triangle 1 0 7)
 (.near 496 8 4))))
 (.fork 3 0
 (.fork 2 0
 (.reject 654820196865)
 (.fork 1 0
 (.triangle 1 0 7)
 (.near 668 9 7)))
 (.fork 2 0
 (.reject 654820254480)
 (.near 482 7 1))))))
 (.fork 6 0
 (.fork 5 0
 (.reject 654568600065)
 (.fork 4 0
 (.reject 589537174800)
 (.fork 3 0
 (.fork 2 0
 (.reject 654568538625)
 (.fork 1 0
 (.tiny 5)
 (.near 252 9 8)))
 (.fork 2 0
 (.reject 654820254480)
 (.near 354 9 7)))))
 (.fork 5 0
 (.reject 654804529680)
 (.near 542 4 1))))))))
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.reject 654820254480)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 542 7 0)))
 (.fork 6 0
 (.fork 5 0
 (.reject 654568600065)
 (.near 542 6 0))
 (.near 542 5 0))))))))))
 (.fork 6 1
 (.reject 654568600080)
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.reject 589537174800)
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.reject 654820254480)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.near 254 9 8))))))))))))))))
theorem ok262 : test tenAtlas 594864643853356791881640443904 669068501207337940345004492801 block262 = true := by decide +kernel

def block263 : Plan :=
  (.fork 6 2
 (.reject 650793599760)
 (.fork 5 2
 (.reject 654804529680)
 (.fork 4 2
 (.fork 3 2
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 7)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 650793587760)
 (.fork 6 0
 (.fork 5 0
 (.reject 654568599585)
 (.fork 4 0
 (.reject 309791897445)
 (.fork 3 0
 (.reject 654820196880)
 (.near 358 9 7))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 309791897445)
 (.fork 3 0
 (.reject 654820196880)
 (.near 774 9 8)))))))))
 (.fork 2 1
 (.triangle 2 1 7)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 650793587760)
 (.fork 6 0
 (.fork 5 0
 (.reject 654568599585)
 (.fork 4 0
 (.reject 309791897445)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 3)
 (.fork 1 0
 (.tiny 5)
 (.near 248 9 8)))
 (.near 358 9 7))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 309791897445)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 3)
 (.fork 1 0
 (.tiny 6)
 (.near 664 9 7)))
 (.near 774 9 8))))))))))
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.triangle 2 1 7)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 650793586755)
 (.fork 6 0
 (.fork 5 0
 (.reject 654568599585)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 4)
 (.fork 1 0
 (.reject 18842425170)
 (.near 248 9 8)))
 (.fork 2 0
 (.triangle 2 0 4)
 (.fork 1 0
 (.tiny 5)
 (.near 248 9 8))))
 (.fork 3 0
 (.reject 654820196880)
 (.near 358 9 7))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 4)
 (.near 538 7 2))
 (.fork 2 0
 (.triangle 2 0 4)
 (.near 538 7 2)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 774 9 8)))))))))))))
 (.fork 6 1
 (.fork 5 1
 (.reject 654568599840)
 (.fork 4 1
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654568599840)
 (.fork 5 0
 (.fork 4 0
 (.reject 309791897445)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.reject 156548765265)
 (.fork 1 0
 (.reject 654568599840)
 (.near 248 9 8)))))
 (.fork 4 0
 (.reject 309791897445)
 (.fork 3 0
 (.reject 654820196880)
 (.near 774 9 8)))))))))
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 646515328050)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 3)
 (.fork 1 0
 (.triangle 1 0 6)
 (.near 248 9 8)))
 (.fork 2 0
 (.reject 156548765265)
 (.fork 1 0
 (.triangle 1 0 6)
 (.near 248 9 8))))))
 (.fork 5 0
 (.fork 4 0
 (.reject 309791897445)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 3)
 (.fork 1 0
 (.profile 558770894400 341)
 (.near 248 9 8)))
 (.fork 2 0
 (.reject 156548765265)
 (.fork 1 0
 (.profile 558503510865 197)
 (.near 248 9 8)))))
 (.fork 4 0
 (.reject 309791897445)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 3)
 (.fork 1 0
 (.tiny 5)
 (.near 248 9 8)))
 (.near 774 9 8))))))))))
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.reject 156549813840)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.reject 654820258305)
 (.fork 1 0
 (.triangle 1 0 6)
 (.near 248 9 8))))))
 (.fork 5 0
 (.fork 4 0
 (.reject 654804529665)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.reject 654804529665)
 (.fork 1 0
 (.profile 558770897760 151)
 (.near 248 9 8)))))
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 4)
 (.near 538 7 2))
 (.fork 2 0
 (.triangle 2 0 4)
 (.near 538 7 2)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 774 9 8))))))))))))
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 309791897445)
 (.fork 3 0
 (.reject 654820196880)
 (.near 774 9 8)))))))))
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 309791897445)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 3)
 (.fork 1 0
 (.tiny 6)
 (.near 536 7 2)))
 (.near 774 9 8))))))))))
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.reject 156549813840)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.near 774 9 8))))))))))))))))
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 650793587760)
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 7)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 650793587760)
 (.fork 6 0
 (.fork 5 0
 (.reject 654568599585)
 (.fork 4 0
 (.fork 3 0
 (.reject 654568599585)
 (.fork 2 0
 (.triangle 2 0 4)
 (.fork 1 0
 (.tiny 5)
 (.near 248 9 8))))
 (.fork 3 0
 (.reject 654820196640)
 (.near 358 9 7))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 4)
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 664 9 7)))
 (.fork 2 0
 (.triangle 2 0 4)
 (.fork 1 0
 (.tiny 6)
 (.near 664 9 7))))
 (.fork 3 0
 (.reject 654820196640)
 (.near 774 9 8)))))))))
 (.fork 2 1
 (.triangle 2 1 7)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 650793587760)
 (.fork 6 0
 (.fork 5 0
 (.reject 654568599585)
 (.fork 4 0
 (.fork 3 0
 (.reject 654568599585)
 (.fork 2 0
 (.triangle 2 0 4)
 (.fork 1 0
 (.tiny 5)
 (.near 496 8 4))))
 (.fork 3 0
 (.fork 2 0
 (.reject 650793587760)
 (.fork 1 0
 (.tiny 5)
 (.near 248 9 8)))
 (.near 358 9 7))))
 (.fork 5 0
 (.reject 654804529680)
 (.near 542 4 2)))))))))))
 (.fork 6 1
 (.fork 5 1
 (.reject 654568599840)
 (.fork 4 1
 (.fork 3 1
 (.reject 654568599840)
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654568599840)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.reject 654804529665)
 (.fork 2 0
 (.triangle 2 0 4)
 (.fork 1 0
 (.triangle 1 0 4)
 (.near 496 8 4))))
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.reject 9983969670)
 (.profile 554209527090 337))
 (.fork 1 0
 (.reject 654568599840)
 (.near 248 9 8)))
 (.fork 2 0
 (.fork 1 0
 (.tiny 3)
 (.tiny 3))
 (.fork 1 0
 (.reject 654568599840)
 (.near 496 8 4)))))
 (.fork 4 0
 (.fork 3 0
 (.reject 309791897445)
 (.fork 2 0
 (.triangle 2 0 4)
 (.fork 1 0
 (.triangle 1 0 4)
 (.near 496 8 4))))
 (.near 526 8 4)))))))))
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654568538400)
 (.fork 5 0
 (.fork 4 0
 (.reject 654804529665)
 (.fork 3 0
 (.reject 654568538400)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.profile 498276389505 751))
 (.fork 1 0
 (.reject 654568538400)
 (.tiny 0)))))
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 4)
 (.fork 1 0
 (.triangle 1 0 3)
 (.tiny 5)))
 (.fork 2 0
 (.triangle 2 0 4)
 (.fork 1 0
 (.reject 78970833285)
 (.tiny 5))))
 (.fork 3 0
 (.reject 654568538400)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.tiny 5))
 (.fork 1 0
 (.reject 654568538400)
 (.tiny 5))))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654568538400)
 (.fork 5 0
 (.fork 4 0
 (.reject 654804529665)
 (.fork 3 0
 (.reject 654568538400)
 (.fork 2 0
 (.fork 1 0
 (.profile 556500531045 373)
 (.profile 628545054465 178))
 (.fork 1 0
 (.reject 654568538400)
 (.near 248 9 8)))))
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 4)
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 248 9 8)))
 (.fork 2 0
 (.triangle 2 0 4)
 (.fork 1 0
 (.tiny 5)
 (.near 248 9 8))))
 (.fork 3 0
 (.reject 654568538400)
 (.near 774 9 8)))))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.reject 646263669315)
 (.fork 1 0
 (.triangle 1 0 6)
 (.near 356 9 7))))))
 (.fork 5 0
 (.fork 4 0
 (.reject 654804529665)
 (.fork 3 0
 (.reject 654804529665)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 356 9 7))
 (.fork 1 0
 (.tiny 3)
 (.near 356 9 7)))))
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 4)
 (.near 538 7 2))
 (.fork 2 0
 (.triangle 2 0 4)
 (.near 538 7 2)))
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.tiny 5))
 (.near 538 7 2))
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 356 9 7))
 (.near 538 7 2)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.reject 654820258305)
 (.fork 1 0
 (.triangle 1 0 6)
 (.near 480 4 2))))))
 (.fork 5 0
 (.fork 4 0
 (.reject 654804529665)
 (.fork 3 0
 (.reject 654804529665)
 (.fork 2 0
 (.reject 654804529665)
 (.fork 1 0
 (.tiny 3)
 (.near 480 4 2)))))
 (.near 542 4 2))))))))))
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 309791897445)
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 540 4 2))
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 536 7 2)))
 (.near 774 9 8)))))))))
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.triangle 2 0 4)
 (.fork 1 0
 (.triangle 1 0 4)
 (.near 496 8 4))))
 (.near 526 8 4)))))))))
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.fork 2 0
 (.reject 143680313445)
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 524 8 4)))
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 524 8 4))
 (.near 482 4 2)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.fork 2 0
 (.reject 654820258305)
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 536 7 2)))
 (.near 774 9 8)))))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 772 9 8))
 (.near 482 4 2)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 542 4 2)))))))))))))))
 (.fork 3 2
 (.reject 654820196880)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.triangle 2 1 7)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 650793587760)
 (.fork 6 0
 (.fork 5 0
 (.reject 654568599585)
 (.near 542 6 0))
 (.near 542 5 0))))))))))
 (.fork 6 1
 (.fork 5 1
 (.reject 654568599840)
 (.fork 4 1
 (.reject 654568599840)
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654568599840)
 (.fork 5 0
 (.fork 4 0
 (.reject 654804529665)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 356 9 7))
 (.near 418 9 6))))
 (.near 542 2 1))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654568599840)
 (.near 542 5 0)))))))))
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0)))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0))))))))
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 542 5 0)))))))))))))))))
theorem ok263 : test tenAtlas 594859812872444816234452615168 669073336910616398861971752961 block263 = true := by decide +kernel

def block264 : Plan :=
  (.fork 6 2
 (.reject 654568600080)
 (.fork 5 2
 (.reject 654804529680)
 (.fork 4 2
 (.fork 3 2
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 309791897445)
 (.near 486 3 0))))))))
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 309791897445)
 (.near 486 3 0)))))))))
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 538 2 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 538 2 0))))))))))))))
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.fork 3 0
 (.reject 654820258305)
 (.near 486 4 0))
 (.near 486 3 0)))))))))
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820196640)
 (.near 486 2 1))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.near 486 3 0))))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 538 2 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 538 2 0)))))))))))))))
 (.fork 3 2
 (.reject 654820196880)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.near 254 9 8)))))))))))))))
theorem ok264 : test tenAtlas 594859808150078333364673183744 669073341632982881731751184385 block264 = true := by decide +kernel

def block272 : Plan :=
  (.fork 6 3
 (.reject 650793665040)
 (.fork 5 3
 (.reject 654804529680)
 (.fork 4 3
 (.fork 9 2
 (.reject 654820254480)
 (.fork 8 2
 (.reject 654820254480)
 (.fork 7 2
 (.reject 650793665040)
 (.fork 6 2
 (.fork 5 2
 (.reject 654568596240)
 (.fork 4 2
 (.fork 3 2
 (.triangle 3 2 4)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654568596240)
 (.fork 5 1
 (.fork 4 1
 (.fork 3 1
 (.triangle 3 1 4)
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654804529440)
 (.fork 4 0
 (.reject 310078174800)
 (.near 526 8 4)))))))))
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 650777936160)
 (.fork 4 0
 (.reject 310077126165)
 (.fork 3 0
 (.reject 650777936160)
 (.fork 2 0
 (.reject 654568596240)
 (.fork 1 0
 (.reject 650777936160)
 (.tiny 0))))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 650777936160)
 (.fork 4 0
 (.reject 310077126165)
 (.fork 3 0
 (.reject 650777936160)
 (.fork 2 0
 (.fork 1 0
 (.profile 314371827825 47)
 (.tiny 0))
 (.fork 1 0
 (.reject 650777936160)
 (.tiny 0)))))))))))
 (.fork 2 1
 (.reject 654568596240)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 642221409330)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 4)
 (.fork 2 0
 (.triangle 2 0 4)
 (.fork 1 0
 (.profile 486027580260 97)
 (.near 240 9 8))))
 (.near 526 8 4))))))))))
 (.fork 4 1
 (.fork 3 1
 (.triangle 3 1 4)
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 310078174800)
 (.near 526 8 4)))))))))
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 237314343525)
 (.fork 2 0
 (.reject 654568596240)
 (.near 242 9 8)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 237314343525)
 (.fork 2 0
 (.fork 1 0
 (.tiny 5)
 (.near 524 8 4))
 (.near 242 9 8))))))))))
 (.fork 2 1
 (.reject 654568596240)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.near 526 8 4))))))))))))))))
 (.fork 3 2
 (.reject 650793665040)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 646515397680)
 (.fork 5 1
 (.fork 4 1
 (.reject 654804529440)
 (.fork 3 1
 (.reject 654804529440)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654804529440)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 4)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.profile 245149108050 48))
 (.fork 1 0
 (.reject 654804529440)
 (.tiny 0))))
 (.fork 3 0
 (.reject 650793665040)
 (.fork 2 0
 (.reject 645728965680)
 (.fork 1 0
 (.reject 654804529440)
 (.tiny 0))))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654804529440)
 (.near 542 4 3)))))))))
 (.fork 4 1
 (.fork 3 1
 (.triangle 3 1 4)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 4)
 (.fork 2 0
 (.reject 310060348005)
 (.fork 1 0
 (.triangle 1 0 4)
 (.near 532 7 3))))
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 540 4 3))
 (.near 362 9 7))
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 532 7 3))
 (.near 482 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 4)
 (.fork 2 0
 (.reject 654820258305)
 (.fork 1 0
 (.triangle 1 0 4)
 (.near 240 9 8))))
 (.near 526 8 4)))))))))
 (.fork 3 1
 (.reject 650793665040)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 532 7 3))
 (.near 482 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 542 4 3)))))))))))))))))
 (.fork 5 2
 (.reject 654804529680)
 (.fork 4 2
 (.fork 3 2
 (.triangle 3 2 4)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.fork 3 1
 (.triangle 3 1 4)
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 310078174800)
 (.near 526 8 4)))))))))
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 650793664800)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 524 8 4))
 (.near 530 7 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 650793664800)
 (.near 486 4 3)))))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 484 4 3))
 (.near 530 7 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.near 526 8 4))))))))))))))))
 (.fork 3 2
 (.reject 650793665040)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 484 4 3))
 (.near 482 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 542 4 3)))))))))))))))))))))
 (.fork 9 2
 (.reject 654820254480)
 (.fork 8 2
 (.reject 654820254480)
 (.fork 7 2
 (.reject 650793665040)
 (.fork 6 2
 (.fork 5 2
 (.reject 654568596240)
 (.fork 4 2
 (.reject 654568596240)
 (.fork 3 2
 (.reject 650793665040)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654568596240)
 (.fork 5 1
 (.fork 4 1
 (.reject 654804529440)
 (.fork 3 1
 (.reject 654804529440)
 (.fork 2 1
 (.reject 654568596240)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 542 5 0))))))))
 (.fork 4 1
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0)))))))
 (.fork 2 1
 (.reject 654568596240)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0))))))))
 (.fork 3 1
 (.reject 650793665040)
 (.fork 2 1
 (.reject 654568596240)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 542 5 0))))))))))))))))
 (.fork 5 2
 (.reject 654804529680)
 (.fork 4 2
 (.fork 3 2
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 309791897445)
 (.near 486 3 0))))))))
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.fork 3 0
 (.reject 654820258305)
 (.near 486 4 0))
 (.near 486 3 0)))))))))
 (.fork 3 1
 (.reject 650793665040)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 538 2 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 538 2 0))))))))))))))
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.fork 3 0
 (.reject 654820258305)
 (.near 486 4 0))
 (.near 486 3 0)))))))))
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 650793664800)
 (.near 486 2 1))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.near 486 3 0))))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 538 2 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 538 2 0)))))))))))))))
 (.fork 3 2
 (.reject 650793665040)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 540 1 0))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 542 5 0)))))))))))))))))))))))
theorem ok272 : test tenAtlas 594850146188254381933127008256 664126403002787982523955677185 block272 = true := by decide +kernel

def block273 : Plan :=
  (.fork 6 3
 (.reject 654568600080)
 (.fork 5 3
 (.reject 654804529680)
 (.fork 4 3
 (.fork 9 2
 (.reject 654820254480)
 (.fork 8 2
 (.reject 654820254480)
 (.fork 7 2
 (.reject 654820254480)
 (.fork 6 2
 (.reject 654820254480)
 (.fork 5 2
 (.reject 654820254480)
 (.fork 4 2
 (.fork 3 2
 (.triangle 3 2 4)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.fork 3 1
 (.triangle 3 1 4)
 (.fork 2 1
 (.triangle 2 1 4)
 (.fork 9 0
 (.reject 654820258305)
 (.near 494 4 0))))
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.near 492 1 0)))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.near 492 1 0))))))))
 (.fork 2 1
 (.reject 654820254480)
 (.fork 9 0
 (.reject 654820258305)
 (.near 494 4 0)))))))))))
 (.fork 3 2
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 3)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 534 3 0)))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.near 490 2 0)))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 534 3 0))))))))))))))
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.near 492 1 0)))))))
 (.fork 9 0
 (.reject 654820258305)
 (.near 494 4 0)))))))))))))))))
 (.fork 9 2
 (.reject 654820254480)
 (.fork 8 2
 (.reject 654820254480)
 (.fork 7 2
 (.reject 654820254480)
 (.fork 6 2
 (.reject 654820254480)
 (.fork 5 2
 (.reject 654820254480)
 (.fork 4 2
 (.reject 654820254480)
 (.fork 3 2
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 3)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 534 3 0)))))))
 (.fork 2 1
 (.reject 654820254480)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.near 538 2 0))))))))))))))
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.reject 654820254480)
 (.fork 9 0
 (.reject 654820258305)
 (.near 494 4 0))))))))))))))))))))
theorem ok273 : test tenAtlas 594850136743521416056397627392 664126412447520948400685058049 block273 = true := by decide +kernel


end Erdos151.Order67.Master.TenReplay
