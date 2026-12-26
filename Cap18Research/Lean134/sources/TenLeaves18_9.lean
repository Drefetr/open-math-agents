import TenAtlas18
namespace Erdos151.Order67.Master.TenReplay
open TenTree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def block280 : Plan :=
  (.fork 7 4
 (.reject 650793726480)
 (.fork 6 4
 (.reject 654568600080)
 (.fork 5 4
 (.reject 654804529680)
 (.fork 9 3
 (.reject 654820196880)
 (.fork 8 3
 (.reject 654820196880)
 (.fork 7 3
 (.reject 654820196880)
 (.fork 6 3
 (.reject 654820196880)
 (.fork 5 3
 (.reject 654820196880)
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
 (.near 524 1 0)))))))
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
 (.near 524 1 0))))))))
 (.fork 2 1
 (.reject 654820254480)
 (.fork 9 0
 (.reject 654820258305)
 (.near 494 4 0)))))))))))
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
 (.fork 4 0
 (.reject 654820258305)
 (.near 524 1 0)))))))
 (.fork 9 0
 (.reject 654820258305)
 (.near 502 3 0)))))))))))))))))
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
 (.reject 654820254480)
 (.near 510 9 0)))))))))))))))))))))))))
theorem ok280 : test tenAtlas 594830793930407300514625617920 654232535187131201767098812417 block280 = true := by decide +kernel

def block286 : Plan :=
  (.reject 654819275280)
theorem ok286 : test tenAtlas 575062476743822740710326534144 673981509560601646029625886721 block286 = true := by decide +kernel

def block287 : Plan :=
  (.fork 6 4
 (.fork 5 4
 (.triangle 5 4 8)
 (.fork 9 3
 (.reject 654820196880)
 (.fork 8 3
 (.reject 589827551760)
 (.fork 7 3
 (.reject 650793726480)
 (.fork 6 3
 (.reject 654568600080)
 (.fork 5 3
 (.reject 589827551760)
 (.fork 4 3
 (.reject 654819275280)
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
 (.near 566 3 0))))))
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
 (.near 570 2 0)))))))))))))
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
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.near 574 6 0))))))))))))))))))))))))))
 (.fork 5 4
 (.triangle 5 4 8)
 (.fork 9 3
 (.reject 654820196880)
 (.fork 8 3
 (.reject 589827551760)
 (.fork 7 3
 (.reject 650793726480)
 (.fork 6 3
 (.fork 5 3
 (.triangle 5 3 6)
 (.fork 4 3
 (.fork 9 2
 (.reject 654820254480)
 (.fork 8 2
 (.reject 654820254480)
 (.fork 7 2
 (.reject 654820254480)
 (.fork 6 2
 (.reject 452366726160)
 (.fork 5 2
 (.reject 589827551760)
 (.fork 4 2
 (.reject 589827551760)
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
 (.reject 233037203280)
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
 (.near 452 4 3))
 (.near 458 6 3)))))))))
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
 (.near 454 4 3))))))))))))))))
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
 (.near 452 4 3))
 (.near 450 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 574 4 3))))))))))))))))))))
 (.fork 9 2
 (.reject 654820254480)
 (.fork 8 2
 (.reject 654820254480)
 (.fork 7 2
 (.reject 654820254480)
 (.fork 6 2
 (.reject 452366726160)
 (.fork 5 2
 (.reject 589827547920)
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
 (.reject 589827547920)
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
 (.near 454 3 0))))))))
 (.fork 2 1
 (.reject 589827547920)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 570 2 0)))))))))))))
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
 (.reject 589827547920)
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
 (.near 460 6 3))
 (.near 570 3 1))
 (.near 454 2 1))))))))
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
 (.near 454 3 0))))))))
 (.fork 2 1
 (.reject 589827547920)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 570 2 0))))))))))))))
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
 (.near 454 3 0))))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 570 2 0)))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 570 2 0)))))))))))))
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
 (.near 572 1 0)))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.near 574 6 0)))))))))))))))))))))
 (.fork 5 3
 (.reject 589827551760)
 (.fork 4 3
 (.reject 589827551760)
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
 (.near 566 3 0))))))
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
 (.near 570 2 0)))))))))))))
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
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.near 574 6 0)))))))))))))))))))))))))))
theorem ok287 : test tenAtlas 555274797817836281119828344832 693788550189168293377965295617 block287 = true := by decide +kernel

def block288 : Plan :=
  (.fork 6 4
 (.reject 654568600080)
 (.fork 5 4
 (.triangle 5 4 8)
 (.fork 9 3
 (.reject 654820196880)
 (.fork 8 3
 (.reject 589823435280)
 (.fork 7 3
 (.fork 6 3
 (.reject 650793665040)
 (.fork 5 3
 (.triangle 5 3 7)
 (.fork 4 3
 (.fork 9 2
 (.reject 654820254480)
 (.fork 8 2
 (.reject 654820254480)
 (.fork 7 2
 (.reject 650793665040)
 (.fork 6 2
 (.fork 5 2
 (.triangle 5 2 6)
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
 (.reject 379946545680)
 (.fork 4 1
 (.reject 310078174800)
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
 (.reject 237314344530)
 (.fork 2 0
 (.reject 654568596240)
 (.near 466 8 4)))))))))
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
 (.reject 237314344530)
 (.fork 2 0
 (.fork 1 0
 (.profile 314911586400 631)
 (.near 556 8 4))
 (.near 466 8 4))))))))))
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
 (.near 558 8 4))))))))))))))))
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
 (.reject 379946545680)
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
 (.reject 310060349010)
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 572 4 3))
 (.near 458 7 3))
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 564 7 3))
 (.near 450 4 3)))))))))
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
 (.reject 310060349010)
 (.near 558 8 4)))))))))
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
 (.near 564 7 3))
 (.near 450 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 574 4 3))))))))))))))))
 (.fork 5 2
 (.reject 379946545680)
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
 (.reject 310078174800)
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
 (.near 460 7 3))
 (.near 466 8 4)))))))))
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
 (.near 454 4 3)))))))))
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
 (.near 452 4 3))
 (.near 466 8 4)))))))))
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
 (.near 462 7 3))))))))))))))))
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
 (.near 452 4 3))
 (.near 450 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 574 4 3))))))))))))))))))))
 (.fork 9 2
 (.reject 654820254480)
 (.fork 8 2
 (.reject 654820254480)
 (.fork 7 2
 (.reject 650793665040)
 (.fork 6 2
 (.fork 5 2
 (.triangle 5 2 6)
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
 (.reject 379946545680)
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
 (.near 572 1 0)))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 572 1 0))))))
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
 (.near 572 1 0)))))))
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
 (.near 574 6 0)))))))))))))))
 (.fork 5 2
 (.reject 379946545680)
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
 (.reject 309791913555)
 (.near 454 3 0))))))))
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
 (.reject 309791913555)
 (.near 454 3 0)))))))))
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
 (.near 570 2 0)))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 570 2 0)))))))))))))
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
 (.reject 309791913555)
 (.near 454 3 0)))))))))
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
 (.near 454 2 1))))))))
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
 (.near 454 3 0))))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 570 2 0)))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 570 2 0))))))))))))))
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
 (.near 572 1 0)))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.near 574 6 0))))))))))))))))))))))
 (.fork 6 3
 (.reject 654568600080)
 (.fork 5 3
 (.reject 379946545680)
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
 (.reject 310078174800)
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
 (.near 460 1 0)))))))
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
 (.near 460 1 0))))))))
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
 (.near 462 4 0)))))))))))))))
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
 (.near 566 3 0))))))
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
 (.near 458 2 0)))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 566 3 0)))))))))))))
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
 (.near 460 1 0)))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 566 3 0))))))))))))))))))))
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
 (.near 566 3 0))))))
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
 (.near 570 2 0)))))))))))))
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
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.near 574 6 0)))))))))))))))))))))))))))
theorem ok288 : test tenAtlas 555274778928370208903759134720 693788569078634365594034505729 block288 = true := by decide +kernel

def block290 : Plan :=
  (.fork 7 4
 (.reject 650793726480)
 (.fork 6 4
 (.reject 654568600080)
 (.fork 5 4
 (.reject 379946545680)
 (.fork 9 3
 (.reject 654820196880)
 (.fork 8 3
 (.reject 654820196880)
 (.fork 7 3
 (.reject 654820196880)
 (.fork 6 3
 (.reject 654820196880)
 (.fork 5 3
 (.reject 654820196880)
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
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 558 4 0)))))))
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
 (.near 460 1 0)))))))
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
 (.near 460 1 0))))))))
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
 (.near 558 4 0))))))))))))))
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
 (.fork 4 0
 (.reject 654820258305)
 (.near 460 1 0)))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 566 3 0))))))))))))))))))))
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
 (.reject 654820254480)
 (.fork 9 0
 (.reject 654820258305)
 (.near 478 5 0))))))))))))))))))))))))))
theorem ok290 : test tenAtlas 555255436115256093361987125248 693807893002282408919737305089 block290 = true := by decide +kernel

def block293 : Plan :=
  (.reject 654819275280)
theorem ok293 : test tenAtlas 575062476706857194968869502976 673981509597567191771082917889 block293 = true := by decide +kernel

def block294 : Plan :=
  (.reject 589827551760)
theorem ok294 : test tenAtlas 555274797780870735378371313664 693788550226133839119422326785 block294 = true := by decide +kernel

def block295 : Plan :=
  (.triangle 5 4 8)
theorem ok295 : test tenAtlas 555274778909869527187637403648 693788569115599911335491536897 block295 = true := by decide +kernel

def block296 : Plan :=
  (.reject 654820196880)
theorem ok296 : test tenAtlas 565178299224134520353704640512 693788569115617960918373107713 block296 = true := by decide +kernel

def block297 : Plan :=
  (.reject 589827551760)
theorem ok297 : test tenAtlas 555284450316408394913031389184 703692089429901003667321915393 block297 = true := by decide +kernel

def block298 : Plan :=
  (.fork 5 3
 (.triangle 5 3 7)
 (.fork 4 3
 (.triangle 4 3 6)
 (.fork 9 2
 (.reject 654820254480)
 (.fork 8 2
 (.reject 654820254480)
 (.fork 7 2
 (.reject 650793665040)
 (.fork 6 2
 (.reject 654567617040)
 (.fork 5 2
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
 (.reject 589827547920)
 (.fork 4 1
 (.reject 654567617040)
 (.fork 3 1
 (.reject 650793665040)
 (.fork 2 1
 (.reject 589827547920)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 570 2 0)))))))))))))
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 589827547920)
 (.fork 4 1
 (.reject 654567617040)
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
 (.reject 237860062530)
 (.near 454 2 1))))))))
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
 (.near 454 3 0))))))))
 (.fork 2 1
 (.reject 589827547920)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 570 2 0))))))))))))))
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
 (.reject 379879253040)
 (.fork 4 1
 (.fork 3 1
 (.reject 654567616800)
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
 (.reject 654567616800)
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 572 5 2))
 (.near 570 4 1))
 (.near 454 2 1))))))))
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
 (.reject 654567616800)
 (.near 454 3 0)))))))))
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
 (.near 570 2 0)))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 570 2 0)))))))))))))))
 (.fork 4 2
 (.reject 654567617040)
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
 (.near 572 1 0)))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.near 574 6 0)))))))))))))))))))))
theorem ok298 : test tenAtlas 555274788363807815587059466240 703701760836457920975597471745 block298 = true := by decide +kernel

def block299 : Plan :=
  (.fork 5 3
 (.triangle 5 3 7)
 (.fork 4 3
 (.fork 9 2
 (.reject 654820254480)
 (.fork 8 2
 (.reject 654820254480)
 (.fork 7 2
 (.reject 521092097040)
 (.fork 6 2
 (.fork 5 2
 (.fork 4 2
 (.triangle 4 2 6)
 (.fork 3 2
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654567613200)
 (.fork 5 1
 (.reject 589827547920)
 (.fork 4 1
 (.reject 654567613200)
 (.fork 3 1
 (.reject 504985969680)
 (.fork 2 1
 (.reject 654567613200)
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
 (.tiny 1))))))))))))))))))
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654567613200)
 (.fork 5 1
 (.reject 589827547920)
 (.fork 4 1
 (.reject 654567613200)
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
 (.reject 237314344530)
 (.fork 2 0
 (.reject 654567613200)
 (.fork 1 0
 (.tiny 0)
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
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 237314344530)
 (.fork 2 0
 (.fork 1 0
 (.profile 498578359170 707)
 (.tiny 1))
 (.fork 1 0
 (.tiny 0)
 (.tiny 1)))))))))))
 (.fork 2 1
 (.reject 654567613200)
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
 (.tiny 1))))))))))))))))))))
 (.fork 4 2
 (.triangle 4 2 6)
 (.fork 3 2
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 452087346480)
 (.fork 5 1
 (.fork 4 1
 (.reject 589827543840)
 (.fork 3 1
 (.reject 503469065760)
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
 (.reject 379862410290)
 (.fork 4 0
 (.reject 589574909985)
 (.fork 3 0
 (.reject 301589951760)
 (.fork 2 0
 (.reject 301589951760)
 (.near 458 7 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 379862410290)
 (.fork 4 0
 (.reject 589574909985)
 (.fork 3 0
 (.reject 301589951745)
 (.fork 2 0
 (.fork 1 0
 (.profile 246193162080 657)
 (.near 564 7 3))
 (.near 458 7 3))))))))))))
 (.fork 4 1
 (.reject 589574910240)
 (.fork 3 1
 (.reject 301589951760)
 (.fork 2 1
 (.reject 301589951760)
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
 (.near 566 7 3))))))))))))))))
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 452087346480)
 (.fork 5 1
 (.fork 4 1
 (.reject 589827543840)
 (.fork 3 1
 (.reject 589574910240)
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
 (.reject 589574910240)
 (.fork 4 0
 (.reject 589574910240)
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 572 4 3))
 (.near 458 7 3))
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 564 7 3))
 (.near 450 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 589574910240)
 (.fork 4 0
 (.reject 589574910240)
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.profile 234083423265 612)
 (.near 572 4 3))
 (.near 458 7 3))
 (.fork 2 0
 (.fork 1 0
 (.profile 234083423265 613)
 (.near 564 7 3))
 (.near 450 4 3))))))))))))
 (.fork 4 1
 (.reject 589574910240)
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
 (.reject 237314344530)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 572 4 3))
 (.near 450 4 3)))))))))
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
 (.reject 237314344530)
 (.near 566 7 3)))))))))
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
 (.near 564 7 3))
 (.near 450 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 574 4 3))))))))))))))))
 (.fork 5 2
 (.reject 589574910480)
 (.fork 4 2
 (.reject 589574910480)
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
 (.reject 237332170320)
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
 (.near 452 4 3))
 (.near 458 7 3)))))))))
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
 (.near 454 4 3))))))))))))))))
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
 (.near 452 4 3))
 (.near 450 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 574 4 3))))))))))))))))))))
 (.fork 9 2
 (.reject 654820254480)
 (.fork 8 2
 (.reject 654820254480)
 (.fork 7 2
 (.reject 521092097040)
 (.fork 6 2
 (.fork 5 2
 (.reject 654567613200)
 (.fork 4 2
 (.triangle 4 2 6)
 (.fork 3 2
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654567613200)
 (.fork 5 1
 (.fork 4 1
 (.reject 589827543840)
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
 (.reject 589827543090)
 (.fork 4 0
 (.fork 3 0
 (.reject 504985903680)
 (.fork 2 0
 (.fork 1 0
 (.profile 242153198160 739)
 (.near 572 3 2))
 (.fork 1 0
 (.profile 242153198160 655)
 (.near 568 6 2))))
 (.fork 3 0
 (.reject 504985903680)
 (.near 454 6 2)))))))))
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
 (.reject 589827543090)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 3)
 (.fork 1 0
 (.profile 230051710740 708)
 (.near 572 3 2)))
 (.fork 2 0
 (.reject 654567613185)
 (.fork 1 0
 (.profile 169674576720 623)
 (.near 564 7 3))))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 3)
 (.near 458 7 3))
 (.fork 2 0
 (.reject 164031465300)
 (.near 450 3 2)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 589827543090)
 (.fork 4 0
 (.fork 3 0
 (.reject 654567613185)
 (.fork 2 0
 (.reject 654567613185)
 (.fork 1 0
 (.profile 169674576720 624)
 (.near 568 6 2))))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 3)
 (.near 458 7 3))
 (.near 454 6 2)))))))))))
 (.fork 4 1
 (.reject 654567613200)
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
 (.reject 236777473620)
 (.near 454 6 2)))))))))
 (.fork 2 1
 (.reject 654567613200)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 574 3 2)))))))))))))
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654567613200)
 (.fork 5 1
 (.fork 4 1
 (.reject 589827543840)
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
 (.near 572 1 0)))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 572 1 0))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 572 1 0)))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 572 1 0))))))))
 (.fork 4 1
 (.reject 654567613200)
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
 (.near 572 1 0)))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 572 1 0))))))
 (.fork 2 1
 (.reject 654567613200)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.near 574 6 0)))))))))))))))
 (.fork 5 2
 (.fork 4 2
 (.reject 589827547920)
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
 (.reject 589827547920)
 (.fork 4 1
 (.reject 589827547920)
 (.fork 3 1
 (.reject 504985969680)
 (.fork 2 1
 (.reject 589827547920)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 570 2 0)))))))))))))
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.reject 654820258080)
 (.fork 5 1
 (.reject 589827547920)
 (.fork 4 1
 (.reject 589827547920)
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
 (.near 460 7 3))
 (.near 570 3 1))
 (.near 454 2 1))))))))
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
 (.near 454 3 0))))))))
 (.fork 2 1
 (.reject 589827547920)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 570 2 0)))))))))))))))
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
 (.reject 589574906640)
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
 (.near 454 3 0))))))))
 (.fork 2 1
 (.reject 589574906640)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 570 2 0)))))))))))))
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
 (.reject 589574906640)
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
 (.near 460 7 3))
 (.near 570 3 1))
 (.near 454 2 1))))))))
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
 (.near 454 3 0))))))))
 (.fork 2 1
 (.reject 589574906640)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 570 2 0))))))))))))))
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
 (.near 454 3 0))))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 570 2 0)))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 570 2 0)))))))))))))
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
 (.near 572 1 0)))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.near 574 6 0)))))))))))))))))))))
theorem ok299 : test tenAtlas 555274788354584443481485213696 703701760845681293081171724289 block299 = true := by decide +kernel

def block301 : Plan :=
  (.fork 6 3
 (.reject 654567617040)
 (.fork 5 3
 (.reject 589827551760)
 (.fork 4 3
 (.reject 654567617040)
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
 (.near 566 3 0))))))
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
 (.near 570 2 0)))))))))))))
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
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.near 574 6 0))))))))))))))))))))))
theorem ok301 : test tenAtlas 555274778909851477604755832832 703701770281190886852326852609 block301 = true := by decide +kernel

def block306 : Plan :=
  (.triangle 5 4 8)
theorem ok306 : test tenAtlas 555274778891422712745183674368 693788569134046725777945266177 block306 = true := by decide +kernel

def block307 : Plan :=
  (.reject 654820196880)
theorem ok307 : test tenAtlas 565178299205687705911250911232 693788569134064775360826836993 block307 = true := by decide +kernel

def block308 : Plan :=
  (.reject 589827551760)
theorem ok308 : test tenAtlas 555284450297961580470577659904 703692089448347818109775644673 block308 = true := by decide +kernel

def block309 : Plan :=
  (.reject 650793665040)
theorem ok309 : test tenAtlas 555274788345361001144605736960 703701760854904735418051201025 block309 = true := by decide +kernel

def block310 : Plan :=
  (.triangle 5 3 7)
theorem ok310 : test tenAtlas 555274788336146636272645963776 703701760864128107523625453569 block310 = true := by decide +kernel

def block311 : Plan :=
  (.fork 9 2
 (.reject 654820254480)
 (.fork 8 2
 (.reject 654820254480)
 (.fork 7 2
 (.reject 650793665040)
 (.fork 6 2
 (.fork 5 2
 (.fork 4 2
 (.reject 589827547920)
 (.fork 3 2
 (.reject 650793665040)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.reject 654820258080)
 (.fork 7 1
 (.reject 654820258080)
 (.fork 6 1
 (.fork 5 1
 (.reject 589827547920)
 (.fork 4 1
 (.fork 3 1
 (.triangle 3 1 4)
 (.fork 2 1
 (.triangle 2 1 6)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 451525768515)
 (.fork 5 0
 (.reject 589827547920)
 (.fork 4 0
 (.reject 589827547920)
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.reject 94559090805)
 (.profile 563002868850 705))
 (.fork 1 0
 (.profile 563002868850 643)
 (.tiny 0)))
 (.fork 2 0
 (.reject 589827547920)
 (.fork 1 0
 (.tiny 0)
 (.tiny 0))))))))))))
 (.fork 3 1
 (.reject 650793665040)
 (.fork 2 1
 (.triangle 2 1 6)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 451525768515)
 (.fork 5 0
 (.reject 589827547905)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 4)
 (.fork 2 0
 (.reject 589827547905)
 (.fork 1 0
 (.profile 498578359170 637)
 (.tiny 1))))
 (.fork 3 0
 (.reject 650793665040)
 (.fork 2 0
 (.fork 1 0
 (.profile 627459753555 640)
 (.tiny 1))
 (.fork 1 0
 (.tiny 0)
 (.tiny 1))))))))))))))
 (.fork 5 1
 (.reject 589827547920)
 (.fork 4 1
 (.reject 589827547920)
 (.fork 3 1
 (.reject 650793665040)
 (.fork 2 1
 (.reject 589827547920)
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
 (.tiny 1))))))))))))))))))))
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
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 310078174800)
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 6)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 451525768515)
 (.fork 5 0
 (.fork 4 0
 (.reject 589827539745)
 (.fork 3 0
 (.reject 650793664800)
 (.fork 2 0
 (.fork 1 0
 (.profile 298821486705 698)
 (.profile 298821486705 628))
 (.fork 1 0
 (.reject 650793664800)
 (.tiny 0)))))
 (.fork 4 0
 (.reject 310077126225)
 (.fork 3 0
 (.reject 650793664800)
 (.fork 2 0
 (.fork 1 0
 (.profile 314927614065 697)
 (.tiny 0))
 (.fork 1 0
 (.reject 650793664800)
 (.tiny 0)))))))))))
 (.fork 2 1
 (.triangle 2 1 6)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 451525768515)
 (.fork 5 0
 (.fork 4 0
 (.reject 589827539745)
 (.near 558 8 4))
 (.fork 4 0
 (.reject 310077126225)
 (.near 558 8 4)))))))))))
 (.fork 5 1
 (.fork 4 1
 (.reject 589827543840)
 (.fork 3 1
 (.reject 521092338720)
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
 (.reject 573721085490)
 (.fork 4 0
 (.reject 310077126225)
 (.fork 3 0
 (.fork 2 0
 (.reject 284407765365)
 (.fork 1 0
 (.reject 379862659680)
 (.near 556 8 4)))
 (.fork 2 0
 (.reject 164299900755)
 (.near 466 8 4)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 573721085490)
 (.fork 4 0
 (.reject 310077126225)
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.profile 563270935665 656)
 (.near 556 8 4))
 (.fork 1 0
 (.profile 314927310960 604)
 (.near 556 8 4)))
 (.fork 2 0
 (.fork 1 0
 (.profile 314911586400 599)
 (.near 556 8 4))
 (.near 466 8 4))))))))))))
 (.fork 4 1
 (.reject 310078174800)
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
 (.reject 288435407205)
 (.fork 2 0
 (.reject 284408809845)
 (.near 466 8 4)))))))))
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
 (.reject 237314344530)
 (.fork 2 0
 (.fork 1 0
 (.profile 314911586400 610)
 (.near 556 8 4))
 (.near 466 8 4))))))))))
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
 (.reject 164299900755)
 (.near 466 8 4)))))))))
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
 (.near 558 8 4))))))))))))))))
 (.fork 3 2
 (.reject 650793665040)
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
 (.reject 654820258080)
 (.fork 2 1
 (.triangle 2 1 6)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 451525768515)
 (.near 574 4 3)))))))))
 (.fork 5 1
 (.fork 4 1
 (.reject 589827543840)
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
 (.reject 573721085490)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 4)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 564 7 3))
 (.near 466 8 4)))
 (.fork 3 0
 (.reject 650793665040)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 564 7 3))
 (.near 450 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 573721085490)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 4)
 (.fork 2 0
 (.fork 1 0
 (.reject 379862659170)
 (.near 564 7 3))
 (.near 466 8 4)))
 (.fork 3 0
 (.reject 650793665040)
 (.fork 2 0
 (.fork 1 0
 (.profile 246193162080 600)
 (.near 564 7 3))
 (.near 450 4 3))))))))))))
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
 (.reject 310060349010)
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 572 4 3))
 (.near 458 7 3))
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 564 7 3))
 (.near 450 4 3)))))))))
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
 (.reject 310060349010)
 (.near 558 8 4)))))))))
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
 (.near 564 7 3))
 (.near 450 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 574 4 3))))))))))))))))
 (.fork 5 2
 (.fork 4 2
 (.reject 589827547920)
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
 (.reject 573721155120)
 (.fork 4 1
 (.fork 3 1
 (.triangle 3 1 4)
 (.fork 2 1
 (.reject 379879437840)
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
 (.reject 310060349010)
 (.near 462 7 3)))))))))
 (.fork 3 1
 (.reject 650793665040)
 (.fork 2 1
 (.reject 379879437840)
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
 (.near 462 7 3)))))))))))))))))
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
 (.reject 310078174800)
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
 (.near 460 7 3))
 (.near 466 8 4)))))))))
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
 (.near 454 4 3)))))))))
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
 (.near 452 4 3))
 (.near 466 8 4)))))))))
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
 (.near 462 7 3))))))))))))))))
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
 (.near 452 4 3))
 (.near 450 4 3)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 574 4 3))))))))))))))))))))
theorem ok311 : test tenAtlas 555274788336137637852304375808 703701760864137114757239932929 block311 = true := by decide +kernel

def block312 : Plan :=
  (.fork 9 2
 (.reject 654820254480)
 (.fork 8 2
 (.reject 654820254480)
 (.fork 7 2
 (.reject 650793665040)
 (.fork 6 2
 (.fork 5 2
 (.reject 589827547920)
 (.fork 4 2
 (.fork 3 2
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
 (.reject 164334503760)
 (.fork 3 1
 (.reject 650793665040)
 (.fork 2 1
 (.triangle 2 1 6)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 451525768515)
 (.fork 5 0
 (.fork 4 0
 (.reject 589827539745)
 (.fork 3 0
 (.reject 650793665040)
 (.fork 2 0
 (.reject 164333455185)
 (.near 570 6 2))))
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 4)
 (.near 570 6 2))
 (.fork 2 0
 (.triangle 2 0 4)
 (.near 570 6 2)))
 (.fork 3 0
 (.reject 650793665040)
 (.near 390 9 6))))))))))))
 (.fork 5 1
 (.fork 4 1
 (.reject 589827543840)
 (.fork 3 1
 (.reject 650793665040)
 (.fork 2 1
 (.reject 164334503760)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 589827543090)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 4)
 (.fork 1 0
 (.profile 444548266320 699)
 (.near 568 6 2)))
 (.fork 2 0
 (.triangle 2 0 4)
 (.fork 1 0
 (.profile 314908809315 597)
 (.near 568 6 2))))
 (.fork 3 0
 (.reject 650793665040)
 (.near 390 9 6)))))))))))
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
 (.reject 309791913555)
 (.fork 3 0
 (.reject 650793665040)
 (.near 390 9 6)))))))))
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
 (.reject 309791913555)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 3)
 (.fork 1 0
 (.profile 177490462320 621)
 (.near 568 6 2)))
 (.near 390 9 6))))))))))
 (.fork 3 1
 (.reject 650793665040)
 (.fork 2 1
 (.reject 164334503760)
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
 (.near 390 9 6))))))))))))))))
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
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.triangle 2 1 6)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 451525768515)
 (.fork 5 0
 (.fork 4 0
 (.reject 589827539745)
 (.near 558 8 4))
 (.fork 4 0
 (.reject 309791913555)
 (.near 558 8 4)))))))))
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 6)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 451525768515)
 (.fork 5 0
 (.fork 4 0
 (.reject 589827539745)
 (.fork 3 0
 (.reject 650793664800)
 (.fork 2 0
 (.reject 589827539505)
 (.fork 1 0
 (.reject 650793664800)
 (.near 632 9 6)))))
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 4)
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 632 9 6)))
 (.fork 2 0
 (.triangle 2 0 4)
 (.fork 1 0
 (.profile 99968430600 322)
 (.near 632 9 6))))
 (.fork 3 0
 (.reject 650793664800)
 (.near 390 9 6)))))))))
 (.fork 2 1
 (.triangle 2 1 6)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 451525768515)
 (.near 574 4 2)))))))))
 (.fork 5 1
 (.fork 4 1
 (.reject 589827543840)
 (.fork 3 1
 (.reject 521092338720)
 (.fork 2 1
 (.reject 589827543600)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 589827543600)
 (.fork 4 0
 (.reject 589827543600)
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.profile 169657865265 595)
 (.near 556 8 4))
 (.fork 1 0
 (.profile 169657865265 596)
 (.near 568 6 2)))
 (.near 390 9 6)))))))))))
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
 (.reject 309791913555)
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 572 4 2))
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 568 6 2)))
 (.near 390 9 6)))))))))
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
 (.reject 309791913555)
 (.near 558 8 4)))))))))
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
 (.reject 164299900755)
 (.fork 1 0
 (.triangle 1 0 3)
 (.near 556 8 4)))
 (.fork 2 0
 (.reject 164299900755)
 (.near 450 4 2)))))))))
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
 (.near 568 6 2)))
 (.near 390 9 6)))))))))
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
 (.reject 164299900755)
 (.near 450 4 2)))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 574 4 2))))))))))))))
 (.fork 3 2
 (.reject 650793665040)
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
 (.reject 654820258080)
 (.fork 2 1
 (.triangle 2 1 6)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.near 574 6 0))))))))
 (.fork 5 1
 (.fork 4 1
 (.reject 589827543840)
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
 (.near 572 1 0)))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 572 1 0))))))))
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
 (.near 572 1 0)))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 572 1 0))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 572 1 0)))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 572 1 0)))))))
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
 (.near 572 1 0)))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.near 574 6 0)))))))))))))))
 (.fork 5 2
 (.fork 4 2
 (.reject 589827547920)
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
 (.reject 589827547920)
 (.fork 4 1
 (.reject 589827547920)
 (.fork 3 1
 (.reject 650793665040)
 (.fork 2 1
 (.reject 589827547920)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 570 2 0)))))))))))))))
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
 (.reject 309791913555)
 (.near 454 3 0))))))))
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
 (.reject 309791913555)
 (.near 454 3 0)))))))))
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
 (.near 570 2 0)))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 570 2 0)))))))))))))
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
 (.reject 309791913555)
 (.near 454 3 0)))))))))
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
 (.near 454 2 1))))))))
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
 (.near 454 3 0))))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 570 2 0)))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.near 570 2 0))))))))))))))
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
 (.near 572 1 0)))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.near 574 6 0)))))))))))))))))))
theorem ok312 : test tenAtlas 555274788336137629039031484416 703701760864137123570512824321 block312 = true := by decide +kernel


end Erdos151.Order67.Master.TenReplay
