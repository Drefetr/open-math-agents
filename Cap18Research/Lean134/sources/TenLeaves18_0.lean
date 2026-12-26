import TenAtlas18
namespace Erdos151.Order67.Master.TenReplay
open TenTree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def block0 : Plan :=
  (.triangle 8 7 9)
theorem ok0 : test tenAtlas 476143594304504099204956684288 634134936313486520338360567809 block0 = true := by decide +kernel

def block1 : Plan :=
  (.triangle 8 6 9)
theorem ok1 : test tenAtlas 555294084220301912412084240384 634289981049852096530016634881 block1 = true := by decide +kernel

def block2 : Plan :=
  (.triangle 7 6 9)
theorem ok2 : test tenAtlas 555216788378136349469550051328 634367352597455337976550656001 block2 = true := by decide +kernel

def block3 : Plan :=
  (.triangle 8 5 9)
theorem ok3 : test tenAtlas 594869479556923199024367927296 634367428302893016480550488065 block3 = true := by decide +kernel

def block4 : Plan :=
  (.triangle 7 5 9)
theorem ok4 : test tenAtlas 594830831709483278659863183360 634406113929408914990292797441 block4 = true := by decide +kernel

def block5 : Plan :=
  (.triangle 6 5 9)
theorem ok5 : test tenAtlas 594830793967372846256082649088 634406151708484893135530362881 block5 = true := by decide +kernel

def block6 : Plan :=
  (.triangle 8 4 9)
theorem ok6 : test tenAtlas 614657177372088063404737036288 634406151745450438876987394049 block6 = true := by decide +kernel

def block7 : Plan :=
  (.triangle 7 4 9)
theorem ok7 : test tenAtlas 614637853448440020079034236928 634425494558564554418759403521 block7 = true := by decide +kernel

def block8 : Plan :=
  (.triangle 6 4 9)
theorem ok8 : test tenAtlas 614637834577420762305418756096 634425513448030626634828613633 block8 = true := by decide +kernel

def block9 : Plan :=
  (.triangle 5 4 9)
theorem ok9 : test tenAtlas 614637834558991997445846597632 634425513466477441077282342913 block9 = true := by decide +kernel

def block10 : Plan :=
  (.triangle 8 3 9)
theorem ok10 : test tenAtlas 624551026279813907920189390848 634425513466495490660163913729 block10 = true := by decide +kernel

def block11 : Plan :=
  (.triangle 7 3 9)
theorem ok11 : test tenAtlas 624541364317989956488643215360 634435184873052407968439470081 block11 = true := by decide +kernel

def block12 : Plan :=
  (.triangle 6 3 9)
theorem ok12 : test tenAtlas 624541354882480362717488087040 634435194317785373845168850945 block12 = true := by decide +kernel

def block13 : Plan :=
  (.triangle 5 3 9)
theorem ok13 : test tenAtlas 624541354873265997845528313856 634435194327008745950743103489 block13 = true := by decide +kernel

def block14 : Plan :=
  (.triangle 4 3 9)
theorem ok14 : test tenAtlas 624541354873256999425186725888 634435194327017753184357582849 block14 = true := by decide +kernel

def block15 : Plan :=
  (.fork 8 2
 (.triangle 8 2 9)
 (.fork 7 2
 (.triangle 7 2 9)
 (.fork 6 2
 (.triangle 6 2 9)
 (.fork 5 2
 (.triangle 5 2 9)
 (.fork 4 2
 (.triangle 4 2 9)
 (.fork 3 2
 (.triangle 3 2 9)
 (.fork 9 1
 (.fork 8 1
 (.triangle 8 1 9)
 (.fork 7 1
 (.triangle 7 1 9)
 (.fork 6 1
 (.triangle 6 1 9)
 (.fork 5 1
 (.triangle 5 1 9)
 (.fork 4 1
 (.triangle 4 1 9)
 (.fork 3 1
 (.triangle 3 1 9)
 (.fork 2 1
 (.triangle 2 1 9)
 (.near 510 9 0))))))))
 (.fork 8 1
 (.fork 7 1
 (.fork 6 1
 (.fork 5 1
 (.fork 4 1
 (.fork 3 1
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.near 508 1 0))
 (.fork 9 0
 (.reject 654820258305)
 (.near 508 1 0)))
 (.fork 2 1
 (.reject 654820254480)
 (.fork 9 0
 (.reject 654820258305)
 (.near 508 1 0))))
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.reject 654820254480)
 (.fork 9 0
 (.reject 654820258305)
 (.near 508 1 0)))))
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.reject 654820254480)
 (.fork 9 0
 (.reject 654820258305)
 (.near 508 1 0))))))
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.reject 654820254480)
 (.fork 9 0
 (.reject 654820258305)
 (.near 508 1 0)))))))
 (.fork 6 1
 (.reject 654568600080)
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.reject 654820254480)
 (.fork 9 0
 (.reject 654820258305)
 (.near 508 1 0))))))))
 (.fork 7 1
 (.reject 650793726480)
 (.fork 6 1
 (.reject 654568600080)
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.reject 654820254480)
 (.near 510 9 0)))))))))))))))
theorem ok15 : test tenAtlas 629493115030398511712047202304 634435194327017761997630474241 block15 = true := by decide +kernel

def block16 : Plan :=
  (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.fork 7 1
 (.fork 6 1
 (.fork 5 1
 (.fork 4 1
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0))))))))
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0)))))))))
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.fork 3 0
 (.reject 654819275265)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 4)
 (.near 504 1 0))
 (.near 518 4 0))
 (.near 518 3 0))))))))))
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.fork 4 0
 (.reject 654804529665)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.reject 654252061185)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 5)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 5)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 5 0)))
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0)))))))))))
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.fork 5 0
 (.reject 654568600065)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.reject 645729104385)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 6 0))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0))))))))))))
 (.fork 6 1
 (.reject 654568600080)
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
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
 (.near 518 8 0))))))
 (.fork 7 0
 (.fork 6 0
 (.reject 650793726465)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 7 0)))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0)))))))))))))
 (.fork 7 1
 (.reject 650793726480)
 (.fork 6 1
 (.reject 654568600080)
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.reject 173783922960)
 (.fork 9 0
 (.reject 654820258305)
 (.near 506 2 0))))))))))
theorem ok16 : test tenAtlas 624546195303518126019182592000 639386954484159283097763842049 block16 = true := by decide +kernel

def block17 : Plan :=
  (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.fork 7 1
 (.fork 6 1
 (.fork 5 1
 (.fork 4 1
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0)))))))))
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820196640)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196640)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196640)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196640)
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 4)
 (.near 504 1 0))
 (.near 518 4 0))
 (.near 518 3 0))))))))
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.fork 3 0
 (.reject 654819275265)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 4)
 (.near 504 1 0))
 (.near 518 4 0))
 (.near 518 3 0))))))))))
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.fork 4 0
 (.reject 654804529665)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 5)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 5)
 (.near 504 1 0)))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 5)
 (.near 504 1 0))
 (.near 518 5 0)))
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0))))))))
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.fork 4 0
 (.reject 654804529665)
 (.fork 3 0
 (.reject 654804529665)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.reject 654252061185)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 5)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 5)
 (.near 504 1 0)))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 5)
 (.near 504 1 0))
 (.near 518 5 0)))
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0)))))))))))
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.fork 5 0
 (.reject 654568600065)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.reject 645729104385)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0))
 (.near 518 6 0))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0))))))))
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.fork 5 0
 (.reject 654568600065)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654568600065)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.reject 645729104385)
 (.fork 3 0
 (.reject 645729104385)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0))
 (.near 518 6 0))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0))))))))))))
 (.fork 6 1
 (.reject 654568600080)
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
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
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.near 518 8 0))))))
 (.fork 7 0
 (.fork 6 0
 (.reject 650793726465)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 7)
 (.near 504 1 0))
 (.near 518 7 0)))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0))))))))
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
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
 (.near 518 8 0))))))
 (.fork 7 0
 (.fork 6 0
 (.reject 650793726465)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 650793726465)
 (.near 518 7 0)))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0)))))))))))))
 (.fork 7 1
 (.reject 650793726480)
 (.fork 6 1
 (.reject 654568600080)
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.reject 654819275280)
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
 (.reject 173783914800)
 (.near 506 3 1))
 (.near 518 2 1))))))))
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
 (.near 518 3 0))))))))
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.near 506 2 0))
 (.fork 9 0
 (.reject 654820258305)
 (.near 506 2 0))))))))))
theorem ok17 : test tenAtlas 624546195303518126014879236096 639386954484159283102067197953 block17 = true := by decide +kernel

def block19 : Plan :=
  (.fork 3 2
 (.reject 654820196880)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.fork 7 1
 (.fork 6 1
 (.fork 5 1
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.fork 3 0
 (.reject 654819274785)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.profile 139996845105 3)
 (.near 504 2 0))
 (.near 504 1 0))
 (.near 518 4 0))
 (.near 518 3 0))))))))))
 (.fork 4 1
 (.fork 3 1
 (.reject 654819275040)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654819275040)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.reject 654804529665)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275040)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275040)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 5)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 5)
 (.near 504 1 0)))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 5)
 (.near 504 1 0))
 (.near 518 5 0)))
 (.fork 4 0
 (.reject 654819275040)
 (.near 518 3 0)))))))))
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.fork 4 0
 (.reject 654804529665)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 5)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 5)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 5 0)))
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.profile 139996845105 4)
 (.near 504 2 0))
 (.near 504 1 0))
 (.near 518 4 0))
 (.near 518 3 0)))))))))))
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654784745760)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.fork 5 0
 (.reject 654568600065)
 (.fork 4 0
 (.fork 3 0
 (.reject 654784745760)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654784745760)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0))))
 (.fork 4 0
 (.fork 3 0
 (.reject 654784745760)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 6 0))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654784745760)
 (.near 518 3 0))))))))
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.fork 5 0
 (.reject 654568600065)
 (.fork 4 0
 (.fork 3 0
 (.reject 654568600065)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.reject 645729104385)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0)))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0))))
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0)))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0))
 (.near 518 6 0))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 4)
 (.near 504 2 0))
 (.near 504 1 0))
 (.near 518 4 0))
 (.near 518 3 0)))))))))
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.fork 5 0
 (.reject 654568600065)
 (.fork 4 0
 (.reject 654568600065)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.reject 645729104385)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0))))
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 6 0))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.profile 139996845105 5)
 (.near 504 2 0))
 (.near 504 1 0))
 (.near 518 4 0))
 (.near 518 3 0))))))))))))
 (.fork 6 1
 (.reject 654568600080)
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.fork 3 1
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 8 0))))))
 (.fork 7 0
 (.fork 6 0
 (.reject 650793726465)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 7)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 7)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 7 0)))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 4)
 (.near 504 2 0))
 (.near 504 1 0))
 (.near 518 4 0))
 (.near 518 3 0))))))))
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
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
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.near 518 8 0))))))
 (.fork 7 0
 (.fork 6 0
 (.reject 650793726465)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.reject 650793726465)
 (.fork 2 0
 (.triangle 2 0 7)
 (.near 504 1 0)))
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 7)
 (.near 504 1 0))
 (.near 518 7 0)))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 4)
 (.near 504 2 0))
 (.near 504 1 0))
 (.near 518 4 0))
 (.near 518 3 0)))))))))
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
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
 (.near 518 8 0))))))
 (.fork 7 0
 (.fork 6 0
 (.reject 650793726465)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 650793726465)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 7 0)))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.profile 139996845105 6)
 (.near 504 2 0))
 (.near 504 1 0))
 (.near 518 4 0))
 (.near 518 3 0)))))))))))))
 (.fork 7 1
 (.reject 650793726480)
 (.fork 6 1
 (.reject 654568600080)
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
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 4)
 (.profile 71277368370 0))
 (.fork 1 0
 (.triangle 1 0 4)
 (.near 504 2 1)))
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 4)
 (.profile 71277368370 1))
 (.fork 1 0
 (.triangle 1 0 4)
 (.near 504 2 1))))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 2 1))))))))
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
 (.fork 2 0
 (.reject 654820258305)
 (.near 504 1 0))
 (.near 518 4 0))
 (.near 518 3 0))))))))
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
 (.reject 654820258305)
 (.fork 2 0
 (.reject 173783714115)
 (.near 506 4 1)))
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.profile 6852858930 2))
 (.near 490 9 4))
 (.near 518 2 1))))))))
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
 (.near 518 4 0))
 (.near 518 3 0)))))))))
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.near 506 2 0))
 (.fork 9 0
 (.reject 654820258305)
 (.near 506 2 0)))))))))))
theorem ok19 : test tenAtlas 624546195303518121616815947776 639386954484159287495827130369 block19 = true := by decide +kernel

def block21 : Plan :=
  (.fork 4 2
 (.reject 654819275280)
 (.fork 3 2
 (.reject 654820196880)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.fork 7 1
 (.fork 6 1
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.reject 654820258080)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.fork 4 0
 (.reject 654804529185)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.reject 654252060705)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.profile 144238151520 21)
 (.near 504 2 0))
 (.near 504 1 0))
 (.fork 2 0
 (.fork 1 0
 (.tiny 3)
 (.near 504 2 0))
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 5 0)))
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0)))))))))))
 (.fork 5 1
 (.fork 4 1
 (.reject 654804529440)
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654804529440)
 (.fork 4 0
 (.fork 3 0
 (.reject 654819275265)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.reject 654568600065)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.fork 3 0
 (.reject 654567617025)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.reject 654804529440)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.reject 645663240225)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0))))
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 6 0))))
 (.fork 5 0
 (.reject 654804529440)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.profile 139996783665 18)
 (.near 504 2 0))
 (.near 504 1 0))
 (.near 518 4 0))
 (.near 518 3 0))))))))))
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.fork 5 0
 (.reject 654568600065)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.reject 654252060705)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.reject 645663240225)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 6 0))))
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.profile 144238151520 25)
 (.near 504 2 0))
 (.near 504 1 0))
 (.fork 2 0
 (.fork 1 0
 (.tiny 3)
 (.near 504 2 0))
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 5 0)))
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0))))))))))))
 (.fork 6 1
 (.reject 654568600080)
 (.fork 5 1
 (.fork 4 1
 (.fork 3 1
 (.reject 654252060960)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654252060960)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))
 (.near 518 8 0))))))
 (.fork 7 0
 (.fork 6 0
 (.reject 650793726465)
 (.fork 5 0
 (.fork 4 0
 (.reject 654252060960)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 7)
 (.near 504 1 0))
 (.fork 2 0
 (.triangle 2 0 7)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.fork 2 0
 (.triangle 2 0 7)
 (.near 504 1 0))
 (.near 518 7 0)))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654252060960)
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0)))))))))
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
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
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.fork 3 0
 (.reject 654819275265)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 8 0))))))
 (.fork 7 0
 (.fork 6 0
 (.reject 650793726465)
 (.fork 5 0
 (.fork 4 0
 (.reject 650793726465)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 7)
 (.near 504 1 0))))
 (.fork 4 0
 (.fork 3 0
 (.reject 650792743425)
 (.fork 2 0
 (.triangle 2 0 7)
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 7 0)))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 504 2 0))
 (.near 504 1 0))
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 504 2 0))
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 5 0)))
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.profile 139994817585 12)
 (.near 504 2 0))
 (.near 504 1 0))
 (.near 518 4 0))
 (.near 518 3 0))))))))))
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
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
 (.near 518 8 0))))))
 (.fork 7 0
 (.fork 6 0
 (.reject 650793726465)
 (.fork 5 0
 (.reject 650793726465)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 7 0)))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.profile 144238151520 26)
 (.near 504 2 0))
 (.near 504 1 0))
 (.fork 2 0
 (.fork 1 0
 (.tiny 3)
 (.near 504 2 0))
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 5 0)))
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0)))))))))))))
 (.fork 7 1
 (.reject 650793726480)
 (.fork 6 1
 (.reject 654568600080)
 (.fork 5 1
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
 (.reject 641083072800)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 2 1))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 641083072800)
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0))))))))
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
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 5)
 (.tiny 3))
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 504 2 1))))
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 5)
 (.profile 6852858930 28))
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 504 2 1)))
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 5)
 (.tiny 3))
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 504 2 1)))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.profile 71277360450 27))
 (.fork 1 0
 (.profile 144209044800 8)
 (.near 504 2 1)))
 (.near 518 2 1))))))))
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
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.reject 654820258305)
 (.near 504 1 0)))
 (.fork 3 0
 (.fork 2 0
 (.reject 654820196865)
 (.near 504 1 0))
 (.near 518 5 0)))
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0)))))))))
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
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 548 9 5))
 (.near 506 5 1))))
 (.fork 4 0
 (.fork 3 0
 (.reject 654819275265)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.tiny 3))
 (.near 474 9 5)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 2 1))))))))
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
 (.near 518 5 0)))
 (.fork 4 0
 (.fork 3 0
 (.reject 654819275265)
 (.near 518 4 0))
 (.near 518 3 0))))))))))
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.near 506 2 0))
 (.fork 9 0
 (.reject 654820258305)
 (.near 506 2 0))))))))))))
theorem ok21 : test tenAtlas 624546195303513618017155022848 639386954484163786697424766977 block21 = true := by decide +kernel

def block23 : Plan :=
  (.fork 5 2
 (.reject 654804529680)
 (.fork 4 2
 (.reject 654819275280)
 (.fork 3 2
 (.reject 654820196880)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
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
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0))))))
 (.fork 6 0
 (.fork 5 0
 (.reject 654568599585)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 504 1 0)))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 8 0))))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.reject 645729103905)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.fork 1 0
 (.tiny 4)
 (.near 504 2 0))
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 6 0))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0))))))))))))
 (.fork 6 1
 (.fork 5 1
 (.reject 654568599840)
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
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
 (.triangle 2 0 8)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 8 0))))))
 (.fork 7 0
 (.fork 6 0
 (.fork 5 0
 (.reject 650793726465)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 7)
 (.near 504 1 0)))))
 (.fork 5 0
 (.fork 4 0
 (.reject 650777997825)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.triangle 2 0 7)
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 7 0)))))
 (.fork 6 0
 (.reject 654568599840)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.reject 641165832225)
 (.fork 2 0
 (.fork 1 0
 (.tiny 3)
 (.near 504 2 0))
 (.near 504 1 0)))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 5 0)))
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0)))))))))))
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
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
 (.near 518 8 0))))))
 (.fork 7 0
 (.fork 6 0
 (.reject 650793726465)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 7 0)))))
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.reject 645729103905)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.fork 1 0
 (.tiny 4)
 (.near 504 2 0))
 (.near 504 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 6 0))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0)))))))))))))
 (.fork 7 1
 (.reject 650793726480)
 (.fork 6 1
 (.fork 5 1
 (.fork 4 1
 (.reject 645729104160)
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
 (.reject 645729104160)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.profile 79796000880 13))
 (.fork 1 0
 (.reject 645729104160)
 (.near 504 2 1)))
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.tiny 3))
 (.fork 1 0
 (.reject 645729104160)
 (.near 504 2 1))))
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 2 1))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 645729104160)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.fork 2 0
 (.reject 654784745985)
 (.near 504 1 0))
 (.near 518 4 0))
 (.near 518 3 0))))))))))
 (.fork 4 1
 (.reject 654819275280)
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
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.reject 654820258305)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 6)
 (.near 580 9 6))
 (.near 506 6 1)))))
 (.fork 5 0
 (.fork 4 0
 (.reject 654804529665)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.tiny 4))
 (.near 442 9 6))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 2 1))))))))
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
 (.near 518 6 0))))
 (.fork 5 0
 (.fork 4 0
 (.reject 654804529665)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 5 0)))
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0)))))))))))
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.near 506 2 0))
 (.fork 9 0
 (.reject 654820258305)
 (.near 506 2 0)))))))))))))
theorem ok23 : test tenAtlas 624546195298901931998660526080 639386954488770969116258338817 block23 = true := by decide +kernel

def block25 : Plan :=
  (.fork 6 2
 (.reject 654568600080)
 (.fork 5 2
 (.reject 654804529680)
 (.fork 4 2
 (.reject 654819275280)
 (.fork 3 2
 (.reject 654820196880)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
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
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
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
 (.near 518 8 0))))))
 (.near 254 9 8)))))))))
 (.fork 7 1
 (.fork 6 1
 (.reject 650793726240)
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 650793726240)
 (.fork 6 0
 (.fork 5 0
 (.reject 654568600065)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.near 252 9 8))
 (.near 378 9 7)))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 2 1))))))))
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.reject 654820258305)
 (.fork 7 0
 (.reject 650793726240)
 (.fork 6 0
 (.fork 5 0
 (.reject 654568600065)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.reject 654820196880)
 (.near 518 6 0))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.near 518 3 0))))))))))))
 (.fork 6 1
 (.reject 654568600080)
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.reject 654820196880)
 (.fork 2 1
 (.fork 9 0
 (.reject 654820258305)
 (.near 506 2 0))
 (.fork 9 0
 (.reject 654820258305)
 (.near 506 2 0))))))))))))))
theorem ok25 : test tenAtlas 624546190576535449128881094656 639386959206525765967543273473 block25 = true := by decide +kernel

def block27 : Plan :=
  (.fork 7 2
 (.reject 650793726480)
 (.fork 6 2
 (.reject 654568600080)
 (.fork 5 2
 (.reject 654804529680)
 (.fork 4 2
 (.reject 654819275280)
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
 (.near 508 1 0))
 (.near 510 9 0))))))))))))))
theorem ok27 : test tenAtlas 624541354873256990611913834496 639391790187437741614731102209 block27 = true := by decide +kernel

def block35 : Plan :=
  (.reject 654820254480)
theorem ok35 : test tenAtlas 619599275576637740300564955136 644329033780778533409112721409 block35 = true := by decide +kernel

def block36 : Plan :=
  (.fork 4 2
 (.fork 3 2
 (.triangle 3 2 8)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.fork 7 1
 (.fork 6 1
 (.fork 5 1
 (.fork 4 1
 (.fork 3 1
 (.triangle 3 1 8)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.near 526 8 0)))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.near 526 4 0))))))))
 (.fork 3 1
 (.triangle 3 1 8)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.fork 5 0
 (.reject 589250459220)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.near 526 8 0)))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.near 526 4 0)))))))))
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.triangle 3 1 8)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))))
 (.fork 5 0
 (.fork 4 0
 (.reject 654804529665)
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.near 526 8 0)))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 5)
 (.fork 2 0
 (.triangle 2 0 5)
 (.near 496 1 0)))
 (.near 526 5 0))
 (.near 526 4 0))))))))))
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.triangle 3 1 8)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))))
 (.fork 6 0
 (.fork 5 0
 (.reject 654568600065)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.near 526 8 0)))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.reject 645729104385)
 (.fork 3 0
 (.triangle 3 0 6)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 496 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.near 526 6 0)))
 (.fork 5 0
 (.reject 654804529680)
 (.near 526 4 0)))))))))))
 (.fork 6 1
 (.reject 654568600080)
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.triangle 3 1 8)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.near 526 8 0)))))
 (.fork 7 0
 (.fork 6 0
 (.reject 650793726465)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 654819275280)
 (.near 526 7 0))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.near 526 4 0))))))))))))
 (.fork 7 1
 (.reject 650793726480)
 (.fork 6 1
 (.reject 654568600080)
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.reject 242503422480)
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
 (.near 526 4 0)))))))))))))))
 (.fork 3 2
 (.triangle 3 2 8)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.fork 7 1
 (.fork 6 1
 (.fork 5 1
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.triangle 3 1 8)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.reject 589250459220)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.near 526 8 0)))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.near 526 4 0)))))))))
 (.fork 4 1
 (.fork 3 1
 (.triangle 3 1 8)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.reject 589250459220)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))
 (.fork 4 0
 (.reject 654819275040)
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))
 (.fork 4 0
 (.reject 654819275040)
 (.near 526 8 0)))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 5)
 (.fork 2 0
 (.triangle 2 0 5)
 (.near 496 1 0)))
 (.near 526 5 0))
 (.near 526 4 0))))))))
 (.fork 3 1
 (.triangle 3 1 8)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.reject 589250459220)
 (.fork 5 0
 (.reject 589250459220)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.near 526 8 0)))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 5)
 (.fork 2 0
 (.triangle 2 0 5)
 (.near 496 1 0)))
 (.near 526 5 0))
 (.near 526 4 0))))))))))
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.fork 3 1
 (.triangle 3 1 8)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))))
 (.fork 6 0
 (.fork 5 0
 (.reject 654568600065)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.near 526 8 0)))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 6)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 496 1 0)))
 (.fork 3 0
 (.triangle 3 0 6)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 496 1 0))))
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 6)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 496 1 0)))
 (.near 526 6 0)))
 (.fork 5 0
 (.reject 654804529680)
 (.near 526 4 0))))))))
 (.fork 3 1
 (.triangle 3 1 8)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))))
 (.fork 6 0
 (.fork 5 0
 (.reject 654568600065)
 (.fork 4 0
 (.reject 654568600065)
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))))
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.near 526 8 0)))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.reject 645729104385)
 (.fork 3 0
 (.triangle 3 0 6)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 496 1 0))))
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 6)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 496 1 0)))
 (.near 526 6 0)))
 (.fork 5 0
 (.reject 654804529680)
 (.near 526 4 0)))))))))))
 (.fork 6 1
 (.reject 654568600080)
 (.fork 5 1
 (.reject 654804529680)
 (.fork 4 1
 (.fork 3 1
 (.triangle 3 1 8)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.near 526 8 0)))))
 (.fork 7 0
 (.fork 6 0
 (.reject 650793726465)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 7)
 (.fork 2 0
 (.triangle 2 0 7)
 (.near 496 1 0)))
 (.near 526 7 0))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.near 526 4 0))))))))
 (.fork 3 1
 (.triangle 3 1 8)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.near 526 8 0)))))
 (.fork 7 0
 (.fork 6 0
 (.reject 650793726465)
 (.fork 5 0
 (.reject 654804529680)
 (.fork 4 0
 (.reject 650793726465)
 (.near 526 7 0))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654804529680)
 (.near 526 4 0))))))))))))
 (.fork 7 1
 (.reject 650793726480)
 (.fork 6 1
 (.reject 654568600080)
 (.fork 5 1
 (.reject 654804529680)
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
 (.reject 173783714115)
 (.near 498 4 1)))
 (.near 526 2 1)))))))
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
 (.near 526 4 0))))))))
 (.fork 3 1
 (.reject 242503422480)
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
 (.near 526 4 0))))))))))))))))
theorem ok36 : test tenAtlas 614652355849757350205333700608 649280793937920054509246089217 block36 = true := by decide +kernel

def block37 : Plan :=
  (.fork 4 2
 (.reject 654819275280)
 (.fork 3 2
 (.triangle 3 2 8)
 (.fork 9 1
 (.reject 654820258080)
 (.fork 8 1
 (.fork 7 1
 (.fork 6 1
 (.fork 5 1
 (.reject 654820258080)
 (.fork 4 1
 (.reject 654820258080)
 (.fork 3 1
 (.triangle 3 1 8)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.reject 589250459220)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.near 526 8 0)))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 5)
 (.fork 2 0
 (.fork 1 0
 (.profile 176152864065 354)
 (.near 496 2 0))
 (.near 496 1 0)))
 (.near 526 5 0))
 (.near 526 4 0))))))))))
 (.fork 5 1
 (.fork 4 1
 (.reject 654804529440)
 (.fork 3 1
 (.triangle 3 1 8)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654804529440)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))))
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.reject 654568600065)
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))))
 (.fork 5 0
 (.reject 654804529440)
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.near 526 8 0)))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 6)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 496 1 0)))
 (.fork 3 0
 (.triangle 3 0 6)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 496 1 0))))
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 6)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 496 1 0)))
 (.near 526 6 0)))
 (.fork 5 0
 (.reject 654804529440)
 (.near 526 4 0)))))))))
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.triangle 3 1 8)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))))
 (.fork 6 0
 (.fork 5 0
 (.reject 654568600065)
 (.fork 4 0
 (.reject 654819275280)
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))))
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.near 526 8 0)))))
 (.fork 7 0
 (.reject 650793726480)
 (.fork 6 0
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 6)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 496 1 0)))
 (.fork 3 0
 (.triangle 3 0 6)
 (.fork 2 0
 (.triangle 2 0 6)
 (.near 496 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.near 526 6 0)))
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 5)
 (.fork 2 0
 (.fork 1 0
 (.profile 176152864065 355)
 (.near 496 2 0))
 (.near 496 1 0)))
 (.near 526 5 0))
 (.near 526 4 0)))))))))))
 (.fork 6 1
 (.reject 654568600080)
 (.fork 5 1
 (.fork 4 1
 (.fork 3 1
 (.triangle 3 1 8)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654252060960)
 (.fork 4 0
 (.reject 654819275280)
 (.near 526 8 0)))))
 (.fork 7 0
 (.fork 6 0
 (.reject 650793726465)
 (.fork 5 0
 (.fork 4 0
 (.reject 654252060960)
 (.fork 3 0
 (.triangle 3 0 7)
 (.fork 2 0
 (.triangle 2 0 7)
 (.near 496 1 0))))
 (.fork 4 0
 (.reject 654819275280)
 (.near 526 7 0))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.reject 654252060960)
 (.near 526 4 0))))))))
 (.fork 3 1
 (.triangle 3 1 8)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.fork 4 0
 (.reject 654820258305)
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0))))
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 8)
 (.fork 2 0
 (.triangle 2 0 8)
 (.near 496 1 0)))
 (.near 526 8 0)))))
 (.fork 7 0
 (.fork 6 0
 (.reject 650793726465)
 (.fork 5 0
 (.fork 4 0
 (.reject 650793726465)
 (.fork 3 0
 (.triangle 3 0 7)
 (.fork 2 0
 (.triangle 2 0 7)
 (.near 496 1 0))))
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 7)
 (.fork 2 0
 (.triangle 2 0 7)
 (.near 496 1 0)))
 (.near 526 7 0))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 5)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 496 2 0))
 (.near 496 1 0)))
 (.near 526 5 0))
 (.near 526 4 0)))))))))
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.triangle 3 1 8)
 (.fork 2 1
 (.triangle 2 1 8)
 (.fork 9 0
 (.reject 654820258305)
 (.fork 8 0
 (.fork 7 0
 (.reject 654820258305)
 (.fork 6 0
 (.reject 654820258305)
 (.fork 5 0
 (.reject 654820258305)
 (.fork 4 0
 (.reject 654820258305)
 (.near 526 8 0)))))
 (.fork 7 0
 (.fork 6 0
 (.reject 650793726465)
 (.fork 5 0
 (.reject 650793726465)
 (.fork 4 0
 (.reject 654819275280)
 (.near 526 7 0))))
 (.fork 6 0
 (.reject 654568600080)
 (.fork 5 0
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 5)
 (.fork 2 0
 (.fork 1 0
 (.profile 176152864065 356)
 (.near 496 2 0))
 (.near 496 1 0)))
 (.near 526 5 0))
 (.near 526 4 0))))))))))))
 (.fork 7 1
 (.reject 650793726480)
 (.fork 6 1
 (.reject 654568600080)
 (.fork 5 1
 (.fork 4 1
 (.fork 3 1
 (.triangle 3 1 5)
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
 (.fork 3 0
 (.triangle 3 0 5)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 5)
 (.profile 622829462850 251))
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 496 2 1))))
 (.fork 3 0
 (.triangle 3 0 5)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 5)
 (.profile 622829462850 316))
 (.fork 1 0
 (.triangle 1 0 5)
 (.near 496 2 1)))))
 (.fork 4 0
 (.reject 654819275280)
 (.near 526 2 1)))))))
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
 (.fork 3 0
 (.triangle 3 0 5)
 (.fork 2 0
 (.reject 654820258305)
 (.near 496 1 0)))
 (.near 526 5 0))
 (.near 526 4 0))))))))
 (.fork 3 1
 (.triangle 3 1 5)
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
 (.triangle 3 0 5)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 5)
 (.profile 640628965635 19))
 (.near 498 5 1))))
 (.fork 4 0
 (.fork 3 0
 (.triangle 3 0 4)
 (.fork 2 0
 (.fork 1 0
 (.triangle 1 0 2)
 (.profile 618802931010 317))
 (.near 498 5 1)))
 (.near 526 2 1)))))))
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
 (.near 526 5 0))
 (.near 526 4 0)))))))))
 (.fork 4 1
 (.reject 654819275280)
 (.fork 3 1
 (.reject 242503422480)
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
 (.near 526 4 0))))))))))))))))
theorem ok37 : test tenAtlas 614652355849752846605672775680 649280793937924558108907014145 block37 = true := by decide +kernel


end Erdos151.Order67.Master.TenReplay
