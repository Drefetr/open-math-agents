import Order67G11CoreExcessCheck

/-! Generated link trees, verified by kernel reduction. -/
namespace Erdos151.Order67.G11Core.Excess
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def block0 : Tree 8 :=
  (.triangle 0 1 2)
theorem ok0 : valid 788998 0 block0 = true := by decide +kernel

def block1 : Tree 8 :=
  (.triangle 0 1 3)
theorem ok1 : valid 402919950 526336 block1 = true := by decide +kernel

def block2 : Tree 8 :=
  (.triangle 0 2 3)
theorem ok2 : valid 673448462 268965888 block2 = true := by decide +kernel

def block3 : Tree 8 :=
  (.fork 1 4
 (.triangle 0 1 4)
 (.fork 2 4
 (.triangle 0 2 4)
 (.fork 3 4
 (.triangle 0 3 4)
 (.fork 0 5
 (.fork 1 5
 (.triangle 0 1 5)
 (.fork 2 5
 (.triangle 0 2 5)
 (.fork 3 5
 (.triangle 0 3 5)
 (.fork 4 5
 (.triangle 0 4 5)
 (.fork 0 6
 (.fork 1 6
 (.triangle 0 1 6)
 (.fork 2 6
 (.triangle 0 2 6)
 (.fork 3 6
 (.triangle 0 3 6)
 (.fork 4 6
 (.triangle 0 4 6)
 (.fork 5 6
 (.triangle 0 5 6)
 (.near 126 0 7))))))
 (.fork 1 6
 (.fork 2 6
 (.fork 3 6
 (.fork 4 6
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 62 6 7))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 62 6 7)))
 (.fork 5 6
 (.reject 1984246288 1984246288)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 62 6 7))))
 (.fork 4 6
 (.reject 1985167888 1985167888)
 (.fork 5 6
 (.reject 1984246288 1984246288)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 62 6 7)))))
 (.fork 3 6
 (.reject 1985225488 1985225488)
 (.fork 4 6
 (.reject 1985167888 1985167888)
 (.fork 5 6
 (.reject 1984246288 1984246288)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 62 6 7))))))
 (.fork 2 6
 (.reject 1985229088 1985229088)
 (.fork 3 6
 (.reject 1985225488 1985225488)
 (.fork 4 6
 (.reject 1985167888 1985167888)
 (.fork 5 6
 (.reject 1984246288 1984246288)
 (.near 126 0 7)))))))))))
 (.fork 1 5
 (.fork 2 5
 (.fork 3 5
 (.fork 4 5
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.fork 2 6
 (.fork 3 6
 (.fork 4 6
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.fork 2 7
 (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.triangle 1 5 7)
 (.near 30 6 7))
 (.fork 5 7
 (.triangle 1 5 7)
 (.near 30 6 7)))
 (.fork 4 7
 (.reject 1985167888 1985167888)
 (.fork 5 7
 (.triangle 1 5 7)
 (.near 30 6 7))))
 (.fork 3 7
 (.reject 1985225488 1985225488)
 (.fork 4 7
 (.reject 1985167888 1985167888)
 (.near 97 1 7))))
 (.fork 2 7
 (.reject 1985229088 1985229088)
 (.fork 3 7
 (.reject 1985225488 1985225488)
 (.near 97 4 7))))))
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.fork 2 7
 (.fork 3 7
 (.reject 1126655233 1126655233)
 (.fork 4 7
 (.fork 5 7
 (.triangle 1 5 7)
 (.near 30 6 7))
 (.fork 5 7
 (.triangle 1 5 7)
 (.near 30 6 7))))
 (.fork 3 7
 (.reject 1985225488 1985225488)
 (.fork 4 7
 (.fork 5 7
 (.triangle 1 5 7)
 (.near 30 6 7))
 (.near 97 1 7))))
 (.fork 2 7
 (.reject 1985229088 1985229088)
 (.fork 3 7
 (.reject 1985225488 1985225488)
 (.near 97 4 7)))))))
 (.fork 4 6
 (.reject 1985167888 1985167888)
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.fork 2 7
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.fork 4 7
 (.reject 1733571088 1733571088)
 (.fork 5 7
 (.triangle 1 5 7)
 (.near 30 6 7))))
 (.fork 3 7
 (.fork 4 7
 (.reject 1733567248 1733567248)
 (.fork 5 7
 (.triangle 1 5 7)
 (.near 30 6 7)))
 (.fork 4 7
 (.reject 1985167888 1985167888)
 (.near 97 1 7))))
 (.fork 2 7
 (.reject 1985229088 1985229088)
 (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.triangle 3 5 7)
 (.near 30 6 7))
 (.near 97 3 7))
 (.near 97 4 7))))))))
 (.fork 3 6
 (.reject 1985225488 1985225488)
 (.fork 4 6
 (.reject 1985167888 1985167888)
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.fork 4 7
 (.reject 1733571088 1733571088)
 (.near 97 1 7))))
 (.fork 2 7
 (.fork 3 7
 (.reject 1733570848 1733570848)
 (.fork 4 7
 (.reject 1985167888 1985167888)
 (.near 97 2 7)))
 (.fork 3 7
 (.reject 1985225488 1985225488)
 (.near 97 4 7)))))))))
 (.fork 2 6
 (.reject 1985229088 1985229088)
 (.fork 3 6
 (.reject 1985225488 1985225488)
 (.fork 4 6
 (.reject 1985167888 1985167888)
 (.fork 5 6
 (.reject 1979986453 1979986453)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 94 5 7))))))))
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.fork 2 6
 (.fork 3 6
 (.fork 4 6
 (.reject 1969500688 1969500688)
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.fork 2 7
 (.reject 1126655233 1126655233)
 (.fork 3 7
 (.reject 1985225488 1985225488)
 (.fork 4 7
 (.fork 5 7
 (.triangle 1 5 7)
 (.near 30 6 7))
 (.near 97 1 7))))
 (.fork 2 7
 (.reject 1985229088 1985229088)
 (.fork 3 7
 (.reject 1985225488 1985225488)
 (.near 97 4 7)))))))
 (.fork 4 6
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.fork 2 7
 (.reject 1126655233 1126655233)
 (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.triangle 1 5 7)
 (.near 30 6 7))
 (.fork 5 7
 (.triangle 1 5 7)
 (.near 30 6 7)))
 (.fork 4 7
 (.reject 1969439248 1969439248)
 (.near 97 1 7))))
 (.fork 2 7
 (.reject 1985229088 1985229088)
 (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.triangle 3 5 7)
 (.near 30 6 7))
 (.near 97 3 7))
 (.near 97 4 7))))))
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.fork 2 7
 (.reject 1126655233 1126655233)
 (.fork 3 7
 (.reject 1126655233 1126655233)
 (.fork 4 7
 (.fork 5 7
 (.triangle 1 5 7)
 (.near 30 6 7))
 (.near 97 1 7))))
 (.fork 2 7
 (.reject 1985229088 1985229088)
 (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.triangle 3 5 7)
 (.near 30 6 7))
 (.near 97 3 7))
 (.near 97 4 7))))))))
 (.fork 3 6
 (.reject 1985225488 1985225488)
 (.fork 4 6
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.fork 4 7
 (.fork 5 7
 (.triangle 1 5 7)
 (.near 30 6 7))
 (.near 97 1 7))))
 (.fork 2 7
 (.fork 3 7
 (.reject 1733570848 1733570848)
 (.fork 4 7
 (.fork 5 7
 (.triangle 2 5 7)
 (.near 30 6 7))
 (.near 97 2 7)))
 (.fork 3 7
 (.reject 1985225488 1985225488)
 (.near 97 4 7))))))
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.fork 4 7
 (.reject 1733571088 1733571088)
 (.near 97 1 7))))
 (.fork 2 7
 (.fork 3 7
 (.reject 1733570848 1733570848)
 (.fork 4 7
 (.reject 1733570848 1733570848)
 (.near 97 2 7)))
 (.fork 3 7
 (.reject 1985225488 1985225488)
 (.near 97 4 7)))))))))
 (.fork 2 6
 (.reject 1985229088 1985229088)
 (.fork 3 6
 (.reject 1985225488 1985225488)
 (.fork 4 6
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.fork 4 7
 (.fork 5 7
 (.reject 1946563093 1946563093)
 (.near 94 4 6))
 (.near 97 5 6))))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.near 97 4 7))))))
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 94 5 7))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 94 5 7)))))))))
 (.fork 4 5
 (.reject 1985167888 1985167888)
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.fork 2 6
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.reject 1969500688 1969500688)
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1126655233 1126655233)
 (.fork 2 7
 (.reject 1985229088 1985229088)
 (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.fork 6 7
 .profile
 (.near 30 5 7))
 (.near 30 6 7))
 (.near 97 3 7))
 (.near 97 4 7))))))))
 (.fork 3 6
 (.fork 4 6
 (.reject 1969496848 1969496848)
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1969496848 1969496848)
 (.fork 4 7
 (.fork 5 7
 (.triangle 1 5 7)
 (.near 30 6 7))
 (.near 97 1 7))))
 (.fork 2 7
 (.fork 3 7
 (.fork 4 7
 (.reject 1733570848 1733570848)
 (.fork 5 7
 (.triangle 2 5 7)
 (.near 30 6 7)))
 (.fork 4 7
 (.fork 5 7
 (.triangle 2 5 7)
 (.near 30 6 7))
 (.near 97 2 7)))
 (.fork 3 7
 (.reject 1969496848 1969496848)
 (.near 97 4 7)))))))
 (.fork 4 6
 (.reject 1985167888 1985167888)
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.fork 4 7
 (.reject 1733571088 1733571088)
 (.near 97 1 7))))
 (.fork 2 7
 (.fork 3 7
 (.reject 1733570848 1733570848)
 (.fork 4 7
 (.reject 1985167888 1985167888)
 (.near 97 2 7)))
 (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.fork 6 7
 .profile
 (.near 30 5 7))
 (.near 30 6 7))
 (.near 97 3 7))
 (.near 97 4 7)))))))))
 (.fork 2 6
 (.reject 1985229088 1985229088)
 (.fork 3 6
 (.fork 4 6
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1969361968 1969361968)
 (.fork 4 7
 (.reject 1985167888 1985167888)
 (.near 97 5 6))))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1969361968 1969361968)
 (.near 97 4 7))))))
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.fork 4 7
 (.reject 1733571088 1733571088)
 (.fork 5 7
 (.reject 1124557333 1124557333)
 (.near 94 3 6)))
 (.fork 4 7
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 .profile)
 (.near 86 0 3))
 (.near 97 5 6))))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.fork 4 7
 (.reject 1733571088 1733571088)
 (.near 97 3 7))
 (.near 97 4 7)))))))
 (.fork 4 6
 (.reject 1985167888 1985167888)
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 94 5 7))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 94 5 7))))))))))
 (.fork 3 5
 (.reject 1985225488 1985225488)
 (.fork 4 5
 (.reject 1985167888 1985167888)
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.reject 1969500688 1969500688)
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.fork 4 7
 (.reject 1733571088 1733571088)
 (.near 97 1 7))))
 (.near 124 0 1)))))))
 (.fork 2 6
 (.fork 3 6
 (.reject 1969500448 1969500448)
 (.fork 4 6
 (.reject 1985167888 1985167888)
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1969500448 1969500448)
 (.fork 3 7
 (.fork 4 7
 (.reject 1733567248 1733567248)
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.near 60 0 1))
 (.near 90 0 2)))
 (.fork 4 7
 (.reject 1985167888 1985167888)
 (.near 97 5 6))))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1969500448 1969500448)
 (.fork 3 7
 (.fork 4 7
 (.reject 1733567248 1733567248)
 (.near 97 3 7))
 (.near 97 4 7))))))))
 (.fork 3 6
 (.reject 1985225488 1985225488)
 (.fork 4 6
 (.reject 1985167888 1985167888)
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 94 5 7))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 94 5 7)))))))))))
 (.fork 2 5
 (.reject 1985229088 1985229088)
 (.fork 3 5
 (.reject 1985225488 1985225488)
 (.fork 4 5
 (.reject 1985167888 1985167888)
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.reject 1969500688 1969500688)
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 62 6 7))
 (.near 126 0 7)))))))))))))))
theorem ok3 : valid 68853957150 807933952 block3 = true := by decide +kernel

def block4 : Tree 8 :=
  (.fork 1 4
 (.fork 2 4
 (.fork 3 4
 (.fork 0 5
 (.reject 1984246288 1984246288)
 (.fork 1 5
 (.fork 2 5
 (.fork 3 5
 (.fork 4 5
 (.triangle 1 4 5)
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1983009793 1983009793)
 (.fork 2 6
 (.reject 1985229088 1985229088)
 (.fork 3 6
 (.reject 1985225488 1985225488)
 (.fork 4 6
 (.reject 1983009793 1983009793)
 (.fork 5 6
 (.reject 1984246288 1984246288)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.near 113 3 7)))))))))))
 (.fork 4 5
 (.triangle 1 4 5)
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1983009793 1983009793)
 (.fork 2 6
 (.reject 1985229088 1985229088)
 (.fork 3 6
 (.fork 4 6
 (.triangle 3 4 6)
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1377264643 1131546193)
 (.near 113 5 6)))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.near 113 3 7))))))
 (.fork 4 6
 (.reject 1983009793 1983009793)
 (.fork 5 6
 (.reject 1983009793 1983009793)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.near 113 3 7))))))))))))
 (.fork 3 5
 (.reject 1985225488 1985225488)
 (.fork 4 5
 (.triangle 1 4 5)
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1931891713 1949459713)
 (.fork 2 6
 (.fork 3 6
 (.reject 1969500448 1969500448)
 (.fork 4 6
 (.triangle 2 4 6)
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1969500448 1969500448)
 (.fork 3 7
 (.fork 4 7
 (.triangle 3 4 7)
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.near 46 1 5))
 (.near 78 2 6)))
 (.near 113 5 6)))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1969500448 1969500448)
 (.near 113 3 7)))))))
 (.fork 3 6
 (.reject 1985225488 1985225488)
 (.fork 4 6
 (.reject 1984967188 1984967188)
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.near 49 6 7)))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.near 113 3 7)))))))))))))
 (.fork 2 5
 (.reject 1985229088 1985229088)
 (.fork 3 5
 (.reject 1985225488 1985225488)
 (.fork 4 5
 (.reject 1984967188 1984967188)
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.reject 1969500688 1969500688)
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.near 49 6 7)))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 110 4 7)))))))))))))
 (.fork 0 5
 (.reject 1984246288 1984246288)
 (.fork 1 5
 (.fork 2 5
 (.reject 1983009793 1983009793)
 (.fork 3 5
 (.fork 4 5
 (.triangle 1 4 5)
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1983009793 1983009793)
 (.fork 2 6
 (.fork 3 6
 (.fork 4 6
 (.triangle 2 4 6)
 (.fork 5 6
 (.triangle 3 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1969500448 1969500448)
 (.near 113 3 7))))))
 (.fork 4 6
 (.triangle 2 4 6)
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1399940098 1400004673)
 (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.triangle 3 5 7)
 (.fork 6 7
 .profile
 .profile))
 (.fork 5 7
 (.triangle 3 5 7)
 (.near 78 2 6)))
 (.near 113 5 6)))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1399940098 1400004673)
 (.near 113 3 7)))))))
 (.fork 3 6
 (.reject 1984242448 1984242448)
 (.fork 4 6
 (.reject 1983009793 1983009793)
 (.fork 5 6
 (.reject 1984242448 1984242448)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.near 113 3 7)))))))))))
 (.fork 4 5
 (.triangle 1 4 5)
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1983009793 1983009793)
 (.fork 2 6
 (.fork 3 6
 (.reject 1969500448 1969500448)
 (.fork 4 6
 (.triangle 2 4 6)
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1969500448 1969500448)
 (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.reject 1731351553 1731351553)
 (.fork 6 7
 (.reject 1969500448 1969500448)
 .profile))
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.near 46 1 5))
 (.near 78 2 6)))
 (.near 113 5 6)))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1969500448 1969500448)
 (.near 113 3 7)))))))
 (.fork 3 6
 (.fork 4 6
 (.reject 1983009793 1983009793)
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.fork 4 7
 (.reject 1733571088 1733571088)
 (.fork 5 7
 (.fork 6 7
 (.triangle 3 6 7)
 (.near 46 1 5))
 (.near 78 3 6)))
 (.near 113 5 6)))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.near 113 3 7))))))
 (.fork 4 6
 (.reject 1983009793 1983009793)
 (.fork 5 6
 (.reject 1983009793 1983009793)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.near 113 3 7)))))))))))))
 (.fork 2 5
 (.reject 1985229088 1985229088)
 (.fork 3 5
 (.fork 4 5
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.fork 4 6
 (.reject 1982878228 1982878228)
 (.fork 5 6
 (.triangle 3 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1108829443 1126630993)
 (.near 113 4 5)))))))
 (.fork 4 6
 (.reject 1982878228 1982878228)
 (.fork 5 6
 (.reject 1982878228 1982878228)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.near 113 4 5)))))))))))
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.fork 4 6
 (.reject 1969500688 1969500688)
 (.fork 5 6
 (.triangle 3 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.near 113 3 7))))))
 (.fork 4 6
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.near 49 6 7)))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.near 49 6 7))))))
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.near 49 6 7)))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.near 113 3 7)))))))))))
 (.fork 4 5
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.reject 1982878228 1982878228)
 (.fork 5 6
 (.reject 1982878228 1982878228)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 110 4 7))))))))
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.reject 1969500688 1969500688)
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.near 49 6 7)))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 110 4 7))))))))))))))
 (.fork 3 4
 (.reject 1985225488 1985225488)
 (.fork 0 5
 (.reject 1984246288 1984246288)
 (.fork 1 5
 (.fork 2 5
 (.reject 1984246288 1984246288)
 (.fork 3 5
 (.reject 1984246288 1984246288)
 (.fork 4 5
 (.triangle 1 4 5)
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1983009793 1983009793)
 (.fork 2 6
 (.fork 3 6
 (.reject 1967534368 1952788768)
 (.fork 4 6
 (.fork 5 6
 (.reject 1983009793 1983009793)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.fork 4 7
 (.reject 1417031968 1417031968)
 (.fork 5 7
 (.fork 6 7
 (.triangle 2 6 7)
 (.near 53 0 2))
 (.near 78 2 6))))
 (.fork 3 7
 (.fork 4 7
 (.reject 1983009793 1983009793)
 (.fork 5 7
 (.fork 6 7
 .profile
 (.near 60 0 1))
 (.near 74 0 2)))
 (.near 113 4 6))))))
 (.fork 5 6
 (.reject 1984246288 1984246288)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.near 113 2 7))
 (.near 113 3 7)))))))
 (.fork 3 6
 (.reject 1985225488 1985225488)
 (.fork 4 6
 (.reject 1983009793 1983009793)
 (.fork 5 6
 (.reject 1984246288 1984246288)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.near 124 0 1))))))))))))
 (.fork 2 5
 (.fork 3 5
 (.reject 1984246048 1984246048)
 (.fork 4 5
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1984246048 1984246048)
 (.fork 3 6
 (.fork 4 6
 (.fork 5 6
 (.triangle 4 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1969496848 1969496848)
 (.fork 4 7
 (.reject 1931502868 1931502868)
 (.near 97 1 4)))))))
 (.fork 5 6
 (.reject 1984246048 1984246048)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1417027888 1417024288)
 (.near 113 4 5)))))))
 (.fork 4 6
 (.fork 5 6
 (.triangle 4 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.fork 4 7
 (.reject 1931502868 1931502868)
 (.near 97 1 4)))))))
 (.fork 5 6
 (.reject 1984246048 1984246048)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.near 113 4 5)))))))))))
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1984246048 1984246048)
 (.fork 3 6
 (.fork 4 6
 (.reject 1969496848 1969496848)
 (.fork 5 6
 (.reject 1984246048 1984246048)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.near 113 3 7))))))
 (.fork 4 6
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.near 49 6 7)))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.near 49 6 7))))))
 (.fork 5 6
 (.reject 1984246048 1984246048)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.near 113 3 7))))))))))))
 (.fork 3 5
 (.reject 1985225488 1985225488)
 (.fork 4 5
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.fork 5 6
 (.triangle 4 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 110 4 7)))
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.near 81 5 7)))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 110 4 7))))))))
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.reject 1969500688 1969500688)
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.near 49 6 7)))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 110 4 7)))))))))))))))
 (.fork 2 4
 (.reject 1985229088 1985229088)
 (.fork 3 4
 (.reject 1985225488 1985225488)
 (.fork 0 5
 (.reject 1984246288 1984246288)
 (.fork 1 5
 (.reject 1984246288 1984246288)
 (.fork 2 5
 (.reject 1984246288 1984246288)
 (.fork 3 5
 (.reject 1984246288 1984246288)
 (.fork 4 5
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.fork 5 6
 (.triangle 4 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 110 4 7)))
 (.fork 5 6
 (.reject 1984246288 1984246288)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 94 5 7))))))))
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.reject 1969500688 1969500688)
 (.fork 5 6
 (.reject 1984246288 1984246288)
 (.near 126 0 7)))))))))))))))
theorem ok4 : valid 134480398 69527410704 block4 = true := by decide +kernel

def block5 : Tree 8 :=
  .fork 0 4 block3 block4
theorem ok5 : valid 134480398 807933952 block5 = true := compose (i := 0) (j := 4) (y := 134480398) (n := 807933952) ok3 ok4

def block6 : Tree 8 :=
  .fork 2 3 block2 block5
theorem ok6 : valid 134480398 268965888 block6 = true := compose (i := 2) (j := 3) (y := 134480398) (n := 268965888) ok2 ok5

def block7 : Tree 8 :=
  .fork 1 3 block1 block6
theorem ok7 : valid 134480398 526336 block7 = true := compose (i := 1) (j := 3) (y := 134480398) (n := 526336) ok1 ok6

def block8 : Tree 8 :=
  (.fork 1 3
 (.fork 2 3
 (.fork 0 4
 (.reject 1985167888 1985167888)
 (.fork 1 4
 (.reject 1985225473 1985225473)
 (.fork 2 4
 (.reject 1985229088 1985229088)
 (.fork 3 4
 (.reject 1985225473 1985225473)
 (.fork 0 5
 (.reject 1984246288 1984246288)
 (.fork 1 5
 (.reject 1984246288 1984246288)
 (.fork 2 5
 (.reject 1984246288 1984246288)
 (.fork 3 5
 (.reject 1984246288 1984246288)
 (.fork 4 5
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.fork 5 6
 (.triangle 4 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.near 105 4 7)))))
 (.fork 5 6
 (.reject 1984246288 1984246288)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.near 89 5 7))))))))))
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.reject 1969500688 1969500688)
 (.fork 5 6
 (.reject 1984246288 1984246288)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 118 3 7)))))))))))))))))
 (.fork 0 4
 (.reject 1985167888 1985167888)
 (.fork 1 4
 (.reject 1985225473 1985225473)
 (.fork 2 4
 (.fork 3 4
 (.fork 0 5
 (.reject 1984246288 1984246288)
 (.fork 1 5
 (.reject 1984246288 1984246288)
 (.fork 2 5
 (.reject 1985167648 1985167648)
 (.fork 3 5
 (.reject 1985225473 1985225473)
 (.fork 4 5
 (.reject 1985167648 1985167648)
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.reject 1969500688 1969500688)
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.fork 4 7
 (.reject 1733571088 1733571088)
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.near 38 3 4))
 (.near 70 3 4)))))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.near 121 3 4)))))))))))))))
 (.fork 0 5
 (.reject 1984246288 1984246288)
 (.fork 1 5
 (.reject 1984246288 1984246288)
 (.fork 2 5
 (.reject 1985167648 1985167648)
 (.fork 3 5
 (.fork 4 5
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1984242433 1984242433)
 (.fork 4 6
 (.reject 1985167648 1985167648)
 (.fork 5 6
 (.reject 1984242433 1984242433)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.near 89 5 7))))))))))
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1984242433 1984242433)
 (.fork 4 6
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.fork 4 7
 (.reject 1969439008 1969439008)
 (.near 102 5 6))))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.near 102 4 7))))))
 (.fork 5 6
 (.reject 1984242433 1984242433)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.near 89 5 7)))))))))))
 (.fork 4 5
 (.reject 1985167648 1985167648)
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.reject 1969500688 1969500688)
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.near 57 6 7))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.near 121 2 7)))))))))))))))
 (.fork 3 4
 (.reject 1985225473 1985225473)
 (.fork 0 5
 (.reject 1984246288 1984246288)
 (.fork 1 5
 (.reject 1984246288 1984246288)
 (.fork 2 5
 (.reject 1984246288 1984246288)
 (.fork 3 5
 (.reject 1984246288 1984246288)
 (.fork 4 5
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.fork 5 6
 (.triangle 4 5 6)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.near 105 4 7)))))
 (.fork 5 6
 (.reject 1984246288 1984246288)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.near 89 5 7))))))))))
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.reject 1969500688 1969500688)
 (.fork 5 6
 (.reject 1984246288 1984246288)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 118 3 7))))))))))))))))))
 (.fork 2 3
 (.reject 1985229088 1985229088)
 (.fork 0 4
 (.reject 1985167888 1985167888)
 (.fork 1 4
 (.reject 1985167888 1985167888)
 (.fork 2 4
 (.reject 1985167888 1985167888)
 (.fork 3 4
 (.fork 0 5
 (.reject 1984246288 1984246288)
 (.fork 1 5
 (.reject 1984246288 1984246288)
 (.fork 2 5
 (.reject 1984246288 1984246288)
 (.fork 3 5
 (.fork 4 5
 (.triangle 3 4 5)
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1981875523 1981875523)
 (.fork 4 6
 (.reject 1981875523 1981875523)
 (.fork 5 6
 (.reject 1984246288 1984246288)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 118 3 7)))))))))
 (.fork 4 5
 (.reject 1985167888 1985167888)
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.reject 1969500688 1969500688)
 (.fork 5 6
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.fork 3 7
 (.reject 1733571088 1733571088)
 (.near 49 6 7)))))
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 110 4 7)))))))))))))
 (.fork 0 5
 (.reject 1984246288 1984246288)
 (.fork 1 5
 (.reject 1984246288 1984246288)
 (.fork 2 5
 (.reject 1984246288 1984246288)
 (.fork 3 5
 (.reject 1984246288 1984246288)
 (.fork 4 5
 (.reject 1985167888 1985167888)
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.reject 1969500688 1969500688)
 (.fork 5 6
 (.reject 1984246288 1984246288)
 (.near 126 0 7))))))))))))))))))
theorem ok8 : valid 262662 134744072 block8 = true := by decide +kernel

def block9 : Tree 8 :=
  .fork 0 3 block7 block8
theorem ok9 : valid 262662 526336 block9 = true := compose (i := 0) (j := 3) (y := 262662) (n := 526336) ok7 ok8

def block10 : Tree 8 :=
  .fork 1 2 block0 block9
theorem ok10 : valid 262662 0 block10 = true := compose (i := 1) (j := 2) (y := 262662) (n := 0) ok0 ok9

def block11 : Tree 8 :=
  (.fork 1 2
 (.reject 1985229313 1985229313)
 (.fork 0 3
 (.reject 1985225488 1985225488)
 (.fork 1 3
 (.reject 1985225488 1985225488)
 (.fork 2 3
 (.fork 0 4
 (.reject 1985167888 1985167888)
 (.fork 1 4
 (.reject 1985167888 1985167888)
 (.fork 2 4
 (.reject 1985220658 1985220658)
 (.fork 3 4
 (.reject 1985225488 1985225488)
 (.fork 0 5
 (.reject 1984246288 1984246288)
 (.fork 1 5
 (.reject 1984246288 1984246288)
 (.fork 2 5
 (.reject 1984246288 1984246288)
 (.fork 3 5
 (.reject 1984246288 1984246288)
 (.fork 4 5
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.reject 1983009808 1983009808)
 (.fork 5 6
 (.reject 1984246288 1984246288)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.fork 1 7
 (.reject 1733571088 1733571088)
 (.fork 2 7
 (.reject 1733571088 1733571088)
 (.near 89 5 7))))))))))
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.reject 1969500688 1969500688)
 (.fork 5 6
 (.reject 1984246288 1984246288)
 (.fork 0 7
 (.reject 1733571088 1733571088)
 (.near 118 3 7)))))))))))))))))
 (.fork 0 4
 (.reject 1985167888 1985167888)
 (.fork 1 4
 (.reject 1985167888 1985167888)
 (.fork 2 4
 (.reject 1985167888 1985167888)
 (.fork 3 4
 (.reject 1985225488 1985225488)
 (.fork 0 5
 (.reject 1984246288 1984246288)
 (.fork 1 5
 (.reject 1984246288 1984246288)
 (.fork 2 5
 (.reject 1984246288 1984246288)
 (.fork 3 5
 (.reject 1984246288 1984246288)
 (.fork 4 5
 (.reject 1985167888 1985167888)
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.fork 3 6
 (.reject 1969500688 1969500688)
 (.fork 4 6
 (.reject 1969500688 1969500688)
 (.fork 5 6
 (.reject 1984246288 1984246288)
 (.near 125 1 7))))))))))))))))))))
theorem ok11 : valid 514 262148 block11 = true := by decide +kernel

def block12 : Tree 8 :=
  .fork 0 2 block10 block11
theorem ok12 : valid 514 0 block12 = true := compose (i := 0) (j := 2) (y := 514) (n := 0) ok10 ok11

def block13 : Tree 8 :=
  (.fork 0 2
 (.reject 1985229088 1985229088)
 (.fork 1 2
 (.reject 1985229313 1985229313)
 (.fork 0 3
 (.reject 1985225488 1985225488)
 (.fork 1 3
 (.reject 1985225488 1985225488)
 (.fork 2 3
 (.reject 1985229088 1985229088)
 (.fork 0 4
 (.reject 1985167888 1985167888)
 (.fork 1 4
 (.reject 1985167888 1985167888)
 (.fork 2 4
 (.reject 1985167888 1985167888)
 (.fork 3 4
 (.reject 1985225488 1985225488)
 (.fork 0 5
 (.reject 1984246288 1984246288)
 (.fork 1 5
 (.reject 1984246288 1984246288)
 (.fork 2 5
 (.reject 1984246288 1984246288)
 (.fork 3 5
 (.reject 1984246288 1984246288)
 (.fork 4 5
 (.reject 1985167888 1985167888)
 (.fork 0 6
 (.reject 1969500688 1969500688)
 (.fork 1 6
 (.reject 1969500688 1969500688)
 (.fork 2 6
 (.reject 1969500688 1969500688)
 (.near 63 6 7))))))))))))))))))
theorem ok13 : valid 0 514 block13 = true := by decide +kernel

def block14 : Tree 8 :=
  .fork 0 1 block12 block13
theorem ok14 : valid 0 0 block14 = true := compose (i := 0) (j := 1) (y := 0) (n := 0) ok12 ok13

def plan8 := block14
theorem checked8 : valid 0 0 plan8 = true := ok14
#print axioms checked8

def block16 : Tree 9 :=
  (.triangle 0 1 2)
theorem ok16 : valid 788998 0 block16 = true := by decide +kernel

def block17 : Tree 9 :=
  (.triangle 0 1 3)
theorem ok17 : valid 402919950 526336 block17 = true := by decide +kernel

def block18 : Tree 9 :=
  (.triangle 0 2 3)
theorem ok18 : valid 673448462 268965888 block18 = true := by decide +kernel

def block19 : Tree 9 :=
  (.triangle 0 1 4)
theorem ok19 : valid 206292918814 807933952 block19 = true := by decide +kernel

def block20 : Tree 9 :=
  (.triangle 0 2 4)
theorem ok20 : valid 343736058398 138246895616 block20 = true := by decide +kernel

def block21 : Tree 9 :=
  (.triangle 0 3 4)
theorem ok21 : valid 620757254686 413128996864 block21 = true := by decide +kernel

def block22 : Tree 9 :=
  (.triangle 0 1 5)
theorem ok22 : valid 105621970240062 965032294400 block22 = true := by decide +kernel

def block23 : Tree 9 :=
  (.triangle 0 2 5)
theorem ok23 : valid 175990722789950 71333776488448 block23 = true := by decide +kernel

def block24 : Tree 9 :=
  (.triangle 0 3 5)
theorem ok24 : valid 316732497723966 212071273232384 block24 = true := by decide +kernel

def block25 : Tree 9 :=
  (.triangle 0 4 5)
theorem ok25 : valid 600402202722878 493550544910336 block25 = true := by decide +kernel

def block26 : Tree 9 :=
  (.fork 1 6
 (.triangle 0 1 6)
 (.fork 2 6
 (.triangle 0 2 6)
 (.fork 3 6
 (.triangle 0 3 6)
 (.fork 4 6
 (.triangle 0 4 6)
 (.fork 5 6
 (.triangle 0 5 6)
 (.fork 0 7
 (.fork 1 7
 (.triangle 0 1 7)
 (.fork 2 7
 (.triangle 0 2 7)
 (.fork 3 7
 (.triangle 0 3 7)
 (.fork 4 7
 (.triangle 0 4 7)
 (.fork 5 7
 (.triangle 0 5 7)
 (.fork 6 7
 (.triangle 0 6 7)
 (.near 254 0 8)))))))
 (.fork 1 7
 (.fork 2 7
 (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 126 7 8))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 126 7 8)))
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 126 7 8))))
 (.fork 5 7
 (.reject 36343984656 36343984656)
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 126 7 8)))))
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.reject 36343984656 36343984656)
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 126 7 8))))))
 (.fork 3 7
 (.reject 36344963856 36344963856)
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.reject 36343984656 36343984656)
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 126 7 8)))))))
 (.fork 2 7
 (.reject 36344967456 36344967456)
 (.fork 3 7
 (.reject 36344963856 36344963856)
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.reject 36343984656 36343984656)
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.near 254 0 8)))))))))))))
theorem ok26 : valid 18049651735528062 1058699521587200 block26 = true := by decide +kernel

def block27 : Tree 9 :=
  (.fork 4 6
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.fork 2 7
 (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 1 8)))))
 (.fork 2 8
 (.reject 36344967456 36344967456)
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 193 5 8)))))))
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.near 193 1 8)))))
 (.fork 2 8
 (.reject 36344967456 36344967456)
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 193 5 8))))))))
 (.fork 5 7
 (.reject 36343984656 36343984656)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))))
 (.fork 4 8
 (.fork 5 8
 (.reject 32318374416 32318374416)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 1 8)))))
 (.fork 2 8
 (.reject 36344967456 36344967456)
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.triangle 4 6 8)
 (.near 62 7 8))
 (.near 193 4 8))
 (.near 193 5 8)))))))))
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.reject 36343984656 36343984656)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))))
 (.fork 3 8
 (.fork 4 8
 (.reject 32318432016 32318432016)
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 1 8)))))
 (.fork 2 8
 (.reject 36344967456 36344967456)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.reject 32318297136 32318297136)
 (.fork 6 8
 (.triangle 3 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 3 8)))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 193 5 8))))))))))
 (.fork 3 7
 (.reject 36344963856 36344963856)
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.reject 36343984656 36343984656)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.near 193 1 8)))))
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435616 32318435616)
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 2 8))))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 193 5 8)))))))))))
 (.fork 2 7
 (.reject 36344967456 36344967456)
 (.fork 3 7
 (.reject 36344963856 36344963856)
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.reject 36343984656 36343984656)
 (.fork 6 7
 (.reject 36244304406 36244304406)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 190 6 8)))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.fork 2 7
 (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.near 193 1 8)))))
 (.fork 2 8
 (.reject 36344967456 36344967456)
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 193 5 8))))))))
 (.fork 5 7
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 36092326416 36092326416)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))))
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.reject 36092326416 36092326416)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.reject 36092326416 36092326416)
 (.near 193 1 8)))))
 (.fork 2 8
 (.reject 36344967456 36344967456)
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.triangle 4 6 8)
 (.near 62 7 8))
 (.near 193 4 8))
 (.near 193 5 8)))))))
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))))
 (.fork 4 8
 (.fork 5 8
 (.reject 32318374416 32318374416)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.near 193 1 8)))))
 (.fork 2 8
 (.reject 36344967456 36344967456)
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.triangle 4 6 8)
 (.near 62 7 8))
 (.near 193 4 8))
 (.near 193 5 8)))))))))
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))))
 (.fork 3 8
 (.fork 4 8
 (.reject 32318432016 32318432016)
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.near 193 1 8)))))
 (.fork 2 8
 (.reject 36344967456 36344967456)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.triangle 3 6 8)
 (.near 62 7 8))
 (.fork 6 8
 (.triangle 3 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.fork 6 8
 (.triangle 3 6 8)
 (.near 62 7 8))
 (.near 193 3 8)))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 193 5 8)))))))
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))))
 (.fork 3 8
 (.fork 4 8
 (.reject 32318432016 32318432016)
 (.fork 5 8
 (.reject 32318432016 32318432016)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.near 193 1 8)))))
 (.fork 2 8
 (.reject 36344967456 36344967456)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.reject 32318297136 32318297136)
 (.fork 6 8
 (.triangle 3 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.fork 6 8
 (.triangle 3 6 8)
 (.near 62 7 8))
 (.near 193 3 8)))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 193 5 8))))))))))
 (.fork 3 7
 (.reject 36344963856 36344963856)
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.near 193 1 8)))))
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435616 32318435616)
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.fork 5 8
 (.fork 6 8
 (.triangle 2 6 8)
 (.near 62 7 8))
 (.near 193 2 8))))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 193 5 8)))))))
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.near 193 1 8)))))
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435616 32318435616)
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.fork 5 8
 (.reject 32318435616 32318435616)
 (.near 193 2 8))))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 193 5 8)))))))))))
 (.fork 2 7
 (.reject 36344967456 36344967456)
 (.fork 3 7
 (.reject 36344963856 36344963856)
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.fork 6 8
 (.reject 35709530646 35709530646)
 (.near 190 5 7))
 (.near 193 6 7)))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 193 5 8)))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 190 6 8))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 190 6 8))))))))))
 (.fork 5 6
 (.reject 36343984656 36343984656)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.fork 2 7
 (.fork 3 7
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))))
 (.fork 4 8
 (.fork 5 8
 (.reject 31815057936 28040184336)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 1 8)))))
 (.fork 2 8
 (.reject 36344967456 36344967456)
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.fork 7 8
 .profile
 (.near 62 6 8))
 (.near 62 7 8))
 (.near 193 4 8))
 (.near 193 5 8)))))))))
 (.fork 4 7
 (.fork 5 7
 (.reject 36093248016 36093248016)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 36093248016 36093248016)
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))))
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.reject 32318432016 32318432016)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))))
 (.fork 4 8
 (.reject 36093248016 36093248016)
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.near 193 1 8)))))
 (.fork 2 8
 (.reject 36344967456 36344967456)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.triangle 3 6 8)
 (.near 62 7 8))
 (.fork 6 8
 (.triangle 3 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.fork 6 8
 (.triangle 3 6 8)
 (.near 62 7 8))
 (.near 193 3 8)))
 (.fork 4 8
 (.reject 36093248016 36093248016)
 (.near 193 5 8))))))))
 (.fork 5 7
 (.reject 36343984656 36343984656)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))))
 (.fork 3 8
 (.fork 4 8
 (.reject 32318432016 32318432016)
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))))
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 1 8)))))
 (.fork 2 8
 (.reject 36344967456 36344967456)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.triangle 3 6 8)
 (.near 62 7 8))
 (.fork 6 8
 (.triangle 3 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 3 8)))
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.fork 7 8
 .profile
 (.near 62 6 8))
 (.near 62 7 8))
 (.near 193 4 8))
 (.near 193 5 8))))))))))
 (.fork 3 7
 (.reject 36344963856 36344963856)
 (.fork 4 7
 (.fork 5 7
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 36091089936 36091089936)
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 1 8)))))
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435616 32318435616)
 (.fork 4 8
 (.fork 5 8
 (.reject 36091089936 36091089936)
 (.fork 6 8
 (.triangle 2 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 2 8))))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.fork 4 8
 (.reject 36091089936 36091089936)
 (.near 193 5 8)))))))
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))
 (.near 193 1 8)))))
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435616 32318435616)
 (.fork 4 8
 (.fork 5 8
 (.reject 32318435616 32318435616)
 (.fork 6 8
 (.triangle 2 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.fork 6 8
 (.triangle 2 6 8)
 (.near 62 7 8))
 (.near 193 2 8))))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.fork 7 8
 (.triangle 4 7 8)
 (.near 62 6 8))
 (.near 62 7 8))
 (.near 193 4 8))
 (.near 193 5 8))))))))
 (.fork 5 7
 (.reject 36343984656 36343984656)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.near 193 1 8)))))
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435616 32318435616)
 (.fork 4 8
 (.reject 32318435616 32318435616)
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 2 8))))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.fork 7 8
 .profile
 (.near 62 6 8))
 (.near 62 7 8))
 (.near 193 4 8))
 (.near 193 5 8)))))))))))
 (.fork 2 7
 (.reject 36344967456 36344967456)
 (.fork 3 7
 (.reject 36344963856 36344963856)
 (.fork 4 7
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.fork 7 8
 (.triangle 4 7 8)
 .profile)
 (.fork 7 8
 (.triangle 4 7 8)
 (.near 62 6 7)))
 (.fork 6 8
 (.fork 7 8
 (.triangle 4 7 8)
 .profile)
 (.fork 7 8
 (.triangle 4 7 8)
 (.near 62 6 7))))
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 6 7)))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.reject 32318435856 32318435856)
 (.near 62 7 8))
 (.near 193 4 8))
 (.near 193 5 8)))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.reject 22557438486 22557438486)
 (.near 190 4 7)))
 (.fork 5 8
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 .profile)
 (.near 174 0 4))
 (.near 193 6 7)))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.near 193 4 8))
 (.near 193 5 8))))))))
 (.fork 5 7
 (.reject 36343984656 36343984656)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 190 6 8))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 190 6 8)))))))))))
theorem ok27 : valid 252236840965538366 19073098031069248 block27 = true := by decide +kernel

def block28 : Tree 9 :=
  (.fork 4 6
 (.reject 36344906256 36344906256)
 (.fork 5 6
 (.reject 36343984656 36343984656)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.fork 2 7
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))))
 (.fork 3 8
 (.fork 4 8
 (.reject 31815115536 28040241936)
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8))))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 1 8)))))
 (.fork 2 8
 (.reject 36344967456 36344967456)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.reject 31814980656 28040107056)
 (.fork 6 8
 (.fork 7 8
 (.tiny 5)
 (.near 62 6 8))
 (.near 62 7 8)))
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 3 8)))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 193 5 8))))))))))
 (.fork 3 7
 (.fork 4 7
 (.reject 36093305616 36093305616)
 (.fork 5 7
 (.reject 36343984656 36343984656)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 36093305616 36093305616)
 (.fork 4 8
 (.fork 5 8
 (.reject 32318374416 32318374416)
 (.fork 6 8
 (.triangle 1 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 1 8)))))
 (.fork 2 8
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435616 32318435616)
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.fork 6 8
 (.triangle 2 6 8)
 (.near 62 7 8))))
 (.fork 4 8
 (.fork 5 8
 (.reject 32318374176 32318374176)
 (.fork 6 8
 (.triangle 2 6 8)
 (.near 62 7 8)))
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 2 8))))
 (.fork 3 8
 (.reject 36093305616 36093305616)
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.fork 7 8
 .profile
 (.near 62 6 8))
 (.near 62 7 8))
 (.near 193 4 8))
 (.near 193 5 8)))))))))
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.reject 36343984656 36343984656)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.near 193 1 8)))))
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435616 32318435616)
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 2 8))))
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.reject 31814980656 28040107056)
 (.fork 6 8
 (.fork 7 8
 (.tiny 5)
 (.near 62 6 8))
 (.near 62 7 8)))
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 3 8)))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 193 5 8)))))))))))
 (.fork 2 7
 (.reject 36344967456 36344967456)
 (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.reject 36093170736 36093170736)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 36093170736 36093170736)
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.fork 5 8
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 .profile)
 (.fork 7 8
 (.reject 36093170736 36093170736)
 (.near 62 6 7)))
 (.near 193 6 7)))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 36093170736 36093170736)
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 193 5 8))))))))
 (.fork 5 7
 (.reject 36343984656 36343984656)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.fork 7 8
 (.triangle 3 7 8)
 (.near 73 0 3))
 (.near 190 3 7))))
 (.fork 4 8
 (.fork 5 8
 (.reject 32318374416 32318374416)
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 (.tiny 5))
 (.near 182 0 3)))
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 6 7)))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.near 193 3 8)))
 (.fork 4 8
 (.fork 5 8
 (.reject 32318374416 32318374416)
 (.near 193 4 8))
 (.near 193 5 8)))))))))
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.reject 36343984656 36343984656)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 190 6 8))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 190 6 8)))))))))))
theorem ok28 : valid 108121644299747902 163188294696859712 block28 = true := by decide +kernel

def block29 : Tree 9 :=
  .fork 3 6 block27 block28
theorem ok29 : valid 108121644299747902 19073098031069248 block29 = true := compose (i := 3) (j := 6) (y := 108121644299747902) (n := 19073098031069248) ok27 ok28

def block30 : Tree 9 :=
  (.fork 3 6
 (.reject 36344963856 36344963856)
 (.fork 4 6
 (.reject 36344906256 36344906256)
 (.fork 5 6
 (.reject 36343984656 36343984656)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.near 193 1 8)))))
 (.near 252 0 1))))))))
 (.fork 2 7
 (.fork 3 7
 (.reject 36093309216 36093309216)
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.reject 36343984656 36343984656)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 36093309216 36093309216)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318432016 32318432016)
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 (.near 124 0 1))
 (.near 186 0 2))))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 6 7)))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 36093309216 36093309216)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318432016 32318432016)
 (.fork 5 8
 (.reject 36343984656 36343984656)
 (.near 193 3 8)))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 193 5 8))))))))))
 (.fork 3 7
 (.reject 36344963856 36344963856)
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.reject 36343984656 36343984656)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 190 6 8))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 190 6 8))))))))))))
theorem ok30 : valid 36064050245042750 91130692085774400 block30 = true := by decide +kernel

def block31 : Tree 9 :=
  .fork 2 6 block29 block30
theorem ok31 : valid 36064050245042750 19073098031069248 block31 = true := compose (i := 2) (j := 6) (y := 36064050245042750) (n := 19073098031069248) ok29 ok30

def block32 : Tree 9 :=
  (.fork 2 6
 (.reject 36344967456 36344967456)
 (.fork 3 6
 (.reject 36344963856 36344963856)
 (.fork 4 6
 (.reject 36344906256 36344906256)
 (.fork 5 6
 (.reject 36343984656 36343984656)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 126 7 8))
 (.near 254 0 8))))))))))))
theorem ok32 : valid 35253226046014 55101895050065984 block32 = true := by decide +kernel

def block33 : Tree 9 :=
  .fork 1 6 block31 block32
theorem ok33 : valid 35253226046014 19073098031069248 block33 = true := compose (i := 1) (j := 6) (y := 35253226046014) (n := 19073098031069248) ok31 ok32

def block34 : Tree 9 :=
  .fork 0 6 block26 block33
theorem ok34 : valid 35253226046014 1058699521587200 block34 = true := compose (i := 0) (j := 6) (y := 35253226046014) (n := 1058699521587200) ok26 ok33

def block35 : Tree 9 :=
  .fork 4 5 block25 block34
theorem ok35 : valid 35253226046014 493550544910336 block35 = true := compose (i := 4) (j := 5) (y := 35253226046014) (n := 493550544910336) ok25 ok34

def block36 : Tree 9 :=
  .fork 3 5 block24 block35
theorem ok36 : valid 35253226046014 212071273232384 block36 = true := compose (i := 3) (j := 5) (y := 35253226046014) (n := 212071273232384) ok24 ok35

def block37 : Tree 9 :=
  .fork 2 5 block23 block36
theorem ok37 : valid 35253226046014 71333776488448 block37 = true := compose (i := 2) (j := 5) (y := 35253226046014) (n := 71333776488448) ok23 ok36

def block38 : Tree 9 :=
  .fork 1 5 block22 block37
theorem ok38 : valid 35253226046014 965032294400 block38 = true := compose (i := 1) (j := 5) (y := 35253226046014) (n := 965032294400) ok22 ok37

def block39 : Tree 9 :=
  (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.fork 2 6
 (.fork 3 6
 (.fork 4 6
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.fork 2 7
 (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 35486393601 35486393601)
 (.fork 2 8
 (.reject 36344967456 36344967456)
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.near 225 4 8)))))))
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 35486393601 35486393601)
 (.fork 2 8
 (.reject 36344967456 36344967456)
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.near 225 4 8))))))))
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 18121975041 26896528641)
 (.fork 2 8
 (.reject 36344967456 36344967456)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.triangle 3 5 8)
 (.fork 6 8
 (.triangle 3 6 8)
 (.near 30 7 8)))
 (.near 225 3 8))
 (.near 225 4 8)))))))))
 (.fork 3 7
 (.reject 36344963856 36344963856)
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 18027603201 22601561601)
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435616 32318435616)
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 225 2 8)))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.near 225 4 8))))))))))
 (.fork 2 7
 (.reject 36344967456 36344967456)
 (.fork 3 7
 (.reject 36344963856 36344963856)
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.reject 36339724821 36339724821)
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8)))))))))))))
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.fork 2 7
 (.fork 3 7
 (.reject 35486393601 35486393601)
 (.fork 4 7
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 35486393601 35486393601)
 (.fork 2 8
 (.reject 36344967456 36344967456)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.triangle 3 5 8)
 (.fork 6 8
 (.triangle 3 6 8)
 (.near 30 7 8)))
 (.near 225 3 8))
 (.near 225 4 8)))))))
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 35486393601 35486393601)
 (.fork 2 8
 (.reject 36344967456 36344967456)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.triangle 3 5 8)
 (.fork 6 8
 (.triangle 3 6 8)
 (.near 30 7 8)))
 (.near 225 3 8))
 (.near 225 4 8)))))))))
 (.fork 3 7
 (.reject 36344963856 36344963856)
 (.fork 4 7
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 18027603201 22601561601)
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435616 32318435616)
 (.fork 4 8
 (.fork 5 8
 (.triangle 2 5 8)
 (.fork 6 8
 (.triangle 2 6 8)
 (.near 30 7 8)))
 (.near 225 2 8)))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.near 225 4 8)))))))
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 18027603201 22601561601)
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435616 32318435616)
 (.fork 4 8
 (.reject 32318435616 32318435616)
 (.near 225 2 8)))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.near 225 4 8))))))))))
 (.fork 2 7
 (.reject 36344967456 36344967456)
 (.fork 3 7
 (.reject 36344963856 36344963856)
 (.fork 4 7
 (.fork 5 7
 (.triangle 4 5 7)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.fork 5 8
 (.triangle 4 5 8)
 (.fork 6 8
 (.reject 22557438486 22557438486)
 (.near 158 4 7)))
 (.near 225 6 7))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8)))))))
 (.fork 5 7
 (.reject 36339724821 36339724821)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8))))))))))))))
 (.fork 4 6
 (.reject 36344906256 36344906256)
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.fork 2 7
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 35486393601 35486393601)
 (.fork 2 8
 (.reject 36344967456 36344967456)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.triangle 3 5 8)
 (.fork 6 8
 (.fork 7 8
 .profile
 (.near 30 6 8))
 (.near 30 7 8)))
 (.near 225 3 8))
 (.near 225 4 8)))))))))
 (.fork 3 7
 (.fork 4 7
 (.reject 36093305616 36093305616)
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 18027603201 22601561601)
 (.fork 2 8
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435616 32318435616)
 (.fork 5 8
 (.triangle 2 5 8)
 (.fork 6 8
 (.triangle 2 6 8)
 (.near 30 7 8))))
 (.fork 4 8
 (.fork 5 8
 (.triangle 2 5 8)
 (.fork 6 8
 (.triangle 2 6 8)
 (.near 30 7 8)))
 (.near 225 2 8)))
 (.fork 3 8
 (.reject 36093305616 36093305616)
 (.near 225 4 8))))))))
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 18027603201 22601561601)
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435616 32318435616)
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 225 2 8)))
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.triangle 3 5 8)
 (.fork 6 8
 (.fork 7 8
 .profile
 (.near 30 6 8))
 (.near 30 7 8)))
 (.near 225 3 8))
 (.near 225 4 8))))))))))
 (.fork 2 7
 (.reject 36344967456 36344967456)
 (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.triangle 3 5 7)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 36093170736 36093170736)
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 225 6 7))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 36093170736 36093170736)
 (.near 225 4 8)))))))
 (.fork 5 7
 (.triangle 3 5 7)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.triangle 3 5 8)
 (.fork 6 8
 (.fork 7 8
 (.triangle 3 7 8)
 .profile)
 (.near 158 3 7))))
 (.fork 4 8
 (.fork 5 8
 (.triangle 4 5 8)
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 .profile)
 (.near 158 3 7)))
 (.near 225 6 7))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 225 3 8))
 (.near 225 4 8))))))))
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.reject 36339724821 36339724821)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8)))))))))))))))
 (.fork 3 6
 (.reject 36344963856 36344963856)
 (.fork 4 6
 (.reject 36344906256 36344906256)
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 18027603201 22601561601)
 (.fork 2 8
 (.fork 3 8
 (.reject 31815119136 28040245536)
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 225 2 8)))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.near 225 4 8))))))))))
 (.fork 2 7
 (.fork 3 7
 (.reject 36093309216 36093309216)
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.triangle 2 5 7)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 36093309216 36093309216)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318432016 32318432016)
 (.fork 5 8
 (.triangle 3 5 8)
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 (.near 94 1 6))
 (.near 158 2 7))))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 225 6 7))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 36093309216 36093309216)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318432016 32318432016)
 (.near 225 3 8))
 (.near 225 4 8)))))))))
 (.fork 3 7
 (.reject 36344963856 36344963856)
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.reject 36339724821 36339724821)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8))))))))))))))))
 (.fork 2 6
 (.reject 36344967456 36344967456)
 (.fork 3 6
 (.reject 36344963856 36344963856)
 (.fork 4 6
 (.reject 36344906256 36344906256)
 (.fork 5 6
 (.reject 36339724821 36339724821)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 222 5 8)))))))))))))))
theorem ok39 : valid 1057803343249950 36149404383264 block39 = true := by decide +kernel

def block40 : Tree 9 :=
  (.reject 36329239056 36329239056)
theorem ok40 : valid 18507052876055134 601298381060128 block40 = true := by decide +kernel

def block41 : Tree 9 :=
  (.fork 4 6
 (.reject 36329239056 36329239056)
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.fork 2 7
 (.reject 35486393601 35486393601)
 (.fork 3 7
 (.reject 36344963856 36344963856)
 (.fork 4 7
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 35486393601 35486393601)
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435616 32318435616)
 (.fork 4 8
 (.fork 5 8
 (.triangle 2 5 8)
 (.fork 6 8
 (.triangle 2 6 8)
 (.near 30 7 8)))
 (.near 225 2 8)))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.near 225 4 8)))))))
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 35486393601 35486393601)
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435616 32318435616)
 (.fork 4 8
 (.reject 32318435616 32318435616)
 (.near 225 2 8)))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.near 225 4 8))))))))))
 (.fork 2 7
 (.reject 36344967456 36344967456)
 (.fork 3 7
 (.reject 36344963856 36344963856)
 (.fork 4 7
 (.fork 5 7
 (.fork 6 7
 (.reject 35534615061 35534615061)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.fork 5 8
 (.reject 35534615061 35534615061)
 (.fork 6 8
 (.fork 7 8
 (.triangle 4 7 8)
 (.near 113 0 4))
 (.near 158 4 7)))
 (.near 225 5 7)))))))
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8)))))))
 (.fork 5 7
 (.fork 6 7
 (.reject 35534615061 35534615061)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8)))))))
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8))))))))))))))
theorem ok41 : valid 252694242106065438 18615696890542176 block41 = true := by decide +kernel

def block42 : Tree 9 :=
  (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.fork 2 7
 (.reject 35486393601 35486393601)
 (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 35486393601 35486393601)
 (.fork 2 8
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.triangle 2 5 8)
 (.fork 6 8
 (.triangle 2 6 8)
 (.near 30 7 8)))
 (.fork 5 8
 (.triangle 2 5 8)
 (.fork 6 8
 (.triangle 2 6 8)
 (.near 30 7 8))))
 (.fork 4 8
 (.reject 36329177616 36329177616)
 (.near 225 2 8)))
 (.fork 3 8
 (.reject 36093305616 36093305616)
 (.near 225 4 8)))))))
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 35486393601 35486393601)
 (.fork 2 8
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435616 32318435616)
 (.fork 5 8
 (.triangle 2 5 8)
 (.fork 6 8
 (.triangle 2 6 8)
 (.near 30 7 8))))
 (.fork 4 8
 (.fork 5 8
 (.triangle 2 5 8)
 (.fork 6 8
 (.triangle 2 6 8)
 (.near 30 7 8)))
 (.near 225 2 8)))
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.triangle 3 5 8)
 (.fork 6 8
 (.triangle 4 6 8)
 (.near 30 7 8)))
 (.near 225 3 8))
 (.near 225 4 8))))))))
 (.fork 4 7
 (.reject 36329177616 36329177616)
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 18121975041 26896528641)
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435616 32318435616)
 (.fork 4 8
 (.reject 36329177616 36329177616)
 (.near 225 2 8)))
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.triangle 3 5 8)
 (.fork 6 8
 (.triangle 4 6 8)
 (.near 30 7 8)))
 (.near 225 3 8))
 (.near 225 4 8))))))))))
 (.fork 2 7
 (.reject 36344967456 36344967456)
 (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.triangle 3 5 7)
 (.fork 6 7
 (.triangle 4 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.triangle 3 5 8)
 (.fork 6 8
 (.triangle 4 6 8)
 (.near 30 7 8)))
 (.near 225 3 8))
 (.near 225 4 8)))))))
 (.fork 5 7
 (.triangle 3 5 7)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.triangle 3 5 8)
 (.fork 6 8
 (.reject 22414836246 26852160021)
 (.near 158 3 7))))
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.triangle 4 6 8)
 (.fork 7 8
 .profile
 .profile))
 (.fork 6 8
 (.triangle 4 6 8)
 (.near 158 3 7)))
 (.near 225 6 7))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 225 3 8))
 (.near 225 4 8))))))))
 (.fork 4 7
 (.reject 36329177616 36329177616)
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8)))))))
 (.fork 6 7
 (.reject 36329177616 36329177616)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8)))))))))))))
theorem ok42 : valid 396813819638497822 162730893556332640 block42 = true := by decide +kernel

def block43 : Tree 9 :=
  (.triangle 1 5 6)
theorem ok43 : valid 687291597557383710 450965667754555488 block43 = true := by decide +kernel

def block44 : Tree 9 :=
  (.reject 36093309456 36093309456)
theorem ok44 : valid 9331951082295050910 1029678219871664224 block44 = true := by decide +kernel

def block45 : Tree 9 :=
  (.fork 2 7
 (.reject 35486393601 35486393601)
 (.fork 3 7
 (.reject 35486393601 35486393601)
 (.fork 4 7
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 35486393601 35486393601)
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435616 32318435616)
 (.fork 4 8
 (.fork 5 8
 (.triangle 2 5 8)
 (.fork 6 8
 (.triangle 2 6 8)
 (.near 30 7 8)))
 (.near 225 2 8)))
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.triangle 3 5 8)
 (.fork 6 8
 (.fork 7 8
 (.triangle 4 7 8)
 (.near 30 6 8))
 (.near 30 7 8)))
 (.near 225 3 8))
 (.near 225 4 8)))))))
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 35486393601 35486393601)
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435616 32318435616)
 (.fork 4 8
 (.reject 32318435616 32318435616)
 (.near 225 2 8)))
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.triangle 3 5 8)
 (.fork 6 8
 (.fork 7 8
 .profile
 (.near 30 6 8))
 (.near 30 7 8)))
 (.near 225 3 8))
 (.near 225 4 8))))))))))
theorem ok45 : valid 18555323119149892126 10253050256726440160 block45 = true := by decide +kernel

def block46 : Tree 9 :=
  (.fork 2 7
 (.reject 36344967456 36344967456)
 (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.triangle 3 5 7)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.triangle 3 5 8)
 (.fork 6 8
 (.fork 7 8
 (.triangle 3 7 8)
 .profile)
 (.fork 7 8
 (.triangle 3 7 8)
 (.near 30 6 7))))
 (.fork 5 8
 (.triangle 3 5 8)
 (.fork 6 8
 (.fork 7 8
 (.triangle 3 7 8)
 .profile)
 (.fork 7 8
 (.triangle 3 7 8)
 (.near 30 6 7)))))
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.reject 31239713301 19428487701)
 (.fork 7 8
 (.triangle 4 7 8)
 .profile))
 (.fork 6 8
 (.fork 7 8
 (.triangle 4 7 8)
 .profile)
 (.fork 7 8
 (.triangle 4 7 8)
 (.near 30 6 7))))
 (.near 225 6 7))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.triangle 3 5 8)
 (.fork 6 8
 (.reject 32318435856 32318435856)
 (.near 30 7 8)))
 (.near 225 3 8))
 (.near 225 4 8)))))))
 (.fork 5 7
 (.triangle 3 5 7)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.triangle 3 5 8)
 (.fork 6 8
 (.fork 7 8
 (.triangle 3 7 8)
 (.tiny 4))
 (.near 158 3 7))))
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.reject 31239713301 19428487701)
 (.fork 7 8
 (.reject 19160117781 19160117781)
 .profile))
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 .profile)
 (.near 158 3 7)))
 (.near 225 6 7))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 225 3 8))
 (.near 225 4 8))))))))
 (.fork 4 7
 (.fork 5 7
 (.fork 6 7
 (.reject 35534615061 35534615061)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.fork 5 8
 (.reject 35534615061 35534615061)
 (.fork 6 8
 (.fork 7 8
 (.triangle 4 7 8)
 (.near 113 0 4))
 (.near 158 4 7)))
 (.near 225 5 7)))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.fork 7 8
 (.triangle 4 7 8)
 (.near 113 0 4))
 (.near 158 4 7)))
 (.near 225 6 7))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8)))))))
 (.fork 5 7
 (.fork 6 7
 (.reject 35534615061 35534615061)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8)))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8))))))))))
theorem ok46 : valid 108579045440274974 28699794330436057312 block46 = true := by decide +kernel

def block47 : Tree 9 :=
  .fork 1 7 block45 block46
theorem ok47 : valid 108579045440274974 10253050256726440160 block47 = true := compose (i := 1) (j := 7) (y := 108579045440274974) (n := 10253050256726440160) ok45 ok46

def block48 : Tree 9 :=
  .fork 0 7 block44 block47
theorem ok48 : valid 108579045440274974 1029678219871664224 block48 = true := compose (i := 0) (j := 7) (y := 108579045440274974) (n := 1029678219871664224) ok44 ok47

def block49 : Tree 9 :=
  .fork 5 6 block43 block48
theorem ok49 : valid 108579045440274974 450965667754555488 block49 = true := compose (i := 5) (j := 6) (y := 108579045440274974) (n := 450965667754555488) ok43 ok48

def block50 : Tree 9 :=
  .fork 4 6 block42 block49
theorem ok50 : valid 108579045440274974 162730893556332640 block50 = true := compose (i := 4) (j := 6) (y := 108579045440274974) (n := 162730893556332640) ok42 ok49

def block51 : Tree 9 :=
  .fork 3 6 block41 block50
theorem ok51 : valid 108579045440274974 18615696890542176 block51 = true := compose (i := 3) (j := 6) (y := 108579045440274974) (n := 18615696890542176) ok41 ok50

def block52 : Tree 9 :=
  (.fork 3 6
 (.reject 36344963856 36344963856)
 (.fork 4 6
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 18027603201 22601561601)
 (.fork 2 8
 (.fork 3 8
 (.reject 31815119136 28040245536)
 (.fork 4 8
 (.fork 5 8
 (.triangle 2 5 8)
 (.fork 6 8
 (.triangle 4 6 8)
 (.near 30 7 8)))
 (.near 225 2 8)))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.near 225 4 8)))))))
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 18027603201 22601561601)
 (.fork 2 8
 (.fork 3 8
 (.reject 31815119136 28040245536)
 (.fork 4 8
 (.fork 5 8
 (.triangle 2 5 8)
 (.fork 6 8
 (.triangle 4 6 8)
 (.near 30 7 8)))
 (.near 225 2 8)))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.near 225 4 8))))))))))
 (.fork 2 7
 (.fork 3 7
 (.reject 36093309216 36093309216)
 (.fork 4 7
 (.fork 5 7
 (.triangle 2 5 7)
 (.fork 6 7
 (.triangle 4 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 36093309216 36093309216)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.triangle 3 5 8)
 (.fork 6 8
 (.triangle 4 6 8)
 (.near 30 7 8)))
 (.near 225 3 8))
 (.near 225 4 8)))))))
 (.fork 5 7
 (.triangle 2 5 7)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.triangle 2 5 8)
 (.fork 6 8
 (.fork 7 8
 (.triangle 2 7 8)
 .profile)
 (.near 158 2 7)))))
 (.fork 3 8
 (.fork 4 8
 (.reject 32318432016 32318432016)
 (.fork 5 8
 (.triangle 3 5 8)
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 .profile)
 (.near 158 2 7))))
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.triangle 4 6 8)
 (.fork 7 8
 .profile
 .profile))
 (.fork 6 8
 (.triangle 4 6 8)
 (.near 158 2 7)))
 (.near 225 6 7))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 225 2 8)))
 (.fork 3 8
 (.fork 4 8
 (.reject 32318432016 32318432016)
 (.near 225 3 8))
 (.near 225 4 8)))))))))
 (.fork 3 7
 (.reject 36344963856 36344963856)
 (.fork 4 7
 (.fork 5 7
 (.fork 6 7
 (.triangle 4 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.fork 5 8
 (.reject 26978234901 26978234901)
 (.fork 6 8
 (.triangle 4 6 8)
 (.near 158 4 7)))
 (.near 225 5 7)))))))
 (.fork 6 7
 (.triangle 4 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8)))))))
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8)))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8)))))))))))))
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 18027603201 22601561601)
 (.fork 2 8
 (.fork 3 8
 (.reject 31815119136 28040245536)
 (.fork 4 8
 (.reject 31815119136 28040245536)
 (.near 225 2 8)))
 (.fork 3 8
 (.reject 36344963856 36344963856)
 (.near 225 4 8))))))))))
 (.fork 2 7
 (.fork 3 7
 (.reject 36093309216 36093309216)
 (.fork 4 7
 (.reject 36093309216 36093309216)
 (.fork 5 7
 (.triangle 2 5 7)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 36093309216 36093309216)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318432016 32318432016)
 (.fork 5 8
 (.triangle 3 5 8)
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 (.near 94 1 6))
 (.near 158 2 7))))
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.reject 31239713301 19428487701)
 (.fork 7 8
 (.reject 36093309216 36093309216)
 .profile))
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 (.near 94 1 6))
 (.near 158 2 7)))
 (.near 225 6 7))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 36093309216 36093309216)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318432016 32318432016)
 (.near 225 3 8))
 (.near 225 4 8)))))))))
 (.fork 3 7
 (.reject 36344963856 36344963856)
 (.fork 4 7
 (.fork 5 7
 (.fork 6 7
 (.reject 35534615061 35534615061)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.fork 5 8
 (.reject 35534615061 35534615061)
 (.fork 6 8
 (.fork 7 8
 (.triangle 4 7 8)
 (.near 113 0 4))
 (.near 158 4 7)))
 (.near 225 5 7)))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.fork 7 8
 (.triangle 4 7 8)
 (.near 94 1 6))
 (.near 158 4 7)))
 (.near 225 6 7))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8)))))))
 (.fork 5 7
 (.fork 6 7
 (.reject 35534615061 35534615061)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8)))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8)))))))))))))))
theorem ok52 : valid 36521451385569822 90673290945247328 block52 = true := by decide +kernel

def block53 : Tree 9 :=
  .fork 2 6 block51 block52
theorem ok53 : valid 36521451385569822 18615696890542176 block53 = true := compose (i := 2) (j := 6) (y := 36521451385569822) (n := 18615696890542176) ok51 ok52

def block54 : Tree 9 :=
  (.fork 2 6
 (.reject 36344967456 36344967456)
 (.fork 3 6
 (.reject 36344963856 36344963856)
 (.fork 4 6
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.fork 5 7
 (.reject 36306301461 36306301461)
 (.fork 6 7
 (.triangle 4 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.triangle 4 6 8)
 (.fork 7 8
 (.triangle 4 7 8)
 (.near 30 5 6))))
 (.near 225 5 6))))))))
 (.fork 5 7
 (.reject 36306301461 36306301461)
 (.fork 6 7
 (.reject 36306301461 36306301461)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 225 5 6)))))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.triangle 4 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8)))))))
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8)))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8)))))))))))))
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36306301461 36306301461)
 (.fork 6 7
 (.reject 36306301461 36306301461)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 222 5 8)))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 222 5 8)))))))))))))
theorem ok54 : valid 492654366573086 54644493909538912 block54 = true := by decide +kernel

def block55 : Tree 9 :=
  .fork 1 6 block53 block54
theorem ok55 : valid 492654366573086 18615696890542176 block55 = true := compose (i := 1) (j := 6) (y := 492654366573086) (n := 18615696890542176) ok53 ok54

def block56 : Tree 9 :=
  .fork 0 6 block40 block55
theorem ok56 : valid 492654366573086 601298381060128 block56 = true := compose (i := 0) (j := 6) (y := 492654366573086) (n := 601298381060128) ok40 ok55

def block57 : Tree 9 :=
  .fork 4 5 block39 block56
theorem ok57 : valid 492654366573086 36149404383264 block57 = true := compose (i := 4) (j := 5) (y := 492654366573086) (n := 36149404383264) ok39 ok56

def block58 : Tree 9 :=
  (.reject 36344906256 36344906256)
theorem ok58 : valid 776324071571998 317628676061216 block58 = true := by decide +kernel

def block59 : Tree 9 :=
  (.reject 36329239056 36329239056)
theorem ok59 : valid 18225573604377182 882777652738080 block59 = true := by decide +kernel

def block60 : Tree 9 :=
  (.reject 36329239056 36329239056)
theorem ok60 : valid 252412762834387486 18897176162220128 block60 = true := by decide +kernel

def block61 : Tree 9 :=
  (.reject 36329239056 36329239056)
theorem ok61 : valid 396532340366819870 163012372828010592 block61 = true := by decide +kernel

def block62 : Tree 9 :=
  (.triangle 1 5 6)
theorem ok62 : valid 687010118285705758 451247147026233440 block62 = true := by decide +kernel

def block63 : Tree 9 :=
  (.reject 36093309456 36093309456)
theorem ok63 : valid 9331669603023372958 1029959699143342176 block63 = true := by decide +kernel

def block64 : Tree 9 :=
  (.reject 35486393601 35486393601)
theorem ok64 : valid 18555041639878214174 10253331735998118112 block64 = true := by decide +kernel

def block65 : Tree 9 :=
  (.reject 36344967456 36344967456)
theorem ok65 : valid 37001785713621254686 28700075809707735264 block65 = true := by decide +kernel

def block66 : Tree 9 :=
  (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.reject 18086392341 18086392341)
 (.fork 6 8
 (.reject 36329239056 36329239056)
 (.fork 7 8
 (.triangle 3 7 8)
 .profile)))
 (.fork 5 8
 (.reject 18086392341 18086392341)
 (.fork 6 8
 (.reject 36329239056 36329239056)
 (.fork 7 8
 (.triangle 3 7 8)
 (.tiny 8)))))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.fork 5 8
 (.reject 18086392341 18086392341)
 (.fork 6 8
 (.reject 36329239056 36329239056)
 (.fork 7 8
 (.reject 8993002551 25840195701)
 (.tiny 8)))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.reject 27253675056 27253675056)
 (.fork 6 8
 (.fork 7 8
 (.triangle 3 7 8)
 .profile)
 (.fork 7 8
 (.triangle 3 7 8)
 (.near 30 5 7))))
 (.fork 5 8
 (.fork 6 8
 (.reject 18086392341 18086392341)
 (.fork 7 8
 (.triangle 3 7 8)
 .profile))
 (.fork 6 8
 (.fork 7 8
 (.triangle 3 7 8)
 .profile)
 (.fork 7 8
 (.triangle 3 7 8)
 (.near 30 5 7)))))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 225 5 7)))))))
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.reject 32318435856 32318435856)
 (.near 30 7 8)))
 (.near 225 3 8))
 (.near 225 4 8)))))))
theorem ok66 : valid 221469235263956107806 65593563957160392928 block66 = true := by decide +kernel

def block67 : Tree 9 :=
  (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 18086392341 18086392341)
 (.fork 6 8
 (.reject 36329239056 36329239056)
 (.near 158 3 7))))
 (.fork 4 8
 (.fork 5 8
 (.reject 18086392341 18086392341)
 (.fork 6 8
 (.reject 36329239056 36329239056)
 (.near 150 0 3)))
 (.fork 5 8
 (.reject 18086392341 18086392341)
 (.fork 6 8
 (.reject 36329239056 36329239056)
 (.near 150 0 3))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 18086392341 18086392341)
 (.fork 6 8
 (.fork 7 8
 (.triangle 3 7 8)
 (.near 105 0 3))
 (.near 158 3 7))))
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.reject 32318374416 32318374416)
 (.fork 7 8
 (.triangle 5 7 8)
 .profile))
 (.fork 6 8
 (.fork 7 8
 .profile
 .profile)
 (.near 150 0 3)))
 (.near 225 5 7)))))))
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 225 3 8))
 (.near 225 4 8)))))))
theorem ok67 : valid 73895273878186672670 213167525342929828064 block67 = true := by decide +kernel

def block68 : Tree 9 :=
  .fork 4 7 block66 block67
theorem ok68 : valid 73895273878186672670 65593563957160392928 block68 = true := compose (i := 4) (j := 7) (y := 73895273878186672670) (n := 65593563957160392928) ok66 ok67

def block69 : Tree 9 :=
  (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8)))))))
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8))))))))
theorem ok69 : valid 108297566168597022 139380540269178468576 block69 = true := by decide +kernel

def block70 : Tree 9 :=
  .fork 3 7 block68 block69
theorem ok70 : valid 108297566168597022 65593563957160392928 block70 = true := compose (i := 3) (j := 7) (y := 108297566168597022) (n := 65593563957160392928) ok68 ok69

def block71 : Tree 9 :=
  .fork 2 7 block65 block70
theorem ok71 : valid 108297566168597022 28700075809707735264 block71 = true := compose (i := 2) (j := 7) (y := 108297566168597022) (n := 28700075809707735264) ok65 ok70

def block72 : Tree 9 :=
  .fork 1 7 block64 block71
theorem ok72 : valid 108297566168597022 10253331735998118112 block72 = true := compose (i := 1) (j := 7) (y := 108297566168597022) (n := 10253331735998118112) ok64 ok71

def block73 : Tree 9 :=
  .fork 0 7 block63 block72
theorem ok73 : valid 108297566168597022 1029959699143342176 block73 = true := compose (i := 0) (j := 7) (y := 108297566168597022) (n := 1029959699143342176) ok63 ok72

def block74 : Tree 9 :=
  .fork 5 6 block62 block73
theorem ok74 : valid 108297566168597022 451247147026233440 block74 = true := compose (i := 5) (j := 6) (y := 108297566168597022) (n := 451247147026233440) ok62 ok73

def block75 : Tree 9 :=
  .fork 4 6 block61 block74
theorem ok75 : valid 108297566168597022 163012372828010592 block75 = true := compose (i := 4) (j := 6) (y := 108297566168597022) (n := 163012372828010592) ok61 ok74

def block76 : Tree 9 :=
  .fork 3 6 block60 block75
theorem ok76 : valid 108297566168597022 18897176162220128 block76 = true := compose (i := 3) (j := 6) (y := 108297566168597022) (n := 18897176162220128) ok60 ok75

def block77 : Tree 9 :=
  (.reject 36329235216 36329235216)
theorem ok77 : valid 468589942977905182 90954770216925280 block77 = true := by decide +kernel

def block78 : Tree 9 :=
  (.triangle 1 5 6)
theorem ok78 : valid 759067720896791070 379189544415148128 block78 = true := by decide +kernel

def block79 : Tree 9 :=
  (.reject 36093309456 36093309456)
theorem ok79 : valid 9403727205634458270 957902096532256864 block79 = true := by decide +kernel

def block80 : Tree 9 :=
  (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36329235216 36329235216)
 (.fork 4 7
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 35486393601 35486393601)
 (.fork 2 8
 (.fork 3 8
 (.fork 4 8
 (.reject 31815119136 28040245536)
 (.fork 5 8
 (.triangle 2 5 8)
 (.fork 6 8
 (.triangle 3 6 8)
 (.near 30 7 8))))
 (.fork 4 8
 (.reject 36093248016 36093248016)
 (.near 225 2 8)))
 (.fork 3 8
 (.reject 36329235216 36329235216)
 (.near 225 4 8)))))))
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 35486393601 35486393601)
 (.fork 2 8
 (.fork 3 8
 (.fork 4 8
 (.reject 31815119136 28040245536)
 (.fork 5 8
 (.triangle 2 5 8)
 (.fork 6 8
 (.triangle 3 6 8)
 (.near 30 7 8))))
 (.fork 4 8
 (.fork 5 8
 (.triangle 2 5 8)
 (.fork 6 8
 (.fork 7 8
 .profile
 (.near 30 6 8))
 (.near 30 7 8)))
 (.near 225 2 8)))
 (.fork 3 8
 (.reject 36329235216 36329235216)
 (.near 225 4 8))))))))))
theorem ok80 : valid 18627099242489299486 10181274133387032800 block80 = true := by decide +kernel

def block81 : Tree 9 :=
  (.fork 4 7
 (.reject 36093309216 36093309216)
 (.fork 5 7
 (.triangle 2 5 7)
 (.fork 6 7
 (.triangle 3 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 36093309216 36093309216)
 (.fork 3 8
 (.reject 36329235216 36329235216)
 (.near 225 4 8))))))))
theorem ok81 : valid 110860819628250415646 28628018207096649952 block81 = true := by decide +kernel

def block82 : Tree 9 :=
  (.fork 5 7
 (.triangle 2 5 7)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 36093247776 36093247776)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.triangle 3 6 8)
 (.fork 7 8
 (.triangle 4 7 8)
 .profile))
 (.fork 6 8
 (.triangle 3 6 8)
 (.fork 7 8
 (.triangle 4 7 8)
 (.near 30 6 7))))
 (.fork 5 8
 (.fork 6 8
 (.triangle 3 6 8)
 (.fork 7 8
 .profile
 .profile))
 (.fork 6 8
 (.triangle 3 6 8)
 (.fork 7 8
 .profile
 (.near 30 6 7)))))
 (.fork 4 8
 (.reject 36093247776 36093247776)
 (.near 225 6 7))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 36093247776 36093247776)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.reject 32302703376 32302703376)
 (.fork 6 8
 (.triangle 3 6 8)
 (.near 30 7 8)))
 (.near 225 3 8))
 (.near 225 4 8)))))))
theorem ok82 : valid 184647804702001775134 102414994519114725600 block82 = true := by decide +kernel

def block83 : Tree 9 :=
  (.fork 5 7
 (.triangle 2 5 7)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.triangle 2 5 8)
 (.fork 6 8
 (.fork 7 8
 (.triangle 2 7 8)
 (.tiny 4))
 (.near 158 2 7)))))
 (.fork 3 8
 (.fork 4 8
 (.reject 32302703376 32302703376)
 (.fork 5 8
 (.fork 6 8
 (.triangle 3 6 8)
 (.fork 7 8
 (.tiny 4)
 (.tiny 4)))
 (.fork 6 8
 (.triangle 3 6 8)
 (.near 158 2 7))))
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 .profile)
 (.fork 7 8
 .profile
 .profile))
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 .profile)
 (.near 158 2 7)))
 (.near 225 6 7))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 225 2 8)))
 (.fork 3 8
 (.fork 4 8
 (.reject 32302703376 32302703376)
 (.near 225 3 8))
 (.near 225 4 8)))))))
theorem ok83 : valid 37073843316232339998 249988955904884160736 block83 = true := by decide +kernel

def block84 : Tree 9 :=
  .fork 4 7 block82 block83
theorem ok84 : valid 37073843316232339998 102414994519114725600 block84 = true := compose (i := 4) (j := 7) (y := 37073843316232339998) (n := 102414994519114725600) ok82 ok83

def block85 : Tree 9 :=
  .fork 3 7 block81 block84
theorem ok85 : valid 37073843316232339998 28628018207096649952 block85 = true := compose (i := 3) (j := 7) (y := 37073843316232339998) (n := 28628018207096649952) ok81 ok84

def block86 : Tree 9 :=
  (.fork 3 7
 (.reject 36329235216 36329235216)
 (.fork 4 7
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.fork 5 8
 (.reject 14059860501 18086330901)
 (.fork 6 8
 (.reject 36329235216 36329235216)
 (.near 158 4 7)))
 (.fork 5 8
 (.reject 14059860501 18086330901)
 (.fork 6 8
 (.reject 36329235216 36329235216)
 (.near 142 0 4))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.reject 32318435856 32318435856)
 (.fork 7 8
 (.triangle 4 7 8)
 (.near 113 0 4)))
 (.fork 6 8
 (.fork 7 8
 (.triangle 4 7 8)
 (.near 113 0 4))
 (.near 158 4 7)))
 (.near 225 5 7)))))))
 (.fork 6 7
 (.reject 36329235216 36329235216)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8)))))))
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8)))))))
 (.fork 6 7
 (.reject 36329235216 36329235216)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8)))))))))
theorem ok86 : valid 180355168779682334 65521506354549307616 block86 = true := by decide +kernel

def block87 : Tree 9 :=
  .fork 2 7 block85 block86
theorem ok87 : valid 180355168779682334 28628018207096649952 block87 = true := compose (i := 2) (j := 7) (y := 180355168779682334) (n := 28628018207096649952) ok85 ok86

def block88 : Tree 9 :=
  .fork 1 7 block80 block87
theorem ok88 : valid 180355168779682334 10181274133387032800 block88 = true := compose (i := 1) (j := 7) (y := 180355168779682334) (n := 10181274133387032800) ok80 ok87

def block89 : Tree 9 :=
  .fork 0 7 block79 block88
theorem ok89 : valid 180355168779682334 957902096532256864 block89 = true := compose (i := 0) (j := 7) (y := 180355168779682334) (n := 957902096532256864) ok79 ok88

def block90 : Tree 9 :=
  .fork 5 6 block78 block89
theorem ok90 : valid 180355168779682334 379189544415148128 block90 = true := compose (i := 5) (j := 6) (y := 180355168779682334) (n := 379189544415148128) ok78 ok89

def block91 : Tree 9 :=
  .fork 4 6 block77 block90
theorem ok91 : valid 180355168779682334 90954770216925280 block91 = true := compose (i := 4) (j := 6) (y := 180355168779682334) (n := 90954770216925280) ok77 ok90

def block92 : Tree 9 :=
  (.reject 36344906256 36344906256)
theorem ok92 : valid 324474746312114718 235069966882715744 block92 = true := by decide +kernel

def block93 : Tree 9 :=
  (.triangle 1 5 6)
theorem ok93 : valid 614952524231000606 523304741080938592 block93 = true := by decide +kernel

def block94 : Tree 9 :=
  (.reject 36093309456 36093309456)
theorem ok94 : valid 9259612008968667806 1102017293198047328 block94 = true := by decide +kernel

def block95 : Tree 9 :=
  (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 35486393601 35486393601)
 (.fork 2 8
 (.fork 3 8
 (.reject 31815119136 28040245536)
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 225 2 8)))
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.reject 35486393601 35486393601)
 (.fork 6 8
 (.fork 7 8
 .profile
 (.near 30 6 8))
 (.near 30 7 8)))
 (.near 225 3 8))
 (.near 225 4 8))))))))))
theorem ok95 : valid 18482984045823509022 10325389330052823264 block95 = true := by decide +kernel

def block96 : Tree 9 :=
  (.fork 3 7
 (.reject 36093309216 36093309216)
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.triangle 2 5 7)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 36093309216 36093309216)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 .profile)
 (.fork 7 8
 (.reject 36093309216 36093309216)
 .profile))
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 (.near 94 1 6))
 (.near 158 2 7)))
 (.fork 5 8
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 (.tiny 4))
 (.fork 7 8
 (.reject 36093309216 36093309216)
 (.tiny 4)))
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 (.near 94 1 6))
 (.near 158 2 7))))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 225 6 7))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 36093309216 36093309216)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.fork 7 8
 (.reject 8976225336 1681004661)
 (.tiny 7))
 (.fork 7 8
 (.reject 36093309216 36093309216)
 (.near 30 5 8)))
 (.fork 6 8
 (.fork 7 8
 .profile
 (.near 30 6 8))
 (.near 30 7 8)))
 (.near 225 3 8))
 (.near 225 4 8)))))))))
theorem ok96 : valid 36929728119566549534 28772133403762440416 block96 = true := by decide +kernel

def block97 : Tree 9 :=
  (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 27253675056 27253675056)
 (.fork 5 8
 (.reject 18086392341 18086392341)
 (.fork 6 8
 (.reject 8993002551 25840195701)
 (.fork 7 8
 (.triangle 3 7 8)
 (.tiny 8)))))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.fork 5 8
 (.reject 18086392341 18086392341)
 (.fork 6 8
 (.reject 34394617431 34394617431)
 (.fork 7 8
 (.reject 8993002551 25840195701)
 (.tiny 8)))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 27253675056 27253675056)
 (.fork 5 8
 (.reject 27253675056 27253675056)
 (.fork 6 8
 (.fork 7 8
 (.triangle 3 7 8)
 .profile)
 (.fork 7 8
 (.triangle 3 7 8)
 (.near 30 5 7)))))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 225 5 7)))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 27253675056 27253675056)
 (.fork 5 8
 (.fork 6 8
 (.fork 7 8
 (.triangle 3 7 8)
 .profile)
 (.fork 7 8
 (.triangle 3 7 8)
 .profile))
 (.fork 6 8
 (.fork 7 8
 (.triangle 3 7 8)
 (.near 94 1 6))
 (.fork 7 8
 (.triangle 3 7 8)
 (.near 30 6 7)))))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 225 6 7))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 27253675056 27253675056)
 (.near 225 3 8))
 (.near 225 4 8)))))))
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 18086392341 18086392341)
 (.fork 6 8
 (.fork 7 8
 (.triangle 3 7 8)
 (.near 105 0 3))
 (.near 158 3 7))))
 (.fork 4 8
 (.fork 5 8
 (.reject 18086392341 18086392341)
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 .profile)
 (.near 150 0 3)))
 (.fork 5 8
 (.reject 18086392341 18086392341)
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 (.near 97 3 7))
 (.near 150 0 3))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 18086392341 18086392341)
 (.fork 6 8
 (.fork 7 8
 (.triangle 3 7 8)
 (.near 105 0 3))
 (.near 158 3 7))))
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.reject 32318374416 32318374416)
 (.fork 7 8
 (.triangle 5 7 8)
 (.tiny 6)))
 (.fork 6 8
 (.fork 7 8
 .profile
 .profile)
 (.near 150 0 3)))
 (.near 225 5 7)))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.fork 7 8
 (.triangle 3 7 8)
 (.near 94 1 6))
 (.near 158 3 7))))
 (.fork 4 8
 (.fork 5 8
 (.reject 32318374416 32318374416)
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 (.near 94 1 6))
 (.near 150 0 3)))
 (.near 225 6 7))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 225 3 8))
 (.near 225 4 8))))))))
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8)))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8)))))))))
theorem ok97 : valid 36239972113891870 65665621551215098080 block97 = true := by decide +kernel

def block98 : Tree 9 :=
  .fork 2 7 block96 block97
theorem ok98 : valid 36239972113891870 28772133403762440416 block98 = true := compose (i := 2) (j := 7) (y := 36239972113891870) (n := 28772133403762440416) ok96 ok97

def block99 : Tree 9 :=
  .fork 1 7 block95 block98
theorem ok99 : valid 36239972113891870 10325389330052823264 block99 = true := compose (i := 1) (j := 7) (y := 36239972113891870) (n := 10325389330052823264) ok95 ok98

def block100 : Tree 9 :=
  .fork 0 7 block94 block99
theorem ok100 : valid 36239972113891870 1102017293198047328 block100 = true := compose (i := 0) (j := 7) (y := 36239972113891870) (n := 1102017293198047328) ok94 ok99

def block101 : Tree 9 :=
  .fork 5 6 block93 block100
theorem ok101 : valid 36239972113891870 523304741080938592 block101 = true := compose (i := 5) (j := 6) (y := 36239972113891870) (n := 523304741080938592) ok93 ok100

def block102 : Tree 9 :=
  .fork 4 6 block92 block101
theorem ok102 : valid 36239972113891870 235069966882715744 block102 = true := compose (i := 4) (j := 6) (y := 36239972113891870) (n := 235069966882715744) ok92 ok101

def block103 : Tree 9 :=
  .fork 3 6 block91 block102
theorem ok103 : valid 36239972113891870 90954770216925280 block103 = true := compose (i := 3) (j := 6) (y := 36239972113891870) (n := 90954770216925280) ok91 ok102

def block104 : Tree 9 :=
  .fork 2 6 block76 block103
theorem ok104 : valid 36239972113891870 18897176162220128 block104 = true := compose (i := 2) (j := 6) (y := 36239972113891870) (n := 18897176162220128) ok76 ok103

def block105 : Tree 9 :=
  (.fork 2 6
 (.reject 36344967456 36344967456)
 (.fork 3 6
 (.fork 4 6
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36329100336 36329100336)
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 18119877141 26894430741)
 (.fork 6 8
 (.fork 7 8
 (.reject 17238726501 22029034551)
 (.near 97 5 6))
 (.near 158 5 6)))))))))
 (.fork 6 7
 (.reject 36329100336 36329100336)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 225 5 6)))))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36329100336 36329100336)
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8)))))))
 (.fork 6 7
 (.reject 36329100336 36329100336)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8)))))))))))))
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 35484295701 35484295701)
 (.fork 6 7
 (.triangle 3 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.triangle 3 6 8)
 (.fork 7 8
 (.triangle 3 7 8)
 (.near 30 5 6)))))
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.triangle 5 6 8)
 (.fork 7 8
 .profile
 (.tiny 7)))
 (.near 214 0 3))
 (.near 225 5 6)))))))))
 (.fork 4 7
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 36093248016 36093248016)
 (.fork 5 8
 (.reject 35484295701 35484295701)
 (.fork 6 8
 (.reject 35484295701 35484295701)
 (.fork 7 8
 (.reject 36093248016 36093248016)
 (.tiny 8))))))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.fork 7 8
 (.triangle 4 7 8)
 (.near 86 0 3))
 (.fork 7 8
 (.triangle 4 7 8)
 (.near 86 0 3))))
 (.fork 5 8
 (.reject 19109798421 19109798421)
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 (.near 86 0 3))
 (.near 161 3 6))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.reject 32318435856 32318435856)
 (.fork 7 8
 (.triangle 4 7 8)
 (.near 30 5 6))))
 (.near 225 5 6))))))))
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 35484295701 35484295701)
 (.near 214 0 3))))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 (.near 86 0 3))
 (.near 158 5 6))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 225 5 6)))))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.triangle 3 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 225 3 8))
 (.near 225 4 8))))))))
 (.fork 4 7
 (.fork 5 7
 (.reject 36093248016 36093248016)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 36093248016 36093248016)
 (.near 225 6 7))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8)))))))
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8)))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8))))))))))))))
 (.fork 4 6
 (.reject 36344906256 36344906256)
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 222 5 8)))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 161 6 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 222 5 8)))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 222 5 8)))))))))))))
theorem ok105 : valid 211175094895134 54925973181216864 block105 = true := by decide +kernel

def block106 : Tree 9 :=
  .fork 1 6 block104 block105
theorem ok106 : valid 211175094895134 18897176162220128 block106 = true := compose (i := 1) (j := 6) (y := 211175094895134) (n := 18897176162220128) ok104 ok105

def block107 : Tree 9 :=
  .fork 0 6 block59 block106
theorem ok107 : valid 211175094895134 882777652738080 block107 = true := compose (i := 0) (j := 6) (y := 211175094895134) (n := 882777652738080) ok59 ok106

def block108 : Tree 9 :=
  .fork 4 5 block58 block107
theorem ok108 : valid 211175094895134 317628676061216 block108 = true := compose (i := 4) (j := 5) (y := 211175094895134) (n := 317628676061216) ok58 ok107

def block109 : Tree 9 :=
  .fork 3 5 block57 block108
theorem ok109 : valid 211175094895134 36149404383264 block109 = true := compose (i := 3) (j := 5) (y := 211175094895134) (n := 36149404383264) ok57 ok108

def block110 : Tree 9 :=
  (.fork 3 5
 (.reject 36344963856 36344963856)
 (.fork 4 5
 (.reject 36344906256 36344906256)
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.reject 36329239056 36329239056)
 (.fork 5 6
 (.triangle 1 5 6)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.triangle 1 5 7)
 (.fork 6 7
 (.triangle 1 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 35486393601 35486393601)
 (.near 252 0 1))))))))
 (.fork 2 7
 (.fork 3 7
 (.reject 36061851936 35825922336)
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.fork 6 8
 (.fork 7 8
 (.triangle 2 7 8)
 (.near 101 0 2))
 (.fork 7 8
 (.triangle 2 7 8)
 (.near 101 0 2)))
 (.fork 6 8
 (.reject 36329239056 36329239056)
 (.near 158 2 7)))))
 (.fork 3 8
 (.fork 4 8
 (.reject 32318432016 32318432016)
 (.fork 5 8
 (.fork 6 8
 (.fork 7 8
 (.triangle 5 7 8)
 (.near 124 0 1))
 (.fork 7 8
 (.triangle 5 7 8)
 (.near 124 0 1)))
 (.fork 6 8
 (.reject 36329239056 36329239056)
 (.near 154 0 2))))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.fork 5 8
 (.fork 6 8
 (.fork 7 8
 (.triangle 5 7 8)
 (.near 97 2 7))
 (.fork 7 8
 (.triangle 5 7 8)
 (.near 97 2 7)))
 (.fork 6 8
 (.reject 36329239056 36329239056)
 (.near 131 0 1))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 27253813536 27253813536)
 (.fork 6 8
 (.fork 7 8
 (.triangle 2 7 8)
 (.near 101 0 2))
 (.near 158 2 7)))))
 (.fork 3 8
 (.fork 4 8
 (.reject 32318432016 32318432016)
 (.fork 5 8
 (.fork 6 8
 (.reject 32318432016 32318432016)
 (.fork 7 8
 (.triangle 5 7 8)
 (.near 62 1 5)))
 (.fork 6 8
 (.fork 7 8
 (.tiny 4)
 (.near 124 0 1))
 (.near 154 0 2))))
 (.fork 4 8
 (.reject 36344906256 36344906256)
 (.near 225 5 7)))))))
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 225 2 8)))
 (.fork 3 8
 (.fork 4 8
 (.reject 32318432016 32318432016)
 (.near 225 3 8))
 (.near 225 4 8)))))))))
 (.fork 3 7
 (.reject 36344963856 36344963856)
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8)))))))
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.near 252 0 1))))))))))))))
 (.fork 2 6
 (.fork 3 6
 (.reject 36329238816 36329238816)
 (.fork 4 6
 (.reject 36344906256 36344906256)
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36329238816 36329238816)
 (.fork 3 7
 (.fork 4 7
 (.reject 36093305616 36093305616)
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 36093305616 36093305616)
 (.fork 4 8
 (.fork 5 8
 (.fork 6 8
 (.triangle 5 6 8)
 (.fork 7 8
 (.triangle 5 7 8)
 (.near 60 0 1)))
 (.fork 6 8
 (.fork 7 8
 .profile
 .profile)
 (.fork 7 8
 (.reject 36093305616 36093305616)
 (.near 60 0 1))))
 (.fork 5 8
 (.fork 6 8
 (.triangle 5 6 8)
 (.fork 7 8
 (.triangle 5 7 8)
 (.near 60 0 1)))
 (.near 193 1 5))))))))
 (.fork 6 7
 (.reject 36329238816 36329238816)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 27253809456 27253805856)
 (.fork 4 8
 (.fork 5 8
 (.reject 32318374416 32318374416)
 (.fork 6 8
 (.reject 32318374416 32318374416)
 (.fork 7 8
 .profile
 (.near 30 5 6))))
 (.near 225 5 6)))))))))
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.fork 6 8
 (.triangle 5 6 8)
 (.fork 7 8
 (.triangle 5 7 8)
 (.near 33 2 6)))
 (.near 193 1 5))))))))
 (.fork 6 7
 (.reject 36329238816 36329238816)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 225 5 6)))))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36329238816 36329238816)
 (.fork 3 7
 (.fork 4 7
 (.reject 36093305616 36093305616)
 (.fork 5 7
 (.reject 36093305616 36093305616)
 (.fork 6 7
 (.reject 36329238816 36329238816)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 36093305616 36093305616)
 (.near 225 4 8))))))))
 (.fork 4 7
 (.reject 36344906256 36344906256)
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8)))))))
 (.fork 6 7
 (.reject 36329238816 36329238816)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 225 4 8)))))))))))))))
 (.fork 3 6
 (.reject 36344963856 36344963856)
 (.fork 4 6
 (.reject 36344906256 36344906256)
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 222 5 8)))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 161 6 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 222 5 8)))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 222 5 8)))))))))))))))))
theorem ok110 : valid 70437598151198 176886901127200 block110 = true := by decide +kernel

def block111 : Tree 9 :=
  .fork 2 5 block109 block110
theorem ok111 : valid 70437598151198 36149404383264 block111 = true := compose (i := 2) (j := 5) (y := 70437598151198) (n := 36149404383264) ok109 ok110

def block112 : Tree 9 :=
  (.fork 2 5
 (.reject 36344967456 36344967456)
 (.fork 3 5
 (.reject 36344963856 36344963856)
 (.fork 4 5
 (.reject 36344906256 36344906256)
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.reject 36329239056 36329239056)
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 222 5 8)))
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 190 6 8)))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.near 254 0 8)))))))))))))))))
theorem ok112 : valid 68853957150 106518148577312 block112 = true := by decide +kernel

def block113 : Tree 9 :=
  .fork 1 5 block111 block112
theorem ok113 : valid 68853957150 36149404383264 block113 = true := compose (i := 1) (j := 5) (y := 68853957150) (n := 36149404383264) ok111 ok112

def block114 : Tree 9 :=
  .fork 0 5 block38 block113
theorem ok114 : valid 68853957150 965032294400 block114 = true := compose (i := 0) (j := 5) (y := 68853957150) (n := 965032294400) ok38 ok113

def block115 : Tree 9 :=
  .fork 3 4 block21 block114
theorem ok115 : valid 68853957150 413128996864 block115 = true := compose (i := 3) (j := 4) (y := 68853957150) (n := 413128996864) ok21 ok114

def block116 : Tree 9 :=
  .fork 2 4 block20 block115
theorem ok116 : valid 68853957150 138246895616 block116 = true := compose (i := 2) (j := 4) (y := 68853957150) (n := 138246895616) ok20 ok115

def block117 : Tree 9 :=
  .fork 1 4 block19 block116
theorem ok117 : valid 68853957150 807933952 block117 = true := compose (i := 1) (j := 4) (y := 68853957150) (n := 807933952) ok19 ok116

def block118 : Tree 9 :=
  (.fork 0 5
 (.reject 36343984656 36343984656)
 (.fork 1 5
 (.fork 2 5
 (.fork 3 5
 (.fork 4 5
 (.triangle 1 4 5)
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36342748161 36342748161)
 (.fork 2 6
 (.reject 36344967456 36344967456)
 (.fork 3 6
 (.reject 36344963856 36344963856)
 (.fork 4 6
 (.reject 36342748161 36342748161)
 (.fork 5 6
 (.reject 36343984656 36343984656)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8))))))))))))))))))
 (.fork 4 5
 (.triangle 1 4 5)
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36342748161 36342748161)
 (.fork 2 6
 (.reject 36344967456 36344967456)
 (.fork 3 6
 (.fork 4 6
 (.triangle 3 4 6)
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 35737003011 35491284561)
 (.fork 4 7
 (.reject 36342748161 36342748161)
 (.fork 5 7
 (.reject 36342748161 36342748161)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.reject 17734071606 17987802981)
 (.near 142 5 6))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 241 5 6))))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 35737003011 35491284561)
 (.fork 4 7
 (.reject 36091089921 36091089921)
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8)))))))))))))
 (.fork 4 6
 (.reject 36342748161 36342748161)
 (.fork 5 6
 (.reject 36342748161 36342748161)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8)))))))))))))))))))
 (.fork 3 5
 (.reject 36344963856 36344963856)
 (.fork 4 5
 (.triangle 1 4 5)
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36291630081 36309198081)
 (.fork 2 6
 (.fork 3 6
 (.reject 36329238816 36329238816)
 (.fork 4 6
 (.triangle 2 4 6)
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36329238816 36329238816)
 (.fork 3 7
 (.fork 4 7
 (.triangle 3 4 7)
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 36093305616 36093305616)
 (.fork 4 8
 (.reject 36344705556 36344705556)
 (.fork 5 8
 (.reject 18019284501 18019284501)
 (.near 209 1 5))))))))
 (.fork 6 7
 (.reject 36329238816 36329238816)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 27253809456 27253805856)
 (.near 241 5 6))))))))
 (.fork 4 7
 (.reject 36344705556 36344705556)
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 18019284501 18019284501)
 (.near 206 2 6))))))))
 (.fork 6 7
 (.reject 36329238816 36329238816)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 241 5 6))))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36329238816 36329238816)
 (.fork 3 7
 (.fork 4 7
 (.triangle 3 4 7)
 (.fork 5 7
 (.reject 36093305616 36093305616)
 (.fork 6 7
 (.reject 36329238816 36329238816)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8)))))))
 (.fork 4 7
 (.reject 36344705556 36344705556)
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8))))))
 (.fork 6 7
 (.reject 36329238816 36329238816)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8))))))))))))))
 (.fork 3 6
 (.reject 36344963856 36344963856)
 (.fork 4 6
 (.reject 36344705556 36344705556)
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 206 5 8)))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 177 6 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 177 6 8))))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8))))))))))))))))))))
 (.fork 2 5
 (.reject 36344967456 36344967456)
 (.fork 3 5
 (.reject 36344963856 36344963856)
 (.fork 4 5
 (.reject 36344705556 36344705556)
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.reject 36329239056 36329239056)
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 209 5 8))))))
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 177 6 8))))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 238 4 8))))))))))))))))))))
theorem ok118 : valid 964358840846 69527410704 block118 = true := by decide +kernel

def block119 : Tree 9 :=
  (.reject 36343984656 36343984656)
theorem ok119 : valid 35596827632174 621430708240 block119 = true := by decide +kernel

def block120 : Tree 9 :=
  (.fork 2 5
 (.reject 36342748161 36342748161)
 (.fork 3 5
 (.fork 4 5
 (.triangle 1 4 5)
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36342748161 36342748161)
 (.fork 2 6
 (.fork 3 6
 (.fork 4 6
 (.triangle 2 4 6)
 (.fork 5 6
 (.triangle 3 5 6)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36329238816 36329238816)
 (.fork 3 7
 (.reject 36343980816 36343980816)
 (.fork 4 7
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8))))))
 (.fork 6 7
 (.reject 36329238816 36329238816)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))))
 (.fork 5 7
 (.reject 36343980816 36343980816)
 (.fork 6 7
 (.reject 36329238816 36329238816)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8)))))))))))))
 (.fork 4 6
 (.triangle 2 4 6)
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 35759678466 35759743041)
 (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.triangle 3 5 7)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 36092322576 36092322576)
 (.fork 4 8
 (.reject 36091089921 36091089921)
 (.fork 5 8
 (.reject 36092322576 36092322576)
 (.fork 6 8
 (.reject 35759677506 35759677506)
 (.fork 7 8
 (.reject 36092322576 36092322576)
 (.tiny 8)))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 36092322576 36092322576)
 (.fork 4 8
 (.reject 36091089921 36091089921)
 (.fork 5 8
 (.reject 36092322576 36092322576)
 (.fork 6 8
 (.fork 7 8
 .profile
 (.tiny 8))
 (.fork 7 8
 (.reject 36092322576 36092322576)
 (.tiny 8)))))))))))
 (.fork 5 7
 (.triangle 3 5 7)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 26885584131 22416918081)
 (.fork 4 8
 (.fork 5 8
 (.reject 31812899841 28038026241)
 (.fork 6 8
 (.reject 30955537986 19367293011)
 (.near 177 2 6)))
 (.fork 5 8
 (.reject 32315229441 32315229441)
 (.fork 6 8
 (.reject 35467499061 35467499061)
 (.near 177 2 6))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 26885584131 22416918081)
 (.near 241 5 6))))))))
 (.fork 4 7
 (.reject 36341761281 36341761281)
 (.fork 5 7
 (.reject 36341761281 36341761281)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.reject 18002507046 17987826021)
 (.near 142 5 6))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 241 5 6))))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 35759678466 35759743041)
 (.fork 3 7
 (.fork 4 7
 (.reject 36092322576 36092322576)
 (.fork 5 7
 (.triangle 3 5 7)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 36092322576 36092322576)
 (.near 241 6 7)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8)))))))
 (.fork 4 7
 (.fork 5 7
 (.reject 36091089921 36091089921)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))))
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8))))))))))))))
 (.fork 3 6
 (.reject 36343980816 36343980816)
 (.fork 4 6
 (.reject 36342748161 36342748161)
 (.fork 5 6
 (.reject 36343980816 36343980816)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8))))))))))))))))))
 (.fork 4 5
 (.triangle 1 4 5)
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36342748161 36342748161)
 (.fork 2 6
 (.fork 3 6
 (.reject 36329238816 36329238816)
 (.fork 4 6
 (.triangle 2 4 6)
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36329238816 36329238816)
 (.fork 3 7
 (.fork 4 7
 (.fork 5 7
 (.reject 36091089921 36091089921)
 (.fork 6 7
 (.reject 36329238816 36329238816)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 36091089921 36091089921)
 (.fork 5 8
 (.fork 6 8
 (.triangle 5 6 8)
 (.fork 7 8
 (.triangle 3 7 8)
 .profile))
 (.fork 6 8
 (.reject 36329238816 36329238816)
 (.fork 7 8
 (.triangle 3 7 8)
 (.tiny 8)))))
 (.fork 4 8
 (.reject 36091089921 36091089921)
 (.fork 5 8
 (.reject 36091089921 36091089921)
 (.fork 6 8
 (.reject 36329238816 36329238816)
 (.fork 7 8
 (.reject 36091089921 36091089921)
 (.tiny 8)))))))))))
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 18019284501 18019284501)
 (.fork 6 8
 (.fork 7 8
 (.triangle 3 7 8)
 .profile)
 (.fork 7 8
 (.triangle 3 7 8)
 (.near 46 1 5)))))
 (.fork 4 8
 (.fork 5 8
 (.reject 31812899841 28038026241)
 (.near 209 1 5))
 (.fork 5 8
 (.reject 18019284501 18019284501)
 (.near 209 1 5))))))))
 (.fork 6 7
 (.reject 36329238816 36329238816)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.reject 32318435856 32318435856)
 (.fork 7 8
 (.triangle 3 7 8)
 (.near 14 5 6)))))
 (.near 241 5 6))))))))
 (.fork 4 7
 (.fork 5 7
 (.reject 36091089921 36091089921)
 (.fork 6 7
 (.reject 36329238816 36329238816)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 26716819521 27249439746)
 (.fork 5 8
 (.fork 6 8
 (.triangle 5 6 8)
 (.near 174 1 5))
 (.near 206 2 6)))))))))
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 18019284501 18019284501)
 (.near 206 2 6))))))))
 (.fork 6 7
 (.reject 36329238816 36329238816)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 241 5 6))))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36329238816 36329238816)
 (.fork 3 7
 (.fork 4 7
 (.reject 36091089921 36091089921)
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 17734067511 17232828261)
 (.fork 6 8
 (.reject 36329238816 36329238816)
 (.near 142 3 7))))
 (.fork 4 8
 (.fork 5 8
 (.reject 31812899841 28038026241)
 (.fork 6 8
 (.reject 36329238816 36329238816)
 (.fork 7 8
 (.reject 17734067511 17232828261)
 (.near 113 3 7))))
 (.fork 5 8
 (.fork 6 8
 (.fork 7 8
 (.triangle 5 7 8)
 (.near 113 3 7))
 (.fork 7 8
 (.triangle 5 7 8)
 (.near 113 3 7)))
 (.fork 6 8
 (.reject 36329238816 36329238816)
 (.near 134 0 3))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.fork 6 8
 (.reject 32318435856 32318435856)
 (.fork 7 8
 (.triangle 3 7 8)
 (.near 46 1 5)))
 (.fork 6 8
 (.fork 7 8
 (.triangle 3 7 8)
 (.near 121 0 3))
 (.near 142 3 7))))
 (.near 241 5 7))))))
 (.fork 6 7
 (.reject 36329238816 36329238816)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8)))))))
 (.fork 4 7
 (.fork 5 7
 (.reject 36091089921 36091089921)
 (.fork 6 7
 (.reject 36329238816 36329238816)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))))
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8))))))
 (.fork 6 7
 (.reject 36329238816 36329238816)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8))))))))))))))
 (.fork 3 6
 (.fork 4 6
 (.reject 36342748161 36342748161)
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.fork 6 7
 (.triangle 3 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 22583735811 18027578961)
 (.fork 4 8
 (.reject 36342748161 36342748161)
 (.fork 5 8
 (.reject 36342748161 36342748161)
 (.near 198 0 3))))))))
 (.fork 6 7
 (.triangle 3 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 22583735811 18027578961)
 (.near 241 5 6))))))))
 (.fork 4 7
 (.reject 36342748161 36342748161)
 (.fork 5 7
 (.reject 36342748161 36342748161)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.reject 17734071606 17987802981)
 (.near 142 5 6))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 241 5 6))))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.triangle 3 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8)))))))
 (.fork 4 7
 (.reject 36091089921 36091089921)
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8)))))))))))))
 (.fork 4 6
 (.reject 36342748161 36342748161)
 (.fork 5 6
 (.reject 36342748161 36342748161)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8))))))))))))))))))))
theorem ok120 : valid 70781199737358 35805802797104 block120 = true := by decide +kernel

def block121 : Tree 9 :=
  (.fork 2 5
 (.reject 36344967456 36344967456)
 (.fork 3 5
 (.fork 4 5
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.fork 4 6
 (.reject 36342616596 36342616596)
 (.fork 5 6
 (.triangle 3 5 6)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 35468567811 35486369361)
 (.fork 4 7
 (.reject 36090958356 36090958356)
 (.fork 5 7
 (.fork 6 7
 (.reject 34918041171 35468412771)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 36090958356 36090958356)
 (.near 209 3 5))))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 (.near 81 3 5))
 (.near 142 4 5))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 241 4 5))))))))))))))
 (.fork 4 6
 (.reject 36342616596 36342616596)
 (.fork 5 6
 (.reject 36342616596 36342616596)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 (.near 78 4 5))
 (.near 142 4 5))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 241 4 5))))))))))))))))))
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.fork 4 6
 (.reject 36329239056 36329239056)
 (.fork 5 6
 (.triangle 3 5 6)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 35468567811 35486369361)
 (.fork 4 7
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8))))))
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))))
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8))))))
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8)))))))))))))
 (.fork 4 6
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36294386196 36294386196)
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 206 5 8)))))))
 (.fork 6 7
 (.reject 36294386196 36294386196)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 177 6 8))))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 35759612436 35759612436)
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.fork 6 8
 (.reject 35759612436 35759612436)
 (.near 177 5 7))
 (.near 206 6 7)))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 206 5 8)))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 177 6 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 177 6 8)))))))))))))
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 206 5 8)))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 177 6 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 177 6 8))))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8))))))))))))))))))
 (.fork 4 5
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.reject 36342616596 36342616596)
 (.fork 5 6
 (.reject 36342616596 36342616596)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 110 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 238 4 8)))))))))))))))
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.reject 36329239056 36329239056)
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 209 5 8))))))
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 177 6 8))))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 238 4 8))))))))))))))))))
theorem ok121 : valid 412455543310 106174546991152 block121 = true := by decide +kernel

def block122 : Tree 9 :=
  .fork 1 5 block120 block121
theorem ok122 : valid 412455543310 35805802797104 block122 = true := compose (i := 1) (j := 5) (y := 412455543310) (n := 35805802797104) ok120 ok121

def block123 : Tree 9 :=
  .fork 0 5 block119 block122
theorem ok123 : valid 412455543310 621430708240 block123 = true := compose (i := 0) (j := 5) (y := 412455543310) (n := 621430708240) ok119 ok122

def block124 : Tree 9 :=
  .fork 3 4 block118 block123
theorem ok124 : valid 412455543310 69527410704 block124 = true := compose (i := 3) (j := 4) (y := 412455543310) (n := 69527410704) ok118 ok123

def block125 : Tree 9 :=
  (.fork 3 4
 (.reject 36344963856 36344963856)
 (.fork 0 5
 (.reject 36343984656 36343984656)
 (.fork 1 5
 (.fork 2 5
 (.reject 36343984656 36343984656)
 (.fork 3 5
 (.reject 36343984656 36343984656)
 (.fork 4 5
 (.triangle 1 4 5)
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36342748161 36342748161)
 (.fork 2 6
 (.fork 3 6
 (.reject 36327272736 36312527136)
 (.fork 4 6
 (.fork 5 6
 (.reject 36342748161 36342748161)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 35776770336 35776770336)
 (.fork 5 7
 (.fork 6 7
 (.triangle 2 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 35776770336 35776770336)
 (.fork 3 8
 (.fork 4 8
 (.fork 5 8
 (.reject 31815115536 28040241936)
 (.fork 6 8
 (.triangle 4 6 8)
 (.fork 7 8
 .profile
 (.near 60 0 1))))
 (.fork 5 8
 (.reject 36092326416 36092326416)
 (.near 202 0 2)))
 (.fork 4 8
 (.fork 5 8
 (.reject 32316216321 32316216321)
 (.fork 6 8
 (.triangle 4 6 8)
 (.fork 7 8
 (.tiny 3)
 (.near 53 0 2))))
 (.fork 5 8
 (.reject 36092326416 36092326416)
 (.near 195 0 1))))))))
 (.fork 6 7
 (.triangle 2 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 35776770336 35776770336)
 (.fork 3 8
 (.fork 4 8
 (.reject 32316216321 32316216321)
 (.fork 5 8
 (.fork 6 8
 (.reject 35776770336 35776770336)
 (.fork 7 8
 .profile
 (.near 60 0 1)))
 (.near 202 0 2)))
 (.near 241 4 6)))))))))
 (.fork 3 7
 (.fork 4 7
 (.reject 36342748161 36342748161)
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 36092322576 36092322576)
 (.fork 4 8
 (.reject 36342748161 36342748161)
 (.fork 5 8
 (.reject 36092322576 36092322576)
 (.fork 6 8
 (.reject 22305338406 22288691556)
 (.fork 7 8
 (.reject 36092322576 36092322576)
 (.tiny 8)))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 36092322576 36092322576)
 (.fork 4 8
 (.reject 36342748161 36342748161)
 (.fork 5 8
 (.reject 36092322576 36092322576)
 (.near 195 0 1))))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.reject 22658093616 22658093616)
 (.fork 7 8
 (.triangle 3 7 8)
 (.near 74 0 2)))))
 (.fork 4 8
 (.reject 32316216321 32316216321)
 (.fork 5 8
 (.fork 6 8
 (.reject 22305338406 22288691556)
 (.near 177 2 6))
 (.fork 6 8
 (.reject 22305338406 22288691556)
 (.near 177 2 6))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.reject 32318435856 32318435856)
 (.fork 7 8
 (.triangle 3 7 8)
 (.near 14 4 6)))))
 (.near 241 4 6))))))))
 (.fork 4 7
 (.reject 36342748161 36342748161)
 (.fork 5 7
 (.reject 36342748161 36342748161)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.reject 22305338406 22288691556)
 (.near 142 4 6))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 241 4 6)))))))))))))
 (.fork 5 6
 (.reject 36343984656 36343984656)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.triangle 2 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 35776770336 35776770336)
 (.near 241 3 8))))))))
 (.fork 3 7
 (.fork 4 7
 (.reject 36093305616 36093305616)
 (.fork 5 7
 (.reject 36343984656 36343984656)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 36093305616 36093305616)
 (.near 241 6 7)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8)))))))
 (.fork 4 7
 (.fork 5 7
 (.reject 36091089921 36091089921)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))))
 (.fork 5 7
 (.reject 36343984656 36343984656)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8))))))))))))))
 (.fork 3 6
 (.reject 36344963856 36344963856)
 (.fork 4 6
 (.reject 36342748161 36342748161)
 (.fork 5 6
 (.reject 36343984656 36343984656)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.near 252 0 1)))))))))))))))))))
 (.fork 2 5
 (.fork 3 5
 (.reject 36343984416 36343984416)
 (.fork 4 5
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36343984416 36343984416)
 (.fork 3 6
 (.fork 4 6
 (.fork 5 6
 (.triangle 4 5 6)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36329235216 36329235216)
 (.fork 4 7
 (.reject 36291241236 36291241236)
 (.fork 5 7
 (.reject 36291241236 36291241236)
 (.fork 6 7
 (.reject 36329235216 36329235216)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 225 1 4))))))))))))))
 (.fork 5 6
 (.reject 36343984416 36343984416)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 35776766256 35776762656)
 (.fork 4 7
 (.fork 5 7
 (.triangle 4 5 7)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 35267835156 35267835156)
 (.fork 5 8
 (.reject 35267835156 35267835156)
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 (.near 81 2 5))
 (.near 142 4 5))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 26711454996 26711454996)
 (.near 225 1 4))))))))
 (.fork 5 7
 (.reject 36343984416 36343984416)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 (.near 81 2 5))
 (.near 142 4 5))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 241 4 5))))))))))))))
 (.fork 4 6
 (.fork 5 6
 (.triangle 4 5 6)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36291241236 36291241236)
 (.fork 5 7
 (.reject 36291241236 36291241236)
 (.fork 6 7
 (.reject 36291241236 36291241236)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 225 1 4))))))))))))))
 (.fork 5 6
 (.reject 36343984416 36343984416)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.fork 6 8
 (.fork 7 8
 (.triangle 6 7 8)
 (.near 78 4 5))
 (.near 142 4 5))))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 241 4 5))))))))))))))))))
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36343984416 36343984416)
 (.fork 3 6
 (.fork 4 6
 (.reject 36329235216 36329235216)
 (.fork 5 6
 (.reject 36343984416 36343984416)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36329235216 36329235216)
 (.fork 4 7
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8))))))
 (.fork 6 7
 (.reject 36329235216 36329235216)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))))
 (.fork 5 7
 (.reject 36343984416 36343984416)
 (.fork 6 7
 (.reject 36329235216 36329235216)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8)))))))))))))
 (.fork 4 6
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.fork 5 7
 (.reject 35203872276 35203872276)
 (.fork 6 7
 (.triangle 4 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 35203872276 35203872276)
 (.near 206 5 8))))))))
 (.fork 5 7
 (.reject 36343984416 36343984416)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 177 6 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 177 6 8))))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.triangle 4 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 22322116116 22322116116)
 (.near 206 5 8))))))))
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 36092326176 36092326176)
 (.near 206 6 7)))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 206 5 8)))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 177 6 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 177 6 8)))))))))))))
 (.fork 5 6
 (.reject 36343984416 36343984416)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 241 3 8)))))))))))))))))))
 (.fork 3 5
 (.reject 36344963856 36344963856)
 (.fork 4 5
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.fork 5 6
 (.triangle 4 5 6)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36291241236 36291241236)
 (.fork 5 7
 (.reject 36291241236 36291241236)
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 238 4 8))))))))))
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 209 5 8))))))
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 174 6 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 209 5 8))))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 110 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 238 4 8)))))))))))))))
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.reject 36329239056 36329239056)
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 209 5 8))))))
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 177 6 8))))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 238 4 8)))))))))))))))))))))
theorem ok125 : valid 137573442062 344409511952 block125 = true := by decide +kernel

def block126 : Tree 9 :=
  .fork 2 4 block124 block125
theorem ok126 : valid 137573442062 69527410704 block126 = true := compose (i := 2) (j := 4) (y := 137573442062) (n := 69527410704) ok124 ok125

def block127 : Tree 9 :=
  (.fork 2 4
 (.reject 36344967456 36344967456)
 (.fork 3 4
 (.reject 36344963856 36344963856)
 (.fork 0 5
 (.reject 36343984656 36343984656)
 (.fork 1 5
 (.reject 36343984656 36343984656)
 (.fork 2 5
 (.reject 36343984656 36343984656)
 (.fork 3 5
 (.reject 36343984656 36343984656)
 (.fork 4 5
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.fork 5 6
 (.triangle 4 5 6)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.fork 5 7
 (.triangle 4 5 7)
 (.fork 6 7
 (.triangle 4 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 238 4 8))))
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8)))))))
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 238 4 8))))))))))
 (.fork 5 6
 (.reject 36343984656 36343984656)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 97 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 222 5 8)))))))))))))))
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.reject 36329239056 36329239056)
 (.fork 5 6
 (.reject 36343984656 36343984656)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.near 254 0 8)))))))))))))))))))))
theorem ok127 : valid 134480398 206966372368 block127 = true := by decide +kernel

def block128 : Tree 9 :=
  .fork 1 4 block126 block127
theorem ok128 : valid 134480398 69527410704 block128 = true := compose (i := 1) (j := 4) (y := 134480398) (n := 69527410704) ok126 ok127

def block129 : Tree 9 :=
  .fork 0 4 block117 block128
theorem ok129 : valid 134480398 807933952 block129 = true := compose (i := 0) (j := 4) (y := 134480398) (n := 807933952) ok117 ok128

def block130 : Tree 9 :=
  .fork 2 3 block18 block129
theorem ok130 : valid 134480398 268965888 block130 = true := compose (i := 2) (j := 3) (y := 134480398) (n := 268965888) ok18 ok129

def block131 : Tree 9 :=
  .fork 1 3 block17 block130
theorem ok131 : valid 134480398 526336 block131 = true := compose (i := 1) (j := 3) (y := 134480398) (n := 526336) ok17 ok130

def block132 : Tree 9 :=
  (.fork 1 3
 (.fork 2 3
 (.fork 0 4
 (.reject 36344906256 36344906256)
 (.fork 1 4
 (.reject 36344963841 36344963841)
 (.fork 2 4
 (.reject 36344967456 36344967456)
 (.fork 3 4
 (.reject 36344963841 36344963841)
 (.fork 0 5
 (.reject 36343984656 36343984656)
 (.fork 1 5
 (.reject 36343984656 36343984656)
 (.fork 2 5
 (.reject 36343984656 36343984656)
 (.fork 3 5
 (.reject 36343984656 36343984656)
 (.fork 4 5
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.fork 5 6
 (.triangle 4 5 6)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 35199678036 35199678036)
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 102 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 102 7 8)))))))
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 233 4 8))))))))))))
 (.fork 5 6
 (.reject 36343984656 36343984656)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 102 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 217 5 8)))))))))))))))))
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.reject 36329239056 36329239056)
 (.fork 5 6
 (.reject 36343984656 36343984656)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 246 3 8))))))))))))))))))))))))
 (.fork 0 4
 (.reject 36344906256 36344906256)
 (.fork 1 4
 (.reject 36344963841 36344963841)
 (.fork 2 4
 (.fork 3 4
 (.fork 0 5
 (.reject 36343984656 36343984656)
 (.fork 1 5
 (.reject 36343984656 36343984656)
 (.fork 2 5
 (.reject 36344906016 36344906016)
 (.fork 3 5
 (.reject 36344963841 36344963841)
 (.fork 4 5
 (.reject 36344906016 36344906016)
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.reject 36329239056 36329239056)
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 18019813221 13439104596)
 (.near 198 3 4))))))))
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.fork 5 8
 (.reject 32318435856 32318435856)
 (.near 198 3 4))))))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 249 3 4))))))))))))))))))))))
 (.fork 0 5
 (.reject 36343984656 36343984656)
 (.fork 1 5
 (.reject 36343984656 36343984656)
 (.fork 2 5
 (.reject 36344906016 36344906016)
 (.fork 3 5
 (.fork 4 5
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36343980801 36343980801)
 (.fork 4 6
 (.reject 36344906016 36344906016)
 (.fork 5 6
 (.reject 36343980801 36343980801)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 102 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 217 5 8)))))))))))))))))
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36343980801 36343980801)
 (.fork 4 6
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36329177376 36329177376)
 (.fork 5 7
 (.reject 36343980801 36343980801)
 (.fork 6 7
 (.reject 36329177376 36329177376)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 230 5 6)))))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36329177376 36329177376)
 (.fork 5 7
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 102 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 102 7 8)))))))
 (.fork 6 7
 (.reject 36329177376 36329177376)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 230 4 8)))))))))))))
 (.fork 5 6
 (.reject 36343980801 36343980801)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 102 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 217 5 8))))))))))))))))))
 (.fork 4 5
 (.reject 36344906016 36344906016)
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.reject 36329239056 36329239056)
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.fork 6 7
 (.triangle 5 6 7)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 217 5 8)))))
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 185 6 8)))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.near 249 2 8))))))))))))))))))))))
 (.fork 3 4
 (.reject 36344963841 36344963841)
 (.fork 0 5
 (.reject 36343984656 36343984656)
 (.fork 1 5
 (.reject 36343984656 36343984656)
 (.fork 2 5
 (.reject 36343984656 36343984656)
 (.fork 3 5
 (.reject 36343984656 36343984656)
 (.fork 4 5
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.fork 5 6
 (.triangle 4 5 6)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 35199678036 35199678036)
 (.fork 5 7
 (.fork 6 7
 (.reject 35199678036 35199678036)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 102 7 8)))))))
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 233 4 8))))))))))))
 (.fork 5 6
 (.reject 36343984656 36343984656)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 102 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 217 5 8)))))))))))))))))
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.reject 36329239056 36329239056)
 (.fork 5 6
 (.reject 36343984656 36343984656)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 246 3 8)))))))))))))))))))))))))
 (.fork 2 3
 (.reject 36344967456 36344967456)
 (.fork 0 4
 (.reject 36344906256 36344906256)
 (.fork 1 4
 (.reject 36344906256 36344906256)
 (.fork 2 4
 (.reject 36344906256 36344906256)
 (.fork 3 4
 (.fork 0 5
 (.reject 36343984656 36343984656)
 (.fork 1 5
 (.reject 36343984656 36343984656)
 (.fork 2 5
 (.reject 36343984656 36343984656)
 (.fork 3 5
 (.fork 4 5
 (.triangle 3 4 5)
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36341613891 36341613891)
 (.fork 4 6
 (.reject 36341613891 36341613891)
 (.fork 5 6
 (.reject 36343984656 36343984656)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 113 7 8)))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 246 3 8))))))))))))))))
 (.fork 4 5
 (.reject 36344906256 36344906256)
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.reject 36329239056 36329239056)
 (.fork 5 6
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36309455376 36309455376)
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.near 177 6 8))))))))))))
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 238 4 8))))))))))))))))))))
 (.fork 0 5
 (.reject 36343984656 36343984656)
 (.fork 1 5
 (.reject 36343984656 36343984656)
 (.fork 2 5
 (.reject 36343984656 36343984656)
 (.fork 3 5
 (.reject 36343984656 36343984656)
 (.fork 4 5
 (.reject 36344906256 36344906256)
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.reject 36329239056 36329239056)
 (.fork 5 6
 (.reject 36343984656 36343984656)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.near 254 0 8)))))))))))))))))))))))))
theorem ok132 : valid 262662 134744072 block132 = true := by decide +kernel

def block133 : Tree 9 :=
  .fork 0 3 block131 block132
theorem ok133 : valid 262662 526336 block133 = true := compose (i := 0) (j := 3) (y := 262662) (n := 526336) ok131 ok132

def block134 : Tree 9 :=
  .fork 1 2 block16 block133
theorem ok134 : valid 262662 0 block134 = true := compose (i := 1) (j := 2) (y := 262662) (n := 0) ok16 ok133

def block135 : Tree 9 :=
  (.fork 1 2
 (.reject 36344967681 36344967681)
 (.fork 0 3
 (.reject 36344963856 36344963856)
 (.fork 1 3
 (.reject 36344963856 36344963856)
 (.fork 2 3
 (.fork 0 4
 (.reject 36344906256 36344906256)
 (.fork 1 4
 (.reject 36344906256 36344906256)
 (.fork 2 4
 (.reject 36344959026 36344959026)
 (.fork 3 4
 (.reject 36344963856 36344963856)
 (.fork 0 5
 (.reject 36343984656 36343984656)
 (.fork 1 5
 (.reject 36343984656 36343984656)
 (.fork 2 5
 (.reject 36343984656 36343984656)
 (.fork 3 5
 (.reject 36343984656 36343984656)
 (.fork 4 5
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.reject 36342748176 36342748176)
 (.fork 5 6
 (.reject 36343984656 36343984656)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.fork 3 8
 (.reject 32318435856 32318435856)
 (.fork 4 8
 (.reject 32318435856 32318435856)
 (.near 101 7 8))))))
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.fork 1 8
 (.reject 32318435856 32318435856)
 (.fork 2 8
 (.reject 32318435856 32318435856)
 (.near 217 5 8)))))))))))))))))
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.reject 36329239056 36329239056)
 (.fork 5 6
 (.reject 36343984656 36343984656)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.fork 0 8
 (.reject 32318435856 32318435856)
 (.near 246 3 8))))))))))))))))))))))))
 (.fork 0 4
 (.reject 36344906256 36344906256)
 (.fork 1 4
 (.reject 36344906256 36344906256)
 (.fork 2 4
 (.reject 36344906256 36344906256)
 (.fork 3 4
 (.reject 36344963856 36344963856)
 (.fork 0 5
 (.reject 36343984656 36343984656)
 (.fork 1 5
 (.reject 36343984656 36343984656)
 (.fork 2 5
 (.reject 36343984656 36343984656)
 (.fork 3 5
 (.reject 36343984656 36343984656)
 (.fork 4 5
 (.reject 36344906256 36344906256)
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.reject 36329239056 36329239056)
 (.fork 5 6
 (.reject 36343984656 36343984656)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.fork 5 7
 (.reject 36093309456 36093309456)
 (.fork 6 7
 (.reject 36329239056 36329239056)
 (.near 253 1 8)))))))))))))))))))))))))))
theorem ok135 : valid 514 262148 block135 = true := by decide +kernel

def block136 : Tree 9 :=
  .fork 0 2 block134 block135
theorem ok136 : valid 514 0 block136 = true := compose (i := 0) (j := 2) (y := 514) (n := 0) ok134 ok135

def block137 : Tree 9 :=
  (.fork 0 2
 (.reject 36344967456 36344967456)
 (.fork 1 2
 (.reject 36344967681 36344967681)
 (.fork 0 3
 (.reject 36344963856 36344963856)
 (.fork 1 3
 (.reject 36344963856 36344963856)
 (.fork 2 3
 (.reject 36344967456 36344967456)
 (.fork 0 4
 (.reject 36344906256 36344906256)
 (.fork 1 4
 (.reject 36344906256 36344906256)
 (.fork 2 4
 (.reject 36344906256 36344906256)
 (.fork 3 4
 (.reject 36344963856 36344963856)
 (.fork 0 5
 (.reject 36343984656 36343984656)
 (.fork 1 5
 (.reject 36343984656 36343984656)
 (.fork 2 5
 (.reject 36343984656 36343984656)
 (.fork 3 5
 (.reject 36343984656 36343984656)
 (.fork 4 5
 (.reject 36344906256 36344906256)
 (.fork 0 6
 (.reject 36329239056 36329239056)
 (.fork 1 6
 (.reject 36329239056 36329239056)
 (.fork 2 6
 (.reject 36329239056 36329239056)
 (.fork 3 6
 (.reject 36329239056 36329239056)
 (.fork 4 6
 (.reject 36329239056 36329239056)
 (.fork 5 6
 (.reject 36343984656 36343984656)
 (.fork 0 7
 (.reject 36093309456 36093309456)
 (.fork 1 7
 (.reject 36093309456 36093309456)
 (.fork 2 7
 (.reject 36093309456 36093309456)
 (.fork 3 7
 (.reject 36093309456 36093309456)
 (.fork 4 7
 (.reject 36093309456 36093309456)
 (.near 127 7 8))))))))))))))))))))))))))
theorem ok137 : valid 0 514 block137 = true := by decide +kernel

def block138 : Tree 9 :=
  .fork 0 1 block136 block137
theorem ok138 : valid 0 0 block138 = true := compose (i := 0) (j := 1) (y := 0) (n := 0) ok136 ok137

def plan9 := block138
theorem checked9 : valid 0 0 plan9 = true := ok138
#print axioms checked9
end Erdos151.Order67.G11Core.Excess
