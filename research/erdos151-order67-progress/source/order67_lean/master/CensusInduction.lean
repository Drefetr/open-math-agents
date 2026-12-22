import order67_lean.master.CensusBase
import order67_lean.master.CensusLevel
import order67_lean.master.SplitLevel02
import order67_lean.master.SplitLevel03
import order67_lean.master.SplitLevel04
import order67_lean.master.SplitLevel05
import order67_lean.master.SplitLevel06
import order67_lean.master.SplitLevel07
import order67_lean.master.SplitLevel08
import order67_lean.master.SplitLevel09
import order67_lean.master.SplitLevel10
import order67_lean.master.SplitLevel11
import order67_lean.master.SplitLevel12
import order67_lean.master.SplitLevel13

namespace Erdos151.Order67.Master.Region14

theorem census03 : Census 3 (childList02.map toRows) :=
  level_sound 2 (by decide) (by decide) childList01 childList02 splits_02
    parentsGood_02 census02 allParentsOK_02

theorem census04 : Census 4 (childList03.map toRows) :=
  level_sound 3 (by decide) (by decide) childList02 childList03 splits_03
    parentsGood_03 census03 allParentsOK_03

theorem census05 : Census 5 (childList04.map toRows) :=
  level_sound 4 (by decide) (by decide) childList03 childList04 splits_04
    parentsGood_04 census04 allParentsOK_04

theorem census06 : Census 6 (childList05.map toRows) :=
  level_sound 5 (by decide) (by decide) childList04 childList05 splits_05
    parentsGood_05 census05 allParentsOK_05

theorem census07 : Census 7 (childList06.map toRows) :=
  level_sound 6 (by decide) (by decide) childList05 childList06 splits_06
    parentsGood_06 census06 allParentsOK_06

theorem census08 : Census 8 (childList07.map toRows) :=
  level_sound 7 (by decide) (by decide) childList06 childList07 splits_07
    parentsGood_07 census07 allParentsOK_07

theorem census09 : Census 9 (childList08.map toRows) :=
  level_sound 8 (by decide) (by decide) childList07 childList08 splits_08
    parentsGood_08 census08 allParentsOK_08

theorem census10 : Census 10 (childList09.map toRows) :=
  level_sound 9 (by decide) (by decide) childList08 childList09 splits_09
    parentsGood_09 census09 allParentsOK_09

theorem census11 : Census 11 (childList10.map toRows) :=
  level_sound 10 (by decide) (by decide) childList09 childList10 splits_10
    parentsGood_10 census10 allParentsOK_10

theorem census12 : Census 12 (childList11.map toRows) :=
  level_sound 11 (by decide) (by decide) childList10 childList11 splits_11
    parentsGood_11 census11 allParentsOK_11

theorem census13 : Census 13 (childList12.map toRows) :=
  level_sound 12 (by decide) (by decide) childList11 childList12 splits_12
    parentsGood_12 census12 allParentsOK_12

theorem censusSplit14 : Census 14 (childList13.map toRows) :=
  level_sound 13 (by decide) (by decide) childList12 childList13 splits_13
    parentsGood_13 census13 allParentsOK_13

end Erdos151.Order67.Master.Region14
