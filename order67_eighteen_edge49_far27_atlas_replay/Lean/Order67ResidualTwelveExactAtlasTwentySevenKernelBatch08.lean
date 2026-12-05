import Order67ResidualTwelveExactAtlasTwentySevenKernelSearch

/-! Exhaustive Boolean cut checks for the 27-edge atlas. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven.KernelS57N2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def outside : Array Nat := #[6, 33, 65, 48, 72, 74, 52]
def near : Array Nat := #[0, 8, 8, 6]
def farPerms : Array (Array Nat) := #[#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 4, 3, 6, 5]]
def nearPerms : Array (Array Nat) := #[#[0, 1, 2, 3], #[0, 2, 1, 3]]
def witnessMasks : Array (List Nat) := #[]
def options : Array (List Nat) := #[[0], [1, 2, 4, 8, 16, 32, 64], [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96], [7, 11, 13, 19, 21, 25, 26, 28, 35, 37, 38, 41, 42, 44, 50, 56, 67, 69, 70, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112], [27, 29, 39, 43, 45, 58, 71, 83, 85, 92, 99, 101, 102, 108, 114, 120], [103], [], []]
def common : Nat := 79229371753678602596784341311
def touching : Nat := 312259094624312664869215731036717056000

def select3_2_2_1 : Nat → Array MaskRoute
  | _ => #[]

def accept3_2_2_1 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select3_2_2_1 (m 0)) m

theorem checked3_2_2_1 : search (packedCompatible near common touching) accept3_2_2_1 0
    (rowDomains options [3, 2, 2, 1]) (fun _ => 0) = true := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.KernelS57N2

namespace Erdos151.Order67.ResidualTwelveTwentySeven.KernelS57N3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def outside : Array Nat := #[6, 33, 65, 48, 72, 74, 52]
def near : Array Nat := #[2, 1, 8, 4]
def farPerms : Array (Array Nat) := #[#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 4, 3, 6, 5]]
def nearPerms : Array (Array Nat) := #[#[0, 1, 2, 3], #[0, 1, 3, 2], #[1, 0, 2, 3], #[1, 0, 3, 2], #[2, 3, 0, 1], #[2, 3, 1, 0], #[3, 2, 0, 1], #[3, 2, 1, 0]]
def witnessMasks : Array (List Nat) := #[[9, 17, 96, 96]]
def options : Array (List Nat) := #[[0], [1, 2, 4, 8, 16, 32, 64], [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96], [7, 11, 13, 19, 21, 25, 26, 28, 35, 37, 38, 41, 42, 44, 50, 56, 67, 69, 70, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112], [27, 29, 39, 43, 45, 58, 71, 83, 85, 92, 99, 101, 102, 108, 114, 120], [103], [], []]
def common : Nat := 79229371753678602596784341311
def touching : Nat := 312259094624312664869215731036717056000

def select2_2_2_2 : Nat → Array MaskRoute
  | 9 => #[
    ⟨152133728, 0, 0, 0⟩
  ]
  | 17 => #[
    ⟨285827168, 0, 0, 2⟩
  ]
  | 96 => #[
    ⟨1616906513, 0, 0, 4⟩,
    ⟨1616908553, 0, 0, 6⟩
  ]
  | _ => #[]

def accept2_2_2_2 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select2_2_2_2 (m 0)) m

theorem checked2_2_2_2 : search (packedCompatible near common touching) accept2_2_2_2 0
    (rowDomains options [2, 2, 2, 2]) (fun _ => 0) = true := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.KernelS57N3

namespace Erdos151.Order67.ResidualTwelveTwentySeven.KernelS57N6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def outside : Array Nat := #[6, 33, 65, 48, 72, 74, 52]
def near : Array Nat := #[8, 8, 8, 7]
def farPerms : Array (Array Nat) := #[#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 4, 3, 6, 5]]
def nearPerms : Array (Array Nat) := #[#[0, 1, 2, 3], #[0, 2, 1, 3], #[1, 0, 2, 3], #[1, 2, 0, 3], #[2, 0, 1, 3], #[2, 1, 0, 3]]
def witnessMasks : Array (List Nat) := #[]
def options : Array (List Nat) := #[[0], [1, 2, 4, 8, 16, 32, 64], [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96], [7, 11, 13, 19, 21, 25, 26, 28, 35, 37, 38, 41, 42, 44, 50, 56, 67, 69, 70, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112], [27, 29, 39, 43, 45, 58, 71, 83, 85, 92, 99, 101, 102, 108, 114, 120], [103], [], []]
def common : Nat := 79229371753678602596784341311
def touching : Nat := 312259094624312664869215731036717056000

def select2_2_2_1 : Nat → Array MaskRoute
  | _ => #[]

def accept2_2_2_1 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select2_2_2_1 (m 0)) m

theorem checked2_2_2_1 : search (packedCompatible near common touching) accept2_2_2_1 0
    (rowDomains options [2, 2, 2, 1]) (fun _ => 0) = true := by decide +kernel

def select2_2_3_0 : Nat → Array MaskRoute
  | _ => #[]

def accept2_2_3_0 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select2_2_3_0 (m 0)) m

theorem checked2_2_3_0 : search (packedCompatible near common touching) accept2_2_3_0 0
    (rowDomains options [2, 2, 3, 0]) (fun _ => 0) = true := by decide +kernel

def select2_3_2_0 : Nat → Array MaskRoute
  | _ => #[]

def accept2_3_2_0 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select2_3_2_0 (m 0)) m

theorem checked2_3_2_0 : search (packedCompatible near common touching) accept2_3_2_0 0
    (rowDomains options [2, 3, 2, 0]) (fun _ => 0) = true := by decide +kernel

def select3_2_2_0 : Nat → Array MaskRoute
  | _ => #[]

def accept3_2_2_0 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select3_2_2_0 (m 0)) m

theorem checked3_2_2_0 : search (packedCompatible near common touching) accept3_2_2_0 0
    (rowDomains options [3, 2, 2, 0]) (fun _ => 0) = true := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.KernelS57N6

namespace Erdos151.Order67.ResidualTwelveTwentySeven.KernelS63N1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def outside : Array Nat := #[10, 17, 96, 97, 98, 28, 28]
def near : Array Nat := #[0, 0, 8, 4]
def farPerms : Array (Array Nat) := #[#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 6, 5]]
def nearPerms : Array (Array Nat) := #[#[0, 1, 2, 3], #[0, 1, 3, 2], #[1, 0, 2, 3], #[1, 0, 3, 2]]
def witnessMasks : Array (List Nat) := #[]
def options : Array (List Nat) := #[[0], [1, 2, 4, 8, 16, 32, 64], [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96], [7, 11, 13, 19, 22, 25, 26, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 100, 104, 112], [27, 39, 43, 45, 51, 54, 57, 58, 71, 75, 77, 83, 86, 89, 90, 108, 116, 120], [59, 91], [], []]
def common : Nat := 1213961781029399385408287
def touching : Nat := 317243101918674787544794859146533928960

def select3_3_2_2 : Nat → Array MaskRoute
  | _ => #[]

def accept3_3_2_2 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select3_3_2_2 (m 0)) m

theorem checked3_3_2_2 : search (packedCompatible near common touching) accept3_3_2_2 0
    (rowDomains options [3, 3, 2, 2]) (fun _ => 0) = true := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.KernelS63N1

namespace Erdos151.Order67.ResidualTwelveTwentySeven.KernelS63N2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def outside : Array Nat := #[10, 17, 96, 97, 98, 28, 28]
def near : Array Nat := #[0, 8, 8, 6]
def farPerms : Array (Array Nat) := #[#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 6, 5]]
def nearPerms : Array (Array Nat) := #[#[0, 1, 2, 3], #[0, 2, 1, 3]]
def witnessMasks : Array (List Nat) := #[[25, 6, 104, 4], [25, 7, 96, 4], [42, 20, 73, 64], [42, 52, 65, 64], [104, 6, 25, 2]]
def options : Array (List Nat) := #[[0], [1, 2, 4, 8, 16, 32, 64], [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96], [7, 11, 13, 19, 22, 25, 26, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 100, 104, 112], [27, 39, 43, 45, 51, 54, 57, 58, 71, 75, 77, 83, 86, 89, 90, 108, 116, 120], [59, 91], [], []]
def common : Nat := 1213961781029399385408287
def touching : Nat := 317243101918674787544794859146533928960

def select3_2_2_2 : Nat → Array MaskRoute
  | _ => #[]

def accept3_2_2_2 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select3_2_2_2 (m 0)) m

theorem checked3_2_2_2 : search (packedCompatible near common touching) accept3_2_2_2 0
    (rowDomains options [3, 2, 2, 2]) (fun _ => 0) = true := by decide +kernel

def select3_2_3_1 : Nat → Array MaskRoute
  | 25 => #[
    ⟨419850244, 0, 0, 0⟩,
    ⟨425723652, 1, 0, 1⟩
  ]
  | 26 => #[
    ⟨436563972, 0, 2, 0⟩,
    ⟨442500868, 1, 2, 1⟩
  ]
  | 42 => #[
    ⟨705972544, 2, 0, 0⟩,
    ⟨708916288, 3, 0, 1⟩
  ]
  | 49 => #[
    ⟨822891072, 2, 2, 0⟩,
    ⟨826420288, 3, 2, 1⟩
  ]
  | 74 => #[
    ⟨1242835232, 2, 1, 0⟩,
    ⟨1243698208, 3, 1, 1⟩
  ]
  | 81 => #[
    ⟨1359753760, 2, 3, 0⟩,
    ⟨1361202208, 3, 3, 1⟩
  ]
  | 104 => #[
    ⟨1745230082, 4, 0, 0⟩
  ]
  | 112 => #[
    ⟨1879382529, 4, 2, 0⟩
  ]
  | _ => #[]

def accept3_2_3_1 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select3_2_3_1 (m 0)) m

theorem checked3_2_3_1 : search (packedCompatible near common touching) accept3_2_3_1 0
    (rowDomains options [3, 2, 3, 1]) (fun _ => 0) = true := by decide +kernel

def select3_3_2_1 : Nat → Array MaskRoute
  | 25 => #[
    ⟨419913732, 1, 0, 0⟩,
    ⟨426247684, 0, 0, 1⟩
  ]
  | 26 => #[
    ⟨436690948, 1, 2, 0⟩,
    ⟨443548932, 0, 2, 1⟩
  ]
  | 42 => #[
    ⟨708067648, 3, 0, 0⟩,
    ⟨709432384, 2, 0, 1⟩
  ]
  | 49 => #[
    ⟨824984128, 3, 2, 0⟩,
    ⟨827460672, 2, 2, 1⟩
  ]
  | 74 => #[
    ⟨1244206112, 2, 1, 1⟩,
    ⟨1247027488, 3, 1, 0⟩
  ]
  | 81 => #[
    ⟨1362234400, 2, 3, 1⟩,
    ⟨1363943968, 3, 3, 0⟩
  ]
  | 104 => #[
    ⟨1746470402, 4, 0, 1⟩
  ]
  | 112 => #[
    ⟨1880753409, 4, 2, 1⟩
  ]
  | _ => #[]

def accept3_3_2_1 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select3_3_2_1 (m 0)) m

theorem checked3_3_2_1 : search (packedCompatible near common touching) accept3_3_2_1 0
    (rowDomains options [3, 3, 2, 1]) (fun _ => 0) = true := by decide +kernel

def select4_2_2_1 : Nat → Array MaskRoute
  | _ => #[]

def accept4_2_2_1 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select4_2_2_1 (m 0)) m

theorem checked4_2_2_1 : search (packedCompatible near common touching) accept4_2_2_1 0
    (rowDomains options [4, 2, 2, 1]) (fun _ => 0) = true := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.KernelS63N2

namespace Erdos151.Order67.ResidualTwelveTwentySeven.KernelS63N3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def outside : Array Nat := #[10, 17, 96, 97, 98, 28, 28]
def near : Array Nat := #[2, 1, 8, 4]
def farPerms : Array (Array Nat) := #[#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 6, 5]]
def nearPerms : Array (Array Nat) := #[#[0, 1, 2, 3], #[0, 1, 3, 2], #[1, 0, 2, 3], #[1, 0, 3, 2], #[2, 3, 0, 1], #[2, 3, 1, 0], #[3, 2, 0, 1], #[3, 2, 1, 0]]
def witnessMasks : Array (List Nat) := #[[9, 9, 20, 112], [9, 10, 20, 112], [10, 25, 20, 96], [13, 33, 80, 80], [33, 40, 66, 81], [33, 42, 80, 80]]
def options : Array (List Nat) := #[[0], [1, 2, 4, 8, 16, 32, 64], [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96], [7, 11, 13, 19, 22, 25, 26, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 100, 104, 112], [27, 39, 43, 45, 51, 54, 57, 58, 71, 75, 77, 83, 86, 89, 90, 108, 116, 120], [59, 91], [], []]
def common : Nat := 1213961781029399385408287
def touching : Nat := 317243101918674787544794859146533928960

def select2_2_2_3 : Nat → Array MaskRoute
  | 9 => #[
    ⟨151590000, 0, 0, 0⟩,
    ⟨151655536, 1, 0, 0⟩
  ]
  | 10 => #[
    ⟨168367216, 1, 0, 2⟩
  ]
  | 12 => #[
    ⟨207622426, 2, 2, 4⟩
  ]
  | 17 => #[
    ⟨286395496, 1, 2, 2⟩
  ]
  | 18 => #[
    ⟨303107176, 1, 2, 0⟩,
    ⟨303172712, 0, 2, 0⟩
  ]
  | 20 => #[
    ⟨341838361, 2, 0, 4⟩
  ]
  | 33 => #[
    ⟨556286545, 4, 0, 0⟩
  ]
  | 34 => #[
    ⟨573587786, 4, 2, 0⟩
  ]
  | 40 => #[
    ⟨673268305, 4, 0, 2⟩,
    ⟨673726998, 3, 3, 6⟩,
    ⟨673727057, 5, 3, 4⟩
  ]
  | 48 => #[
    ⟨807551306, 4, 2, 2⟩,
    ⟨808468749, 3, 1, 6⟩,
    ⟨808468810, 5, 1, 4⟩
  ]
  | 65 => #[
    ⟨1095246385, 4, 1, 0⟩
  ]
  | 66 => #[
    ⟨1112547626, 4, 3, 0⟩
  ]
  | 72 => #[
    ⟨1212228145, 4, 1, 2⟩,
    ⟨1212686870, 3, 2, 6⟩,
    ⟨1212686897, 5, 2, 4⟩
  ]
  | 80 => #[
    ⟨1346511146, 4, 3, 2⟩,
    ⟨1347428621, 3, 0, 6⟩,
    ⟨1347428650, 5, 0, 4⟩
  ]
  | 96 => #[
    ⟨1611403546, 2, 2, 5⟩,
    ⟨1611926041, 2, 0, 5⟩
  ]
  | _ => #[]

def accept2_2_2_3 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select2_2_2_3 (m 0)) m

theorem checked2_2_2_3 : search (packedCompatible near common touching) accept2_2_2_3 0
    (rowDomains options [2, 2, 2, 3]) (fun _ => 0) = true := by decide +kernel

def select2_2_3_2 : Nat → Array MaskRoute
  | 9 => #[
    ⟨151613460, 0, 0, 1⟩,
    ⟨151678996, 1, 0, 1⟩
  ]
  | 10 => #[
    ⟨168390676, 1, 0, 3⟩
  ]
  | 12 => #[
    ⟨207624721, 2, 2, 6⟩
  ]
  | 17 => #[
    ⟨286418956, 1, 2, 3⟩
  ]
  | 18 => #[
    ⟨303130636, 1, 2, 1⟩,
    ⟨303196172, 0, 2, 1⟩
  ]
  | 20 => #[
    ⟨341842186, 2, 0, 6⟩
  ]
  | 33 => #[
    ⟨556290370, 4, 0, 1⟩
  ]
  | 34 => #[
    ⟨573590081, 4, 2, 1⟩
  ]
  | 40 => #[
    ⟨673272130, 4, 0, 3⟩,
    ⟨673715778, 3, 3, 4⟩,
    ⟨673730882, 5, 3, 6⟩
  ]
  | 48 => #[
    ⟨807553601, 4, 2, 3⟩,
    ⟨808455489, 3, 1, 4⟩,
    ⟨808471105, 5, 1, 6⟩
  ]
  | 65 => #[
    ⟨1095250210, 4, 1, 1⟩
  ]
  | 66 => #[
    ⟨1112549921, 4, 3, 1⟩
  ]
  | 72 => #[
    ⟨1212231970, 4, 1, 3⟩,
    ⟨1212683810, 3, 2, 4⟩,
    ⟨1212690722, 5, 2, 6⟩
  ]
  | 80 => #[
    ⟨1346513441, 4, 3, 3⟩,
    ⟨1347423521, 3, 0, 4⟩,
    ⟨1347430945, 5, 0, 6⟩
  ]
  | 96 => #[
    ⟨1611405841, 2, 2, 7⟩,
    ⟨1611929866, 2, 0, 7⟩
  ]
  | _ => #[]

def accept2_2_3_2 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select2_2_3_2 (m 0)) m

theorem checked2_2_3_2 : search (packedCompatible near common touching) accept2_2_3_2 0
    (rowDomains options [2, 2, 3, 2]) (fun _ => 0) = true := by decide +kernel

def select2_3_2_2 : Nat → Array MaskRoute
  | 10 => #[
    ⟨169415776, 2, 0, 0⟩,
    ⟨169435156, 2, 0, 1⟩
  ]
  | 12 => #[
    ⟨208146706, 1, 2, 6⟩,
    ⟨208146961, 1, 2, 4⟩,
    ⟨208146962, 0, 2, 4⟩
  ]
  | 17 => #[
    ⟨286919776, 2, 2, 0⟩,
    ⟨286941196, 2, 2, 1⟩
  ]
  | 20 => #[
    ⟨342886665, 0, 0, 4⟩,
    ⟨342886666, 1, 0, 4⟩,
    ⟨342886921, 1, 0, 6⟩
  ]
  | 33 => #[
    ⟨554520656, 3, 0, 2⟩,
    ⟨556417616, 4, 3, 4⟩,
    ⟨556421186, 4, 3, 6⟩,
    ⟨556421200, 5, 0, 0⟩
  ]
  | 34 => #[
    ⟨571885640, 3, 2, 2⟩,
    ⟨573653320, 4, 1, 4⟩,
    ⟨573655105, 4, 1, 6⟩,
    ⟨573655112, 5, 2, 0⟩
  ]
  | 65 => #[
    ⟨1091383344, 3, 1, 2⟩,
    ⟨1095377456, 4, 2, 4⟩,
    ⟨1095381026, 4, 2, 6⟩,
    ⟨1095381040, 5, 1, 0⟩
  ]
  | 66 => #[
    ⟨1108748328, 3, 3, 2⟩,
    ⟨1112613160, 4, 0, 4⟩,
    ⟨1112614945, 4, 0, 6⟩,
    ⟨1112614952, 5, 3, 0⟩
  ]
  | _ => #[]

def accept2_3_2_2 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select2_3_2_2 (m 0)) m

theorem checked2_3_2_2 : search (packedCompatible near common touching) accept2_3_2_2 0
    (rowDomains options [2, 3, 2, 2]) (fun _ => 0) = true := by decide +kernel

def select3_2_2_2 : Nat → Array MaskRoute
  | 13 => #[
    ⟨220287056, 3, 0, 0⟩,
    ⟨222375984, 3, 1, 0⟩
  ]
  | 22 => #[
    ⟨371345480, 3, 2, 0⟩,
    ⟨373434408, 3, 3, 0⟩
  ]
  | 25 => #[
    ⟨420090976, 2, 0, 2⟩,
    ⟨420110356, 2, 0, 3⟩
  ]
  | 26 => #[
    ⟨437324896, 2, 2, 2⟩,
    ⟨437346316, 2, 2, 3⟩
  ]
  | 42 => #[
    ⟨706822736, 4, 3, 5⟩,
    ⟨706826306, 4, 3, 7⟩,
    ⟨706826320, 5, 0, 2⟩
  ]
  | 49 => #[
    ⟨824328520, 4, 1, 5⟩,
    ⟨824330305, 4, 1, 7⟩,
    ⟨824330312, 5, 2, 2⟩
  ]
  | 74 => #[
    ⟨1245782576, 4, 2, 5⟩,
    ⟨1245786146, 4, 2, 7⟩,
    ⟨1245786160, 5, 1, 2⟩
  ]
  | 81 => #[
    ⟨1363288360, 4, 0, 5⟩,
    ⟨1363290145, 4, 0, 7⟩,
    ⟨1363290152, 5, 3, 2⟩
  ]
  | 104 => #[
    ⟨1745621266, 1, 2, 7⟩,
    ⟨1745621521, 1, 2, 5⟩,
    ⟨1745621522, 0, 2, 5⟩
  ]
  | 112 => #[
    ⟨1880361225, 0, 0, 5⟩,
    ⟨1880361226, 1, 0, 5⟩,
    ⟨1880361481, 1, 0, 7⟩
  ]
  | _ => #[]

def accept3_2_2_2 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select3_2_2_2 (m 0)) m

theorem checked3_2_2_2 : search (packedCompatible near common touching) accept3_2_2_2 0
    (rowDomains options [3, 2, 2, 2]) (fun _ => 0) = true := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.KernelS63N3

namespace Erdos151.Order67.ResidualTwelveTwentySeven.KernelS63N4

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def outside : Array Nat := #[10, 17, 96, 97, 98, 28, 28]
def near : Array Nat := #[4, 8, 9, 6]
def farPerms : Array (Array Nat) := #[#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 6, 5]]
def nearPerms : Array (Array Nat) := #[#[0, 1, 2, 3], #[1, 0, 3, 2]]
def witnessMasks : Array (List Nat) := #[[5, 112, 1, 24], [9, 112, 1, 20], [10, 20, 9, 96], [10, 22, 8, 96], [10, 96, 3, 20], [10, 96, 17, 20], [10, 104, 2, 20], [10, 112, 1, 20], [12, 49, 64, 18], [13, 48, 65, 16], [13, 49, 64, 16], [13, 112, 1, 16], [25, 96, 3, 4], [25, 96, 10, 4], [25, 104, 2, 4], [25, 112, 1, 4], [33, 66, 40, 80], [33, 74, 32, 80], [40, 81, 32, 66], [42, 81, 32, 64], [42, 96, 17, 64], [42, 112, 1, 64]]
def options : Array (List Nat) := #[[0], [1, 2, 4, 8, 16, 32, 64], [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96], [7, 11, 13, 19, 22, 25, 26, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 100, 104, 112], [27, 39, 43, 45, 51, 54, 57, 58, 71, 75, 77, 83, 86, 89, 90, 108, 116, 120], [59, 91], [], []]
def common : Nat := 1213961781029399385408287
def touching : Nat := 317243101918674787544794859146533928960

def select2_2_2_2 : Nat → Array MaskRoute
  | 10 => #[
    ⟨169085280, 2, 0, 0⟩,
    ⟨174064404, 4, 0, 0⟩,
    ⟨174067988, 5, 0, 0⟩
  ]
  | 12 => #[
    ⟨202465298, 2, 2, 1⟩
  ]
  | 17 => #[
    ⟨286003808, 2, 2, 0⟩,
    ⟨291504908, 4, 2, 0⟩,
    ⟨291506700, 5, 2, 0⟩
  ]
  | 20 => #[
    ⟨336224265, 2, 0, 1⟩
  ]
  | 33 => #[
    ⟨557983824, 16, 0, 0⟩
  ]
  | 34 => #[
    ⟨574697544, 16, 1, 1⟩
  ]
  | 65 => #[
    ⟨1092765744, 16, 1, 0⟩
  ]
  | 66 => #[
    ⟨1109479464, 16, 0, 1⟩
  ]
  | 96 => #[
    ⟨1611273219, 4, 0, 1⟩,
    ⟨1611273233, 5, 0, 1⟩,
    ⟨1611729923, 4, 2, 1⟩,
    ⟨1611729930, 5, 2, 1⟩
  ]
  | _ => #[]

def accept2_2_2_2 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select2_2_2_2 (m 0)) m

theorem checked2_2_2_2 : search (packedCompatible near common touching) accept2_2_2_2 0
    (rowDomains options [2, 2, 2, 2]) (fun _ => 0) = true := by decide +kernel

def select2_3_1_2 : Nat → Array MaskRoute
  | 5 => #[
    ⟨91226392, 0, 0, 0⟩
  ]
  | 6 => #[
    ⟨107479576, 0, 2, 0⟩
  ]
  | 9 => #[
    ⟨158335252, 1, 0, 0⟩
  ]
  | 10 => #[
    ⟨169216096, 3, 0, 0⟩,
    ⟨174588436, 6, 0, 0⟩,
    ⟨175112468, 7, 0, 0⟩
  ]
  | 12 => #[
    ⟨204554258, 8, 0, 0⟩,
    ⟨206643218, 8, 1, 0⟩
  ]
  | 17 => #[
    ⟨286068832, 3, 2, 0⟩,
    ⟨292028940, 7, 2, 0⟩,
    ⟨292552972, 6, 2, 0⟩
  ]
  | 18 => #[
    ⟨308806156, 1, 2, 0⟩
  ]
  | 20 => #[
    ⟨338313225, 8, 2, 0⟩,
    ⟨340402185, 8, 3, 0⟩
  ]
  | 33 => #[
    ⟨558506064, 17, 0, 0⟩
  ]
  | 34 => #[
    ⟨575742024, 17, 2, 0⟩
  ]
  | 40 => #[
    ⟨672532546, 9, 2, 1⟩,
    ⟨676405314, 18, 0, 0⟩
  ]
  | 48 => #[
    ⟨806162497, 9, 0, 1⟩,
    ⟨810164289, 18, 2, 0⟩
  ]
  | 65 => #[
    ⟨1093287984, 17, 1, 0⟩
  ]
  | 66 => #[
    ⟨1110523944, 17, 3, 0⟩
  ]
  | 72 => #[
    ⟨1209403426, 9, 3, 1⟩,
    ⟨1211187234, 18, 1, 0⟩
  ]
  | 80 => #[
    ⟨1343033377, 9, 1, 1⟩,
    ⟨1344946209, 18, 3, 0⟩
  ]
  | 96 => #[
    ⟨1612252163, 12, 0, 1⟩,
    ⟨1612252170, 13, 0, 1⟩,
    ⟨1612317699, 12, 2, 1⟩,
    ⟨1612317713, 13, 2, 1⟩,
    ⟨1613381649, 20, 0, 1⟩,
    ⟨1613840394, 20, 2, 1⟩,
    ⟨1615470609, 20, 1, 1⟩,
    ⟨1615929354, 20, 3, 1⟩
  ]
  | _ => #[]

def accept2_3_1_2 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select2_3_1_2 (m 0)) m

theorem checked2_3_1_2 : search (packedCompatible near common touching) accept2_3_1_2 0
    (rowDomains options [2, 3, 1, 2]) (fun _ => 0) = true := by decide +kernel

def select3_2_2_1 : Nat → Array MaskRoute
  | 13 => #[
    ⟨219242512, 3, 2, 1⟩,
    ⟨221266192, 9, 0, 0⟩,
    ⟨223355152, 9, 1, 0⟩
  ]
  | 22 => #[
    ⟨369778696, 3, 0, 1⟩,
    ⟨371737096, 9, 2, 0⟩,
    ⟨373826056, 9, 3, 0⟩
  ]
  | 25 => #[
    ⟨425722628, 12, 0, 0⟩,
    ⟨425724420, 13, 0, 0⟩
  ]
  | 26 => #[
    ⟨442499844, 12, 2, 0⟩,
    ⟨442503428, 13, 2, 0⟩
  ]
  | 42 => #[
    ⟨705956160, 8, 2, 1⟩,
    ⟨708915264, 17, 1, 1⟩,
    ⟨709894464, 18, 3, 1⟩,
    ⟨710938944, 20, 0, 0⟩
  ]
  | 49 => #[
    ⟨822874688, 8, 0, 1⟩,
    ⟨826419264, 17, 3, 1⟩,
    ⟨826810944, 18, 1, 1⟩,
    ⟨828377664, 20, 2, 0⟩
  ]
  | 74 => #[
    ⟨1242827040, 8, 3, 1⟩,
    ⟨1243697184, 17, 0, 1⟩,
    ⟨1244676384, 18, 2, 1⟩,
    ⟨1247809824, 20, 1, 0⟩
  ]
  | 81 => #[
    ⟨1359745568, 8, 1, 1⟩,
    ⟨1361201184, 17, 2, 1⟩,
    ⟨1361592864, 18, 0, 1⟩,
    ⟨1365248544, 20, 3, 0⟩
  ]
  | 104 => #[
    ⟨1745229826, 0, 2, 1⟩,
    ⟨1745490946, 6, 0, 1⟩,
    ⟨1745947650, 7, 2, 1⟩,
    ⟨1746013186, 1, 2, 1⟩
  ]
  | 112 => #[
    ⟨1879382017, 0, 0, 1⟩,
    ⟨1879643137, 1, 0, 1⟩,
    ⟨1879708673, 7, 0, 1⟩,
    ⟨1880165377, 6, 2, 1⟩
  ]
  | _ => #[]

def accept3_2_2_1 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select3_2_2_1 (m 0)) m

theorem checked3_2_2_1 : search (packedCompatible near common touching) accept3_2_2_1 0
    (rowDomains options [3, 2, 2, 1]) (fun _ => 0) = true := by decide +kernel

def select3_3_1_1 : Nat → Array MaskRoute
  | 13 => #[
    ⟨221331472, 10, 0, 0⟩,
    ⟨223420432, 10, 1, 0⟩,
    ⟨225444112, 11, 0, 0⟩
  ]
  | 22 => #[
    ⟨371867656, 10, 2, 0⟩,
    ⟨373956616, 10, 3, 0⟩,
    ⟨375915016, 11, 2, 0⟩
  ]
  | 25 => #[
    ⟨426246660, 14, 0, 0⟩,
    ⟨426770692, 15, 0, 0⟩
  ]
  | 26 => #[
    ⟨443023876, 15, 2, 0⟩,
    ⟨443547908, 14, 2, 0⟩
  ]
  | 42 => #[
    ⟨706086976, 10, 2, 1⟩,
    ⟨709959744, 19, 0, 0⟩,
    ⟨711983424, 21, 0, 0⟩
  ]
  | 49 => #[
    ⟨822939712, 10, 0, 1⟩,
    ⟨826941504, 19, 1, 1⟩,
    ⟨828899904, 21, 2, 0⟩
  ]
  | 74 => #[
    ⟨1242957856, 10, 3, 1⟩,
    ⟨1244741664, 19, 1, 0⟩,
    ⟨1248854304, 21, 1, 0⟩
  ]
  | 81 => #[
    ⟨1359810592, 10, 1, 1⟩,
    ⟨1361723424, 19, 0, 1⟩,
    ⟨1365770784, 21, 3, 0⟩
  ]
  | 104 => #[
    ⟨1746274306, 11, 2, 1⟩,
    ⟨1746469890, 14, 0, 1⟩,
    ⟨1746535426, 15, 2, 1⟩,
    ⟨1748058114, 21, 2, 1⟩,
    ⟨1750147074, 21, 3, 1⟩
  ]
  | 112 => #[
    ⟨1879904257, 11, 0, 1⟩,
    ⟨1880687617, 15, 0, 1⟩,
    ⟨1880753153, 14, 2, 1⟩,
    ⟨1881817089, 21, 0, 1⟩,
    ⟨1883906049, 21, 1, 1⟩
  ]
  | _ => #[]

def accept3_3_1_1 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select3_3_1_1 (m 0)) m

theorem checked3_3_1_1 : search (packedCompatible near common touching) accept3_3_1_1 0
    (rowDomains options [3, 3, 1, 1]) (fun _ => 0) = true := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.KernelS63N4

namespace Erdos151.Order67.ResidualTwelveTwentySeven.KernelS63N6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def outside : Array Nat := #[10, 17, 96, 97, 98, 28, 28]
def near : Array Nat := #[8, 8, 8, 7]
def farPerms : Array (Array Nat) := #[#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 6, 5]]
def nearPerms : Array (Array Nat) := #[#[0, 1, 2, 3], #[0, 2, 1, 3], #[1, 0, 2, 3], #[1, 2, 0, 3], #[2, 0, 1, 3], #[2, 1, 0, 3]]
def witnessMasks : Array (List Nat) := #[[5, 26, 112, 0], [7, 25, 96, 0], [12, 49, 82, 0], [24, 37, 70, 0], [33, 70, 88, 0], [33, 74, 84, 0]]
def options : Array (List Nat) := #[[0], [1, 2, 4, 8, 16, 32, 64], [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96], [7, 11, 13, 19, 22, 25, 26, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 100, 104, 112], [27, 39, 43, 45, 51, 54, 57, 58, 71, 75, 77, 83, 86, 89, 90, 108, 116, 120], [59, 91], [], []]
def common : Nat := 1213961781029399385408287
def touching : Nat := 317243101918674787544794859146533928960

def select2_2_2_2 : Nat → Array MaskRoute
  | _ => #[]

def accept2_2_2_2 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select2_2_2_2 (m 0)) m

theorem checked2_2_2_2 : search (packedCompatible near common touching) accept2_2_2_2 0
    (rowDomains options [2, 2, 2, 2]) (fun _ => 0) = true := by decide +kernel

def select2_2_3_1 : Nat → Array MaskRoute
  | _ => #[]

def accept2_2_3_1 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select2_2_3_1 (m 0)) m

theorem checked2_2_3_1 : search (packedCompatible near common touching) accept2_2_3_1 0
    (rowDomains options [2, 2, 3, 1]) (fun _ => 0) = true := by decide +kernel

def select2_2_4_0 : Nat → Array MaskRoute
  | _ => #[]

def accept2_2_4_0 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select2_2_4_0 (m 0)) m

theorem checked2_2_4_0 : search (packedCompatible near common touching) accept2_2_4_0 0
    (rowDomains options [2, 2, 4, 0]) (fun _ => 0) = true := by decide +kernel

def select2_3_2_1 : Nat → Array MaskRoute
  | _ => #[]

def accept2_3_2_1 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select2_3_2_1 (m 0)) m

theorem checked2_3_2_1 : search (packedCompatible near common touching) accept2_3_2_1 0
    (rowDomains options [2, 3, 2, 1]) (fun _ => 0) = true := by decide +kernel

def select2_3_3_0 : Nat → Array MaskRoute
  | 5 => #[
    ⟨85618688, 0, 0, 0⟩,
    ⟨91232768, 0, 0, 1⟩
  ]
  | 6 => #[
    ⟨102328320, 0, 2, 0⟩,
    ⟨107485440, 0, 2, 1⟩
  ]
  | 12 => #[
    ⟨204558848, 2, 0, 0⟩,
    ⟨204624128, 2, 1, 1⟩,
    ⟨206647808, 2, 1, 0⟩,
    ⟨206713088, 2, 0, 1⟩
  ]
  | 20 => #[
    ⟨338250240, 2, 3, 1⟩,
    ⟨338315520, 2, 2, 0⟩,
    ⟨340339200, 2, 2, 1⟩,
    ⟨340404480, 2, 3, 0⟩
  ]
  | 24 => #[
    ⟨405095936, 3, 0, 0⟩,
    ⟨405161216, 3, 1, 1⟩,
    ⟨407184896, 3, 1, 0⟩,
    ⟨407250176, 3, 0, 1⟩
  ]
  | 33 => #[
    ⟨558258176, 4, 0, 0⟩,
    ⟨558519296, 5, 0, 0⟩,
    ⟨559172096, 5, 0, 1⟩,
    ⟨559433216, 4, 0, 1⟩
  ]
  | 34 => #[
    ⟨574969856, 4, 2, 0⟩,
    ⟨575426816, 5, 2, 1⟩,
    ⟨575753216, 5, 2, 0⟩,
    ⟨576210176, 4, 2, 1⟩
  ]
  | 65 => #[
    ⟨1093023744, 4, 1, 0⟩,
    ⟨1093284864, 5, 1, 0⟩,
    ⟨1093937664, 5, 1, 1⟩,
    ⟨1094198784, 4, 1, 1⟩
  ]
  | 66 => #[
    ⟨1109735424, 4, 3, 0⟩,
    ⟨1110192384, 5, 3, 1⟩,
    ⟨1110518784, 5, 3, 0⟩,
    ⟨1110975744, 4, 3, 1⟩
  ]
  | 96 => #[
    ⟨1611077888, 1, 0, 3⟩,
    ⟨1611078144, 1, 2, 3⟩,
    ⟨1612252928, 1, 0, 5⟩,
    ⟨1612318464, 1, 2, 5⟩
  ]
  | _ => #[]

def accept2_3_3_0 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select2_3_3_0 (m 0)) m

theorem checked2_3_3_0 : search (packedCompatible near common touching) accept2_3_3_0 0
    (rowDomains options [2, 3, 3, 0]) (fun _ => 0) = true := by decide +kernel

def select2_4_2_0 : Nat → Array MaskRoute
  | _ => #[]

def accept2_4_2_0 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select2_4_2_0 (m 0)) m

theorem checked2_4_2_0 : search (packedCompatible near common touching) accept2_4_2_0 0
    (rowDomains options [2, 4, 2, 0]) (fun _ => 0) = true := by decide +kernel

def select3_2_2_1 : Nat → Array MaskRoute
  | _ => #[]

def accept3_2_2_1 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select3_2_2_1 (m 0)) m

theorem checked3_2_2_1 : search (packedCompatible near common touching) accept3_2_2_1 0
    (rowDomains options [3, 2, 2, 1]) (fun _ => 0) = true := by decide +kernel

def select3_2_3_0 : Nat → Array MaskRoute
  | 7 => #[
    ⟨123738368, 1, 0, 1⟩,
    ⟨123738624, 1, 2, 1⟩
  ]
  | 25 => #[
    ⟨419850240, 0, 2, 2⟩,
    ⟨425723648, 1, 0, 4⟩
  ]
  | 26 => #[
    ⟨436563968, 0, 0, 2⟩,
    ⟨442500864, 1, 2, 4⟩
  ]
  | 37 => #[
    ⟨622347776, 3, 0, 2⟩,
    ⟨625096704, 4, 3, 2⟩
  ]
  | 38 => #[
    ⟨639124736, 3, 1, 3⟩,
    ⟨641808384, 4, 1, 2⟩
  ]
  | 41 => #[
    ⟨689195520, 2, 3, 3⟩
  ]
  | 42 => #[
    ⟨705972480, 2, 2, 2⟩,
    ⟨708916224, 5, 1, 2⟩
  ]
  | 44 => #[
    ⟨742535424, 5, 3, 3⟩
  ]
  | 49 => #[
    ⟨822891008, 2, 0, 2⟩,
    ⟨826420224, 5, 3, 2⟩
  ]
  | 50 => #[
    ⟨839667968, 2, 1, 3⟩
  ]
  | 52 => #[
    ⟨876685824, 5, 1, 3⟩
  ]
  | 56 => #[
    ⟨943793664, 4, 1, 3⟩,
    ⟨943858944, 4, 3, 3⟩
  ]
  | 69 => #[
    ⟨1159210496, 3, 1, 2⟩,
    ⟨1159878656, 4, 2, 2⟩
  ]
  | 70 => #[
    ⟨1175987456, 3, 0, 3⟩,
    ⟨1176590336, 4, 0, 2⟩
  ]
  | 73 => #[
    ⟨1226058240, 2, 2, 3⟩
  ]
  | 74 => #[
    ⟨1242835200, 2, 3, 2⟩,
    ⟨1243698176, 5, 0, 2⟩
  ]
  | 76 => #[
    ⟨1277317376, 5, 2, 3⟩
  ]
  | 81 => #[
    ⟨1359753728, 2, 1, 2⟩,
    ⟨1361202176, 5, 2, 2⟩
  ]
  | 82 => #[
    ⟨1376530688, 2, 0, 3⟩
  ]
  | 84 => #[
    ⟨1411467776, 5, 0, 3⟩
  ]
  | 88 => #[
    ⟨1478575616, 4, 0, 3⟩,
    ⟨1478640896, 4, 2, 3⟩
  ]
  | 104 => #[
    ⟨1745230080, 0, 2, 3⟩
  ]
  | 112 => #[
    ⟨1879382528, 0, 0, 3⟩
  ]
  | _ => #[]

def accept3_2_3_0 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select3_2_3_0 (m 0)) m

theorem checked3_2_3_0 : search (packedCompatible near common touching) accept3_2_3_0 0
    (rowDomains options [3, 2, 3, 0]) (fun _ => 0) = true := by decide +kernel

def select3_3_2_0 : Nat → Array MaskRoute
  | 7 => #[
    ⟨119103488, 1, 0, 0⟩,
    ⟨119169024, 1, 2, 0⟩
  ]
  | 25 => #[
    ⟨419913728, 1, 0, 2⟩,
    ⟨426247680, 0, 2, 4⟩
  ]
  | 26 => #[
    ⟨436690944, 1, 2, 2⟩,
    ⟨443548928, 0, 0, 4⟩
  ]
  | 37 => #[
    ⟨624443904, 4, 3, 4⟩,
    ⟨625350656, 3, 0, 4⟩
  ]
  | 38 => #[
    ⟨641220864, 4, 1, 4⟩,
    ⟨642062336, 3, 1, 5⟩
  ]
  | 41 => #[
    ⟨692720640, 2, 3, 5⟩
  ]
  | 42 => #[
    ⟨708067584, 5, 1, 4⟩,
    ⟨709432320, 2, 2, 4⟩
  ]
  | 44 => #[
    ⟨741425664, 5, 3, 5⟩
  ]
  | 49 => #[
    ⟨824984064, 5, 3, 4⟩,
    ⟨827460608, 2, 0, 4⟩
  ]
  | 50 => #[
    ⟨844172288, 2, 1, 5⟩
  ]
  | 52 => #[
    ⟨875184384, 5, 1, 5⟩
  ]
  | 56 => #[
    ⟨941965824, 4, 3, 5⟩,
    ⟨942031104, 4, 1, 5⟩
  ]
  | 69 => #[
    ⟨1160124416, 3, 1, 4⟩,
    ⟨1163403776, 4, 2, 4⟩
  ]
  | 70 => #[
    ⟨1176836096, 3, 0, 5⟩,
    ⟨1180180736, 4, 0, 4⟩
  ]
  | 73 => #[
    ⟨1227494400, 2, 2, 5⟩
  ]
  | 74 => #[
    ⟨1244206080, 2, 3, 4⟩,
    ⟨1247027456, 5, 0, 4⟩
  ]
  | 76 => #[
    ⟨1280385536, 5, 2, 5⟩
  ]
  | 81 => #[
    ⟨1362234368, 2, 1, 4⟩,
    ⟨1363943936, 5, 2, 4⟩
  ]
  | 82 => #[
    ⟨1378946048, 2, 0, 5⟩
  ]
  | 84 => #[
    ⟨1414144256, 5, 0, 5⟩
  ]
  | 88 => #[
    ⟨1480925696, 4, 2, 5⟩,
    ⟨1480990976, 4, 0, 5⟩
  ]
  | 104 => #[
    ⟨1746470400, 0, 2, 5⟩
  ]
  | 112 => #[
    ⟨1880753408, 0, 0, 5⟩
  ]
  | _ => #[]

def accept3_3_2_0 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select3_3_2_0 (m 0)) m

theorem checked3_3_2_0 : search (packedCompatible near common touching) accept3_3_2_0 0
    (rowDomains options [3, 3, 2, 0]) (fun _ => 0) = true := by decide +kernel

def select4_2_2_0 : Nat → Array MaskRoute
  | _ => #[]

def accept4_2_2_0 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select4_2_2_0 (m 0)) m

theorem checked4_2_2_0 : search (packedCompatible near common touching) accept4_2_2_0 0
    (rowDomains options [4, 2, 2, 0]) (fun _ => 0) = true := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.KernelS63N6

namespace Erdos151.Order67.ResidualTwelveTwentySeven.KernelS70N2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def outside : Array Nat := #[16, 36, 66, 96, 97, 26, 28]
def near : Array Nat := #[0, 8, 8, 6]
def farPerms : Array (Array Nat) := #[#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 6, 5]]
def nearPerms : Array (Array Nat) := #[#[0, 1, 2, 3], #[0, 2, 1, 3]]
def witnessMasks : Array (List Nat) := #[]
def options : Array (List Nat) := #[[0], [1, 2, 4, 8, 16, 32, 64], [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96], [7, 14, 19, 21, 22, 25, 35, 38, 41, 42, 44, 49, 50, 52, 56, 69, 70, 73, 74, 76, 81, 82, 84, 88, 98, 100, 104, 112], [23, 46, 51, 54, 57, 78, 85, 86, 89, 102, 106, 108, 114, 116, 120], [110, 118], [], []]
def common : Nat := 1213961781029347845669207
def touching : Nat := 336277334564429234432037219711389270016

def select3_2_2_1 : Nat → Array MaskRoute
  | _ => #[]

def accept3_2_2_1 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select3_2_2_1 (m 0)) m

theorem checked3_2_2_1 : search (packedCompatible near common touching) accept3_2_2_1 0
    (rowDomains options [3, 2, 2, 1]) (fun _ => 0) = true := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.KernelS70N2

namespace Erdos151.Order67.ResidualTwelveTwentySeven.KernelS70N3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def outside : Array Nat := #[16, 36, 66, 96, 97, 26, 28]
def near : Array Nat := #[2, 1, 8, 4]
def farPerms : Array (Array Nat) := #[#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 6, 5]]
def nearPerms : Array (Array Nat) := #[#[0, 1, 2, 3], #[0, 1, 3, 2], #[1, 0, 2, 3], #[1, 0, 3, 2], #[2, 3, 0, 1], #[2, 3, 1, 0], #[3, 2, 0, 1], #[3, 2, 1, 0]]
def witnessMasks : Array (List Nat) := #[[10, 34, 80, 80], [10, 36, 80, 80], [33, 48, 66, 68], [33, 48, 68, 68], [34, 34, 80, 80], [34, 36, 80, 80]]
def options : Array (List Nat) := #[[0], [1, 2, 4, 8, 16, 32, 64], [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96], [7, 14, 19, 21, 22, 25, 35, 38, 41, 42, 44, 49, 50, 52, 56, 69, 70, 73, 74, 76, 81, 82, 84, 88, 98, 100, 104, 112], [23, 46, 51, 54, 57, 78, 85, 86, 89, 102, 106, 108, 114, 116, 120], [110, 118], [], []]
def common : Nat := 1213961781029347845669207
def touching : Nat := 336277334564429234432037219711389270016

def select2_2_2_2 : Nat → Array MaskRoute
  | 10 => #[
    ⟨170020944, 0, 0, 0⟩,
    ⟨170152016, 1, 0, 0⟩
  ]
  | 12 => #[
    ⟨205664304, 1, 1, 0⟩,
    ⟨205795376, 0, 1, 0⟩
  ]
  | 33 => #[
    ⟨556810820, 2, 0, 0⟩,
    ⟨556811330, 2, 0, 1⟩,
    ⟨556811332, 3, 0, 0⟩
  ]
  | 34 => #[
    ⟨571101264, 0, 0, 2⟩,
    ⟨572670288, 3, 1, 4⟩,
    ⟨572674113, 3, 1, 6⟩,
    ⟨572674128, 4, 0, 0⟩,
    ⟨572801360, 2, 1, 5⟩,
    ⟨572805185, 2, 1, 7⟩,
    ⟨572805200, 5, 0, 0⟩
  ]
  | 36 => #[
    ⟨604655696, 1, 0, 2⟩,
    ⟨606224720, 2, 1, 4⟩,
    ⟨606228545, 2, 1, 6⟩,
    ⟨606228560, 5, 0, 2⟩
  ]
  | 48 => #[
    ⟨807486020, 2, 0, 2⟩,
    ⟨807486530, 2, 0, 3⟩,
    ⟨807486532, 3, 0, 2⟩,
    ⟨808455234, 1, 1, 4⟩,
    ⟨808455236, 0, 1, 4⟩,
    ⟨808469004, 1, 1, 6⟩,
    ⟨808469060, 5, 1, 6⟩,
    ⟨808469516, 0, 1, 6⟩,
    ⟨808469570, 5, 1, 4⟩,
    ⟨808469572, 4, 1, 4⟩
  ]
  | 65 => #[
    ⟨1095770658, 3, 1, 0⟩,
    ⟨1095770660, 2, 1, 1⟩,
    ⟨1095771170, 2, 1, 0⟩
  ]
  | 66 => #[
    ⟨1108095024, 1, 1, 2⟩,
    ⟨1111761200, 2, 0, 4⟩,
    ⟨1111765025, 2, 0, 6⟩,
    ⟨1111765040, 5, 1, 2⟩
  ]
  | 68 => #[
    ⟨1141649456, 0, 1, 2⟩,
    ⟨1145184560, 2, 0, 5⟩,
    ⟨1145188385, 2, 0, 7⟩,
    ⟨1145188400, 5, 1, 0⟩,
    ⟨1145315632, 3, 0, 4⟩,
    ⟨1145319457, 3, 0, 6⟩,
    ⟨1145319472, 4, 1, 0⟩
  ]
  | 80 => #[
    ⟨1346445858, 3, 1, 2⟩,
    ⟨1346445860, 2, 1, 3⟩,
    ⟨1346446370, 2, 1, 2⟩,
    ⟨1347422754, 0, 0, 4⟩,
    ⟨1347422756, 1, 0, 4⟩,
    ⟨1347428874, 0, 0, 6⟩,
    ⟨1347428898, 4, 0, 4⟩,
    ⟨1347428900, 5, 0, 4⟩,
    ⟨1347429386, 1, 0, 6⟩,
    ⟨1347429410, 5, 0, 6⟩
  ]
  | _ => #[]

def accept2_2_2_2 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select2_2_2_2 (m 0)) m

theorem checked2_2_2_2 : search (packedCompatible near common touching) accept2_2_2_2 0
    (rowDomains options [2, 2, 2, 2]) (fun _ => 0) = true := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.KernelS70N3

namespace Erdos151.Order67.ResidualTwelveTwentySeven.KernelS70N6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def outside : Array Nat := #[16, 36, 66, 96, 97, 26, 28]
def near : Array Nat := #[8, 8, 8, 7]
def farPerms : Array (Array Nat) := #[#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 6, 5]]
def nearPerms : Array (Array Nat) := #[#[0, 1, 2, 3], #[0, 2, 1, 3], #[1, 0, 2, 3], #[1, 2, 0, 3], #[2, 0, 1, 3], #[2, 1, 0, 3]]
def witnessMasks : Array (List Nat) := #[]
def options : Array (List Nat) := #[[0], [1, 2, 4, 8, 16, 32, 64], [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96], [7, 14, 19, 21, 22, 25, 35, 38, 41, 42, 44, 49, 50, 52, 56, 69, 70, 73, 74, 76, 81, 82, 84, 88, 98, 100, 104, 112], [23, 46, 51, 54, 57, 78, 85, 86, 89, 102, 106, 108, 114, 116, 120], [110, 118], [], []]
def common : Nat := 1213961781029347845669207
def touching : Nat := 336277334564429234432037219711389270016

def select2_2_2_1 : Nat → Array MaskRoute
  | _ => #[]

def accept2_2_2_1 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select2_2_2_1 (m 0)) m

theorem checked2_2_2_1 : search (packedCompatible near common touching) accept2_2_2_1 0
    (rowDomains options [2, 2, 2, 1]) (fun _ => 0) = true := by decide +kernel

def select2_2_3_0 : Nat → Array MaskRoute
  | _ => #[]

def accept2_2_3_0 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select2_2_3_0 (m 0)) m

theorem checked2_2_3_0 : search (packedCompatible near common touching) accept2_2_3_0 0
    (rowDomains options [2, 2, 3, 0]) (fun _ => 0) = true := by decide +kernel

def select2_3_2_0 : Nat → Array MaskRoute
  | _ => #[]

def accept2_3_2_0 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select2_3_2_0 (m 0)) m

theorem checked2_3_2_0 : search (packedCompatible near common touching) accept2_3_2_0 0
    (rowDomains options [2, 3, 2, 0]) (fun _ => 0) = true := by decide +kernel

def select3_2_2_0 : Nat → Array MaskRoute
  | _ => #[]

def accept3_2_2_0 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select3_2_2_0 (m 0)) m

theorem checked3_2_2_0 : search (packedCompatible near common touching) accept3_2_2_0 0
    (rowDomains options [3, 2, 2, 0]) (fun _ => 0) = true := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.KernelS70N6
