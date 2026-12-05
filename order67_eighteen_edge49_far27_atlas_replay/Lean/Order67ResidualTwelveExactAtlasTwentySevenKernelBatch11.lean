import Order67ResidualTwelveExactAtlasTwentySevenKernelSearch

/-! Exhaustive Boolean cut checks for the 27-edge atlas. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven.KernelS88N3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def outside : Array Nat := #[34, 65, 40, 68, 96, 21, 26]
def near : Array Nat := #[2, 1, 8, 4]
def farPerms : Array (Array Nat) := #[#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 3, 2, 4, 6, 5], #[2, 3, 0, 1, 4, 5, 6], #[3, 2, 1, 0, 4, 6, 5]]
def nearPerms : Array (Array Nat) := #[#[0, 1, 2, 3], #[0, 1, 3, 2], #[1, 0, 2, 3], #[1, 0, 3, 2], #[2, 3, 0, 1], #[2, 3, 1, 0], #[3, 2, 0, 1], #[3, 2, 1, 0]]
def witnessMasks : Array (List Nat) := #[[33, 33, 68, 72], [33, 33, 72, 72], [33, 34, 68, 72]]
def options : Array (List Nat) := #[[0], [1, 2, 4, 8, 16, 32, 64], [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96], [7, 11, 13, 14, 19, 28, 35, 37, 38, 41, 44, 49, 50, 52, 56, 67, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112], [15, 39, 45, 51, 60, 75, 78, 83, 92, 99, 102, 105, 108, 113, 114, 116, 120], [115, 124], [], []]
def common : Nat := 1213740420099423948837151
def touching : Nat := 317524182503426881149922732773920997376

def select2_2_2_2 : Nat → Array MaskRoute
  | 33 => #[
    ⟨555828296, 0, 0, 0⟩,
    ⟨555829316, 0, 0, 1⟩,
    ⟨555829320, 1, 0, 0⟩,
    ⟨555893832, 2, 0, 0⟩,
    ⟨555894852, 2, 0, 1⟩,
    ⟨555894856, 0, 3, 5⟩
  ]
  | 34 => #[
    ⟨572605512, 2, 0, 2⟩,
    ⟨572606532, 2, 0, 3⟩,
    ⟨572606536, 0, 3, 4⟩
  ]
  | 36 => #[
    ⟨606355778, 0, 2, 0⟩,
    ⟨606356033, 0, 2, 1⟩,
    ⟨606356034, 1, 1, 4⟩,
    ⟨606617922, 2, 1, 7⟩,
    ⟨606618177, 2, 1, 5⟩,
    ⟨606618178, 0, 1, 5⟩
  ]
  | 40 => #[
    ⟨673464642, 2, 1, 6⟩,
    ⟨673464897, 2, 1, 4⟩,
    ⟨673464898, 0, 1, 4⟩
  ]
  | 65 => #[
    ⟨1094853668, 0, 2, 4⟩,
    ⟨1094853672, 2, 1, 3⟩,
    ⟨1094854692, 2, 1, 2⟩
  ]
  | 66 => #[
    ⟨1111565348, 0, 2, 5⟩,
    ⟨1111565352, 2, 1, 1⟩,
    ⟨1111566372, 2, 1, 0⟩,
    ⟨1111630884, 1, 1, 0⟩,
    ⟨1111630888, 0, 1, 1⟩,
    ⟨1111631908, 0, 1, 0⟩
  ]
  | 68 => #[
    ⟨1145577761, 0, 0, 4⟩,
    ⟨1145577762, 2, 0, 4⟩,
    ⟨1145578017, 2, 0, 6⟩
  ]
  | 72 => #[
    ⟨1212424481, 0, 0, 5⟩,
    ⟨1212424482, 2, 0, 5⟩,
    ⟨1212424737, 2, 0, 7⟩,
    ⟨1212686625, 1, 0, 4⟩,
    ⟨1212686626, 0, 3, 1⟩,
    ⟨1212686881, 0, 3, 0⟩
  ]
  | _ => #[]

def accept2_2_2_2 (m : Nat → Nat) : Bool :=
  leaf 7 4 outside near farPerms nearPerms witnessMasks (select2_2_2_2 (m 0)) m

theorem checked2_2_2_2 : search (packedCompatible near common touching) accept2_2_2_2 0
    (rowDomains options [2, 2, 2, 2]) (fun _ => 0) = true := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.KernelS88N3

namespace Erdos151.Order67.ResidualTwelveTwentySeven.KernelS88N6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def outside : Array Nat := #[34, 65, 40, 68, 96, 21, 26]
def near : Array Nat := #[8, 8, 8, 7]
def farPerms : Array (Array Nat) := #[#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 3, 2, 4, 6, 5], #[2, 3, 0, 1, 4, 5, 6], #[3, 2, 1, 0, 4, 6, 5]]
def nearPerms : Array (Array Nat) := #[#[0, 1, 2, 3], #[0, 2, 1, 3], #[1, 0, 2, 3], #[1, 2, 0, 3], #[2, 0, 1, 3], #[2, 1, 0, 3]]
def witnessMasks : Array (List Nat) := #[]
def options : Array (List Nat) := #[[0], [1, 2, 4, 8, 16, 32, 64], [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96], [7, 11, 13, 14, 19, 28, 35, 37, 38, 41, 44, 49, 50, 52, 56, 67, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112], [15, 39, 45, 51, 60, 75, 78, 83, 92, 99, 102, 105, 108, 113, 114, 116, 120], [115, 124], [], []]
def common : Nat := 1213740420099423948837151
def touching : Nat := 317524182503426881149922732773920997376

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

end Erdos151.Order67.ResidualTwelveTwentySeven.KernelS88N6
