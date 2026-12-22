import Order67G11TriangleSevenData

/-! The improved predecessor bounds from the tight 48-vertex children. -/
namespace Erdos151.Order67.G11.TriangleTwelve

def twelve12 := ((TriangleSeven.sevenRow 12).set 57 240).set 58 252
def twelve13 := (TriangleSeven.sevenRow 13).set 67 326

def twelveRow : Nat → List Nat
  | 12 => twelve12
  | 13 => twelve13
  | s => TriangleSeven.sevenRow s

end Erdos151.Order67.G11.TriangleTwelve
