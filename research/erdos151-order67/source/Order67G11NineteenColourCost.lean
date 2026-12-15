import Order67G11TriangleValues

/-! Degree deficiency in the two triangle-free comparison graphs. -/
namespace Erdos151.Order67.G11

def deficiency (floors : List Nat) (x : Nat) : Int :=
  67*(x : Int) - 2*((x : Int)*x) - 2*Int.ofNat ((floors[66-x]?).getD 0)

def doubleDeficiency (floors : List Nat) (d b x : Nat) : Int :=
  deficiency floors x + deficiency floors (d+b-x)

end Erdos151.Order67.G11
