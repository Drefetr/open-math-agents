import order67_lean.master.PathTable

namespace Erdos151.Order67.Master.Heads

def request (inside : Bool) (p : Nat) : Bool :=
  if inside then picked p 0 2 == picked p 1 2 else head p 0 == 0 && head p 1 == 1

def dualCheck (d : Nat) (inside : Bool) (ps : List Nat) : Bool :=
  big == (if inside then big ^^^ entry d 1 2 else 0) ||| four d |||
    union ps (fun p => if request inside p then big ^^^ (mono d p ||| clash d p) else 0)

end Erdos151.Order67.Master.Heads
