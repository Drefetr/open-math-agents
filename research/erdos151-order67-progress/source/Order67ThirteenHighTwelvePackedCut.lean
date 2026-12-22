import Order67ThirteenHighTwelveWordCutEncoding
import Order67ThirteenHighTwelveCutWordData
import Order67ThirteenHighTwelveWordIntervals

/-! A five-bit slot records the neighbours of a row in an omitted core of at most five vertices. -/
namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

def packedMask (packed j : ℕ) : ℕ := (packed >>> (5*j)) % 32

def unpackMasks (n packed : ℕ) : Array ℕ := Array.ofFn (fun j : Fin n => packedMask packed j)

def packedCutRows (r core inside : ℕ) : Array ℕ :=
  cutWords r (unpackMasks r core) (unpackMasks (13-r) inside)

def packedSteps : ℕ → ℕ → List (Fin 13)
  | 0, _ => []
  | fuel+1, s =>
    if s % 16 = 0 then [] else Fin.ofNat 13 ((s%16)-1) :: packedSteps fuel (s/16)

def packedCutCheck (r core inside picks : ℕ) : Bool :=
  let a := packedCutRows r core inside
  !cutAccept a (capsAfter fastRootWindow a (packedSteps 4 picks) (capArray r a)) (8191 ^^^ (2^r-1))

end Erdos151.Order67.RankTwelveSupport
