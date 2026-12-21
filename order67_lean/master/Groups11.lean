import order67_lean.master.ConflictCross37
import order67_lean.master.ConflictSplit37
import order67_lean.master.ZeroPairs37

/-! Assemble the lower bound for eleven neighbours, counting ordered
conflicts between zeros and single-contact outsiders. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices
open scoped Classical
variable {G : Host} {x : V}

theorem group11 (f : Facts G) (pure : degree G x = Reduction.bareDegree G x)
    (d : Reduction.bareDegree G x = 11) {k m : Nat}
    (ks : k ≤ (count (singles G x) - j G x - highBare G x) +
      (j G x - (Reduction.bareDegree G x - highBare G x)))
    (ms : m ≤ (count (singles G x) - j G x - 2*highBare G x) +
      (j G x - 2*(Reduction.bareDegree G x - highBare G x))) :
    (((noContact G x - 3)*k : Nat):Int) ≤ pairs G x (Pure.zeros G x) (singles G x) ∧
    2 * ((m*((k+1)/2-1) : Nat):Int) ≤ pairs G x (singles G x) (singles G x) := by
  have l : k ≤ surplus G x 1 := by simpa [surplus] using ks
  exact ⟨zero_column f pure d l,across f.cap pure d l ms⟩

theorem cnf11 (f : Facts G) (pure : degree G x = Reduction.bareDegree G x)
    (d : Reduction.bareDegree G x = 11) (zero : ∀ u, Pure.zeros G x u → low G x u)
    {k m : Nat}
    (ks : k ≤ (count (singles G x) - j G x - highBare G x) +
      (j G x - (Reduction.bareDegree G x - highBare G x)))
    (ms : m ≤ (count (singles G x) - j G x - 2*highBare G x) +
      (j G x - 2*(Reduction.bareDegree G x - highBare G x))) :
    2 * (((noContact G x - 3)*k : Nat):Int) + 2 * ((m*((k+1)/2-1) : Nat):Int) +
      (noContact G x:Int) * ((noContact G x:Int)-1) - 2*((noContact G x:Int)*noContact G x / 3) ≤
      pairs G x (low G x) (low G x) := by
  have a := low_split pure zero
  have b := zeroPairs f.free f.cap d
  obtain ⟨c,e⟩ := group11 f pure d ks ms
  omega

end Erdos151.Order67.Master.Conflict37
