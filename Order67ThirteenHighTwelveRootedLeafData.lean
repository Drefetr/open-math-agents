import Order67ThirteenHighTwelveNineConeBlocks
import Order67ThirteenHighTwelveSuppliedDegreeBank

/-! A permutation certificate for one grade leaf in the three-mark rooted nine-core census. -/
namespace Erdos151.Order67.RankTwelveProfile
open RankTwelveWord RankTwelveSupport

structure RootedLeaf where
  core : Nat
  pivot : Nat
  cap : Array Nat
  index : Fin 134
  permutation : Array Nat

def RootedLeaf.target (r : RootedLeaf) : Profile := suppliedProfiles[r.index.val]?.getD default
def RootedLeaf.word (r : RootedLeaf) : Array Nat := nineDirectRows (nineExpectedRows r.core) r.pivot
def RootedLeaf.label (r : RootedLeaf) (i : Fin 13) : Fin 13 :=
  ⟨row r.permutation i % 13,Nat.mod_lt _ (by decide)⟩

def ValidRootedLeaf (r : RootedLeaf) : Prop :=
  r.core < 1897 ∧ r.pivot < 512 ∧ r.target.marks=3 ∧
  (∀ i j : Fin 13, r.label i=r.label j → i=j) ∧
  (∀ i : Fin 13, ∃ j : Fin 13, r.label j=i) ∧
  (∀ i j : Fin 13, (row r.target.rows i).testBit j=(row r.word (r.label i)).testBit (r.label j)) ∧
  (∀ i : Fin 13, row r.cap (r.label i)≤r.target.b i ∧
    (8≤r.target.b i → r.target.b i=row r.cap (r.label i)))

set_option synthInstance.maxSize 2048 in
instance (r : RootedLeaf) : Decidable (ValidRootedLeaf r) := by unfold ValidRootedLeaf; infer_instance

end Erdos151.Order67.RankTwelveProfile
