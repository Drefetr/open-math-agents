import Order67ThirteenHighTenRootedCutFamilyLuna

/-! Kernel-computable sizes of the reduced root-centered domain. For each
core atlas row, a selected high neighbor contributes one independent subset
of the core; h such rows are a sorted multiset. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph

def rootedAtlasMaskIndependentB (n : ℕ) (rows : Array ℕ) (mask : ℕ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    if mask.testBit i.val && mask.testBit j.val && decide (i ≠ j) then
      !(decide (i ≠ j ∧ ((rows[i.val]?.getD 0).testBit j.val = true ∨
        (rows[j.val]?.getD 0).testBit i.val = true)))
    else true

def rootedAtlasIndependentMaskCount (n : ℕ) (rows : Array ℕ) : ℕ :=
  (Finset.range (2^n)).filter
    (fun mask => rootedAtlasMaskIndependentB n rows mask = true) |>.card

def rootedAtlasBucketCount (n : ℕ) (rows : Array (Array ℕ)) : ℕ :=
  let h := 12 - n
  rows.toList.foldl (fun total row =>
    let k := rootedAtlasIndependentMaskCount n row
    total + Nat.choose (k + h - 1) h) 0

def rootedAtlasBucket2 : ℕ := rootedAtlasBucketCount 2 atlasLevel2Rows
def rootedAtlasBucket3 : ℕ := rootedAtlasBucketCount 3 atlasLevel3Rows
def rootedAtlasBucket4 : ℕ := rootedAtlasBucketCount 4 atlasLevel4Rows
def rootedAtlasBucket5 : ℕ := rootedAtlasBucketCount 5 atlasLevel5Rows
def rootedAtlasBucket6 : ℕ := rootedAtlasBucketCount 6 atlasLevel6Rows
def rootedAtlasBucket7 : ℕ := rootedAtlasBucketCount 7 atlasLevel7Rows

#eval rootedAtlasBucket2
#eval rootedAtlasBucket3
#eval rootedAtlasBucket4
#eval rootedAtlasBucket5
#eval rootedAtlasBucket6
#eval rootedAtlasBucket7
#eval rootedAtlasBucket2 + rootedAtlasBucket3 + rootedAtlasBucket4 +
  rootedAtlasBucket5 + rootedAtlasBucket6 + rootedAtlasBucket7

theorem rooted_atlas_reduced_domain_size :
    rootedAtlasBucket2 + rootedAtlasBucket3 + rootedAtlasBucket4 +
      rootedAtlasBucket5 + rootedAtlasBucket6 + rootedAtlasBucket7 = 807069554 := by
  decide +kernel

#print axioms rooted_atlas_reduced_domain_size

end Erdos151.Order67.RankTenJoint
