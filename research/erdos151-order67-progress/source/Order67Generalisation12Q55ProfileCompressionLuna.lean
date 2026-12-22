import Order67Generalisation12Q55DistributionAuditLuna

/-! Connect every raw distribution certificate to the compact profile records consumed by the
two-row q=55 replay. -/

namespace Erdos151.Order67.Generalisation12.Luna

private def q55CompBit (x i : Nat) : Bool := (x / 2 ^ i) % 2 == 1

private def q55CompMaskSize (h mask : Nat) : Nat :=
  (List.range h).foldl (fun n i => if q55CompBit mask i then n + 1 else n) 0

private def q55CompWeightAtSize (r : Q55RawDistribution) (k : Nat) : Nat :=
  r.samples.foldl (fun n sample =>
    if q55CompMaskSize r.h sample.1 == k then n + sample.2 else n) 0

private def q55CompTrimZeroTail (xs : List Nat) : List Nat :=
  (xs.reverse.dropWhile (fun n => n == 0)).reverse

private def q55CompOutsideEdges (r : Q55RawDistribution) (mask : Nat) : Nat :=
  ((List.range r.h).foldl (fun total i =>
    if q55CompBit mask i then total else
      total + (List.range r.h).foldl (fun rowTotal j =>
        if !q55CompBit mask j && q55CompBit (r.adj.getD i 0) j
        then rowTotal + 1 else rowTotal) 0) 0) / 2

private def q55CompCost (r : Q55RawDistribution) : Nat :=
  r.samples.foldl (fun total sample =>
    total + sample.2 * q55CompOutsideEdges r sample.1) 0

private def q55Compress (r : Q55RawDistribution) : Q55LinkProfile :=
  { h := r.h
    den := r.den
    cost := q55CompCost r
    weights := q55CompTrimZeroTail
      ((List.range (r.h + 1)).map (q55CompWeightAtSize r)) }

def q55RawCompressedProfiles : List Q55LinkProfile :=
  q55RawDistributions.map q55Compress

private def q55MatchesCertified (p : Q55LinkProfile) : Bool :=
  (q55CertifiedProfiles.filter (fun q => q.h == p.h)).any (fun q => decide (q = p))

private def q55HasRawWitness (p : Q55LinkProfile) : Bool :=
  (q55RawCompressedProfiles.filter (fun q => q.h == p.h)).any (fun q => decide (q = p))

theorem q55_raw_profiles_are_in_the_468_table :
    q55RawCompressedProfiles.all q55MatchesCertified = true := by decide +kernel

theorem q55_each_of_the_468_profiles_has_a_raw_link :
    q55CertifiedProfiles.all q55HasRawWitness = true := by decide +kernel

#print axioms q55_raw_profiles_are_in_the_468_table
#print axioms q55_each_of_the_468_profiles_has_a_raw_link

end Erdos151.Order67.Generalisation12.Luna
