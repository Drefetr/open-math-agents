import LayerObstruction177
import LayerSize
import Delayed177

/-! Compare the exact ledger with the three earlier assignments, and
    test layer sizes independently of the price lists. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Layers

def atEleven (L : Profile) (U : Entries) :=
  let rhs := fun t => layerBase true t L U + layerOver t L
  (rhs .crossing, rhs (.contacts 11), rhs (.combined 11))

private theorem necessary11 {b : Branch} {L : Profile} {U : Entries} {D : ℤ} {sharp : Bool}
    (h : jointLayers b 177 D L U sharp) :
    let (x,y,z) := atEleven L U
    D*(10*(b.broad:ℤ)) ≤ x ∧ D*(-22*(b.broad:ℤ)) ≤ y ∧ D*(-12*(b.broad:ℤ)) ≤ z := by
  have a := h.2 true .crossing
  have c := h.2 true (.contacts 11)
  have j := h.2 true (.combined 11)
  norm_num [layerBalance,target,coeff,Branch.count,atEleven] at a c j ⊢
  omega

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem oldBalances177 :
    atEleven Split177Hosts Split177Entries = (582,-1062,-698) ∧
    atEleven SplitWide177Hosts SplitWide177Entries = (940,-1702,-1126) ∧
    atEleven SplitFive177Hosts SplitFive177Entries = (722,-1282,-866) := by
  decide +kernel

theorem oldRejected177 (b : Branch) (sharp : Bool) :
    ¬ jointLayers b 177 20 Split177Hosts Split177Entries sharp ∧
    ¬ jointLayers b 177 32 SplitWide177Hosts SplitWide177Entries sharp ∧
    ¬ jointLayers b 177 24 SplitFive177Hosts SplitFive177Entries sharp := by
  obtain ⟨a,c,f⟩ := oldBalances177
  refine ⟨?_,?_,?_⟩ <;> intro h <;> have need := necessary11 h
  · rw [a] at need
    omega
  · rw [c] at need
    omega
  · rw [f] at need
    omega

/-- Exact contact interval at M = 11 on the denominator-64 assignment. -/
theorem delayRequired177 (l : ℕ) (d : ℤ) :
    let (f,b,s,z,o,p) := delayedTotals Delay177Hosts Delay177Entries
    (0 ≤ d ∧ d ≤ s ∧ 10*(l:ℤ)*64 + 2*d ≤ 2*(b+s+p) + z ∧
      2*f ≤ 22*(l:ℤ)*64 + 2*o + 2*d + z) ↔ l = 2 ∧ 18 ≤ d ∧ d ≤ 20 := by
  obtain ⟨x,y,_⟩ := delayData177
  simp only [delayedTotals,x,y]
  omega

def sizesOK (b : Branch) (D : ℤ) (L : Profile) (U : Entries) : Prop :=
  sizes b D (splitTotals L U).1 (stageTotals true L U).1

/-- At (3,4) an extra layer needs at least twelve numerator units.
    At (3,3) and (2,2) the smaller profiles survive the size test. -/
theorem sizeTests177 :
    sizesOK ⟨3,3⟩ 10 Layers177Hosts Layers177Entries ∧
    ¬ sizesOK ⟨3,4⟩ 12 Nested177Hosts Nested177Entries ∧
    sizesOK ⟨2,2⟩ 64 Delay177Hosts Delay177Entries := by
  unfold sizesOK sizes
  decide +kernel

theorem sizeBands177 (b : Branch) (h : b.light ≤ b.broad) :
    (sizesOK b 1562167773202896035118096 BandZero177Hosts BandZero177Entries ∨
     sizesOK b 3264707181610471095600 BandOne177Hosts BandOne177Entries ∨
     sizesOK b 39192886818410125060848 BandTwo177Hosts BandTwo177Entries) →
    0 < b.light ∧ b.light = b.broad := by
  obtain ⟨a,c,_⟩ := bandZeroData177
  obtain ⟨d,e,_⟩ := bandOneData177
  obtain ⟨f,g,_⟩ := bandTwoData177
  simp only [sizesOK,sizes,a,c,d,e,f,g]
  omega

#print axioms oldBalances177
#print axioms oldRejected177
#print axioms delayRequired177
#print axioms sizeTests177
#print axioms sizeBands177
end Erdos151.Cap21.Limit.LiveCell
