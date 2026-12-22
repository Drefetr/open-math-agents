import order67_lean.master.EightCost22
import order67_lean.master.Flow22
import order67_lean.master.Floor29Small
import order67_lean.master.Chart31

/-! The order-31 excess-22 price. All charges are signed on the same
witness. A nine that needs the exceptional credit has a neighbour above
ten. Each large endpoint pays for at most its heavy neighbours. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank Lower33
open scoped Classical
open private PathRank.transport from order67_lean.pathrank.SeedSlack
open private PriceSmall.labels from order67_lean.master.Floor29Small
variable {G Q : Host} {x : V} {g : Group} {m t : Nat}

namespace Price22

private theorem eight_transfer (lo : MinEight Q) (d : degree Q x = 8) (c : Chart Q x g m)
    (mask : ∀ i : Fin g.rows.length, t.testBit i.val = true ↔ 10 ≤ degree Q (c.f i)) :
    ((List.finRange g.rows.length).map (part8 g m t)).sum = net Q x := by
  unfold net
  rw [← PathRank.transport c]
  congr 2
  funext i
  simp only [Function.comp_def,part8,c.codegree,c.commonHeavy lo,jointMask c mask,at_eight d]
  have h := lo _ ⟨_,Q.symm (c.adj i)⟩
  by_cases e : m.testBit i.val = true
  · have heavy := (c.heavy i).mp e
    have ne : degree Q (c.f i) ≠ 8 := by omega
    by_cases b : t.testBit i.val = true
    · have above := (mask i).mp b
      have big : degree Q (c.f i) ≠ 9 := by omega
      simp [ne,big,e,b,baseFee]
    have nine : degree Q (c.f i) = 9 := by have := mt (mask i).mpr b; omega
    simp [nine,e,b,nineFee]
  have light : degree Q (c.f i) = 8 := by have := mt (c.heavy i).mpr e; omega
  simp [light,e]

private theorem local_bound (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 31) (e : exc Q = 22) (nine : NineBound Q)
    (x : V) : keep (support Q x) 300 ≤ 420 * weight Q x + net Q x := by
  have k := f.free.mono (w.1.trans (marked_sub G))
  by_cases s : support Q x
  · simp only [weight,keep,if_pos s,Int.mul_one]
    by_cases large : 10 ≤ degree Q x
    · exact at_large k w.2 large
    have lo := minimum f.free w
    have cov := ((a.paths.words _ k w.2).admission path_census k w.2).cover k w.2.1
    obtain ⟨g,hg,m,hm,c,forces⟩ := cov x s (by omega)
    have accepted := accept31_22 a f w n e
    have acc := accepted x s (by omega) g hg m hm c forces
    obtain ⟨t,small,ts,mask⟩ := chooseMask c
    by_cases dx : degree Q x = 8
    · have sz := c.size.trans dx
      rw [sz] at small
      have bound := eight_cost g m t hg hm acc sz ts small
      rw [eight_transfer lo dx c mask] at bound
      omega
    have dx : degree Q x = 9 := by have := lo x s; omega
    have valid := PriceSmall.labels lo cov accepted c dx
    exact nine_transfer lo dx c mask (nine dx hg hm c acc valid ts mask)
  have off : ∀ j, ¬ Q.adj x j := fun _ h => s ⟨_,h⟩
  simp [keep,s,weight,isolated s,net,neighbours,off]

end Price22

theorem exclude22at31 (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 31) (e : exc Q = 22)
    (nine : Price22.NineBound Q) : False := by
  have bound := total_le (Price22.local_bound a f w n e nine)
  rw [total_keep,total_add,total_mul,sum_weight,Price22.cancel] at bound
  change (order Q : Int) * 300 ≤ 420 * exc Q + 0 at bound
  omega

end Erdos151.Order67.Master
