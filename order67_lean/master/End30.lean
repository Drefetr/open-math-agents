import order67_lean.master.EightCost30
import order67_lean.master.Flow30
import order67_lean.master.Floor29Small
import order67_lean.master.Chart30

/-! The order-30 excess-22 price. All charges are signed on the same
witness. A nine that needs the exceptional credit has a neighbour above
ten. Each large endpoint pays for at most its heavy neighbours. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank Lower33
open scoped Classical
open private PathRank.transport from order67_lean.pathrank.SeedSlack
open private PriceSmall.labels from order67_lean.master.Floor29Small
variable {G Q : Host} {x : V} {g : Group} {m t : Nat}

namespace Price30
open Price22 (chooseMask jointMask)

private theorem eight_transfer (big : Bool) (lo : MinEight Q) (d : degree Q x = 8) (c : Chart Q x g m)
    (mask : ∀ i : Fin g.rows.length, t.testBit i.val = true ↔ 10 ≤ degree Q (c.f i)) :
    ((List.finRange g.rows.length).map (part8 big g m t)).sum = net big Q x := by
  unfold net
  rw [← PathRank.transport c]
  congr 2
  funext i
  simp only [Function.comp_def,part8,c.codegree,c.commonHeavy lo,jointMask c mask,at_eight big d]
  have h := lo _ ⟨_,Q.symm (c.adj i)⟩
  by_cases e : m.testBit i.val = true
  · have heavy := (c.heavy i).mp e
    have ne : degree Q (c.f i) ≠ 8 := by omega
    by_cases b : t.testBit i.val = true
    · have above := (mask i).mp b
      have above9 : degree Q (c.f i) ≠ 9 := by omega
      simp [ne,above9,e,b,baseFee]
    have nine : degree Q (c.f i) = 9 := by have := mt (mask i).mpr b; omega
    simp [nine,e,b,nineFee]
  have light : degree Q (c.f i) = 8 := by have := mt (c.heavy i).mpr e; omega
  simp [light,e]

private theorem local_bound (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 30) (e : exc Q = 22) (big : Bool)
    (nine : NineBound big Q) (cap : big = false → ∀ v, degree Q v ≤ 10)
    (x : V) : keep (support Q x) (if big then 72 else 86) +
        keep (11 ≤ degree Q x) (if big then 41 else 0) ≤
      (if big then 100 else 117) * weight Q x + net big Q x := by
  have k := f.free.mono (w.1.trans (marked_sub G))
  by_cases s : support Q x
  · simp only [weight,keep,if_pos s,Int.mul_one]
    by_cases large : 10 ≤ degree Q x
    · have h := at_large big k w.2 large
      cases big <;> simpa using h
    have smallX : ¬ 11 ≤ degree Q x := by omega
    rw [if_neg smallX,Int.add_zero]
    have lo := minimum f.free w
    have cov := ((a.paths.words _ k w.2).admission path_census k w.2).cover k w.2.1
    obtain ⟨g,hg,m,hm,c,forces⟩ := cov x s (by omega)
    have accepted := accept30_22 a f w n e
    have acc := accepted x s (by omega) g hg m hm c forces
    obtain ⟨t,small,ts,mask⟩ := chooseMask c
    by_cases dx : degree Q x = 8
    · have sz := c.size.trans dx
      rw [sz] at small
      have bound := eight_cost big g m t hg hm acc sz ts small
      rw [eight_transfer big lo dx c mask] at bound
      simpa [dx] using bound
    have dx : degree Q x = 9 := by have := lo x s; omega
    have valid := PriceSmall.labels lo cov accepted c dx
    exact nine_transfer big lo dx c mask (nine cap dx hg hm c acc valid ts mask)
  have off : ∀ j, ¬ Q.adj x j := fun _ h => s ⟨_,h⟩
  simp [keep,s,weight,isolated s,net,neighbours,off]

end Price30

theorem exclude22at30 (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 30) (e : exc Q = 22)
    (nine : ∀ big, Price30.NineBound big Q) : False := by
  have price (big : Bool) (cap : big = false → ∀ v, degree Q v ≤ 10) :
      (order Q : Int) * (if big then 72 else 86) +
          (count (fun v => 11 ≤ degree Q v) : Int) * (if big then 41 else 0) ≤
        (if big then 100 else 117) * exc Q := by
    have b := total_le (Price30.local_bound a f w n e big (nine big) cap)
    rw [total_add,total_keep,total_keep,total_add,total_mul,sum_weight,Price30.cancel,Int.add_zero] at b
    exact b
  by_cases big : ∃ v, 11 ≤ degree Q v
  · obtain ⟨v,d⟩ := big
    have positive : count (fun i => i = v) ≤ count (fun i => 11 ≤ degree Q i) :=
      count_mono (fun _ h => h.symm ▸ d)
    rw [count_singleton] at positive
    have bd := price true (by simp)
    simp only [if_true] at bd
    omega
  have bd := price false (fun _ i => Nat.le_of_not_gt fun h => big ⟨i,h⟩)
  simp [n,e] at bd

end Erdos151.Order67.Master
#print axioms Erdos151.Order67.Master.exclude22at30
