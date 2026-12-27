import SpectrumLive

/-! Closure of the strengthened tests at fixed counts. In particular, we
    preserve both support flags, every threshold, and the common first row.
    The bare crossing mass itself will be allowed to vary. -/
namespace Erdos151.Cap21.Limit.Spectrum
open Erdos151.Adaptive.Trial
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Erdos151.PriceCheck.Paired.Live
open LiveCell

variable {L R : Profile} {U V : Entries} {n : ℕ} {D E : ℤ} {z : CutRow}
    {sharp : Bool} {b : Layers.Branch} {f : Fork.Support} {h a : ℕ}

theorem excess_join (p : jointExcess n D L U sharp) (q : jointExcess n E R V sharp)
    (first : firstUnit (D+E) (L++R) z) :
    jointExcess n (D+E) (L++R) (join L U V) sharp := by
  obtain ⟨⟨⟨⟨⟨live,hp⟩,c⟩,l⟩,i⟩,e⟩ := p
  obtain ⟨⟨⟨⟨⟨other,hq⟩,c'⟩,l'⟩,i'⟩,e'⟩ := q
  have att : attached (stayRows L) (tags U) := live.1.1.1.2.2.1
  refine ⟨⟨⟨⟨⟨live_join live other first,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · simp only [passes,Sharp.Cuts,lastExtra,tally_join att,sum_append] at hp hq ⊢
    omega
  · simp only [clientScore,sum_append,tally_join att] at c c' ⊢
    omega
  · simp only [linkScore,sum_append,tally_join att] at l l' ⊢
    omega
  · simp only [incidenceScore,sum_append,tally_join att,mul_add] at i i' ⊢
    omega
  · simp only [excessScore,sum_append,tally_join att] at e e' ⊢
    omega

theorem support_add {flag : Bool} {x y : ℤ} (p : Fork.passes flag D x)
    (q : Fork.passes flag E y) : Fork.passes flag (D+E) (x+y) := by
  cases flag <;> simp only [Fork.passes,Bool.false_eq_true,if_true,if_false] at p q ⊢ <;> omega

theorem eight_join (p : jointEight b f h a n D L U sharp)
    (q : jointEight b f h a n E R V sharp) (first : firstUnit (D+E) (L++R) z) :
    jointEight b f h a n (D+E) (L++R) (join L U V) sharp := by
  have att : attached (stayRows L) (tags U) := p.live.1.1.1.2.2.1
  have pos := add_pos p.live.1.1.1.2.1.1 q.live.1.1.1.2.1.1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨p₀,cp⟩,lp,xp⟩,fp⟩,np⟩,sp⟩,yp⟩,rp⟩,up,kp⟩,_⟩,hp⟩,ap⟩ := p
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨q₀,cq⟩,lq,xq⟩,fq⟩,nq⟩,sq⟩,yq⟩,rq⟩,uq,kq⟩,_⟩,hq⟩,aq⟩ := q
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨excess_join p₀ q₀ first,?_⟩,?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_,?_⟩,
    (firstTest_iff pos).mpr ⟨z,first⟩⟩,?_⟩,?_⟩
  · intro t
    have left := cp t
    have right := cq t
    simp only [componentBalance,overflowSum,sum_append,tally_join att,slack_sum,mul_add] at left right ⊢
    omega
  · simp only [linkBalance,tally_join att,slack_sum] at lp lq ⊢
    omega
  · intro t
    have left := xp t
    have right := xq t
    simp only [crossBalance,crossOverflow,sum_append,tally_join att,slack_sum,mul_add] at left right ⊢
    omega
  · intro t
    have left := fp t
    have right := fq t
    simp only [fiveBalance,fiveOverflow,sum_append,tally_join att,slack_sum,mul_add] at left right ⊢
    omega
  · intro w t
    have left := np w t
    have right := nq w t
    simp only [nineBalance,nineOverflow,sum_append,tally_join att,slack_sum,mul_add] at left right ⊢
    omega
  · intro w
    have left := sp w
    have right := sq w
    simp only [stageBalance,tally_join att,slack_sum] at left right ⊢
    omega
  · intro w t
    have left := yp w t
    have right := yq w t
    simp only [layerBalance,layerBase,layerOver,sum_append,tally_join att,slack_sum,
      mul_add,add_mul] at left right ⊢
    omega
  · intro t
    have left := rp t
    have right := rq t
    simp only [sharedBalance,sharedBase,sharedOver,sum_append,tally_join att,slack_sum,
      mul_add,add_mul] at left right ⊢
    omega
  · simp only [supportOK,supportMass,tally_join att,sum_append] at up uq ⊢
    exact ⟨support_add up.1 uq.1,support_add up.2 uq.2⟩
  · intro t
    have left := kp t
    have right := kq t
    simp only [forkBalance,forkBase,forkOver,sum_append,tally_join att,slack_sum,
      mul_add,add_mul] at left right ⊢
    omega
  · simp only [supportMass,tally_join att,add_mul] at hp hq ⊢
    exact congrArg₂ (· + ·) hp hq
  · simp only [eightMass,tally_join att,add_mul] at ap aq ⊢
    exact congrArg₂ (· + ·) ap aq

#print axioms excess_join
#print axioms eight_join
end Erdos151.Cap21.Limit.Spectrum
