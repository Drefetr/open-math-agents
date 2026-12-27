import SpectrumHosts

/-! The seven-neighbour cut rounds each tag separately. Consequently all
    three of its costs add even when the two profiles split rows differently. -/
namespace Erdos151.Cap21.Limit.Spectrum
open Erdos151.Adaptive.Trial
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Erdos151.PriceCheck.Paired.Live
open LiveCell

variable {L R : Profile} {U V : Entries} {n : ℕ} {D E : ℤ} {z : CutRow}

theorem pair_sum (L : Profile) (U V : Entries) :
    tagSum (tags (join L U V)) = tagSum (tags U) + tagSum (tags V) := by
  simp [tags_join,tagSum,Function.comp_def,shift]

theorem slack_sum (L R : Profile) (U V : Entries) :
    (jointSeven (L++R) (tags (join L U V))).slack2 =
      (jointSeven L (tags U)).slack2 + (jointSeven R (tags V)).slack2 := by
  simp only [jointSeven,sevenTotals,EdgeTotals.availableTwice,EdgeTotals.lost,
    EdgeTotals.terminalMarked,jointEdges,edgeTotals,pair_sum,sum_append]
  ring

theorem crossing_sum (L R : Profile) (U V : Entries) :
    (jointSeven (L++R) (tags (join L U V))).crossing =
      (jointSeven L (tags U)).crossing + (jointSeven R (tags V)).crossing :=
  by simp only [jointSeven,sevenTotals,jointEdges,edgeTotals,sum_append]

theorem seven_join (a : jointWithSeven n D L (tags U)) (b : jointWithSeven n E R (tags V))
    (first : firstUnit (D+E) (L++R) z) :
    jointWithSeven n (D+E) (L++R) (tags (join L U V)) := by
  have att : attached (stayRows L) (tags U) := a.1.1.2.2.1
  refine ⟨⟨joint_join a.1.1 b.1.1 first,?_⟩,?_⟩
  · have le (A : Profile) (W : Entries) :
        (jointEdges A (tags W)).Fits ↔ 0 ≤ (jointSeven A (tags W)).slack2 := by
      exact sub_nonneg.symm
    rw [le,slack_sum]
    exact add_nonneg ((le L U).mp a.1.2) ((le R V).mp b.1.2)
  · have h := a.2
    have k := b.2
    unfold SevenTotals.Fits
    rw [slack_sum,crossing_sum]
    simp only [SevenTotals.Fits,jointSeven,sevenTotals] at h k
    have sums (f : CutRow → ℤ → ℤ) :
        tagTotals (stayRows (L++R)) (tags (join L U V)) f =
          tagTotals (stayRows L) (tags U) f + tagTotals (stayRows R) (tags V) f := by
      rw [stay_append,tags_join]
      exact tag_totals att _ _ _
    simp only [jointSeven,sevenTotals,sums]
    omega

theorem live_join (a : jointLive n D L U) (b : jointLive n E R V)
    (first : firstUnit (D+E) (L++R) z) :
    jointLive n (D+E) (L++R) (join L U V) := by
  have att : attached (stayRows L) (tags U) := a.1.1.1.2.2.1
  refine ⟨seven_join a.1 b.1 first,local_join att a.2.1 b.2.1,?_⟩
  have h := a.2.2
  have k := b.2.2
  simp only [Budget,lastExtra,sum_append,tally_join att,slack_sum,crossing_sum,add_mul] at h k ⊢
  omega

#print axioms slack_sum
#print axioms crossing_sum
#print axioms seven_join
#print axioms live_join
end Erdos151.Cap21.Limit.Spectrum
