import Order67G11Transfer
import Order67G11NearCompletion

namespace Erdos151.Order67.G11.Frontier.Transfer
open Finset SimpleGraph G12 PureAnchor
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {x : Fin 67}
variable (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x)

include h4 cap pure

theorem clipped12 (d : G.degree x = 12) :
    166 ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x := by
  by_cases near : Ten.Near G x
  · obtain ⟨J,hJ,cJ,sp,pj,dj,_,le⟩ := near_completion h4 cap near pure
    exact (TwelveClip.twelve_clipped hJ cJ sp pj (dj.trans d)).trans le
  unfold Ten.Near at near
  push Not at near
  obtain ⟨z,_,ne,no,miss⟩ := near
  obtain ⟨F,hF,cF,pf,df,le⟩ := insert_spoke h4 cap pure
    (z:=z) (mem_filter.mpr ⟨mem_univ _,ne.symm,no⟩) (fun ⟨y,i,j⟩ => miss y i j)
  have lb := strongContactFloor_le_lambdaSum F x hF cF
  rw [cover_outsiders_eq_outsiderSet,← pf,df,d] at lb
  change 186 ≤ _ at lb
  omega

theorem clipped11 (d : G.degree x = 11) :
    146 ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x := by
  by_cases near : Ten.Near G x
  · exact (Ten.eleven_near h4 cap near pure d).trans (Nat.le_add_right _ _)
  unfold Ten.Near at near
  push Not at near
  obtain ⟨z,_,ne,no,miss⟩ := near
  obtain ⟨F,hF,cF,pf,df,le⟩ := insert_spoke h4 cap pure
    (z:=z) (mem_filter.mpr ⟨mem_univ _,ne.symm,no⟩) (fun ⟨y,i,j⟩ => miss y i j)
  have := clipped12 hF cF pf (by omega)
  omega

theorem clipped10_of_missing (d : G.degree x = 10) {z : Fin 67} (hz : z ∈ outsiderSet G x)
    (miss : ¬ ∃ y, G.Adj x y ∧ G.Adj z y) :
    126 ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x := by
  obtain ⟨F,hF,cF,pf,df,le⟩ := insert_spoke h4 cap pure hz miss
  have := clipped11 hF cF pf (by omega)
  omega

#print axioms clipped12
#print axioms clipped11
#print axioms clipped10_of_missing
end Erdos151.Order67.G11.Frontier.Transfer
