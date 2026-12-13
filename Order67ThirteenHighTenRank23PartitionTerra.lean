import Order67ThirteenHighTenRank23DegreeSplitTerra

/-! A saturated exterior partition forces the forbidden two-seven row. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem grade23_partition_impossible {G : SimpleGraph (Fin 67)}
    {H A Q K : Finset (Fin 67)} {x w r z : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (hz : z∈H) (gz : bareDegree G z=9)
    (dz : bareContacts G H z=3) (hA : A⊆H)
    (gA : ∀ a∈A,bareDegree G a=7) (dA : ∀ a∈A,2≤bareContacts G H a)
    (hCov : H⊆insert w (A∪Q∪insert r K))
    (ind : G.IsIndepSet K) (hzK : z∈K) (hzw : Bare G z w)
    (hQ : ∀ q∈Q, Bare G q w) (hr : ∀ v∈H, Bare G r v → v=x) (hzx : z≠x) : False := by
  apply grade_nine_three_outside_sevens_impossible ctx hH ha cut hz gz dz hA gA dA
  intro v hv hb
  have hv' := hCov hv
  rcases mem_insert.mp hv' with h | hv'
  · exact Or.inl h
  rcases mem_union.mp hv' with hv' | hv'
  · rcases mem_union.mp hv' with hA | hQv
    · exact Or.inr hA
    · exact False.elim ((hQ v hQv).2 ⟨z,hb.1,hzw.1⟩)
  · rcases mem_insert.mp hv' with rfl | hvK
    · exact False.elim (hzx (hr z hz (RankTwelveCrossing.flipBare hb)))
    · exact False.elim (ind hzK hvK hb.1.ne hb.1)

#print axioms grade23_partition_impossible
end Erdos151.Order67.RankTenJoint
