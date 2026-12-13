import Order67ThirteenHighElevenSevenMissed

/-! A grade-eight vertex with seven low spokes has at most two marked neighbours. -/
namespace Erdos151.Order67.ElevenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (spokes lows)
open scoped Classical
variable {G : Graph} {H : Finset (Fin 67)}

private theorem nonbare_common_neighbor_forbidden
    {u z a : Fin 67} (hBare : Bare G u a) (hUz : G.Adj u z)
    (hza : G.Adj z a) : False := hBare.2 ⟨z, hUz.symm, hza⟩

theorem seven_marked_pair
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=11) (cut : SixSpokesAboveEight G)
    {u : Fin 67} (hu : u∈H) (hb : bareDegree G u=8) (hs : spokes G H u=7)
    {x y : Fin 67} (hx : G.Adj u x) (hy : G.Adj u y)
    (hxNB : ¬ Bare G u x) (hyNB : ¬ Bare G u y)
    (hxy : x ≠ y) : G.Adj x y := by
  classical
  by_contra hxyNo
  let A : Finset (Fin 67) := univ.filter (Bare G u)
  let I : Finset (Fin 67) := insert y (insert x A)
  have hAcard : A.card = 8 := by simpa [A, bareDegree] using hb
  have huA : u ∉ A := by
    intro h
    exact G.loopless.irrefl u (mem_filter.mp h).2.1
  have hxA : x ∉ A := fun h => hxNB (mem_filter.mp h).2
  have hyA : y ∉ A := fun h => hyNB (mem_filter.mp h).2
  have hAind : G.IsIndepSet A := by simpa [A] using bareNeighbors_independent G univ u
  have hMissX (a : Fin 67) (ha : a ∈ A) : ¬ G.Adj x a := by
    intro hxa
    exact nonbare_common_neighbor_forbidden (mem_filter.mp ha).2 hx hxa
  have hIX : G.IsIndepSet (insert x A) := by
    simpa using (indep_insert_of_misses hAind (fun a ha => hMissX a ha))
  have hMissY (a : Fin 67) (ha : a ∈ insert x A) : ¬ G.Adj y a := by
    rcases mem_insert.mp ha with rfl | haA
    · intro hyx
      exact hxyNo hyx.symm
    · intro hya
      exact nonbare_common_neighbor_forbidden (mem_filter.mp haA).2 hy hya
  have hIind : G.IsIndepSet I := by
    change G.IsIndepSet (↑(insert y (insert x A)) : Set (Fin 67))
    have hIX' : G.IsIndepSet (↑(insert x A) : Set (Fin 67)) := by simpa using hIX
    simpa using (indep_insert_of_misses hIX' (fun a ha => hMissY a ha))
  have hI10 : I.card = 10 := by
    dsimp [I]
    have hyIX : y ∉ insert x A := by simp [hyA, hxy.symm]
    rw [card_insert_of_notMem hyIX, card_insert_of_notMem hxA, hAcard]
  have cap := (ten_low_cap ctx hH hAlpha cut hIind hI10 hu).1
  have b : spokes G H u ≤ bareContacts G (I \ H) u := by
    apply card_le_card
    intro v hv
    obtain ⟨vl,vb⟩ := mem_filter.mp hv
    have va : v∈A := mem_filter.mpr ⟨mem_univ _,vb⟩
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem va),(mem_sdiff.mp vl).2⟩,vb⟩
  omega

theorem seven_grade_eight_degree
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=11) (cut : SixSpokesAboveEight G)
    {u : Fin 67} (hu : u∈H) (hb : bareDegree G u=8) (hs : spokes G H u=7) : G.degree u ≤ 10 := by
  classical
  let A : Finset (Fin 67) := univ.filter (Bare G u)
  let E : Finset (Fin 67) := G.neighborFinset u \ A
  have hA : A ⊆ G.neighborFinset u := by
    intro z hz
    exact (G.mem_neighborFinset u z).mpr (mem_filter.mp hz).2.1
  have hAcard : A.card = 8 := by simpa [A, bareDegree] using hb
  have hClique : G.IsClique (E : Set (Fin 67)) := by
    intro x hx y hy hxy
    have hxAdj : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_sdiff.mp hx).1
    have hyAdj : G.Adj u y := (G.mem_neighborFinset u y).mp (mem_sdiff.mp hy).1
    have hxNB : ¬ Bare G u x := by
      intro hxb
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, hxb⟩)
    have hyNB : ¬ Bare G u y := by
      intro hyb
      exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _, hyb⟩)
    exact seven_marked_pair ctx hH hAlpha cut
      hu hb hs hxAdj hyAdj hxNB hyNB hxy
  have hEcard : E.card ≤ 2 := by
    by_contra! hLarge
    obtain ⟨T, hTE, hT3⟩ := exists_subset_card_eq (show 3 ≤ E.card by omega)
    have hCliqueT : G.IsClique (T : Set (Fin 67)) := fun x hx y hy hxy =>
      hClique (hTE hx) (hTE hy) hxy
    have hTC : G.IsNClique 3 T := ⟨hCliqueT, hT3⟩
    have hK : G.IsNClique 4 (insert u T) := hTC.insert (a := u) (by
      intro z hz
      have hzE := hTE hz
      exact (G.mem_neighborFinset u z).mp (mem_sdiff.mp hzE).1)
    exact ctx.fourFree _ hK
  have hUnion : G.neighborFinset u = A ∪ E := by
    ext z
    simp only [mem_union, E, mem_sdiff]
    constructor
    · intro hz
      by_cases hzb : Bare G u z
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hzb⟩)
      · exact Or.inr ⟨hz, fun hzA => hzb (mem_filter.mp hzA).2⟩
    · rintro (hzA | hzE)
      · exact hA hzA
      · exact hzE.1
  have hDisj : Disjoint A E := by
    apply Finset.disjoint_left.mpr
    intro z hzA hzE
    exact (mem_sdiff.mp hzE).2 hzA
  have hDegree : G.degree u = A.card + E.card := by
    have hCard := card_union_of_disjoint hDisj
    rw [← hUnion] at hCard
    have hdeg : (G.neighborFinset u).card = G.degree u := G.card_neighborFinset_eq_degree u
    omega
  rw [hDegree, hAcard]
  omega

#print axioms seven_marked_pair
#print axioms seven_grade_eight_degree
end Erdos151.Order67.ElevenSlack
