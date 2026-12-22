import Order67ThirteenHighTwelveFourMarkHighTen

/-! Four selected omitted highs meet a five-neighbor ten at least three times. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I I' : Finset (Fin 67)} {u : Fin 67}

theorem four_marks_ten_p_root_terminal_other_high_three_contacts
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (h : Conclusion G H)
    (e : LocalEndpoint.Endpoint G H I) (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (huJ : u ∉ e.J) (hm : e.marks.card = 4) (hn : e.J.card = 10)
    (hw : e.width = 4) (hk : e.markCount = 1) (hr : e.retainedLow u = 6)
    (hd : e.deficit = 4) (hRaw : e.raw = 67)
    (x y p : Fin 67)
    (hx : x ∈ e.J ∩ H) (hy : y ∈ e.J ∩ H) (hp : p ∈ e.J ∩ H)
    (hx10 : bareDegree G x = 10) (hx5 : spokes G H x = 5)
    (hy5 : spokes G H y = 5) (hp7 : spokes G H p = 7)
    (hxy : x ≠ y) (hxp : x ≠ p) (hyp : y ≠ p)
    (f : LocalEndpoint.Endpoint G H I') (hfw : f.width = 8) (hfk : f.markCount = 4)
    (hxF : x ∉ f.J) (hyF : y ∉ f.J) (hpF : p ∉ f.J) :
    3 ≤ f.totalContacts x := by
  let M := e.marks
  let U := (H \ e.J) \ M
  let S := e.J ∩ H
  let V := S \ M
  let B := (f.J ∩ H) \ M
  let A := H.filter (Bare G x)
  have hx8 : spokes G H x ≠ 8 := by omega
  have hy8 : spokes G H y ≠ 8 := by omega
  have hp8 : spokes G H p ≠ 8 := by omega
  have hxM : x ∉ M := fun hxM => hx8 (mem_filter.mp hxM).2
  have hyM : y ∉ M := fun hyM => hy8 (mem_filter.mp hyM).2
  have hpM : p ∉ M := fun hpM => hp8 (mem_filter.mp hpM).2
  obtain ⟨K,_,hKcard,_,_,hK⟩ :=
    four_marks_ten_exact_high_independent_ten ctx hH h e huH hu8 huJ hm hn hw hk hr hd hRaw
  have hDis : Disjoint M U := disjoint_left.mpr fun z hzM hzU => (mem_sdiff.mp hzU).2 hzM
  have hUcard : U.card = 6 := by
    rw [hK,card_union_of_disjoint hDis] at hKcard
    change e.marks.card + U.card = 10 at hKcard
    omega
  have hSM : S ∩ M = e.J ∩ e.marks := by
    ext z
    simp [S,M,LocalEndpoint.Endpoint.marks,and_assoc]
  have hVcard : V.card = 3 := by
    have hh := card_sdiff_add_card_inter S M
    rw [hSM] at hh
    change V.card + e.markCount = e.width at hh
    omega
  have hTripSub : ({x,y,p} : Finset (Fin 67)) ⊆ V := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_sdiff.mpr ⟨hx,hxM⟩
    · exact mem_sdiff.mpr ⟨hy,hyM⟩
    · exact mem_sdiff.mpr ⟨hp,hpM⟩
  have hTripCard : ({x,y,p} : Finset (Fin 67)).card = 3 := by simp [hxy,hxp,hyp]
  have hCover : ({x,y,p} : Finset (Fin 67)) = V :=
    eq_of_subset_of_card_le hTripSub (by omega)
  have hFM : (f.J ∩ H) ∩ M = f.J ∩ f.marks := by
    ext z
    simp [M,LocalEndpoint.Endpoint.marks,and_assoc]
  have hBcard : B.card = 4 := by
    have hh := card_sdiff_add_card_inter (f.J ∩ H) M
    rw [hFM] at hh
    change B.card + f.markCount = f.width at hh
    omega
  have hBsub : B ⊆ U := by
    intro z hz
    have hzFH := (mem_sdiff.mp hz).1
    have hzF := (mem_inter.mp hzFH).1
    have hzH := (mem_inter.mp hzFH).2
    have hzM := (mem_sdiff.mp hz).2
    have hzE : z ∉ e.J := by
      intro hzE
      have hzV : z ∈ V := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hzE,hzH⟩,hzM⟩
      rw [← hCover] at hzV
      simp only [mem_insert,mem_singleton] at hzV
      rcases hzV with hzx | hzy | hzp
      · exact hxF (hzx ▸ hzF)
      · exact hyF (hzy ▸ hzF)
      · exact hpF (hzp ▸ hzF)
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hzH,hzE⟩,hzM⟩
  have hAsub : A ⊆ U := by
    intro z hz
    obtain ⟨hzH,hxz⟩ := mem_filter.mp hz
    have hzE : z ∉ e.J := fun hzE => e.independent (mem_inter.mp hx).1 hzE hxz.1.ne hxz.1
    have hzM : z ∉ M := by
      intro hzM
      exact (h.1 z hzH (mem_filter.mp hzM).2).1 x (mem_inter.mp hx).2 hxz.1.symm
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hzH,hzE⟩,hzM⟩
  have hAcard : A.card = 5 := by
    have hSplit : bareDegree G x = spokes G H x + bareContacts G H x := by
      simpa [spokes,ElevenHighThirteen.lows,bareDegree,bareContacts] using
        (bareContacts_partition (I := univ) (H := H) (G := G) x).symm
    change bareDegree G x = spokes G H x + A.card at hSplit
    omega
  have hUnion := card_le_card (union_subset hAsub hBsub)
  have hCount := card_union_add_card_inter A B
  have hIntersect : 3 ≤ (A ∩ B).card := by omega
  have hContacts : (A ∩ B).card ≤ f.totalContacts x := by
    apply card_le_card
    intro z hz
    have hzA := (mem_inter.mp hz).1
    have hzB := (mem_inter.mp hz).2
    exact mem_filter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hzB).1).1,(mem_filter.mp hzA).2⟩
  omega

#print axioms four_marks_ten_p_root_terminal_other_high_three_contacts
end Erdos151.Order67.AfterIsolation
