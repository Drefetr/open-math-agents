import Order67ThirteenHighTwelvePositiveHighWidth

/-! At positive mark count the two highs omitted by eleven independent highs are ordinarily independent. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem original_positive_eleven_omitted_pair {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    1 ≤ (H.filter (fun z => spokes G H z = 8)).card →
    ∀ P : Finset (Fin 67), P ⊆ H → G.IsIndepSet P → P.card = 11 →
      let Q := H \ P
      Q.card = 2 ∧ G.IsIndepSet Q ∧
      ∀ x ∈ P, 9 ≤ bareDegree G x →
        bareDegree G x = 9 ∧ spokes G H x = 7 ∧ H.filter (Bare G x) = Q := by
  intro H hm P hPH hI hp Q
  have hH : H.card = 13 := hc
  have hQ : Q.card = 2 := by dsimp [Q]; rw [card_sdiff_of_subset hPH,hH,hp]
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hBig
    exact hv (mem_filter.mpr ⟨mem_univ _,hBig⟩)
  have ctx : ManyHigh.Context G H :=
    ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have h := original_graph_after_isolation hG hc hn ha hm
  have hRow (x : Fin 67) (hx : x ∈ P) (hg : 9 ≤ bareDegree G x) :
      bareDegree G x = 9 ∧ spokes G H x = 7 ∧ H.filter (Bare G x) = Q := by
    have hSub : H.filter (Bare G x) ⊆ Q := by
      intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      exact mem_sdiff.mpr ⟨hyH,fun hyP => hI hx hyP hxy.1.ne hxy.1⟩
    have hEq := eq_of_subset_of_card_le hSub (by rw [hQ]; exact large_high_needs_two_high_contacts ctx h (hPH hx) hg)
    have hd : bareContacts G H x = 2 := by change (H.filter (Bare G x)).card = 2; rw [hEq,hQ]
    have hSp := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
    have hLim := (h.2 x (hPH hx)).2
    change 10 ≤ bareDegree G x → bareDegree G x + spokes G H x ≤ 15 at hLim
    exact ⟨by omega,by omega,hEq⟩
  refine ⟨hQ,?_,hRow⟩
  by_cases hIn : ∃ x ∈ P, 9 ≤ bareDegree G x
  · obtain ⟨x,hx,hg⟩ := hIn
    have hEq := (hRow x hx hg).2.2
    have hB (v : Fin 67) (hv : v ∈ Q) : v ∈ ManyHigh.bareRow G x :=
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hEq.symm ▸ hv)).2⟩
    intro a ha b hb hab
    exact TwelveHighUpper.bare_row_independent (G := G) x (hB a ha) (hB b hb) hab
  · obtain ⟨x,hx,y,hy,hxy,hNo,hxg,hyg⟩ := original_positive_marks_independent_large_pair hG hc hn ha hm
    have hxQ : x ∈ Q := mem_sdiff.mpr ⟨hx,fun hxp => hIn ⟨x,hxp,hxg⟩⟩
    have hyQ : y ∈ Q := mem_sdiff.mpr ⟨hy,fun hyp => hIn ⟨y,hyp,hyg⟩⟩
    have hPair : ({x,y} : Finset (Fin 67)) = Q := by
      apply eq_of_subset_of_card_le (insert_subset hxQ (singleton_subset_iff.mpr hyQ))
      simp [hQ,hxy]
    rw [← hPair]
    intro a ha b hb hab hadj
    change a ∈ ({x,y} : Finset (Fin 67)) at ha
    change b ∈ ({x,y} : Finset (Fin 67)) at hb
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hNo hadj
    · exact hNo hadj.symm
    · exact hab rfl

#print axioms original_positive_eleven_omitted_pair
end Erdos151.Order67.AfterIsolation
