import Order67ThirteenHighTwelveThreeMarksRegularSeventeenLowEnvelope

/-! An independent four in a low reservoir forces many bare contacts. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open RankTwelveCrossing (flipBare)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {D T : Finset (Fin 67)}

theorem independent_four_bare_miss_is_clique
    (hSafe : ∀ V ⊆ D, Safe G V → V.card ≤ 5)
    (hTsub : T ⊆ D) (hTind : G.IsIndepSet T) (hTcard : T.card = 4) :
    G.IsClique ((D \ T).filter (fun x => bareContacts G T x = 0) : Set (Fin 67)) := by
  let F := (D \ T).filter fun x => bareContacts G T x = 0
  change G.IsClique (F : Set (Fin 67))
  intro a ha b hb hab
  by_contra hNon
  let Q : Finset (Fin 67) := {a,b}
  have haD : a ∈ D := (mem_sdiff.mp (mem_filter.mp ha).1).1
  have hbD : b ∈ D := (mem_sdiff.mp (mem_filter.mp hb).1).1
  have haT : a ∉ T := (mem_sdiff.mp (mem_filter.mp ha).1).2
  have hbT : b ∉ T := (mem_sdiff.mp (mem_filter.mp hb).1).2
  have hQsub : Q ⊆ D := by intro z hz; simp only [Q,mem_insert,mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
  have hQind : G.IsIndepSet Q := by
    intro x hx y hy hne hxy
    change x ∈ Q at hx
    change y ∈ Q at hy
    simp only [Q,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hne rfl
    · exact hNon hxy
    · exact hNon hxy.symm
    · exact hne rfl
  have hMiss (t : Fin 67) (ht : t ∈ T) (q : Fin 67) (hq : q ∈ Q) : ¬ Bare G t q := by
    intro hBare
    have hh : 0 < bareContacts G T q := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,flipBare hBare⟩⟩
    simp only [Q,mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl
    · have hz := (mem_filter.mp ha).2; omega
    · have hz := (mem_filter.mp hb).2; omega
  have hUnionSafe : Safe G (T ∪ Q) := by
    constructor
    · intro x hx y hy z hz hTri
      obtain ⟨hxy,hxz,hyz⟩ := hTri
      rcases mem_union.mp hx with hxT | hxQ <;> rcases mem_union.mp hy with hyT | hyQ <;>
        rcases mem_union.mp hz with hzT | hzQ
      · exact hTind hxT hyT hxy.ne hxy
      · exact hTind hxT hyT hxy.ne hxy
      · exact hTind hxT hzT hxz.ne hxz
      · exact hQind hyQ hzQ hyz.ne hyz
      · exact hTind hyT hzT hyz.ne hyz
      · exact hQind hxQ hzQ hxz.ne hxz
      · exact hQind hxQ hyQ hxy.ne hxy
      · exact hQind hxQ hyQ hxy.ne hxy
    · intro x hx y hy hBare
      rcases mem_union.mp hx with hxT | hxQ <;> rcases mem_union.mp hy with hyT | hyQ
      · exact hTind hxT hyT hBare.1.ne hBare.1
      · exact hMiss x hxT y hyQ hBare
      · exact hMiss y hyT x hxQ (flipBare hBare)
      · exact hQind hxQ hyQ hBare.1.ne hBare.1
  have hDis : Disjoint T Q := Finset.disjoint_left.mpr (by
    intro x hx hxQ
    simp only [Q,mem_insert,mem_singleton] at hxQ
    rcases hxQ with rfl | rfl
    · exact haT hx
    · exact hbT hx)
  have hQcard : Q.card = 2 := by simp [Q,hab]
  have hh := hSafe (T ∪ Q) (union_subset hTsub hQsub) hUnionSafe
  rw [card_union_of_disjoint hDis,hTcard,hQcard] at hh
  omega

theorem independent_four_bare_contact_count
    (hFour : G.CliqueFree 4) (hSafe : ∀ V ⊆ D, Safe G V → V.card ≤ 5)
    (hTsub : T ⊆ D) (hTind : G.IsIndepSet T) (hTcard : T.card = 4)
    (hD : 17 ≤ D.card) :
    10 ≤ ((D \ T).filter fun x => 0 < bareContacts G T x).card := by
  let F := (D \ T).filter fun x => bareContacts G T x = 0
  let C := (D \ T).filter fun x => 0 < bareContacts G T x
  have hFC := independent_four_bare_miss_is_clique hSafe hTsub hTind hTcard
  have hF : F.card ≤ 3 := by
    by_contra! hLarge
    obtain ⟨A,hA,hAcard⟩ := exists_subset_card_eq (show 4 ≤ F.card by omega)
    have hClique : G.IsNClique 4 A := ⟨hFC.subset (coe_subset.mpr hA),hAcard⟩
    exact hFour _ hClique
  have hFsub : F ⊆ D \ T := filter_subset _ _
  have hEq : (D \ T) \ F = C := by
    ext x
    simp only [C,F,mem_sdiff,mem_filter]
    constructor
    · intro hx
      refine ⟨hx.1,?_⟩
      have hn : bareContacts G T x ≠ 0 := fun hz => hx.2 ⟨hx.1,hz⟩
      omega
    · intro hx
      exact ⟨hx.1,fun hf => by have hh := hf.2; omega⟩
  have hPart := card_sdiff_add_card_eq_card hFsub
  rw [hEq,card_sdiff_of_subset hTsub,hTcard] at hPart
  change 10 ≤ C.card
  omega

#print axioms independent_four_bare_miss_is_clique
#print axioms independent_four_bare_contact_count
end Erdos151.Order67.AfterIsolation
