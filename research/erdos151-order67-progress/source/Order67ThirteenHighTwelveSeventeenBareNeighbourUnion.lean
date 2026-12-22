import Order67ThirteenHighTwelveSeventeenReservoirDegrees
import Order67ThirteenHighTwelveRegularSupportBounds

/-! Nonadjacent vertices in a seventeen-low reservoir have at least three distinct bare neighbours between them. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical

private theorem reservoir_flip {n : Nat} {G : SimpleGraph (Fin n)} {a b : Fin n} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm,fun ⟨w,hw,hv⟩ => h.2 ⟨w,hv,hw⟩⟩

private theorem reservoir_four_bare_miss_clique {n : Nat} {G : SimpleGraph (Fin n)} {D T : Finset (Fin n)}
    (hSafe : ∀ V ⊆ D, Safe G V → V.card ≤ 5)
    (hTsub : T ⊆ D) (hTind : G.IsIndepSet T) (hTcard : T.card = 4) :
    G.IsClique ((D \ T).filter (fun x => bareContacts G T x = 0) : Set (Fin n)) := by
  let F := (D \ T).filter fun x => bareContacts G T x = 0
  change G.IsClique (F : Set (Fin n))
  intro a ha b hb hab
  by_contra hNon
  let Q : Finset (Fin n) := {a,b}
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
  have hMiss (t : Fin n) (ht : t ∈ T) (q : Fin n) (hq : q ∈ Q) : ¬ Bare G t q := by
    intro hBare
    have hh : 0 < bareContacts G T q := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,reservoir_flip hBare⟩⟩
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
      · exact hMiss y hyT x hxQ (reservoir_flip hBare)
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

theorem seventeen_nonadjacent_bare_neighbor_union {n : Nat} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hs : ∀ T ⊆ D, Safe G T → T.card ≤ 5) (h17 : 17 ≤ D.card)
    {a b : Fin n} (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b) (hn : ¬ G.Adj a b) :
    3 ≤ (D.filter (Bare G a) ∪ D.filter (Bare G b)).card := by
  classical
  let N := D.filter (Bare G a) ∪ D.filter (Bare G b)
  let E := insert a (insert b N)
  let A := D \ E
  by_contra! hSmall
  have hES : E ⊆ D := insert_subset ha (insert_subset hb (union_subset (filter_subset _ _) (filter_subset _ _)))
  have hCard := card_sdiff_add_card_eq_card hES
  change A.card + E.card = D.card at hCard
  have hE1 := card_insert_le a (insert b N)
  have hE2 := card_insert_le b N
  change E.card ≤ _ at hE1
  change N.card < 3 at hSmall
  have hA : 13 ≤ A.card := by omega
  obtain ⟨U,hU,hI,hU4⟩ : ∃ U ⊆ A, G.IsIndepSet U ∧ 4 ≤ U.card := by
    by_contra! hNone
    have hLim := safe_five_independent_three_reservoir_card_le_twelve hG
      (D := A) (fun T hT hInd => by have := hNone T hT hInd; omega)
      (fun T hT => hs T (hT.trans sdiff_subset))
    omega
  obtain ⟨T,hT,h4⟩ := exists_subset_card_eq hU4
  have hTD : T ⊆ D := (hT.trans hU).trans sdiff_subset
  have hInd : G.IsIndepSet T := by
    intro v hv w hw hne
    exact hI (hT hv) (hT hw) hne
  have hNo (z : Fin n) (hz : z ∈ T) := (mem_sdiff.mp (hU (hT hz))).2
  have hNot (z : Fin n) (hz : z ∈ E) : z ∉ T := fun hzT => hNo z hzT hz
  have hZero (v : Fin n) (hv : v = a ∨ v = b) : bareContacts G T v = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hzT,hvz⟩ := mem_filter.mp hz
    apply hNo z hzT
    apply mem_insert_of_mem
    apply mem_insert_of_mem
    rcases hv with rfl | rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨hTD hzT,hvz⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hTD hzT,hvz⟩)
  have hClique := reservoir_four_bare_miss_clique hs hTD hInd h4
  exact hn (hClique (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,hNot a (mem_insert_self _ _)⟩,hZero a (Or.inl rfl)⟩)
    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,hNot b (mem_insert_of_mem (mem_insert_self _ _))⟩,hZero b (Or.inr rfl)⟩) hab)

theorem seventeen_bare_isolated_form_clique {n : Nat} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hs : ∀ T ⊆ D, Safe G T → T.card ≤ 5) (h17 : 17 ≤ D.card) :
    G.IsClique ((D.filter (fun v => bareContacts G D v = 0)) : Set (Fin n)) := by
  intro a ha b hb hab
  by_contra hn
  obtain ⟨haD,ha0⟩ := mem_filter.mp ha
  obtain ⟨hbD,hb0⟩ := mem_filter.mp hb
  have h := seventeen_nonadjacent_bare_neighbor_union hG hs h17 haD hbD hab hn
  rw [show D.filter (Bare G a) = ∅ from card_eq_zero.mp ha0,
    show D.filter (Bare G b) = ∅ from card_eq_zero.mp hb0] at h
  simp at h

#print axioms seventeen_nonadjacent_bare_neighbor_union
#print axioms seventeen_bare_isolated_form_clique
end Erdos151.Order67.AfterIsolation
