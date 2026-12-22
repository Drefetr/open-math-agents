import Order67Generalisation12SharedRoot

/-! For an outsider contact through a marked neighbour y, the outsider
and the root have a common neighbour in the saturated link at y. They
therefore share no link edge. This bounds the charge by the degree of
the root in the complement of that very link. -/

namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {n s : Nat} (G : SimpleGraph (Fin n)) (X : ∀ y, SharedRoot G y s)

theorem low_marked_flip {v y : Fin n} (hy : y ∈ markedNbrs G v) : v ∈ markedNbrs G y := by
  obtain ⟨ad,nb⟩ := (mem_filter.mp hy).2
  refine mem_filter.mpr ⟨mem_univ _,ad.symm,fun h => nb ⟨ad,?_⟩⟩
  exact fun ⟨z,zv,zy⟩ => h.2 ⟨z,zy,zv⟩

noncomputable def markedPrice (y v : Fin n) : Nat :=
  if hv : v ∈ markedNbrs G y then
    2*bareDegree G y + ((markedNbrs G y).card - 1 - (X y).link.degree ⟨v,hv⟩)
  else 0

/-- Equality requires every unused contact to be represented by an edge
in this very link. -/
theorem marked_fiber_bound (v y : Fin n) (hy : y ∈ markedNbrs G v) :
    2 * ((outsiderSet G v).filter (Bare G y)).card +
      ((outsiderSet G v).filter fun x => y ∈ contactUTarget G v x).card ≤ markedPrice G X y v ∧
    (2 * ((outsiderSet G v).filter (Bare G y)).card +
      ((outsiderSet G v).filter fun x => y ∈ contactUTarget G v x).card = markedPrice G X y v →
      ∀ x ∈ markedNbrs G y, x ≠ v → y ∉ contactUTarget G v x →
        ∀ hx : x ∈ markedNbrs G y, (X y).link.Adj ⟨v,low_marked_flip G hy⟩ ⟨x,hx⟩) := by
  have hv := low_marked_flip G hy
  let W := {x // x ∈ markedNbrs G y}
  let e : W := ⟨v,hv⟩
  let F := (X y).link
  let S := (outsiderSet G v).filter fun x => y ∈ contactUTarget G v x
  have sub : S ⊆ (Fᶜ.neighborFinset e).image Subtype.val := by
    intro x hx
    obtain ⟨ho,hu⟩ := mem_filter.mp hx
    have ne := (mem_filter.mp ho).2.1
    obtain ⟨hc,z,hz,yz⟩ := mem_filter.mp hu
    obtain ⟨vy,xy⟩ := (mem_filter.mp hc).2
    obtain ⟨vz,xz⟩ := (mem_filter.mp hz).2
    let a : W := ⟨x,mem_filter.mpr ⟨mem_univ _,xy.symm,not_bare_of_common yz xz.symm⟩⟩
    let b : W := ⟨z,mem_filter.mpr ⟨mem_univ _,yz,not_bare_of_common vy.symm vz⟩⟩
    refine mem_image.mpr ⟨a,(Fᶜ.mem_neighborFinset _ _).mpr ⟨fun h => ne (congrArg Subtype.val h.symm),?_⟩,rfl⟩
    have tri : F.CliqueFree 3 := (X y).tri.comap (X y).iso.toCopy.isContained
    exact fun ad => tri _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨ad,(X y).extendsG e b vz,(X y).extendsG a b xz⟩)
  have bound := (card_le_card sub).trans card_image_le
  rw [SimpleGraph.card_neighborFinset_eq_degree] at bound
  rw [F.degree_compl,Fintype.card_coe] at bound
  have bare : ((outsiderSet G v).filter (Bare G y)).card ≤ bareDegree G y :=
    card_le_card (filter_subset_filter _ (subset_univ _))
  unfold markedPrice
  rw [dif_pos hv]
  constructor
  · change 2 * _ + S.card ≤ 2 * _ + ((markedNbrs G y).card - 1 - F.degree e)
    omega
  · intro eq x _ xv no hx
    change 2 * _ + S.card = 2 * _ + ((markedNbrs G y).card - 1 - F.degree e) at eq
    have im := card_image_le (s := Fᶜ.neighborFinset e) (f := Subtype.val)
    rw [SimpleGraph.card_neighborFinset_eq_degree,F.degree_compl,Fintype.card_coe] at im
    have full := eq_of_subset_of_card_le sub (by omega)
    by_contra na
    have bad : x ∈ S := full.symm ▸ mem_image.mpr
      ⟨⟨x,hx⟩,(Fᶜ.mem_neighborFinset _ _).mpr ⟨fun h => xv (congrArg Subtype.val h.symm),na⟩,rfl⟩
    exact no (mem_filter.mp bad).2


theorem low_bare_flip {v y : Fin n} (hy : Bare G v y) : Bare G y v :=
  ⟨hy.1.symm,fun ⟨z,zy,zv⟩ => hy.2 ⟨z,zv,zy⟩⟩

private theorem low_raw_point (v x : Fin n) :
    2 * contactB G v x + contactU G v x ≤
      2 * (((univ.filter (Bare G v)).filter fun y => Bare G y x).card +
        ((markedNbrs G v).filter fun y => Bare G y x).card) +
      ((markedNbrs G v).filter fun y => y ∈ contactUTarget G v x).card := by
  refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) ?_
  · unfold contactB
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro y hy
    obtain ⟨hv,hx⟩ := mem_filter.mp hy
    by_cases b : Bare G v y
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,b⟩,low_bare_flip G hx⟩)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp hv,b⟩,low_bare_flip G hx⟩)
  · rw [contactU_eq_target_card]
    refine card_le_card ?_
    intro y hy
    exact mem_filter.mpr
      ⟨low_marked_flip G (contactU_witness_marked (mem_filter.mp hy).1 (mem_filter.mp hy).2).1,hy⟩

private theorem low_bare_supply (v y : Fin n) (hy : y ∈ univ.filter (Bare G v)) :
    ((outsiderSet G v).filter (Bare G y)).card ≤ bareDegree G y - 1 := by
  have yv := low_bare_flip G (mem_filter.mp hy).2
  have sub : (outsiderSet G v).filter (Bare G y) ⊆ (univ.filter (Bare G y)).erase v := by
    intro x hx
    obtain ⟨ho,hb⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨(mem_filter.mp ho).2.1,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  have bound := card_le_card sub
  rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,yv⟩)] at bound
  exact bound

/-- Count the actual contacts before bounding the fibres in the link. -/
theorem raw_fiber_bound (v : Fin n) :
    (∑ x ∈ coverOutsiders G v, (2 * contactB G v x + contactU G v x)) ≤
      2*(∑ y ∈ univ.filter (Bare G v),(bareDegree G y-1)) +
        ∑ y ∈ markedNbrs G v, (2 * ((outsiderSet G v).filter (Bare G y)).card +
          ((outsiderSet G v).filter fun x => y ∈ contactUTarget G v x).card) := by
  have swap (T : Finset (Fin n)) (p : Fin n → Fin n → Prop) [DecidableRel p] :
      (∑ x ∈ outsiderSet G v, (T.filter fun y => p y x).card) =
        ∑ y ∈ T, ((outsiderSet G v).filter (p y)).card := by
    simp_rw [card_filter]
    exact sum_comm
  rw [cover_outsiders_eq_outsiderSet]
  refine (sum_le_sum (fun x _ => low_raw_point G v x)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,swap _ (Bare G),swap _ (Bare G),
    swap _ (fun y x => y ∈ contactUTarget G v x),mul_add,add_assoc]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ (sum_le_sum (low_bare_supply G v)))
  rw [mul_sum,← sum_add_distrib]

/-- Before clipping each outsider to four units, both kinds of contacts
are still paid for by the same link prices. -/
theorem unclipped_price_bound (v : Fin n) :
    (∑ x ∈ coverOutsiders G v, (2 * contactB G v x + contactU G v x)) ≤
      2*(∑ y ∈ univ.filter (Bare G v),(bareDegree G y-1)) +
        ∑ y ∈ markedNbrs G v, markedPrice G X y v :=
  (raw_fiber_bound G v).trans (Nat.add_le_add_left
    (sum_le_sum (fun y hy => (marked_fiber_bound G X v y hy).1)) _)

theorem low_price_bound (v : Fin n) :
    (∑ x ∈ coverOutsiders G v,contactLambda2 G v x) ≤
      2*(∑ y ∈ univ.filter (Bare G v),(bareDegree G y-1)) +
        ∑ y ∈ markedNbrs G v, markedPrice G X y v :=
  (sum_le_sum (fun x _ => contactLambda2_le (G := G) v x)).trans
    (unclipped_price_bound G X v)

#print axioms unclipped_price_bound
#print axioms low_price_bound
end Erdos151.Order67.G11
