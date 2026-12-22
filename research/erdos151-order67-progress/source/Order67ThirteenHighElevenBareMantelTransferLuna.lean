import Order67ThirteenHighElevenMantelLuna
import Order67BarePacking

/-! Transfer of the no-leaf Mantel count to the original bare relation on H. -/

namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

private theorem bareRelationSymm {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z,hzx,hzy⟩ => h.2 ⟨z,hzy,hzx⟩⟩

def bareHighGraph (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) :
    SimpleGraph {x : Fin 67 // x ∈ H} := by
  classical
  exact {
    Adj := fun x y => Bare G x.1 y.1
    symm := ⟨fun x y h => bareRelationSymm h⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩
  }

private theorem bareHighGraph_triangleFree
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} :
    (bareHighGraph G H).CliqueFree 3 := by
  classical
  intro T hT
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := (bareHighGraph G H).is3Clique_iff.mp hT
  exact hab.2 ⟨c.1, (hac.1).symm, (hbc.1).symm⟩

private theorem bareHighGraph_degree
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (x : {x : Fin 67 // x ∈ H}) :
    (bareHighGraph G H).degree x = bareContacts G H x.1 := by
  classical
  let F := bareHighGraph G H
  rw [← F.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun y _ => y.1)
  · intro y hy
    exact mem_filter.mpr ⟨y.2,(F.mem_neighborFinset x y).mp hy⟩
  · intro y _ z _ h
    exact Subtype.ext h
  · intro y hy
    obtain ⟨hyH,hyBare⟩ := mem_filter.mp hy
    refine ⟨⟨y,hyH⟩,(F.mem_neighborFinset x ⟨y,hyH⟩).mpr hyBare,rfl⟩

/-- Actual high-graph input to the Mantel count. `P0` is the set of hubs and
`Q0=H\P0`; the one-cross-edge and exceptional degree facts are precisely the
no-leaf row-profile information. -/
theorem rank_eleven_bare_no_leaf_mantel_transfer
    {G : SimpleGraph (Fin 67)} {H P0 : Finset (Fin 67)}
    (hH : H.card = 13) (hP0 : P0 ⊆ H) (hP : 6 ≤ P0.card)
    (hNoLeafCross : ∀ p ∈ P0, bareContacts G (H \ P0) p = 1)
    (hQdegree : ∀ q ∈ H \ P0, 4 ≤ bareContacts G H q)
    (q₁ q₂ : Fin 67) (hq₁ : q₁ ∈ H \ P0) (hq₂ : q₂ ∈ H \ P0)
    (hne : q₁ ≠ q₂)
    (hd₁ : 5 ≤ bareContacts G H q₁) (hd₂ : 5 ≤ bareContacts G H q₂) :
    (H.attach \ H.attach.filter (fun x => x.1 ∈ P0)).card = 2 ∨
    ((H.attach \ H.attach.filter (fun x => x.1 ∈ P0)).card = 3 ∧
      (((bareHighGraph G H).induce
        (((H.attach \ (H.attach.filter (fun x => x.1 ∈ P0))) : Finset {x : Fin 67 // x ∈ H}) : Set _)).edgeFinset.card = 2)) ∨
    ((H.attach \ H.attach.filter (fun x => x.1 ∈ P0)).card = 7 ∧
      (((bareHighGraph G H).induce
        (((H.attach \ (H.attach.filter (fun x => x.1 ∈ P0))) : Finset {x : Fin 67 // x ∈ H}) : Set _)).edgeFinset.card = 12)) := by
  classical
  let F := bareHighGraph G H
  let P : Finset {x : Fin 67 // x ∈ H} := H.attach.filter (fun x => x.1 ∈ P0)
  let Q : Finset {x : Fin 67 // x ∈ H} := H.attach \ P
  have hPcard : P.card = P0.card := by
    apply Finset.card_bij (fun x _ => x.1)
    · intro x hx
      exact (mem_filter.mp hx).2
    · intro x _ y _ h
      exact Subtype.ext h
    · intro x hx
      refine ⟨⟨x,hP0 hx⟩,mem_filter.mpr ⟨mem_attach _ _,hx⟩,rfl⟩
  have hQmem (x : {x : Fin 67 // x ∈ H}) : x ∈ Q ↔ x.1 ∈ H \ P0 := by
    simp [Q,P,mem_sdiff]
  have hPart : P ∪ Q = Finset.univ := by
    ext x
    simp [P,Q]
  have hDisj : Disjoint P Q := disjoint_sdiff_self_right
  have hSize : P.card + Q.card = 13 := by
    have hsub : P ⊆ H.attach := filter_subset _ _
    have hCard : Q.card + P.card = (H.attach).card := by
      simpa [Q] using Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_attach, hH] at hCard
    omega
  have hCross : ∀ p ∈ P, (Q.filter (F.Adj p)).card = 1 := by
    intro p hp
    have hp0 : p.1 ∈ P0 := (mem_filter.mp hp).2
    have hCard : (Q.filter (F.Adj p)).card =
        ((H \ P0).filter (Bare G p.1)).card := by
      apply Finset.card_bij (fun x _ => x.1)
      · intro x hx
        exact mem_filter.mpr ⟨(hQmem x).mp (mem_filter.mp hx).1,
          (mem_filter.mp hx).2⟩
      · intro x _ y _ h
        exact Subtype.ext h
      · intro x hx
        obtain ⟨hxQ,hxBare⟩ := mem_filter.mp hx
        have hxH := (mem_sdiff.mp hxQ).1
        refine ⟨⟨x,hxH⟩,mem_filter.mpr ⟨(hQmem ⟨x,hxH⟩).mpr hxQ,hxBare⟩,rfl⟩
    simpa [bareContacts] using (hCard.trans (hNoLeafCross p hp0))
  have hQmin : ∀ q ∈ Q, 4 ≤ F.degree q := by
    intro q hq
    rw [bareHighGraph_degree]
    exact hQdegree q.1 ((hQmem q).mp hq)
  have hq₁' : (⟨q₁, (mem_sdiff.mp hq₁).1⟩ : {x : Fin 67 // x ∈ H}) ∈ Q :=
    (hQmem ⟨q₁,(mem_sdiff.mp hq₁).1⟩).mpr hq₁
  have hq₂' : (⟨q₂, (mem_sdiff.mp hq₂).1⟩ : {x : Fin 67 // x ∈ H}) ∈ Q :=
    (hQmem ⟨q₂,(mem_sdiff.mp hq₂).1⟩).mpr hq₂
  have hne' : (⟨q₁,(mem_sdiff.mp hq₁).1⟩ : {x : Fin 67 // x ∈ H}) ≠
      ⟨q₂,(mem_sdiff.mp hq₂).1⟩ := by intro h; exact hne (congrArg Subtype.val h)
  have hd₁' : 5 ≤ F.degree ⟨q₁,(mem_sdiff.mp hq₁).1⟩ := by
    rw [bareHighGraph_degree]
    exact hd₁
  have hd₂' : 5 ≤ F.degree ⟨q₂,(mem_sdiff.mp hq₂).1⟩ := by
    rw [bareHighGraph_degree]
    exact hd₂
  have hPbig : 6 ≤ P.card := by rw [hPcard]; exact hP
  have hQbig : 2 ≤ Q.card := by
    have hpair : ({(⟨q₁,(mem_sdiff.mp hq₁).1⟩ : {x : Fin 67 // x ∈ H}),
        ⟨q₂,(mem_sdiff.mp hq₂).1⟩} : Finset {x : Fin 67 // x ∈ H}) ⊆ Q := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hq₁'
      · exact hq₂'
    have hcard := Finset.card_le_card hpair
    rw [Finset.card_pair hne'] at hcard
    omega
  let e := (F.induce (Q : Set _)).edgeFinset.card
  have hEdges : (F.induce (Q : Set _)).edgeFinset.card = e := rfl
  have hcases := no_leaf_graph_mantel_count_cases F (bareHighGraph_triangleFree)
    P Q e hSize hPbig hQbig hPart hDisj hCross hEdges hQmin
    ⟨q₁,(mem_sdiff.mp hq₁).1⟩ ⟨q₂,(mem_sdiff.mp hq₂).1⟩ hq₁' hq₂' hne' hd₁' hd₂'
  simpa [P,Q,e,F, ← Finset.coe_sdiff] using hcases

#print axioms rank_eleven_bare_no_leaf_mantel_transfer

end Erdos151.Order67
