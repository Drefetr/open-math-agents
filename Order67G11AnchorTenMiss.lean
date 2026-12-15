import Order67G11AnchorTenFour
import Order67G11AnchorTenWeight

/-! If five groups are full, every uncovered outsider has used all
of its bare neighbours on private contacts. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G12
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z a b c u v : Fin 67}


noncomputable def misses (G : SimpleGraph (Fin 67)) (x : Fin 67) :=
  (Z G x).filter fun z => ¬(A G x z).Nonempty

theorem low_outside (spare : Spare G) (pure : G.degree x = bareDegree G x)
    (d : 6 ≤ G.degree x) (hz : z ∈ misses G x) : bareDegree G z ≤ 5 := by
  obtain ⟨mem,none⟩ := mem_filter.mp hz
  obtain ⟨ne,no⟩ := (mem_filter.mp (mem_filter.mp mem).1).2
  by_contra! high
  obtain ⟨p,xp,zp⟩ := spare x z (pure ▸ d) high ne.symm no
  exact none ⟨p,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr xp,zp.symm⟩⟩

theorem bare_misses (cap : ∀ U, Safe G U → U.card ≤ 13) (spare : Spare G)
    (pure : G.degree x = bareDegree G x) (d : 6 ≤ G.degree x) (hz : z ∈ misses G x) :
    (full G x).card + ((Z G x).filter (Bare G z)).card ≤ 5 := by
  let F := fun y => (P G x y).filter (Bare G z)
  obtain ⟨mem,none⟩ := mem_filter.mp hz
  have step (y) (hy : y ∈ full G x) : 1 ≤ (F y).card := by
    obtain ⟨p,hp,zp,e|⟨a,ha,za,_⟩⟩ := protect pure cap mem hy
    · exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,e⟩⟩
    exact (none ⟨a,mem_filter.mpr ⟨mem_of_mem_erase ha,za.symm⟩⟩).elim
  have total : (full G x).card ≤ ((full G x).biUnion F).card := by
    rw [count_private G x F (fun _ _ => filter_subset _ _)]
    simpa using sum_le_sum step
  have dis : Disjoint ((full G x).biUnion F) ((Z G x).filter (Bare G z)) := by
    refine disjoint_left.mpr ?_
    intro p hp h
    obtain ⟨y,hy,py⟩ := mem_biUnion.mp hp
    exact disjoint_left.mp (P_disjoint_Z (mem_filter.mp hy).1)
      (mem_filter.mp py).1 (mem_filter.mp h).1
  refine le_trans (Nat.add_le_add_right total _) ?_
  rw [← card_union_of_disjoint dis]
  apply le_trans _ (low_outside spare pure d hz)
  apply card_le_card
  intro p hp
  rcases mem_union.mp hp with h|h
  · obtain ⟨_,_,py⟩ := mem_biUnion.mp h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp py).2⟩
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩

theorem misses_three (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (f : 5 ≤ (full G x).card) (big : 5 ≤ (Z G x).card) : (misses G x).card ≤ 3 := by
  by_contra! four
  have ms : misses G x ⊆ Z G x := filter_subset _ _
  obtain ⟨T,sub,eq⟩ := exists_subset_card_eq (show 4 ≤ (misses G x).card from four)
  obtain ⟨p,hp,out⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < (Z G x).card by omega)
  have sz : 5 ≤ (insert p T).card := by rw [card_insert_of_notMem out]; omega
  obtain ⟨U,subU,size,free⟩ := five_four h4 sz
  have uz := subU.trans (insert_subset hp (sub.trans ms))
  have no {z w} (hz : z ∈ T) (hw : w ∈ Z G x) : ¬ Bare G z w := by
    intro e
    have := bare_misses cap spare pure (by omega) (sub hz)
    have pos : 0 < ((Z G x).filter (Bare G z)).card := card_pos.mpr
      ⟨w,mem_filter.mpr ⟨hw,e⟩⟩
    omega
  have marked : ∀ u ∈ U, ∀ v ∈ U, ¬ Bare G u v := by
    intro u hu v hv e
    rcases mem_insert.mp (subU hu) with u'|t
    · rcases mem_insert.mp (subU hv) with v'|s
      · exact e.1.ne (u'.trans v'.symm)
      exact no s (uz hu) ⟨e.1.symm,fun ⟨w,a,b⟩ => e.2 ⟨w,b,a⟩⟩
    exact no t (uz hv) e
  obtain ⟨y,hy,u,hu,v,hv,e,ju,jv⟩ := support_Z pure cap uz (by rw [r,d]; exact size) free marked
  have alone {z} (hz : z ∈ U) (jz : z ∈ J G x y) : z = p :=
    (mem_insert.mp (subU hz)).resolve_right fun ht =>
      (mem_filter.mp (sub ht)).2 ⟨y,Erdos151.Order67.G11.PureAnchor.Small.mem_A hy jz⟩
  exact e.ne ((alone hu ju).trans (alone hv jv).symm)

#print axioms bare_misses
#print axioms misses_three
end Erdos151.Order67.G11.PureAnchor.Ten
