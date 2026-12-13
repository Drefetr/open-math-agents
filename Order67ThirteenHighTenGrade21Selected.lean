import Order67ThirteenHighTenGrade23Selected
import Order67ThirteenHighTenExteriorTwentyThree

/-! At excess six all three new highs meet the omitted vertex. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 RankTenJoint
open ManyHigh (bareRow)
open ElevenSlack (excess)
open scoped Classical
variable {G : Graph} {H P K T : Finset (Fin 67)} {x w : Fin 67}

theorem exterior_two (hP : P=H.filter (Bare G x)) (dx : bareContacts G H x=8)
    (xh : x∈H) (he : bareHighExcess G H (bareRow G x)≤6) :
    ∀ z∈H \ P, z≠x → bareContacts G P z≤2 := by
  intro z hz ne
  have eq : bareRow G x∩H=P := by ext y; simp [hP,bareRow,and_comm]
  unfold bareHighExcess at he
  rw [eq] at he
  have sub : ({x,z} : Finset (Fin 67))⊆H \ bareRow G x := by
    refine insert_subset (mem_sdiff.mpr ⟨xh,fun h => (mem_filter.mp h).2.1.ne rfl⟩) ?_
    obtain ⟨zh,zp⟩ := mem_sdiff.mp hz
    exact singleton_subset_iff.mpr (mem_sdiff.mpr ⟨zh,fun h => zp (by rw [←eq]; exact mem_inter.mpr ⟨h,zh⟩)⟩)
  have pay := sum_le_sum_of_subset (f:=fun v => bareContacts G P v-2) sub
  have px : bareContacts G P x=8 := by
    unfold bareContacts
    rw [filter_eq_self.mpr (show ∀ y∈P,Bare G x y by rw [hP]; exact fun y hy => (mem_filter.mp hy).2),hP]
    exact dx
  rw [sum_insert (by simp [ne.symm]),sum_singleton,px] at pay
  omega

theorem selected_star (hP : P=H.filter (Bare G x)) (dx : bareContacts G H x=8)
    (xh : x∈H) (he : bareHighExcess G H (bareRow G x)≤6)
    (cov : H \ P=insert w K) (hx : x∈K) (kc : K.card=4) (ki : G.IsIndepSet K)
    (x4 : 4≤excess G T)
    (lb : 23+excess G T≤∑ v∈K.erase x,bareDegree G v)
    (ub : 2*(∑ v∈K.erase x,bareDegree G v)≤45+∑ v∈K.erase x,bareContacts G H v)
    (budget : ∀ v∈K.erase x,2*bareDegree G v≤15+bareContacts G H v) :
    excess G T=4 ∧ ∀ v∈K.erase x,
      bareDegree G v=9 ∧ bareContacts G P v=2 ∧ bareContacts G H v=3 ∧ Bare G v w := by
  let A := K.erase x
  have n : A.card=3 := by unfold A; rw [card_erase_of_mem hx,kc]
  have split (v) (hv : v∈A) :
      bareContacts G P v≤2 ∧ bareContacts G H v≤bareContacts G P v+1 ∧
        (¬Bare G v w → bareContacts G H v≤bareContacts G P v) := by
    obtain ⟨ne,vk⟩ := mem_erase.mp hv
    have vp : v∈H \ P := by rw [cov]; exact mem_insert_of_mem vk
    have cover (z) (hz : z∈H.filter (Bare G v)) : z∈P.filter (Bare G v) ∨ (z=w ∧ Bare G v w) := by
      obtain ⟨zh,vz⟩ := mem_filter.mp hz
      by_cases zp : z∈P
      · exact Or.inl (mem_filter.mpr ⟨zp,vz⟩)
      have m := mem_sdiff.mpr ⟨zh,zp⟩
      rw [cov,mem_insert] at m
      rcases m with rfl|zk
      · exact Or.inr ⟨rfl,vz⟩
      · exact (ki vk zk vz.1.ne vz.1).elim
    refine ⟨exterior_two hP dx xh he v vp ne,?_,?_⟩
    · have sub : H.filter (Bare G v)⊆insert w (P.filter (Bare G v)) := by
        intro z hz
        exact mem_insert.mpr ((cover z hz).elim Or.inr (fun h => Or.inl h.1))
      exact (card_le_card sub).trans (card_insert_le _ _)
    · intro no
      exact card_le_card fun z hz => (cover z hz).resolve_right (fun h => no h.2)
  have pt (v) (hv : v∈A) : bareContacts G H v≤3 := by
    obtain ⟨a,b,_⟩ := split v hv
    omega
  have cap (v) (hv : v∈A) : bareDegree G v≤9 := by
    have := budget v hv
    have := pt v hv
    omega
  have all := sum_le_sum pt
  rw [sum_const,smul_eq_mul,n] at all
  change 23+excess G T≤∑ v∈A,bareDegree G v at lb
  change 2*(∑ v∈A,bareDegree G v)≤45+∑ v∈A,bareContacts G H v at ub
  refine ⟨by omega,?_⟩
  intro v hv
  have a := sum_le_sum (s:=A.erase v) (fun z hz => pt z (mem_erase.mp hz).2)
  have b := sum_le_sum (s:=A.erase v) (fun z hz => cap z (mem_erase.mp hz).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hv,n] at a b
  have := sum_erase_add A (bareDegree G) hv
  have := sum_erase_add A (bareContacts G H) hv
  have := cap v hv
  obtain ⟨l,r,h⟩ := split v hv
  exact ⟨by omega,by omega,by omega,by by_contra no; have := h no; omega⟩

#print axioms exterior_two
#print axioms selected_star
end Erdos151.Order67.TenSlack
