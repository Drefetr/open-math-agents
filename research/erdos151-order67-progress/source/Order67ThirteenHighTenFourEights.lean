import Order67ThirteenHighTenNineCostlyTriple

/-! Two selected nines at the omitted vertex require four distinct grade-eight neighbours. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (spokes)
open scoped Classical
variable {G : Graph} {H P Z : Finset (Fin 67)} {x w : Fin 67}

theorem omitted_cost (c : ManyHigh.Context G H) (ha : G.indepNum=10)
    (lo : 4≤bareContacts G H w) (hi : bareContacts G H w≤5)
    (adj : ∀ v∈H, Bare G w v → bareDegree G v≤9) :
    1≤15-(bareDegree G w+spokes G H w) := by
  have cap := (bare_degree_le_independence_number G w).trans_eq ha
  have := ManyHigh.bare_row_cut (G:=G) (H:=H) w
  by_cases h : bareDegree G w=10
  · have large := RankTenJoint.grade_ten_bare_high_grade_sum c ha h
    have small := sum_le_sum (s:=H.filter (Bare G w))
      (fun v hv => adj v (mem_filter.mp hv).1 (mem_filter.mp hv).2)
    rw [sum_const,smul_eq_mul] at small
    change (∑ v∈H.filter (Bare G w),bareDegree G v)≤bareContacts G H w*9 at small
    omega
  omega

theorem four_eights (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (xh : x∈H) (wh : w∈H) (wp : w∉P)
    (ph : P⊆H) (px : ∀ v∈P, Bare G x v) (zh : Z⊆H) (zx : x∉Z) (zc : Z.card=2)
    (cost : 1≤15-(bareDegree G w+spokes G H w))
    (nine : ∀ z∈Z, Bare G z w ∧ bareDegree G z=9 ∧ bareContacts G H z=3 ∧ 2≤bareContacts G P z)
    (rows : ∀ z∈Z, ∀ v∈P, Bare G z v → bareContacts G H v=2 ∧ bareDegree G v≤8) :
    4≤(P.filter fun v => bareContacts G H v=2 ∧ 8≤bareDegree G v).card := by
  let R := P.filter fun v => bareContacts G H v=2 ∧ 8≤bareDegree G v
  have send (z) (hz : z∈Z) : 2≤bareContacts G R z := by
    obtain ⟨zw,gz,dz,n⟩ := nine z hz
    apply n.trans
    apply card_le_card
    intro a haP
    obtain ⟨ap,za⟩ := mem_filter.mp haP
    obtain ⟨da,ga⟩ := rows z hz a ap za
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨ap,da,?_⟩,za⟩
    by_contra! seven
    have pos : 0<((P.filter (Bare G z)).erase a).card := by
      rw [card_erase_of_mem haP]
      unfold bareContacts at n
      omega
    obtain ⟨b,hb⟩ := card_pos.mp pos
    obtain ⟨ba,bm⟩ := mem_erase.mp hb
    obtain ⟨bp,zb⟩ := mem_filter.mp bm
    obtain ⟨db,gb⟩ := rows z hz b bp zb
    exact nine_costly_triple c hH ha cut (zh hz) gz dz (ph ap) (ph bp) (by omega) gb za zb
      ba.symm da.ge db.ge wh zw (fun h => wp (h.symm ▸ ap)) (fun h => wp (h.symm ▸ bp)) cost
  have recv (v) (hv : v∈R) : bareContacts G Z v≤1 := by
    obtain ⟨vp,dv,_⟩ := mem_filter.mp hv
    have sub : insert x (Z.filter (Bare G v))⊆H.filter (Bare G v) :=
      insert_subset (mem_filter.mpr ⟨xh,bare_symm (px v vp)⟩) (filter_subset_filter _ zh)
    have r := card_le_card sub
    rw [card_insert_of_notMem (by simp [zx])] at r
    unfold bareContacts at dv ⊢
    omega
  have a := sum_le_sum send
  have b := sum_le_sum recv
  rw [sum_const,smul_eq_mul,zc,sum_bareContacts_comm] at a
  rw [sum_const,smul_eq_mul,mul_one] at b
  exact a.trans b

#print axioms omitted_cost
#print axioms four_eights
end Erdos151.Order67.TenSlack
