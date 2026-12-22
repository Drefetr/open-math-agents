import Order67G11ZeroFloor
import Order67Generalisation13RootInsertion

/-! The degree-eleven argument needs completion only at the root.
This local form survives inserting a new spoke to a low outsider. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {x z : Fin 67}

def Near (G : SimpleGraph (Fin 67)) (x : Fin 67) : Prop :=
  ∀ z, 6 ≤ bareDegree G z → x ≠ z → ¬ G.Adj x z → ∃ y, G.Adj x y ∧ G.Adj z y

private theorem covered (near : Near G x) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13)
    (f : 6 ≤ (full G x).card) (hz : z ∈ Z G x) : (A G x z).Nonempty := by
  by_contra empty
  let F := fun y => (P G x y).filter (Bare G z)
  have step (y) (hy : y ∈ full G x) : 1 ≤ (F y).card := by
    obtain ⟨p,hp,zp,e|⟨a,ha,za,_⟩⟩ := protect pure cap hz hy
    · exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,e⟩⟩
    exact (empty ⟨a,mem_filter.mpr ⟨mem_of_mem_erase ha,za.symm⟩⟩).elim
  have total : (full G x).card ≤ ((full G x).biUnion F).card := by
    rw [count_private G x F (fun _ _ => filter_subset _ _)]
    simpa using sum_le_sum step
  have high : 6 ≤ bareDegree G z := by
    apply (f.trans total).trans
    apply card_le_card
    intro p hp
    obtain ⟨y,_,py⟩ := mem_biUnion.mp hp
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp py).2⟩
  obtain ⟨ne,no⟩ := (mem_filter.mp (mem_filter.mp hz).1).2
  obtain ⟨y,xy,zy⟩ := near z high ne.symm no
  exact empty ⟨y,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,zy.symm⟩⟩

private theorem five_bound
    (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (near : Near G x) (pure : G.degree x = bareDegree G x) (d : G.degree x = 11)
    (small : (Z G x).card ≤ 5) :
    2*(Z G x).card ≤ (∑ y ∈ S G x, m G x y) + 5 := by
  by_contra! bad
  have := full_plus_defect G x
  have all := cost_sum (G:=G) (x:=x)
    (fun z hz => covered near pure cap (by omega) hz)
  have first : ∃ y ∈ S G x, 2*m G x y < cost G x y := by
    by_contra! no
    have high := sum_le_sum no
    rw [← mul_sum] at high
    omega
  obtain ⟨y,hy,err⟩ := first
  obtain ⟨five,my,jy,cy⟩ := exceptional h4 pure cap small hy err
  have second : ∃ a ∈ (S G x).erase y, 2*m G x a < cost G x a := by
    by_contra! no
    have high := sum_le_sum no
    rw [← mul_sum] at high
    rw [← add_sum_erase _ _ hy] at all bad
    omega
  obtain ⟨a,ah,err'⟩ := second
  obtain ⟨ne,ha⟩ := mem_erase.mp ah
  obtain ⟨_,ma,ja,_⟩ := exceptional h4 pure cap small ha err'
  have eq : m G x y + m G x a = ∑ u ∈ S G x, m G x u := by
    rw [← add_sum_erase _ _ hy,← add_sum_erase _ _ ah] at bad ⊢
    omega
  have q := sum_without hy ha ne eq
  rw [card_S] at q
  exact uncovered h4 pure cap d five hy ha ne jy ja my (by omega)

private theorem four_bound
    (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (near : Near G x) (pure : G.degree x = bareDegree G x) (d : G.degree x = 11)
    (small : (Z G x).card ≤ 5) :
    2*(Z G x).card ≤ (∑ y ∈ S G x, m G x y) + 4 := by
  by_contra! bad
  have := full_plus_defect G x
  have touch : ∀ z ∈ Z G x, (A G x z).Nonempty :=
    fun _ hz => covered near pure cap (by omega) hz
  have lb := Small.cost_sum touch
  by_cases h : Small.Regular G x
  · have hi := sum_le_sum h
    rw [← mul_sum] at hi
    exact Small.Five.impossible ⟨h4,cap,pure,d,by omega,by omega,touch⟩
  unfold Small.Regular at h
  push Not at h
  obtain ⟨y,hy,err⟩ := h
  obtain ⟨five,_,_,_⟩ := Small.exceptional h4 pure cap small hy err
  have main : (∑ y ∈ S G x, m G x y) = 5 := by
    have lo := five_bound h4 cap near pure d small
    omega
  exact Small.Five.impossible ⟨h4,cap,pure,d,five,main,touch⟩

theorem eleven_near (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (near : Near G x) (pure : G.degree x = bareDegree G x) (d : G.degree x = 11) :
    146 ≤ ∑ z ∈ outsiderSet G x, contactLambda2 G x z := by
  have num : (outsiderSet G x).card = 55 := by
    have eq : outsiderSet G x = univ \ insert x (G.neighborFinset x) := by
      ext z
      simp [outsiderSet]
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,d]
  have total : (∑ y ∈ S G x, m G x y) + (∑ y ∈ S G x, (P G x y).card) = 33 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _y ∈ S G x, r G x :=
        sum_congr rfl fun _ hy => Nat.sub_add_cancel (card_P pure cap hy)
      _ = 33 := by rw [sum_const,smul_eq_mul,card_S,r,d]
  have cost : 2*(Z G x).card ≤ (∑ y ∈ S G x, m G x y) + 4 := by
    by_cases small : (Z G x).card ≤ 5
    · exact four_bound h4 cap near pure d small
    · exact large_defect h4 cap pure d (by omega)
  have := lambda_lower G x
  omega


#print axioms eleven_near
end Erdos151.Order67.G11.PureAnchor.Ten
