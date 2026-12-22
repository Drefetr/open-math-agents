import Order67G11TransferClip
import Order67G11AnchorRoot
import Order67G11ElevenRootSmall
import Order67G11ElevenRootSix

/-! Only low outsiders can gain clipped charge after a spoke insertion.
A high outsider already pays four, including the vertex deleted by the spoke. -/
namespace Erdos151.Order67.G11.Frontier.Transfer
open Finset SimpleGraph G12 PureAnchor
open scoped Classical

variable {G F : SimpleGraph (Fin 67)} {x z : Fin 67}

private noncomputable def clippedFee (G : SimpleGraph (Fin 67)) (x v : Fin 67) :=
  contactLambda2 G x v + (if v ∈ highSet G then 4-contactLambda2 G x v else 0)

private theorem total (G : SimpleGraph (Fin 67)) (x : Fin 67) :
    (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x =
      ∑ v ∈ outsiderSet G x, clippedFee G x v := by
  simp only [clippedFee,sum_add_distrib,← sum_filter,filter_mem_eq_inter,clipSlack]

private theorem step (fp : F.degree x = bareDegree F x)
    (nbr : F.neighborFinset x = insert z (G.neighborFinset x))
    (v) (hv : v ∈ outsiderSet F x)
    (back : ∀ v ∈ outsiderSet F x, ∀ a, Bare F v a → Bare G v a) :
    clippedFee F x v ≤ clippedFee G x v +
      (if Bare G z v ∧ v ∉ highSet G then 2 else 0) := by
  have raw : contactLambda2 F x v ≤ contactLambda2 G x v + (if Bare G z v then 2 else 0) := by
    have bound : ((G.neighborFinset x).filter (Bare F v)).card ≤ contactB G x v := by
      apply card_le_card
      intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1,back v hv a (mem_filter.mp ha).2⟩
    rw [Ten.pure_cost fp]
    unfold contactLambda2
    unfold contactB at *
    rw [nbr,filter_insert]
    split
    next e =>
      have h := back v hv z e
      have flip : Bare G z v := ⟨h.1.symm,fun ⟨w,p,q⟩ => h.2 ⟨w,q,p⟩⟩
      rw [if_pos flip]
      have := card_insert_le z ((G.neighborFinset x).filter (Bare F v))
      omega
    split <;> omega
  unfold clippedFee
  by_cases high : v ∈ highSet G
  · have := contactLambda2_le_four (G:=F) x v
    split_ifs <;> omega
  have low : v ∉ highSet F := by
    intro hi
    apply high
    refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans (card_le_card ?_)⟩
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _,back v hv u (mem_filter.mp hu).2⟩
  simp only [high,low,if_false,not_false_eq_true,and_true,add_zero]
  exact raw

private theorem thin_aux (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (hz : z ∈ outsiderSet G x)
    (none : ¬ ∃ y, G.Adj x y ∧ G.Adj z y) :
    ∃ F : SimpleGraph (Fin 67), F.CliqueFree 4 ∧ (∀ U, Safe F U → U.card ≤ 13) ∧
      F.degree x = bareDegree F x ∧ F.degree x = G.degree x + 1 ∧
      (∑ v ∈ outsiderSet F x, contactLambda2 F x v) + clipSlack F x ≤
        (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x + (if bareDegree G z < 6 then 10 else 16) := by
  obtain ⟨_,zx,xz⟩ := mem_filter.mp hz
  obtain ⟨F,hF,safe,keep,new,adj⟩ := add_bare_edge_with_adjacencies h4 zx.symm xz none
  have sub : G ≤ F := fun a b h => (adj a b).mpr (Or.inl h)
  have capF (U) (h : Safe F U) := cap U (safe U h)
  have nbr : F.neighborFinset x = insert z (G.neighborFinset x) := by
    ext u
    simp [adj,zx.symm,or_comm]
  have deg : F.degree x = G.degree x + 1 := by
    rw [← F.card_neighborFinset_eq_degree,nbr,card_insert_of_notMem
      (fun h => xz ((G.mem_neighborFinset _ _).mp h)),G.card_neighborFinset_eq_degree]
  have fp : F.degree x = bareDegree F x := by
    rw [bareDegree_eq_neighborFilter,← F.card_neighborFinset_eq_degree]
    congr 1
    symm
    apply filter_eq_self.mpr
    intro u hu
    rw [nbr] at hu
    exact (mem_insert.mp hu).elim (fun eq => eq.symm ▸ new) (fun h => keep _ _ (spoke pure h))
  refine ⟨F,hF,capF,fp,deg,?_⟩
  have out : outsiderSet F x ⊆ outsiderSet G x := by
    intro v hv
    obtain ⟨mem,vx,no⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem,vx,fun e => no (sub e)⟩
  have gone : z ∉ outsiderSet F x := fun h => (mem_filter.mp h).2.2 new.1
  have back (v) (hv : v ∈ outsiderSet F x) (a) (e : Bare F v a) : Bare G v a := by
    have vx := (mem_filter.mp hv).2.1
    have vz : v ≠ z := by rintro rfl; exact gone hv
    have old := (adj v a).mp e.1
    refine ⟨old.resolve_right (fun h => h.elim (fun p => vx p.1) (fun p => vz p.1)),?_⟩
    rintro ⟨w,p,q⟩
    exact e.2 ⟨w,sub p,sub q⟩
  rw [total,total]
  have sub' : insert z (outsiderSet F x) ⊆ outsiderSet G x := insert_subset hz out
  have covered := sum_le_sum_of_subset (f := clippedFee G x) sub'
  rw [sum_insert gone] at covered
  have bound := sum_le_sum (s := outsiderSet F x) (fun v hv => step fp nbr v hv back)
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at bound
  let A := (outsiderSet F x).filter (fun u => Bare G z u ∧ u ∉ highSet G)
  let B := (highSet G).filter (Bare G z)
  have dis : Disjoint A B := Finset.disjoint_left.mpr
    fun _ a b => (mem_filter.mp a).2.2 (mem_filter.mp b).1
  have le : A.card + highBareContacts G z ≤ bareDegree G z := by
    change A.card + B.card ≤ _
    rw [← card_union_of_disjoint dis]
    apply card_le_card
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _, (mem_union.mp hu).elim
      (fun a => (mem_filter.mp a).2.1) (fun b => (mem_filter.mp b).2)⟩
  change _ ≤ _ + A.card*2 at bound
  split
  · omega
  by_cases hi : 6 ≤ bareDegree G z
  · have paid : 4 ≤ clippedFee G x z := by
      rw [clippedFee,if_pos (show z ∈ highSet G from mem_filter.mpr ⟨mem_univ _,hi⟩)]
      omega
    let X := Classical.choice (Generalisation12.Luna.shared_root_exists G z 13 h4 cap)
    have := (retained_anchor_limits h4 cap X).1
    omega
  omega

theorem thin_spoke (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (hz : z ∈ outsiderSet G x)
    (none : ¬ ∃ y, G.Adj x y ∧ G.Adj z y) :
    ∃ F : SimpleGraph (Fin 67), F.CliqueFree 4 ∧ (∀ U, Safe F U → U.card ≤ 13) ∧
      F.degree x = bareDegree F x ∧ F.degree x = G.degree x + 1 ∧
      (∑ v ∈ outsiderSet F x, contactLambda2 F x v) + clipSlack F x ≤
        (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x + 16 := by
  obtain ⟨F,hF,cF,pf,df,le⟩ := thin_aux h4 cap pure hz none
  refine ⟨F,hF,cF,pf,df,?_⟩
  split at le <;> omega

theorem low_eleven (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 11)
    (hz : z ∈ outsiderSet G x) (miss : ¬∃ y, G.Adj x y ∧ G.Adj z y) (low : bareDegree G z < 6) :
    156 ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x := by
  obtain ⟨F,hF,cF,pf,df,le⟩ := thin_aux h4 cap pure hz miss
  rw [if_pos low] at le
  have := clipped12 hF cF pf (by omega)
  omega

theorem low_twelve (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 12)
    (hz : z ∈ outsiderSet G x) (miss : ¬∃ y, G.Adj x y ∧ G.Adj z y) (low : bareDegree G z < 6) :
    176 ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x := by
  obtain ⟨F,hF,cF,pf,df,le⟩ := thin_aux h4 cap pure hz miss
  rw [if_pos low] at le
  have lb := strongContactFloor_le_lambdaSum F x hF cF
  rw [cover_outsiders_eq_outsiderSet,← pf,df,d] at lb
  change 186 ≤ _ at lb
  omega

theorem stronger_eleven (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 11) (t : highBareContacts G x ≤ 6) :
    148 ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x := by
  by_cases near : Ten.Near G x
  · obtain ⟨J,hJ,cJ,sp,pj,dj,tj,le⟩ := near_completion h4 cap near pure
    apply le_trans _ le
    by_cases small : (Z J x).card ≤ 5
    · exact Eleven.small_clipped hJ cJ sp pj (dj.trans d) (by omega) small
    exact (Eleven.large_contact hJ cJ sp pj (dj.trans d) (by omega)).trans (Nat.le_add_right _ _)
  unfold Ten.Near at near
  push Not at near
  obtain ⟨z,_,ne,no,miss⟩ := near
  obtain ⟨F,hF,cF,pf,df,le⟩ := thin_spoke h4 cap pure
    (z:=z) (mem_filter.mpr ⟨mem_univ _,ne.symm,no⟩) (fun ⟨y,i,j⟩ => miss y i j)
  have := clipped12 hF cF pf (by omega)
  omega

theorem missing_ten (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (hz : z ∈ outsiderSet G x) (miss : ¬∃ y, G.Adj x y ∧ G.Adj z y) :
    130 ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x := by
  obtain ⟨F,hF,cF,pf,df,le⟩ := thin_spoke h4 cap pure hz miss
  have := clipped11 hF cF pf (by omega)
  omega

#print axioms stronger_eleven
#print axioms missing_ten
end Erdos151.Order67.G11.Frontier.Transfer
