import Order67G11TenRootWide
import Order67G11TenRootExtra
import Order67G11FrontierInsert

/-! At most one exceptional high private is needed for the clipping bound. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z : Fin 67}

open Erdos151.Order67.G11.Frontier

private theorem low_count (G : SimpleGraph (Fin 67)) (x : Fin 67) :
    2*(outsiderSet G x).card + 2*(outsiderSet G x ∩ highSet G).card ≤
      (∑ z ∈ outsiderSet G x, contactLambda2 G x z) + clipSlack G x + 2*((Z G x) \ highSet G).card := by
  have each (z) (hz : z ∈ outsiderSet G x) :
      2 + (if z ∈ highSet G then 2 else 0) ≤ contactLambda2 G x z +
        (if z ∈ highSet G then 4-contactLambda2 G x z else 0) +
          (if z ∈ Z G x \ highSet G then 2 else 0) := by
    by_cases hi : z ∈ highSet G
    · rw [if_pos hi,if_pos hi]
      omega
    rw [if_neg hi,if_neg hi]
    by_cases zero : z ∈ Z G x \ highSet G
    · rw [if_pos zero]
      omega
    have hit : ∃ a ∈ S G x, Bare G a z := by
      by_contra! no
      exact zero (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hz,no⟩,hi⟩)
    obtain ⟨a,ha,az⟩ := hit
    have pos : 0 < contactB G x z := card_pos.mpr
      ⟨a,mem_filter.mpr ⟨ha,az.1.symm,fun ⟨w,u,v⟩ => az.2 ⟨w,v,u⟩⟩⟩
    unfold contactLambda2
    omega
  have q := sum_le_sum each
  have eq : (outsiderSet G x).filter (· ∈ Z G x \ highSet G) = Z G x \ highSet G := by
    ext z
    exact mem_filter.trans (and_iff_right_of_imp fun h => (mem_filter.mp (mem_sdiff.mp h).1).1)
  simp only [sum_add_distrib,← sum_filter,eq,filter_mem_eq_inter,sum_const,smul_eq_mul] at q
  unfold clipSlack
  omega


theorem menu (r c s : Nat)
    (choice : (r = 4 ∧ c = 126 ∧ s = 35) ∨ (r = 5 ∧ c = 128 ∧ s = 24) ∨
      (r = 6 ∧ c = 128 ∧ s = 20))
    (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (hc : highCount G = 26) :
    s ≤ (∑ z ∈ univ.filter (fun v => bareDegree G v < 6), (G.degree z - 10 - highBareContacts G z)) ∨
    ∀ x, G.degree x = bareDegree G x → G.degree x = 10 → highBareContacts G x ≤ r →
      c ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x := by
  by_cases goal : ∀ x, G.degree x = bareDegree G x → G.degree x = 10 → highBareContacts G x ≤ r →
      c ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x
  · exact Or.inr goal
  left
  push Not at goal
  obtain ⟨x,pure,d,t,low⟩ := goal
  have more : c = 126 → 15 ≤ (Z G x).card := by
    have num : (outsiderSet G x).card = 56 := by
      rw [← cover_outsiders_eq_outsiderSet, coverOutsiders_card,d]
    have := clipped_count G x
    have := pure_out_high pure
    omega

  have loL : 12 ≤ (Z G x \ highSet G).card := by
    have num : (outsiderSet G x).card = 56 := by
      rw [← cover_outsiders_eq_outsiderSet, coverOutsiders_card,d]
    have := low_count G x
    have := pure_out_high pure
    omega
  have lo := loL.trans (card_le_card (show Z G x \ highSet G ⊆ Z G x from sdiff_subset))
  have higher : r ≤ 5 → 13 ≤ (Z G x).card := by
    have num : (outsiderSet G x).card = 56 := by
      rw [← cover_outsiders_eq_outsiderSet, coverOutsiders_card,d]
    have := clipped_count G x
    have := pure_out_high pure
    omega
  have ext : Debit.external G x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨_,out,high,miss⟩ := mem_filter.mp hz
    have zero : z ∈ Z G x := mem_filter.mpr ⟨out,fun y hy b =>
      miss ⟨y,(G.mem_neighborFinset _ _).mp hy,b.1.symm⟩⟩
    have ne : Z G x \ highSet G ⊂ Z G x := by
      refine ⟨sdiff_subset,fun back => (mem_sdiff.mp (back zero)).2 ?_⟩
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    have gt := card_lt_card ne
    have := light_miss h4 cap pure d (by omega) zero miss
    omega
  have floor := Debit.ten_missed h4 cap pure d
  unfold Debit.external at ext
  rw [ext,card_empty] at floor
  have few (v) (ho : v ∈ outsiderSet G x) (single : contactB G x v = 0) : v ∉ highSet G := by
    intro hv
    have sub : 4-contactLambda2 G x v ≤ clipSlack G x :=
      single_le_sum (f:=fun u => 4-contactLambda2 G x u) (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨ho,hv⟩)
    rw [pure_cost pure] at sub
    omega
  have lowZ (z) (hz : z ∈ Z G x) : z ∉ highSet G := by
    refine few z (mem_filter.mp hz).1 ?_
    have eq : contactB G x z = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      fun _ h => (mem_filter.mp hz).2 _ (mem_filter.mp h).1 (low_bare_flip G (mem_filter.mp h).2))
    omega
  have pos (z) (hz : z ∈ Z G x) : 1 ≤ a G x z := by
    by_cases dom : ∃ y, G.Adj x y ∧ G.Adj z y
    · obtain ⟨y,xy,zy⟩ := dom
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,zy.symm⟩⟩
    have b : bareDegree G z < 6 := Nat.lt_of_not_ge (fun h =>
      lowZ z hz (mem_filter.mpr ⟨mem_univ _,h⟩))
    obtain ⟨F,hF,capF,fp,deg,pay⟩ := Debit.insert_spoke h4 cap pure (mem_filter.mp hz).1 dom
    have lower := Debit.eleven_account hF capF fp (by omega)
    unfold Debit.account at pay lower
    rw [show Debit.external G x = ∅ from ext,card_empty] at pay
    omega
  have R : Root G x := ⟨h4,cap,pure,d,pos⟩
  have := R.contact
  let D := (outsiderSet G x ∩ highSet G).filter (fun u => contactB G x u ≤ 1)
  have lim : D.card * 2 ≤ clipSlack G x := by
    calc
      _ = ∑ _ ∈ D, 2 := by simp
      _ ≤ ∑ v ∈ D, (4 - contactLambda2 G x v) := by
        apply sum_le_sum
        intro v hv
        rw [pure_cost pure]
        have := (mem_filter.mp hv).2
        omega
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have priv (y) (_ : y ∈ S G x) (z) (hz : z ∈ P G x y) (high : z ∈ highSet G) : z ∈ D := by
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hz).1,high⟩,?_⟩
    apply le_trans _ (card_singleton y).le
    apply card_le_card
    intro w hw
    exact mem_singleton.mpr ((mem_filter.mp hz).2.2 w (mem_filter.mp hw).1 (low_bare_flip G (mem_filter.mp hw).2))
  have C : Tight G x (if c = 128 ∧ D.card = 0 then 9 else 10) :=
    ⟨R,by split <;> omega,local_of_tested tested⟩
  have lb := C.extra_shortfall lo lowZ D priv (by omega) (by split <;> omega) (by split <;> omega)
  split_ifs at lb <;> omega

theorem boost_five (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (hc : highCount G = 26) :
    24 ≤ (∑ z ∈ univ.filter (fun v => bareDegree G v < 6), (G.degree z - 10 - highBareContacts G z)) ∨
    ∀ x, G.degree x = bareDegree G x → G.degree x = 10 → highBareContacts G x ≤ 5 →
      128 ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x := by
  exact menu 5 128 24 (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) G h4 cap hc

#print axioms boost_five

theorem boost (r : Nat) (hr : r ≤ 5) (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (hc : highCount G = 26) :
    (if r ≤ 4 then 24 else 18) ≤ (∑ z ∈ univ.filter (fun v => bareDegree G v < 6), (G.degree z - 10 - highBareContacts G z)) ∨
    ∀ x, G.degree x = bareDegree G x → G.degree x = 10 → highBareContacts G x ≤ r →
      128 ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x := by
  rcases boost_five G h4 cap hc with many|ok
  · exact Or.inl (le_trans (by split <;> decide : (if r ≤ 4 then 24 else 18) ≤ 24) many)
  exact Or.inr (fun x pure d t => ok x pure d (t.trans hr))

#print axioms boost

end Erdos151.Order67.G11.PureAnchor.Ten
