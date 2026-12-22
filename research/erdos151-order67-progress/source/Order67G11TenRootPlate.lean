import Order67G11TenRootFinish
import Order67G11TenRootClip
import Order67G11TenRootFourteen
import Order67G11SpokePrice
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z : Fin 67}

open Erdos151.Order67.G11.Frontier


theorem with_full_short {g : Nat} (choose : g = 8 ∨ g = 9) (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (lo : 13 ≤ (Z G x).card)
    (extra : (Z G x).card = 13 → g = 8 ∧ 1 ≤ (full G x).card)
    (low : (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x + 2*g < 146) :
    (if g = 8 then 23 else 29) ≤ ∑ z ∈ univ.filter (fun v => bareDegree G v < 6), (G.degree z - 10 - highBareContacts G z) := by
  have pos (z) (hz : z ∈ Z G x) : 1 ≤ a G x z := by
    by_cases dom : ∃ y, G.Adj x y ∧ G.Adj z y
    · obtain ⟨y,xy,zy⟩ := dom
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,zy.symm⟩⟩
    have := Transfer.missing_ten h4 cap pure d (mem_filter.mp hz).1 dom
    omega
  have R : Root G x := ⟨h4,cap,pure,d,pos⟩
  have floor := R.contact_gain
  have loss := R.contact
  let D := (outsiderSet G x ∩ highSet G).filter (fun u => contactB G x u ≤ 1)
  have zero (z) (hz : z ∈ Z G x) : contactB G x z = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
    fun _ h => (mem_filter.mp hz).2 _ (mem_filter.mp h).1 (low_bare_flip G (mem_filter.mp h).2))
  have inD (u) (hu : u ∈ Z G x) (hi : u ∈ highSet G) : u ∈ D :=
    mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hu).1,hi⟩,by rw [zero u hu]; decide⟩
  have sub : Z G x ∩ highSet G ⊆ D := fun {u} h => inD u (mem_inter.mp h).1 (mem_inter.mp h).2
  have each (u) (hu : u ∈ D) :
      2 + (if u ∈ Z G x ∩ highSet G then 2 else 0) ≤ 4-contactLambda2 G x u := by
    rw [pure_cost pure]
    have := (mem_filter.mp hu).2
    split
    next h => rw [zero u (mem_inter.mp h).1]; decide
    omega
  have lim : D.card * 2 + (Z G x ∩ highSet G).card * 2 ≤ clipSlack G x := by
    have s := sum_le_sum each
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul] at s
    exact s.trans (sum_le_sum_of_subset (filter_subset _ _))
  have priv (y) (_ : y ∈ S G x) (z) (hz : z ∈ P G x y) (high : z ∈ highSet G) : z ∈ D := by
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hz).1,high⟩,?_⟩
    apply le_trans _ (card_singleton y).le
    apply card_le_card
    intro w hw
    exact mem_singleton.mpr ((mem_filter.mp hz).2.2 w (mem_filter.mp hw).1 (low_bare_flip G (mem_filter.mp hw).2))
  have C : Tight G x (D.card + (Z G x ∩ highSet G).card + g) :=
    ⟨R,by omega,local_of_tested tested⟩
  exact C.plate_more choose lo extra D inD priv le_rfl (by omega)

theorem fourteen_short {g : Nat} (choose : g = 8 ∨ g = 9) (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (lo : 14 ≤ (Z G x).card)
    (low : (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x + 2*g < 146) :
    (if g = 8 then 23 else 29) ≤ ∑ z ∈ univ.filter (fun v => bareDegree G v < 6), (G.degree z - 10 - highBareContacts G z) :=
  with_full_short choose h4 cap pure d (by omega) (by omega) low

theorem transfer_128 (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (hc : highCount G = 26) (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (tiny : (∑ z ∈ univ.filter (fun v => bareDegree G v < 6), (G.degree z - 10 - highBareContacts G z)) < 29)
    (t : highBareContacts G x ≤ 4) :
    128 ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x := by
  by_contra! bad
  have num : (outsiderSet G x).card = 56 := by
    rw [← cover_outsiders_eq_outsiderSet, coverOutsiders_card,d]
  have := clipped_count G x
  have := pure_out_high pure
  exact tiny.not_ge (fourteen_short (g:=9) (by decide) h4 cap pure d (by omega) (by omega))

#print axioms fourteen_short
#print axioms transfer_128
end Erdos151.Order67.G11.PureAnchor.Ten
