import Order67ThirteenHighElevenTenExtra
import Order67Generalisation13RankTwelveExcluded

/-! Complementary pairs among the nine exterior highs of a four-high maximum. -/
namespace Erdos151.Order67.FourHigh
open Finset SimpleGraph G13
open scoped Classical
variable {G : Graph} {H I : Finset (Fin 67)} {x w : Fin 67}

theorem row_subset (ind : G.IsIndepSet I) (hx : x∈I) :
    H.filter (Bare G x) ⊆ H \ I := by
  intro y hy
  obtain ⟨h,b⟩ := mem_filter.mp hy
  exact mem_sdiff.mpr ⟨h,fun yi => ind hx yi b.1.ne b.1⟩

theorem adjacent_complementary (four : I.card=4)
    (two : ∀ z∈H \ I, bareContacts G I z=2)
    {y z} (hy : y∈H \ I) (hz : z∈H \ I) (yz : Bare G y z) (hw : w∈I) :
    Bare G w z ↔ ¬Bare G w y := by
  let Y := I.filter (Bare G y)
  let Z := I.filter (Bare G z)
  have dis : Disjoint Y Z := Finset.disjoint_left.mpr fun i hi hj =>
    yz.2 ⟨i,(mem_filter.mp hi).2.1.symm,(mem_filter.mp hj).2.1.symm⟩
  have eq : Y∪Z=I := by
    apply eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint dis,four]
    exact le_of_eq (by change 4=bareContacts G I y+bareContacts G I z; rw [two y hy,two z hz])
  constructor
  · exact fun wz wy => yz.2 ⟨w,wy.1,wz.1⟩
  · intro no
    have m : w∈Y∪Z := eq.symm ▸ hw
    exact bare_symm (mem_filter.mp ((mem_union.mp m).resolve_left (fun h => no (bare_symm (mem_filter.mp h).2)))).2

theorem complementary_degree_bounds (ind : G.IsIndepSet I) (sub : I⊆H)
    (hH : H.card=13) (four : I.card=4) (two : ∀ z∈H \ I, bareContacts G I z=2)
    (hx : x∈I) (hw : w∈I) (dx : bareContacts G H x=5) (dw : bareContacts G H w=3) :
    let P := H.filter (Bare G x)
    let W := H.filter (Bare G w)
    ∀ y∈P, (y∈W → bareContacts G H y≤3+(P∩W).card) ∧
      (y∉W → bareContacts G H y+(P∩W).card≤5) := by
  intro P W y hy
  let U := H \ I
  have ps : P⊆U := row_subset ind hx
  have ws : W⊆U := row_subset ind hw
  have pc : P.card=5 := dx
  have wc : W.card=3 := dw
  have uc : U.card=9 := by rw [show U=H \ I from rfl,card_sdiff_of_subset sub,hH,four]
  have part := bareContacts_partition (G:=G) (I:=H) (H:=I) y
  rw [inter_eq_right.mpr sub,two y (ps hy)] at part
  have xy := (mem_filter.mp hy).2
  let Y := U.filter (Bare G y)
  have avoid (z) (hz : z∈Y) : z∉P := fun h =>
    (mem_filter.mp hz).2.2 ⟨x,xy.1,(mem_filter.mp h).2.1⟩
  have flip (z) (hz : z∈Y) : z∈W ↔ y∉W := by
    have zh := (mem_sdiff.mp (mem_filter.mp hz).1).1
    have yh := (mem_filter.mp hy).1
    simp only [W,mem_filter,zh,yh,true_and]
    exact adjacent_complementary four two (ps hy) (mem_filter.mp hz).1 (mem_filter.mp hz).2 hw
  have py : Y.card+2=bareContacts G H y := part
  constructor
  · intro h
    have s : Y⊆U \ (P∪W) := fun z hz =>
      mem_sdiff.mpr ⟨(mem_filter.mp hz).1,fun u => (mem_union.mp u).elim (avoid z hz) (fun e => (flip z hz).mp e h)⟩
    have b := card_le_card s
    rw [card_sdiff_of_subset (union_subset ps ws)] at b
    have cap := card_le_card (union_subset ps ws)
    have eq := card_union_add_card_inter P W
    omega
  · intro h
    have s : Y⊆W \ P := fun z hz => mem_sdiff.mpr ⟨(flip z hz).mpr h,avoid z hz⟩
    have b := card_le_card s
    have eq := card_sdiff_add_card_inter W P
    rw [inter_comm W P] at eq
    omega

#print axioms row_subset
#print axioms adjacent_complementary
#print axioms complementary_degree_bounds
end Erdos151.Order67.FourHigh
