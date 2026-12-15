import Order67G11ElevenRootSmallRepair

/-! Single hits at the same private vertex come in pairs at most.
Each pair requires two marked repairs away from the isolated vertices. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z u v p : Fin 67}

def Rivals (G : SimpleGraph (Fin 67)) (x u v : Fin 67) : Prop :=
  G.Adj u v ∧ (A G x u ∩ A G x v).Nonempty ∧
    ¬ A G x u ⊆ A G x v ∧ ¬ A G x v ⊆ A G x u

noncomputable def singles (G : SimpleGraph (Fin 67)) (x y : Fin 67) :=
  (Z G x).filter fun z => hits G x y z = 1

noncomputable def users (G : SimpleGraph (Fin 67)) (x y p : Fin 67) :=
  (singles G x y).filter (G.Adj p)

namespace Scarce
variable (H : Scarce G x)
include H

theorem rival (hy : y ∈ full G x) (hp : p ∈ P G x y)
    (iu : u ∈ users G x y p) (iv : v ∈ users G x y p) (ne : u ≠ v) :
    Rivals G x u v ∧ y ∈ bills G x u := by
  obtain ⟨tu,pu⟩ := mem_filter.mp iu
  obtain ⟨tv,pv⟩ := mem_filter.mp iv
  obtain ⟨zu,one⟩ := mem_filter.mp tu
  obtain ⟨zv,two⟩ := mem_filter.mp tv
  obtain ⟨c,m⟩ := collision H.h4 H.cap H.pure H.d hy zu zv ne one two hp pu.symm pv.symm
  exact ⟨⟨c.edge,m,c.first,c.second⟩,
    mem_filter.mpr ⟨hy,one,p,hp,pu.symm,fun b => b.2 ⟨v,c.edge.symm,pv.symm⟩⟩⟩

theorem two_users (hy : y ∈ full G x) (hp : p ∈ P G x y) :
    (users G x y p).card ≤ 2 := by
  by_contra! many
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp many
  have tri := G.is3Clique_triple_iff.mpr ⟨(H.rival hy hp ha hb ab).1.1,
    (H.rival hy hp ha hc ac).1.1,(H.rival hy hp hb hc bc).1.1⟩
  apply H.h4 _ (tri.insert (a:=p) ?_)
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact (mem_filter.mp ha).2
  · exact (mem_filter.mp hb).2
  · exact (mem_filter.mp hc).2

theorem paired (hy : y ∈ full G x) {T : Finset (Fin 67)} (_sub : T ⊆ Z G x)
    (iso : ∀ u ∈ T, ∀ v ∈ Z G x, ¬ Rivals G x u v) :
    4*(Z G x).card ≤ 2*spent G x y + 6 +
      ∑ u ∈ Z G x \ T, if y ∈ bills G x u then 1 else 0 := by
  let X := singles G x y
  let U := (Z G x \ T).filter fun z => y ∈ bills G x z
  have each (p) (hp : p ∈ P G x y) :
      2*(users G x y p).card ≤ 2 + ((users G x y p) ∩ U).card := by
    by_cases h : (users G x y p).card ≤ 1
    · omega
    have eq : users G x y p ∩ U = users G x y p := by
      apply inter_eq_left.mpr
      intro z hz
      have find : ∃ w ∈ users G x y p, z ≠ w := by
        by_contra! no
        apply h
        exact card_le_one.mpr (fun a ha b hb => (no a ha).symm.trans (no b hb))
      obtain ⟨w,hw,diff⟩ := find
      obtain ⟨rel,pay⟩ := H.rival hy hp hz hw diff
      have zu := (mem_filter.mp (mem_filter.mp hz).1).1
      have zw := (mem_filter.mp (mem_filter.mp hw).1).1
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨zu,fun t => iso z t w zw rel⟩,pay⟩
    rw [eq]
    have := H.two_users hy hp
    omega
  have total (B : Finset (Fin 67)) (subset : B ⊆ X) :
      (∑ p ∈ P G x y, (B.filter (G.Adj p)).card) = B.card := by
    simp only [card_filter]
    rw [sum_comm]
    calc
      _ = ∑ _u ∈ B, 1 := by
        apply sum_congr rfl
        intro z hz
        have one : ((P G x y).filter (G.Adj z)).card = 1 := (mem_filter.mp (subset hz)).2
        rw [card_filter] at one
        refine Eq.trans (sum_congr rfl ?_) one
        intro p _
        simp only [adj_comm]
      _ = _ := by simp
  have eq (p) : users G x y p ∩ U = (X ∩ U).filter (G.Adj p) := by
    ext z
    simp only [users,X,mem_filter,mem_inter]
    tauto
  have b := sum_le_sum each
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,full_size H.pure H.cap hy,r,H.d] at b
  simp_rw [eq] at b
  rw [total (X ∩ U) inter_subset_left] at b
  unfold users at b
  rw [total X Subset.rfl] at b
  have le : (X ∩ U).card ≤ U.card := card_le_card inter_subset_right
  have all := sum_le_sum (s:=Z G x) (fun z hz => show
      2 ≤ hits G x y z + (if hits G x y z = 1 then 1 else 0) by
    have lo : 1 ≤ hits G x y z := has_contact H.pure H.cap hz hy
    split <;> omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib,← card_filter] at all
  change (Z G x).card * 2 ≤ spent G x y + X.card at all
  rw [← card_filter]
  change _ ≤ _ + U.card
  omega

theorem isolated {T : Finset (Fin 67)} (sub : T ⊆ Z G x)
    (iso : ∀ u ∈ T, ∀ v ∈ Z G x, ¬ Rivals G x u v) :
    (full G x).card * (4*(Z G x).card) + (∑ z ∈ T, (bills G x z).card) ≤
      2*(∑ y ∈ full G x, spent G x y) + 6*(full G x).card + used G x := by
  have s := sum_le_sum (s:=full G x) fun y hy => H.paired hy sub iso
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,
    smul_eq_mul,sum_comm (s:=full G x) (t:=Z G x \ T)] at s
  have q (z) : (∑ y ∈ full G x, if y ∈ bills G x z then 1 else 0) = (bills G x z).card := by
    rw [← card_filter]
    congr 1
    ext y
    exact mem_filter.trans (and_iff_right_of_imp fun h => (mem_filter.mp h).1)
  simp_rw [q] at s
  unfold used
  rw [← sum_sdiff sub]
  omega

end Scarce
end Erdos151.Order67.G11.PureAnchor.Eleven
