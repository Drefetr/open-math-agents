import Order67G11LiveEight
import Order67G11CoreCover

/-! The high codegrees at a hub can only come from other hubs.
At most four hubs leave insufficient total codegree at excess eight. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Excess Six
open scoped Classical
variable {n : Nat} {G Q : SimpleGraph (Fin n)} {v : Fin n}

namespace Dense

private theorem contact_count (Q : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (∑ x ∈ A, (contacts Q x).card) = ∑ y ∈ hubs Q, (A.filter (Q.Adj y)).card := by
  have eq (x) : contacts Q x = (hubs Q).filter (Q.Adj x) := by
    ext y
    simp only [contacts,hubs,mem_filter,mem_neighborFinset]
    exact ⟨fun h => ⟨⟨active_of_adj h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  simp_rw [eq,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  refine sum_congr rfl fun x _ => ?_
  rw [show Q.Adj x y ↔ Q.Adj y x from ⟨Adj.symm,Adj.symm⟩]


theorem common_bound (core : Critical G Q) {x : Fin n} (e : Q.Adj v x) :
    cd Q v x + 4 ≤ Q.degree v := by
  let T := (Q.neighborFinset v).filter (Q.Adj x)
  have sub : T ⊆ Q.neighborFinset v := filter_subset _ _
  have ind : Q.IsIndepSet T := by
    intro a ha b hb _ ab
    obtain ⟨va,xa⟩ := mem_filter.mp ha
    obtain ⟨vb,xb⟩ := mem_filter.mp hb
    exact no_adj_on_common_pair core.four e ((Q.mem_neighborFinset _ _).mp va)
      xa ((Q.mem_neighborFinset _ _).mp vb) xb ab
  have q := core.unselected_ge_four_of_indep (active_of_adj e.symm) ind
  rw [card_sdiff_of_subset sub,card_neighborFinset_eq_degree] at q
  change T.card + 4 ≤ _
  omega

theorem heavy_score (core : Critical G Q) (small : (hubs Q).card ≤ 4)
    (hv : v ∈ hubs Q) :
    score Q v + 2 * (((active Q \ hubs Q).filter (Q.Adj v)).card) + 27 ≤ 9*Q.degree v := by
  have high : 9 ≤ Q.degree v := (mem_filter.mp hv).2
  let N := Q.neighborFinset v
  let B := contacts Q v
  have sub : B ⊆ N := filter_subset _ _
  have few : B.card ≤ 3 := by
    have inside : B ⊆ (hubs Q).erase v := by
      intro x hx
      obtain ⟨mem,d⟩ := mem_filter.mp hx
      have e := (Q.mem_neighborFinset _ _).mp mem
      exact mem_erase.mpr ⟨e.ne.symm,mem_filter.mpr ⟨active_of_adj e,d⟩⟩
    have := card_le_card inside
    rw [card_erase_of_mem hv] at this
    omega
  have le : ((active Q \ hubs Q).filter (Q.Adj v)).card ≤ (N \ B).card := by
    apply card_le_card
    intro x hx
    obtain ⟨m,e⟩ := mem_filter.mp hx
    obtain ⟨a,out⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨(Q.mem_neighborFinset _ _).mpr e,fun hb =>
      out (mem_filter.mpr ⟨a,(mem_filter.mp hb).2⟩)⟩
  have l : (∑ x ∈ N \ B, cd Q v x) ≤ ∑ _x ∈ N \ B, 4 := by
    refine sum_le_sum fun x hx => ?_
    obtain ⟨a,out⟩ := mem_sdiff.mp hx
    exact Eight.cap core ((Q.mem_neighborFinset _ _).mp a)
      (decide_eq_false fun h => out (mem_filter.mpr ⟨a,h⟩))
  have h : (∑ x ∈ B, cd Q v x) ≤ ∑ _x ∈ B, (6 + (Q.degree v - 9)) := by
    refine sum_le_sum fun x hx => ?_
    have := common_bound core ((Q.mem_neighborFinset _ _).mp (sub hx))
    omega
  rw [sum_const,smul_eq_mul] at l
  rw [sum_const,smul_eq_mul,mul_add] at h
  have b := Nat.mul_le_mul_right (Q.degree v - 9) few
  have eq := card_sdiff_add_card_eq_card sub
  have num : N.card = Q.degree v := Q.card_neighborFinset_eq_degree _
  change (∑ x ∈ N, cd Q v x) + _ + _ ≤ _
  rw [← sum_sdiff sub]
  omega

theorem four_hubs (core : Critical G Q) (small : (hubs Q).card ≤ 4) :
    8*(active Q).card + 10 ≤ 2*Q.edgeFinset.card := by
  let H := hubs Q
  let L := active Q \ H
  have sub : H ⊆ active Q := filter_subset _ _
  have card : L.card + H.card = (active Q).card := by
    unfold L
    rw [card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  have light (x) (hx : x ∈ L) : Q.degree x = 8 := by
    obtain ⟨ax,out⟩ := mem_sdiff.mp hx
    have := core.positive x ax
    have not : ¬ 9 ≤ Q.degree x := fun h => out (mem_filter.mpr ⟨ax,h⟩)
    omega
  have high (x) (hx : x ∈ H) : 9 ≤ Q.degree x := (mem_filter.mp hx).2
  have big := sum_le_sum high
  rw [sum_const,smul_eq_mul] at big
  have degs : L.card*8 + (∑ y ∈ H, Q.degree y) = 2*Q.edgeFinset.card := by
    have h := sum_sdiff sub (f := fun x => Q.degree x)
    rw [sum_degree_active,sum_congr (s₂ := L) rfl (g := fun _ => 8) light,sum_const,
      smul_eq_mul] at h
    exact h

  have clean : NoDiamond Q := fun {_ _ _ _} => core.no_all_light_diamond
  have loc (x) (hx : x ∈ L) := light_bound core clean (light x hx)
  have k := contact_count Q L
  have top := sum_le_sum (s:=H) (fun x hx => heavy_score core small hx)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← mul_sum] at top
  have bottom := sum_le_sum (fun x hx => (loc x hx).2)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,k] at bottom
  obtain ⟨r,ge,eq⟩ := score_total core
  rw [← sum_sdiff sub] at eq
  have order := core.twenty_one
  dsimp only [L,H] at card degs top bottom eq
  omega

end Dense

theorem dense_five_of_live {R : Finset (Fin n)} (ne : (live G R).Nonempty)
    (small : liveExcess G R ≤ 9) : 5 ≤ (densePool G univ).card := by
  obtain ⟨v,hv⟩ := ne
  obtain ⟨Q,c,sub,_⟩ := mem_live.mp hv
  have av := c.live sub
  have count : hubs Q ⊆ densePool G univ := by
    apply Subset.trans _ (LiveEight.heavy_sub G R)
    intro x hx
    obtain ⟨a,d⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨av a,d.trans (c.degree_inside av x)⟩
  by_contra! few
  have hub := Dense.four_hubs c ((card_le_card count).trans (show _ ≤ 4 by omega))
  have step : 2*Q.edgeFinset.card ≤ 8*(active Q).card + liveExcess G R := by
    rw [← sum_degree_active]
    have eq : (∑ x ∈ active Q, Q.degree x) = ∑ x ∈ active Q, (8 + (Q.degree x - 8)) :=
      sum_congr rfl fun x hx => (Nat.add_sub_of_le (c.positive x hx)).symm
    rw [eq,sum_add_distrib,sum_const,smul_eq_mul,mul_comm]
    exact Nat.add_le_add_left ((sum_le_sum fun x _ =>
      Nat.sub_le_sub_right (c.degree_inside av x) 8).trans (sum_le_sum_of_subset av)) _
  omega

theorem dense_five (ne : (live G univ).Nonempty)
    (small : poolExcess G ≤ 9) : 5 ≤ (densePool G univ).card :=
  dense_five_of_live ne ((excess_le_pool G).trans small)

#print axioms dense_five_of_live
#print axioms Dense.four_hubs
#print axioms dense_five
end Erdos151.Order67.G11Core
