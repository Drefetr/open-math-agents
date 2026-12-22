import Order67G11TenRootNine

/-! Two outsiders whose only contact with a full group coincides
must have intersecting and incomparable anchor sets. This contradicts
the link classification at order nine. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y u v z p q : Fin 67}

private theorem only_one (one : hits G x y u = 1)
    (hp : p ∈ P G x y) (up : G.Adj u p) (hq : q ∈ P G x y) (uq : G.Adj u q) : q = p := by
  obtain ⟨b,e⟩ := card_eq_one.mp one
  have left : p ∈ (P G x y).filter (G.Adj u) := mem_filter.mpr ⟨hp,up⟩
  have right : q ∈ (P G x y).filter (G.Adj u) := mem_filter.mpr ⟨hq,uq⟩
  rw [e,mem_singleton] at left right
  exact right.trans left.symm

namespace Tight
variable (C : Tight G x 11)
include C

private theorem incomparable (hy : y ∈ full G x)
    (hu : u ∈ Z G x) (uv : G.Adj u v) (one : hits G x y u = 1)
    (hp : p ∈ P G x y) (up : G.Adj u p) (vp : G.Adj v p) :
    ¬ A G x u ⊆ A G x v := by
  intro incl
  obtain ⟨q,hq,uq,h⟩ := protect C.pure C.cap hu hy
  obtain rfl := only_one one hp up hq uq
  rcases h with bare|⟨a,ha,ua,pa⟩
  · exact bare.2 ⟨v,uv.symm,vp⟩
  have av := (mem_filter.mp (incl (mem_filter.mpr ⟨mem_of_mem_erase ha,ua.symm⟩))).2
  apply C.h4 _ ((G.is3Clique_triple_iff.mpr ⟨uv,up,vp⟩).insert (a := a) ?_)
  intro b hb
  simp only [mem_insert,mem_singleton] at hb
  rcases hb with rfl|rfl|rfl
  · exact ua.symm
  · exact av
  · exact pa.symm

theorem nine_limit (hi : (Z G x).card ≤ 9) (hy : y ∈ S G x) (zero : m G x y = 0)
    {p : Fin 67} (hp : p ∈ P G x y) :
    (((Z G x).filter (fun z => hits G x y z = 1)).filter (G.Adj p)).card ≤ 1 := by
  by_contra! bad
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp bad
  obtain ⟨h,pu⟩ := mem_filter.mp hu
  obtain ⟨k,pv⟩ := mem_filter.mp hv
  obtain ⟨uz,one⟩ := mem_filter.mp h
  obtain ⟨vz,two⟩ := mem_filter.mp k
  have sz : ((P G x y).erase p).card = 3 := by
    have := C.parts hy
    rw [card_erase_of_mem hp]
    omega
  obtain ⟨a,ha,au,av⟩ := C.pair_hit hy (erase_subset _ _) sz uz vz ne
    (fun _ h e => (mem_erase.mp h).1 (only_one one hp pu.symm (mem_of_mem_erase h) e.symm))
    (fun _ h e => (mem_erase.mp h).1 (only_one two hp pv.symm (mem_of_mem_erase h) e.symm))
    (fun e => e.2 ⟨p,pu,pv⟩)
  have uv : G.Adj u v := by
    have cl := C.clique_miss hy (insert_subset uz (singleton_subset_iff.mpr vz))
      (erase_subset _ _) sz (by
        intro t ht q hq e
        simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl|rfl
        · exact (mem_erase.mp hq).1 (only_one one hp pu.symm (mem_of_mem_erase hq) e)
        · exact (mem_erase.mp hq).1 (only_one two hp pv.symm (mem_of_mem_erase hq) e))
    exact cl (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) ne
  have hy' : y ∈ full G x := mem_filter.mpr ⟨hy,zero⟩
  have l := C.incomparable hy' uz uv one hp pu.symm pv.symm
  have r := C.incomparable hy' vz uv.symm two hp pv.symm pu.symm
  have big {D E : Finset (Fin 67)} (h : a ∈ D) (k : a ∈ E) (no : ¬ D ⊆ E) : 2 ≤ D.card := by
    by_contra! bad
    have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr h)
      (by rw [card_singleton];omega)
    exact no (eq ▸ singleton_subset_iff.mpr k)
  have h := mem_A (mem_of_mem_erase ha) au
  have k := mem_A (mem_of_mem_erase ha) av
  exact l (C.nine_class hi (mem_of_mem_erase ha) au av (big h k l) (big k h r)).subset

theorem nine_demand (hi : (Z G x).card ≤ 9) (hy : y ∈ S G x) (zero : m G x y = 0) :
    2*(Z G x).card ≤ spent G x y + 4 := by
  let T := (Z G x).filter fun z => hits G x y z = 1
  have cnt := sum_le_sum (s:=P G x y) fun p hp => C.nine_limit hi hy zero hp
  change (∑ p ∈ P G x y, (T.filter (G.Adj p)).card) ≤ _ at cnt
  have eq : (∑ p ∈ P G x y, (T.filter (G.Adj p)).card) = T.card := by
    simp only [card_filter]
    rw [sum_comm]
    calc
      _ = ∑ _z ∈ T, 1 := by
        apply sum_congr rfl
        intro z hz
        have one : ((P G x y).filter (G.Adj z)).card = 1 := (mem_filter.mp hz).2
        rw [card_filter] at one
        refine Eq.trans (sum_congr rfl ?_) one
        intro p _
        simp only [adj_comm]
      _ = _ := by simp
  rw [eq,sum_const,smul_eq_mul] at cnt
  have each (z) (hz : z ∈ Z G x) :
      2 ≤ hits G x y z + (if hits G x y z = 1 then 1 else 0) := by
    have low : 1 ≤ hits G x y z := has_contact C.pure C.cap hz (mem_filter.mpr ⟨hy,zero⟩)
    split <;> omega
  have le := sum_le_sum each
  rw [sum_const,smul_eq_mul,sum_add_distrib,← card_filter] at le
  have := C.parts hy
  unfold T at cnt
  unfold spent
  omega
theorem gain_nine (hi : (Z G x).card ≤ 9) : False := by
  obtain ⟨size,total⟩ := C.nine_size hi
  have lo := sum_le_sum (s:=S G x) (fun y hy => show
      14 + cost G x y ≤ spent G x y + 10*m G x y by
    have := C.nine_demand hi hy
    have := C.single_cost hy
    have h := C.rates8 y hy
    unfold Rate at h
    omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_S,C.d,total,sum_add_distrib,← mul_sum] at lo
  have := C.loss
  have := C.coarse (by omega)
  have := C.payment size
  unfold paid at this
  omega
end Tight

theorem Root.contact_gain (R : Root G x) :
    124 ≤ ∑ z ∈ outsiderSet G x, contactLambda2 G x z := by
  by_contra! bad
  have := R.contact
  have C : Tight G x 11 := ⟨R,by omega,local_of_tested tested⟩
  by_cases hi : (Z G x).card ≤ 9
  · exact C.gain_nine hi
  by_cases eq : (Z G x).card = 10
  · exact C.gain_ten eq
  by_cases medium : (Z G x).card ≤ 12
  · exact C.gain_next (by omega) medium
  exact C.big_impossible (by decide) (by omega)

theorem pure_ten_gain (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 10) :
    124 ≤ ∑ z ∈ outsiderSet G x, contactLambda2 G x z := by
  by_cases all : ∀ z ∈ Z G x, ∃ y, G.Adj x y ∧ G.Adj z y
  · have pos (z) (hz : z ∈ Z G x) : 1 ≤ a G x z := by
      obtain ⟨y,xy,zy⟩ := all z hz
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,zy.symm⟩⟩
    exact Root.contact_gain ⟨h4,cap,pure,d,pos⟩
  obtain ⟨z,h⟩ := not_forall.mp all
  obtain ⟨hz,none⟩ := Classical.not_imp.mp h
  have := undominated h4 cap spare pure d (mem_filter.mp hz).1 none
  omega

#print axioms pure_ten_gain
end Erdos151.Order67.G11.PureAnchor.Ten
