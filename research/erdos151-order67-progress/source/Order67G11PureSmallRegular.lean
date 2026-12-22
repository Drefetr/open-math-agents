import Order67G11PureSmallWeight

/-! At equality, any outsider with two anchors shares both anchors
with an adjacent outsider. -/
namespace Erdos151.Order67.G11.PureAnchor.Small
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {x y z a b u v w : V}


structure Five (G : SimpleGraph V) (x : V) : Prop where
  h4 : G.CliqueFree 4
  cap : ∀ U, Safe G U → U.card ≤ 13
  pure : G.degree x = bareDegree G x
  d : G.degree x = 11
  five : (Z G x).card = 5
  l : (∑ y ∈ S G x, m G x y) = 5
  touch : ∀ z ∈ Z G x, (A G x z).Nonempty

def Regular (G : SimpleGraph V) (x : V) : Prop :=
  ∀ y ∈ S G x, cost G x y ≤ 2 * m G x y

noncomputable def weight (G : SimpleGraph V) (x z : V) :=
  (A G x z).card + (if (A G x z).card ≤ 1 then (A G x z).card else 0)

theorem sum_weight (G : SimpleGraph V) (x : V) :
    (∑ z ∈ Z G x, weight G x z) = ∑ y ∈ S G x, cost G x y := by
  let f := fun z => 1 + (if (A G x z).card ≤ 1 then 1 else 0)
  have eq (y) : cost G x y = ∑ z ∈ Z G x, if G.Adj y z then f z else 0 := by
    rw [← sum_filter]
    change _ = ∑ z ∈ J G x y, f z
    simp only [f,sum_add_distrib,sum_const,smul_eq_mul,mul_one,cost,single,card_filter]
  simp_rw [eq]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul]
  change weight G x z = (A G x z).card * f z
  unfold weight f
  split <;> omega

theorem Five.lower (H : Five G x) (hz : z ∈ Z G x) : 2 ≤ weight G x z := by
  have := card_pos.mpr (H.touch z hz)
  unfold weight
  split <;> omega

theorem weight_ge (G : SimpleGraph V) (x z : V) : (A G x z).card ≤ weight G x z :=
  Nat.le_add_right _ _

theorem Five.regular_sum (H : Five G x) (h : Regular G x) :
    (∑ y ∈ S G x, cost G x y) = 10 := by
  have hi := sum_le_sum h
  rw [← mul_sum,H.l] at hi
  have lo := cost_sum H.touch
  rw [H.five] at lo
  omega

theorem Five.two (H : Five G x) (h : Regular G x) (hz : z ∈ Z G x) :
    (A G x z).card ≤ 2 := by
  have rest := sum_le_sum (s := (Z G x).erase z)
    (fun a ha => H.lower (mem_of_mem_erase ha))
  rw [sum_const,smul_eq_mul,card_erase_of_mem hz,H.five] at rest
  have total := sum_weight G x
  rw [← add_sum_erase _ _ hz,H.regular_sum h] at total
  have := weight_ge G x z
  omega

theorem Five.cost_eq (H : Five G x) (h : Regular G x) (hy : y ∈ S G x) :
    cost G x y = 2 * m G x y := by
  have rest := sum_le_sum (s := (S G x).erase y) (fun a ha => h a (mem_of_mem_erase ha))
  rw [← mul_sum] at rest
  have hi := h y hy
  have total := H.regular_sum h
  have num := H.l
  rw [← add_sum_erase _ _ hy] at num total
  omega

theorem Five.find_pair (H : Five G x) (h : Regular G x)
    (hy : y ∈ S G x) (jz : z ∈ J G x y) (many : 2 ≤ (A G x z).card) :
    ∃ p ∈ Z G x, G.Adj z p ∧ A G x z = A G x p := by
  let U := single G x y
  let R := J G x y \ U
  have inR : z ∈ R := mem_sdiff.mpr ⟨jz,fun hs => by
    have := (mem_filter.mp hs).2
    omega⟩
  have num : R.card + U.card = (J G x y).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have bound : (J G x y).card ≤ 5 := (card_le_card (filter_subset _ _)).trans H.five.le
  have eq : (J G x y).card + U.card = 2*m G x y := H.cost_eq h hy
  have pos := card_pos.mpr ⟨z,inR⟩
  have find : ∃ T : Finset V, T ⊆ R.erase z ∧ G.IsIndepSet T ∧
      m G x y ≤ U.card + T.card := by
    have sz := card_erase_of_mem inR
    by_cases big : 3 ≤ (R.erase z).card
    · have sub : R.erase z ⊆ J G x y := (erase_subset _ _).trans sdiff_subset
      have free : TriangleFree G (R.erase z) := fun a ha b hb c hc =>
        free_J G x y H.h4 a (sub ha) b (sub hb) c (sub hc)
      obtain ⟨a,ha,b,hb,ne,no⟩ := nonedge free big
      exact ⟨{a,b},insert_subset ha (singleton_subset_iff.mpr hb),pair_independent no,
        by rw [card_eq_two.mpr ⟨a,b,ne,rfl⟩]; omega⟩
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (R.erase z).card by omega)
    exact ⟨{a},singleton_subset_iff.mpr ha,by simp [IsIndepSet],by rw [card_singleton]; omega⟩
  obtain ⟨T,sub,ind,size⟩ := find
  have dis : Disjoint U T := disjoint_left.mpr fun _ hu ht =>
    (mem_sdiff.mp (mem_of_mem_erase (sub ht))).2 hu
  have out : z ∉ U ∪ T := fun m => (mem_union.mp m).elim (mem_sdiff.mp inR).2
    (fun ht => (mem_erase.mp (sub ht)).1 rfl)
  have all : insert z (U ∪ T) ⊆ J G x y :=
    insert_subset jz (union_subset (filter_subset _ _) (sub.trans
      ((erase_subset _ _).trans sdiff_subset)))
  obtain ⟨a,ha,p,hp,q,hq,pq,ap,aq⟩ := support_J H.h4 H.pure H.cap hy all
    (by rw [card_insert_of_notMem out,card_union_of_disjoint dis]; omega)
  have pair {p} (jp : p ∈ J G x y) (ap : p ∈ J G x a) :
      A G x p = ({a,y} : Finset V) := by
    have ps := (mem_filter.mp jp).1
    obtain ⟨ne,as⟩ := mem_erase.mp ha
    have small := H.two h ps
    have sub' := insert_subset (mem_A as ap) (singleton_subset_iff.mpr (mem_A hy jp))
    exact (eq_of_subset_of_card_le sub' (by rw [card_eq_two.mpr ⟨a,y,ne,rfl⟩]; omega)).symm
  have both := (pair (all hp) ap).trans (pair (all hq) aq).symm
  have alt {p} (hp : p ∈ insert z (U ∪ T)) (ap : p ∈ J G x a) : p = z ∨ p ∈ T := by
    rcases mem_insert.mp hp with e|s
    · exact Or.inl e
    have np : p ∉ U := by
      intro l
      have small := (mem_filter.mp l).2
      rw [pair (all hp) ap,card_eq_two.mpr ⟨a,y,(mem_erase.mp ha).1,rfl⟩] at small
      omega
    exact Or.inr ((mem_union.mp s).resolve_left np)
  rcases alt hp ap with rfl|tp
  · exact ⟨q,(mem_filter.mp aq).1,pq,both⟩
  rcases alt hq aq with rfl|tq
  · exact ⟨p,(mem_filter.mp ap).1,pq.symm,both.symm⟩
  exact (ind tp tq pq.ne pq).elim

#print axioms Five.find_pair
end Erdos151.Order67.G11.PureAnchor.Small
