import Order67G11TenRootClip

/-! A private group of size three missing a triangle forces all
three edges to have distinct supports outside its own anchor. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y u v z : Fin 67}

namespace Root
variable (R : Root G x)
include R

theorem pair_hit (hy : y ∈ S G x) {B : Finset (Fin 67)} (sub : B ⊆ P G x y)
    (sz : B.card = 3) (hu : u ∈ Z G x) (hv : v ∈ Z G x) (ne : u ≠ v)
    (left : ∀ p ∈ B, ¬ G.Adj p u) (right : ∀ p ∈ B, ¬ G.Adj p v)
    (mark : ¬ Bare G u v) :
    ∃ a ∈ (S G x).erase y, u ∈ J G x a ∧ v ∈ J G x a := by
  let T : Finset (Fin 67) := {u,v}
  have zz : T ⊆ Z G x := insert_subset hu (singleton_subset_iff.mpr hv)
  have base := R.join (erase_subset y (S G x))
    (show G.IsIndepSet B from fun _ ha _ hb => private_independent G x y (sub ha) (sub hb))
    (fun a ha b hb => (private_contact (sub hb)).2 a ha)
  have free : Safe G T := by
    constructor
    · rintro a ha b hb c hc ⟨ab,ac,bc⟩
      simp only [T,mem_insert,mem_singleton] at ha hb hc
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
        first | exact ab.ne rfl | exact ac.ne rfl | exact bc.ne rfl
    · intro a ha b hb e
      simp only [T,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact e.1.ne rfl
      · exact mark e
      · exact mark ⟨e.1.symm,fun ⟨w,wu,wv⟩ => e.2 ⟨w,wv,wu⟩⟩
      · exact e.1.ne rfl
  have away (a) (ha : a ∈ B) (b) (hb : b ∈ T) : ¬ G.Adj a b := by
    simp only [T,mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl
    · exact left a ha
    · exact right a ha
  have size : 14 ≤ (((S G x).erase y ∪ B) ∪ T).card := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr
      ⟨(disjoint_Z G x).mono (erase_subset _ _) zz,(P_disjoint_Z hy).mono sub zz⟩),
      card_union_of_disjoint ((disjoint_P G x y).mono (erase_subset _ _) sub),
      sz,card_erase_of_mem hy,card_S,R.d]
    simp [T,ne]
  obtain ⟨a,ha,p,hp,q,hq,e,h,k⟩ := R.hit (erase_subset _ _) base zz free away size
  refine ⟨a,ha,?_⟩
  simp only [T,mem_insert,mem_singleton] at hp hq
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
  · exact (e.ne rfl).elim
  · exact ⟨h,k⟩
  · exact ⟨k,h⟩
  · exact (e.ne rfl).elim

theorem crowded (hy : y ∈ S G x) (my : m G x y = 1) (cheap : spent G x y + 2 < (Z G x).card)
    (hu : u ∈ J G x y) : 3 ≤ (A G x u).card := by
  have h := missed G x y
  have sub : avoided G x y ⊆ Z G x := filter_subset _ _
  have num := R.parts hy
  have sz : (P G x y).card = 3 := by omega
  have cl := R.clique_miss hy sub Subset.rfl sz
    (fun _ hz p hp e => (mem_filter.mp hz).2 p hp e.symm)
  have star : u ∈ avoided G x y := mem_filter.mpr ⟨(mem_filter.mp hu).1,fun p hp e =>
    (private_contact hp).1.2 ⟨u,(mem_filter.mp hu).2.symm,e.symm⟩⟩
  have rem : 1 < ((avoided G x y).erase u).card := by rw [card_erase_of_mem star];omega
  obtain ⟨v,hv,z,hz,ne⟩ := one_lt_card.mp rem
  obtain ⟨vu,vv⟩ := mem_erase.mp hv
  obtain ⟨zu,zz⟩ := mem_erase.mp hz
  have uv := cl star vv vu.symm
  have uz := cl star zz zu.symm
  have vz := cl vv zz ne
  obtain ⟨a,ha,au,av⟩ := R.pair_hit hy Subset.rfl sz (sub star) (sub vv) vu.symm
    (mem_filter.mp star).2 (mem_filter.mp vv).2 (fun e => e.2 ⟨z,uz.symm,vz.symm⟩)
  obtain ⟨b,hb,bu,bz⟩ := R.pair_hit hy Subset.rfl sz (sub star) (sub zz) zu.symm
    (mem_filter.mp star).2 (mem_filter.mp zz).2 (fun e => e.2 ⟨v,uv.symm,vz⟩)
  have ab : a ≠ b := by
    rintro rfl
    exact free_J G x a R.h4 u au v av z bz ⟨uv,uz,vz⟩
  have inc : ({a,b,y} : Finset (Fin 67)) ⊆ A G x u := insert_subset
    (mem_A (mem_of_mem_erase ha) au) (insert_subset (mem_A (mem_of_mem_erase hb) bu)
    (singleton_subset_iff.mpr (mem_A hy hu)))
  simpa [ab,(mem_erase.mp ha).1,(mem_erase.mp hb).1] using card_le_card inc

end Root

noncomputable def portion (G : SimpleGraph (Fin 67)) (x u : Fin 67) :=
  if (A G x u).card ≤ 1 then 6 else if (A G x u).card ≤ 2 then 3 else (2 : Nat)

noncomputable def gain (G : SimpleGraph (Fin 67)) (x y : Fin 67) :=
  ∑ u ∈ J G x y, portion G x u

namespace Root
variable (R : Root G x)
include R

theorem gain_total : 6*(Z G x).card ≤ ∑ y ∈ S G x, gain G x y := by
  unfold gain J
  simp_rw [sum_filter]
  rw [sum_comm,mul_comm,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z hz
  rw [← sum_filter,sum_const,smul_eq_mul]
  change 6 ≤ (A G x z).card * portion G x z
  have h : 1 ≤ (A G x z).card := R.positive z hz
  unfold portion
  split_ifs <;> omega

theorem gain_max (hy : y ∈ S G x) :
    gain G x y ≤ 3*cost G x y ∧ (m G x y = 1 → spent G x y + 2 < (Z G x).card →
      gain G x y ≤ 4) := by
  constructor
  · have bound := sum_le_sum (s := J G x y) (fun z _ => show
        portion G x z ≤ 3 + (if (A G x z).card ≤ 1 then 3 else 0) by
      unfold portion
      split_ifs <;> omega)
    rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul] at bound
    unfold gain cost single
    omega
  intro h cheap
  have le := sum_le_sum (s := J G x y) (fun z hz => show portion G x z ≤ 2 by
    have := R.crowded hy h cheap hz
    unfold portion
    split_ifs <;> omega)
  rw [sum_const,smul_eq_mul] at le
  have t := R.single_cost hy
  unfold cost at t
  unfold gain
  omega

theorem balance_gain {A' B' C' D' F k : Nat} (rs : Rates G x k)
    (each : ∀ m' p c g : Nat, Rate (Z G x).card k m' p → 3*c ≤ 8*m' →
      g ≤ 3*c → (m' = 1 → p+2 < (Z G x).card → g ≤ 4) →
      D'+A'*g ≤ B'*p+C'*m'+(if m'=0 then F else 0)) :
    10*D' + A'*(6*(Z G x).card) ≤
      B'*paid G x+C'*(∑ y ∈ S G x, m G x y)+(full G x).card*F := by
  have hi := sum_le_sum (s:=S G x) fun y hy =>
    each _ _ _ _ (rs y hy) (R.single_cost hy) (R.gain_max hy).1 (R.gain_max hy).2
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_S,R.d,← mul_sum,
    sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at hi
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left A' R.gain_total) _).trans hi
end Root

namespace Tight
variable (C : Tight G x 11)
include C

theorem gain_ten (s : (Z G x).card = 10) : False := by
  by_cases many : 4 ≤ (full G x).card
  · obtain ⟨D,sub,num⟩ := exists_subset_card_eq many
    apply C.four_small (by decide) _ (by omega) (by omega)
    refine ⟨D,sub.trans (filter_subset _ _),num,?_⟩
    rw [sum_eq_zero (fun _ h => (mem_filter.mp (sub h)).2),s]
  have hi := C.balance_gain (A':=5) (B':=11) (C':=110) (D':=167) (F:=35) C.rates8
    (fun j p c w rate => by unfold Rate at rate; rw [s] at rate ⊢; split <;> omega)
  have := C.payment s
  have := (C.info (by decide) (by omega)).ten s
  have := C.loss
  omega

theorem gain_next (lo : 11 ≤ (Z G x).card) (hi : (Z G x).card ≤ 12) : False := by
  have l := C.loss
  have w := C.coarse (by omega)
  by_cases all : ∀ y ∈ S G x, m G x y = 2 → (avoided G x y).card ≤ 7
  · have rs := C.rates all
    by_cases t : (Z G x).card = 12
    · have := C.twelve (by decide) t rs
      omega
    have s : (Z G x).card = 11 := by omega
    have := C.payment s
    have := C.balance_gain (A':=2) (B':=7) (C':=50) (D':=98) (F:=0) rs
      (fun j p c w rate => by unfold Rate at rate; rw [s] at rate ⊢; split <;> omega)
    omega
  push Not at all
  obtain ⟨y,hy,my,big⟩ := all
  have V := C.pair_view hy my
  have := V.small C.toRoot
  have e : (avoided G x y).card = 8 := by omega
  obtain ⟨_,_,total⟩ := (C.bounds C.toRoot V).eight e
  have := C.weight_set (by omega) V.zero
  by_cases s : (Z G x).card = 11
  · have := C.payment s
    have := C.balance_gain (A':=1) (B':=7) (C':=46) (D':=98) (F:=0) C.rates8
      (fun j p c w rate => by unfold Rate at rate; rw [s] at rate ⊢; split <;> omega)
    omega
  have := C.payment (n:=12) (by omega)
  have := C.simple_pay (by omega) hi
  omega
end Tight
end Erdos151.Order67.G11.PureAnchor.Ten
