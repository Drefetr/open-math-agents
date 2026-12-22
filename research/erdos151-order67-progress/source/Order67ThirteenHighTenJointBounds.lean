import Order67ThirteenHighTenJointArithmetic
import Order67ThirteenHighTenJointOrdinary

/-! The joint bare and ordinary charges on a local independent set. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (effective)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem rooted_high_charge (contacts : Fin 67 → ℕ)
    (hCap : ∀ y ∈ H \ I, bareContacts G (I ∩ H) y ≤ contacts y)
    {x : Fin 67} (hx : x ∈ H \ I) {r : ℕ} (hr : r ≤ contacts x) :
    let T := max 2 (bareContacts G (I ∩ H) x)
    let E := bareHighExcess G H I
    let O := ∑ y ∈ univ \ I, (contacts y - 2)
    E ≤ O ∧ E + r ≤ O + T := by
  intro T E O
  let A := H \ I
  let b (y : Fin 67) := bareContacts G (I ∩ H) y - 2
  let a (y : Fin 67) := contacts y - 2
  have hxA : x ∈ A := hx
  have hxU : x ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
  have hEx : E = (∑ y ∈ A.erase x, b y) + b x := (sum_erase_add A b hxA).symm
  have hOther (y : Fin 67) (hy : y ∈ A.erase x) : b y ≤ a y :=
    Nat.sub_le_sub_right (hCap y (mem_erase.mp hy).2) 2
  have hSub : A.erase x ⊆ (univ \ I).erase x :=
    erase_subset_erase x (sdiff_subset_sdiff_left I (subset_univ H))
  have hOtherCap := (sum_le_sum hOther).trans
    (sum_le_sum_of_subset_of_nonneg (f := a) hSub (fun _ _ _ => Nat.zero_le _))
  have hTot : (∑ y ∈ (univ \ I).erase x, a y) + a x = O := sum_erase_add _ a hxU
  have hCenter : b x ≤ a x := Nat.sub_le_sub_right (hCap x hx) 2
  have hT : b x + 2 = T := by
    change bareContacts G (I ∩ H) x - 2 + 2 = max 2 (bareContacts G (I ∩ H) x)
    omega
  have hR : r ≤ a x + 2 := by change r ≤ contacts x - 2 + 2; omega
  exact ⟨by omega,by omega⟩

theorem raw_joint_root (ctx : ManyHigh.Context G H) (hHigh : ∀ x ∈ H, 5 ≤ bareDegree G x)
    (hI : G.IsIndepSet I) {x : Fin 67} (hx : x ∈ H \ I) {f r : ℕ}
    (hf : 5 * I.card + f ≤ effective G I) (hr : r ≤ bareContacts G I x) :
    f + bareHighExcess G H I + (r - max 2 (bareContacts G (I ∩ H) x)) ≤ gradeBonus G H I := by
  have h := rooted_high_charge (G := G) (H := H) (I := I) (bareContacts G I)
    (fun y _ => card_le_card (filter_subset_filter _ inter_subset_left)) hx hr
  have hSum := bareDegree_sum_eq_effective_add_excess hI
  change (∑ y ∈ I, bareDegree G y) = effective G I + ∑ y ∈ univ \ I, (bareContacts G I y - 2) at hSum
  have hRaw := grade_bonus_raw (I := I) ctx hHigh
  have hPaid : 5 * I.card + f + (∑ y ∈ univ \ I, (bareContacts G I y - 2)) ≤
      5 * I.card + gradeBonus G H I := by omega
  exact JointArithmetic.raw_charge hPaid h.1 h.2

theorem ordinary_joint_root (hG : G.CliqueFree 4) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hDegree : ∀ x ∈ I, G.degree x ≤ 13) {x : Fin 67} (hx : x ∈ H \ I)
    {r : ℕ} (hr : r ≤ ordinaryContacts G I x) :
    134 + ordinaryCost G H I + bareHighExcess G H I + (r - max 2 (bareContacts G (I ∩ H) x)) ≤ 17 * I.card := by
  have h := rooted_high_charge (G := G) (H := H) (I := I) (ordinaryContacts G I) (fun y _ =>
    card_le_card (fun z hz => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2.1⟩)) hx hr
  exact JointArithmetic.ordinary_charge (ordinary_cost_bound hG hI hLocal hDegree) h.1 h.2

theorem local_nine_or_ten_floors (ctx : ManyHigh.Context G H) (hI : G.IsIndepSet I)
    (hLocal : OrdinaryLocal G I) :
    (I.card = 9 → 5 * I.card + 7 ≤ effective G I) ∧ (I.card = 10 → 5 * I.card + 13 ≤ effective G I) := by
  constructor
  · intro h9
    rw [h9]
    exact effective_floor_at_local_nine ctx.fourFree ctx.no14 hI hLocal h9
  · intro h10
    rw [h10]
    exact effective_floor_at_local_ten ctx.fourFree ctx.no14 hI hLocal h10

theorem simple_root_bounds (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hHigh : ∀ x ∈ H, 5 ≤ bareDegree G x)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) {x : Fin 67} (hx : x ∈ H \ I)
    {f r q : ℕ} (hf : 5 * I.card + f ≤ effective G I)
    (hr : r ≤ bareContacts G I x) (hq : q ≤ bareContacts G (I \ H) x) :
    f + r ≤ gradeBonus G H I + 2 ∧ f + spokeDeficit G H I + q ≤ 26 ∧
      108 + lowCost G H I + q ≤ 17 * I.card ∧
      134 + ordinaryCost G H I + (r - 2) ≤ 17 * I.card := by
  have hDegree : ∀ y, G.degree y ≤ 13 := degree_le_thirteen_of_no_safe_fourteen ctx.fourFree
    (fun ⟨J,hJ,hSafe⟩ => (by omega : ¬ J.card ≤ 13) (ctx.no14 J hSafe))
  have hPos (J : Finset (Fin 67)) : bareContacts G J x ≤ ordinaryContacts G J x :=
    card_le_card (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩)
  have hBare := bare_low_budget_root ctx hH hAlpha hI hx hf hq
  have hOrd := ordinary_cost_bound (H := H) ctx.fourFree hI hLocal (fun x _ => hDegree x)
  have hLow := low_cost_bound_root ctx.fourFree hI hLocal (fun x _ => hDegree x) hx (hq.trans (hPos (I \ H)))
  rw [hH] at hLow
  have hxO : x ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
  have hOrdEx := single_le_sum (s := univ \ I) (f := fun y => ordinaryContacts G I y - 2)
    (fun _ _ => Nat.zero_le _) hxO
  change ordinaryContacts G I x - 2 ≤ ordinaryExcess G I at hOrdEx
  have ho := hr.trans (hPos I)
  have hBareEx := single_le_sum (s := univ \ I) (f := fun y => bareContacts G I y - 2)
    (fun _ _ => Nat.zero_le _) hxO
  have hRawSum := bareDegree_sum_eq_effective_add_excess hI
  change (∑ y ∈ I, bareDegree G y) = effective G I + ∑ y ∈ univ \ I, (bareContacts G I y - 2) at hRawSum
  have hRaw := grade_bonus_raw (I := I) ctx hHigh
  exact ⟨by omega,hBare,by omega,by omega⟩

#print axioms rooted_high_charge
#print axioms raw_joint_root
#print axioms ordinary_joint_root
#print axioms local_nine_or_ten_floors
#print axioms simple_root_bounds
end Erdos151.Order67.RankTenJoint
