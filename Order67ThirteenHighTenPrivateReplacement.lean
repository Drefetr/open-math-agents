import Order67ThirteenHighTenFiveProfile
import Order67ThirteenHighTenFourCap

/-! Cost of replacing one or two selected highs by private low neighbours. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow bare_row_cut)
open ElevenHighThirteen (effective lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H T : Finset (Fin 67)} {x u : Fin 67}

theorem retained_grade_cost (c : ManyHigh.Context G H) (ha : G.indepNum=10)
    (ind : G.IsIndepSet T) (ts : T.card=10)
    (xt : x∉T) : 11+5*(T∩H).card+bareContacts G T x≤∑ v∈T∩H,bareDegree G v := by
  have floor : 63≤effective G T := effective_floor_at_local_ten c.fourFree c.no14 ind
    (ordinary_local_of_maximum_independent ind (ts.trans ha.symm)) ts
  have raw := bareDegree_sum_eq_effective_add_excess ind
  change (∑ v∈T,bareDegree G v)=effective G T+∑ v∈univ \ T,(bareContacts G T v-2) at raw
  have split := sum_sdiff (f:=bareDegree G) (show T∩H⊆T from inter_subset_left)
  rw [sdiff_inter_self_left] at split
  have low := sum_le_sum (s:=T \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const,smul_eq_mul] at low
  have := card_sdiff_add_card_inter T H
  have := single_le_sum (s:=univ \ T) (f:=fun v => bareContacts G T v-2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,xt⟩)
  omega

variable {J : Finset (Fin 67)} {a b v : Fin 67}

theorem replace_private_high (ji : G.IsIndepSet J) (js : J.card=10)
    (aj : a∈J∩H) (priv : OrdinaryPrivateAt G J a u) (uh : u∉H) :
    let T := insert u (J.erase a)
    G.IsIndepSet T ∧ T.card=10 ∧ T∩H=(J∩H).erase a ∧
    ∀ y, bareContacts G J y≤bareContacts G T y+1 := by
  intro T
  obtain ⟨aJ,ah⟩ := mem_inter.mp aj
  have no : u∉J.erase a := fun h => priv.1 (mem_erase.mp h).2
  refine ⟨indep_insert_of_misses (ji.mono (erase_subset _ _))
    (fun z hz => priv.2.2 z (mem_erase.mp hz).2 (mem_erase.mp hz).1),?_,?_,?_⟩
  · unfold T
    rw [card_insert_of_notMem no,card_erase_of_mem aJ,js]
  · ext z
    simp only [T,mem_inter,mem_erase,mem_insert]
    grind
  intro y
  have sub : J.filter (Bare G y)⊆insert a (T.filter (Bare G y)) := by
    intro z hz
    obtain ⟨zj,yz⟩ := mem_filter.mp hz
    by_cases h : z=a
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨h,zj⟩),yz⟩)
  exact (card_le_card sub).trans (card_insert_le _ _)

theorem private_high_cost (c : ManyHigh.Context G H) (ha : G.indepNum=10)
    (ji : G.IsIndepSet J) (js : J.card=10) (xj : x∉J) (xh : x∈H) (full : bareContacts G J x=10)
    (aj : a∈J∩H) (priv : OrdinaryPrivateAt G J a u) (uh : u∉H) :
    15+5*(J∩H).card+bareDegree G a≤∑ z∈J∩H,bareDegree G z := by
  obtain ⟨ti,ts,eq,keep⟩ := replace_private_high ji js aj priv uh
  have xt : x∉insert u (J.erase a) := fun h =>
    (mem_insert.mp h).elim (fun m => uh (m ▸ xh)) (fun m => xj (mem_erase.mp m).2)
  have r := retained_grade_cost c ha ti ts xt
  rw [eq,card_erase_of_mem aj] at r
  have := keep x
  have := sum_erase_add (J∩H) (bareDegree G) aj
  omega

theorem private_pair_cost (c : ManyHigh.Context G H) (ha : G.indepNum=10)
    (ji : G.IsIndepSet J) (js : J.card=10) (xj : x∉J) (xh : x∈H) (full : bareContacts G J x=10)
    (aj : a∈J∩H) (bj : b∈J∩H) (ba : b≠a)
    (pu : OrdinaryPrivateAt G J a u) (uh : u∉H)
    (pv : OrdinaryPrivateAt G J b v) (vh : v∉H) (vu : v≠u) (no : ¬G.Adj v u) :
    9+5*(J∩H).card+bareDegree G a+bareDegree G b≤∑ z∈J∩H,bareDegree G z := by
  obtain ⟨ti,ts,eq,keep⟩ := replace_private_high ji js aj pu uh
  let T := insert u (J.erase a)
  have bt : b∈T∩H := by rw [show T∩H=(J∩H).erase a from eq]; exact mem_erase.mpr ⟨ba,bj⟩
  have vv : OrdinaryPrivateAt G T b v := by
    refine ⟨fun h => (mem_insert.mp h).elim vu (fun m => pv.1 (mem_erase.mp m).2),pv.2.1,?_⟩
    intro z hz zb
    rcases mem_insert.mp hz with rfl|m
    · exact no
    exact pv.2.2 z (mem_erase.mp m).2 zb
  obtain ⟨wi,ws,eq2,keep2⟩ := replace_private_high ti ts bt vv vh
  have xt : x∉T := fun h =>
    (mem_insert.mp h).elim (fun m => uh (m ▸ xh)) (fun m => xj (mem_erase.mp m).2)
  have xw : x∉insert v (T.erase b) := fun h =>
    (mem_insert.mp h).elim (fun m => vh (m ▸ xh)) (fun m => xt (mem_erase.mp m).2)
  have r := retained_grade_cost c ha wi ws xw
  change T∩H=(J∩H).erase a at eq
  have s := sum_erase_add (T∩H) (bareDegree G) bt
  rw [eq2,card_erase_of_mem bt,eq,card_erase_of_mem aj] at r
  rw [eq] at s
  have := keep x
  have := keep2 x
  have := sum_erase_add (J∩H) (bareDegree G) aj
  unfold T at *
  omega

#print axioms retained_grade_cost
#print axioms replace_private_high
#print axioms private_high_cost
#print axioms private_pair_cost
end Erdos151.Order67.TenSlack
