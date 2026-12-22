import Order67ThirteenHighTenPrivateFibre
import Order67ThirteenHighTenPrivateScalar

/-! Only one expensive high may have a full private fibre. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x : Fin 67} {B : Nat}

theorem one_private_flag (c : ManyHigh.Context G H) (ha : G.indepNum=10)
    (ji : G.IsIndepSet J) (js : J.card=10) (xj : x∉J) (xh : x∈H) (full : bareContacts G J x=10)
    (score : (∑ v∈J∩H,bareDegree G v)=5*(J∩H).card+B) :
    (∑ v∈J∩H,privateFlag B (bareDegree G v) (privateLows G H J v).card)≤1 := by
  unfold privateFlag
  rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  apply card_le_one.mpr
  intro a am b bm
  obtain ⟨aj,pa,ga⟩ := mem_filter.mp am
  obtain ⟨bj,pb,gb⟩ := mem_filter.mp bm
  by_contra ne
  have := two_fibres_exchange c ha ji js xj xh full aj bj (Ne.symm ne) pa pb
  omega

def PrivateDegreeRows (G : Graph) (H : Finset (Fin 67)) : Prop :=
  ∀ v∈H, 1≤bareContacts G H v →
    let g := bareDegree G v
    let d := bareContacts G H v
    let u := ordinaryContacts G (lows H) v
    2*g+u≤24 ∧ (g=6 → u≤11) ∧ (g=6 → d=1 → u≤10) ∧
      (g≤8 → 2*g+u=24 → 2≤d) ∧ (g=9 → 3≤d) ∧ (g=10 → 6≤d)

theorem actual_private_row (c : ManyHigh.Context G H) (ha : G.indepNum=10)
    (ji : G.IsIndepSet J) (js : J.card=10) (xj : x∉J) (xh : x∈H) (full : bareContacts G J x=10)
    (score : (∑ v∈J∩H,bareDegree G v)=5*(J∩H).card+B)
    (rows : PrivateDegreeRows G H)
    (v : Fin 67) (hv : v∈J∩H) (gv : 6≤bareDegree G v) (xv : Bare G x v) :
    privateRow B (bareDegree G v) (bareContacts G H v) (ordinaryContacts G (lows H) v)
      (privateLows G H J v).card := by
  obtain ⟨vj,vh⟩ := mem_inter.mp hv
  have d : 1≤bareContacts G H v := card_pos.mpr ⟨x,mem_filter.mpr ⟨xh,bare_symm xv⟩⟩
  have loc := ordinary_local_of_maximum_independent ji (js.trans ha.symm)
  obtain ⟨a,b,e,f,g,i⟩ := rows v vh d
  refine ⟨gv,(bare_degree_le_independence_number G v).trans_eq ha,d,a,b,e,f,g,i,
    fibre_cap H c.fourFree loc vj,?_,fibre_two_extra loc vj⟩
  intro pos
  obtain ⟨u,um⟩ := card_pos.mp pos
  obtain ⟨ul,pu⟩ := mem_private_lows um
  have := private_high_cost c ha ji js xj xh full hv pu (mem_sdiff.mp ul).2
  omega

#print axioms one_private_flag
#print axioms actual_private_row
end Erdos151.Order67.TenSlack
