import Order67ThirteenHighTenExteriorPivotFullLedgerTerra

/-! Exact high-only excess decomposition over one omitted and three selected columns. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open scoped Classical

theorem eight_exterior_excess_columns {G : SimpleGraph (Fin 67)}
    {H P K : Finset (Fin 67)} {x w : Fin 67}
    (hP : P=H.filter (Bare G x)) (hPc : P.card=8)
    (hA : H \ P=insert w K) (hxK : x∈K) (hwK : w∉K) :
    bareHighExcess G H (bareRow G x) = 6+(bareContacts G P w-2)+
      ∑ z∈K.erase x,(bareContacts G P z-2) := by
  let J := bareRow G x
  have hJP : J∩H=P := by ext z; simp [J,hP,bareRow,and_comm]
  have hDiff : H \ J=H \ P := by ext z; simp [J,hP,bareRow] <;> tauto
  have hRoot : bareContacts G P x=8 := by
    change (P.filter (Bare G x)).card=8
    rw [(filter_eq_self (s:=P)).mpr (fun z hz => (mem_filter.mp (hP ▸ hz)).2),hPc]
  have hSplit := sum_erase_add K (fun z => bareContacts G P z-2) hxK
  change (∑ z∈H \ J,(bareContacts G (J∩H) z-2)) = _
  rw [hDiff,hJP,hA,sum_insert hwK]
  rw [hRoot] at hSplit
  omega

#print axioms eight_exterior_excess_columns
end Erdos151.Order67.RankTenJoint
