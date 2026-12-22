import Order67ThirteenHighTenExteriorPivotEndpoint
import Order67ThirteenHighTenPrivateReplacement

/-! The grade-nine, three-contact row must enlarge by replacing a low with two highs. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow bare_row_cut)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : Graph} {H : Finset (Fin 67)} {y : Fin 67}

theorem nine_three_endpoint (ctx : ManyHigh.Context G H) (ha : G.indepNum=10)
    (cap : ∀ v, bareDegree G v≤9) (hy : y∈H) (gy : bareDegree G y=9) (dy : bareContacts G H y=3) :
    let I := bareRow G y
    ∃ e : Endpoint G H I, e.J.card=10 ∧ e.width=5 ∧ I∩H ⊆ e.J ∧ y∉e.J ∧
      8≤bareContacts G e.J y ∧ 44≤∑ z∈e.J∩H,bareDegree G z := by
  intro I
  have hi : G.IsIndepSet I := TwelveHighUpper.bare_row_independent y
  have h9 : I.card=9 := (TwelveHighUpper.bare_row_card y).trans gy
  have h2 : (I∩H).card=3 := (bare_row_cut (G:=G) (H:=H) y).2.trans dy
  have hRow : bareRow G y⊆I := Subset.rfl
  have hadj (z) (hz : z∈I) : G.Adj y z := (mem_filter.mp hz).2.1
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H:=H) hi
  obtain ⟨hout,_,_,hf,_⟩ := LocalEndpoint.ordinary_probe_floor ctx (ha.le.trans (by decide))
    (by omega : 7≤I.card) hadj e
  have hEnd := e.independent.card_le_indepNum.trans_eq ha
  have hSize := e.size
  have hWidth := e.high_growth
  have hContact := e.retains_contacts _ hRow
  have heq : bareRow G y ∩ e.J = e.J.filter (Bare G y) := by ext z; simp [bareRow,and_comm]
  rw [TwelveHighUpper.bare_row_card,heq] at hContact
  change bareDegree G y ≤ e.totalContacts y + e.steps at hContact
  have hFloor := e.raw_root_floor ctx hy hout
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + ∑ z ∈ e.J∩H, bareDegree G z at hRaw
  have hSum := sum_le_sum (s:=e.J∩H) (g:=fun _ => 9)
    (fun z _ => cap z)
  rw [sum_const,smul_eq_mul] at hSum
  change (∑ z ∈ e.J∩H, bareDegree G z) ≤ e.width*9 at hSum
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card+e.width=e.J.card at hPart
  have h10 : e.J.card=10 ∧ e.floor=63 := by rcases hf with h | h | h | h <;> omega
  have h5 : e.width=5 := by omega
  have hzero : ((I∩H) \ e.J).card=0 := by omega
  have hret : I∩H ⊆ e.J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hzero)
  refine ⟨e,h10.1,h5,hret,hout,?_,by omega⟩
  change 8≤e.totalContacts y
  omega

theorem nine_three_no_private {J : Finset (Fin 67)} (ctx : ManyHigh.Context G H) (ha : G.indepNum=10)
    (cap : ∀ v, bareDegree G v≤9) (hy : y∈H) (yj : y∉J) (keep : 8≤bareContacts G J y)
    (ji : G.IsIndepSet J) (js : J.card=10) (width : (J∩H).card=5) :
    ∀ a∈J∩H, ∀ v∉H, ¬OrdinaryPrivateAt G J a v := by
  intro a aj v vh priv
  obtain ⟨ti,ts,eq,seen⟩ := replace_private_high ji js aj priv vh
  have yt : y∉insert v (J.erase a) := fun h =>
    (mem_insert.mp h).elim (fun m => vh (m ▸ hy)) (fun m => yj (mem_erase.mp m).2)
  have bound := retained_grade_cost ctx ha ti ts yt
  rw [eq,card_erase_of_mem aj,width] at bound
  have small := sum_le_sum (s:=(J∩H).erase a) (fun z _ => cap z)
  rw [sum_const,smul_eq_mul,card_erase_of_mem aj,width] at small
  have := seen y
  omega

#print axioms nine_three_endpoint
#print axioms nine_three_no_private
end Erdos151.Order67.TenSlack
