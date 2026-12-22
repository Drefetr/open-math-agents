import Order67ThirteenHighTenSevenExchange

/-! Two low replacements cannot miss the other eight anchors of a five-high row. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows effective)
open scoped Classical

theorem five_high_two_low_swap_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {x a b u v : Fin 67} (ctx : ManyHigh.Context G H) (ha : G.indepNum=10)
    (hx10 : bareDegree G x=10) (hx5 : bareContacts G H x=5)
    (haJ : a∈bareRow G x∩H) (hbJ : b∈bareRow G x∩H) (hab : a≠b)
    (huL : u∈lows H) (hvL : v∈lows H)
    (huJ : u∉bareRow G x) (hvJ : v∉bareRow G x) (huv : u≠v) (hN : ¬G.Adj u v)
    (huMiss : ∀ z∈((bareRow G x).erase a).erase b, ¬G.Adj u z)
    (hvMiss : ∀ z∈((bareRow G x).erase a).erase b, ¬G.Adj v z) : False := by
  let J := bareRow G x
  let R := (J.erase a).erase b
  let T := insert u (insert v R)
  have hi : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have hj : J.card=10 := (TwelveHighUpper.bare_row_card x).trans hx10
  have hJH : (J∩H).card=5 := (ManyHigh.bare_row_cut (G:=G) (H:=H) x).2.trans hx5
  have ha0 : a∈J := (mem_inter.mp haJ).1
  have hb0 : b∈J := (mem_inter.mp hbJ).1
  have hbErase : b∈J.erase a := mem_erase.mpr ⟨Ne.symm hab,hb0⟩
  have hRsub : R⊆J := (erase_subset _ _).trans (erase_subset _ _)
  have hRc : R.card=8 := by
    dsimp [R]
    rw [card_erase_of_mem hbErase,card_erase_of_mem ha0,hj]
  have hrI : G.IsIndepSet R := hi.mono (coe_subset.mpr hRsub)
  have hvR : v∉R := fun hv => hvJ (hRsub hv)
  have huR : u∉R := fun hu => huJ (hRsub hu)
  have huvR : u∉insert v R := by simp [huv,huR]
  have hvI : G.IsIndepSet (↑(insert v R : Finset (Fin 67)) : Set (Fin 67)) := indep_insert_of_misses hrI hvMiss
  have huMiss' : ∀ z∈insert v R, ¬G.Adj u z := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hN
    · exact huMiss z hz
  have hTI : G.IsIndepSet T := indep_insert_of_misses hvI huMiss'
  have hTc : T.card=10 := by
    dsimp [T]
    rw [card_insert_of_notMem huvR,card_insert_of_notMem hvR,hRc]
  have hRH : R∩H=((J∩H).erase a).erase b := by ext z; simp [R,and_left_comm,and_assoc]
  have hbH : b∈(J∩H).erase a := mem_erase.mpr ⟨Ne.symm hab,hbJ⟩
  have hRHc : (R∩H).card=3 := by
    rw [hRH,card_erase_of_mem hbH,card_erase_of_mem haJ,hJH]
  have huH : u∉H := (mem_sdiff.mp huL).2
  have hvH : v∉H := (mem_sdiff.mp hvL).2
  have hTH : (T∩H).card=3 := by
    have eq : T∩H=R∩H := by ext z; simp [T,huH,hvH]
    rw [eq,hRHc]
  have hKeep : 8≤bareContacts G T x := by
    have sub : R⊆T.filter (Bare G x) := by
      intro z hz
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hz),(mem_filter.mp (hRsub hz)).2⟩
    have := card_le_card sub
    rw [hRc] at this
    exact this
  have floor : 63≤effective G T := effective_floor_at_local_ten ctx.fourFree ctx.no14 hTI
    (ordinary_local_of_maximum_independent hTI (hTc.trans ha.symm)) hTc
  have raw := TenSlack.retained_raw ctx ha hTI (u:=x) floor (by omega : 6≤bareContacts G T x)
  rw [hTc,hTH] at raw
  omega

#print axioms five_high_two_low_swap_impossible
end Erdos151.Order67.RankTenJoint
