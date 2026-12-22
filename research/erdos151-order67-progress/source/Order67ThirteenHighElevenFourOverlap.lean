import Order67ThirteenHighElevenFourGeometry
import Order67ThirteenHighElevenSixSpokeConsequences

/-! Among the three selected tens, one has odd overlap with the selected nine. -/
namespace Erdos151.Order67.FourHigh
open Finset SimpleGraph G13
open ElevenHighThirteen (effective spokes)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical
variable {G : Graph} {H I : Finset (Fin 67)} {x w : Fin 67}

theorem odd_overlap (ind : G.IsIndepSet I) (hw : w∈I) (dw : bareContacts G H w=3)
    (two : ∀ z∈H \ I, bareContacts G I z=2) :
    ∃ x∈I.erase w, ((H.filter (Bare G x))∩(H.filter (Bare G w))).card=1 ∨
      ((H.filter (Bare G x))∩(H.filter (Bare G w))).card=3 := by
  let W := H.filter (Bare G w)
  have wc : W.card=3 := dw
  have row (z) (hz : z∈W) : bareContacts G (I.erase w) z=1 := by
    have h := two z (row_subset ind hw hz)
    change (I.filter (Bare G z)).card=2 at h
    have hit : w∈I.filter (Bare G z) := mem_filter.mpr ⟨hw,bare_symm (mem_filter.mp hz).2⟩
    have eq : (I.erase w).filter (Bare G z)=(I.filter (Bare G z)).erase w := by
      ext t; simp [and_assoc]
    change ((I.erase w).filter (Bare G z)).card=1
    rw [eq,card_erase_of_mem hit,h]
  have tot : (∑ a∈I.erase w,bareContacts G W a)=3 := by
    rw [sum_bareContacts_comm,sum_congr rfl row,sum_const,smul_eq_mul,wc]
  by_contra! none
  have even (a) (ha : a∈I.erase w) : bareContacts G W a=2*(bareContacts G W a/2) := by
    have eq : H.filter (Bare G a)∩H.filter (Bare G w)=W.filter (Bare G a) := by
      ext t; simp [W]; tauto
    have n := none a ha
    rw [eq] at n
    have cap := card_le_card (filter_subset (Bare G a) W)
    unfold bareContacts
    omega
  rw [sum_congr rfl even,←mul_sum] at tot
  omega

theorem five_high_overlap_floor (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
    (cut : SixSpokesAboveEight G) (ind : G.IsIndepSet I) (sub : I⊆H)
    (hw : w∈I) (hx : x∈I.erase w) (gx : bareDegree G x=10) (dx : bareContacts G H x=5) :
    let P := H.filter (Bare G x)
    let W := H.filter (Bare G w)
    46+((P∩W).card-2)≤∑ y∈P,bareDegree G y := by
  intro P W
  let J := bareRow G x
  have xh := sub (mem_erase.mp hx).2
  have hs := bare_row_cut (G:=G) (H:=H) x
  have sp : spokes G H x=5 := by omega
  have loc := (rank_eleven_six_spoke_ten c hH ha cut xh gx).2.1 sp |>.1
  have ji : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have jc : J.card=10 := (TwelveHighUpper.bare_row_card x).trans gx
  have jp : J∩H=P := by ext z; simp [J,P,bareRow,and_comm]
  have pc : P.card=5 := dx
  have nx : x∉J := fun h => (mem_filter.mp h).2.1.ne rfl
  have nw : w∉J := fun h => ind (mem_erase.mp hx).2 hw (mem_erase.mp hx).1 (mem_filter.mp h).2.1
  have bound : ({x,w} : Finset (Fin 67))⊆univ \ J := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl <;> simp [nx,nw]
  have ex := sum_le_sum_of_subset bound (f:=fun u => bareContacts G J u-2)
  rw [sum_insert (by simp [(mem_erase.mp hx).1]),sum_singleton] at ex
  have exactx : bareContacts G J x=10 := by
    change (J.filter (Bare G x)).card=10
    rw [filter_eq_self.mpr (fun z (hz : z∈J) => show Bare G x z from (mem_filter.mp hz).2),jc]
  have meet : (P∩W).card≤ bareContacts G J w := by
    apply card_le_card
    intro z hz
    obtain ⟨zp,zw⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp zp).2⟩,(mem_filter.mp zw).2⟩
  have low : 63≤effective G J := effective_floor_at_local_ten c.fourFree c.no14 ji loc jc
  have raw := bareDegree_sum_eq_effective_add_excess ji
  change (∑ y∈J,bareDegree G y)=effective G J+∑ u∈univ \ J,(bareContacts G J u-2) at raw
  have upper := c.raw_partition_bound J
  have part := card_sdiff_add_card_inter J H
  rw [jp] at upper part
  omega

#print axioms odd_overlap
#print axioms five_high_overlap_floor
end Erdos151.Order67.FourHigh
