import FrontierLower
import FrontierRows
import FrontierPayment
import FrontierTerminal

/-! Upper bound for one actual series, including the comparison charges
    from its two terminal graphs. No integral-profile assumptions enter. -/
namespace Erdos151.Cap21.Limit.Frontier
open Erdos151.Adaptive Erdos151.PriceCheck Erdos151.PriceCheck.Paired.Live
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

def correction : ℤ := 8*(offer.b.f:ℤ)

private theorem host (s : ℕ) (x : CutRow) :
    P.host offer.b s x = extended.host s x + (if x.live then correction else 0) := by
  simp only [P,atOrder,extended,Bid.host,hostBase,CutRow.activeAt,CutRow.activeCharge,correction]
  split <;> ring

private theorem stay (x : CutRow) (on : x.live = true) :
    P.stay offer.b (-20) x = extended.surv (-20) x + correction := by
  rw [Model.stay,host,if_pos on]
  change extended.host 0 x + correction + (if 2*(x.h:ℤ) ≤ -20+26 then (extended.reserve:ℤ) else 0) +
    (extended.cuts.map fun j => row21 j (-20) x false 0 0).sum = _
  unfold Bid.surv
  omega

private theorem pick (x : CutRow) (on : x.live = true) (pre : Bool) (e B : ℤ) :
    PriceCheck.Paired.pick P offer (-20) x pre e B =
      extended.selected (-20) x pre e B - offer.fee x + correction := by
  unfold PriceCheck.Paired.pick Model.pick
  rw [host,if_pos on]
  change extended.host 0 x + correction - extended.inactive*(2*(x.h:ℤ)+x.r) -
    (extended.paid:ℤ)*(16+2*e+4*B) - (if pre then (extended.energy:ℤ)*(2*e) else 0) +
    (extended.cuts.map fun j => row21 j (-20) x pre e B).sum +
    (extended.crossing:ℤ)*(2*B-x.b-x.h) - offer.fee x = _
  unfold Bid.selected
  omega

variable {G : SimpleGraph (Fin 177)} {T : Finset (Fin 177)} {z : Fin 177}
  {D : Fin 177 → Finset (Fin 177)} {p a U : ℤ}

set_option maxHeartbeats 3500000 in
theorem upper (cert : Certified) (s : Series 21 20 16 G T z D univ 35 p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (sz : supportSize G = 94)
    (low : ∀ y ∈ liveSet G T, -(-20) ≤ adaptiveScore 21 G T y)
    (pre : ∀ y ∈ univ \ T, -20 ≤ peakAt 21 G D y) (last : peakAt 21 G D z ≤ -20)
    (deg : ∀ i y, graphDegree (PaidDeletion.side (untrimmed good) i) y ≤ 21) :
    let v := fun i => graphDegree (PaidDeletion.side (untrimmed good) i)
    let t := Trial.record G T z D v
    let lines := fun on y => P.line offer.b 35 on (v false y) + P.line offer.b 35 on (v true y)
    (∑ y, groupPrice G T z D extended (-20) y) +
      (∑ y ∈ univ \ activeSet G, lines false y) +
      (∑ y ∈ T.erase z ∩ activeSet G, lines true y) +
      (∑ y ∈ T.erase z ∩ activeSet G, reward (cutRow G y) (degrees v y) (label G T z y)) +
      (∑ y ∈ univ \ T.erase z, income rates (cutRow G y).q (t.e y) (t.B y)) +
      final (t.e z) + 94*correction ≤ P.total limits 94 35 +
      (∑ y ∈ univ \ T.erase z, offer.fee (cutRow G y)) := by
  intro v t fees
  let base := groupPrice G T z D extended (-20)
  let I := univ \ activeSet G
  let S := T.erase z ∩ activeSet G
  let K := univ \ T.erase z
  let incomeAt := fun y => income rates (cutRow G y).q (t.e y) (t.B y)
  let gain := fun y => reward (cutRow G y) (degrees v y) (label G T z y)
  let adj := fun y => offer.fee (cutRow G y)
  have valid := validRow179 h4 cap
  have dead : (∑ y ∈ I, (base y + fees false y)) ≤ ∑ _y ∈ I, limits.idle := by
    apply sum_le_sum
    intro y hy
    have off : y ∉ liveSet G univ := by rw [root_live]; exact (mem_sdiff.mp hy).2
    have keep := s.inactiveRemain hy
    have on := Bool.eq_false_iff.mpr (mt (row_live179 G y).mp off)
    have wd := ((Trial.ready s good).survivorBounds y
      (fun h => (mem_sdiff.mp h).2 (mem_erase.mp keep).2) (mem_erase.mp keep).1).2
    have h := cert.inactive (valid y) on _ _ (deg false y) (deg true y) wd
    rw [host,if_neg (by simp [on]),add_zero] at h
    simp only [base,groupPrice,if_neg off,sz,Bid.off]
    exact h
  have surv : (∑ y ∈ S, (base y + correction + (fees true y + gain y))) ≤
      ∑ _y ∈ S, limits.stay := by
    apply sum_le_sum
    intro y hy
    obtain ⟨keep,mem⟩ := mem_inter.mp hy
    rw [← root_live] at mem
    have on := (row_live179 G y).mpr mem
    have ok := valid_record (M:=P) (m:=-20) s h4 good low y hy
    have h := cert.survivor (valid y) on _ _ (deg false y) (deg true y) ok
    rw [stay _ on] at h
    simp only [base,groupPrice,if_pos mem,if_pos keep]
    exact h
  have prior : (∑ y ∈ univ \ T, (base y - adj y + correction + incomeAt y)) ≤
      ∑ _y ∈ univ \ T, limits.pre := by
    apply sum_le_sum
    intro y hy
    have he := (mem_sdiff.mp hy).2
    have erased : y ∈ K := mem_sdiff.mpr ⟨mem_univ y, fun mem => he (mem_erase.mp mem).2⟩
    obtain ⟨on,lo,hi,ext,top,score⟩ := Cap21.label_bounds s h4 cap erased
    have h := (deletion (valid y) on lo hi ext top).1 ((pre y hy).trans_eq score)
    rw [pick _ on] at h
    simp only [base,groupPrice,if_pos ((row_live179 G y).mp on),if_neg (mem_sdiff.mp erased).2,
      decide_eq_true he]
    exact h
  have term : base z - adj z + correction + incomeAt z + final (t.e z) ≤ limits.last := by
    have erased : z ∈ K := mem_sdiff.mpr ⟨mem_univ z,notMem_erase z T⟩
    obtain ⟨on,lo,hi,ext,top,score⟩ := Cap21.label_bounds s h4 cap erased
    have h := (deletion (valid z) on lo hi ext top).2 (score.symm.trans_le last)
    rw [pick _ on] at h
    simp only [base,groupPrice,if_pos ((row_live179 G z).mp on),if_neg (mem_sdiff.mp erased).2,
      s.last.2.1.mem,not_true_eq_false,decide_false]
    exact h
  have split : (∑ y ∈ I, base y) + (∑ y ∈ activeSet G, base y) = ∑ y, base y :=
    sum_sdiff (subset_univ _)
  have sub : K ⊆ activeSet G := by
    intro y hy
    rw [← root_live]
    exact (row_live179 G y).mp (Cap21.label_bounds s h4 cap hy).1
  have act := sum_sdiff (f:=base) sub
  rw [show activeSet G \ K = S by ext; simp only [K,S,mem_inter,mem_sdiff,mem_univ,true_and,not_not,and_comm]] at act
  have erased (f : Fin 177 → ℤ) : f z + ∑ y ∈ univ \ T, f y = ∑ y ∈ K, f y := by
    have e := add_sum_erase K f (mem_sdiff.mpr ⟨mem_univ z,notMem_erase z T⟩)
    rw [show K.erase z = univ \ T by ext y; by_cases h : y = z <;> simp [K,h,s.last.2.1.mem]] at e
    exact e
  obtain ⟨io,st⟩ := class_counts s
  rw [root_live,sz] at io st
  have ic : I.card = 83 := io
  have sc : S.card = 58 := st
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,ic,sc,length179 s] at dead surv prior
  change (∑ y, base y) + (∑ y ∈ I, fees false y) + (∑ y ∈ S, fees true y) +
    (∑ y ∈ S, gain y) + (∑ y ∈ K, incomeAt y) + final (t.e z) + 94*correction ≤
    58*limits.stay + 35*limits.pre + limits.last + 83*limits.idle + 2*83*0 + 2*58*0 +
    ∑ y ∈ K, adj y
  push_cast at dead surv prior
  linarith only [dead,surv,prior,term,split,act,erased base,erased adj,erased incomeAt]

#print axioms upper
end
end Erdos151.Cap21.Limit.Frontier
