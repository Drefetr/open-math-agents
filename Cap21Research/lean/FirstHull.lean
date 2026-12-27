import FirstPrices
import ForkHull

/-! Within each support fork all the new vertices share one first
    row. The bound for this row is independent of the two counts. -/
namespace Erdos151.PriceCheck.Paired.Live.First
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Layers (Branch)
open Fork (Support Prices below)
open Erdos151.Cap19 (Bounds)

def last (_ : Support) : ℕ := 10

def roof (f : Support) : List (Branch × Branch) :=
  if !f.fringe then [(⟨1,1⟩,⟨10,10⟩)]
  else if f.high then [(⟨1,9⟩,⟨4,10⟩),(⟨4,10⟩,⟨10,10⟩)]
  else [(⟨1,8⟩,⟨2,9⟩),(⟨2,9⟩,⟨4,10⟩),(⟨4,10⟩,⟨10,10⟩)]

def vertices (f : Support) : List Branch :=
  ⟨1,1⟩ :: ⟨last f,last f⟩ :: (roof f).flatMap fun e => [e.1,e.2]

def region (f : Support) (b : Branch) : Bool :=
  decide (1 ≤ b.light ∧ b.light ≤ b.broad ∧ b.light ≤ last f) &&
    (roof f).any fun e => below b e.1 e.2

theorem vertex_max {f : Support} {b : Branch} (ok : region f b) (u v : ℤ) :
    ∃ c ∈ vertices f, u*b.light+v*b.broad ≤ u*c.light+v*c.broad := by
  obtain ⟨good,seg⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lo,ord,hi⟩ := of_decide_eq_true good
  by_cases pos : 0 ≤ v
  · obtain ⟨⟨x,y⟩,mem,h⟩ := List.any_eq_true.mp seg
    obtain ⟨a,d,lt,top⟩ := of_decide_eq_true h
    rcases Shared.segment (u:=u) pos (Int.ofNat_le.mpr a) (Int.ofNat_le.mpr d)
        (Int.ofNat_lt.mpr lt) top with e|e
    · exact ⟨x,List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨_,mem,by simp⟩)),e⟩
    · exact ⟨y,List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨_,mem,by simp⟩)),e⟩
  have h := mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr ord) (show v ≤ 0 by omega)
  by_cases slope : 0 ≤ u+v
  · refine ⟨⟨last f,last f⟩,by simp [vertices],?_⟩
    have le := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hi) slope
    dsimp only
    linear_combination h + le
  · refine ⟨⟨1,1⟩,by simp [vertices],?_⟩
    have le := mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr lo) (show u+v ≤ 0 by omega)
    dsimp only
    linear_combination h + le

theorem fits_vertex {z : CutRow} {fee : ℕ} {f : Support} {b : Branch} {p : Model} {a : Offer} {w : Prices}
    {s k : ℕ} {m : ℤ} {l : Bounds} (ok : region f b) (fit : Fits b f z p a w s k m l fee) :
    ∃ c ∈ vertices f, Fits c f z p a w s k m l fee := by
  obtain ⟨u,v,old⟩ := Shared.affine_old w.base.base.fees
  obtain ⟨r,t,new⟩ := Shared.affine_new w.base.fees
  obtain ⟨x,y,_,more⟩ := Fork.affine w.fees f
  obtain ⟨c,hc,le⟩ := vertex_max ok (u+r+x) (v+t+y)
  have pos : region f c = true := by
    have hh : (vertices f).all (region f) = true := by
      obtain ⟨i,j⟩ := f
      cases i <;> cases j <;> decide
    exact List.all_eq_true.mp hh c hc
  have nz (z : Branch) (hz : region f z) (wide : Bool) : z.count wide ≠ 0 := by
    have := of_decide_eq_true (Bool.and_eq_true_iff.mp hz).1
    cases wide <;> simp [Branch.count] <;> omega
  have eq : Shared.bonuses c w.base.fees = Shared.bonuses b w.base.fees := by
    funext i d l
    unfold Shared.bonuses
    congr 1
    apply List.map_congr_left
    intro fee _
    cases fee.test <;> simp [Shared.gain,nz b ok,nz c pos]
  refine ⟨c,hc,⟨⟨fit.off,fit.stay,fit.pre,fit.last,fit.idle,?_,fit.first,?_⟩,fit.funded⟩⟩
  · have h := fit.pair
    dsimp only [Prices.rule,Prices.combine,Shared.Prices.combine,Layers.Prices.combine] at h ⊢
    rw [eq]
    exact h
  · apply lt_of_lt_of_le fit.strict
    dsimp only [Prices.rule,Prices.combine,Shared.Prices.combine,Layers.Prices.combine]
    rw [old,old,new,new,more,more]
    linear_combination le

#print axioms vertex_max
#print axioms fits_vertex
end Erdos151.PriceCheck.Paired.Live.First
