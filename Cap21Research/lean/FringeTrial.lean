import FringePrices
import FirstTrial
import PairedBridge
import GroupPrice21

/-! Take the exact count from the same graph trial and charge its
    signed price once across the attached terminal pairs. -/
namespace Erdos151.PriceCheck.Paired.Live.Fringe
open Fork (Prices supports counts overflows targets)
open Layers (actual coupled)
open Components (extraO)
open Erdos151.Cap19 (Bounds)
open Erdos151.Adaptive Erdos151.Adaptive.Intrinsic
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {M : Model} {G : SimpleGraph (Fin M.n)} {T : Finset (Fin M.n)} {z : Fin M.n}
  {D : Fin M.n → Finset (Fin M.n)} {k : ℕ} {p a U m : ℤ}
  {d : Offer} {l : Bounds} {w : Prices}

  {rate : ℤ} {u : CutRow} {credit : ℕ}

theorem count_nonneg {n : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)}
    {z : Fin n} {D : Fin n → Finset (Fin n)} {v} : 0 ≤ (counts G T z D v).1 :=
  sum_nonneg fun _ _ => by unfold Fork.fringe; split <;> omega

theorem count_valid (s : Series M.C M.q M.beta G T z D univ k p)
    (h4 : G.CliqueFree 4) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let pair := counts G T z D v
    valid (supportSize G) k (actual G T z D v) (supports pair) pair.1.toNat := by
  intro v pair
  have nn : 0 ≤ pair.1 := count_nonneg
  have diff : ((actual G T z D v).broad:ℤ) - (actual G T z D v).light ≤ pair.1 := by
    have row := Shared.shared_record (M:=M) .difference s h4 good
    simp only [Shared.target,Shared.share,Shared.overflow,Nat.cast_zero,zero_mul,
      add_zero,sum_const_zero] at row
    exact row.trans (sum_le_sum fun _ _ => difference_le _ _ _ _)
  have upper : pair.1 ≤ ((supportSize G - (k+1):ℕ):ℤ) := by
    have size : (T.erase z ∩ activeSet G).card = supportSize G - (k+1) := by
      rw [← Trial.tagged_record (D:=D) v]
      exact (Trial.ready s good).tagged_card
    calc
      pair.1 ≤ ∑ _y ∈ T.erase z ∩ activeSet G, (1:ℤ) :=
        sum_le_sum fun _ _ => by unfold Fork.fringe; split <;> omega
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one,size]
  simp only [valid,supports,floor,decide_eq_true_eq]
  split <;> simp <;> omega

theorem terminal
    (floor : ChildFloor M) (s : Series M.C M.q M.beta G T z D univ k p)
    (L : Ledger M.C M.q M.beta G (T.erase z) k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G M.C) (small : M.C ≤ 23) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (low : ∀ y ∈ liveSet G T, -m ≤ adaptiveScore M.C G T y)
    (fit : Fits (actual G T z D (fun i => graphDegree (side (untrimmed good) i)))
      (supports (counts G T z D (fun i => graphDegree (side (untrimmed good) i))))
      (counts G T z D (fun i => graphDegree (side (untrimmed good) i))).1.toNat
      u M d w rate (supportSize G) k m l credit) :
    let b := actual G T z D (fun i => graphDegree (side (untrimmed good) i))
    let f := supports (counts G T z D (fun i => graphDegree (side (untrimmed good) i)))
    let r := w.base.base.base.base.base.base.base.base.rule M m
    let t := Trial.record G T z D (fun i => graphDegree (side (untrimmed good) i));
    -(d.b.paid:ℤ)*(graphWidth G-p-2*a) - d.b.inactive*(loadOn G univ (univ \ activeSet G)-U) +
        r.bonus M + Layers.targets b w.base.base.fees + Shared.targets b w.base.fees + targets b f w.fees +
          rate * ((counts G T z D (fun i => graphDegree (side (untrimmed good) i))).1.toNat:ℤ) ≤
      2*((M.n-supportSize G:ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1):ℕ):ℤ)*l.d1 +
      (∑ y ∈ T.erase z ∩ activeSet G, d.cost (cutRow G y)) +
      r.final (t.e z) + (∑ x ∈ univ \ T.erase z, extraO w.base.base.base.base.base.base.base.charges (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Initial.overflows w.base.base.base.base.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Five.overflows w.base.base.base.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Nine.overflows w.base.base.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Layers.overflows w.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Shared.overflows w.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, overflows f w.fees (t.e x)) +
      (d.crossing:ℤ)*t.seven.crossing + (d.b.paid:ℤ)*t.seven.slack2 := by
  have step := Fork.terminalWith (M:=M) (d:=d) (w:=w) (m:=m) (l:=l)
    (fun x v u => rate * Fork.fringe x v u) floor s L h4 cap small good low fit.funded fit.idle
    (fun x on i j hi hj width u ok => by
      rw [add_assoc]
      exact fit.pair x on i j hi hj width u ok)
  intro b f r t
  rw [Int.toNat_of_nonneg count_nonneg]
  simp only [← mul_sum] at step
  exact step

open Erdos151.Cap21 Erdos151.Cap21.Paired

theorem select_graph {n : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)}
    {z : Fin n} {D : Fin n → Finset (Fin n)}
    (s : Series 21 20 16 G T z D univ k p) (pos : 0 < k)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (pre : ∀ x ∈ univ \ T, m ≤ peakAt 21 G D x)
    (cell : Cell (problem n) (supportSize G) k m) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    let b := actual G T z D v
    let f := supports (counts G T z D v)
    let h := (counts G T z D v).1.toNat
    ∃ u a w rate l c, Fits b f h u (problem n) a w rate (supportSize G) k m l c ∧
      First.AtStart (p:=problem n) t u ∧
      (∑ i ∈ t.pre, (pick (problem n) a m (t.row i) true (t.e i) (t.B i) +
        (w.rule b f (problem n) m).deletion true (t.e i))) + c ≤ (k:ℤ)*l.pre := by
  intro v t b f h
  have ready := Trial.ready s good
  have valid : ∀ i, (problem n).valid (t.row i) := fun i => validRow179 h4 cap i
  have labels (i) (hi : i ∈ t.pre) :
      0 ≤ t.e i ∧ t.e i ≤ (t.row i).excess ∧
      (t.row i).h ≤ t.B i ∧ t.B i ≤ (t.row i).b ∧
      m ≤ (problem n).height (t.e i) (t.B i) := by
    have hx : i ∈ univ \ T.erase z :=
      mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp hi).2 (mem_erase.mp h).2⟩
    obtain ⟨_,lo,up,left,right,eq⟩ := Erdos151.Cap21.label_bounds s h4 cap hx
    exact ⟨lo,up,left,right,(pre i hi).trans_eq eq⟩
  obtain ⟨i,hi,e,B,mx⟩ := ready.first pos
  have start : First.AtStart (p:=problem n) t (t.row i) := ⟨⟨i,hi,rfl,e,B⟩,mx⟩
  have candidate : First.Candidate (problem n) m (t.row i) :=
    ⟨valid i,(ready.before i hi).1,by rw [← e,← B]; exact (labels i hi).2.2.2.2⟩
  rw [Cell,if_neg (Nat.ne_of_gt pos)] at cell
  obtain ⟨a,w,r,l,c,fit⟩ := cell b (coupled (M:=problem n) s good) f h
    (count_valid (M:=problem n) s h4 good) _ candidate
  exact ⟨_,a,w,r,l,c,fit,start,First.columns_sum (rule:=adjust (w.rule b f (problem n) m) h r) ready start valid labels fit.toColumns⟩

#print axioms count_nonneg
#print axioms count_valid
#print axioms terminal
#print axioms select_graph
end
end Erdos151.PriceCheck.Paired.Live.Fringe
