import FirstTrial
import PairedBridge
import GroupPrice21

/-! Specialize first-row selection to a graph series and reuse the
    terminal estimate unchanged. -/
namespace Erdos151.PriceCheck.Paired.Live.First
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

  {u : CutRow} {credit : ℕ}

theorem terminal
    (floor : ChildFloor M) (s : Series M.C M.q M.beta G T z D univ k p)
    (L : Ledger M.C M.q M.beta G (T.erase z) k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G M.C) (small : M.C ≤ 23) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (low : ∀ y ∈ liveSet G T, -m ≤ adaptiveScore M.C G T y)
    (fit : Fits (actual G T z D (fun i => graphDegree (side (untrimmed good) i)))
      (supports (counts G T z D (fun i => graphDegree (side (untrimmed good) i))))
      u M d w (supportSize G) k m l credit) :
    let b := actual G T z D (fun i => graphDegree (side (untrimmed good) i))
    let f := supports (counts G T z D (fun i => graphDegree (side (untrimmed good) i)))
    let r := w.base.base.base.base.base.base.base.base.rule M m
    let t := Trial.record G T z D (fun i => graphDegree (side (untrimmed good) i));
    -(d.b.paid:ℤ)*(graphWidth G-p-2*a) - d.b.inactive*(loadOn G univ (univ \ activeSet G)-U) +
        r.bonus M + Layers.targets b w.base.base.fees + Shared.targets b w.base.fees + targets b f w.fees ≤
      2*((M.n-supportSize G:ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1):ℕ):ℤ)*l.d1 +
      (∑ y ∈ T.erase z ∩ activeSet G, d.cost (cutRow G y)) +
      r.final (t.e z) + (∑ x ∈ univ \ T.erase z, extraO w.base.base.base.base.base.base.base.charges (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Initial.overflows w.base.base.base.base.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Five.overflows w.base.base.base.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Nine.overflows w.base.base.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Layers.overflows w.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Shared.overflows w.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, overflows f w.fees (t.e x)) +
      (d.crossing:ℤ)*t.seven.crossing + (d.b.paid:ℤ)*t.seven.slack2 :=
  Fork.terminalOf floor s L h4 cap small good low fit.funded fit.idle fit.pair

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
    ∃ u a w l c, Fits b f u (problem n) a w (supportSize G) k m l c ∧
      AtStart (p:=problem n) t u ∧
      (∑ i ∈ t.pre, (pick (problem n) a m (t.row i) true (t.e i) (t.B i) +
        (w.rule b f (problem n) m).deletion true (t.e i))) + c ≤ (k:ℤ)*l.pre := by
  intro v t b f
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
  obtain ⟨x,start,a,w,l,c,fit⟩ := select ready pos valid
    (fun i hi => (labels i hi).2.2.2.2) cell b (coupled (M:=problem n) s good) f
  exact ⟨x,a,w,l,c,fit,start,first_sum ready start valid labels fit⟩

#print axioms terminal
#print axioms select_graph
end
end Erdos151.PriceCheck.Paired.Live.First
