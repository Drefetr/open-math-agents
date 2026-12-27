import BarePrices
import EightTrial

/-! Count bare edges from survivors into the erased set. The deletion
    identity bounds the search by (k+1)(C-8). Neither argument needs
    any equality between the two terminal degrees of an inactive row. -/
namespace Erdos151.PriceCheck.Paired.Live.Bare
open Eight (mass mass_nonneg indicator)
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
  {rate price fee : ℤ} {u : CutRow} {credit : ℕ}

def count {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (z : Fin n) :=
  (∑ y ∈ T.erase z ∩ activeSet G, (label G T z y).loss).toNat

theorem count_eq {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (z : Fin n) :
    (count G T z : ℤ) = ∑ y ∈ T.erase z ∩ activeSet G, (label G T z y).loss :=
  Int.toNat_of_nonneg (sum_nonneg fun _ _ => into_nonneg _ _ _)

theorem record_eq (s : Series M.C M.q M.beta G T z D univ k p) (v : Bool → Fin M.n → ℕ) :
    (count G T z : ℤ) = (Trial.record G T z D v).seven.crossing := by
  rw [count_eq, Trial.crossing_record s]
  rfl

/-- Each deleted vertex has at least eight initially active marked
    neighbours. Its contribution 2B-b-h is at most b, hence at most C-8. -/
theorem count_le {s : ℕ} {t : Trial M.n} (ready : t.Ready s k)
    (valid : ∀ i, M.valid (t.row i))
    (top : ∀ i ∈ insert t.last t.pre, t.B i ≤ (t.row i).b) :
    t.seven.crossing ≤ (ceiling M k : ℤ) := by
  have last : t.last ∉ t.pre := fun e => (ready.before _ e).2 rfl
  change ∑ i ∈ insert t.last t.pre, (2*t.B i - (t.row i).b - (t.row i).h) ≤ _
  calc
    _ ≤ ∑ _i ∈ insert t.last t.pre, ((M.C-8:ℕ):ℤ) := by
      refine sum_le_sum fun i hi => ?_
      have on : (t.row i).live = true := by
        rcases mem_insert.mp hi with rfl|h
        · exact ready.live
        · exact (ready.before _ h).1
      have budget : (t.row i).m + (t.row i).b ≤ M.C := (valid i).2.1
      have qm := (valid i).2.2.2.1
      have lo := (valid i).2.2.2.2 on
      have := top i hi
      omega
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_insert_of_notMem last,ready.erased,
        ceiling,Nat.cast_mul]

theorem terminal
    (floor : ChildFloor M) (s : Series M.C M.q M.beta G T z D univ k p)
    (L : Ledger M.C M.q M.beta G (T.erase z) k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G M.C) (small : M.C ≤ 23) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (low : ∀ y ∈ liveSet G T, -m ≤ adaptiveScore M.C G T y)
    (fit : Fits (actual G T z D (fun i => graphDegree (side (untrimmed good) i)))
      (supports (counts G T z D (fun i => graphDegree (side (untrimmed good) i))))
      (counts G T z D (fun i => graphDegree (side (untrimmed good) i))).1.toNat
      (mass G T z (fun i => graphDegree (side (untrimmed good) i))).toNat (count G T z) u M d w rate price fee (supportSize G) k m l credit) :
    let b := actual G T z D (fun i => graphDegree (side (untrimmed good) i))
    let f := supports (counts G T z D (fun i => graphDegree (side (untrimmed good) i)))
    let r := w.base.base.base.base.base.base.base.base.rule M m
    let t := Trial.record G T z D (fun i => graphDegree (side (untrimmed good) i));
    -(d.b.paid:ℤ)*(graphWidth G-p-2*a) - d.b.inactive*(loadOn G univ (univ \ activeSet G)-U) +
        r.bonus M + Layers.targets b w.base.base.fees + Shared.targets b w.base.fees + targets b f w.fees +
          rate * ((counts G T z D (fun i => graphDegree (side (untrimmed good) i))).1.toNat:ℤ) +
          price * ((mass G T z (fun i => graphDegree (side (untrimmed good) i))).toNat:ℤ) +
          fee * (count G T z : ℤ) ≤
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
    (fun x v u => rate * Fork.fringe x v u + price * indicator x v u + fee * u.loss) floor s L h4 cap small good low fit.funded fit.idle
    (fun x on i j hi hj width u ok => by
      rw [add_assoc,← add_assoc _ (_ + _) (fee * _),← add_assoc _ (rate * _) (price * _)]
      exact fit.pair x on i j hi hj width u ok)
  intro b f r t
  rw [Int.toNat_of_nonneg Fringe.count_nonneg,Int.toNat_of_nonneg mass_nonneg,count_eq,
    add_assoc _ _ (fee * _),add_assoc _ (rate * _) (_ + _),← add_assoc (rate * _) (price * _) (fee * _)]
  simp only [sum_add_distrib,← mul_sum] at step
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
    let light := (mass G T z v).toNat
    ∃ u a w rate price fee l c, Fits b f h light (count G T z) u (problem n) a w rate price fee (supportSize G) k m l c ∧
      First.AtStart (p:=problem n) t u ∧
      (∑ i ∈ t.pre, (pick (problem n) a m (t.row i) true (t.e i) (t.B i) +
        (w.rule b f (problem n) m).deletion true (t.e i))) + c ≤ (k:ℤ)*l.pre := by
  intro v t b f h light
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
  have bound : count G T z ≤ ceiling (problem n) k := by
    have top : ∀ i ∈ insert t.last t.pre, t.B i ≤ (t.row i).b := by
      intro j hj
      have gone : j ∈ univ \ T.erase z := by
        rcases mem_insert.mp hj with rfl|hp
        · simp
        · exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp hp).2 (mem_erase.mp h).2⟩
      exact (Erdos151.Cap21.label_bounds s h4 cap gone).2.2.2.2.1
    have le := count_le (M:=problem n) ready valid top
    have le := (record_eq (M:=problem n) s v).trans_le le
    exact_mod_cast le
  rw [Cell,if_neg (Nat.ne_of_gt pos)] at cell
  obtain ⟨a,w,r,d,j,l,c,fit⟩ := cell b (coupled (M:=problem n) s good) f h light
    (Eight.count_valid (M:=problem n) s h4 good) _ bound _ candidate
  exact ⟨_,a,w,r,d,j,l,c,fit,start,First.columns_sum
    (rule:=rule w b f (problem n) m h light (count G T z) r d j) ready start valid labels fit.toColumns⟩

#print axioms count_eq
#print axioms record_eq
#print axioms count_le
#print axioms terminal
#print axioms select_graph
end
end Erdos151.PriceCheck.Paired.Live.Bare
