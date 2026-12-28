import FifthPrices
import FifthTrial
import ZTrial

/-! Fund the preliminary premium on five distinct vertices. Score ties do not
    contribute to the four strictly-higher counts. -/
namespace Erdos151.PriceCheck.Paired.Live.Fifth
open Second (State)
open ZCount (number number_valid number_eq rule)
open Bare (count count_eq record_eq count_le ceiling)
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
  {rate price fee tax : ℤ} {u : CutRow} {v₂ v₃ v₄ v₅ : State} {credit : Premium}


private theorem pair_pay {t : Trial M.n} {x y : Fin M.n}
    (order : t.ordered x y) (c : Second.Premium) :
    c.target (t.row x) (t.state y) ≤
      ∑ i ∈ t.pre, c.pay (t.row x) (t.state y) (t.row i) (t.e i) (t.B i) := by
  obtain ⟨hx,hy,ne,e,B,mx,_,top⟩ := order
  let pay := fun i => c.pay (t.row x) (t.state y) (t.row i) (t.e i) (t.B i)
  have lower : c.target (t.row x) (t.state y) ≤ ∑ i ∈ t.pre, pay i := by
    have nonneg : 0 ≤ ∑ i ∈ (t.pre.erase x).erase y, pay i := by
      apply sum_nonneg
      intro i hi
      obtain ⟨neq,mem⟩ := mem_erase.mp (mem_erase.mp hi).2
      have le : ¬(t.state y).score < 3*t.e i+2*t.B i := not_lt.mpr (top i mem neq)
      simp only [pay,Second.Premium.pay,if_neg le]
      split <;> split <;> omega
    rw [← sum_erase_add _ _ hx,← sum_erase_add _ _ (mem_erase.mpr ⟨ne,hy⟩)]
    have one : First.matchesRow (t.row x) (t.row x) (t.e x) (t.B x) :=
      ⟨First.same_iff.mpr rfl,e,B⟩
    have two : (t.state y).hit (t.row y) (t.e y) (t.B y) :=
      ⟨First.same_iff.mpr rfl,rfl,rfl⟩
    have le : ¬(t.state y).score < 3*t.e y+2*t.B y := lt_irrefl _
    have fx : pay x = (c.one:ℤ) +
        (if (t.state y).hit (t.row x) (t.row x).excess (t.row x).b then (c.two:ℤ) else 0) +
        (if (t.state y).score < Trial.initial (t.row x) then c.higher else 0) := by
      simp only [pay,Second.Premium.pay,if_pos one]
      rw [e,B]; rfl
    have fy : (c.two:ℤ) ≤ pay y := by
      simp only [pay,Second.Premium.pay,if_pos two,if_neg le]
      split <;> omega
    rw [fx,Second.Premium.target]
    omega
  exact lower

private theorem triple_pay {t : Trial M.n} {x y u : Fin M.n} (order : t.triple x y u)
    (c : Third.Premium) :
    c.target (t.row x) (t.state y) (t.state u) ≤
      ∑ i ∈ t.pre, c.pay (t.row x) (t.state y) (t.state u) (t.row i) (t.e i) (t.B i) := by
  obtain ⟨old,hu,ux,uy,_,top⟩ := order
  have pair := pair_pay old c.base
  obtain ⟨hx,hy,ne,e,B,_⟩ := old
  let s := t.state u
  let unit := fun i => if s.hit (t.row i) (t.e i) (t.B i) then (c.three:ℤ) else 0
  let above := fun i => if s.score < 3*t.e i+2*t.B i then c.high else 0
  have ymem := mem_erase.mpr ⟨ne,hy⟩
  have umem := mem_erase.mpr ⟨uy,mem_erase.mpr ⟨ux,hu⟩⟩
  have many : (c.three:ℤ)*Third.copies (t.row x) (t.state y) s ≤ ∑ i ∈ t.pre, unit i := by
    have rest : 0 ≤ ∑ i ∈ ((t.pre.erase x).erase y).erase u, unit i :=
      sum_nonneg (fun _ _ => by unfold unit; split <;> omega)
    have hit : s.hit (t.row u) (t.e u) (t.B u) := ⟨First.same_iff.mpr rfl,rfl,rfl⟩
    rw [← sum_erase_add _ _ hx,← sum_erase_add _ _ ymem,← sum_erase_add _ _ umem]
    simp only [unit,if_pos hit,Third.copies,e,B,mul_add,mul_ite,mul_one,mul_zero]
    change _ ≤ _ + _ + (if s.hit (t.state y).x (t.state y).e (t.state y).B then (c.three:ℤ) else 0) + _
    unfold unit at rest
    omega
  have extra : c.high * Third.higher (t.row x) (t.state y) s = ∑ i ∈ t.pre, above i := by
    have zero : ∑ i ∈ (t.pre.erase x).erase y, above i = 0 := by
      apply sum_eq_zero
      intro i hi
      obtain ⟨iy,h⟩ := mem_erase.mp hi
      obtain ⟨ix,mem⟩ := mem_erase.mp h
      exact if_neg (not_lt.mpr (top i mem ix iy))
    rw [← sum_erase_add _ _ hx,← sum_erase_add _ _ ymem,zero,zero_add]
    simp only [Third.higher,above,e,B,mul_add,mul_ite,mul_one,mul_zero]
    rw [add_comm]
    rfl
  simp only [Third.Premium.pay,Third.Premium.target,sum_add_distrib]
  exact add_le_add (add_le_add pair many) extra.le

private theorem quad_pay {t : Trial M.n} {x y u j : Fin M.n} (order : t.quadruple x y u j)
    (c : Fourth.Premium) :
    c.target (t.row x) (t.state y) (t.state u) (t.state j) ≤
      ∑ i ∈ t.pre, c.pay (t.row x) (t.state y) (t.state u) (t.state j) (t.row i) (t.e i) (t.B i) := by
  obtain ⟨old,hj,jx,jy,ju,_,top⟩ := order
  have pair := triple_pay old c.base
  obtain ⟨⟨hx,hy,ne,e,B,_⟩,hu,ux,uy,_⟩ := old
  let s := t.state j
  let unit := fun i => if s.hit (t.row i) (t.e i) (t.B i) then (c.four:ℤ) else 0
  let above := fun i => if s.score < 3*t.e i+2*t.B i then c.high else 0
  have ymem := mem_erase.mpr ⟨ne,hy⟩
  have umem := mem_erase.mpr ⟨uy,mem_erase.mpr ⟨ux,hu⟩⟩
  have jmem := mem_erase.mpr ⟨ju,mem_erase.mpr ⟨jy,mem_erase.mpr ⟨jx,hj⟩⟩⟩
  have many : (c.four:ℤ)*Fourth.copies (t.row x) (t.state y) (t.state u) s ≤ ∑ i ∈ t.pre, unit i := by
    have rest : 0 ≤ ∑ i ∈ (((t.pre.erase x).erase y).erase u).erase j, unit i :=
      sum_nonneg (fun _ _ => by unfold unit; split <;> omega)
    have hit : s.hit (t.row j) (t.e j) (t.B j) := ⟨First.same_iff.mpr rfl,rfl,rfl⟩
    rw [← sum_erase_add _ _ hx,← sum_erase_add _ _ ymem,← sum_erase_add _ _ umem,← sum_erase_add _ _ jmem]
    simp only [unit,if_pos hit,Fourth.copies,Third.copies,e,B,mul_add,mul_ite,mul_one,mul_zero]
    change _ ≤ _ + _ + (if s.hit (t.state u).x (t.state u).e (t.state u).B then (c.four:ℤ) else 0) +
      (if s.hit (t.state y).x (t.state y).e (t.state y).B then (c.four:ℤ) else 0) + _
    unfold unit at rest
    omega
  have extra : c.high * Fourth.higher (t.row x) (t.state y) (t.state u) s = ∑ i ∈ t.pre, above i := by
    have zero : ∑ i ∈ ((t.pre.erase x).erase y).erase u, above i = 0 := by
      apply sum_eq_zero
      intro i hi
      obtain ⟨iu,hy⟩ := mem_erase.mp hi
      obtain ⟨iy,h⟩ := mem_erase.mp hy
      obtain ⟨ix,mem⟩ := mem_erase.mp h
      exact if_neg (not_lt.mpr (top i mem ix iy iu))
    rw [← sum_erase_add _ _ hx,← sum_erase_add _ _ ymem,← sum_erase_add _ _ umem,zero,zero_add]
    simp only [Fourth.higher,Third.higher,above,e,B,mul_add,mul_ite,mul_one,mul_zero]
    simp only [Trial.state,Second.State.score,Trial.initial]
    ac_rfl
  simp only [Fourth.Premium.pay,Fourth.Premium.target,sum_add_distrib]
  exact add_le_add (add_le_add pair many) extra.le

private theorem last_pay {t : Trial M.n} {x y u j g : Fin M.n} (order : t.quintuple x y u j g)
    (c : Premium) :
    c.target (t.row x) (t.state y) (t.state u) (t.state j) (t.state g) ≤
      ∑ i ∈ t.pre, c.pay (t.row x) (t.state y) (t.state u) (t.state j) (t.state g) (t.row i) (t.e i) (t.B i) := by
  obtain ⟨old,hg,gx,gy,gu,gj,_,top⟩ := order
  have pair := quad_pay old c.base
  obtain ⟨⟨⟨hx,hy,ne,e,B,_⟩,hu,ux,uy,_⟩,hj,jx,jy,ju,_⟩ := old
  let s := t.state g
  let unit := fun i => if s.hit (t.row i) (t.e i) (t.B i) then (c.five:ℤ) else 0
  let above := fun i => if s.score < 3*t.e i+2*t.B i then c.high else 0
  have ymem := mem_erase.mpr ⟨ne,hy⟩
  have umem := mem_erase.mpr ⟨uy,mem_erase.mpr ⟨ux,hu⟩⟩
  have jmem := mem_erase.mpr ⟨ju,mem_erase.mpr ⟨jy,mem_erase.mpr ⟨jx,hj⟩⟩⟩
  have gmem := mem_erase.mpr ⟨gj,mem_erase.mpr ⟨gu,mem_erase.mpr ⟨gy,mem_erase.mpr ⟨gx,hg⟩⟩⟩⟩
  have many : (c.five:ℤ)*copies (t.row x) (t.state y) (t.state u) (t.state j) s ≤ ∑ i ∈ t.pre, unit i := by
    have rest : 0 ≤ ∑ i ∈ ((((t.pre.erase x).erase y).erase u).erase j).erase g, unit i :=
      sum_nonneg (fun _ _ => by unfold unit; split <;> omega)
    have hit : s.hit (t.row g) (t.e g) (t.B g) := ⟨First.same_iff.mpr rfl,rfl,rfl⟩
    rw [← sum_erase_add _ _ hx,← sum_erase_add _ _ ymem,← sum_erase_add _ _ umem,← sum_erase_add _ _ jmem,
      ← sum_erase_add _ _ gmem]
    simp only [unit,if_pos hit,copies,Fourth.copies,Third.copies,e,B,mul_add,mul_ite,mul_one,mul_zero]
    change _ ≤ _ + _ + (if s.hit (t.state j).x (t.state j).e (t.state j).B then (c.five:ℤ) else 0) +
      (if s.hit (t.state u).x (t.state u).e (t.state u).B then (c.five:ℤ) else 0) +
      (if s.hit (t.state y).x (t.state y).e (t.state y).B then (c.five:ℤ) else 0) + _
    unfold unit at rest
    omega
  have extra : c.high * higher (t.row x) (t.state y) (t.state u) (t.state j) s = ∑ i ∈ t.pre, above i := by
    have zero : ∑ i ∈ (((t.pre.erase x).erase y).erase u).erase j, above i = 0 := by
      apply sum_eq_zero
      intro i hi
      obtain ⟨ij,hu⟩ := mem_erase.mp hi
      obtain ⟨iu,hy⟩ := mem_erase.mp hu
      obtain ⟨iy,h⟩ := mem_erase.mp hy
      obtain ⟨ix,mem⟩ := mem_erase.mp h
      exact if_neg (not_lt.mpr (top i mem ix iy iu ij))
    rw [← sum_erase_add _ _ hx,← sum_erase_add _ _ ymem,← sum_erase_add _ _ umem,
      ← sum_erase_add _ _ jmem,zero,zero_add]
    simp only [higher,Fourth.higher,Third.higher,above,e,B,mul_add,mul_ite,mul_one,mul_zero]
    simp only [Trial.state,Second.State.score,Trial.initial]
    ac_rfl
  simp only [Premium.pay,Premium.target,sum_add_distrib]
  exact add_le_add (add_le_add pair many) extra.le

theorem columns_sum {t : Trial M.n} {x y u j g : Fin M.n} {r : HostRule} {size : ℕ}
    (ready : t.Ready size k) (order : t.quintuple x y u j g)
    (valid : ∀ i, M.valid (t.row i))
    (labels : ∀ i ∈ t.pre, 0 ≤ t.e i ∧ t.e i ≤ (t.row i).excess ∧
      (t.row i).h ≤ t.B i ∧ t.B i ≤ (t.row i).b ∧ m ≤ M.height (t.e i) (t.B i))
    (fit : Columns (t.row x) (t.state y) (t.state u) (t.state j) (t.state g) credit M d r size k m l) :
    (∑ i ∈ t.pre, (pick M d m (t.row i) true (t.e i) (t.B i) +
      r.deletion true (t.e i))) + credit.target (t.row x) (t.state y) (t.state u) (t.state j) (t.state g) ≤ (k:ℤ)*l.pre := by
  have lower := last_pay order credit
  have mx := order.1.1.1.2.2.2.2.2.1
  refine le_trans (add_le_add le_rfl lower) ?_
  rw [← sum_add_distrib,← ready.erased,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨lo,up,left,right,hit⟩ := labels i hi
  have on := (ready.before i hi).1
  exact fit.pre _ (valid i) on (mx i on) _ _ lo up left right hit

theorem terminal
    (floor : ChildFloor M) (s : Series M.C M.q M.beta G T z D univ k p)
    (L : Ledger M.C M.q M.beta G (T.erase z) k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G M.C) (small : M.C ≤ 23) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (low : ∀ y ∈ liveSet G T, -m ≤ adaptiveScore M.C G T y)
    (fit : Fits (actual G T z D (fun i => graphDegree (side (untrimmed good) i)))
      (supports (counts G T z D (fun i => graphDegree (side (untrimmed good) i))))
      (counts G T z D (fun i => graphDegree (side (untrimmed good) i))).1.toNat
      (mass G T z (fun i => graphDegree (side (untrimmed good) i))).toNat (count G T z)
      (number G T z D (fun i => graphDegree (side (untrimmed good) i)))
      u v₂ v₃ v₄ v₅ M d w rate price fee tax (supportSize G) k m l credit) :
    let b := actual G T z D (fun i => graphDegree (side (untrimmed good) i))
    let f := supports (counts G T z D (fun i => graphDegree (side (untrimmed good) i)))
    let r := w.base.base.base.base.base.base.base.base.rule M m
    let t := Trial.record G T z D (fun i => graphDegree (side (untrimmed good) i));
    -(d.b.paid:ℤ)*(graphWidth G-p-2*a) - d.b.inactive*(loadOn G univ (univ \ activeSet G)-U) +
        r.bonus M + Layers.targets b w.base.base.fees + Shared.targets b w.base.fees + targets b f w.fees +
          rate * ((counts G T z D (fun i => graphDegree (side (untrimmed good) i))).1.toNat:ℤ) +
          price * ((mass G T z (fun i => graphDegree (side (untrimmed good) i))).toNat:ℤ) +
          fee * (count G T z : ℤ) +
          tax * (number G T z D (fun i => graphDegree (side (untrimmed good) i)) : ℤ) ≤
      2*((M.n-supportSize G:ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1):ℕ):ℤ)*l.d1 +
      (∑ y ∈ T.erase z ∩ activeSet G, d.cost (cutRow G y)) +
      r.final (t.e z) + (∑ x ∈ univ \ T.erase z, extraO w.base.base.base.base.base.base.base.charges (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Initial.overflows w.base.base.base.base.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Five.overflows w.base.base.base.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Nine.overflows w.base.base.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Layers.overflows w.base.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, Shared.overflows w.base.fees (t.e x)) +
      (∑ x ∈ univ \ T.erase z, overflows f w.fees (t.e x)) +
      (d.crossing:ℤ)*t.seven.crossing + (d.b.paid:ℤ)*t.seven.slack2 +
      (∑ x ∈ univ \ T.erase z, tax * Fork.high (t.e x)) := by
  have step := Fork.terminalWith (M:=M) (d:=d) (w:=w) (m:=m) (l:=l)
    (fun x v u => rate * Fork.fringe x v u + price * indicator x v u + fee * u.loss) floor s L h4 cap small good low fit.funded fit.idle
    (fun x on i j hi hj width u ok => by
      rw [add_assoc,← add_assoc _ (_ + _) (fee * _),← add_assoc _ (rate * _) (price * _)]
      exact fit.pair x on i j hi hj width u ok)
  intro b f r t
  rw [← mul_sum,number_eq]
  refine add_le_add ?_ (le_of_eq (by rfl))
  rw [Int.toNat_of_nonneg Fringe.count_nonneg,Int.toNat_of_nonneg mass_nonneg,count_eq,
    add_assoc _ _ (fee * _),add_assoc _ (rate * _) (_ + _),← add_assoc (rate * _) (price * _) (fee * _)]
  simp only [sum_add_distrib,← mul_sum] at step
  exact step

open Erdos151.Cap21 Erdos151.Cap21.Paired

theorem select_graph {n : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)}
    {z : Fin n} {D : Fin n → Finset (Fin n)}
    (s : Series 21 20 16 G T z D univ k p) (five : 5 ≤ k)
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
    let Z := number G T z D v
    ∃ x y u g o a w rate price fee tax l c, Fits b f h light (count G T z) Z (t.row x) (t.state y) (t.state u) (t.state g) (t.state o) (problem n) a w
      rate price fee tax (supportSize G) k m l c ∧
      t.quintuple x y u g o ∧
      (∑ i ∈ t.pre, (pick (problem n) a m (t.row i) true (t.e i) (t.B i) +
        (rule w b f (problem n) m h light (count G T z) Z rate price fee tax).deletion true (t.e i))) + c.target (t.row x) (t.state y) (t.state u) (t.state g) (t.state o) ≤ (k:ℤ)*l.pre := by
  intro v t b f h light Z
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
  obtain ⟨i,j,u,g,o,order⟩ := Trial.quintuple_record s five v
  obtain ⟨hi,hj,_,e,B,mx,compat,_⟩ := id order.1.1.1
  have second : Second.Candidate (problem n) m (t.row i) (t.state j) := by
    have on := (ready.before j hj).1
    obtain ⟨lo,up,left,right,hit⟩ := labels j hj
    exact ⟨valid j,on,mx j on,lo,up,left,right,hit,compat⟩
  have third : Third.Candidate (problem n) m (t.row i) (t.state j) (t.state u) := by
    have hu := order.1.1.2.1
    have on := (ready.before u hu).1
    obtain ⟨lo,up,left,right,hit⟩ := labels u hu
    exact ⟨valid u,on,mx u on,lo,up,left,right,hit,order.1.1.2.2.2.2.1⟩
  have fourth : Fourth.Candidate (problem n) m (t.row i) (t.state j) (t.state u) (t.state g) := by
    have hg := order.1.2.1
    have on := (ready.before g hg).1
    obtain ⟨lo,up,left,right,hit⟩ := labels g hg
    exact ⟨valid g,on,mx g on,lo,up,left,right,hit,order.1.2.2.2.2.2.1⟩
  have fifth : Candidate (problem n) m (t.row i) (t.state j) (t.state u) (t.state g) (t.state o) := by
    have ho := order.2.1
    have on := (ready.before o ho).1
    obtain ⟨lo,up,left,right,hit⟩ := labels o ho
    exact ⟨valid o,on,mx o on,lo,up,left,right,hit,order.2.2.2.2.2.2.1⟩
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
  rw [Cell,if_neg (not_lt.mpr five)] at cell
  obtain ⟨a,w,r,d,j₀,q,l,c,fit⟩ := cell b (coupled (M:=problem n) s good) f h light
    (Eight.count_valid (M:=problem n) s h4 good) _ bound _ (number_valid (M:=problem n) s v) _ candidate _ second _ third _ fourth _ fifth
  exact ⟨i,j,u,g,o,a,w,r,d,j₀,q,l,c,fit,order,columns_sum
    (M:=problem n) (t:=t) (r:=rule w b f (problem n) m h light (count G T z) Z r d j₀ q) ready order valid labels fit.toColumns⟩

#print axioms columns_sum
#print axioms terminal
#print axioms select_graph
end
end Erdos151.PriceCheck.Paired.Live.Fifth
