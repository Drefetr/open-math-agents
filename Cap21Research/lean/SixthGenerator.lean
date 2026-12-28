import FifthGenerator
import SixthPrices

/-! Enumerate compatible sixth states for each ordered quintuple. The earlier
    checker remains a fast path, including for fewer than six steps. -/
namespace Erdos151.PriceCheck.Paired.Live.Sixth
open Second (State)
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Layers (branches)
open First (allowed mem_row)
open ZCount (amounts)

structure Direction where
  base : ZCount.Direction
  premium : Premium

def states (p : Model) (m : ℤ) (z : CutRow) (v i j g : State) :=
  (allowed p z).flatMap fun x =>
    (((labels x).map fun t => State.mk x t.1 t.2).filter fun u =>
      decide (m ≤ p.height u.e u.B ∧ compatible z v i j g u))

def chosen (p : Model) (a : HostScalar.Direction) (m : ℤ) (z : CutRow) (v i j g u : State)
    (c : Premium) (pre : Bool) :=
  (allowed p z).flatMap fun x =>
    ((labels x).filter fun t =>
      if pre then decide (m ≤ p.height t.1 t.2)
      else decide (p.height t.1 t.2 ≤ m)).map fun t =>
        pick p a.base m x pre t.1 t.2 + a.rule.deletion pre t.1 +
          (if pre then c.pay z v i j g u x t.1 t.2 else 0)

def price (p : Model) (a : HostScalar.Direction) (s k : ℕ) (m : ℤ) (z : CutRow)
    (v i j g u : State) (c : Premium) : Erdos151.Cap19.Bounds :=
  {First.price p a s k m z with pre := estimate (chosen p a m z v i j g u c true)}

def accepts (p : Model) (d : Direction) (s k : ℕ) (m : ℤ) (z : CutRow) (v i j g u : State) :=
  let a := d.base.scalar p m
  let l := price p a s k m z v i j g u d.premium
  decide (a.reserve ≤ a.b.paid ∧
    p.total l s k < p.target a.b s k m + a.rule.bonus p + d.premium.target z v i j g u)

variable {p : Model} {s k : ℕ} {m : ℤ} {z : CutRow} {v i j g u : State}

theorem mem_states (ok : Candidate p m z v i j g u) : u ∈ states p m z v i j g := by
  obtain ⟨valid,on,cap,lo,hi,left,right,hit,compat⟩ := ok
  exact List.mem_flatMap.mpr ⟨u.x,List.mem_filter.mpr ⟨mem_row valid on,decide_eq_true cap⟩,
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(u.e,u.B),in_labels lo hi left right,rfl⟩,
      decide_eq_true ⟨hit,compat⟩⟩⟩

theorem sound {d : Direction} (ok : accepts p d s k m z v i j g u) :
    let a := d.base.scalar p m
    let l := price p a s k m z v i j g u d.premium
    let r := d.base.base.base.base.base
    Fits r.branch r.support d.base.base.base.base.amount d.base.base.base.light d.base.base.count
      d.base.high z v i j g u p (HostScalar.offer p a k m) r.rates d.base.base.base.base.rate
      d.base.base.base.price d.base.base.fee d.base.tax s k m l d.premium := by
  intro a l r
  obtain ⟨budget,strict⟩ := of_decide_eq_true ok
  refine ⟨⟨?_,?_,?_,?_,?_,?_,strict⟩,budget⟩
  · intro x vx on
    exact estimate_upper (List.mem_map.mpr ⟨x,mem_row vx on,rfl⟩ :
      p.host a.b s x ∈ (allRows p false).map (p.host a.b s))
  · intro x vx on cap
    exact estimate_upper (List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨mem_row vx on,decide_eq_true cap⟩,rfl⟩ :
      p.stay a.b m x + HostScalar.cost p a k m x ∈
        (allowed p z).map (fun y => p.stay a.b m y + HostScalar.cost p a k m y))
  · intro x vx on cap e B lo hi left right hit
    change _ ≤ estimate (chosen p a m z v i j g u d.premium true)
    apply estimate_upper
    exact List.mem_flatMap.mpr ⟨x,List.mem_filter.mpr ⟨mem_row vx on,decide_eq_true cap⟩,
      List.mem_map.mpr ⟨(e,B),List.mem_filter.mpr ⟨in_labels lo hi left right,decide_eq_true hit⟩,rfl⟩⟩
  · intro x vx on cap e B lo hi left right hit
    change _ ≤ estimate (First.chosen p a m z false)
    apply estimate_upper
    exact List.mem_flatMap.mpr ⟨x,List.mem_filter.mpr ⟨mem_row vx on,decide_eq_true cap⟩,
      List.mem_map.mpr ⟨(e,B),List.mem_filter.mpr ⟨in_labels lo hi left right,decide_eq_true hit⟩,rfl⟩⟩
  · intro i hi
    exact estimate_upper (List.mem_map.mpr ⟨i,in_interval (Nat.zero_le _) hi,rfl⟩ :
      p.line a.b k false i ∈ (interval 0 p.C).map (p.line a.b k false))
  · intro x _ i j hi hj width u cond
    change _ ≤ 2*(0:ℤ) + HostScalar.cost p a k m x
    rw [mul_zero,zero_add]
    exact HostScalar.cost_bound (k:=k) a x hi hj width cond

def checkCell (p : Model) (old first : List Fork.Direction) (prior : List Fringe.Direction)
    (eight : List Eight.Direction) (bare : List Bare.Direction) (high : List ZCount.Direction)
    (two : List Second.Direction) (three : List Third.Direction) (four : List Fourth.Direction)
    (five : List Fifth.Direction) (ds : List Direction)
    (s k : ℕ) (m : ℤ) :=
  Fifth.checkCell p old first prior eight bare high two three four five s k m ||
    (decide (6 ≤ k) && (branches k).all fun b => Fork.choices.all fun f =>
      (Eight.amounts s k b f).all fun u => (interval 0 (Bare.ceiling p k)).all fun X =>
        (amounts k f).all fun Z => (First.roots p m).all fun z =>
          (Second.states p m z).all fun v => (Third.states p m z v).all fun i =>
          (Fourth.states p m z v i).all fun j => (Fifth.states p m z v i j).all fun g =>
          (states p m z v i j g).all fun u₆ => ds.any fun offer =>
          let d := offer.base
          let r := d.base.base.base.base
          decide (r.branch = b ∧ r.support = f ∧ d.base.base.base.amount = u.1 ∧
            d.base.base.light = u.2 ∧ d.base.count = X ∧ d.high = Z) &&
          accepts p offer s k m z v i j g u₆)

theorem checkCell_sound {old first prior eight bare high two three four five ds}
    (ok : checkCell p old first prior eight bare high two three four five ds s k m) : Cell p s k m := by
  rcases Bool.or_eq_true_iff.mp ok with prev|more
  · exact inherit_cell (Fifth.checkCell_sound prev)
  obtain ⟨pos,all⟩ := Bool.and_eq_true_iff.mp more
  rw [Cell,if_neg (not_lt.mpr (of_decide_eq_true pos))]
  intro b hb f h t fit X hx Z hZ z hz v hv i hi j hj g hg u hu
  have fs := List.all_eq_true.mp (List.all_eq_true.mp all b (Layers.mem_branches.mpr hb)) f
    (Fork.mem_choices f)
  have xs := List.all_eq_true.mp fs (h,t) (Eight.mem_amounts.mpr fit)
  have zs := List.all_eq_true.mp xs X (in_interval (Nat.zero_le _) hx)
  have roots := List.all_eq_true.mp zs Z (ZCount.mem_amounts.mpr hZ)
  have mem : z ∈ First.roots p m :=
    List.mem_filter.mpr ⟨First.mem_row hz.1 hz.2.1,decide_eq_true hz.2.2⟩
  obtain ⟨d,_,test⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp roots z mem) v
      (Second.mem_states hv)) i (Third.mem_states hi)) j (Fourth.mem_states hj)) g (Fifth.mem_states hg)) u (mem_states hu))
  obtain ⟨same,okd⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := of_decide_eq_true same
  exact ⟨_,_,_,_,_,_,_,_,sound okd⟩

#print axioms mem_states
#print axioms sound
#print axioms checkCell_sound
end Erdos151.PriceCheck.Paired.Live.Sixth
