import HostRule
import LiveGenerator

/-! Scalar generator over all hosts, pair sums, live labels and
    deletion states, including interior bare-degree choices. -/
namespace Erdos151.PriceCheck.Paired.Live.HostScalar
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds Bid)

structure Direction where
  b : Bid
  crossing : ℕ
  rule : HostRule
  reserve : ℕ

def Direction.base (a : Direction) : Offer := ⟨a.b,a.crossing,0,fun _ => 0⟩

/-- Best split into two degrees at the given sum. -/
def degreePrice (p : Model) (a : Direction) (k t : ℕ) : ℤ :=
  estimate (((interval 0 p.C).filter fun i => decide (i ≤ t ∧ t-i ≤ p.C)).map fun i =>
    p.line a.b k true i + p.line a.b k true (t-i))

def cost (p : Model) (a : Direction) (k : ℕ) (m : ℤ) (x : CutRow) : ℤ :=
  estimate ((interval 0 (2*p.C)).flatMap fun (t : ℕ) =>
    if (t:ℤ) ≤ x.width then
      let v := degreePrice p a k t
      ((states x).filter fun u => decide (Valid (m+2*p.width) x t u)).map fun u =>
        v + a.rule.reward a.base x t u
    else [])

def offer (p : Model) (a : Direction) (k : ℕ) (m : ℤ) : Offer :=
  {a.base with cost := cost p a k m}

def chosen (p : Model) (a : Direction) (m : ℤ) (pre : Bool) : List ℤ :=
  (allRows p true).flatMap fun x =>
    ((labels x).filter fun t =>
      if pre then decide (m ≤ p.height t.1 t.2)
      else decide (p.height t.1 t.2 ≤ m)).map fun t =>
        pick p a.base m x pre t.1 t.2 + a.rule.deletion pre t.1

def price (p : Model) (a : Direction) (s k : ℕ) (m : ℤ) : Bounds :=
  ⟨estimate ((allRows p true).map fun x => p.stay a.b m x + cost p a k m x),
   estimate (chosen p a m true),estimate (chosen p a m false),idleEstimate p a.b s,
   estimate ((interval 0 p.C).map (p.line a.b k false)),0⟩

def accepts (p : Model) (a : Direction) (s k : ℕ) (m : ℤ) : Bool :=
  decide (a.reserve ≤ a.b.paid ∧
    p.total (price p a s k m) s k < p.target a.b s k m + a.rule.bonus p)

variable {p : Model} {a : Direction} {s k : ℕ} {m : ℤ}

private theorem mem {x : CutRow} {live : Bool} (v : p.valid x) (on : x.live = live) :
    x ∈ allRows p live := by
  obtain ⟨h,r⟩ := in_rows v on
  exact List.mem_flatMap.mpr ⟨_,in_interval (Nat.zero_le _) h,r⟩

private theorem selected (a : Direction) {x : CutRow} (v : p.valid x) (on : x.live = true)
    {e B : ℤ} (lo : 0 ≤ e) (hi : e ≤ x.excess) (left : x.h ≤ B) (right : B ≤ x.b)
    {pre : Bool} (hit : if pre then m ≤ p.height e B else p.height e B ≤ m) :
    pick p a.base m x pre e B + a.rule.deletion pre e ≤
      estimate (chosen p a m pre) := by
  apply estimate_upper
  refine List.mem_flatMap.mpr ⟨x,mem v on,List.mem_map.mpr
    ⟨(e,B),List.mem_filter.mpr ⟨in_labels lo hi left right,?_⟩,rfl⟩⟩
  cases pre <;> exact decide_eq_true hit

theorem cost_bound (a : Direction) (x : CutRow) {i j : ℕ} (hi : i ≤ p.C) (hj : j ≤ p.C)
    (w : (i:ℤ)+j ≤ x.width) {u : Label} (valid : Valid (m+2*p.width) x ((i:ℤ)+j) u) :
    p.line a.b k true i + p.line a.b k true j + a.rule.reward a.base x ((i:ℤ)+j) u ≤
    cost p a k m x := by
  have split : p.line a.b k true i + p.line a.b k true j ≤ degreePrice p a k (i+j) := by
    apply estimate_upper
    refine List.mem_map.mpr ⟨i,List.mem_filter.mpr
      ⟨in_interval (Nat.zero_le _) hi,decide_eq_true (by omega)⟩,?_⟩
    simp
  refine (add_le_add_left split _).trans (estimate_upper ?_)
  refine List.mem_flatMap.mpr ⟨i+j,in_interval (Nat.zero_le _) (by omega),?_⟩
  simp only [Nat.cast_add,if_pos w]
  exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨in_states valid,decide_eq_true valid⟩,rfl⟩

/-- The survivor reward is fixed before the offer cost is filled in. -/
theorem sound (same : a.rule.reward (offer p a k m) = a.rule.reward a.base)
    (ok : accepts p a s k m) :
    HostPriced p (offer p a k m) a.rule s k m (price p a s k m) ∧ a.reserve ≤ a.b.paid := by
  obtain ⟨budget,strict⟩ := of_decide_eq_true ok
  refine ⟨⟨?_,?_,?_,?_,?_,?_,strict⟩,budget⟩
  · intro x v on
    exact estimate_upper (List.mem_map.mpr ⟨x,mem v on,rfl⟩ :
      p.host a.b s x ∈ (allRows p false).map (p.host a.b s))
  · intro x v on
    exact estimate_upper (List.mem_map.mpr ⟨x,mem v on,rfl⟩ :
      p.stay a.b m x + cost p a k m x ∈
        (allRows p true).map (fun y => p.stay a.b m y + cost p a k m y))
  · intro x v on e B lo hi left right hit
    exact selected (pre:=true) a v on lo hi left right hit
  · intro x v on e B lo hi left right hit
    exact selected (pre:=false) a v on lo hi left right hit
  · intro i hi
    exact estimate_upper (List.mem_map.mpr ⟨i,in_interval (Nat.zero_le _) hi,rfl⟩ :
      p.line a.b k false i ∈ (interval 0 p.C).map (p.line a.b k false))
  · intro x _ i j hi hj w u valid
    change _ ≤ 2*(0:ℤ) + cost p a k m x
    rw [mul_zero,zero_add]
    rw [same]
    exact cost_bound a x hi hj w valid

#print axioms sound
end Erdos151.PriceCheck.Paired.Live.HostScalar
