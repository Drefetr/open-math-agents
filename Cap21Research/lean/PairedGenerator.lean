import PairedModel

/-! A scalar generator for paired directions. The single shift is the
    maximum residual over all supplied lines and all degrees up to the cap. -/
namespace Erdos151.PriceCheck.Paired
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial
open Erdos151.Cap19 (Bounds Bid)

structure Line where
  slope : ℤ
  intercept : ℤ

def Line.cost (l : Line) (x : CutRow) : ℤ :=
  2*l.intercept + l.slope*(if l.slope < 0 then x.width-x.excess-1 else x.width)

def adjust (h : Line) : List Line → CutRow → ℤ
  | [], x => h.cost x
  | l::ls, x => min (l.cost x) (adjust h ls x)

structure Direction where
  b : Bid
  crossing : ℕ
  penalty : ℕ
  head : Line
  more : List Line

def Direction.offer (a : Direction) : Offer :=
  ⟨a.b,a.crossing,a.penalty,adjust a.head a.more⟩

def Direction.lines (a : Direction) := a.head :: a.more

def shift (p : Model) (a : Direction) (k : ℕ) : ℤ :=
  estimate (a.lines.flatMap fun l => (interval 0 p.C).map fun d =>
    p.line a.b k true d - l.intercept - l.slope*d)

def choices (p : Model) (a : Offer) (m : ℤ) (pre : Bool) : List ℤ :=
  (allRows p true).flatMap fun x =>
    ((labels x).filter fun t =>
      if pre then decide (m ≤ p.height t.1 t.2)
      else decide (p.height t.1 t.2 ≤ m)).map fun t =>
        pick p a m x pre t.1 t.2

def price (p : Model) (a : Direction) (s k : ℕ) (m : ℤ) : Bounds :=
  ⟨estimate ((allRows p true).map fun x => p.stay a.b m x + a.offer.cost x),
   estimate (choices p a.offer m true),estimate (choices p a.offer m false),
   idleEstimate p a.b s,estimate ((interval 0 p.C).map (p.line a.b k false)),shift p a k⟩

def accepts (p : Model) (a : Direction) (s k : ℕ) (m : ℤ) : Bool :=
  decide a.offer.funded && a.lines.all (fun l => decide (-(a.penalty:ℤ) ≤ l.slope)) &&
  decide (p.total (price p a s k m) s k < p.target a.b s k m)

variable {p : Model} {a : Direction} {s k : ℕ} {m : ℤ}

theorem pairPrice (slopes : ∀ l ∈ a.lines, -(a.penalty:ℤ) ≤ l.slope)
    {x : CutRow} (on : x.live = true) {i j : ℕ} (di : i ≤ p.C) (dj : j ≤ p.C)
    (w : (i:ℤ)+j ≤ x.width) :
    p.line a.b k true i + p.line a.b k true j ≤
      2*shift p a k + a.offer.cost x + (a.penalty:ℤ)*bareGap x ((i:ℤ)+j) := by
  have best (ls : List Line) : ∃ l ∈ a.head :: ls, adjust a.head ls x = l.cost x := by
    induction ls with
    | nil => exact ⟨_,List.mem_cons_self ..,rfl⟩
    | cons l ls ih =>
      rw [adjust]
      rcases le_total (l.cost x) (adjust a.head ls x) with ht|ht
      · exact ⟨l,by simp,min_eq_left ht⟩
      obtain ⟨r,hr,eq⟩ := ih
      exact ⟨r,by simp at hr ⊢; tauto,(min_eq_right ht).trans eq⟩
  obtain ⟨l,hl,eq⟩ := best a.more
  have hi (d : ℕ) (h : d ≤ p.C) :
      p.line a.b k true d - l.intercept - l.slope*d ≤ shift p a k :=
    estimate_upper (List.mem_flatMap.mpr ⟨l,hl,
      List.mem_map.mpr ⟨d,in_interval (Nat.zero_le _) h,rfl⟩⟩)
  have nn : 0 ≤ bareGap x ((i:ℤ)+j) := le_max_left _ _
  have fee := mul_nonneg (Int.natCast_nonneg a.penalty) nn
  rw [show a.offer.cost x = l.cost x from eq,Line.cost]
  split
  · rename_i neg
    have short : x.width-x.excess-1-((i:ℤ)+j) ≤ bareGap x ((i:ℤ)+j) := by
      simp only [bareGap,CutRow.width,CutRow.d,CutRow.r,CutRow.excess,on,if_true]
      omega
    have u := mul_le_mul_of_nonneg_left short (neg_nonneg.mpr neg.le)
    have v := mul_le_mul_of_nonneg_right (neg_le.mp (slopes l hl)) nn
    linarith only [u,v,hi i di,hi j dj]
  · rename_i pos
    have u := mul_le_mul_of_nonneg_left w (le_of_not_gt pos)
    linarith only [hi i di,hi j dj,u,fee]

private theorem mem {x : CutRow} {live : Bool} (v : p.valid x) (on : x.live = live) :
    x ∈ allRows p live := by
  obtain ⟨h,r⟩ := in_rows v on
  exact List.mem_flatMap.mpr ⟨_,in_interval (Nat.zero_le _) h,r⟩

private theorem selected (a : Offer) {x : CutRow} (v : p.valid x) (on : x.live = true)
    {e B : ℤ} (lo : 0 ≤ e) (hi : e ≤ x.excess) (left : x.h ≤ B) (right : B ≤ x.b)
    {pre : Bool} (hit : if pre then m ≤ p.height e B else p.height e B ≤ m) :
    pick p a m x pre e B ≤ estimate (choices p a m pre) := by
  apply estimate_upper
  refine List.mem_flatMap.mpr ⟨x,mem v on,List.mem_map.mpr
    ⟨(e,B),List.mem_filter.mpr ⟨in_labels lo hi left right,?_⟩,rfl⟩⟩
  cases pre <;> exact decide_eq_true hit

theorem sound (ok : accepts p a s k m) : Fits p a.offer s k m (price p a s k m) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  refine ⟨ok.1.1,?_,?_,?_,?_,?_,?_,ok.2⟩
  · intro x v on
    exact estimate_upper (List.mem_map.mpr ⟨x,mem v on,rfl⟩ :
      p.host a.b s x ∈ (allRows p false).map (p.host a.b s))
  · intro x v on
    exact estimate_upper (List.mem_map.mpr ⟨x,mem v on,rfl⟩ :
      p.stay a.b m x + a.offer.cost x ∈ (allRows p true).map (fun y => p.stay a.b m y + a.offer.cost y))
  · intro x v on e B lo hi left right hit
    exact selected (pre:=true) a.offer v on lo hi left right hit
  · intro x v on e B lo hi left right hit
    exact selected (pre:=false) a.offer v on lo hi left right hit
  · intro i hi
    exact estimate_upper (List.mem_map.mpr ⟨i,in_interval (Nat.zero_le _) hi,rfl⟩ :
      p.line a.b k false i ∈ (interval 0 p.C).map (p.line a.b k false))
  · intro x on i j di dj w
    exact pairPrice ok.1.2 on di dj w

#print axioms pairPrice
#print axioms sound
end Erdos151.PriceCheck.Paired
