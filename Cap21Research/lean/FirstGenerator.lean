import FirstPrices

/-! All states of a later preliminary deletion remain eligible, including
    repeated uses of the same host. Only their initial scores are capped. -/
namespace Erdos151.PriceCheck.Paired.Live.First
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial (initial)
open Erdos151.Cap19 (Bounds)
open Layers (branches)

def roots (p : Model) (m : ℤ) :=
  (allRows p true).filter fun x => decide (m ≤ p.height x.excess x.b)

def allowed (p : Model) (z : CutRow) :=
  (allRows p true).filter fun x => decide (initial x ≤ initial z)

def chosen (p : Model) (a : HostScalar.Direction) (m : ℤ) (z : CutRow) (pre : Bool) :=
  (allowed p z).flatMap fun x =>
    ((labels x).filter fun t =>
      if pre then decide (m ≤ p.height t.1 t.2)
      else decide (p.height t.1 t.2 ≤ m)).map fun t =>
        pick p a.base m x pre t.1 t.2 + a.rule.deletion pre t.1

def price (p : Model) (a : HostScalar.Direction) (s k : ℕ) (m : ℤ) (z : CutRow) : Bounds :=
  ⟨estimate ((allowed p z).map fun x => p.stay a.b m x + HostScalar.cost p a k m x),
   estimate (chosen p a m z true),estimate (chosen p a m z false),idleEstimate p a.b s,
   estimate ((interval 0 p.C).map (p.line a.b k false)),0⟩

def saving (p : Model) (a : HostScalar.Direction) (m : ℤ) (z : CutRow) (l : Bounds) :=
  (l.pre - (pick p a.base m z true z.excess z.b + a.rule.deletion true z.excess)).toNat

def checkColumns (p : Model) (a : HostScalar.Direction) (s k : ℕ) (m : ℤ) (z : CutRow) :=
  let l := price p a s k m z
  decide (a.reserve ≤ a.b.paid ∧
    p.total l s k < p.target a.b s k m + a.rule.bonus p + saving p a m z l)

def accepts (p : Model) (d : Fork.Direction) (s k : ℕ) (m : ℤ) (z : CutRow) :=
  checkColumns p (d.scalar p m) s k m z

variable {p : Model} {z : CutRow} {s k : ℕ} {m : ℤ}

theorem mem_row {x : CutRow} {live : Bool} (v : p.valid x) (on : x.live = live) :
    x ∈ allRows p live := by
  obtain ⟨h,r⟩ := in_rows v on
  exact List.mem_flatMap.mpr ⟨_,in_interval (Nat.zero_le _) h,r⟩

private theorem selected (a : HostScalar.Direction) {x : CutRow} (v : p.valid x) (on : x.live = true)
    (cap : initial x ≤ initial z) {e B : ℤ} (lo : 0 ≤ e) (hi : e ≤ x.excess)
    (left : x.h ≤ B) (right : B ≤ x.b)
    {pre : Bool} (hit : if pre then m ≤ p.height e B else p.height e B ≤ m) :
    pick p a.base m x pre e B + a.rule.deletion pre e ≤
      estimate (chosen p a m z pre) := by
  apply estimate_upper
  refine List.mem_flatMap.mpr ⟨x,List.mem_filter.mpr ⟨mem_row v on,decide_eq_true cap⟩,
    List.mem_map.mpr ⟨(e,B),List.mem_filter.mpr ⟨in_labels lo hi left right,?_⟩,rfl⟩⟩
  cases pre <;> exact decide_eq_true hit

theorem sound_columns {a : HostScalar.Direction} (valid : Candidate p m z)
    (reward : ∀ x t u, a.rule.reward (HostScalar.offer p a k m) x t u = a.rule.reward a.base x t u)
    (ok : checkColumns p a s k m z) :
    let l := price p a s k m z
    Columns z (saving p a m z l) p (HostScalar.offer p a k m) a.rule s k m l ∧
      a.reserve ≤ a.b.paid := by
  intro l
  obtain ⟨budget,strict⟩ := of_decide_eq_true ok
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,strict⟩,budget⟩
  · intro x v on
    exact estimate_upper (List.mem_map.mpr ⟨x,mem_row v on,rfl⟩ :
      p.host a.b s x ∈ (allRows p false).map (p.host a.b s))
  · intro x v on cap
    exact estimate_upper (List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨mem_row v on,decide_eq_true cap⟩,rfl⟩ :
      p.stay a.b m x + HostScalar.cost p a k m x ∈
        (allowed p z).map (fun y => p.stay a.b m y + HostScalar.cost p a k m y))
  · intro x v on cap e B lo hi left right hit
    exact selected (pre:=true) a v on cap lo hi left right hit
  · intro x v on cap e B lo hi left right hit
    exact selected (pre:=false) a v on cap lo hi left right hit
  · intro i hi
    exact estimate_upper (List.mem_map.mpr ⟨i,in_interval (Nat.zero_le _) hi,rfl⟩ :
      p.line a.b k false i ∈ (interval 0 p.C).map (p.line a.b k false))
  · intro x _ i j hi hj width u cond
    change _ ≤ 2*(0:ℤ) + HostScalar.cost p a k m x
    rw [mul_zero,zero_add,reward]
    exact HostScalar.cost_bound (k:=k) a x hi hj width cond
  · obtain ⟨v,on,hit⟩ := valid
    have lo : 0 ≤ z.excess := by
      have := v.2.2.2.2 on
      simp [CutRow.excess,on]
      omega
    have ub := selected (pre:=true) (m:=m) a v on le_rfl lo le_rfl
      (Int.ofNat_le.mpr (Nat.sub_le _ _)) (B:=(z.b:ℤ)) le_rfl hit
    change _ ≤ l.pre at ub
    change pick p a.base m z true z.excess z.b + a.rule.deletion true z.excess +
      (saving p a m z l:ℤ) ≤ l.pre
    unfold saving
    omega

theorem sound {d : Fork.Direction} (valid : Candidate p m z) (ok : accepts p d s k m z) :
    let a := d.scalar p m
    let l := price p a s k m z
    Fits d.branch d.support z p (HostScalar.offer p a k m) d.rates s k m l (saving p a m z l) := by
  intro a l
  have h := sound_columns (a:=a) (s:=s) (k:=k) valid (fun _ _ _ => rfl) ok
  exact ⟨h.1,h.2⟩

def checkCell (p : Model) (old : List Fork.Direction) (ds : List Fork.Direction)
    (s k : ℕ) (m : ℤ) :=
  Fork.checkCell p [] [] old s k m ||
    (decide (0 < k) && (branches k).all fun b => Fork.choices.all fun f => (roots p m).all fun z =>
      ds.any fun d => decide (d.branch = b ∧ d.support = f) && accepts p d s k m z)

theorem checkCell_sound {old ds} (ok : checkCell p old ds s k m) : Cell p s k m := by
  rcases Bool.or_eq_true_iff.mp ok with prev|more
  · exact inherit_cell (Fork.checkCell_sound prev)
  obtain ⟨pos,all⟩ := Bool.and_eq_true_iff.mp more
  rw [Cell,if_neg (Nat.ne_of_gt (of_decide_eq_true pos))]
  intro b hb f z valid
  have roots_ok := List.all_eq_true.mp (List.all_eq_true.mp all b (Layers.mem_branches.mpr hb)) f
    (Fork.mem_choices f)
  have hz : z ∈ roots p m :=
    List.mem_filter.mpr ⟨mem_row valid.1 valid.2.1,decide_eq_true valid.2.2⟩
  obtain ⟨d,_,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp roots_ok z hz)
  obtain ⟨eq,okd⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true eq
  exact ⟨_,_,_,_,sound valid okd⟩

#print axioms mem_row
#print axioms sound_columns
#print axioms sound
#print axioms checkCell_sound
end Erdos151.PriceCheck.Paired.Live.First
