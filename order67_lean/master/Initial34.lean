import order67_lean.master.Width34
import order67_lean.master.Mixed34
import order67_lean.master.ContactBounds
import order67_lean.master.RootBalance

/-! A two-row initial price for internal bare edges. Use the clipped
contact row on pure roots, and the exterior comparison on all highs. -/
namespace Erdos151.Order67.Master.Initial34
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open scoped Classical
open private ten_contacts from order67_lean.master.ContactBounds
variable {G : Host}

structure Rate where
  unit : Int
  clip : Int
  root : Int
  pure : Int
  low : Int
  deg : Int
  flow : Int
  mix : Int

def rate : Rate := ⟨80,8,3,2052,1392,188,204,766⟩

def first (d r : Nat) : Int :=
  if r = 0 then min (minimum12 d 0) (minimum12 d 1 + 8)
  else minimum12 d 0

def ask (b : Nat) : Int :=
  if b = 13 then 53 else if b = 12 then 41 else if b = 11 then 29 else if b = 10 then 16 else 0

def check (m : Bool) (b t : Nat) : Bool :=
  let q := rate
  let r : Int := (b : Int) - t
  let w (d : Nat) : Int := (34 - 2*(t : Int)) * ((d : Int)+b)
  if b ≤ 5 then decide (q.unit*r + q.clip*((t : Int)*r) + q.root*w 13 ≤
    q.low + q.deg*b - q.flow*t)
  else
    (decide (q.clip*((t : Int)*r + 2*r - ask b) +
        q.root*(w b - first b (b-t)) ≤ q.flow*r - q.pure)) &&
    (!m || decide (8 < b) || decide (q.unit*(2*r) + q.clip*((t : Int)*r) +
      q.root*(w (b+5) + 12 - minimum12 (b+5) 0 - 60) ≤ q.flow*r - q.mix))

private theorem checked (m : Bool) {b t : Nat} (ht : t ≤ b) (hb : b ≤ 13) :
    check m b t = true := by
  have scan : [false,true].all (fun z => (List.range 14).all (fun i =>
      (List.range (i+1)).all (check z i))) = true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp scan m
    (by cases m <;> simp)) b (List.mem_range.mpr (by omega))) t (List.mem_range.mpr (by omega))

noncomputable def mixed (G : Host) : Set67 := fun v => high G v ∧ support (marked G) v

noncomputable def bill (G : Host) (v : V) : Int :=
  keep (active G v) (Selection.r G v : Int) + 2*keep (mixed G v) (Selection.r G v : Int)

noncomputable def supply (G : Host) (v : V) : Int :=
  (Selection.t G v : Int)*Selection.r G v +
    keep (high G v ∧ ¬ support (marked G) v) (2*(Selection.r G v : Int)-ask (Reduction.bareDegree G v))

noncomputable def fee (G : Host) (v : V) : Int :=
  if mixed G v then minimum12 (degree G v) 0 else first (degree G v) (Selection.r G v)

noncomputable def gain (G : Host) (l : V → Nat) (v : V) : Int :=
  (34 - 2*(Selection.t G v : Int)) * ((degree G v : Int)+Reduction.bareDegree G v) +
    keep (high G v) (highLink G l v - fee G v - 12 * degree (marked G) v)

theorem ht (G : Host) (v : V) : highBare G v = Selection.t G v :=
  Nat.le_antisymm (count_mono fun _ h => ⟨h.2,h.1⟩) (count_mono fun _ h => ⟨h.2,h.1⟩)

def Partition (G : Host) := ∀ v, ¬ active G v ↔ high G v

theorem br (part : Partition G) (v : V) :
    Selection.r G v + Selection.t G v = Reduction.bareDegree G v := by
  apply Nat.le_antisymm
  · exact count_disjoint_le (fun _ h => h.2) (fun _ h => h.2)
      (fun w a b => (part w).mpr b.1 a.1)
  exact count_cover_le fun w h => by
    by_cases a : active G w
    · exact .inl ⟨a,h⟩
    exact .inr ⟨(part w).mp a,h⟩

theorem supply_nonneg (k : K4Free G) (cap : Cap G) (done : Complete G)
    (part : Partition G) (hi : Reduction.highCount G = 34) (pr : PureRows G) :
    0 ≤ Exterior41.total (supply G) := by
  unfold supply Selection.t
  rw [total_add,← high_swap G (Selection.bareNet G) (fun v => (Selection.r G v : Int)),
    ← total_add,← total_zero]
  apply Exterior41.total_le
  intro v
  have nn : 0 ≤ neighbours (Selection.bareNet G) (fun w => (Selection.r G w : Int)) v := by
    rw [← total_zero]
    exact Exterior41.total_le fun w => by dsimp only; unfold keep; split <;> omega
  by_cases p : high G v ∧ ¬ support (marked G) v
  · simp only [keep,if_pos p,if_pos p.1]
    have d : degree G v = Reduction.bareDegree G v := by
      have := degree_split G v
      have := mt WitnessCore.support_iff_degree_pos.mpr p.2
      omega
    have eq : privateContact G v = 4 * (34 - (Selection.t G v : Int) - 1) +
        2 * neighbours (Selection.bareNet G) (fun w => (Selection.r G w : Int)) v := by
      unfold privateContact neighbours
      rw [hi,ht,← total_mul]
      congr 1
      apply total_congr
      intro w
      rw [ht]
      have := br part w
      change keep (Reduction.Bare G v w) _ = 2 * keep (Reduction.Bare G v w) _
      dsimp only; unfold keep
      split <;> omega
    have := br part v
    have := degree_le k cap v
    by_cases s : 11 ≤ Reduction.bareDegree G v
    · have e := pr v d s
      have pos : 0 ≤ privateDeficit G v := by
        rw [← total_zero]
        exact Exterior41.total_le fun w => by unfold keep; split <;> omega
      rcases (show Reduction.bareDegree G v = 11 ∨ Reduction.bareDegree G v = 12 ∨ Reduction.bareDegree G v = 13 by omega) with b|b|b
      · have := e.floor11 b
        rw [b]; unfold ask; omega
      · have := e.floor12 b
        rw [b]; unfold ask; omega
      have base := e.base
      rw [b,e.zero13 b] at base
      rw [b]; unfold ask; omega
    by_cases b : Reduction.bareDegree G v = 10
    · have := (ten_contacts k cap done d b).2
      rw [b]; unfold ask; omega
    unfold ask
    repeat' split
    all_goals omega
  simp only [keep,if_neg p,Int.add_zero]
  split <;> omega

structure Split (G : Host) (m : Bool) : Prop where
  part : Partition G
  count : Reduction.count (mixed G) = if m then 1 else 0
  mark : ∀ v, mixed G v → degree (marked G) v = 5
  one : ∀ v w, mixed G v → mixed G w → v = w

variable {m : Bool}

/-- A large internal bare count forces some active vertex with two bare
contacts inside the active set. The one possible mixed high contributes
at most eight edges. -/
theorem two (f : Facts G) (sz : supportSize G = 33) (s : Split G m)
    (big : 52 ≤ Exterior41.total (bill G)) :
    ∃ v, active G v ∧ 2 ≤ Selection.r G v := by
  apply Classical.byContradiction
  intro no
  have le : Exterior41.total (bill G) ≤ Exterior41.total
      (fun v => keep (active G v) 1 + keep (mixed G v) 16) := by
    apply Exterior41.total_le
    intro v
    apply Int.add_le_add
    · by_cases a : active G v
      · have : ¬ 2 ≤ Selection.r G v := fun t => no ⟨v,a,t⟩
        simp only [keep,if_pos a]
        omega
      simp [keep,a]
    by_cases b : mixed G v
    · have := s.mark v b
      have := degree_le f.free f.cap v
      have := degree_split G v
      have := br s.part v
      simp only [keep,if_pos b]
      omega
    simp [keep,b]
  rw [total_add,indicator,total_keep,s.count] at le
  unfold supportSize at sz
  split at le <;> omega

theorem all_live (f : Facts G) (level : exc (J G) ≤ 22) {P : Set67}
    (bad : ¬ Colourable (inherited G P)) {v : V} (a : active G v) :
    WitnessCore.live G P v := by
  obtain ⟨Q,w,h⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  refine ⟨Q,w,h,?_⟩
  apply Classical.byContradiction
  intro no
  have := count_lt (S := support Q) (T := active G)
    (fun _ t => WitnessCore.support_sub_active w t) a no
  exact Nat.ne_of_lt this (f.span (by omega) Q w)

/-- When a high root misses all active vertices, delete the active
vertex with two retained bare contacts. This step pays at least 24. -/
theorem gain_nonneg (f : Facts G) (done : Complete G)
    (hi : Reduction.highCount G = 34) (sz : supportSize G = 33)
    (level : exc (J G) ≤ 22) {l : V → Nat} (L : Links G l) (s : Split G m)
    (big : 52 ≤ Exterior41.total (bill G))
    (fees : ∀ n, ComparisonFloors.Floor 12 n (ComparisonFloors.val Selection32.reduced12 n)) :
    0 ≤ Exterior41.total (gain G l) := by
  apply high_sum_pure f.free f.cap done hi
  intro v _
  have w := high_width G v
  have link := high_link L v
  have size := high_exterior_size G v
  suffices fee G v ≤ residual G (highExterior G v) by omega
  by_cases good : Colourable (inherited G (highExterior G v))
  · have t := high_terminal (x := v) f.cap (fun _ h => h) good (fees _)
    rw [show count (highExterior G v) = 66-degree G v-0 by omega] at t
    have z : minimum12 (degree G v) 0 ≤ residual G (highExterior G v) := by
      unfold minimum12
      omega
    unfold fee first
    repeat' split
    all_goals omega
  have survives (u : V) (a : active G u) := WitnessCore.live_subset (all_live f level good a)
  have miss : Selection.r G v = 0 :=
    count_empty fun u e => (survives u e.1).2.2 e.2.1
  have clear : ¬mixed G v := by
    intro mix
    obtain ⟨y,e⟩ := mix.2
    have ac : active G y := by
      apply Classical.byContradiction
      intro no
      have := s.one v y mix ⟨(s.part y).mp no,v,(marked G).symm e⟩
      exact (marked G).loopless y (this ▸ e)
    exact (survives y ac).2.2 e.1
  obtain ⟨x,a,r⟩ := two f sz s big
  have live := all_live f level good a
  have enough : 2 ≤ into (Trim.bare G) (highExterior G v) x :=
    Nat.le_trans r (count_mono fun y h => ⟨survives y h.1,h.2⟩)
  have lo : 8 ≤ into (marked G) (WitnessCore.live G (highExterior G v)) x :=
    Nat.le_trans (WitnessCore.live_degree f.free live) (count_mono fun _ e => ⟨e.2.2,e.1⟩)
  obtain ⟨_,credit,cost⟩ := pay_step f.free live
  have after : Colourable (inherited G (erase (highExterior G v) x)) := by
    apply Classical.byContradiction
    intro no
    exact (WitnessCore.live_subset (all_live f level no a)).2 rfl
  have t := high_terminal (x := v) f.cap (fun _ h => h.1) after (fees _)
  have := size_step (survives x a)
  rw [show count (erase (highExterior G v) x) = 66-degree G v-1 by omega] at t
  unfold payAt at cost
  simp only [fee,first,if_neg clear,miss,if_true,minimum12]
  omega

theorem vertex (k : K4Free G) (cap : Cap G) (s : Split G m)
    (l : V → Nat) (v : V) :
    rate.unit * bill G v + rate.clip * supply G v + rate.root * gain G l v ≤
    rate.low * keep (active G v) 1 + rate.deg * keep (active G v) (Reduction.bareDegree G v : Int) +
      rate.flow * (keep (high G v) (Selection.r G v : Int) - keep (active G v) (Selection.t G v : Int)) -
      rate.pure * keep (high G v) 1 + (rate.pure-rate.mix) * keep (mixed G v) 1 := by
  have splitD := degree_split G v
  have inc := br s.part v
  have deg := degree_le k cap v
  have test := checked m (t := Selection.t G v) (b := Reduction.bareDegree G v) (by omega) (by omega)
  have er : (Reduction.bareDegree G v : Int) - (Selection.t G v : Int) = Selection.r G v := by omega
  have en : Reduction.bareDegree G v - Selection.t G v = Selection.r G v := by omega
  unfold check at test
  dsimp only at test
  rw [er] at test
  unfold bill supply gain
  by_cases a : active G v
  · have z := WitnessCore.active_low k cap a
    have h : ¬high G v := fun h => (s.part v).mpr h a
    have off : ¬ mixed G v := fun e => h e.1
    rw [if_pos z,decide_eq_true_eq] at test
    simp only [keep,if_pos a,if_neg off,h,false_and,if_false,Int.mul_one,
      Int.mul_zero,Int.add_zero,Int.sub_zero,Int.zero_sub,Int.mul_neg,← Int.sub_eq_add_neg]
    refine Int.le_trans (Int.add_le_add (Int.le_refl _) ?_) test
    apply Int.mul_le_mul_of_nonneg_left _ (by decide)
    apply Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h := (s.part v).mp a
  have nb : ¬ Reduction.bareDegree G v ≤ 5 := by unfold high at h; omega
  rw [if_neg nb,Bool.and_eq_true] at test
  by_cases on : support (marked G) v
  · have mix : mixed G v := ⟨h,on⟩
    have yes : m = true := by
      have := count_lt (S := fun _ => False) (T := mixed G)
        (fun _ h => h.elim) mix (fun h => h)
      have sz := s.count
      split at sz <;> first | assumption | omega
    have five := s.mark v mix
    have b8 : Reduction.bareDegree G v ≤ 8 := by omega
    have sub := test.2
    simp only [yes,Bool.not_true,Bool.false_or,decide_eq_true_eq,Bool.or_eq_true] at sub
    have val := sub.resolve_left (by omega)
    have link : highLink G l v ≤ 12 := by unfold highLink; rw [five]; dsimp only; omega
    have d : degree G v = Reduction.bareDegree G v + 5 := by omega
    rw [← d] at val
    simp only [fee,keep,if_pos mix,if_neg a,if_pos h,on,not_true_eq_false,and_false,if_false,
      five,Int.mul_one,Int.mul_zero,Int.add_zero,Int.sub_zero,Int.zero_add]
    dsimp [rate] at val ⊢
    omega
  have unm : ¬mixed G v := fun e => on e.2
  have z : degree (marked G) v = 0 := by
    have := mt WitnessCore.support_iff_degree_pos.mpr on
    omega
  have d : degree G v = Reduction.bareDegree G v := by omega
  have link : highLink G l v = 0 := by simp [highLink,z]
  have sub := test.1
  have val := of_decide_eq_true sub
  rw [en] at val
  simp only [fee,keep,if_neg unm,if_neg a,h,on,not_false_eq_true,and_self,if_true,d,link,z,
    Int.mul_one,Int.mul_zero,Int.add_zero,Int.sub_zero,Int.zero_add,Int.natCast_zero]
  dsimp [rate] at val ⊢
  omega

theorem split34 (f : Facts G) (stop : NoSigning G) (h : Reduction.highCount G = 34)
    (sz : supportSize G = 33) (cases : crossing G = 0 ∨ crossing G = 5) (dd : crossing G = 0 → debt G ≤ 22) :
    Split G (decide (crossing G = 5)) := by
  have part : Partition G := by
    intro v
    constructor
    · intro n
      have := Across.inactive_count f.free f.cap
      apply Classical.byContradiction
      intro no
      have := count_lt (S := fun _ => False) (T := Selection.inactive G)
        (fun _ h => h.elim) (v := v) ⟨n,no⟩ (fun h => h)
      omega
    exact fun high a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) high
  have pure (v : V) (mix : mixed G v) (eq : degree G v = Reduction.bareDegree G v) : False := by
    have := WitnessCore.support_iff_degree_pos.mp mix.2
    have := degree_split G v
    omega
  rcases cases with e|e
  · have no (v : V) (mix : mixed G v) := pure v mix
      (pure_cut f.free f.cap stop (by have := dd e; have := f.bottom; omega)
        v ((part v).mpr mix.1))
    exact ⟨part,by rw [count_empty no,e]; decide,fun v q => (no v q).elim,fun v _ q _ => (no v q).elim⟩
  obtain ⟨x,off,five,rest⟩ := mixed34 f.free stop e
  have same (v : V) (mix : mixed G v) : v = x := Classical.byContradiction fun ne =>
    pure v mix (rest v ((part v).mpr mix.1) ne)
  have eq : mixed G = fun v => v = x := by
    funext v
    refine propext ⟨same v,?_⟩
    rintro rfl
    exact ⟨(part _).mp off,WitnessCore.support_iff_degree_pos.mpr (by omega)⟩
  exact ⟨part,by rw [eq,count_singleton,e]; decide,fun v a => by rw [same v a]; exact five,
    fun v w a b => (same v a).trans (same w b).symm⟩

theorem inside_le (s : Split G m) :
    2 * edges (cut (Trim.bare G) (support (marked G))) ≤ Exterior41.total (bill G) := by
  let B := Selection.bareNet G
  let P := support (marked G)
  have cover (v : V) (p : P v) : active G v ∨ mixed G v :=
    (Classical.em (active G v)).imp_right (fun x => ⟨(s.part v).mp x,p⟩)
  have first : mass B P P ≤ mass B P (active G) + mass B P (mixed G) := by
    unfold mass
    rw [← total_add]
    apply Exterior41.total_le
    intro v
    by_cases p : P v
    · simp only [keep,if_pos p,← Int.natCast_add]
      apply Int.ofNat_le.mpr
      apply count_cover_le
      intro w e
      exact (cover w e.1).imp (fun a => ⟨a,e.2⟩) (fun b => ⟨b,e.2⟩)
    simp [keep,p]
  have second : mass B (mixed G) P ≤ mass B (mixed G) (active G) := by
    apply Exterior41.total_le
    intro v
    by_cases p : mixed G v
    · simp only [keep,if_pos p]
      apply Int.ofNat_le.mpr
      apply count_mono
      intro w e
      refine ⟨(cover w e.1).resolve_right ?_,e.2⟩
      intro h
      have := s.one v w p h
      exact B.loopless w (this ▸ e.2)
    simp [keep,p]
  have third : mass B P (active G) ≤ mass B (active G) (active G) + mass B (mixed G) (active G) := by
    unfold mass
    rw [← total_add]
    apply Exterior41.total_le
    intro v
    by_cases p : P v
    · rcases cover v p with a|b
      · simp only [keep,if_pos p,if_pos a]; split <;> omega
      simp only [keep,if_pos p,if_pos b]; split <;> omega
    simp only [keep,if_neg p]; split <;> split <;> omega
  change 2 * edges (cut B P) ≤ _
  rw [← Weighted27.Ramsey.mass_edges]
  rw [mass_symm B P (mixed G)] at first
  unfold bill
  rw [total_add,total_mul]
  change _ ≤ mass B (active G) (active G) + 2 * mass B (mixed G) (active G)
  omega

theorem price (f : Facts G) (done : Complete G) (hi : Reduction.highCount G = 34)
    (sz : supportSize G = 33) (s : Split G m)
    (big : 52 ≤ Exterior41.total (bill G))
    (pr : PureRows G) (level : exc (J G) ≤ 22)
    {l : V → Nat} (L : Links G l)
    (fees : ∀ n, ComparisonFloors.Floor 12 n (ComparisonFloors.val Selection32.reduced12 n)) :
    rate.unit * Exterior41.total (bill G) ≤
      rate.low*33 + rate.deg*(165-debt G) - rate.pure*34 +
        (rate.pure - rate.mix) * (if m then 1 else 0) := by
  have le := Exterior41.total_le (vertex f.free f.cap s l)
  have bare : Exterior41.total (fun v => keep (active G v) (Reduction.bareDegree G v : Int)) = 165 - debt G := by
    rw [debt_eq]
    have sum : Exterior41.total (fun v => keep (active G v) (Reduction.bareDegree G v : Int)) +
        Exterior41.total (fun v => keep (active G v) (5 - (Reduction.bareDegree G v : Int))) =
        Exterior41.total (fun v => keep (active G v) 5) := by
      rw [← total_add]
      apply total_congr
      intro v
      by_cases a : active G v <;> simp [keep,a]
    rw [total_keep] at sum
    unfold supportSize at sz
    omega
  unfold supportSize at sz
  change count (high G) = 34 at hi
  simp only [total_add,total_sub,total_mul,indicator,high_bare_balance,bare,s.count,hi,sz] at le
  have := gain_nonneg f done hi sz level L s big fees
  have := supply_nonneg f.free f.cap done s.part hi pr
  cases m <;> dsimp [rate] at le ⊢ <;> omega

theorem initial (f : Facts G) (done : Complete G) (stop : NoSigning G)
    (hi : Reduction.highCount G = 34) (sz : supportSize G = 33) (hp : cell G ∈ Prices34.points)
    (pr : PureRows G) {l : V → Nat} (L : Links G l)
    (fees : ∀ n, ComparisonFloors.Floor 12 n (ComparisonFloors.val Selection32.reduced12 n)) :
    edges (cut (Trim.bare G) (support (marked G))) ≤ 25 := by
  have all : Prices34.points.all (fun p => decide (p.e ≤ 22 ∧
      ((p.c = 0 ∧ 18 ≤ p.d ∧ p.d ≤ 22) ∨ (p.c = 5 ∧ p.d = 23)))) = true := by decide +kernel
  have rows : exc (J G) ≤ 22 ∧
      ((crossing G = 0 ∧ 18 ≤ debt G ∧ debt G ≤ 22) ∨ (crossing G = 5 ∧ debt G = 23)) :=
    of_decide_eq_true (List.all_eq_true.mp all _ hp)
  have s := split34 f stop hi sz (by omega) (by omega)
  have bound := inside_le s
  by_cases big : 52 ≤ Exterior41.total (bill G)
  · have one := price f done hi sz s big pr rows.1 L fees
    rcases rows.2 with ⟨c,d,_⟩ | ⟨c,d⟩
    · rw [c] at one
      dsimp [rate] at one
      omega
    rw [c] at one
    dsimp [rate] at one
    omega
  omega

end Erdos151.Order67.Master.Initial34
