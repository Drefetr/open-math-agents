import order67_lean.selection32.RootSlack
import order67_lean.selection32.RestoredMass

namespace Erdos151.Order67.Selection32.Outer
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey
open scoped Classical
noncomputable section

variable {G : Host} {x y : V} {a a' b u v : Paint} {R : Set67}

def restored (d : Joined G x a b) (y : V) : Set67 :=
  fun w => w = x ∨ far d.graph (remaining x) y w

theorem ext_edge (h : outerRoot G y) {z} (e : (marked G).adj y z) : outside G z := by
  intro az
  have lo : count (fun w => w = z) ≤ into (marked G) (active G) y :=
    count_mono fun _ t => t.symm ▸ ⟨az,e⟩
  rw [h.2.2,count_singleton] at lo
  omega

theorem same (hx : fives G x) (h : outerRoot G y)
    (d : Joined G x a b) (e : Joined G x a' b) :
    d.graph.adj y = e.graph.adj y := by
  funext z
  have inc {p q} (f : Joined G x p b) (g : Joined G x q b)
      (edge : f.graph.adj y z) : g.graph.adj y z := by
    rcases edge with ⟨ry,rz,t|⟨m,r⟩⟩
    · exact ⟨ry,rz,.inl t⟩
    · have out : (inherited G (outside G)).adj y z := ⟨m,h.1,ext_edge h m⟩
      exact (g.records hx).2 y z out ((f.sameO y z out).symm.trans r)
  exact propext ⟨inc d e,inc e d⟩

theorem out_ne (hx : fives G x) (h : outerRoot G y) : remaining x y :=
  fun e => h.1 (e.symm ▸ hx.1)

theorem out_deg (hx : fives G x) (h : outerRoot G y) (no : ¬ G.adj y x)
    (d : Joined G x a b) :
    bareDegree G y ≤ into d.graph (remaining x) y ∧
    into d.graph (remaining x) y ≤ degree G y := by
  constructor
  · apply count_mono
    intro z t
    have ne : remaining x z := fun e => no (e ▸ t.1)
    exact ⟨ne,(d.records hx).1 _ _ (out_ne hx h) ne t⟩
  · exact count_mono fun _ t => t.2.2.2.elim (fun f => f.1) (fun f => f.1.1)

theorem drop_bare (hx : fives G x) (h : outerRoot G y) (no : ¬ G.adj y x)
    (d : Joined G x a b) {z} (e : Bare G y z) : ¬ restored d y z := by
  rintro (rfl|faraway)
  · exact no e.1
  · exact faraway.2.2 ((d.records hx).1 _ _ (out_ne hx h) faraway.1 e)

theorem fresh_active (hx : fives G x) (h : outerRoot G y) (no : ¬ G.adj y x)
    (d : Joined G x a b) (del : Deletions G) :
    Colourable (inherited G (fun w => active G w ∧ restored d y w)) := by
  obtain ⟨z,hz,hb⟩ := member h.2.1
  exact del z hz _ fun t => drop_bare hx h no d hb t.2

theorem residual_bound (cap : Cap G) (hx : fives G x) (h : outerRoot G y) (no : ¬ G.adj y x)
    (d : Joined G x a b) (gu : Good (inherited G (restored d y)) u)
    (agree : agrees G (outside G) u b) :
    Bound (comparison G (restored d y) u gu) (restored d y) 12 := by
  intro A sub ind
  have ne (w) (hw : A w) : w ≠ y := by
    rcases sub _ hw with e|t
    · exact fun e' => out_ne hx h (e'.symm.trans e)
    · exact t.2.1
  have off (w) (hw : A w) (m : (marked G).adj y w) : d.bits y w = false := by
    rcases sub _ hw with rfl|t
    · exact (no m.1).elim
    · cases eq : d.bits y w
      · rfl
      · exact (t.2.2 ⟨out_ne hx h,t.1,.inr ⟨m,eq⟩⟩).elim
  have tri (w z) (hw : A w) (hz : A z) (t : Tri G y w z) : False := by
    obtain ⟨m,n,o⟩ := t.marked_tri
    have pw := ext_edge h m
    have pz := ext_edge h ((marked G).symm o)
    have rw : remaining x w := fun e => pw (e.symm ▸ hx.1)
    have rz : remaining x z := fun e => pz (e.symm ▸ hx.1)
    have chord : (inherited G (outside G)).adj w z := ⟨n,pw,pz⟩
    have bit : d.bits w z = true := by
      cases eq : d.bits w z
      · exact (d.good.2 y w z ⟨m,out_ne hx h,rw⟩ ⟨n,rw,rz⟩ ⟨o,rz,out_ne hx h⟩
          ⟨(off w hw m).trans eq.symm,eq.trans ((d.good.1 z y).trans
            (off z hz ((marked G).symm o))).symm⟩).elim
      · rfl
    exact ind w z hw hz ⟨sub _ hw,sub _ hz,.inr
      ⟨n,(agree _ _ chord).trans ((d.sameO _ _ chord).symm.trans bit)⟩⟩
  have safe := (comparison_ok gu).safe _ sub ind
  let B : Set67 := fun w => w = y ∨ A w
  have bs : Safe G B := by
    constructor
    · rintro i (rfl|p) j (rfl|q) l (rfl|r) t
      all_goals first | exact G.loopless _ t.1 | exact G.loopless _ t.2.1 |
        exact G.loopless _ t.2.2 | exact tri _ _ q r t | exact tri _ _ r p t.rotate |
        exact tri _ _ p q t.rotate.rotate | exact safe.1 _ p _ q _ r t
    · rintro i (rfl|p) j (rfl|q) e
      · exact G.loopless _ e.1
      · exact drop_bare hx h no d e (sub _ q)
      · exact drop_bare hx h no d ((bareGraph G).symm e) (sub _ p)
      · exact safe.2 _ p _ q e
  have lo := count_disjoint_le (S := A) (T := fun w => w = y) (U := B)
    (fun _ t => .inr t) (fun _ t => .inl t) ne
  rw [count_singleton] at lo
  have := cap B bs
  omega

theorem mass_add (F : Host) (rx : R x) :
    mass F R R = mass F (fun w => R w ∧ remaining x w) (fun w => R w ∧ remaining x w) +
      2*(into F R x : Int) := by
  have eq : cut F (fun w => R w ∧ remaining x w) = cut (cut F R) (remaining x) :=
    Graph.ext (fun _ _ h => ⟨⟨h.1,h.2.1.1,h.2.2.1⟩,h.2.1.2,h.2.2.2⟩)
      (fun _ _ h => ⟨h.1.1,⟨h.1.2.1,h.2.1⟩,h.1.2.2,h.2.2⟩)
  rw [mass_edges,mass_edges,eq,remove_edges,inside_degree rx]
  omega

theorem restore_load (k : K4Free G) (cap : Cap G) (hx : fives G x)
    (h : outerRoot G y) (no : ¬ G.adj y x) (d : Joined G x a b)
    (gu : Good (inherited G (restored d y)) u) (gv : Good (inherited G (restored d y)) v)
    (au : agrees G (active G) u a') (av : agrees G (active G) v (fun i j => !a' i j)) :
    2*(into (comparison G (restored d y) u gu) (restored d y) x : Int) +
    2*(into (comparison G (restored d y) v gv) (restored d y) x : Int) +
      spokeLoad G x y ≤ 36 := by
  have sum : total (fun z => pointLoad G z x) = 36 := by
    have eq : total (fun z => pointLoad G z x) =
        4 * (bareDegree G x : Int) + 2 * (degree (marked G) x : Int) := by
      unfold bareDegree degree
      rw [← indicator,← indicator,← total_mul,← total_mul,← total_add]
      apply total_congr
      intro z
      have eq1 : Bare G z x ↔ Bare G x z :=
        ⟨fun e => (bareGraph G).symm e,fun e => (bareGraph G).symm e⟩
      have eq2 : (marked G).adj z x ↔ (marked G).adj x z :=
        ⟨fun e => (marked G).symm e,fun e => (marked G).symm e⟩
      simp only [pointLoad,eq1,eq2]
    rw [eq,hx.2,(five_degrees k cap hx).2.1]
    decide
  unfold into spokeLoad
  rw [← sum,← indicator,← indicator,← total_mul,← total_mul,← total_add,← total_add]
  apply total_le
  intro z
  have rx : restored d y x := .inl rfl
  have eq1 : Bare G z x ↔ Bare G x z :=
    ⟨fun e => (bareGraph G).symm e,fun e => (bareGraph G).symm e⟩
  have eq2 : (marked G).adj z x ↔ (marked G).adj x z :=
    ⟨fun e => (marked G).symm e,fun e => (marked G).symm e⟩
  by_cases bz : Bare G y z
  · simp [keep,bz,drop_bare hx h no d bz]
  by_cases m : (marked G).adj x z
  · have edge : (inherited G (active G)).adj x z := ⟨m,hx.1,five_crossing_free k cap hx m⟩
    have t : ¬ Bare G x z := fun e => e.2 m.2
    cases bit : a' x z <;> by_cases rz : restored d y z <;>
      simp [comparison,rx,rz,pointLoad,eq1,eq2,keep,m,bz,t,au x z edge,av x z edge,bit]
  · by_cases bz' : Bare G x z <;> by_cases rz : restored d y z <;>
      simp [comparison,rx,rz,pointLoad,eq1,eq2,keep,bz,bz',m]

theorem costs (hx : fives G x) (h : outerRoot G y)
    (d : Joined G x a b) (e : Joined G x a' b) :
    localL e.graph (remaining x) y =
    mass e.graph (fun w => restored d y w ∧ remaining x w)
      (fun w => restored d y w ∧ remaining x w) -
    2 * val local12 (65 - into d.graph (remaining x) y) := by
  have sameF : far e.graph (remaining x) y = (fun w => restored d y w ∧ remaining x w) := by
    funext w
    simp only [restored,far,same hx h d e]
    exact propext ⟨fun t => ⟨.inr t,t.1⟩,fun t => t.1.resolve_left t.2⟩
  have deg : into e.graph (remaining x) y = into d.graph (remaining x) y := by
    unfold into
    rw [same hx h d e]
  rw [localL,far_identity (F := e.graph) (comparison_ok e.good).triangleFree (out_ne hx h),deg,sameF]
  omega

theorem restored_size (hx : fives G x) (h : outerRoot G y) (d : Joined G x a b) :
    count (restored d y) = 66 - into d.graph (remaining x) y := by
  let P := far d.graph (remaining x) y
  have le := count_cover_le (S := fun w => w = x) (T := P) (U := restored d y)
    (fun _ e => e)
  have ge := count_disjoint_le (S := fun w => w = x) (T := P) (U := restored d y)
    (fun _ t => .inl t) (fun _ t => .inr t) (fun _ eq t => t.1 eq)
  rw [count_singleton] at ge le
  have sz := split_size (out_ne hx h) d.graph
  rw [remaining_size] at sz
  unfold P at ge le
  omega

theorem residual_floor (fees : Charges12) (k : K4Free G) (cap : Cap G) (hx : fives G x)
    (h : outerRoot G y) (no : ¬ G.adj y x) (d : Joined G x a b)
    (gu : Good (inherited G (restored d y)) u) (agree : agrees G (outside G) u b) :
    2 * (val reduced12 (66 - into d.graph (remaining x) y) : Int) ≤
      mass (comparison G (restored d y) u gu) (restored d y) (restored d y) := by
  obtain ⟨lo,hi⟩ := out_deg hx h no d
  have sub : bareTo G (active G) y ≤ bareDegree G y := count_mono fun _ t => t.2
  have := h.2.1
  have := degree_le k cap y
  exact fees _ (by omega) (by omega) _ (comparison_ok gu).triangleFree _
    (residual_bound cap hx h no d gu agree) (restored_size hx h d)

/-- Reinstall x after deleting the common closed neighbourhood of y.
The two new comparisons use a fresh *pair* of active colours. -/
theorem pair_slack (fees : Charges12) (k : K4Free G) (cap : Cap G) (del : Deletions G)
    (hx : fives G x) (h : outerRoot G y) (no : ¬ G.adj y x)
    (d : Joined G x a b) (e : Joined G x (fun i j => !a i j) b)
    (restore : RestorePair G b d.bits e.bits) :
    fee (degree G y) (bareDegree G y) + spokeLoad G x y ≤
      localL d.graph (remaining x) y + localL e.graph (remaining x) y := by
  obtain ⟨w,gw⟩ := fresh_active hx h no d del
  obtain ⟨u,v,gu,gv,ou,ov,au,av,budget⟩ := restore _ w gw
  have rx : restored d y x := .inl rfl
  have saved := restored_mass k cap hx rx d e gu gv ou ov au av budget
  dsimp only at saved
  have lost := restore_load k cap hx h no d gu gv au av
  have left := residual_floor fees k cap hx h no d gu ou
  have right := residual_floor fees k cap hx h no d gv ov
  rw [mass_add _ rx] at left right
  obtain ⟨lo,hi⟩ := out_deg hx h no d
  have feeLe := (fee_bound lo hi (degree_le k cap y)).2
  change fee _ _ ≤ 4*((val strong12 (66-into d.graph (remaining x) y) : Int) -
      val strong12 (65-into d.graph (remaining x) y)) - 36 at feeLe
  have gap := (of_decide_eq_true (List.all_eq_true.mp restoration_checks
    (into d.graph (remaining x) y) (List.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_trans hi (degree_le k cap y)))))).2
  rw [costs hx h d d,costs hx h d e]
  omega

end
end Erdos151.Order67.Selection32.Outer
