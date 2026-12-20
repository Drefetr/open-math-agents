import order67_lean.selection32.RootSlack
import order67_lean.selection32.Insert

/-! Active roots in ExteriorSlack. Reinsert x on the vertices left outside
the old comparison neighbourhood, then apply the order-one-larger floor.
The two numerical facts on the marked eight-link remain explicit. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey Lower33
noncomputable section
variable {G : Host} {x v y z : V} {a b : Paint} {c : Triple} {mode : Mode}

/-- All eight ambient marked spokes at x end in the active set. -/
theorem five_active (k : K4Free G) (cap : Cap G) (hx : fives G x)
    (xy : (marked G).adj x y) : active G y := by
  apply Classical.byContradiction
  intro off
  have h : degree (J G) x < degree (marked G) x :=
    count_lt (fun _ t => t.1) xy (fun t => off t.2.2)
  have := five_degrees k cap hx
  omega

def remote (G : Host) (x : V) : Set67 :=
  fun v => active G v ∧ remaining x v ∧ ¬ G.adj x v

namespace Joined

def touches (d : Joined G x a b) (v : V) := into d.graph ((marked G).adj x) v

/-- Only the q removed spokes are used in bounding this insertion, and
the already chosen comparison bits remain fixed on every old edge. -/
theorem reinsert (d : Joined G x a b) (k : K4Free G) (cap : Cap G) (hx : fives G x)
    (hv : remote G x v) (pos : 0 < d.touches v) :
    ∃ (F : Host) (T : Set67), TF F ∧ Bound F T 12 ∧
      count T = 66 - into d.graph (remaining x) v ∧
      mass F T T ≤ mass d.graph (far d.graph (remaining x) v) (far d.graph (remaining x) v) +
        2*((5 + (9-d.touches v)/2 : Nat) : Int) := by
  let Y : Set67 := fun w => remaining x w ∧ ¬ d.graph.adj v w
  let L := Selection32.link G Y x
  have disj : count L + d.touches v ≤ degree (marked G) x :=
    count_disjoint_le (fun _ h => h.2) (fun _ h => h.1) (fun _ h t => h.1.2 t.2)
  have eight := (five_degrees k cap hx).2.1
  obtain ⟨p,cost,ok⟩ := single_extension (L := L) (link_tf k) (by omega) d.bits d.good.1
  let old : Triple := fun _ => d.bits
  let u : Spokes := fun _ => p
  have ad : Selection32.Admissible G Y old := fun _ =>
    ⟨d.good.1,fun i j l r s t => d.good.2 i j l ⟨r.1,r.2.1.1,r.2.2.1⟩
      ⟨s.1,s.2.1.1,s.2.2.1⟩ ⟨t.1,t.2.1.1,t.2.2.1⟩⟩
  have fresh : ¬ Y x := fun h => h.1 rfl
  let P := addVertex Y x
  let f := put old x u 0
  have good : Good (inherited G P) f := put_good (u := u) ad (fun _ => ok) fresh 0
  let F := comparison G P f good
  let T := far F P v
  have oldbits {i j : V} (hi : remaining x i) (hj : remaining x j) :
      f i j = d.bits i j := by
    unfold remaining at hi hj
    simp [f,put,hi,hj,old]
  have fv : P v := .inr ⟨hv.2.1,d.graph.loopless _⟩
  have fx : T x := by
    refine ⟨.inl rfl,Ne.symm hv.2.1,?_⟩
    intro e
    exact hv.2.2 (G.symm (e.2.2.elim (fun r => r.1) (fun m => m.1.1)))
  have off : without T x = far d.graph (remaining x) v := by
    funext w
    apply propext
    constructor
    · rintro ⟨⟨p',ne,_⟩,wx⟩
      exact ⟨wx,ne,(p'.resolve_left wx).2⟩
    · rintro ⟨wx,ne,no⟩
      refine ⟨⟨.inr ⟨wx,no⟩,ne,?_⟩,wx⟩
      intro e
      have t := e.2.2
      rw [oldbits hv.2.1 wx] at t
      exact no ⟨hv.2.1,wx,t⟩
  let U := far d.graph (remaining x) v
  have unchanged : mass F U U = mass d.graph U U := by
    have adj {i j} (hi : U i) (hj : U j) : F.adj i j ↔ d.graph.adj i j := by
      have fi : P i := .inr ⟨hi.1,hi.2.2⟩
      have fj : P j := .inr ⟨hj.1,hj.2.2⟩
      change (P i ∧ P j ∧ (Bare G i j ∨ (marked G).adj i j ∧ f i j = true)) ↔
        (remaining x i ∧ remaining x j ∧ (Bare G i j ∨ (marked G).adj i j ∧ d.bits i j = true))
      rw [oldbits hi.1 hj.1]
      exact ⟨fun h => ⟨hi.1,hj.1,h.2.2⟩,fun h => ⟨fi,fj,h.2.2⟩⟩
    apply total_congr
    intro i
    by_cases hi : U i
    · have e : into F U i = into d.graph U i :=
        Nat.le_antisymm (count_mono (fun _ t => ⟨t.1,(adj hi t.1).mp t.2⟩))
          (count_mono fun _ t => ⟨t.1,(adj hi t.1).mpr t.2⟩)
      rw [e]
    · simp [keep,hi]
  have add : into F T x ≤ bareDegree G x + count (fun w => L w ∧ p w = true) := by
    apply count_cover_le
    rintro w ⟨_,e⟩
    rcases e.2.2 with edge|⟨edge,on⟩
    · exact .inl edge
    · have ne : w ≠ x := fun h => G.loopless _ (h ▸ edge.1)
      exact .inr ⟨⟨e.2.1.resolve_left ne,edge⟩,by simpa [f,put,u] using on⟩
  have comp : ComparisonOK G P F := comparison_ok good
  have small : Bound F P 13 := fun A h ind => cap _ (comp.safe A h ind)
  obtain ⟨size,m⟩ := erase_identity fx F
  rw [off] at size m
  rw [unchanged] at m
  unfold U at m
  have sz := split_size hv.2.1 d.graph
  rw [remaining_size] at sz
  have := hx.2
  refine ⟨F,T,comp.triangleFree,shrink small fv,by omega,?_⟩
  omega

theorem touches_slack (d : Joined G x a b) (fees : Charges12) (k : K4Free G) (cap : Cap G)
    (hx : fives G x) (hv : remote G x v) :
    10*(d.touches v : Int) ≤ 7*localL d.graph (remaining x) v := by
  have ok : ComparisonOK G (remaining x) d.graph := comparison_ok d.good
  have bb : Bound d.graph (remaining x) 13 := fun A h ind => cap _ (ok.safe A h ind)
  have deg := deg_upper ok.triangleFree bb v
  have pos : d.touches v ≤ into d.graph (remaining x) v :=
    count_mono fun _ t => ⟨t.2.2.1,t.2⟩
  have small : d.touches v ≤ 8 := Nat.le_trans (count_mono
    (T := (marked G).adj x) (fun _ t => t.1))
    (Nat.le_of_eq (five_degrees k cap hx).2.1)
  by_cases p : 0 < d.touches v
  · obtain ⟨F,T,tf,bound,sz,mm⟩ := d.reinsert k cap hx hv p
    have lower := fees (66 - into d.graph (remaining x) v) (by omega) (by omega) F tf T bound sz
    have diff := (of_decide_eq_true (List.all_eq_true.mp fee_checks
      (into d.graph (remaining x) v) (List.mem_range.mpr (by omega)))).2
    have := far_identity ok.triangleFree hv.2.1
    unfold localL
    omega
  · have := localL_nonneg fees ok.triangleFree bb (remaining_size x) hv.2.1
    omega

theorem remote_slack (d : Joined G x a b) (fees : Charges12) (k : K4Free G)
    (cap : Cap G) (hx : fives G x) :
    10 * mass d.graph (remote G x) ((marked G).adj x) ≤ 7*d.insideL := by
  have ok : ComparisonOK G (remaining x) d.graph := comparison_ok d.good
  have bb : Bound d.graph (remaining x) 13 := fun A h ind => cap _ (ok.safe A h ind)
  unfold mass insideL
  rw [← total_mul,← total_mul]
  apply total_le
  intro v
  by_cases hv : remote G x v
  · rw [show keep (remote G x v) (into d.graph ((marked G).adj x) v : Int) = d.touches v
          from if_pos hv,show keep (active G v ∧ remaining x v) (localL d.graph (remaining x) v)
            = localL d.graph (remaining x) v from if_pos ⟨hv.1,hv.2.1⟩]
    exact d.touches_slack fees k cap hx hv
  · simp only [keep,if_neg hv,Int.mul_zero]
    split
    next h =>
      have := localL_nonneg fees ok.triangleFree bb (remaining_size x) h.2
      omega
    · omega
end Joined

/-- Only the two stated eight-link estimates are used here. -/
structure EightFacts (G : Host) (x : V) : Prop where
  width : 64 ≤ total (fun z => keep ((marked G).adj x z) (degree (J G) z : Int))
  edges : mass (marked G) ((marked G).adj x) ((marked G).adj x) ≤ 24

private theorem split_mark (k : K4Free G) (cap : Cap G) (hx : fives G x)
    (xz : (marked G).adj x z) :
    degree (J G) z = into (marked G) (remote G x) z +
      into (marked G) ((marked G).adj x) z + 1 := by
  have az := five_active k cap hx xz
  change degree (cut (marked G) (active G)) z = _
  rw [inside_degree az]
  let T : Set67 := fun w => active G w ∧ (marked G).adj z w ∧ w ≠ x
  have one : count T + 1 = into (marked G) (active G) z := by
    rw [← count_singleton x]
    apply Nat.le_antisymm
    · exact count_disjoint_le (fun _ t => ⟨t.1,t.2.1⟩)
        (fun _ e => e.symm ▸ (show active G x ∧ (marked G).adj z x from
          ⟨hx.1,(marked G).symm xz⟩)) (fun _ t e => t.2.2 e)
    · apply count_cover_le
      intro w h
      by_cases e : w = x
      · exact .inr e
      · exact .inl ⟨h.1,h.2,e⟩
  rw [← one]
  apply congrArg (fun n => n+1)
  apply Nat.le_antisymm
  · apply count_cover_le
    intro w h
    by_cases e : G.adj x w
    · exact .inr ⟨⟨e,z,G.symm xz.1,h.2.1.1⟩,h.2.1⟩
    · exact .inl ⟨⟨h.1,h.2.2,e⟩,h.2.1⟩
  · exact count_disjoint_le (fun _ h => ⟨h.1.1,h.2,h.1.2.1⟩)
      (fun _ h => ⟨five_active k cap hx h.1,h.2,fun e => G.loopless _ (e ▸ h.1.1)⟩)
      (fun _ h t => h.1.2.2 t.1.1)

private theorem marks_out (k : K4Free G) (cap : Cap G) (hx : fives G x)
    (h : EightFacts G x) :
    32 ≤ mass (marked G) (remote G x) ((marked G).adj x) := by
  let Y := (marked G).adj x
  have eq : total (fun z => keep (Y z) (degree (J G) z : Int)) =
      mass (marked G) Y (remote G x) + mass (marked G) Y Y + count Y := by
    unfold mass
    rw [← indicator,← total_add,← total_add]
    apply total_congr
    intro z
    by_cases hz : Y z
    · have := split_mark k cap hx hz
      unfold Y at *
      simp only [keep,if_pos hz]
      omega
    · simp [keep,hz]
  have cnt : count Y = 8 := (five_degrees k cap hx).2.1
  unfold Y at *
  rw [mass_symm]
  have := h.width
  have := h.edges
  omega

theorem bare_out (k : K4Free G) (cap : Cap G) (hx : fives G x) :
    mass (bareGraph G) (remote G x) ((marked G).adj x) = activeAt G x := by
  rw [mass_symm]
  apply total_congr
  intro z
  have sym : (marked G).adj z x ↔ (marked G).adj x z :=
    ⟨fun h => (marked G).symm h,fun h => (marked G).symm h⟩
  by_cases hz : (marked G).adj x z
  · have eq : into (bareGraph G) (remote G x) z = bareTo G (active G) z := by
      apply Nat.le_antisymm
      · exact count_mono fun _ h => ⟨h.1.1,h.2⟩
      · apply count_mono
        rintro y ⟨ay,b⟩
        have ne : y ≠ x := fun e => (e ▸ b : Bare G z x).2 ((marked G).symm hz).2
        exact ⟨⟨ay,ne,fun e => b.2 ⟨x,hz.1,e⟩⟩,b⟩
    simp only [keep,if_pos hz,eq]
    rw [if_pos ⟨five_active k cap hx hz,sym.mpr hz⟩]
  · simp [keep,sym,hz]

namespace Six

private theorem remote_mass (s : Six G x mode c a) (i : Fin 3)
    (k : K4Free G) (cap : Cap G) (hx : fives G x) (m : mode = .slack) :
    let Y := (marked G).adj x
    let R := remote G x
    mass (s.first i).graph R Y + mass (s.second i).graph R Y =
      mass (marked G) R Y + 2*mass (bareGraph G) R Y := by
  subst mode
  dsimp only
  unfold mass
  rw [← total_add, ← total_mul, ← total_add]
  apply total_congr
  intro v
  by_cases hv : remote G x v
  · simp only [keep,if_pos hv]
    unfold into
    rw [← indicator, ← indicator, ← indicator, ← indicator,
        ← total_add, ← total_mul, ← total_add]
    apply total_congr
    intro z
    by_cases hz : (marked G).adj x z
    · have nz : remaining x z := fun e => G.loopless _ (e ▸ hz.1)
      have av : inner G x v := ⟨hv.1,hv.2.1⟩
      have az : inner G x z := ⟨five_active k cap hx hz,nz⟩
      have characterization {g : Paint} (d : Joined G x g (c i)) :
          ((marked G).adj x z ∧ d.graph.adj v z) ↔
          (Bare G v z ∨ (marked G).adj v z ∧ g v z = true) := by
        have same (e : (marked G).adj v z) := d.sameA v z ⟨e,av,az⟩
        constructor
        · rintro ⟨_,_,_,b'|⟨e,on⟩⟩
          · exact .inl b'
          · exact .inr ⟨e,(same e).symm.trans on⟩
        · intro h
          exact ⟨hz,hv.2.1,nz,h.imp_right (fun t => ⟨t.1,(same t.1).trans t.2⟩)⟩
      rw [propext (characterization (s.first i)),propext (characterization (s.second i))]
      have eq : (bareGraph G).adj v z ↔ Bare G v z := Iff.rfl
      by_cases b' : Bare G v z
      · have no : ¬ (marked G).adj v z := fun e => b'.2 e.2
        simp [keep,hz,b',eq,no]
      · by_cases e : (marked G).adj v z <;> cases t : a v z <;>
          simp [keep,hz,b',eq,e,t,secondColour]
    · simp [keep,hz]
  · simp [keep,hv]

/-- Active field of RootBounds. Each internal marked edge surviving deletion
is used once per pair, and every active bare edge is used twice. -/
theorem active_slack (s : Six G x mode c a) (fees : Charges12)
    (k : K4Free G) (cap : Cap G) (hx : fives G x)
    (facts : EightFacts G x) (m : mode = .slack) (i : Fin 3) :
    320 + 20*activeAt G x ≤ 7*((s.first i).insideL + (s.second i).insideL) := by
  have pair := s.remote_mass i k cap hx m
  dsimp only at pair
  rw [bare_out k cap hx] at pair
  have := marks_out k cap hx facts
  have := (s.first i).remote_slack fees k cap hx
  have := (s.second i).remote_slack fees k cap hx
  omega

end Six

end
end Erdos151.Order67.Selection32
