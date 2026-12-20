import order67_lean.lowerprices.Application
import order67_lean.lowerdensity.Links

/-! Three high bare contacts at an active vertex of bare degree five.
Only the unlabelled eight-position links from the small census are used.
The calculation allows every assignment of light and heavy positions. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices LowerDensity PathRank
open scoped Classical
open LowerDensity.Small (Case cases89)
variable {G Q : Host} {r : V → Nat} {x y : V} {c : Case} {m : Nat}

def fiveEdge (c : Case) (i j : Fin c.rows.length) : Bool :=
  (c.rows.get i).testBit j.val

def fiveBlocked (c : Case) (i z j : Fin c.rows.length) : Bool :=
  i != j && !fiveEdge c i j &&
    (List.finRange c.rows.length).any fun u => fiveEdge c z u && fiveEdge c j u

/-- If i keeps just two neighbours, a pair of adjacent positions blocked
at the same neighbour z cannot both be reached through the other one. -/
def fiveConflict (c : Case) (i : Fin c.rows.length) : Bool :=
  let p := List.finRange c.rows.length
  p.any fun z => fiveEdge c i z && p.any fun j => fiveBlocked c i z j &&
    p.any fun u => fiveEdge c j u && fiveBlocked c i z u

def fiveForks (c : Case) : Bool :=
  c.rows.length != 8 || (List.finRange c.rows.length).all fun i =>
    bits c.rows.length (c.rows.get i) != 2 || fiveConflict c i ||
    (List.finRange c.rows.length).all fun z =>
      !fiveEdge c i z || decide (4 ≤ bits c.rows.length (c.rows.get z))

def fiveRate (c : Case) (m : Nat) (i : Fin c.rows.length) : Int :=
  let d := bits c.rows.length (c.rows.get i)
  17 - (d : Int) - (if m.testBit i.val || (d == 2 &&
    (List.finRange c.rows.length).any fun j => fiveEdge c i j && !m.testBit j.val) then 1 else 0)

def fiveRates (c : Case) : Bool :=
  c.rows.length != 8 || (List.range 256).all fun m =>
    decide (((List.finRange c.rows.length).map (fiveRate c m)).sum ≤ 112)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem five_checked : cases89.all fiveForks = true ∧ cases89.all fiveRates = true := by
  decide +kernel

theorem five_chart (census : Small.Census) (k : K4Free Q) (mi : Minimal Q) (d : degree Q x = 8) :
    ∃ c ∈ cases89, ∃ m < 256, Nonempty (Chart Q x c.group m) := by
  have h := WitnessCore.support_iff_degree_pos.mpr (show 0 < degree Q x by omega)
  have root := R13.root_strong k mi h
  obtain ⟨c,hc,⟨a⟩⟩ := Ten.numberBase Case.rows cases89 k root
    (fun _ e => mi.two_triangles e) (census _ root.1 (by omega))
  let M := Ten.pack ((List.finRange c.rows.length).filter fun i => decide (9 ≤ degree Q (a.f i)))
  let mask := M % 2^c.rows.length
  have sm : mask < 2^c.rows.length := Nat.mod_lt _ (Nat.two_pow_pos _)
  have ch : Chart Q x c.group mask := ⟨a.f,a.inj,a.adj,a.onto,a.row,fun i => by
    have lt : i.val < c.rows.length := i.isLt
    unfold mask M
    rw [Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and,
      Ten.reads _ (show Fin c.rows.length from i),List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => .inr h.2,fun h => ⟨List.mem_finRange _,h.resolve_left id⟩⟩⟩
  have size : c.rows.length = 8 := ch.size.trans d
  rw [size] at sm
  exact ⟨c,hc,mask,sm,⟨ch⟩⟩

theorem five_conflict {F : Host} {S I : Set67} (sat : Saturated F S I)
    (ch : Chart Q y c.group m) (inc : ∀ i, S (ch.f i))
    (sub : ∀ i j, fiveEdge c i j = true → F.adj (ch.f i) (ch.f j))
    (i : Fin c.rows.length) (deg : degree F (ch.f i) = 2)
    (exactRow : ∀ j, F.adj (ch.f i) (ch.f j) → fiveEdge c i j = true) :
    fiveConflict c i ≠ true := by
  intro h
  unfold fiveConflict at h
  obtain ⟨z,_,hz⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true] at hz
  obtain ⟨iz,s⟩ := hz
  obtain ⟨j,_,j0⟩ := List.any_eq_true.mp s
  rw [Bool.and_eq_true] at j0
  obtain ⟨bj,hj⟩ := j0
  obtain ⟨u,_,u0⟩ := List.any_eq_true.mp hj
  rw [Bool.and_eq_true] at u0
  obtain ⟨ju,bu⟩ := u0
  have forced (t : Fin c.rows.length) (bt : fiveBlocked c i z t = true) :
      ∃ a, F.adj (ch.f i) a ∧ a ≠ ch.f z ∧ F.adj a (ch.f t) := by
    unfold fiveBlocked at bt
    rw [Bool.and_eq_true] at bt
    obtain ⟨b,cov⟩ := bt
    rw [Bool.and_eq_true] at b
    obtain ⟨ne,off⟩ := b
    obtain ⟨p,_,hp⟩ := List.any_eq_true.mp cov
    rw [Bool.and_eq_true] at hp
    obtain ⟨zp,tp⟩ := hp
    obtain ⟨a,ai,at'⟩ := sat.diameter (inc i) (inc t)
      (fun eq => bne_iff_ne.mp ne (ch.inj eq))
      (fun e => by rw [exactRow _ e] at off; contradiction)
    refine ⟨a,F.symm ai,?_,at'⟩
    intro eq
    rw [eq] at at'
    exact sat.free _ _ _ ⟨at',sub _ _ tp,F.symm (sub _ _ zp)⟩
  obtain ⟨a,ia,az,aj⟩ := forced j bj
  obtain ⟨b,ib,bz,bu'⟩ := forced u bu
  have ab : a ≠ b := by
    intro eq
    rw [eq] at aj
    exact sat.free _ _ _ ⟨aj,sub _ _ ju,F.symm bu'⟩
  let D := fun v => F.adj (ch.f i) v ∧ v ≠ ch.f z
  have one : count D < degree F (ch.f i) :=
    count_lt (fun _ p => p.1) (sub _ _ iz) (fun p => p.2 rfl)
  have two : count (fun v => v = a) + count (fun v => v = b) ≤ count D :=
    count_disjoint_le (by rintro _ rfl; exact ⟨ia,az⟩) (by rintro _ rfl; exact ⟨ib,bz⟩)
      (fun _ e f => ab (e.symm.trans f))
  rw [count_singleton,count_singleton] at two
  omega

theorem five_heavy (k : K4Free G) (w : Witness G Q) (census : Small.Census)
    (L : Links G r) (sat : ∀ v, ∃ I, count I = r v ∧ Saturated (L.F v) ((marked G).adj v) I)
    (dy : degree Q y = 8) (yx : Q.adj y x) (d : joint Q y x (fun _ => True) = 2)
    (f : degree (L.F y) x = 2) {z : V} (yz : Q.adj y z) (xz : Q.adj x z) :
    9 ≤ degree Q z := by
  have kq := k.mono (w.1.trans (marked_sub G))
  obtain ⟨c,hc,m,_,⟨ch⟩⟩ := five_chart census kq w.2 dy
  obtain ⟨i,rfl⟩ := ch.onto x yx
  obtain ⟨j,rfl⟩ := ch.onto z yz
  obtain ⟨I,_,s⟩ := sat y
  have inc (v : V) (e : Q.adj y v ∧ Q.adj (ch.f i) v ∧ True) : (L.F y).adj (ch.f i) v :=
    L.extendsLink _ _ _ (w.1 yx).1 (w.1 e.1).1 (w.1 e.2.1).1
  have sub (u v : Fin c.rows.length) (e : fiveEdge c u v = true) :
      (L.F y).adj (ch.f u) (ch.f v) :=
    L.extendsLink _ _ _ (w.1 (ch.adj u)).1 (w.1 (ch.adj v)).1 (w.1 ((ch.row u v).mp e)).1
  have exactRow (u : Fin c.rows.length) (e : (L.F y).adj (ch.f i) (ch.f u)) :
      fiveEdge c i u = true := by
    apply (ch.row i u).mpr
    apply Classical.byContradiction
    intro no
    have lt : joint Q y (ch.f i) (fun _ => True) < degree (L.F y) (ch.f i) :=
      count_lt inc e (fun p => no p.2.1)
    omega
  have no := five_conflict s ch (fun u => w.1 (ch.adj u)) sub i f exactRow
  have fork := List.all_eq_true.mp five_checked.1 c hc
  have size : c.rows.length = 8 := ch.size.trans dy
  unfold fiveForks at fork
  rw [bne_eq_false_iff_eq.mpr size,Bool.false_or] at fork
  have line := List.all_eq_true.mp fork i (List.mem_finRange _)
  have two : bits c.rows.length (c.rows.get i) = 2 := (ch.codegree i).trans d
  rw [bne_eq_false_iff_eq.mpr two,Bool.false_or] at line
  rw [Bool.or_eq_true] at line
  have rows := line.resolve_left no
  have hit : fiveEdge c i j = true := (ch.row i j).mpr xz
  have bound := List.all_eq_true.mp rows j (List.mem_finRange _)
  rw [hit,Bool.not_true,Bool.false_or,decide_eq_true_eq] at bound
  have lo := WitnessCore.minimum_degree kq w.2 (show support Q (ch.f j) from ⟨y,Q.symm yz⟩)
  by_cases d8 : degree Q (ch.f j) = 8
  · have le := R13.light_codegree kq w.2 yz dy d8
    have v : bits c.rows.length (c.rows.get j) =
        count (fun z => Q.adj y z ∧ Q.adj (ch.f j) z) := by
      simpa only [joint,and_true,Case.group] using ch.codegree j
    omega
  omega

noncomputable def fiveCost (L : Links G r) (x y : V) : Int :=
  2 * (bareDegree G y : Int) + L.u x y

theorem five_cost_le (k : K4Free G) (cap : Cap G) (w : Witness G Q)
    (census : Small.Census) (L : Links G r)
    (sat : ∀ v, ∃ I, count I = r v ∧ Saturated (L.F v) ((marked G).adj v) I)
    (ch : Chart Q x c.group m) (i : Fin c.rows.length) :
    fiveCost L x (ch.f i) ≤ fiveRate c m i := by
  have e := ch.adj i
  have mark := w.1 (Q.symm e)
  have lo := minimum k w (ch.f i) ⟨x,Q.symm e⟩
  have hi := degree_mono w.1 (ch.f i)
  have part := degree_split G (ch.f i)
  have top := degree_le k cap (ch.f i)
  have lt := L.degree_lt mark
  have eq : bits c.rows.length (c.rows.get i) = joint Q (ch.f i) x (fun _ => True) :=
    (ch.codegree i).trans (joint_swap ..)
  have transverse : joint Q (ch.f i) x (fun _ => True) ≤ degree (L.F (ch.f i)) x :=
    count_mono (fun _ t => L.extendsLink _ _ _ mark.1 (w.1 t.1).1 (w.1 t.2.1).1)
  unfold fiveCost Links.u Links.units fiveRate
  simp only [if_pos mark]
  split
  · rename_i more
    rw [Bool.or_eq_true] at more
    rcases more with heavy|light
    · have := (ch.heavy i).mp heavy
      omega
    rw [Bool.and_eq_true,beq_iff_eq] at light
    obtain ⟨j,_,v⟩ := List.any_eq_true.mp light.2
    rw [Bool.and_eq_true,Bool.not_eq_true'] at v
    have off : ¬ 9 ≤ degree Q (ch.f j) := by
      intro h
      have t := (ch.heavy j).mpr h
      rw [v.2] at t
      contradiction
    by_cases h : degree Q (ch.f i) = 8 ∧ degree (L.F (ch.f i)) x = 2
    · have := five_heavy k w census L sat h.1 (Q.symm e) (eq.symm.trans light.1) h.2
        ((ch.row i j).mp v.1) (ch.adj j)
      contradiction
    omega
  omega

theorem five_marked (k : K4Free G) (cap : Cap G) (w : Witness G Q)
    (census : Small.Census) (L : Links G r)
    (sat : ∀ v, ∃ I, count I = r v ∧ Saturated (L.F v) ((marked G).adj v) I)
    (d : degree Q x = 8) : neighbours Q (fiveCost L x) x ≤ 112 := by
  obtain ⟨c,hc,m,sm,⟨ch⟩⟩ := five_chart census (k.mono (w.1.trans (marked_sub G))) w.2 d
  have rates := List.all_eq_true.mp five_checked.2 c hc
  have size : c.rows.length = 8 := ch.size.trans d
  unfold fiveRates at rates
  rw [bne_eq_false_iff_eq.mpr size,Bool.false_or] at rates
  have bound := of_decide_eq_true (List.all_eq_true.mp rates m (List.mem_range.mpr sm))
  have perm : ∀ {s t : List Int}, s.Perm t → s.sum = t.sum := by
    intro s t p
    induction p with
    | nil => rfl
    | cons a _ h => rw [List.sum_cons,List.sum_cons,h]
    | swap a b l => simp only [List.sum_cons]; omega
    | trans _ _ h t => exact h.trans t
  have actual : ((List.finRange c.rows.length).map (fiveCost L x ∘ ch.f)).sum =
      neighbours Q (fiveCost L x) x := by
    have h := perm (ch.allPerm.map (fiveCost L x))
    rw [List.map_map] at h
    refine h.trans ?_
    unfold neighbours Exterior41.total
    induction List.finRange 67 with
    | nil => rfl
    | cons i is ih => by_cases e : Q.adj x i <;> simp [e,keep] at ih ⊢ <;> omega
  rw [← actual]
  apply Int.le_trans _ bound
  induction List.finRange c.rows.length with
  | nil => exact Int.le_refl _
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Int.add_le_add (five_cost_le k cap w census L sat ch i) ih

theorem five_supply (k : K4Free G) (cap : Cap G) (L : Links G r)
    (eq : ∀ i, Q.adj x i ↔ (marked G).adj x i) :
    Pay.rawSupply G (income L) x ≤ neighbours Q (fiveCost L x) x +
      8 * (bareDegree G x : Int) + 16 * highBare G x := by
  unfold Pay.rawSupply income Pay.rawBare neighbours bareDegree highBare
  rw [← indicator,← indicator,← total_mul,← total_mul,← total_mul,
    ← total_add,← total_add,← total_add]
  apply Exterior41.total_le
  intro v
  rw [eq,show count (Bare G v) = bareDegree G v from rfl]
  by_cases e : (marked G).adj x v
  · have no : ¬ Bare G x v := fun a => a.2 e.2
    simp [keep,e,e.1,no,fiveCost]
    omega
  have off := L.off e
  by_cases a : G.adj x v
  · have b : Bare G x v := ⟨a,fun t => e ⟨a,t⟩⟩
    have := degree_le k cap v
    have := degree_split G v
    by_cases hi : 6 ≤ bareDegree G v <;> simp [keep,e,off,a,b,hi] <;> omega
  have no : ¬ Bare G x v := fun t => a t.1
  simp [keep,e,off,a,no]

/-- A five-bare active vertex has exactly eight marked neighbours.
The contact floor is 186. The marked neighbours supply at most 112,
and five bare neighbours with at most two highs supply at most 72. -/
theorem active_five (k : K4Free G) (cap : Cap G) (census : Small.Census)
    (L : Links G r) (sat : ∀ v, ∃ I, count I = r v ∧ Saturated (L.F v) ((marked G).adj v) I)
    (floors : Pay.Floors G (income L)) (x : V) (act : active G x)
    (b : bareDegree G x = 5) : 3 ≤ highBare G x := by
  obtain ⟨Q,w,s⟩ := WitnessCore.active_iff.mp act
  have lo := minimum k w x s
  have hi := degree_mono w.1 x
  have part := degree_split G x
  have top := degree_le k cap x
  have eq (i : V) : Q.adj x i ↔ (marked G).adj x i := by
    refine ⟨fun h => w.1 h,fun h => ?_⟩
    apply Classical.byContradiction
    intro no
    have : degree Q x < degree (marked G) x := count_lt (fun _ p => w.1 p) h no
    omega
  have mark := five_marked k cap w census L sat (show degree Q x = 8 by omega)
  have raw := five_supply k cap L eq
  have score := floors.basicFloor x (by omega)
  rw [show degree G x = 13 by omega,b,show contacts 13 5 = 186 by decide] at score
  have := (Pay.basic_raw (M := income L) L.cover x).1
  have := (Pay.incoming_bounds k cap x).1
  omega

end Erdos151.Order67.Master
