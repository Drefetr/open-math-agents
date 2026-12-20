import order67_lean.master.OrbitRun
import order67_lean.master.SmallScreenJoint

/-! At a light endpoint, deleting the edge partner leaves a triangle-free
link on at most seven vertices. It always admits a legal spoke string.
With at most three shared spokes, one colour occurs at most once. -/
namespace Erdos151.Order67.Master.PairGame
open Reduction Exterior41 PathRank R13.Endpoint StarGame
open private flexible conflict other_end degree_at paintSpoke paintAt from order67_lean.master.SmallScreenEndpoint
open private orient from order67_lean.witness.Restore

variable {Q : Host} {r h : List Nat} {v x : V} {c : Paint}
  {a : Frame Q v r} {i : Slot r} {m : Marks r}

theorem available (k : K4Free Q) (sym : ∀ y z, c y z = c z y) (edge : Q.adj v x)
    (light : degree Q x = 8) :
    ∃ g, Star Q (pair v x) c x g := by
  have ne' := (ne edge).symm
  have size := count_lt (S := (minus Q v).adj x) (T := Q.adj x)
    (fun _ t => t.1) (Q.symm edge) (fun h => h.2.2 rfl)
  change _ < degree Q x at size
  have free : K4Free (minus Q v) := k.mono (fun _ _ e => e.1)
  obtain ⟨g,ok⟩ := orient sym (WitnessCore.split_of_le_seven
    (WitnessCore.link_triangleFree free x) (by omega))
  refine ⟨g,?_⟩
  intro y z hy hz xy xz yz
  have nv : y ≠ v := fun e => hy (.inl e)
  have nw : z ≠ v := fun e => hz (.inl e)
  exact ok _ _ ⟨xy,ne',nv⟩ ⟨xz,ne',nw⟩ ⟨yz,nv,nw⟩

theorem hit (mini : Minimal Q) (edge : Q.adj v x) (good : prior Q v x c)
    (f g : Word) (hf : Star Q (pair v x) c v f) (hg : Star Q (pair v x) c x g)
    (b : Bool) : ∃ z, Q.adj v z ∧ Q.adj x z ∧ f z = b ∧ g z = b := by
  apply Classical.byContradiction
  intro no
  obtain ⟨d,ok,_⟩ := restore_pair edge good hf hg (t := b)
    (fun z _ vz xz eq => no ⟨z,vz,xz,eq⟩)
  exact mini.1 ⟨d,ok⟩

theorem assign (good : prior Q v (a.f i) c) (known : Known a c m) {s : Nat}
    (ok : clear i i m s = true) :
    Star Q (pair v (a.f i)) c v (paintSpoke a s) := by
  intro y z hy hz vy vz yz
  exact clear_ok good.1 known ok y z (fun e => hy (.inr (e.elim id id)))
    (fun e => hz (.inr (e.elim id id))) vy vz yz

def fixed (i : Slot r) (s : Nat) (b : Bool) : Bool :=
  (List.finRange r.length).all fun j => !(r.get i).testBit j.val || s.testBit j.val != b

def differ (i : Slot r) (s t : Nat) : Bool :=
  (List.finRange r.length).all fun j => !(r.get i).testBit j.val || s.testBit j.val != t.testBit j.val

theorem constant_end (k : K4Free Q) (mini : Minimal Q) (good : prior Q v (a.f i) c)
    (small : degree Q (a.f i) = 8) (known : Known a c m) {s : Nat} {b : Bool}
    (clearance : clear i i m s = true) (same : fixed i s b = true) : False := by
  obtain ⟨g,hg⟩ := available k good.1 (a.adj i) small
  obtain ⟨z,vz,iz,hz,_⟩ := hit mini (a.adj i) good _ _ (assign good known clearance) hg b
  obtain ⟨j,rfl⟩ := a.onto _ vz
  rw [paintAt] at hz
  have := List.all_eq_true.mp same j (List.mem_finRange _)
  simp only [Bool.not_true,Bool.false_or,bne_self_eq_false,Bool.false_eq_true,(a.row i j).mpr iz,hz] at this

theorem twin_end (k : K4Free Q) (mini : Minimal Q) (good : prior Q v (a.f i) c)
    (small : degree Q (a.f i) = 8) (known : Known a c m) {s t : Nat}
    (few : bits r.length (r.get i) ≤ 3)
    (hs : clear i i m s = true) (ht : clear i i m t = true)
    (diff : differ i s t = true) : False := by
  obtain ⟨g,hg⟩ := available k good.1 (a.adj i) small
  let A := fun z => Q.adj (a.f i) z ∧ Q.adj v z
  let C := fun b z => A z ∧ g z = b
  have two (b : Bool) : 2 ≤ count (C b) := by
    obtain ⟨y,vy,iy,sy,gy⟩ := hit mini (a.adj i) good _ _ (assign good known hs) hg b
    obtain ⟨z,vz,iz,tz,gz⟩ := hit mini (a.adj i) good _ _ (assign good known ht) hg b
    have ne : z ≠ y := by
      rintro rfl
      obtain ⟨j,rfl⟩ := a.onto _ vz
      rw [paintAt] at sy tz
      have := List.all_eq_true.mp diff j (List.mem_finRange _)
      simp only [Bool.not_true,Bool.false_or,bne_self_eq_false,Bool.false_eq_true,(a.row i j).mpr iz,sy,tz] at this
    have := count_lt (S := fun x => x = y) (T := C b)
      (fun _ h => h.symm ▸ And.intro ⟨iy,vy⟩ gy) ⟨⟨iz,vz⟩,gz⟩ ne
    rw [count_singleton] at this
    exact this
  have sum := count_disjoint_le (S := C false) (T := C true) (U := A)
    (fun _ h => h.1) (fun _ h => h.1) (fun _ h t => Bool.false_ne_true (h.2.symm.trans t.2))
  rw [degree_at a] at few
  have : count A ≤ 3 := few
  have := two false
  have := two true
  omega

inductive Play (r : List Nat)
  | win (s : Nat)
  | plain (s : Nat) (b : Bool)
  | twin (s t : Nat)
  | read (i j : Slot r) (low high : Play r)
  | one (j k : Slot r) (b : Bool) (next : Play r)
  | same (j k l : Slot r) (low high : Play r)
  | either (j k : Slot r) (b : Bool) (l : Slot r) (d : Bool) (left right : Play r)

def check (h : List Nat) (i : Slot r) (m : Marks r) : Play r → Bool
  | .win s => bits r.length (r.get i) == 4 && clear i i m s && (uniqueSpoke i s false || uniqueSpoke i s true)
  | .plain s b => clear i i m s && fixed i s b
  | .twin s t => decide (bits r.length (r.get i) ≤ 3) && clear i i m s && clear i i m t && differ i s t
  | .read u v a b => check h i ((u,v,false)::m) a && check h i ((u,v,true)::m) b
  | .one j k b t => ready h m i j k && bits r.length (r.get j) == 4 &&
      check h i ((j,k,b)::m) t
  | .same j k l a b => request h m i j k l true &&
      check h i ((j,k,false)::(j,l,false)::m) a &&
      check h i ((j,k,true)::(j,l,true)::m) b
  | .either j k b l d a e => request h m i j k l false &&
      check h i ((j,k,b)::m) a && check h i ((j,l,d)::m) e

structure Round where
  rows : List Nat
  clause : List Nat
  i : Slot rows
  game : Play rows

def Round.ok (s : Round) : Bool :=
  s.clause.contains s.i.val &&
  check s.clause s.i [] s.game

theorem game_wins (k : K4Free Q) (mini : Minimal Q)
    (low : ∀ q : Slot r, q.val ∈ h → degree Q (a.f q) = 8)
    (pos : i.val ∈ h)
    (good : prior Q v (a.f i) c) (known : Known a c m)
    (p : Play r) (ok : check h i m p = true) : False := by
  induction p generalizing c m with
  | win s =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    exact finish k mini good (low i pos) ok.1.1 known ok.1.2 ok.2
  | plain s b =>
    rw [check,Bool.and_eq_true] at ok
    exact constant_end k mini good (low i pos) known ok.1 ok.2
  | twin s t =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact twin_end k mini good (low i pos) known ok.1.1.1 ok.1.1.2 ok.1.2 ok.2
  | read j u _ _ l t =>
    rw [check,Bool.and_eq_true] at ok
    cases e : c (a.f j) (a.f u)
    · exact l good (known.add e) ok.1
    exact t good (known.add e) ok.2
  | one j u b _ next =>
    simp only [check,ready,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨mem,_⟩,ju⟩,_⟩,free⟩,deg⟩,remaining⟩ := ok
    have e := (a.row _ _).mp ju
    rw [degree_at a] at deg
    obtain ⟨f,legal,value⟩ := choose_bit k mini good.1 (low j mem) (a.adj j) deg (a.adj u) e b (a.f i)
    obtain ⟨d,new,seen,play⟩ := replace good known free legal
    exact next new (seen.add ((play _ e).trans value)) remaining
  | same j u w _ _ l t =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨⟨f,_,legal,_,equal⟩,free,e,g⟩ := actual_response k mini good low ok.1.1
    change f (a.f u) = f (a.f w) at equal
    obtain ⟨d,new,seen,play⟩ := replace good known free legal
    cases bit : f (a.f u)
    · exact l new ((seen.add ((play _ g).trans (equal.symm.trans bit))).add ((play _ e).trans bit)) ok.1.2
    exact t new ((seen.add ((play _ g).trans (equal.symm.trans bit))).add ((play _ e).trans bit)) ok.2
  | either j u b w d _ _ l t =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨⟨f,g,legal,legal',diff⟩,free,e,h⟩ := actual_response k mini good low ok.1.1
    change f (a.f u) ≠ g (a.f u) ∨ f (a.f w) ≠ g (a.f w) at diff
    have hit (a b c : Bool) (d : a ≠ b) : a = c ∨ b = c := by
      cases a <;> cases b <;> cases c <;> simp_all
    rcases diff with left|right
    · rcases hit _ _ b left with b0|b1
      · obtain ⟨_,new,seen,play⟩ := replace good known free legal
        exact l new (seen.add ((play _ e).trans b0)) ok.1.2
      obtain ⟨_,new,seen,play⟩ := replace good known free legal'
      exact l new (seen.add ((play _ e).trans b1)) ok.1.2
    rcases hit _ _ d right with d0|d1
    · obtain ⟨_,new,seen,play⟩ := replace good known free legal
      exact t new (seen.add ((play _ h).trans d0)) ok.2
    obtain ⟨_,new,seen,play⟩ := replace good known free legal'
    exact t new (seen.add ((play _ h).trans d1)) ok.2

theorem round_wins (k : K4Free Q) (mini : Minimal Q) (p : Round)
    (ok : p.ok = true) (a : Frame Q v p.rows) :
    ∃ i : Slot p.rows, i.val ∈ p.clause ∧ 9 ≤ degree Q (a.f i) := by
  apply Classical.byContradiction
  intro no
  have low (q : Slot p.rows) (hq : q.val ∈ p.clause) : degree Q (a.f q) = 8 := by
    have := WitnessCore.minimum_degree k mini (show support Q (a.f q) from ⟨v,Q.symm (a.adj q)⟩)
    have hi : ¬ 9 ≤ degree Q (a.f q) := fun h => no ⟨q,hq,h⟩
    omega
  obtain ⟨c,good,_⟩ := R13.endpoint mini v (a.f p.i) (a.adj p.i)
  simp only [Round.ok,Bool.and_eq_true,List.contains_iff_mem] at ok
  exact game_wins k mini low ok.1 good.1 (fun _ h => (List.not_mem_nil h).elim)
    p.game ok.2

end Erdos151.Order67.Master.PairGame
