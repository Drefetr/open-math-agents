import order67_lean.master.FreeReplies38

/-! Keep every prescribed edge blue during a play on a pair of
deleted vertices. All changes occur at unprescribed vertices. -/
namespace Erdos151.Order67.Master.NineFree
open Reduction Exterior41 PathRank R13.Endpoint StarGame
open private flexible conflict degree_at paintAt paintSpoke one_spoke index_data flag
  from order67_lean.master.SmallScreenEndpoint
open scoped Classical
variable {Q : Host} {X : Set67} {r h : List Nat} {v x y u w : V} {c : Paint}
  {a : Frame Q v r} {i j : Slot r} {m : Marks r}

def priorP (Q : Host) (X : Set67) (v x : V) (c : Paint) : Prop :=
  prior Q v x c ∧ ∀ i j, X i → X j → Q.adj i j → c i j = true

theorem hit (p : Root Q X v) (edge : Q.adj v x) (good : priorP Q X v x c)
    (f g : Word) (hf : Star Q (pair v x) c v f) (hg : Star Q (pair v x) c x g)
    (b : Bool) : ∃ z, Q.adj v z ∧ Q.adj x z ∧ f z = b ∧ g z = b := by
  apply Classical.byContradiction
  intro no
  obtain ⟨d,ok,_,_,away⟩ := restore_pair edge good.1 hf hg (t := b)
    (fun z _ vz xz eq => no ⟨z,vz,xz,eq⟩)
  have outside (i) (hi : X i) : ¬ pair v x i := fun h =>
    h.elim (fun a => p.root.2 (a ▸ hi)) (fun a => (p.near x edge).2 (a ▸ hi))
  exact p.critical.bad ⟨d,ok,fun i j xi xj ij =>
    (away i j (outside i xi) (outside j xj)).trans (good.2 i j xi xj ij)⟩

theorem replaceP (p : Root Q X v) (good : priorP Q X v (a.f i) c) (known : Known a c m)
    (free : m.all (fun p => j != p.1 && j != p.2.1) = true)
    {f : Word} (legal : Outside Q v (a.f i) (a.f j) c f) :
    ∃ d, priorP Q X v (a.f i) d ∧ Known a d m ∧
      ∀ z, Q.adj (a.f j) z → d (a.f j) z = f z := by
  let H := cut Q (fun t => ¬ pair v (a.f i) t)
  have sub : Good (minus H (a.f j)) c :=
    ⟨good.1.1,fun x y z xy yz zx => good.1.2 x y z xy.1 yz.1 zx.1⟩
  obtain ⟨d,ok,new,old⟩ := R13.colour_star sub f
    (fun s t ys yt st => legal s t st.2.1 st.2.2 ys.1 yt.1 st.1)
  refine ⟨d,⟨ok,?_⟩,?_,fun z yz => new z (ne yz).symm⟩
  · intro u w hu hw uw
    have outside (z) (hz : X z) : z ≠ a.f j := fun e => (p.near _ (a.adj j)).2 (e ▸ hz)
    exact (old _ _ (outside _ hu) (outside _ hw)).trans (good.2 _ _ hu hw uw)
  intro p hp
  have avoid := List.all_eq_true.mp free p hp
  simp only [Bool.and_eq_true,bne_iff_ne] at avoid
  exact (old _ _ (fun e => avoid.1 (a.inj e.symm)) (fun e => avoid.2 (a.inj e.symm))).trans
    (known p hp)

theorem finishP (p : Root Q X v) (good : priorP Q X v (a.f i) c)
    (small : degree Q (a.f i) = 8) (four : bits r.length (r.get i) = 4)
    (known : Known a c m) {s : Nat} (clearance : clear i i m s = true)
    (unique : (uniqueSpoke i s false || uniqueSpoke i s true) = true) : False := by
  have legal := clear_ok good.1.1 known clearance
  have star : Star Q (pair v (a.f i)) c v (paintSpoke a s) := by
    intro y z hy hz vy vz yz
    exact legal y z (fun e => hy (.inr (e.elim id id))) (fun e => hz (.inr (e.elim id id))) vy vz yz
  have mix : flexible Q v (a.f i) c false := by
    rw [Bool.or_eq_true] at unique
    rcases unique with lo | hi
    · exact one_spoke a i s false star lo
    exact one_spoke a i s true star hi
  rw [degree_at a] at four
  have twin := (other_end p good.1.1 (a.adj i) small four).2
  apply conflict mix twin
  intro f g hf hg b
  have sw : pair (a.f i) v = pair v (a.f i) := by funext t; simp [pair,or_comm]
  rw [sw] at hg
  exact hit p (a.adj i) good f g hf hg b

theorem responseP {u w : Slot r} (p : Root Q X v) (good : priorP Q X v (a.f i) c)
    (low : ∀ q : Slot r, q.val ∈ h → degree Q (a.f q) = 8)
    {same : Bool} (ok : request h m i j u w same = true) :
    Response Q v (a.f i) (a.f j) (a.f u) (a.f w) c same ∧
      m.all (fun p => j != p.1 && j != p.2.1) = true ∧
      Q.adj (a.f j) (a.f u) ∧ Q.adj (a.f j) (a.f w) := by
  simp only [request,ready,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨mem,ji⟩,ju⟩,iu⟩,free⟩,jw⟩,iw⟩,uw⟩,d⟩ := ok
  have e := (a.row _ _).mp ju
  have f := (a.row _ _).mp jw
  refine ⟨?_,free,e,f⟩
  have xs := reply p good.1.1 (low j mem) (a.adj j) (a.adj i) ((a.row _ _).mp ji)
    (a.adj u) e (a.adj w) f (fun t => iu (a.inj t)) (fun t => iw (a.inj t))
    (fun t => uw (a.inj t))
  rw [degree_at a] at d
  rw [d] at xs
  exact xs


theorem constantP (p : Root Q X v) (good : priorP Q X v (a.f i) c)
    (small : degree Q (a.f i) = 8) (known : Known a c m) {s : Nat} {b : Bool}
    (clearance : clear i i m s = true) (same : PairGame.fixed i s b = true) : False := by
  obtain ⟨g,hg⟩ := PairGame.available p.critical.four good.1.1 (a.adj i) small
  obtain ⟨z,vz,iz,hz,_⟩ := hit p (a.adj i) good _ _ (PairGame.assign good.1 known clearance) hg b
  obtain ⟨j,rfl⟩ := a.onto _ vz
  rw [paintAt] at hz
  have := List.all_eq_true.mp same j (List.mem_finRange _)
  simp only [Bool.not_true,Bool.false_or,bne_self_eq_false,Bool.false_eq_true,(a.row i j).mpr iz,hz] at this

theorem twinP (p : Root Q X v) (good : priorP Q X v (a.f i) c)
    (small : degree Q (a.f i) = 8) (known : Known a c m) {s t : Nat}
    (few : bits r.length (r.get i) ≤ 3)
    (hs : clear i i m s = true) (ht : clear i i m t = true)
    (diff : PairGame.differ i s t = true) : False := by
  obtain ⟨g,hg⟩ := PairGame.available p.critical.four good.1.1 (a.adj i) small
  let A := fun z => Q.adj (a.f i) z ∧ Q.adj v z
  let C := fun b z => A z ∧ g z = b
  have two (b : Bool) : 2 ≤ count (C b) := by
    obtain ⟨y,vy,iy,sy,gy⟩ := hit p (a.adj i) good _ _ (PairGame.assign good.1 known hs) hg b
    obtain ⟨z,vz,iz,tz,gz⟩ := hit p (a.adj i) good _ _ (PairGame.assign good.1 known ht) hg b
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


end Erdos151.Order67.Master.NineFree
