import order67_lean.master.OrbitReply
import order67_lean.master.OrbitRounds

/-! Recolour the chosen stars in the exterior of a fixed edge. At a
winning leaf one endpoint has a spoke colour occurring at most once,
while the other endpoint still admits complementary strings. -/
namespace Erdos151.Order67.Master.StarGame
open Reduction Exterior41 PathRank R13.Endpoint LowerDensity
open private flexible conflict other_end one_spoke degree_at paintSpoke from order67_lean.master.SmallScreenEndpoint

variable {Q : Host} {r h : List Nat} {v x y : V} {c : Paint}
  {a : Frame Q v r} {i j u w : Slot r} {m : Marks r}

def prior (Q : Host) (v x : V) (c : Paint) : Prop :=
  Good (cut Q (fun t => ¬ pair v x t)) c

theorem replace (good : prior Q v (a.f i) c) (known : Known a c m)
    (free : m.all (fun p => j != p.1 && j != p.2.1) = true)
    {f : Word} (legal : Outside Q v (a.f i) (a.f j) c f) :
    ∃ d, prior Q v (a.f i) d ∧ Known a d m ∧
      ∀ z, Q.adj (a.f j) z → d (a.f j) z = f z := by
  let H := cut Q (fun t => ¬ pair v (a.f i) t)
  have sub : Good (minus H (a.f j)) c :=
    ⟨good.1,fun x y z xy yz zx => good.2 x y z xy.1 yz.1 zx.1⟩
  obtain ⟨d,ok,new,old⟩ := R13.colour_star sub f
    (fun s t ys yt st => legal s t st.2.1 st.2.2 ys.1 yt.1 st.1)
  refine ⟨d,ok,?_,fun z yz => new z (ne yz).symm⟩
  intro p hp
  have avoid := List.all_eq_true.mp free p hp
  simp only [Bool.and_eq_true,bne_iff_ne] at avoid
  exact (old _ _ (fun e => avoid.1 (a.inj e.symm)) (fun e => avoid.2 (a.inj e.symm))).trans
    (known p hp)

theorem finish (k : K4Free Q) (mini : Minimal Q) (good : prior Q v (a.f i) c)
    (small : degree Q (a.f i) = 8) (four : bits r.length (r.get i) = 4)
    (known : Known a c m) {s : Nat} (clearance : clear i i m s = true)
    (unique : (uniqueSpoke i s false || uniqueSpoke i s true) = true) : False := by
  have legal := clear_ok good.1 known clearance
  have star : Star Q (pair v (a.f i)) c v (paintSpoke a s) := by
    intro y z hy hz vy vz yz
    exact legal y z (fun e => hy (.inr (e.elim id id))) (fun e => hz (.inr (e.elim id id))) vy vz yz
  have mix : flexible Q v (a.f i) c false := by
    rw [Bool.or_eq_true] at unique
    rcases unique with lo | hi
    · exact one_spoke a i s false star lo
    exact one_spoke a i s true star hi
  rw [degree_at a] at four
  have twin := (other_end k mini good.1 (a.adj i) small four).2
  apply conflict mix twin
  intro f g hf hg b
  have sw : pair (a.f i) v = pair v (a.f i) := by funext t; simp [pair,or_comm]
  rw [sw] at hg
  apply Classical.byContradiction
  intro no
  obtain ⟨d,ok,_⟩ := restore_pair (a.adj i) good hf hg (t := b)
    (fun y _ vy iy hit => no ⟨y,vy,iy,hit⟩)
  exact mini.1 ⟨d,ok⟩

theorem actual_response (k : K4Free Q) (mini : Minimal Q) (good : prior Q v (a.f i) c)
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
  have xs := reply k mini good.1 (low j mem) (a.adj j) (a.adj i) ((a.row _ _).mp ji)
    (a.adj u) e (a.adj w) f (fun t => iu (a.inj t)) (fun t => iw (a.inj t))
    (fun t => uw (a.inj t))
  rw [degree_at a] at d
  rw [d] at xs
  exact xs


theorem game_wins (k : K4Free Q) (mini : Minimal Q)
    (low : ∀ q : Slot r, q.val ∈ h → degree Q (a.f q) = 8)
    (pos : i.val ∈ h) (four : bits r.length (r.get i) = 4)
    (good : prior Q v (a.f i) c) (known : Known a c m)
    (p : Play r) (ok : check h i m p = true) : False := by
  induction p generalizing c m with
  | win s =>
    rw [check,Bool.and_eq_true] at ok
    exact finish k mini good (low i pos) four known ok.1 ok.2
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
  simp only [Round.ok,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at ok
  exact game_wins k mini low ok.1.1 ok.1.2 good.1 (fun _ h => (List.not_mem_nil h).elim)
    p.game ok.2

end Erdos151.Order67.Master.StarGame

namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerDensity

theorem ten_orbit_screens {Q : Host} (k : K4Free Q) (mini : Minimal Q) :
    OrbitScreens Q := by
  intro v _ r h mem a
  rw [← StarGame.complete] at mem
  obtain ⟨d,hd,e⟩ := List.mem_map.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact StarGame.round_wins k mini d (List.all_eq_true.mp StarGame.rounds_ok d hd)
    (PathRank.Frame.mk a.f a.inj a.adj a.onto a.row)

theorem ten_branch_screens {Q : Host} (k : K4Free Q) (mini : Minimal Q) :
    BranchScreens Q := orbit_screens (ten_orbit_screens k mini)

end Erdos151.Order67.Master

