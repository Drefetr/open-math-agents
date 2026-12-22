import order67_lean.master.FreePlay38

/-! A nine-position star in a minimal failed prescription cannot
have all nine positions free and light. -/
namespace Erdos151.Order67.Master.NineFree
open Reduction Exterior41 PathRank R13.Endpoint StarGame
open private flexible conflict degree_at paintAt paintSpoke one_spoke index_data flag
  from order67_lean.master.SmallScreenEndpoint
open scoped Classical
variable {Q : Host} {X : Set67} {r h : List Nat} {v x y u w : V} {c : Paint}
  {a : Frame Q v r} {i j : Slot r} {m : Marks r}


theorem gameP (root : Root Q X v)
    (low : ∀ q : Slot r, q.val ∈ h → degree Q (a.f q) = 8)
    (pos : i.val ∈ h)
    (good : priorP Q X v (a.f i) c) (known : Known a c m)
    (p : PairGame.Play r) (ok : PairGame.check h i m p = true) : False := by
  induction p generalizing c m with
  | win s =>
    rw [PairGame.check,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    exact finishP root good (low i pos) ok.1.1 known ok.1.2 ok.2
  | plain s b =>
    rw [PairGame.check,Bool.and_eq_true] at ok
    exact constantP root good (low i pos) known ok.1 ok.2
  | twin s t =>
    simp only [PairGame.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact twinP root good (low i pos) known ok.1.1.1 ok.1.1.2 ok.1.2 ok.2
  | read j u _ _ l t =>
    rw [PairGame.check,Bool.and_eq_true] at ok
    cases e : c (a.f j) (a.f u)
    · exact l good (known.add e) ok.1
    exact t good (known.add e) ok.2
  | one j u b _ next =>
    simp only [PairGame.check,ready,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨mem,_⟩,ju⟩,_⟩,free⟩,deg⟩,remaining⟩ := ok
    have e := (a.row _ _).mp ju
    rw [degree_at a] at deg
    obtain ⟨f,legal,value⟩ := NineFree.choose_bit root good.1.1 (low j mem) (a.adj j) deg (a.adj u) e b (a.f i)
    obtain ⟨d,new,seen,play⟩ := replaceP root good known free legal
    exact next new (seen.add ((play _ e).trans value)) remaining
  | same j u w _ _ l t =>
    rw [PairGame.check,Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨⟨f,_,legal,_,equal⟩,free,e,g⟩ := responseP root good low ok.1.1
    change f (a.f u) = f (a.f w) at equal
    obtain ⟨d,new,seen,play⟩ := replaceP root good known free legal
    cases bit : f (a.f u)
    · exact l new ((seen.add ((play _ g).trans (equal.symm.trans bit))).add ((play _ e).trans bit)) ok.1.2
    exact t new ((seen.add ((play _ g).trans (equal.symm.trans bit))).add ((play _ e).trans bit)) ok.2
  | either j u b w d _ _ l t =>
    rw [PairGame.check,Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨⟨f,g,legal,legal',diff⟩,free,e,h⟩ := responseP root good low ok.1.1
    change f (a.f u) ≠ g (a.f u) ∨ f (a.f w) ≠ g (a.f w) at diff
    have hit (a b c : Bool) (d : a ≠ b) : a = c ∨ b = c := by
      cases a <;> cases b <;> cases c <;> simp_all
    rcases diff with left|right
    · rcases hit _ _ b left with b0|b1
      · obtain ⟨_,new,seen,play⟩ := replaceP root good known free legal
        exact l new (seen.add ((play _ e).trans b0)) ok.1.2
      obtain ⟨_,new,seen,play⟩ := replaceP root good known free legal'
      exact l new (seen.add ((play _ e).trans b1)) ok.1.2
    rcases hit _ _ d right with d0|d1
    · obtain ⟨_,new,seen,play⟩ := replaceP root good known free legal
      exact t new (seen.add ((play _ h).trans d0)) ok.2
    obtain ⟨_,new,seen,play⟩ := replaceP root good known free legal'
    exact t new (seen.add ((play _ h).trans d1)) ok.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem covered : spokeData.all (fun d =>
    d.entry.group.rows.length != 9 ||
    (List.finRange d.entry.group.rows.length).any (fun i => d.blocked.testBit i.val ||
      decide (4 < bits d.entry.group.rows.length (d.entry.group.rows.get i))) ||
    PairGame.rounds.any (fun g => g.rows == d.entry.group.rows)) = true := by decide +kernel

theorem impossible (p : Root Q X v) (d : degree Q v = 9)
    (all : ∀ y, Q.adj v y → degree Q y = 8) : False := by
  obtain ⟨r,listed,⟨a⟩⟩ := PathRank.number p.critical.four
    ⟨p.critical.eight p.root,p.critical.strong p.root⟩
    (fun _ e => p.critical.two p.root.2 e) (by omega) path_census
  obtain ⟨s,hs,rfl⟩ := index_data listed
  have sz := (a.chart (fun _ => False) [] []).size.trans d
  have cov := List.all_eq_true.mp covered s hs
  have len : (s.entry.group.rows.length != 9) = false := by simp [sz]
  simp only [len,Bool.false_or,Bool.or_eq_true,List.any_eq_true,beq_iff_eq] at cov
  rcases cov with ⟨i,_,b⟩|⟨g,hg,eq⟩
  · rw [decide_eq_true_eq] at b
    have near := p.near _ (a.adj i)
    have hi := p.critical.codegree near (Q.symm (a.adj i))
    rw [← degree_at a i] at hi
    have low := all _ (a.adj i)
    have t : bits s.entry.group.rows.length (s.entry.group.rows.get i) = 4 :=
      ((flag hs a (c := fun _ _ => false) (fun _ _ => rfl) i).2 (b.resolve_right (by omega))).1
    exact excluded p a i (all _ (a.adj i)) t fun _ symm => ((flag hs a symm i).2 (b.resolve_right (by omega))).2
  have frame : Frame Q v g.rows := eq.symm ▸ a
  have pass := List.all_eq_true.mp PairGame.rounds_ok g hg
  simp only [PairGame.Round.ok,Bool.and_eq_true,List.contains_iff_mem] at pass
  obtain ⟨c,good,pres⟩ := p.critical.fixed_pair p.root (p.near _ (frame.adj g.i)) (frame.adj g.i)
  exact gameP (a := frame) p (fun j _ => all _ (frame.adj j)) pass.1
    ⟨good.1,pres⟩ (fun _ h => (List.not_mem_nil h).elim) g.game pass.2

end Erdos151.Order67.Master.NineFree
