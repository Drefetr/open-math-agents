import order67_lean.master.PairRounds
import order67_lean.failure65.Endpoint

/-! The ordinary endpoint tests at unprescribed light neighbours
also apply after imposing a prescription away from the entire link. -/
namespace Erdos151.Order67.Master.NineFree
open Reduction Exterior41 PathRank R13.Endpoint StarGame
open private flexible conflict degree_at paintAt paintSpoke one_spoke index_data flag
  from order67_lean.master.SmallScreenEndpoint
open scoped Classical
variable {Q : Host} {X : Set67} {r h : List Nat} {v x y u w : V} {c : Paint}
  {a : Frame Q v r} {i j : Slot r} {m : Marks r}

structure Root (Q : Host) (X : Set67) (v : V) : Prop where
  critical : Failure.Critical Q X
  root : Failure.free Q X v
  near : ∀ i, Q.adj v i → Failure.free Q X i

theorem Root.number (p : Root Q X v) (vy : Q.adj v y) (dy : degree Q y = 8) :
    ∃ rows, Listed rows ∧ Nonempty (Frame Q y rows) :=
  PathRank.number p.critical.four ⟨p.critical.eight (p.near y vy),p.critical.strong (p.near y vy)⟩
    (fun _ e => p.critical.two (p.near y vy).2 e) (by omega) path_census

theorem other_end (p : Root Q X x) (symm : ∀ i j, c i j = c j i)
    (xy : Q.adj x y) (dy : degree Q y = 8)
    (four : count (fun z => Q.adj y z ∧ Q.adj x z) = 4) :
    flexible Q y x c false ∧ flexible Q y x c true := by
  obtain ⟨r,listed,⟨a⟩⟩ := p.number xy dy
  obtain ⟨d,hd,rfl⟩ := index_data listed
  obtain ⟨i,rfl⟩ := a.onto _ (Q.symm xy)
  have sz := (a.chart (fun _ => False) [] []).size.trans dy
  exact (flag hd a symm i).1 sz (by
    simpa only [joint,and_true] using
      ((a.chart (fun _ => False) [] []).codegree i).trans
        (show joint Q y (a.f i) (fun _ => True) = 4 by simpa [joint] using four))

theorem excluded (p : Root Q X x) (a : Frame Q x r)
    (i : Slot r) (di : degree Q (a.f i) = 8)
    (size : bits r.length (r.get i) = 4)
    (prop : ∀ c : Paint, (∀ u v, c u v = c v u) →
      flexible Q x (a.f i) c false ∨ flexible Q x (a.f i) c true) : False := by
  obtain ⟨c,fixed,hits⟩ := p.critical.endpoint p.root (p.near _ (a.adj i)) (a.adj i)
  have trial := prop c fixed.1.1
  rw [degree_at] at size
  obtain ⟨mix,tw⟩ := other_end p fixed.1.1 (a.adj i) di size
  have both : ∀ f g, Star Q (pair x (a.f i)) c x f → Star Q (pair (a.f i) x) c (a.f i) g →
      ∀ b : Bool, ∃ z, Q.adj x z ∧ Q.adj (a.f i) z ∧ f z = b ∧ g z = b := by
    intro f g hf hg
    have swap : pair (a.f i) x = pair x (a.f i) := by funext z; simp [pair,or_comm]
    rw [swap] at hg
    exact hits f g ⟨f,hf,fun _ _ _ _ _ _ _ => rfl⟩ ⟨g,hg,fun _ _ _ _ _ _ _ => rfl⟩
  rcases trial with low | high
  · exact conflict low tw both
  apply conflict mix high
  intro f g hf hg b
  obtain ⟨z,xz,iz,gz,fz⟩ := both g f hg hf b
  exact ⟨z,iz,xz,fz,gz⟩

theorem reply (p : Root Q X v) (sym : ∀ a b, c a b = c b a)
    (dy : degree Q y = 8) (vy : Q.adj v y) (vx : Q.adj v x) (yx : Q.adj y x)
    (vu : Q.adj v u) (yu : Q.adj y u) (vw : Q.adj v w) (yw : Q.adj y w)
    (xu : x ≠ u) (xw : x ≠ w) (uw : u ≠ w) :
    Response Q v x y u w c (count (fun z => Q.adj y z ∧ Q.adj v z) == 4) := by
  obtain ⟨rows,⟨g,hg,rfl⟩,⟨a⟩⟩ := p.number vy dy
  have sz := (a.chart (fun _ => False) [] []).size.trans dy
  have cov := List.all_eq_true.mp batches_cover g hg
  have mem : g.rows ∈ batches.map Batch.rows := by simpa [sz] using cov
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp mem
  revert a
  rw [← eq]
  intro a
  obtain ⟨i,rfl⟩ := a.onto _ (Q.symm vy)
  obtain ⟨j,rfl⟩ := a.onto _ yx
  obtain ⟨p,rfl⟩ := a.onto _ yu
  obtain ⟨q,rfl⟩ := a.onto _ yw
  have jp : j ≠ p := fun e => xu (congrArg a.f e)
  have jq : j ≠ q := fun e => xw (congrArg a.f e)
  have pq : p ≠ q := fun e => uw (congrArg a.f e)
  have checked := List.all_eq_true.mp batches_ok b hb
  rw [Batch.ok,Bool.and_eq_true] at checked
  let N := (List.finRange b.rows.length).filter fun j => (b.rows.get i).testBit j.val
  have yes {z} (e : Q.adj (a.f i) (a.f z)) : z ∈ N :=
    List.mem_filter.mpr ⟨List.mem_finRange _,(a.row _ _).mpr e⟩
  have found := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp checked.2 i (List.mem_finRange _)) j (yes vx)) p (yes vu)) q (yes vw)
  simp only [beq_iff_eq,Bool.or_eq_true,jp,jq,pq,false_or,List.any_eq_true,
    Bool.and_eq_true] at found
  obtain ⟨t,ht,⟨⟨⟨e,f⟩,l⟩,o⟩,z⟩ := found
  have pass := List.all_eq_true.mp checked.1 t ht
  unfold Entry.ok at pass
  have degree : bits b.rows.length (b.rows.get i) =
      count (fun s => Q.adj y s ∧ Q.adj (a.f i) s) := by
    simpa only [joint,and_true] using! (a.chart (fun _ => False) [] []).codegree i
  rw [e,f,l,o,z,degree] at pass
  exact respond sym (fun _ h => (List.not_mem_nil h).elim) t.plan pass

/-- A light vertex with four common neighbours offers either value
on any specified common spoke, even before removing the second vertex. -/
theorem choose_bit (p : Root Q X v) (sym : ∀ a b, c a b = c b a)
    (dy : degree Q y = 8) (vy : Q.adj v y)
    (four : count (fun z => Q.adj y z ∧ Q.adj v z) = 4)
    (vu : Q.adj v u) (yu : Q.adj y u) (b : Bool) (x : V) :
    ∃ f, Outside Q v x y c f ∧ f u = b := by
  obtain ⟨f,g,hf,hg,twin⟩ := (other_end p sym vy dy four).2
  have restrict {a : Word} (ha : Star Q (pair y v) c y a) : Outside Q v x y c a :=
    fun i j hi hj yi yj ij => ha i j (fun h => h.elim (ne yi).symm (fun e => hi (.inl e)))
      (fun h => h.elim (ne yj).symm (fun e => hj (.inl e))) yi yj ij
  by_cases e : f u = b
  · exact ⟨f,restrict hf,e⟩
  refine ⟨g,restrict hg,?_⟩
  have := twin u yu vu
  generalize f u = a at this e
  generalize g u = z at this ⊢
  cases a <;> cases z <;> cases b <;> simp_all


end Erdos151.Order67.Master.NineFree
