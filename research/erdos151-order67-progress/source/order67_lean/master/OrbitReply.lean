import order67_lean.master.OrbitLight

/-! Read a response at a light vertex from its own eight-position
chart. The two marked positions refer to the original host vertices. -/
namespace Erdos151.Order67.Master.StarGame
open Reduction Exterior41 PathRank R13.Endpoint
open private degree_at other_end from order67_lean.master.SmallScreenEndpoint
variable {Q : Host} {r : List Nat} {v x y u w : V} {c : Paint}

theorem reply (k : K4Free Q) (m : Minimal Q) (sym : ∀ a b, c a b = c b a)
    (dy : degree Q y = 8) (vy : Q.adj v y) (vx : Q.adj v x) (yx : Q.adj y x)
    (vu : Q.adj v u) (yu : Q.adj y u) (vw : Q.adj v w) (yw : Q.adj y w)
    (xu : x ≠ u) (xw : x ≠ w) (uw : u ≠ w) :
    Response Q v x y u w c (count (fun z => Q.adj y z ∧ Q.adj v z) == 4) := by
  obtain ⟨rows,⟨g,hg,rfl⟩,⟨a⟩⟩ := PathRank.number k
    (R13.root_strong k m (show support Q y from ⟨v,Q.symm vy⟩))
    (fun _ e => m.two_triangles e) (by omega) path_census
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
theorem choose_bit (k : K4Free Q) (m : Minimal Q) (sym : ∀ a b, c a b = c b a)
    (dy : degree Q y = 8) (vy : Q.adj v y)
    (four : count (fun z => Q.adj y z ∧ Q.adj v z) = 4)
    (vu : Q.adj v u) (yu : Q.adj y u) (b : Bool) (x : V) :
    ∃ f, Outside Q v x y c f ∧ f u = b := by
  obtain ⟨f,g,hf,hg,twin⟩ := (other_end k m sym vy dy four).2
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

end Erdos151.Order67.Master.StarGame
