import order67_lean.lowerdensity.FeedDefs
import order67_lean.lowerdensity.Ring

/-! A feeder with a long enough path uses four positions outside the
chosen cycle. Two different first hits would require disjoint sets. -/
namespace Erdos151.Order67.LowerDensity
open Reduction Exterior41
open scoped Classical

variable {Q : Host} {a : Arrows Q} {x y z t k : V} {S : Set67}

theorem Feeds.pos (h : Feeds a x S y z) : Q.adj x z ∧ ¬ S z := by
  cases h with
  | last e n _ => exact ⟨e,n⟩
  | more e n _ => exact ⟨e,n⟩

theorem Feeds.tail (h : Feeds a x S y z) (ne : a.f x z ≠ y) : Feeds a x S y (a.f x z) := by
  cases h with
  | last _ _ e => exact (ne e).elim
  | more _ _ h => exact h

theorem Feeds.unique (h : Feeds a x S y z) (hy : S y) (ht : S t)
    (other : Feeds a x S t z) : y = t := by
  induction h with
  | last _ _ eq =>
    cases other with
    | last _ _ eq' => exact eq.symm.trans eq'
    | more _ _ m => exact (m.pos.2 (eq.symm ▸ hy)).elim
  | more _ _ m ih =>
    cases other with
    | last _ _ eq => exact (m.pos.2 (eq.symm ▸ ht)).elim
    | more _ _ n => exact ih n

theorem paid_le (r : Ring a x S) (d : degree Q x ≤ 9) :
    count (Paid a x S) ≤ degree Q x - 8 := by
  let D : Set67 := fun u => Q.adj x u ∧ ¬ S u
  have cap : count D + count S ≤ degree Q x :=
    count_disjoint_le (fun _ h => h.1) r.sub (fun _ h => h.2)
  have size := r.size
  by_cases ex : ∃ y, Paid a x S y
  · obtain ⟨y,hy,lo⟩ := ex
    have single : count (Feeds a x S y) ≤ count D := count_mono (fun _ h => h.pos)
    have uniq (t : V) (h : Paid a x S t) : t = y := by
      apply Classical.byContradiction
      intro ne
      have both : count (Feeds a x S t) + count (Feeds a x S y) ≤ count D :=
        count_disjoint_le (fun _ e => e.pos) (fun _ e => e.pos)
          (fun _ e e' => ne (e.unique h.1 hy e'))
      have := h.2
      omega
    have bound := count_mono uniq
    rw [count_singleton] at bound
    omega
  · rw [count_empty (fun y h => ex ⟨y,h⟩)]
    exact Nat.zero_le _

theorem pay (r : Ring a x S) (four : K4Free Q) (hy : S y) (e : Q.adj x k)
    (yk : Q.adj y k) (f : Feeds a x S y k) (ne : a.f x k ≠ y)
    (ne3 : a.f x (a.f x (a.f x k)) ≠ y) : Paid a x S y := by
  let u := a.f x k
  let v := a.f x u
  let w := a.f x v
  have eu : Q.adj x u := a.step _ _ e
  have ev : Q.adj x v := a.step _ _ eu
  have ne2 : v ≠ y := by
    intro eq
    have uv : Q.adj u v := a.turn eu
    exact four x y k u (r.sub y hy) e eu ⟨yk,a.turn e,eq ▸ uv⟩
  have fu : Feeds a x S y u := f.tail ne
  have fv : Feeds a x S y v := fu.tail ne2
  have fw : Feeds a x S y w := fv.tail ne3
  have diff {i j : V} (ij : Q.adj i j) : i ≠ j := fun h => Q.loopless j (h ▸ ij)
  have ku : k ≠ u := diff (a.turn e)
  have uv : u ≠ v := diff (a.turn eu)
  have vw : v ≠ w := diff (a.turn ev)
  have kv : k ≠ v := Ne.symm (a.next_ne e)
  have uw : u ≠ w := Ne.symm (a.next_ne eu)
  have kw : k ≠ w := Ne.symm (a.three_ne four e)
  have nd : [k,u,v,w].Nodup := by simp [ku,uv,vw,kv,uw,kw]
  have sub : [k,u,v,w] ⊆ (List.finRange 67).filter fun i => decide (Feeds a x S y i) := by
    intro i h
    simp at h
    rcases h with rfl|rfl|rfl|rfl <;> simp [f,fu,fv,fw]
  exact ⟨hy,nd.length_le_of_subset sub⟩

end Erdos151.Order67.LowerDensity
