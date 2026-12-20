import order67_lean.master.FloorThree

/-! The degree-three subgraph has at least five vertices and is
two-regular. In the four-vertex case, neighbourhood deletion at one
vertex of the forced four-cycle leaves its opposite with degree one. -/
namespace Erdos151.Order67.Master.Sparse
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey
open scoped Classical
variable {F : Host} {P : Set67} {x y z : V}

theorem low_two (h : Small F P) (hx : lows F P x) :
    2 ≤ into F (lows F P) x := by
  have := local29 h hx.1
  have := local_split h x
  have := hx.2
  omega

theorem contains (A : Set67) (i : V) (a : A i) : 0 < count A := by
  have e : count (fun j => j = i) ≤ count A := count_mono fun j h => h.symm ▸ a
  rw [count_singleton] at e
  exact e

theorem has_path (h : Small F P) :
    ∃ i j k, lows F P i ∧ lows F P j ∧ lows F P k ∧ F.adj i j ∧ F.adj j k ∧ i ≠ k := by
  have u := global_split h
  obtain ⟨j,hj⟩ := member (P := lows F P) (by omega)
  let A := link F (lows F P) j
  have cnt : 2 ≤ count A := low_two h hj
  obtain ⟨i,hi⟩ := member (P := A) (by omega)
  have e := erase_identity hi F
  obtain ⟨k,hk⟩ := member (P := without A i) (by omega)
  exact ⟨i,j,k,hi.1,hj,hk.1.1,F.symm hi.2,hk.1.2,Ne.symm hk.2⟩

theorem low_exact (h : Small F P) (hx : lows F P x) :
    into F (lows F P) x = 2 ∧ mass F (link F P x) P = 10 ∧ into F (highs F P) x = 0 := by
  have lo := low_two h hx
  have dx := hx.2
  have u := local29 h hx.1
  have g := local_split h x
  by_cases five : count (highs F P) = 1
  · have e := high_all h five hx.1 (by omega)
    rw [dx] at e
    have lim : into F (lows F P) x + into F (highs F P) x ≤ into F P x :=
      count_disjoint_le (fun _ b => ⟨b.1.1,b.2⟩) (fun _ b => ⟨b.1.1,b.2⟩)
        (fun i a b => by have := a.1.2; have := b.1.2; omega)
    omega
  have := global_split h
  have := high_small h
  obtain ⟨y,hy⟩ := member (P := link F (lows F P) x)
    (show 0 < into F (lows F P) x by omega)
  have := low_two h hy.1
  have lim : into F (lows F P) x + into F (lows F P) y ≤ count (lows F P) :=
    count_disjoint_le (fun _ b => b.1) (fun _ b => b.1)
      (fun i a b => h.triangleFree x y i ⟨hy.2,b.2,F.symm a.2⟩)
  omega

theorem far_two (h : Small F P) (hx : lows F P x) (f : far F P x z) :
    2 ≤ into F (far F P x) z := by
  have size := split_size hx.1 F
  have eq := far_identity h.triangleFree hx.1
  have := h.order
  have := h.size
  have := hx.2
  have := (low_exact h hx).2.1
  exact minimumTwo (ambient 7) validCore7 (n := 25) (m := 46) (by decide +kernel)
    h.triangleFree (shrink h.bound hx.1) (by omega) (by omega) f

theorem has_five (h : Small F P) : count (highs F P) = 1 := by
  have ma := global_split h
  have sb := high_small h
  apply Classical.byContradiction
  intro no
  obtain ⟨i,j,k,hi,_,hk,ij,jk,ne⟩ := has_path h
  have ik : ¬ F.adj i k := fun e => h.triangleFree i j k ⟨ij,jk,F.symm e⟩
  have f : far F P i k := ⟨hk.1,Ne.symm ne,ik⟩
  have l := far_two h hi f
  have d := far_degree f
  have dk := hk.2
  let A := without (without (lows F P) i) k
  have ea := (erase_identity hi F).1
  have b : without (lows F P) i k := ⟨hk,Ne.symm ne⟩
  have eb : count A + 1 = count (without (lows F P) i) := (erase_identity b F).1
  have ca : count A = 2 := by omega
  have ic := (low_exact h hi).1
  have all (u) (hu : A u) : F.adj i u := by
    apply Classical.byContradiction
    intro miss
    have lt : into F (lows F P) i < count A :=
      count_lt (fun v a => ⟨⟨a.1,fun e => F.loopless i (e ▸ a.2)⟩,fun e => ik (e ▸ a.2)⟩)
        hu (fun e => miss e.2)
    omega
  have lim : into F (lows F P) k ≤ into F (link F P i) k := by
    apply count_mono
    intro u a
    have v : A u :=
      ⟨⟨a.1,fun e => ik (F.symm (e ▸ a.2))⟩,fun e => F.loopless k (e ▸ a.2)⟩
    exact ⟨⟨a.1.1,all u v⟩,a.2⟩
  have := low_two h hk
  omega

end Erdos151.Order67.Master.Sparse
