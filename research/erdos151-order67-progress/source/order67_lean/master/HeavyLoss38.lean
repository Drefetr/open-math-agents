import order67_lean.master.LargeStar38

/-! When there are at most four heavy neighbours and at most one
has a single extra unit above nine, starting at a heavy neighbour
cannot delete the centre. Otherwise the remaining heavy neighbours
would include two adjacent nines in a triangle-free link on three. -/
namespace Erdos151.Order67.Master.LargeStar
open Reduction Exterior41 PathRank
open Price20 (heavy)
open scoped Classical
open private WitnessCore.three from order67_lean.witness.SmallLink
variable {Q : Host} {x v : V}

theorem heavy_line (k : K4Free Q) (m : Minimal Q)
    (small : excess Q x ≤ (count (heavy Q x):Int) + 1) :
    (∀ i, heavy Q x i → degree Q i ≤ 10) ∧
    (∀ i j, heavy Q x i → heavy Q x j → i ≠ j → degree Q i ≤ 9 ∨ degree Q j ≤ 9) := by
  have line (i j) (hi : heavy Q x i) (hj : heavy Q x j) :
      (count (heavy Q x):Int) + (count (fun y => y = i):Int) * ((degree Q i:Int)-9) +
        (count (fun y => y = j):Int) * (if i = j then 0 else (degree Q j:Int)-9) ≤ excess Q x := by
    rw [← indicator,← total_keep,← total_keep,← total_add,← total_add]
    unfold excess neighbours
    apply total_le
    intro y
    by_cases yi : y = i
    · subst y
      rw [incident_weight hi.1]
      simp only [keep,if_pos hi,if_pos hi.1,if_true]
      by_cases ij : i = j <;> simp [ij] <;> omega
    by_cases yj : y = j
    · subst y
      simp [keep,hj,hj.1,yi,Ne.symm yi,incident_weight hj.1]
      omega
    by_cases xy : Q.adj x y
    · have := WitnessCore.minimum_degree k m (show support Q y from ⟨_,Q.symm xy⟩)
      simp [keep,heavy,xy,yi,yj,incident_weight xy]
      split <;> omega
    simp [keep,heavy,xy,yi,yj]
  constructor
  · intro i hi
    have l := line i i hi hi
    rw [count_singleton,if_pos rfl] at l
    omega
  intro i j hi hj ne
  have l := line i j hi hj
  rw [count_singleton,count_singleton,if_neg ne] at l
  omega

theorem no_three (k : K4Free Q) (m : Minimal Q) (hv : heavy Q x v)
    (few : count (heavy Q x) ≤ 4)
    (small : excess Q x ≤ (count (heavy Q x):Int) + 1)
    (S : Set67) (sub : ∀ y, S y → Q.adj x y ∧ y ≠ v ∧ 9 ≤ degree Q y)
    (need : ∀ y, S y → 9 + into Q (fun z => Q.adj x z ∧ ¬ S z) y ≤ degree Q y)
    (i : V) (si : S i) : False := by
  have heavyS (y) (sy : S y) : heavy Q x y := ⟨(sub _ sy).1,by have := (sub _ sy).2.2; omega⟩
  have bound : count S < count (heavy Q x) :=
    count_lt heavyS hv (fun sv => (sub _ sv).2.1 rfl)
  obtain ⟨top,one⟩ := heavy_line k m small
  have closes (y) (sy : S y) (dy : degree Q y ≤ 9) (u) (xu : Q.adj x u)
      (yu : Q.adj y u) : S u := by
    by_contra miss
    have lo : count (fun z => z = u) ≤ into Q (fun z => Q.adj x z ∧ ¬ S z) y :=
      count_mono (fun _ h => h.symm ▸ And.intro ⟨xu,miss⟩ yu)
    rw [count_singleton] at lo
    have := need y sy
    omega
  obtain ⟨y,sy,dy⟩ : ∃ y, S y ∧ degree Q y ≤ 9 := by
    by_contra bad
    have unique (j) (sj : S j) : j = i := by
      by_contra ne
      rcases one j i (heavyS _ sj) (heavyS _ si) ne with d|d
      · exact bad ⟨j,sj,d⟩
      exact bad ⟨i,si,d⟩
    have all : into Q (Q.adj x) i ≤ into Q (fun z => Q.adj x z ∧ ¬ S z) i :=
      count_mono fun z h => ⟨⟨h.1,fun t => Q.loopless i (unique z t ▸ h.2)⟩,h.2⟩
    have := common_lower m (sub _ si).1
    have := top i (heavyS _ si)
    have := need i si
    omega
  have xy := (sub _ sy).1
  obtain ⟨z,t,ne,xz,yz,xt,yt⟩ := m.two_triangles xy
  have sz := closes _ sy dy z xz yz
  have st := closes _ sy dy t xt yt
  have high (u w) (su : S u) (sw : S w) (yu : Q.adj y u) (yw : Q.adj y w)
      (uw : u ≠ w) (du : degree Q u ≤ 9) : False := by
    obtain ⟨q,xq,uq,qy⟩ := extra m (sub _ su).1 y
    have sq := closes _ su du q xq uq
    have three := WitnessCore.three sy su sw (distinct yu) (distinct yw) uw
    rcases (three.2 (by omega) q sq).resolve_left qy with qu|qw
    · exact distinct uq qu.symm
    subst q
    exact k x y u w xy (sub _ su).1 (sub _ sw).1 ⟨yu,uq,Q.symm yw⟩
  rcases one z t (heavyS _ sz) (heavyS _ st) ne with d|d
  · exact high z t sz st yz yt ne d
  exact high t z st sz yt yz ne.symm d

end Erdos151.Order67.Master.LargeStar
