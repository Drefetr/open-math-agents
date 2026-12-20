import order67_lean.master.FloorSeeds

/-! The attained floor at order 34 forces the exterior of a tight
three at order 39 to be six-regular. Every neighbour of the three
would then have too much incident degree. -/
namespace Erdos151.Order67.Master.Sparse
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey
open scoped Classical
variable {F : Host} {P : Set67} {x y : V}

abbrev Ten117 (F : Host) (P : Set67) :=
  Candidate F P 10 39 117 110 overlapRow pairRow

private theorem three_far (h : Ten117 F P) (px : P x) (dx : into F P x = 3)
    (exactSum : mass F (link F P x) P = 12) (fy : far F P x y) :
    into F (far F P x) y = 6 := by
  let R := far F P x
  have size : count R = 35 := by
    have := split_size px F
    have := h.order
    unfold R
    omega
  have sum : mass F R R = 210 := by
    have := far_identity h.triangleFree px
    rw [h.size] at this
    unfold R
    omega
  have nn (i : V) : 0 ≤ keep (R i) 6 - keep (R i) (into F R i : Int) := by
    by_cases q : R i
    · have m := h.remaining _ px _ q
      rw [dx,exactSum] at m
      change 12 + (into F R i : Int) + 99 ≤ 117 at m
      simp only [keep,if_pos q]
      omega
    simp [keep,q]
  have z := pointwise_zero nn (by
    rw [total_sub,total_keep,size]
    change (35 : Int)*6 - mass F R R = 0
    rw [sum]; decide) y
  change R y at fy
  simp only [keep,if_pos fy] at z
  change into F R y = 6
  omega

private theorem three_sum (h : Ten117 F P) (px : P x) (dx : into F P x = 3) :
    mass F (link F P x) P ≤ 11 := by
  have sm := h.localBound x px
  rw [dx] at sm
  change mass F (link F P x) P + 105 ≤ 117 at sm
  apply Int.le_of_not_gt
  intro bad
  have tight : mass F (link F P x) P = 12 := by omega
  have all (i : V) (q : link F P x i) : 5 ≤ into F P i := by
    have big : (count (link F P i) : Int)*7 ≤ mass F (link F P i) P +
        (count (fun j => j = x) : Int)*4 := by
      rw [←total_keep,←total_keep]
      unfold mass
      rw [←total_add]
      apply Exterior41.total_le
      intro j
      by_cases eq : j = x
      · subst j
        have ix : link F P i x := ⟨px,F.symm q.2⟩
        simp [keep,ix,dx]
      by_cases jn : link F P i j
      · have fj : far F P x j := ⟨jn.1,eq,
          fun a => h.triangleFree _ _ _ ⟨q.2,jn.2,F.symm a⟩⟩
        have high := three_far h px dx tight fj
        have pos : 0 < into F (link F P x) j := contains _ i ⟨q,F.symm jn.2⟩
        have := far_degree fj
        simp only [keep,if_pos jn,if_neg eq]
        omega
      simp [keep,jn,eq]
    rw [count_singleton] at big
    change (into F P i : Int)*7 ≤ _ at big
    have := h.localBound i q.1
    have l : 3 ≤ into F P i := h.lower i q.1
    by_cases u : into F P i = 3
    · rw [u] at this
      change mass F (link F P i) P + 105 ≤ 117 at this
      omega
    by_cases u : into F P i = 4
    · rw [u] at this
      change mass F (link F P i) P + 99 ≤ 117 at this
      omega
    omega
  have lim : (count (link F P x) : Int)*5 ≤ mass F (link F P x) P := by
    rw [←total_keep]
    apply Exterior41.total_le
    intro i
    by_cases q : link F P x i
    · have := all i q
      simp only [keep,if_pos q]
      omega
    simp [keep,q]
  rw [show count (link F P x) = 3 from dx] at lim
  omega

private theorem excess117 (h : Ten117 F P) (i : V) :
    0 ≤ fee F P 6 (-38) i ∧
    (P i → 36 ≤ fee F P 6 (-38) i + 6*(into F P i : Int)) := by
  by_cases p : P i
  · have l : 3 ≤ into F P i := h.lower i p
    have u := h.degrees i p
    have s := h.localBound i p
    have t := three_sum h p
    have scan : (List.range 8).all (fun d =>
      let q := (d : Int)*d - 6*d + 38 + val overlapRow (39-1-d) - 117
      decide (4 ≤ d → 0 ≤ q ∧ 36 ≤ q+6*d)) = true := by decide +kernel
    have z := of_decide_eq_true (List.all_eq_true.mp scan (into F P i)
      (List.mem_range.mpr (by omega)))
    simp only [fee,keep,if_pos p]
    by_cases e : into F P i = 3
    · have := t e
      rw [e]
      omega
    have := z (by omega)
    constructor <;> omega
  simp [fee,keep,p]

private theorem paired117 (h : Ten117 F P) (px : P x) (dx : into F P x = 3) :
    42 ≤ total (fun i => keep (link F P x i) (fee F P 6 (-38) i)) := by
  have e : (count (link F P x) : Int)*36 ≤
      total (fun i => keep (link F P x i) (fee F P 6 (-38) i)) + 6*mass F (link F P x) P := by
    rw [←total_keep]
    unfold mass
    rw [←total_mul,←total_add]
    apply total_le
    intro i
    by_cases q : link F P x i
    · simp only [keep,if_pos q]
      exact (excess117 h i).2 q.1
    simp [keep,q]
  rw [show count (link F P x) = 3 from dx] at e
  have := three_sum h px dx
  omega

/-- At 117 edges all degrees are at least four. -/
theorem four117 (h : Ten117 F P) (i : V) (p : P i) : 4 ≤ into F P i := by
  have lo : ∀ i, P i → 3 ≤ into F P i := h.lower
  have l := lo i p
  apply Nat.le_of_not_gt
  intro small
  have e : into F P i = 3 := by omega
  have low : ∃ j, P j ∧ F.adj i j ∧ into F P j = 3 := by
    apply Classical.byContradiction
    intro no
    have s : (count (link F P i) : Int)*4 ≤ mass F (link F P i) P := by
      rw [←total_keep]
      apply total_le
      intro j
      by_cases q : link F P i j
      · have := lo j q.1
        have ne : into F P j ≠ 3 := fun t => no ⟨j,q.1,q.2,t⟩
        simp only [keep,if_pos q]
        omega
      simp [keep,q]
    rw [show count (link F P i) = 3 from e] at s
    have := three_sum h p e
    omega
  obtain ⟨j,pj,ij,ej⟩ := low
  have z : total (fun u => keep (link F P i u) (fee F P 6 (-38) u)) +
      total (fun u => keep (link F P j u) (fee F P 6 (-38) u)) ≤ total (fee F P 6 (-38)) := by
    rw [←total_add]
    apply total_le
    intro u
    by_cases g : link F P i u
    · have v' : ¬ link F P j u := fun f => h.triangleFree _ _ _ ⟨ij,f.2,F.symm g.2⟩
      simp [keep,g,v']
    by_cases g' : link F P j u
    · simp [keep,g,g']
    simpa [keep,g,g'] using (excess117 h u).1
  rw [budget h.toFloorWindow] at z
  have := paired117 h p e
  have := paired117 h pj ej
  omega

private theorem four_mass (h : Ten117 F P) (px : P x) (dx : into F P x = 4) :
    16 ≤ mass F (link F P x) P ∧ mass F (link F P x) P ≤ 18 := by
  have le := h.localBound x px
  rw [dx] at le
  change mass F (link F P x) P + 99 ≤ 117 at le
  have bound : (count (link F P x) : Int)*4 ≤ mass F (link F P x) P := by
    rw [←total_keep]
    apply total_le
    intro i
    by_cases q : link F P x i
    · have := four117 h _ q.1
      simp only [keep,if_pos q]
      omega
    simp [keep,q]
  rw [show count (link F P x) = 4 from dx] at bound
  omega

private theorem four_path (h : Ten117 F P) (px : P x) (dx : into F P x = 4) :
    ∃ y z, link F P x y ∧ link F P x z ∧ y ≠ z ∧ into F P y = 4 ∧ into F P z = 4 := by
  obtain ⟨y,py,xy,dy⟩ := adjacent_low h.toFloorWindow (four117 h) (by decide +kernel) px dx
  apply Classical.byContradiction
  intro no
  have low : (count (link F P x) : Int)*5 ≤
      mass F (link F P x) P + (count (fun i => i = y) : Int) := by
    rw [←total_keep,←indicator]
    unfold mass
    rw [←total_add]
    apply total_le
    intro i
    by_cases g : link F P x i
    · by_cases e : i = y
      · subst i; simp [keep,g,dy]
      have ne : into F P i ≠ 4 := fun d => no ⟨y,i,⟨py,xy⟩,g,Ne.symm e,dy,d⟩
      have := four117 h i g.1
      simp only [keep,if_pos g,if_neg e]
      omega
    simp only [keep,if_neg g]
    split <;> omega
  rw [show count (link F P x) = 4 from dx,count_singleton] at low
  have := four_mass h px dx
  omega

private theorem four_bill (h : Ten117 F P) (dx : into F P x = 4) :
    144 ≤ total (fun i => keep (link F P x i) (fee F P 6 (-38) i)) +
      6 * mass F (link F P x) P := by
  have bound : (count (link F P x) : Int)*36 ≤
      total (fun i => keep (link F P x i) (fee F P 6 (-38) i)) +
      6 * mass F (link F P x) P := by
    rw [←total_keep]
    unfold mass
    rw [←total_mul,←total_add]
    apply total_le
    intro i
    by_cases q : link F P x i
    · simp only [keep,if_pos q]
      exact (excess117 h i).2 q.1
    simp [keep,q]
  rw [show count (link F P x) = 4 from dx] at bound
  omega

private theorem two_far {z : V} (h : Ten117 F P) (py : P y) (dy : into F P y = 4)
    (big : 17 ≤ mass F (link F P y) P) (f : far F P y z) (dz : into F P z = 4) :
    2 ≤ into F (far F P y) z := by
  let R := far F P y
  have step := h.common _ py _ f
  rw [dy] at step
  have small : ∀ u, link F R z u → 3 ≤ into F R u ∨ 2 ≤ into F R z := by
    intro u gu
    have both : into F (link F P y) z + into F (link F P y) u ≤ count (link F P y) := by
      apply count_disjoint_le (fun _ g => g.1) (fun _ g => g.1)
      exact fun i a b => h.triangleFree _ _ _ ⟨gu.2,b.2,F.symm a.2⟩
    rw [show count (link F P y) = 4 from dy] at both
    have := far_degree f
    have := far_degree gu.1
    have := four117 h u gu.1.1
    unfold R
    omega
  apply Nat.le_of_not_gt
  intro no
  have sum : (count (link F R z) : Int)*3 ≤ mass F (link F R z) R := by
    rw [←total_keep]
    apply total_le
    intro u
    by_cases q : link F R z u
    · have := (small u q).resolve_right (Nat.not_le.mpr no)
      simp only [keep,if_pos q]
      omega
    simp [keep,q]
  change (into F (far F P y) z : Int)*3 ≤ mass F (link F (far F P y) z) (far F P y) at sum
  have l : into F (far F P y) z = 0 ∨ into F (far F P y) z = 1 := by omega
  rcases l with l|l <;> rw [l] at step sum
  · change _ + _ + 108 ≤ (117 : Int) at step
    omega
  change _ + _ + 98 ≤ (117 : Int) at step
  omega

/-- A path of three fours forces a second neighbourhood in the
far graph. The two disjoint link charges leave only six units,
but the far neighbours need at least twelve. -/
theorem five117 (h : Ten117 F P) (x : V) (px : P x) : 5 ≤ into F P x := by
  apply Nat.le_of_not_gt
  intro small
  have dx : into F P x = 4 := by have := four117 h x px; omega
  obtain ⟨y,z,ly,lz,ne,dy,dz⟩ := four_path h px dx
  have f : far F P y z := ⟨lz.1,Ne.symm ne,
    fun yz => h.triangleFree _ _ _ ⟨ly.2,yz,F.symm lz.2⟩⟩
  let A := link F (far F P y) z
  let cost := fee F P 6 (-38)
  let price := fun S : Set67 => total (fun i => keep (S i) (cost i))
  have pay : price (link F P x) + price (link F P y) + price A ≤ total cost := by
    unfold price
    rw [←total_add,←total_add]
    apply total_le
    intro i
    by_cases a : A i
    · have nx : ¬ link F P x i :=
        fun g => h.triangleFree _ _ _ ⟨lz.2,a.2,F.symm g.2⟩
      have ny : ¬ link F P y i := fun g => a.1.2.2 g.2
      simp [keep,nx,ny,a]
    by_cases lx : link F P x i
    · have ny : ¬ link F P y i :=
        fun g => h.triangleFree _ _ _ ⟨ly.2,g.2,F.symm lx.2⟩
      simp [keep,lx,ny,a]
    by_cases gy : link F P y i
    · simp [keep,lx,gy,a]
    simpa [keep,lx,gy,a,cost] using (excess117 h i).1
  have paid : total cost = 78 := by rw [show cost = fee F P 6 (-38) by rfl,budget h.toFloorWindow]; decide
  have xsum := (four_mass h px dx).2
  have ysum := (four_mass h ly.1 dy).2
  have zsum := (four_mass h lz.1 dz).2
  have ax : 144 ≤ price (link F P x) + 6 * mass F (link F P x) P := four_bill h dx
  have ay : 144 ≤ price (link F P y) + 6 * mass F (link F P y) P := four_bill h dy
  have nn : 0 ≤ price A := by
    apply total_nonneg
    intro i
    by_cases a : A i
    · rw [keep,if_pos a]
      exact (excess117 h i).1
    simp [keep,a]
  have ct : 2 ≤ count A := two_far h ly.1 dy (by omega) f dz
  have last : (count (link F P z) : Int)*24 + (count A : Int)*12 ≤
      price A + 6 * mass F (link F P z) P := by
    unfold mass price
    rw [←total_keep,←total_keep,←total_add,←total_mul,←total_add]
    apply total_le
    intro i
    by_cases a : A i
    · have q : link F P z i := ⟨a.1.1,a.2⟩
      simp only [keep,if_pos q,if_pos a]
      exact (excess117 h i).2 q.1
    by_cases q : link F P z i
    · have := four117 h i q.1
      simp only [keep,if_pos q,if_neg a]
      omega
    simp [keep,a,q]
  rw [show count (link F P z) = 4 from dz] at last
  omega


def classAt (F : Host) (P : Set67) (d : Nat) : Set67 :=
  fun i => P i ∧ into F P i = d

theorem shape117 (h : Ten117 F P) :
    count (classAt F P 5) = count (classAt F P 7) ∧ count (classAt F P 5) ≤ 13 := by
  have eq : (count P:Int)*6 + (count (classAt F P 7):Int) =
      mass F P P + (count (classAt F P 5):Int) := by
    rw [←total_keep,←indicator,←indicator]
    unfold mass
    rw [←total_add,←total_add]
    apply total_congr
    intro i
    by_cases p : P i
    · have := five117 h i p
      have := h.degrees i p
      simp only [keep,classAt,p,true_and,if_true]
      split <;> split <;> omega
    simp [keep,classAt,p]
  have lim : (count (classAt F P 5):Int)*6 ≤ total (fee F P 6 (-38)) := by
    rw [←total_keep]
    apply total_le
    intro i
    by_cases q : classAt F P 5 i
    · have := (excess117 h i).2 q.1
      rw [q.2] at this
      rw [keep,if_pos q]
      omega
    rw [keep,if_neg q]
    exact (excess117 h i).1
  rw [h.size,h.order] at eq
  rw [budget h.toFloorWindow] at lim
  constructor <;> omega

theorem least_fives117 (h : Ten117 F P) :
    count (classAt F P 5) = 0 ∨ 6 ≤ count (classAt F P 5) := by
  let A := classAt F P 5
  have many (x : V) (p : A x) : 3 ≤ into F A x := by
    have lim : (count (link F P x) : Int)*6 ≤
        mass F (link F P x) P + (count (link F A x):Int) := by
      rw [←total_keep,←indicator]
      unfold mass
      rw [←total_add]
      apply total_le
      intro i
      by_cases q : link F P x i
      · have := five117 h i q.1
        simp only [keep,link,A,classAt,q.1,q.2,true_and,and_true]
        split <;> omega
      simp only [keep,if_neg q]
      split <;> omega
    have sm := h.localBound _ p.1
    rw [p.2] at sm
    change mass F (link F P x) P + 90 ≤ 117 at sm
    rw [show count (link F P x) = 5 from p.2] at lim
    change 3 ≤ count (link F A x)
    omega
  change count A = 0 ∨ 6 ≤ count A
  by_cases z : count A = 0
  · exact Or.inl z
  obtain ⟨x,px⟩ := member (P := A) (by omega)
  have first := many x px
  obtain ⟨y,ly⟩ := member (P := link F A x)
    (show 0 < into F A x from by omega)
  have second := many y ly.1
  have dis : into F A x + into F A y ≤ count A := by
    apply count_disjoint_le (fun _ a => a.1) (fun _ a => a.1)
    intro i a b
    exact h.triangleFree _ _ _ ⟨ly.2,b.2,F.symm a.2⟩
  omega

end Erdos151.Order67.Master.Sparse
