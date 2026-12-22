import order67_lean.master.ContactFloor
import order67_lean.lowerprices.Selection

/-! Count active roots against inactive outsiders. For a saturated
neighbourhood a lone bare contact can be charged twice. The second
charge is unique at its anchor, since two such outsiders would be
adjacent and could not both be bare to it. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices
open scoped Classical
local notation "sumV" => Exterior41.total
namespace Across
variable {G : Host} {v x y : V}

private def bump (G : Host) (v x y : V) := repair G v x y ∧ Bare G x y

private def hits (G : Host) (v x y : V) := G.adj v y ∧ Bare G x y

private def shared (G : Host) (v x y : V) :=
  (marked G).adj v y ∧ (marked G).adj x y

private theorem local_two (k : K4Free G) (cap : Cap G) (d : degree G v = 13)
    (e : ¬ G.adj v x) (ne : x ≠ v) :
    2 ≤ count (hits G v x) + count (shared G v x) + count (bump G v x) := by
  by_cases tri : ∃ y z, G.adj v y ∧ G.adj v z ∧ Tri G x y z
  · obtain ⟨y,z,vy,vz,xy,yz,zx⟩ := tri
    have gy : shared G v x y :=
      ⟨⟨vy,z,G.symm vz,G.symm yz⟩,⟨xy,z,zx,G.symm yz⟩⟩
    have gz : shared G v x z :=
      ⟨⟨vz,y,G.symm vy,yz⟩,⟨G.symm zx,y,G.symm xy,yz⟩⟩
    have := two_vertices gy gz (fun h => G.loopless _ (h ▸ yz))
    omega
  have pos : ∃ y, hits G v x y := by
    apply Classical.byContradiction
    intro none
    have f : fits G (G.adj v) x :=
      ⟨fun y vy b => none ⟨y,vy,b⟩,fun i a j b t => tri ⟨i,j,a,b,t⟩⟩
    have h := Nat.lt_of_lt_of_le (add_one e) (cap _ (safe_fit (safe_neighbourhood k v) f))
    change degree G v < 13 at h
    omega
  obtain ⟨y,hy⟩ := pos
  by_cases big : 2 ≤ count (hits G v x)
  · omega
  have only (z) (hz : G.adj v z ∧ z ≠ y) : ¬ Bare G x z := fun b =>
    big (two_vertices (S := hits G v x) ⟨hz.1,b⟩ hy hz.2)
  have by' : bump G v x y :=
    ⟨⟨⟨ne,e⟩,hy.1,hy.2.1,only,fun i a j b t => tri ⟨i,j,a.1,b.1,t⟩⟩,hy.2⟩
  have l : count (fun z => z = y) ≤ count (hits G v x) :=
    count_mono fun _ eq => eq.symm ▸ hy
  have r : count (fun z => z = y) ≤ count (bump G v x) :=
    count_mono fun _ eq => eq.symm ▸ by'
  rw [count_singleton] at l r
  omega

private theorem unique (k : K4Free G) (cap : Cap G) (d : degree G v = 13)
    (I : Set67) (y : V) :
    count (fun x => I x ∧ bump G v x y) ≤
      if G.adj v y ∧ 0 < into (Selection.bareNet G) I y then 1 else 0 := by
  by_cases h : ∃ x, I x ∧ bump G v x y
  · obtain ⟨x,ix,b⟩ := h
    have pos : count (fun z => z = x) ≤ into (Selection.bareNet G) I y :=
      count_mono fun _ eq => eq.symm ▸ And.intro ix ((Selection.bareNet G).symm b.2)
    rw [count_singleton] at pos
    rw [if_pos ⟨b.1.2.1,pos⟩,← count_singleton x]
    apply count_mono
    intro z hz
    exact Classical.byContradiction fun ne =>
      b.2.2 ⟨z,pair_adj k cap d hz.2.1 b.1 ne,hz.2.2.1⟩
  rw [count_empty (fun z hz => h ⟨z,hz⟩)]
  exact Nat.zero_le _

private noncomputable def via (G : Host) (I : Set67) (v y : V) : Int :=
  keep (G.adj v y)
    ((into (Selection.bareNet G) I y : Int) + (if 0 < into (Selection.bareNet G) I y then 1 else 0)) +
  keep ((marked G).adj v y) (Selection.j G y : Int)

private theorem via_pos (G : Host) (I : Set67) (v : V) : 0 ≤ sumV (via G I v) := by
  rw [← total_zero]
  apply Exterior41.total_le
  intro y
  unfold via keep
  repeat' split
  all_goals omega

private theorem column (k : K4Free G) (cap : Cap G) (d : degree G v = 13)
    (y : V) :
    sumV (fun x => keep (Selection.inactive G x ∧ hits G v x y) 1 +
      keep (Selection.inactive G x ∧ shared G v x y) 1 +
      keep (Selection.inactive G x ∧ bump G v x y) 1) ≤ via G (Selection.inactive G) v y := by
  let I := Selection.inactive G
  rw [total_add,total_add,indicator,indicator,indicator]
  have bb : count (fun x => I x ∧ hits G v x y) ≤ if G.adj v y then
      into (Selection.bareNet G) I y else 0 := by
    split
    · exact count_mono fun _ h => ⟨h.1,(Selection.bareNet G).symm h.2.2⟩
    · rename_i h
      exact Nat.le_of_eq (count_empty fun _ t => h t.2.1)
  have mm : count (fun x => I x ∧ shared G v x y) ≤ if (marked G).adj v y then
      Selection.j G y else 0 := by
    split
    · exact count_mono fun _ h => ⟨h.1.1,(marked G).symm h.2.2⟩
    · rename_i h
      exact Nat.le_of_eq (count_empty fun _ t => h t.2.1)
  have uu := unique k cap d I y
  refine Int.le_trans (Int.add_le_add (Int.add_le_add (Int.ofNat_le.mpr bb)
    (Int.ofNat_le.mpr mm)) (Int.ofNat_le.mpr uu)) ?_
  unfold I via keep
  by_cases f : G.adj v y <;> by_cases m : (marked G).adj v y <;>
    simp only [f,m,if_false,if_true,false_and,true_and] <;> (first | omega | split <;> omega)

private theorem across_root (k : K4Free G) (cap : Cap G) (hv : active G v)
    (d : degree G v = 13) :
    2 * (count (Selection.inactive G) : Int) ≤
      2 * (into G (Selection.inactive G) v : Int) + sumV (via G (Selection.inactive G) v) := by
  let I := Selection.inactive G
  have box (x) : keep (I x) 2 ≤ keep (I x ∧ G.adj v x) 2 +
      sumV (fun y => keep (I x ∧ hits G v x y) 1 +
        keep (I x ∧ shared G v x y) 1 + keep (I x ∧ bump G v x y) 1) := by
    by_cases hx : I x
    · simp only [hx,true_and,keep,if_true]
      change 2 ≤ _ + sumV (fun y => keep (hits G v x y) 1 +
        keep (shared G v x y) 1 + keep (bump G v x y) 1)
      rw [total_add,total_add,indicator,indicator,indicator]
      split
      · omega
      · rename_i e
        have := local_two k cap d e (fun eq => hx.1 (eq.symm ▸ hv))
        omega
    simp [hx,keep]
  have all := Exterior41.total_le box
  rw [total_keep,total_add,total_keep,transpose] at all
  have h := Int.le_trans all (Int.add_le_add_left (Exterior41.total_le (column k cap d)) _)
  rw [Int.mul_comm,Int.mul_comm 2]
  exact h

theorem inactive_count (k : K4Free G) (cap : Cap G) :
    count (Selection.inactive G) + highCount G + supportSize G = 67 := by
  have e : sumV (fun v => keep (Selection.inactive G v) 1 + keep (high G v) 1 +
      keep (active G v) 1) = sumV (fun _ => keep True 1) := by
    apply total_congr
    intro v
    by_cases h : active G v
    · have no : ¬ high G v := Nat.not_lt_of_ge (WitnessCore.active_low k cap h)
      simp [keep,Selection.inactive,h,no]
    by_cases f : high G v <;> simp [keep,Selection.inactive,h,f]
  rw [total_add,total_add,indicator,indicator,indicator,indicator,count_all] at e
  change count (Selection.inactive G) + count (high G) + count (active G) = 67
  omega

private theorem into_split (G : Host) (S : Set67) (v : V) :
    into G S v = into (Selection.bareNet G) S v + into (marked G) S v := by
  apply Nat.le_antisymm
  · apply count_cover_le
    intro y h
    by_cases a : Common G v y
    · exact .inr ⟨h.1,h.2,a⟩
    exact .inl ⟨h.1,h.2,a⟩
  exact count_disjoint_le (fun _ e => ⟨e.1,e.2.1⟩) (fun _ e => ⟨e.1,e.2.1⟩)
    (fun _ h a => h.2.2 a.2.2)

theorem bare_inactive (k : K4Free G) (cap : Cap G) (v : V) :
    Selection.r G v + Selection.t G v + into (Selection.bareNet G) (Selection.inactive G) v =
      bareDegree G v := by
  let F := Selection.bareNet G
  have eq : into F (complement (active G)) v = Selection.t G v +
      into F (Selection.inactive G) v := by
    apply Nat.le_antisymm
    · apply count_cover_le
      intro x e
      by_cases h : high G x
      · exact .inl ⟨h,e.2⟩
      exact .inr ⟨⟨e.1,h⟩,e.2⟩
    · refine count_disjoint_le (fun _ e => ⟨?_,e.2⟩)
        (fun _ e => ⟨e.1.1,e.2⟩) (fun _ h g => g.1.2 h.1)
      exact fun a => Nat.not_lt_of_ge (WitnessCore.active_low k cap a) e.1
  have p := partition_degree F (active G) v
  rw [eq,← Nat.add_assoc] at p
  exact p

/-- Twice the local bound is the active-to-inactive contact row.
Here u counts bare neighbours in I. -/
def term (lim d u r a j : Nat) (live : Bool) : Int :=
  2 * (((u : Int) + (if 0 < u then 1 else 0)) * ((r : Int) + a) + (j : Int) * a +
    if live then 2 * ((u : Int) + j) + (if d = 13 then 0 else 2 * (lim : Int)) else 0)

private theorem sum_via (G : Host) (I : Set67) :
    sumV (fun v => keep (active G v) (sumV (via G I v))) =
      sumV (fun v =>
        ((into (Selection.bareNet G) I v : Int) +
          (if 0 < into (Selection.bareNet G) I v then 1 else 0)) *
            ((Selection.r G v : Int) + Selection.a G v) +
        (Selection.j G v : Int) * Selection.a G v) := by
  simp only [take_out]
  rw [transpose]
  apply total_congr
  intro y
  let z := (into (Selection.bareNet G) I y : Int) +
    (if 0 < into (Selection.bareNet G) I y then 1 else 0)
  have row (v) : keep (active G v) (via G I v y) =
      keep (active G v ∧ G.adj y v) z +
      keep (active G v ∧ (marked G).adj y v) (Selection.j G y : Int) := by
    have s : G.adj v y ↔ G.adj y v := ⟨fun e => G.symm e,fun e => G.symm e⟩
    have m : (marked G).adj v y ↔ (marked G).adj y v :=
      ⟨fun e => (marked G).symm e,fun e => (marked G).symm e⟩
    by_cases hv : active G v <;> simp [via,z,keep,hv,s,m]
  simp only [row,total_add,total_keep]
  change (into G (active G) y : Int) * z +
      (Selection.a G y : Int) * Selection.j G y =
    z * ((Selection.r G y : Int) + Selection.a G y) + (Selection.j G y : Int) * Selection.a G y
  rw [into_split,Int.natCast_add,Int.mul_comm _ z,Int.mul_comm (Selection.a G y : Int)]
  rfl

theorem nonneg (k : K4Free G) (cap : Cap G) {lim : Nat}
    (bound : count (Selection.inactive G) ≤ lim) :
    0 ≤ sumV (fun v => term lim (degree G v)
      (bareDegree G v - Selection.t G v - Selection.r G v)
      (Selection.r G v) (Selection.a G v) (Selection.j G v) (decide (active G v))) -
      4 * (supportSize G : Int) * count (Selection.inactive G) := by
  let I := Selection.inactive G
  let b := into (Selection.bareNet G) I
  let g := fun v => 2 * ((b v : Int) + Selection.j G v) +
    (if degree G v = 13 then 0 else 2 * (lim : Int))
  have row (v) : keep (active G v) (2 * (count I : Int)) ≤
      keep (active G v) (sumV (via G I v)) + keep (active G v) (g v) := by
    by_cases a : active G v
    · simp only [keep,if_pos a,g]
      by_cases d : degree G v = 13
      · have h : into (marked G) I v ≤ Selection.j G v := count_mono fun _ e => ⟨e.1.1,e.2⟩
        have t := across_root k cap a d
        rw [into_split] at t
        rw [if_pos d]
        change 2 * (count I : Int) ≤
          2 * ((b v + into (marked G) I v : Nat) : Int) + sumV (via G I v) at t
        omega
      have u := via_pos G I v
      have lim' : count I ≤ lim := bound
      rw [if_neg d]
      omega
    simp [keep,a]
  have all := Exterior41.total_le row
  rw [total_keep,total_add,sum_via] at all
  have eq (v) : bareDegree G v - Selection.t G v - Selection.r G v = b v := by
    have h : Selection.r G v + Selection.t G v + b v = bareDegree G v := bare_inactive k cap v
    omega
  simp only [term,eq,decide_eq_true_eq,total_mul,total_add]
  unfold supportSize
  change 0 ≤ 2 * (_ + sumV (fun v => keep (active G v) (g v))) -
    4 * (count (active G) : Int) * count I
  rw [Int.mul_left_comm,total_add] at all
  apply Int.sub_nonneg_of_le
  rw [Int.mul_assoc,show (4 : Int) = 2*2 by decide,Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_left all (by decide)

end Across
end Erdos151.Order67.Master
