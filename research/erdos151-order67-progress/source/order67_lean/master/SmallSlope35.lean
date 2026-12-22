import order67_lean.master.SmallMass35

/-! The exterior is colourable whenever the active contact count
exceeds the deletion budget. On roots of degree twelve we can then
sum two different slopes over the surviving low and high vertices. -/
namespace Erdos151.Order67.Master.Small35
open Reduction Exterior41 Lower33 LowerPrices Spend34 LiveDeletion
open private one side_mass from order67_lean.master.Slope34
variable {G : Host} {k : Nat} {x : V}

def band (k : Nat) (e : Int) : Prop :=
  k = 2 ∧ 20 ≤ e ∧ e ≤ 26

/-- A proper witness would have exactly one missing vertex, hence
order 30 and excess at most 18. The rank bound excludes this. -/
private theorem spans (f : Facts G) (tables : ShortTables)
    (sz : supportSize G = 31) (ex : exc (J G) ≤ 26) {Q : Host} (w : Witness G Q) :
    order Q = supportSize G := by
  have sub := inside w
  have omitted := PathRank.omitted_size sub
  rw [orderJ f.free] at omitted
  have incl : Sub Q (cut (J G) (support Q)) :=
    fun i j a => ⟨sub a,⟨j,a⟩,⟨i,Q.symm a⟩⟩
  have eq : order (cut (J G) (support Q)) = order Q := by
    unfold order
    rw [PathRank.induced_support sub]
  have le : exc Q ≤ exc (J G) - PathRank.loss (J G) Q := by
    rw [PathRank.loss_exact sub]
    unfold exc
    rw [eq]
    have := twice_mono incl
    omega
  have lo : 27 ≤ order Q := f.floor Q w
  have free : K4Free (J G) := f.free.mono ((cut_sub ..).trans (marked_sub G))
  have eight : MinEight (J G) := fun _ ⟨_,e⟩ => minJ f.free _ e.2.1
  have lim := high_loss free eight (high_diamond f.free tables) (H := Q) (by omega) (Nat.le_refl _)
  have := f.individual Q w
  by_cases proper : order Q < supportSize G
  · have b : 8 ≤ PathRank.loss (J G) Q ∧ order Q = 30 := by
      unfold highDrop at lim
      repeat' split at lim
      all_goals omega
    have := f.rank Q w (by omega) (by omega) (by omega)
    omega
  omega

private theorem live (f : Facts G) (tables : ShortTables)
    (sz : supportSize G = 31) (ex : exc (J G) ≤ 26)
    {P : Set67} (bad : ¬ Colourable (inherited G P)) (a : active G x) :
    WitnessCore.live G P x := by
  obtain ⟨Q,w,h⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  refine ⟨Q,w,h,?_⟩
  apply Classical.byContradiction
  intro no
  have := count_lt (S := support Q) (T := active G)
    (fun _ t => WitnessCore.support_sub_active w t) a no
  exact Nat.ne_of_lt this (spans f tables sz ex w)

private theorem admissible (f : Facts G) (tables : ShortTables)
    (h : Reduction.highCount G = 35) (sz : supportSize G = 31)
    (ex : band k (exc (J G))) (hit : k ≤ low G x) :
    Colourable (inherited G (highExterior G x)) := by
  apply Classical.byContradiction
  intro no
  have miss : Selection.r G x = 0 :=
    count_empty fun _ a => (WitnessCore.live_subset
      (live f tables sz ex.2.2 no a.1)).2.2 a.2.1
  have := Across.inactive_count f.free f.cap
  have := Across.bare_inactive f.free f.cap x
  have q : into (Selection.bareNet G) (Selection.inactive G) x ≤ count (Selection.inactive G) :=
    count_mono fun _ u => u.1
  unfold band at ex
  unfold low at hit
  omega

theorem root_le (f : Facts G) (l : Lower) (tables : ShortTables)
    (h : Reduction.highCount G = 35) (sz : supportSize G = 31)
    (ex : band k (exc (J G))) (p : Pure G) (hx : high G x) :
    floor k (degree G x) (low G x) + 2 * neighbours (Selection.bareNet G) (weight G) x ≤
      Selection.width G := by
  unfold weight
  rw [pure_neighbours (p x hx)]
  obtain ⟨r,L,_,_⟩ := completedLinks f.free
  have hl := high_link L x
  have width := high_width G x
  have z : degree (marked G) x = 0 := by have := p x hx; have := degree_split G x; omega
  simp [highLink,z] at hl
  have fees := Selection32.validReduced12 l.nine l.ten
  have size := high_exterior_size G x
  by_cases proper : Colourable (inherited G (highExterior G x))
  · have t := high_terminal (x := x) f.cap (fun _ h => h) proper (fees _)
    rw [show count (highExterior G x) = 66-degree G x-0 by omega] at t
    have val : minimum12 (degree G x) 0 ≤ residual G (highExterior G x) := by
      unfold minimum12
      omega
    unfold floor
    split <;> try split
    all_goals omega
  have miss : low G x < k := Nat.lt_of_not_ge fun q => proper (admissible f tables h sz ex q)
  obtain ⟨y,hy⟩ := Weighted27.Ramsey.member (P := active G)
    (show 0 < supportSize G by omega)
  have ly := live f tables sz ex.2.2 proper hy
  have after : Colourable (inherited G (erase (highExterior G x) y)) := by
    apply Classical.byContradiction
    intro no
    exact (WitnessCore.live_subset (live f tables sz ex.2.2 no hy)).2 rfl
  have t := high_terminal (x := x) f.cap (fun _ e => e.1) after (fees _)
  have := size_step (WitnessCore.live_subset ly)
  obtain ⟨pay,cost,rem⟩ := pay_step f.free ly
  rw [show count (erase (highExterior G x) y) = 66-degree G x-1 by omega] at t
  have val : minimum12 (degree G x) 1 ≤ residual G (highExterior G x) := by
    unfold minimum12
    omega
  rw [floor,if_pos miss]
  split <;> omega

theorem slope_le (f : Facts G) (l : Lower) (tables : ShortTables)
    (h : Reduction.highCount G = 35) (sz : supportSize G = 31)
    (ex : band k (exc (J G))) (p : Pure G)
    (top : Exterior41.total (fun y => keep (lows G y) (weight G y)) ≤ 548)
    (d : Reduction.bareDegree G x = 12) (hit : k ≤ low G x) :
    76 * neighbours (Selection.bareNet G) (weight G) x +
      24 * neighbours (Selection.bareNet G) (debit G) x ≤ delta (Selection.width G) (low G x) := by
  have hx : high G x := by unfold high; omega
  have dx := (p x hx).trans d
  let P := highExterior G x
  let C := stay G x
  have sub : ∀ y, C y → P y := fun _ a => a.2
  obtain ⟨c,proper⟩ := admissible f tables h sz ex hit
  have paint := Trim.untrimmed proper
  have sz' : count P = 54 := by have := high_exterior_size G x; unfold P; omega
  have ok : supports 54 50 388 := by decide +kernel
  have ok' : supports 54 38 296 := by decide +kernel
  have zero (i : Bool) := one l (Trim.ok paint i).triangleFree
    (high_comparison f.cap (x := x) (fun _ a => a) (Trim.ok paint i)) sub sz' ok ok'
  have total := Int.add_le_add (zero true) (zero false)
  have shuffle (r s t w : Int) : r+s+(t+w) = r+t+(s+w) := by omega
  rw [shuffle (38 * _) ((50-38)*_) (38 * _) ((50-38)*_),
    ← Int.mul_add,← Int.mul_add,Trim.side_mass paint,side_mass paint sub] at total
  have nc := stay_size h p hx
  have lim : residual G (highExterior G x) ≤ Selection.width G -
      2 * neighbours (Selection.bareNet G) (weight G) x := by
    rw [pure_neighbours (p x hx)]
    have z := high_width G x
    obtain ⟨r,L,_⟩ := completedLinks f.free
    have m : degree (marked G) x = 0 := by have := degree_split G x; omega
    have link := high_link L x
    simp [highLink,m] at link
    unfold weight
    omega
  have mass := low_mass p hx top
  unfold residual at lim
  unfold C at total
  unfold delta
  omega

end Erdos151.Order67.Master.Small35
