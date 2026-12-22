import order67_lean.master.SmallCensus
import order67_lean.master.NineForceMasks
import order67_lean.livedeletion.LiveDeletion

/-! A live vertex with nine live marked neighbours disappears under at
least four single-neighbour deletions. If two different deletions preserve
it, their witnesses together cover all nine incident edges. This permits
the census on the original nine-vertex link, even though the full live
graph need not itself be minimal. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerDensity LiveDeletion
open scoped Classical

namespace NineForce
variable {H G : Host} {x z : V} {P : Set67} {rows : List Nat}

private theorem image_size (a : Ten.Frame H x rows) (b : Fin rows.length → Bool) :
    count (fun y => ∃ j, a.f j = y ∧ b j = true) =
      ((List.finRange rows.length).filter b).length := by
  let S := fun y => ∃ j, a.f j = y ∧ b j = true
  let A := (List.finRange rows.length).filter b
  let B := (List.finRange 67).filter fun y => @decide (S y) (Classical.propDecidable _)
  have na : A.Nodup := (List.nodup_finRange _).sublist List.filter_sublist
  have nb : B.Nodup := (List.nodup_finRange _).sublist List.filter_sublist
  have per : (A.map a.f).Perm B := by
    apply (List.perm_ext_iff_of_nodup
      (na.map (f := a.f) (fun _ _ h => a.inj h)) nb).mpr
    intro y
    simp [A,B,S,and_comm]
  have h := per.length_eq.symm
  rw [List.length_map] at h
  exact h

private theorem frame_size (a : Ten.Frame H x rows) : rows.length = degree H x := by
  have cov : (fun y => ∃ j, a.f j = y ∧ true = true) = H.adj x := by
    funext y
    apply propext
    exact ⟨fun ⟨i,e,_⟩ => e ▸ a.adj i,fun h => by
      obtain ⟨i,rfl⟩ := a.onto _ h
      exact ⟨i,rfl,rfl⟩⟩
  have eq := image_size a (fun _ => true)
  rw [cov,List.filter_eq_self.mpr (by simp),List.length_finRange] at eq
  exact eq.symm

/-- Pull a certified cut back along the numbering. Every endpoint of
an uncut edge belongs to the image of the checked set of size at most two. -/
private theorem obstruct (a : Ten.Frame H x rows) (i : Fin rows.length)
    (h : blocks rows i = true) : ¬ R13.Strong H (erase (H.adj x) (a.f i)) := by
  intro strong
  obtain ⟨b,few⟩ := has_cut h
  let col := fun y => decide (∃ j, a.f j = y ∧ b.testBit j.val = true)
  have rd (j) : col (a.f j) = b.testBit j.val := by
    rw [Bool.eq_iff_iff]
    exact decide_eq_true_iff.trans ⟨fun ⟨_,e,t⟩ => a.inj e ▸ t,fun t => ⟨j,rfl,t⟩⟩
  let R := fun y => ∃ j, a.f j = y ∧ uncut rows i b j = true
  have hit (y z : V) (hy : erase (H.adj x) (a.f i) y)
      (hz : erase (H.adj x) (a.f i) z) (e : H.adj y z) (c : col y = col z) : R y := by
    obtain ⟨j,rfl⟩ := a.onto _ hy.1
    obtain ⟨k,rfl⟩ := a.onto _ hz.1
    rw [rd,rd] at c
    refine ⟨j,rfl,?_⟩
    simp only [uncut,Bool.and_eq_true,List.any_eq_true,bne_iff_ne,beq_iff_eq]
    exact ⟨fun h => hy.2 (congrArg a.f h),
      k,List.mem_finRange _,⟨fun h => hz.2 (congrArg a.f h),(a.row _ _).mpr e⟩,c⟩
  have lo := strong.uncut_three (R := R) col fun y z hy hz e c =>
    ⟨hit y z hy hz e c,hit z y hz hy (H.symm e) c.symm⟩
  have hi : count R ≤ 2 := (image_size a _).le.trans few
  omega

/-- An eight-or-larger witness after deleting a neighbour must use all
eight remaining edges at the original vertex. -/
private theorem survivor (k : K4Free G) (hx : WitnessCore.live G P x)
    (deg : into (marked G) (WitnessCore.live G P) x = 9)
    (ez : (inherited G (WitnessCore.live G P)).adj x z)
    (surv : WitnessCore.live G (erase P z) x) :
    ∃ Q, Sub Q (inherited G (WitnessCore.live G P)) ∧ Minimal Q ∧ support Q x ∧
      Q.adj x = erase ((inherited G (WitnessCore.live G P)).adj x) z := by
  let H := inherited G (WitnessCore.live G P)
  have size : degree H x = 9 := (inside_degree (G := marked G) hx).trans deg
  obtain ⟨Q,w,s,h⟩ := surv
  have sub : Sub Q H := WitnessCore.sub_inherited_iff.mpr
    ⟨w.1,WitnessCore.supported_live w (fun t ht => (s t ht).1)⟩
  have incl (y) (e : Q.adj x y) : erase (H.adj x) z y :=
    ⟨sub e,(s y ⟨x,Q.symm e⟩).2⟩
  refine ⟨Q,sub,w.2,h,?_⟩
  funext y
  refine propext ⟨incl y,fun ey => ?_⟩
  apply Classical.byContradiction
  intro miss
  have lt := count_lt incl ey miss
  have card := size_step (P := H.adj x) ez
  have lo := minimum k w _ h
  unfold degree at lo size
  omega

private theorem survives_strong {Q : Host} {S : Set67} (sub : Sub Q H)
    (m : Minimal Q) (h : support Q x) (d : 8 ≤ count S)
    (incl : ∀ y, Q.adj x y → S y) : R13.Strong H S := by
  refine ⟨d,?_⟩
  rintro ⟨b,one⟩
  exact WitnessCore.no_split m h ⟨b,fun i j k l si sj ij c sk sl kl e =>
    one (incl i si) (incl j sj) (sub ij) c (incl k sk) (incl l sl) (sub kl) e⟩

end NineForce
open NineForce

/-- At least four of the nine live marked neighbours force the root
out of the live set when deleted. -/
theorem nine_force {G : Host} (P : Set67) (k : K4Free G) {x : V}
    (hx : WitnessCore.live G P x) (deg : into (marked G) (WitnessCore.live G P) x = 9) :
    4 ≤ count (fun y => WitnessCore.live G P y ∧ (marked G).adj x y ∧
      ¬ WitnessCore.live G (erase P y) x) := by
  let H := inherited G (WitnessCore.live G P)
  let forced := fun y => WitnessCore.live G P y ∧ (marked G).adj x y ∧
    ¬ WitnessCore.live G (erase P y) x
  have size : degree H x = 9 := (inside_degree (G := marked G) hx).trans deg
  have kH : K4Free H := k.mono fun _ _ e => e.1.1
  change 4 ≤ count forced
  apply Classical.byContradiction
  intro few
  -- If fewer than four deletions force x out, we can preserve it
  -- while deleting a neighbour other than any prescribed y.
  have spare (y : V) : ∃ z, H.adj x z ∧ z ≠ y ∧ WitnessCore.live G (erase P z) x := by
    apply Classical.byContradiction
    intro none
    have bound : count (H.adj x) ≤ count forced + count (fun z => z = y) := by
      apply count_cover_le
      intro z e
      by_cases h : z = y
      · exact .inr h
      exact .inl ⟨e.2.2,e.1,fun s => none ⟨z,e,h,s⟩⟩
    rw [count_singleton] at bound
    unfold degree at size
    omega
  have strong : R13.Strong H (H.adj x) := by
    obtain ⟨z,ez,_,s⟩ := spare x
    obtain ⟨Q,sub,m,h,_⟩ := survivor k hx deg ez s
    exact survives_strong sub m h (show 8 ≤ degree H x by omega) (fun _ e => sub e)
  have two (y) (ey : H.adj x y) :
      ∃ i j, i ≠ j ∧ H.adj x i ∧ H.adj y i ∧ H.adj x j ∧ H.adj y j := by
    obtain ⟨z,ez,ne,s⟩ := spare y
    obtain ⟨Q,sub,m,_,eq⟩ := survivor k hx deg ez s
    have e : Q.adj x y := by rw [eq]; exact ⟨ey,Ne.symm ne⟩
    obtain ⟨i,j,d,xi,yi,xj,yj⟩ := m.two_triangles e
    exact ⟨i,j,d,sub xi,sub yi,sub xj,sub yj⟩
  obtain ⟨c,hc,⟨a⟩⟩ := Ten.numberBase Small.Case.rows Small.cases89 kH strong two
    (small_census _ (by omega) (by omega))
  have lo := four hc ((frame_size a).trans size)
  rw [← image_size a] at lo
  apply few
  refine lo.trans (count_mono ?_)
  rintro _ ⟨i,rfl,block⟩
  have e := a.adj i
  refine ⟨e.2.2,e.1,fun s => obstruct a i block ?_⟩
  obtain ⟨Q,sub,m,h,eq⟩ := survivor k hx deg e s
  have cardinal := size_step (P := H.adj x) e
  unfold degree at size
  exact survives_strong sub m h (by omega) (by rw [eq]; exact fun _ h => h)

end Erdos151.Order67.Master
