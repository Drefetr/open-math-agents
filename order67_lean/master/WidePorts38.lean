import order67_lean.master.H37J
import order67_lean.master.Spend38
import order67_lean.master.SharpUse37

/-! The zero-vacancy argument also applies to exteriors of size 28
or 29. Only purity outside the marked support is needed. -/
namespace Erdos151.Order67.Master.Spend38.Sloped.Wide
open Reduction Exterior41 LowerPrices Conflict37
open LowerPrices.Pure (zeros)
open scoped Classical
open private Pure.single Pure.anchor from order67_lean.lowerprices.Pure
open private triple zero_adj zero_pair from order67_lean.master.PureTwelve
open private Conflict37.oneSlot Conflict37.twoSlot Conflict37.pickZero Conflict37.common from order67_lean.master.H37J
variable {G : Host} {x a b c y : V}

abbrev Ports := Spend37.Sloped.WideSlots.Ports

private theorem low_anchor (f : Facts G) (p : Exterior G) (done : Complete G) (x : V) :
    count (anchor G x) ≤ Selection.r G x := by
  apply count_mono
  intro y a
  refine ⟨?_,a.1⟩
  by_contra off
  exact a.2 (by unfold high; rw [← p.pure y off];exact degree_ge f.free f.cap done y)

private theorem j_vacancy (f : Facts G) (p : Exterior G) (done : Complete G) (x : V) :
    (j G x:Int) + Exterior41.total (vacancy G x) ≤ 2 * (Selection.r G x:Int) := by
  let L := fun u => singles G x u ∧ ∃ y, Reduction.Bare G x y ∧ ¬ high G y ∧ Reduction.Bare G u y
  let U := fun u y => anchor G x y ∧ Pure.single G x y u
  have one (u : V) : keep (L u) 1 ≤ Exterior41.total (fun y => keep (U u y) 1) := by
    rw [indicator]
    by_cases h : L u
    · obtain ⟨s,y,e,a,b⟩ := h
      have here : U u y := ⟨⟨e,a⟩,s.1,s.2,e.1,b⟩
      have one : count (fun z => z = y) ≤ count (U u) :=
        count_mono fun _ h => h.symm ▸ here
      rw [count_singleton] at one
      unfold keep
      split <;> omega
    simp [keep,h]
  have add := Exterior41.total_le one
  rw [indicator,transpose (fun u y => keep (U u y) 1)] at add
  have sharp : Exterior41.total (fun y => Exterior41.total (fun u => keep (U u y) 1)) +
      Exterior41.total (vacancy G x) = (count (anchor G x):Int)*2 := by
    rw [← total_add,← total_keep]
    apply total_congr
    intro y
    by_cases a : anchor G x y
    · simp only [U,vacancy,keep,a,true_and,if_true]
      change Exterior41.total (fun u => keep (Pure.single G x y u) 1) + _ = _
      rw [indicator]; omega
    simp [vacancy,keep,U,a]
  have := low_anchor f p done x
  change (j G x:Int) ≤ _ at add
  omega

private theorem meet (f : Facts G) (p : Exterior G) (ha : zeros G x a)
    (e : Reduction.Bare G x y) (ya : G.adj y a) : anchor G x y := by
  refine ⟨e,?_⟩
  intro hy
  have off : ¬ active G y := fun s => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap s) hy
  exact ha.2.2 ⟨y,e,Pure.anchor (p.pure y off) ya⟩

private theorem shared (f : Facts G) (p : Exterior G) (d : Reduction.bareDegree G x = 12)
    (ha : zeros G x a) (hb : zeros G x b) (n : a ≠ b)
    (xy : Reduction.Bare G x y) (ya : G.adj y a) (yb : G.adj y b) :
    2 ≤ Exterior41.total (fun i => keep (Conflict37.common G a b i) (vacancy G x i)) := by
  have nn (i : V) : 0 ≤ keep (Conflict37.common G a b i) (vacancy G x i) := by
    unfold keep; split
    · exact Conflict37.spare f d i
    decide
  have s := meet f p ha xy ya
  have cy : Conflict37.common G a b y := ⟨ya,yb⟩
  by_cases other : ∃ i, Reduction.Bare G x i ∧ i ≠ y ∧ G.adj i a ∧ G.adj i b
  · obtain ⟨i,e,ne,ia,ib⟩ := other
    have ci : Conflict37.common G a b i := ⟨ia,ib⟩
    exact Conflict37.twoSlot nn ne (by rw [keep,if_pos ci]; exact payZero f d (meet f p ha e ia) ha ia)
      (by rw [keep,if_pos cy]; exact payZero f d s ha ya)
  apply Conflict37.oneSlot (v := y) nn
  rw [keep,if_pos cy]
  exact payPair f d s ha hb n ya yb other

private theorem around (f : Facts G) (p : Exterior G) (d : Reduction.bareDegree G x = 12)
    (ha : zeros G x a) (hb : zeros G x b) (tri : Reduction.Tri G a b c) :
    2 ≤ Exterior41.total (fun i => keep (Conflict37.common G a b i) (vacancy G x i)) := by
  have n : a ≠ b := fun e => G.loopless _ (e ▸ tri.1)
  obtain ⟨_,i,h,ia,ib⟩ := zero_pair f.cap d ha hb n (fun e => e.2 tri.mark.2)
  exact shared f p d ha hb n h ia ib

private theorem near (f : Facts G) (p : Exterior G) (done : Complete G)
    (d : Reduction.bareDegree G x = 12) (ha : zeros G x a) :
    ∃ y, anchor G x y ∧ G.adj y a := by
  obtain ⟨i,ix,ia⟩ := done x a ha.1.symm ha.2.1
  have off : ¬ active G x := by
    intro t
    have := WitnessCore.active_low f.free f.cap t
    omega
  exact ⟨i,meet f p ha (Pure.anchor (p.pure x off) (G.symm ix)) ia,ia⟩

private theorem j_bound (f : Facts G) (p : Exterior G) (done : Complete G) (x : V)
    (d : Reduction.bareDegree G x = 12) :
    let z := noContact G x
    let r := Selection.r G x
    (z = 3 → j G x + 6 ≤ 2 * r) ∧ (z = 2 → j G x + 2 ≤ 2 * r) ∧
      (z = 1 → j G x + 1 ≤ 2 * r) := by
  dsimp only
  have sum := j_vacancy f p done x
  refine ⟨?_,?_,?_⟩
  · intro z
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := triple (S := zeros G x) (Nat.le_of_eq z.symm)
    have tri : Reduction.Tri G a b c :=
      ⟨zero_adj f.cap d ha hb ab,zero_adj f.cap d hb hc bc,zero_adj f.cap d hc ha ac.symm⟩
    have total := Int.add_le_add (Int.add_le_add (around f p d ha hb tri)
      (around f p d hb hc tri.rotate)) (around f p d hc ha tri.rotate.rotate)
    rw [← total_add,← total_add] at total
    have h : 2+2+2 ≤ Exterior41.total (vacancy G x) := by
      apply Int.le_trans total
      apply total_le
      intro i
      have := Conflict37.spare f d i
      have bad := f.free i a b c
      unfold keep Conflict37.common
      by_cases ia : G.adj i a <;> by_cases ib : G.adj i b <;> by_cases ic : G.adj i c
      · exact False.elim (bad ia ib ic tri)
      all_goals simp [ia,ib,ic,this]
    omega
  · intro z
    obtain ⟨a,ha⟩ := Conflict37.pickZero (G := G) (x := x) (by omega)
    have second : ∃ b, zeros G x b ∧ a ≠ b := by
      by_contra n
      have t : noContact G x ≤ count (fun b => b = a) :=
        count_mono fun _ h => Eq.symm (Classical.byContradiction fun q => n ⟨_,h,q⟩)
      rw [count_singleton] at t
      omega
    obtain ⟨b,hb,n⟩ := second
    obtain ⟨i,si,ia⟩ := near f p done d ha
    obtain ⟨j,sj,jb⟩ := near f p done d hb
    have h : 2 ≤ Exterior41.total (vacancy G x) := by
      by_cases ne : i = j
      · subst j
        apply Int.le_trans (shared f p d ha hb n si.1 ia jb)
        apply total_le
        intro y
        unfold keep
        split
        · exact Int.le_refl _
        exact Conflict37.spare f d y
      exact Conflict37.twoSlot (Conflict37.spare f d) ne (payZero f d si ha ia) (payZero f d sj hb jb)
    omega
  intro z
  obtain ⟨a,ha⟩ := Conflict37.pickZero (G := G) (x := x) (by omega)
  obtain ⟨i,si,ia⟩ := near f p done d ha
  have := Conflict37.oneSlot (Conflict37.spare f d) (payZero f d si ha ia)
  omega

theorem ports (f : Facts G) (p : Exterior G) (done : Complete G) : Ports G :=
  j_bound f p done

end Erdos151.Order67.Master.Spend38.Sloped.Wide
