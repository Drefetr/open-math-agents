import order67_lean.master.H37JSum

/-! Charge the three pairs of a zero triangle on disjoint sets of
anchors. For two uncovered outsiders use the same estimate if they
share an anchor and otherwise charge one slot at each of two anchors. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices
open LowerPrices.Pure (zeros)
open scoped Classical
open private triple zero_adj zero_pair from order67_lean.master.PureTwelve
open private Pure.anchor from order67_lean.lowerprices.Pure
variable {G : Host} {x a b c y : V}

private theorem oneSlot {g : V → Int} {v : V} {k : Int} (nn : ∀ i, 0 ≤ g i)
    (h : k ≤ g v) : k ≤ Exterior41.total g := by
  have t : Exterior41.total (fun i => keep (i = v) k) ≤ Exterior41.total g := by
    apply total_le
    intro i
    by_cases e : i = v
    · subst i; simpa [keep] using h
    simpa [keep,e] using nn i
  simpa [total_keep,count_singleton] using t

private theorem twoSlot {g : V → Int} {u v : V} (nn : ∀ i, 0 ≤ g i) (ne : u ≠ v)
    (hu : 1 ≤ g u) (hv : 1 ≤ g v) : 2 ≤ Exterior41.total g := by
  have t : Exterior41.total (fun i => keep (i = u) 1 + keep (i = v) 1) ≤ Exterior41.total g := by
    apply total_le
    intro i
    by_cases e : i = u
    · subst i; simpa [keep,ne] using hu
    by_cases l : i = v
    · subst i; simpa [keep,e] using hv
    simpa [keep,e,l] using nn i
  simpa [total_add,total_keep,count_singleton] using t

private def common (G : Host) (a b y : V) := G.adj y a ∧ G.adj y b

private theorem meet (f : Facts G) (p : Spend37.Exterior G) (ha : zeros G x a)
    (e : Reduction.Bare G x y) (ya : G.adj y a) : anchor G x y := by
  refine ⟨e,?_⟩
  intro hy
  have off : ¬ active G y := fun s => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap s) hy
  exact ha.2.2 ⟨y,e,Pure.anchor (p.pure y off) ya⟩

private theorem shared (f : Facts G) (p : Spend37.Exterior G) (d : Reduction.bareDegree G x = 12)
    (ha : zeros G x a) (hb : zeros G x b) (n : a ≠ b)
    (xy : Reduction.Bare G x y) (ya : G.adj y a) (yb : G.adj y b) :
    2 ≤ Exterior41.total (fun i => keep (common G a b i) (vacancy G x i)) := by
  have nn (i : V) : 0 ≤ keep (common G a b i) (vacancy G x i) := by
    unfold keep; split
    · exact spare f d i
    decide
  have s := meet f p ha xy ya
  have cy : common G a b y := ⟨ya,yb⟩
  by_cases other : ∃ i, Reduction.Bare G x i ∧ i ≠ y ∧ G.adj i a ∧ G.adj i b
  · obtain ⟨i,e,ne,ia,ib⟩ := other
    have ci : common G a b i := ⟨ia,ib⟩
    exact twoSlot nn ne (by rw [keep,if_pos ci]; exact payZero f d (meet f p ha e ia) ha ia)
      (by rw [keep,if_pos cy]; exact payZero f d s ha ya)
  apply oneSlot (v := y) nn
  rw [keep,if_pos cy]
  exact payPair f d s ha hb n ya yb other

private theorem around (f : Facts G) (p : Spend37.Exterior G) (d : Reduction.bareDegree G x = 12)
    (ha : zeros G x a) (hb : zeros G x b) (tri : Reduction.Tri G a b c) :
    2 ≤ Exterior41.total (fun i => keep (common G a b i) (vacancy G x i)) := by
  have n : a ≠ b := fun e => G.loopless _ (e ▸ tri.1)
  obtain ⟨_,i,h,ia,ib⟩ := zero_pair f.cap d ha hb n (fun e => e.2 tri.mark.2)
  exact shared f p d ha hb n h ia ib

private theorem near (f : Facts G) (p : Spend37.Exterior G) (done : Complete G)
    (d : Reduction.bareDegree G x = 12) (ha : zeros G x a) :
    ∃ y, anchor G x y ∧ G.adj y a := by
  obtain ⟨i,ix,ia⟩ := done x a ha.1.symm ha.2.1
  have off : ¬ active G x := by
    intro t
    have := WitnessCore.active_low f.free f.cap t
    omega
  exact ⟨i,meet f p ha (Pure.anchor (p.pure x off) (G.symm ix)) ia,ia⟩

private theorem pickZero (z : 1 ≤ noContact G x) : ∃ v, zeros G x v := by
  by_contra n
  have : noContact G x = 0 := count_empty (fun i e => n ⟨i,e⟩)
  omega

theorem j_bound (f : Facts G) (p : Spend37.Exterior G) (done : Complete G) (x : V)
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
      have := spare f d i
      have bad := f.free i a b c
      unfold keep common
      by_cases ia : G.adj i a <;> by_cases ib : G.adj i b <;> by_cases ic : G.adj i c
      · exact False.elim (bad ia ib ic tri)
      all_goals simp [ia,ib,ic,this]
    omega
  · intro z
    obtain ⟨a,ha⟩ := pickZero (G := G) (x := x) (by omega)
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
        exact spare f d y
      exact twoSlot (spare f d) ne (payZero f d si ha ia) (payZero f d sj hb jb)
    omega
  intro z
  obtain ⟨a,ha⟩ := pickZero (G := G) (x := x) (by omega)
  obtain ⟨i,si,ia⟩ := near f p done d ha
  have := oneSlot (spare f d) (payZero f d si ha ia)
  omega

end Erdos151.Order67.Master.Conflict37
