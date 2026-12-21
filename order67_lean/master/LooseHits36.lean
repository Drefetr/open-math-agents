import order67_lean.master.LooseBudget36

/-! Each other zero and each occupied group spends either a low
bare edge at the zero or an incidence in the link of an anchor. -/
namespace Erdos151.Order67.Master.Spend36.Loose
open Reduction Exterior41 LowerPrices Busy35
open LowerPrices.Pure (zeros)
open scoped Classical
open private zero_adj zero_pair from order67_lean.master.PureTwelve
open private Pure.anchor Pure.bare_rev from order67_lean.lowerprices.Pure
variable {G : Host} {x v i : V}

def jobs (G : Host) (v : V) : Set67 :=
  fun x => Reduction.bareDegree G x = 12 ∧ zeros G x v ∧
    10 ≤ count (double35 G x) + noContact G x ∧
    (highBare G v = 1 → noContact G x = 3 ∧ ∀ i, zeros G x i → highBare G i ≤ 1)

theorem marked_anchor (hv : zeros G x v) (i : V) (a : anchors G x v i) :
    (marked G).adj v i := by
  refine ⟨a.2,?_⟩
  by_contra miss
  exact hv.2.2 ⟨i,a.1,Pure.bare_rev ⟨a.2,miss⟩⟩

theorem active_zero (f : Facts G) (p : Exterior G) (done : Complete G)
    (hx : Reduction.bareDegree G x = 12) (hv : zeros G x v) : active G v := by
  have xp := p.pure x (fun a => by have := WitnessCore.active_low f.free f.cap a; omega)
  obtain ⟨y,xy,vy⟩ := done x v hv.1.symm hv.2.1
  have h : anchors G x v y := ⟨Pure.anchor xp (G.symm xy),G.symm vy⟩
  exact positive p ((marked G).symm (marked_anchor hv y h))

private theorem footprint (f : Facts G) (p : Exterior G) (done : Complete G)
    (j : jobs G v x) :
    9 ≤ mass G (anchors G x v) (G.adj v) + internal G v := by
  let Z := fun i => zeros G x i ∧ i ≠ v
  let U := users G x v
  have z : noContact G x ≤ count Z + count (fun y => y = v) := by
    apply count_cover_le
    intro y h
    by_cases e : y = v
    · exact .inr e
    exact .inl ⟨h,e⟩
  rw [count_singleton] at z
  have occ := many_users f.cap j.1 j.2.1
  have use : 9 ≤ (count Z : Int) + count U := by
    have := j.2.2.1
    unfold U
    omega
  apply Int.le_trans use
  rw [mass_symm]
  unfold mass internal Reduction.bareDegree highBare
  rw [← indicator,← indicator,← indicator,← indicator,← total_add,← total_sub,← total_add]
  apply Exterior41.total_le
  intro i
  have pay (a : G.adj v i) (lo : ¬ high G i)
      (need : ¬ Reduction.Bare G v i → ∃ y, anchors G x v y ∧ G.adj i y) :
      1 ≤ keep (G.adj v i) (into G (anchors G x v) i) +
        (keep (Reduction.Bare G v i) 1 - keep (Reduction.Bare G v i ∧ high G i) 1) := by
    by_cases b : Reduction.Bare G v i
    · simp [keep,a,lo,b]
    obtain ⟨y,h,e⟩ := need b
    have := first_hit h e
    simp [keep,a,b,this]
  by_cases zu : Z i
  · have off : ¬ U i := fun u => (user_off u).2.2 zu.1
    have low : ¬ high G i := fun h =>
      Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap (active_zero f p done j.1 zu.1)) h
    simp only [keep,if_pos zu,if_neg off,Int.add_zero]
    apply pay (zero_adj f.cap j.1 j.2.1 zu.1 zu.2.symm) low
    intro n
    obtain ⟨_,y,h,a,e⟩ := zero_pair f.cap j.1 j.2.1 zu.1 zu.2.symm n
    exact ⟨y,⟨h,G.symm a⟩,G.symm e⟩
  by_cases u : U i
  · simp only [keep,if_neg zu,if_pos u,Int.zero_add]
    exact pay u.1.1 (user_off u).1 (fun h => u.1.2.resolve_left h)
  by_cases b : Reduction.Bare G v i <;> simp [keep,b,zu,u] <;> split_ifs <;> omega

noncomputable def paid (G : Host) (v x y : V) : Int :=
  keep (jobs G v x ∧ anchors G x v y) (excess G v y)

noncomputable def extra (G : Host) (v x : V) : Int :=
  keep (Pay.outsider G v x) (max 0 ((Pay.B G v x : Int) - 2))

theorem row (f : Facts G) (p : Exterior G) (done : Complete G) (v x : V) :
    keep (jobs G v x) (5 - internal G v) ≤
    Exterior41.total (paid G v x) + 2 * extra G v x := by
  by_cases j : jobs G v x
  · have inc : count (anchors G x v) ≤ Pay.B G v x :=
      count_mono fun y h => ⟨h.2,h.1⟩
    have bound : mass G (anchors G x v) (G.adj v) ≤
        Exterior41.total (paid G v x) + (count (anchors G x v) : Int)*2 := by
      rw [← total_keep,← total_add]
      apply Exterior41.total_le
      intro i
      by_cases a : anchors G x v i
      · have := loss_nonneg f p (marked_anchor j.2.1 _ a)
        simp [paid,keep,a,j,excess]
        omega
      simp [paid,keep,a]
    have outside : Pay.outsider G v x := ⟨j.2.1.1.symm,fun h => j.2.1.2.1 (G.symm h)⟩
    have := footprint f p done j
    rw [keep,if_pos j,extra,keep,if_pos outside]
    omega
  have zero : Exterior41.total (paid G v x) = 0 := by
    change Exterior41.total (fun y => paid G v x y) = 0
    simp [paid,keep,j]
  rw [keep,if_neg j,zero,extra,keep]
  split <;> omega

end Erdos151.Order67.Master.Spend36.Loose
