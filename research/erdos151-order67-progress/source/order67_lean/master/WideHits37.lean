import order67_lean.master.SlotBudget37
import order67_lean.master.WidePair37

/-! Each other zero and each occupied group spends either a low
bare edge at the zero or an incidence in the link of an anchor. -/
namespace Erdos151.Order67.Master.PureSide.Wide
open Reduction Exterior41 LowerPrices Busy35 Loose
open LowerPrices.Pure (zeros)
open scoped Classical
open private zero_adj zero_pair from order67_lean.master.PureTwelve
open private Pure.anchor Pure.bare_rev from order67_lean.lowerprices.Pure
variable {G : Host} {x v i : V}

def jobs (G : Host) (n : Nat) (v : V) : Set67 :=
  fun x => Reduction.bareDegree G x = 12 ∧ zeros G x v ∧
    n ≤ count (Conflict37.doubles G x) + noContact G x

theorem marked_anchor (hv : zeros G x v) (i : V) (a : anchors G x v i) :
    (marked G).adj v i := by
  refine ⟨a.2,?_⟩
  by_contra miss
  exact hv.2.2 ⟨i,a.1,Pure.bare_rev ⟨a.2,miss⟩⟩

theorem active_zero (f : Facts G) (p : Partition G) (done : Complete G)
    (hx : Reduction.bareDegree G x = 12) (hv : zeros G x v) : active G v := by
  have xp := p.pure x (fun a => by have := WitnessCore.active_low f.free f.cap a; omega)
  obtain ⟨y,xy,vy⟩ := done x v hv.1.symm hv.2.1
  have h : anchors G x v y := ⟨Pure.anchor xp (G.symm xy),G.symm vy⟩
  exact positive p ((marked G).symm (marked_anchor hv y h))

private theorem footprint (f : Facts G) (p : Partition G) (done : Complete G)
    (n : Nat) (j : jobs G n v x) :
    (n : Int)-1 ≤ mass G (anchors G x v) (G.adj v) + internal G v := by
  let Z := fun i => zeros G x i ∧ i ≠ v
  let U := wideUsers G x v
  have z : noContact G x ≤ count Z + count (fun y => y = v) := by
    apply count_cover_le
    intro y h
    by_cases e : y = v
    · exact .inr e
    exact .inl ⟨h,e⟩
  rw [count_singleton] at z
  have occ := many_wide f.cap j.1 j.2.1
  have use : (n : Int)-1 ≤ (count Z : Int) + count U := by
    have := j.2.2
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
  · have off : ¬ U i := fun u => (wide_off u).2.2 zu.1
    have low : ¬ high G i := fun h =>
      Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap (active_zero f p done j.1 zu.1)) h
    simp only [keep,if_pos zu,if_neg off,Int.add_zero]
    apply pay (zero_adj f.cap j.1 j.2.1 zu.1 zu.2.symm) low
    intro n
    obtain ⟨_,y,h,a,e⟩ := zero_pair f.cap j.1 j.2.1 zu.1 zu.2.symm n
    exact ⟨y,⟨h,G.symm a⟩,G.symm e⟩
  by_cases u : U i
  · simp only [keep,if_neg zu,if_pos u,Int.zero_add]
    exact pay u.1.1 (wide_off u).1 (fun h => u.1.2.resolve_left h)
  by_cases b : Reduction.Bare G v i <;> simp [keep,b,zu,u] <;> split_ifs <;> omega


/-! When five or more common neighbours occur, at most four high
centres can charge this incidence. One extra unit therefore fits into
the budget. Three times the footprint then pays for at least six
units when the number of incidents reaches ten. -/

noncomputable def reward (G : Host) (v i : V) : Int :=
  excess G v i + if 5 ≤ into G (G.adj v) i then 1 else 0

noncomputable def paid (G : Host) (n : Nat) (v x i : V) : Int :=
  keep (jobs G n v x ∧ anchors G x v i) (reward G v i)

noncomputable def extra (G : Host) (v x : V) : Int :=
  keep (Pay.outsider G v x) (max 0 ((Pay.B G v x : Int) - 2))

theorem row (f : Facts G) (p : Partition G) (done : Complete G)
    (sharp : ∀ {v i}, (marked G).adj v i →
      into G (G.adj v) i + Reduction.bareDegree G i ≤ 9)
    (n : Nat) (hn : 10 ≤ n) (v x : V) :
    keep (jobs G n v x) (6 - 2 * internal G v) ≤
    Exterior41.total (paid G n v x) + 4 * extra G v x := by
  by_cases j : jobs G n v x
  · have inc : count (anchors G x v) ≤ Pay.B G v x :=
      count_mono fun y h => ⟨h.2,h.1⟩
    have bound : 3 * mass G (anchors G x v) (G.adj v) ≤
        2 * Exterior41.total (paid G n v x) + (count (anchors G x v) : Int)*8 := by
      unfold mass
      rw [← total_keep,← total_mul,← total_mul,← total_add]
      apply Exterior41.total_le
      intro i
      by_cases a : anchors G x v i
      · have edge := marked_anchor j.2.1 _ a
        have l := loss_nonneg f p edge
        have hi := sharp edge
        have q := degree_le f.free f.cap i
        simp only [paid,reward,keep,a,j,if_true,true_and,Loose.excess]
        unfold loss at *
        split <;> omega
      simp [paid,keep,a]
    have outside : Pay.outsider G v x := ⟨j.2.1.1.symm,fun h => j.2.1.2.1 (G.symm h)⟩
    have := footprint f p done n j
    rw [keep,if_pos j,extra,keep,if_pos outside]
    have pos : 0 ≤ internal G v := by unfold internal; have := highBare_le G v; omega
    omega
  have zero : Exterior41.total (paid G n v x) = 0 := by
    change Exterior41.total (fun y => paid G n v x y) = 0
    simp [paid,keep,j]
  rw [keep,if_neg j,zero,extra,keep]
  split <;> omega

end Erdos151.Order67.Master.PureSide.Wide
