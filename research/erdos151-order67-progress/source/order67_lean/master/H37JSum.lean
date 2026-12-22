import order67_lean.master.H37Anchors
import order67_lean.master.ConflictBare37

/-! An anchor touching a zero loses one singleton slot. When it is
the unique common anchor of two zeros it loses both slots. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices
open LowerPrices.Pure (zeros)
open scoped Classical
open private Pure.single Pure.single_bound from order67_lean.lowerprices.Pure
open private pack card_pair from order67_lean.master.PureTwelve
variable {G : Host} {x a b y : V}

noncomputable def vacancy (G : Host) (x y : V) : Int :=
  keep (anchor G x y) (2 - (count (Pure.single G x y) : Int))

theorem spare (f : Facts G) (d : Reduction.bareDegree G x = 12) (y : V) :
    0 ≤ vacancy G x y := by
  unfold vacancy keep
  split
  · next h =>
    have := (Pure.single_bound f.cap h.1).1
    omega
  decide

theorem payZero (f : Facts G) (d : Reduction.bareDegree G x = 12) (s : anchor G x y)
    (ha : zeros G x a) (ya : G.adj y a) : 1 ≤ vacancy G x y := by
  have q := pack (T := fun i => i = a) f.free f.cap d s.1
    (by rintro _ rfl; exact ha) (by rintro _ rfl; exact ya)
    (by rintro _ _ _ _ _ rfl rfl t; exact G.loopless _ t.2.1)
  rw [count_singleton] at q
  change count (Pure.single G x y) + _ ≤ 2 at q
  rw [vacancy,keep,if_pos s]
  omega

theorem payPair (f : Facts G) (d : Reduction.bareDegree G x = 12) (s : anchor G x y)
    (ha : zeros G x a) (hb : zeros G x b) (n : a ≠ b)
    (ya : G.adj y a) (yb : G.adj y b)
    (unique : ¬ ∃ i, Reduction.Bare G x i ∧ i ≠ y ∧ G.adj i a ∧ G.adj i b) :
    2 ≤ vacancy G x y := by
  have q := pack (T := fun i => i = a ∨ i = b) f.free f.cap d s.1
    (by rintro _ (rfl|rfl); exact ha; exact hb)
    (by rintro _ (rfl|rfl); exact ya; exact yb)
    (by
      rintro i hi ne _ _ (rfl|rfl) (rfl|rfl) t
      · exact G.loopless _ t.2.1
      · exact unique ⟨i,hi,ne,t.1,G.symm t.2.2⟩
      · exact unique ⟨i,hi,ne,G.symm t.2.2,t.1⟩
      · exact G.loopless _ t.2.1)
  change count (Pure.single G x y) + _ ≤ 2 at q
  have := Nat.le_trans (Nat.add_le_add_left (card_pair a b n) _) q
  rw [vacancy,keep,if_pos s]
  omega

theorem low_anchor (f : Facts G) (p : Spend37.Exterior G) (done : Complete G) (x : V) :
    count (anchor G x) ≤ Selection.r G x := by
  apply count_mono
  intro y a
  refine ⟨?_,a.1⟩
  by_contra off
  exact a.2 (by unfold high; rw [← p.pure y off];exact degree_ge f.free f.cap done y)

theorem j_vacancy (f : Facts G) (p : Spend37.Exterior G) (done : Complete G) (x : V) :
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

end Erdos151.Order67.Master.Conflict37
