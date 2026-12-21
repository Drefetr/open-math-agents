import order67_lean.master.Conflict37
import order67_lean.master.ConflictSwap37

/-! Each double, including one at a low anchor, has a user in
conflict with each zero. Count the users without choosing witnesses. -/
namespace Erdos151.Order67.Master.PureSide.Wide
open Reduction Exterior41 LowerPrices Busy35 Conflict37
open LowerPrices.Pure (zeros)
open scoped Classical
open private Pure.single Pure.bare_rev from order67_lean.lowerprices.Pure
variable {G : Host} {x v y z : V}

def wideUsers (G : Host) (x v : V) : Set67 :=
  fun z => blocks G x v z ∧ ∃ y, doubles G x y ∧ Pure.single G x y z

theorem wide_off (u : wideUsers G x v z) :
    ¬ high G z ∧ ¬ G.adj x z ∧ ¬ zeros G x z := by
  obtain ⟨_,y,dy,s⟩ := u
  exact ⟨s.1.2,s.1.1.2,fun h => h.2.2 ⟨y,dy.1,Pure.bare_rev s.2.2.2⟩⟩

private theorem blocker (cap : Cap G) (d : Reduction.bareDegree G x = 12)
    (hv : zeros G x v) (dy : doubles G x y) :
    ∃ u, Pure.single G x y u ∧ wideUsers G x v u := by
  apply Classical.byContradiction
  intro no
  let A := fun i => Reduction.Bare G x i ∧ i ≠ y
  have size : Reduction.bareDegree G x ≤ count A + count (fun t => t = y) := by
    apply count_cover_le
    intro i h
    by_cases eq : i = y
    · exact .inr eq
    exact .inl ⟨h,eq⟩
  rw [count_singleton] at size
  have bad := Conflict37.exchange cap (A := A) (U := Pure.single G x y) (Z := fun i => i = v)
    (x := x) (fun _ a => a.1) (single_ind (G := G) (x := x) (y := y) (fun _ s => s))
    (fun i j a b e => G.loopless _ ((show i = j from a.trans b.symm) ▸ e))
    (fun _ h => h.1.1.2) (by rintro _ rfl; exact hv.2.1)
    (by rintro _ rfl h; exact hv.2.2 ⟨y,dy.1,Pure.bare_rev h.2.2.2⟩)
    (fun _ s _ a e => a.2 (single_only s a.1.1 e))
    (by rintro _ rfl i a e; exact hv.2.2 ⟨i,a.1,Pure.bare_rev e⟩)
    (by rintro _ rfl u s e; exact no ⟨u,s,e,y,dy,s⟩)
  rw [count_singleton,dy.2] at bad
  omega

private theorem transfer {T : Set67}
    (hit : ∀ y, doubles G x y → ∃ u, Pure.single G x y u ∧ T u) :
    count (doubles G x) ≤ count T := by
  let C := fun y z => doubles G x y ∧ Pure.single G x y z ∧ T z
  have left (y : V) : keep (doubles G x y) 1 ≤
      Exterior41.total (fun z => keep (C y z) 1) := by
    rw [indicator]
    by_cases h : doubles G x y
    · obtain ⟨u,s,e⟩ := hit y h
      have le : count (fun z => z = u) ≤ count (C y) := count_mono fun _ r =>
        r.symm ▸ ⟨h,s,e⟩
      rw [count_singleton] at le
      rw [keep,if_pos h]
      omega
    simp [keep,h]
  have right (z : V) : Exterior41.total (fun y => keep (C y z) 1) ≤ keep (T z) 1 := by
    rw [indicator]
    by_cases e : ∃ y, C y z
    · obtain ⟨y,_,s,h⟩ := e
      have le : count (fun y => C y z) ≤ Pay.B G x z := count_mono fun _ t => t.2.1.2.2
      rw [s.2.1] at le
      rw [keep,if_pos h]
      exact Int.ofNat_le.mpr le
    have nil : count (fun y => C y z) = 0 := count_empty fun y t => e ⟨y,t⟩
    rw [nil,keep]
    split <;> omega
  have lo := total_le left
  have hi := total_le right
  rw [indicator,transpose] at lo
  rw [indicator] at hi
  exact Int.ofNat_le.mp (Int.le_trans lo hi)

theorem many_wide (cap : Cap G) (d : Reduction.bareDegree G x = 12) (hv : zeros G x v) :
    count (doubles G x) ≤ count (wideUsers G x v) :=
  transfer fun _ h => blocker cap d hv h

end Erdos151.Order67.Master.PureSide.Wide
