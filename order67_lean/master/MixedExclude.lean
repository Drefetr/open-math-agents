import order67_lean.master.MixedStep
import order67_lean.master.MixedTable
import order67_lean.master.MixedTop

/-! Elimination of the crossing-five branch at 34 highs by fourteen
successive improvements of the upper bound on the ambient width. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

namespace MixedPrice

theorem exclude (m : Model G) : False := by
  have a : Selection.width G ≤ 1380 := step m book1742 scan1742 (by decide) m.small
  have b : Selection.width G ≤ 1376 := step m book1380 scan1380 (by decide) a
  have c : Selection.width G ≤ 1372 := step m book1376 scan1376 (by decide) b
  have h1 : Selection.width G ≤ 1368 := step m book1372 scan1372 (by decide) c
  have h2 : Selection.width G ≤ 1364 := step m book1368 scan1368 (by decide) h1
  have h3 : Selection.width G ≤ 1360 := step m book1364 scan1364 (by decide) h2
  have h4 : Selection.width G ≤ 1356 := step m book1360 scan1360 (by decide) h3
  have h5 : Selection.width G ≤ 1352 := step m book1356 scan1356 (by decide) h4
  have h6 : Selection.width G ≤ 1344 := step m book1352 scan1352 (by decide) h5
  have h7 : Selection.width G ≤ 1332 := step m book1344 scan1344 (by decide) h6
  have h8 : Selection.width G ≤ 1312 := step m book1332 scan1332 (by decide) h7
  have h9 : Selection.width G ≤ 1264 := step m book1312 scan1312 (by decide) h8
  have h10 : Selection.width G ≤ 1096 := step m book1264 scan1264 (by decide) h9
  have h11 : Selection.width G ≤ -4 := step m book1096 scan1096 (by decide) h10
  have := (Selection.width_even G).1
  omega

end MixedPrice

theorem exclude_mixed34 (f : Facts G) (l : Lower) (tables : ShortTables)
    (stop : NoSigning G) (done : Complete G) (h : Reduction.highCount G = 34)
    (hp : cell G ∈ Prices34.points) (five : crossing G = 5) (sz : supportSize G = 32)
    (x : V) (hx : Selection.inactive G x) (dx : degree (marked G) x = 5)
    (others : ∀ v, ¬ active G v → v ≠ x → degree G v = Reduction.bareDegree G v) : False := by
  have opts : Prices34.points.all (fun p => decide (p.c = 5 → p.e = 18 ∧ p.d = 23)) = true :=
    by decide +kernel
  have td : crossing G = 5 → exc (J G) = 18 ∧ debt G = 23 :=
    of_decide_eq_true (List.all_eq_true.mp opts _ hp)
  obtain ⟨tight,dd⟩ := td five
  exact MixedPrice.exclude (MixedPrice.build f l tables stop done h tight dd five sz x hx dx others)

theorem exclude_cut_five32 (f : Facts G) (l : Lower) (tables : ShortTables)
    (stop : NoSigning G) (done : Complete G) (h : Reduction.highCount G = 34)
    (tight : exc (J G) = 18) (dd : debt G = 23) (five : crossing G = 5)
    (sz : supportSize G = 32) : False := by
  obtain ⟨x,off,dx,others⟩ := mixed34 f.free stop five
  have low : ¬ high G x := by
    intro high
    have z : count (Selection.inactive G) = 0 := by
      apply count_empty
      intro w lw
      have ne : w ≠ x := fun e => lw.2 (e.symm ▸ high)
      apply lw.2
      change 6 ≤ Reduction.bareDegree G w
      rw [← others w lw.1 ne]
      exact degree_ge f.free f.cap done w
    have := Across.inactive_count f.free f.cap
    omega
  exact MixedPrice.exclude (MixedPrice.build f l tables stop done h tight dd five sz x
    ⟨off,low⟩ dx others)

end Erdos151.Order67.Master
