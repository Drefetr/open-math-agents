import order67_lean.failure65.Project
import order67_lean.failure65.Charge

/-! The final affordable mask. Two nonlight rows force zero common
prescribed neighbours in opposite directions from the light row. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41

/-- Three local obligations on the incident stars. The two positions in
the third obligation need only be adjacent to their root. These fields
make no assumption that the signatures determine the whole links. -/
structure ReverseLaw (K : Host) (X : Set67) : Prop where
  one : ∀ v, free K X v → degree K v = 9 →
    profile K X v = (sig 4477199927680392 505 1 : Int) →
    ∀ u, free K X u → K.adj v u → tripleTag K X v u = tag true 3 1 →
      common K X v u = 0
  nine : ∀ v, free K X v → degree K v = 9 →
    profile K X v = (sig 4477199927680392 505 9 : Int) →
    ∀ u, free K X u → K.adj v u → tripleTag K X v u = tag true 2 0 →
      common K X v u = 0
  four : ∀ v, free K X v → degree K v = 8 →
    profile K X v = (sig 4477199927680392 505 4 : Int) →
    ∀ i j, free K X i → free K X j → K.adj v i → K.adj v j →
      tripleTag K X v i = tag false 3 1 → tripleTag K X v j = tag false 2 0 →
      common K X v i = 0 → common K X v j = 0 → False

/-- All three applications use the same map to the same induced W and
the same light mask. The contact budget forces degree nine at 1 and 9. -/
theorem last {K : Host} {X : Set67} {f : Fin 11 → V}
    (m : Critical K X) (s : Closed K X) (reverse : ReverseLaw K X)
    (inj : ∀ i j, f i = f j → i = j)
    (ran : ∀ v, free K X v ↔ ∃ i, f i = v)
    (link : ∀ i j, K.adj (f i) (f j) ↔ arc 4477199927680392 i j)
    (lampsEq : mask (lamps K f) = 505) (le : mass K (free K X) X ≤ 28) : False := by
  have hv (i) : free K X (f i) := (ran _).mpr ⟨i,rfl⟩
  have bits : lamps K f = fun i => (505 : Nat).testBit i.val := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [← mask_bit (lamps K f) i,lampsEq]
  have tight : mass K (free K X) X ≤ (bill (width 4477199927680392) (lamps K f) : Int) := by
    rw [bits]
    exact Int.le_trans le (by decide +kernel)
  have d1 := charge_exact m s inj ran link tight 1 (by rw [bits]; decide) (by decide +kernel)
  have d9 := charge_exact m s inj ran link tight 9 (by rw [bits]; decide) (by decide +kernel)
  have d4 : degree K (f 4) = 8 := (lamp_iff K f 4).mp (by rw [bits]; decide)
  obtain ⟨profiles,tags⟩ := project inj ran link
  rw [lampsEq] at profiles tags
  have a := (link 4 1).mpr (by decide)
  have b := (link 4 9).mpr (by decide)
  have u := reverse.one _ (hv 1) d1 (profiles 1) _ (hv 4) (K.symm a)
    ((tags 1 4).trans (by decide +kernel))
  have w := reverse.nine _ (hv 9) d9 (profiles 9) _ (hv 4) (K.symm b)
    ((tags 9 4).trans (by decide +kernel))
  exact reverse.four _ (hv 4) d4 (profiles 4) _ _ (hv 1) (hv 9) a b
    ((tags 4 1).trans (by decide +kernel)) ((tags 4 9).trans (by decide +kernel))
    ((common_symm ..).trans u) ((common_symm ..).trans w)

end Erdos151.Order67.Failure
