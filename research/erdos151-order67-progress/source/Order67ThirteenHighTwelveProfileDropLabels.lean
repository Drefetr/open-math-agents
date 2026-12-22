import Order67ThirteenHighTwelveProfileDropScan

namespace Erdos151.Order67.RankTwelveProfile

def coverBits (cols : List (Nat × Nat)) : Bool :=
  (List.finRange 13).all fun i => cols.any fun c =>
    decide (c.1 < 13 ∧ c.2 &&& 7 = 7) && c.2.testBit i.val

def ThreeMarkGrades (p : Profile) : Prop :=
  p.marks=3 ∧ ∀ i : Fin 13, 8≤p.b i ∧ (p.d i+8=p.b i ↔ i.val<3)

instance (p : Profile) : Decidable (ThreeMarkGrades p) := by unfold ThreeMarkGrades; infer_instance

end Erdos151.Order67.RankTwelveProfile
