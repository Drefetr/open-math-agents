import Prescription.Sixty

/-!
# Failed blue prescriptions on up to twelve positions

At fewer than sixty edges the initial minimal failure has order at
most 23 even for a twelve-position prescription. The extra observation
is that no supported prescribed position can have degree one.
-/
namespace Erdos151.Prescription

open Order67 Order67.Reduction Order67.Exterior41 Order67.Failure
open scoped Classical

variable {K : Host} {X : Set67}

theorem two_at_support (m : Critical K X) {x : V} (hx : support K x) :
    2 ≤ degree K x := by
  obtain ⟨y,xy⟩ := hx
  have old := m.minimal (minus K x) (cut_sub ..) (fun rev => (rev xy).2.1 rfl)
  apply Classical.byContradiction
  intro low
  apply m.bad
  refine restore_prescribed old (fun _ => true) ?_ (fun _ _ _ => rfl)
  intro i j xi xj ij
  have lt := count_lt (S := fun u => u = i) (T := K.adj x)
    (fun _ h => h.symm ▸ xi) xj (fun h => K.loopless i (h ▸ ij))
  rw [count_singleton] at lt
  unfold degree at low
  omega

theorem order_of_failure (m : Critical K X) (size : count X ≤ 12) (small : edges K < 60) :
    order K ≤ 23 := by
  have occupied : 2 * (count (inside K X) : Int) ≤ volume K X := by
    rw [Int.mul_comm,← total_keep]
    apply total_le
    intro v
    by_cases h : inside K X v
    · simpa [keep,h,h.2] using (show (2 : Int) ≤ degree K v from
        Int.ofNat_le.mpr (two_at_support m h.1))
    simp [keep,h]
    split <;> omega
  have outside : 8 * (count (free K X) : Int) ≤ volume K (free K X) := by
    rw [Int.mul_comm,← total_keep]
    apply total_le
    intro v
    by_cases h : free K X v
    · simpa [keep,h] using (show (8 : Int) ≤ degree K v from Int.ofNat_le.mpr (m.eight h))
    simp [keep,h]
  have := support_partition K X
  have := degree_sum K X
  have : count (inside K X) ≤ count X := count_mono fun _ t => t.2
  omega

theorem sixty_twelve (m : Critical K X) (size : count X ≤ 12) : 60 ≤ edges K := by
  apply Classical.byContradiction
  intro notMany
  have few : edges K < 60 := by omega
  have t : count (inside K X) ≤ count X := count_mono fun _ a => a.2
  obtain ⟨J,Y,le,s,stop⟩ := reduce_small (K := K) (X := inside K X)
    ⟨m.trim,by omega,order_of_failure m size few,by omega,fun _ a => a.1⟩
  by_cases little : count (free J Y) ≤ 10
  · exact s.bad (ten_blue s.four s.triangle s.few s.size little)
  have closed := stop.resolve_left little
  have := edge_mono le
  have := s.toCritical.budget
  have := closed.total_contacts
  have := four_edges s.four s.triangle s.bad closed
  exact s.toCritical.four_boundary closed (by omega) (by omega)

end Erdos151.Prescription
