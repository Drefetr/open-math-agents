import FourthBand

/-! On a profile with a whole third deletion, the fourth-deletion
    screen only needs a gap in five cumulative score masses. A mass at
    most three is exhausted by the prefix, including every subcount. -/
namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial LiveCell

variable {D : ℤ} {L : Profile} {z : CutRow} {v w t : State} {g : ℤ}

def Gap (D : ℤ) (L : Profile) (g : ℤ) :=
  ws L (bandWeight g) ≤ 3*D ∨ 4*D ≤ ws L (bandWeight g)

def FiveGaps (D : ℤ) (L : Profile) :=
  Gap D L 2 ∧ Gap D L 3 ∧ Gap D L 4 ∧ Gap D L 5 ∧ Gap D L 6

private theorem gap {i : ℕ} (pos : 0 < D) (p : Clip D (ws L (bandWeight g)) i) : Gap D L g := by
  by_cases h : i < 4
  · left
    rw [p.2 h,mul_comm]
    exact mul_le_mul_of_nonneg_right (by omega) pos.le
  · right
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by omega : (4:ℤ) ≤ i) pos.le).trans p.1

theorem necessary (pos : 0 < D) (u : fourthUnit D L z v w t) : FiveGaps D L := by
  obtain ⟨_,b⟩ := toBand u
  exact ⟨gap pos b.two,gap pos b.three,gap pos b.four,gap pos b.five,gap pos b.six⟩

private theorem band_eq : bandWeight g = observe (high g) := by
  funext y
  unfold observe high State.score bandWeight
  split <;> rfl

theorem saturated (u : thirdUnit D L z v w) (small : ws L (bandWeight g) ≤ 3*D) :
    ws L (observe (high g)) = D*(tally (high g) (prior z v w):ℤ) := by
  by_cases lo : w.score-26 < g
  · apply exact_sub (p:=fun i => w.score < i.score) (fun i h => by unfold high at h; omega)
      (reserve_three u)
    have eq : observe (fun i => w.score < i.score) = above w := by
      funext y
      unfold observe above State.score
      split <;> rfl
    rw [eq,u.2.2.2]
    unfold Third.higher initial State.score
    by_cases a : 3*w.e+2*w.B < 3*v.e+2*v.B <;>
      by_cases b : 3*w.e+2*w.B < 3*z.excess+2*z.b <;>
        simp [tally,prior,a,b]
  · have ord := u.2.1.1
    have cap := u.1.2.1.2.2
    have a : high g w := not_lt.mp lo
    have b : high g v := by unfold high; omega
    have c : high g ⟨z,z.excess,z.b⟩ := by change g ≤ initial z-26; omega
    refine le_antisymm ?_ (reserve_three u _)
    rw [← band_eq]
    simpa [tally,prior,a,b,c,mul_comm] using small

private noncomputable def slot (D : ℤ) (L : Profile) (xs : List State) (g : ℤ) :=
  if ws L (bandWeight g) ≤ 3*D then tally (high g) xs else 4

private theorem bound (u : thirdUnit D L z v w) (p : Gap D L g) :
    Clip D (ws L (bandWeight g)) (slot D L (prior z v w) g) := by
  unfold slot
  split
  · rename_i h
    rw [band_eq,saturated u h]
    exact ⟨le_rfl,fun _ => rfl⟩
  · exact ⟨by rw [mul_comm]; exact p.resolve_left (by assumption),by omega⟩

private theorem mono (D : ℤ) (L : Profile) (xs : List State) {g j : ℤ}
    (len : xs.length ≤ 4) (le : g ≤ j) : slot D L xs j ≤ slot D L xs g := by
  have less : ws L (bandWeight j) ≤ ws L (bandWeight g) := by
    apply Seven.ws_mono
    intro y _
    unfold bandWeight
    split
    · rename_i h
      rw [if_pos ⟨h.1,le.trans h.2⟩]
    · split <;> decide
  unfold slot
  split <;> split
  · have := cancel (xs:=xs) (p:=high g) (q:=high j) (fun _ h => le.trans h)
    omega
  · exact (List.length_filter_le _ _).trans len
  · omega
  · exact le_rfl

theorem ofGaps (u : thirdUnit D L z v w) (gaps : FiveGaps D L) : ∃ i, Band D L i := by
  let xs := prior z v w
  let n := slot D L xs
  have len : xs.length ≤ 4 := by simp [xs,prior]
  have size : n 2 ≤ 4 := by
    unfold n slot
    split
    · exact (List.length_filter_le _ _).trans len
    · exact le_rfl
  have sub : tally wide xs ≤ n 4 := by
    unfold n slot
    split
    · have := cancel (xs:=xs) (p:=high 4) (q:=wide) (fun _ h => h.2)
      omega
    · exact (List.length_filter_le _ _).trans len
  obtain ⟨a,b,c,d,e⟩ := gaps
  refine ⟨⟨n 2,n 3,n 4,n 5,n 6,tally wide xs⟩,
    ⟨size,mono D L xs len (by decide),mono D L xs len (by decide),
      mono D L xs len (by decide),mono D L xs len (by decide),sub⟩,
    bound u a,bound u b,bound u c,bound u d,bound u e,?_⟩
  intro lt
  have h : ws L (bandWeight 4) ≤ 3*D := by
    change n 4 < 4 at lt
    unfold n slot at lt
    split at lt <;> first | assumption | omega
  have eq : wideWeight = observe wide := by
    funext y
    unfold wideWeight observe wide high State.score
    split <;> rfl
  rw [eq]
  exact exact_sub (p:=high 4) (q:=wide) (fun _ h => h.2) (reserve_three u) (saturated u h)

#print axioms necessary
#print axioms saturated
#print axioms ofGaps
end Erdos151.Cap21.Limit.StepFour
