import order67_lean.pathrank.Accounting

/-! The light graph of a witness is diamond-free. A triangle costs at
most one cross edge per remaining vertex, giving the sharp Mantel bound
at all orders other than three. -/
namespace Erdos151.Order67.PathRank
open Reduction Exterior41
open scoped Classical

variable {Q : Host} {P A S : Set67}

private theorem sector_mass (Q : Host) (a : ∀ i, A i → P i) (s : ∀ i, S i → P i)
    (dis : ∀ i, A i → ¬ S i) (cov : ∀ i, P i → A i ∨ S i)
    (d : ∀ i, A i → into Q S i ≤ 1) (three : count S = 3) :
    mass Q P P ≤ mass Q A A + 2 * count P := by
  have size := Nat.le_antisymm (count_cover_le cov) (count_disjoint_le a s dis)
  have small : mass Q S A ≤ (count A : Int) := by
    rw [mass_symm,← indicator]
    apply total_le
    intro i
    by_cases ai : A i
    · have := d i ai
      simp [keep,ai]; omega
    simp [keep,ai]
  have bound :
      mass Q P P ≤ mass Q A A + mass Q S A + (count A : Int) + (count S : Int)*2 := by
    unfold mass
    rw [← indicator,← total_keep,← total_add,← total_add,← total_add]
    apply total_le
    intro i
    have add : into Q P i ≤ into Q A i + into Q S i :=
      count_cover_le fun j e => (cov j e.1).imp (fun h => ⟨h,e.2⟩) (fun h => ⟨h,e.2⟩)
    by_cases pi : P i
    · rcases cov i pi with ai|si
      · have := d i ai
        simp [keep,pi,ai,dis i ai]; omega
      · have : into Q S i < count S := count_lt (fun _ t => t.1) si (fun t => Q.loopless i t.2)
        simp [keep,pi,si,show ¬ A i from fun ai => dis i ai si]; omega
    simp [keep,pi,show ¬ A i from fun h => pi (a i h),show ¬ S i from fun h => pi (s i h)]
  omega

private theorem sector {x y z : V} (diamond : LightDiamond Q)
    (light : ∀ i, P i → degree Q i = 8) (t : Tri (cut Q P) x y z) :
    ∃ A : Set67, (∀ i, A i → P i) ∧ count P = count A + 3 ∧
      mass Q P P ≤ mass Q A A + 2 * count P := by
  have px := t.1.2.1
  have py := t.2.1.2.1
  have pz := t.2.2.2.1
  obtain ⟨xy,yz,zx⟩ := t.mono (cut_sub ..)
  have nxy : x ≠ y := fun e => Q.loopless y (e ▸ xy)
  have nyz : y ≠ z := fun e => Q.loopless z (e ▸ yz)
  have nzx : z ≠ x := fun e => Q.loopless x (e ▸ zx)
  let S := pathSet x y z
  let A := fun i => P i ∧ ¬ S i
  have a (i) (hi : A i) := hi.1
  have s (i) (hi : S i) : P i := by rcases hi with rfl|rfl|rfl <;> assumption
  have dis (i) (hi : A i) := hi.2
  have cov (i) (pi : P i) : A i ∨ S i :=
    (Classical.em (S i)).symm.imp_left (fun g => ⟨pi,g⟩)
  have three : count S = 3 := by
    have eq (i : V) : keep (S i) 1 =
        keep (i = x) 1 + keep (i = y) 1 + keep (i = z) 1 := by
      by_cases ix : i = x
      · subst i; simp [S,pathSet,keep,nxy,nzx.symm]
      by_cases iy : i = y
      · subst i; simp [S,pathSet,keep,ix,nyz]
      simp [S,pathSet,keep,ix,iy]
    have h := total_congr eq
    rw [total_add,total_add,indicator,indicator,indicator,indicator,
      count_singleton,count_singleton,count_singleton] at h
    omega
  have size := Nat.le_antisymm (count_cover_le cov) (count_disjoint_le a s dis)
  refine ⟨A,a,by omega,sector_mass Q a s dis cov ?_ three⟩
  intro i ai
  have exy (ix : Q.adj i x) (iy : Q.adj i y) : False :=
    ai.2 (.inr (.inr (diamond x y i z (light _ px) (light _ py) (light _ ai.1)
      (light _ pz) xy (Q.symm ix) (Q.symm zx) (Q.symm iy) yz)))
  have eyz (iy : Q.adj i y) (iz : Q.adj i z) : False :=
    ai.2 (.inl (diamond y z i x (light _ py) (light _ pz) (light _ ai.1)
      (light _ px) yz (Q.symm iy) (Q.symm xy) (Q.symm iz) zx))
  have ezx (iz : Q.adj i z) (ix : Q.adj i x) : False :=
    ai.2 (.inr (.inl (diamond z x i y (light _ pz) (light _ px) (light _ ai.1)
      (light _ py) zx (Q.symm iz) (Q.symm yz) (Q.symm ix) xy)))
  by_cases ix : Q.adj i x
  · rw [← count_singleton x]
    apply count_mono
    intro j h
    rcases h.1 with rfl|rfl|rfl
    · rfl
    · exact (exy ix h.2).elim
    · exact (ezx h.2 ix).elim
  by_cases iy : Q.adj i y
  · rw [← count_singleton y]
    apply count_mono
    intro j h
    rcases h.1 with rfl|rfl|rfl
    · exact (ix h.2).elim
    · rfl
    · exact (eyz iy h.2).elim
  rw [← count_singleton z]
  exact count_mono fun j h => (h.1.resolve_left fun e => ix (e ▸ h.2)).resolve_left
    fun e => iy (e ▸ h.2)

private theorem complete_mass (Q : Host) (A : Set67) :
    mass Q A A ≤ (count A : Int)*((count A : Int)-1) := by
  rw [← total_keep]
  apply total_le
  intro i
  by_cases a : A i
  · have : into Q A i < count A := count_lt (fun _ t => t.1) a (fun t => Q.loopless i t.2)
    simp [keep,a]; omega
  simp [keep,a]

private theorem sharp_mass {P : Set67} (diamond : LightDiamond Q)
    (light : ∀ i, P i → degree Q i = 8) (lo : 4 ≤ count P) :
    2 * mass Q P P ≤ (count P : Int) * count P := by
  by_cases ex : ∃ x y z, Tri (cut Q P) x y z
  · obtain ⟨x,y,z,t⟩ := ex
    obtain ⟨A,sub,size,bd⟩ := sector diamond light t
    by_cases small : count A ≤ 3
    · have cap := complete_mass Q A
      have cases : count A = 1 ∨ count A = 2 ∨ count A = 3 := by omega
      rcases cases with h|h|h <;> rw [h] at size cap <;> rw [size] at bd ⊢ <;>
        simp at cap bd ⊢ <;> omega
    have prev := sharp_mass (P := A) diamond (fun i h => light i (sub i h)) (by omega)
    rw [size] at bd ⊢
    simp only [Int.natCast_add,Int.add_mul,Int.mul_add] at bd ⊢
    omega
  · have tf : ∀ i j t, ¬ Tri (cut Q P) i j t := fun i j t h => ex ⟨i,j,t,h⟩
    have bd := Weighted27.mantel tf P
    rw [mass_eq] at bd
    have eq : cut (cut Q P) P = cut Q P := Graph.ext (cut_sub ..) fun _ _ e => ⟨e,e.2⟩
    rw [eq,← mass_eq] at bd
    exact bd
termination_by count P
decreasing_by omega

theorem light_edges (diamond : LightDiamond Q) (light : ∀ i, P i → degree Q i = 8)
    (lo : 4 ≤ count P) : 4 * edges (cut Q P) ≤ (count P : Int) * count P := by
  have h := sharp_mass diamond light lo
  rw [mass_eq] at h
  omega

#print axioms light_edges
end Erdos151.Order67.PathRank
