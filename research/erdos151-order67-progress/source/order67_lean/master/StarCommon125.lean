import order67_lean.master.StarAntichain

/-! At a centre with at most three neighbours in a specified class,
two adjacent light neighbours cannot both have two common contacts
in that class. Sum the signs over the two directions of each light
edge. At the remaining centres the local degree bound pays for at
most two positive directions per light neighbour. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank
open scoped Classical
variable {Q : Host} {x y z : V} {A : Set67}

def lightFee (p q : Nat) : Int :=
  if 2 ≤ q then p else -(p:Int)

private theorem disjoint_joint (k : K4Free Q) (xy : Q.adj x y)
    (xz : Q.adj x z) (yz : Q.adj y z) (A : Set67) :
    joint Q x y A + joint Q x z A ≤ count (fun w => Q.adj x w ∧ A w) :=
  count_disjoint_le (fun _ h => ⟨h.1,h.2.2⟩) (fun _ h => ⟨h.1,h.2.2⟩)
    (fun w p q => k x y z w xy xz p.1 ⟨yz,q.2.1,Q.symm p.2.1⟩)

private noncomputable def charge (Q : Host) (x : V) (A : Set67) (y z : V) : Int :=
  keep (Q.adj x y ∧ degree Q y = 8 ∧ Q.adj x z ∧ Q.adj y z ∧ degree Q z = 8)
    (if 2 ≤ joint Q x y A then 1 else -1)

private theorem directed (k : K4Free Q) (few : count (fun w => Q.adj x w ∧ A w) ≤ 3)
    (y z : V) : charge Q x A y z + charge Q x A z y ≤ 0 := by
  by_cases h : Q.adj x y ∧ degree Q y = 8 ∧ Q.adj x z ∧ Q.adj y z ∧ degree Q z = 8
  · obtain ⟨xy,dy,xz,yz,dz⟩ := h
    have := disjoint_joint k xy xz yz A
    simp only [charge,keep,xy,dy,xz,yz,Q.symm yz,dz,and_self,if_true]
    split <;> split <;> omega
  have g : ¬(Q.adj x z ∧ degree Q z = 8 ∧ Q.adj x y ∧ Q.adj z y ∧ degree Q y = 8) :=
    fun ⟨xz,dz,xy,zy,dy⟩ => h ⟨xy,dy,xz,Q.symm zy,dz⟩
  simp [charge,keep,h,g]

private theorem bounded (k : K4Free Q) (m : Minimal Q)
    (off : ∀ i, degree Q i = 8 → ¬ A i)
    (xy : Q.adj x y) (dy : degree Q y = 8) :
    lightFee (joint Q x y (fun i => degree Q i = 8)) (joint Q x y A) ≤ 2 := by
  have lim := link_gap k m xy
  have bound : joint Q x y (fun i => degree Q i = 8) + joint Q x y A ≤ into Q (Q.adj x) y :=
    count_disjoint_le (fun _ h => ⟨h.1,h.2.1⟩) (fun _ h => ⟨h.1,h.2.1⟩)
      (fun i p q => off i p.2.2 q.2.2)
  unfold lightFee
  split <;> omega

theorem light_common (k : K4Free Q) (m : Minimal Q) (x : V) (A : Set67)
    (off : ∀ i, degree Q i = 8 → ¬ A i) :
    neighbours Q (fun y => keep (degree Q y = 8)
      (lightFee (joint Q x y (fun i => degree Q i = 8)) (joint Q x y A))) x ≤
      (if 4 ≤ count (fun y => Q.adj x y ∧ A y) then
        2 * (count (fun y => Q.adj x y ∧ degree Q y = 8):Int) else 0) := by
  split
  · rw [Int.mul_comm,←total_keep]
    apply total_le
    intro y
    by_cases xy : Q.adj x y
    · by_cases dy : degree Q y = 8
      · simpa only [keep,xy,dy,and_self,if_true] using bounded k m off xy dy
      simp [xy,dy,keep]
    simp [xy,keep]
  rename_i few
  have eq (y : V) : keep (Q.adj x y) (keep (degree Q y = 8)
      (lightFee (joint Q x y (fun i => degree Q i = 8)) (joint Q x y A))) =
      total (fun z => charge Q x A y z) := by
    by_cases xy : Q.adj x y
    · by_cases dy : degree Q y = 8
      · have collect : total (fun z => charge Q x A y z) =
            (joint Q x y (fun i => degree Q i = 8):Int) * (if 2 ≤ joint Q x y A then 1 else -1) := by
          change _ = (count (fun i => Q.adj x i ∧ Q.adj y i ∧ degree Q i = 8):Int)*_
          rw [←total_keep]
          apply total_congr
          intro z
          simp only [charge,xy,dy,true_and]
        rw [collect]
        simp only [keep,xy,dy,if_true,lightFee]
        split <;> simp
      simp [charge,keep,dy]
    simp [charge,keep,xy]
  simp only [neighbours,eq]
  have h := total_le (fun y => total_le (directed k (Nat.le_of_not_lt few) y))
  simp only [total_add,total_zero] at h
  rw [←transpose (charge Q x A)] at h
  change total (fun y => total (charge Q x A y)) ≤ 0
  omega

end Erdos151.Order67.Master.SmallStar
