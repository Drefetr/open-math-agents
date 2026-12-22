import order67_lean.pathrank.Endpoints
import order67_lean.r13survival.Sieve

/-! The path projection uses words surviving a finite schedule, not only
spoke blocking at the centre. Any order or repetition of legal tests works. -/
namespace Erdos151.Order67.PathRank
open Reduction Exterior41 R13.Sieve

variable {Q : Host} {v : V} {g : Group} {m : Nat}

/-- This is the finite interface to forcing_paths. The uncoloured
positions refer only to the matrix and its numbering. -/
def Projection (a : Chart Q v g m) : Prop :=
  ∃ L : List (V × V), (∀ p ∈ L, Pair Q v p.1 p.2) ∧
    ∀ p ∈ g.paths, ∃ i j k : Fin g.rows.length, i ≠ k ∧
      (g.rows.get i).testBit j.val = true ∧ (g.rows.get j).testBit k.val = true ∧
      (∀ t : Fin g.rows.length, p.testBit t.val = true ↔ t = i ∨ t = j ∨ t = k) ∧
      ∀ c, run Q v L c → c (a.f i) (a.f j) = true ∨ c (a.f j) (a.f k) = true

theorem Projection.forces {a : Chart Q v g m} (proj : Projection a)
    (k4 : K4Free Q) (bad : ¬ Colourable Q) : Forces a := by
  obtain ⟨L,ok,test⟩ := proj
  intro p hp
  obtain ⟨i,j,k,ne,b,c,eq,forced⟩ := test p hp
  have ij := (a.row i j).mp b
  have jk := (a.row j k).mp c
  have ik : ¬ Q.adj (a.f i) (a.f k) := fun e =>
    k4 v _ _ _ (a.adj i) (a.adj j) (a.adj k) ⟨ij,jk,Q.symm e⟩
  have nv (t) : a.f t ≠ v := fun h => Q.loopless v (by exact (congrArg (Q.adj v) h).mp (a.adj t))
  have fail : ¬ Blue (minus Q v) (pathSet (a.f i) (a.f j) (a.f k)) := by
    rw [PathCore.blue_iff_red (H := minus Q v) (x := a.f i) (y := a.f j) (z := a.f k) ⟨ij,nv i,nv j⟩ ⟨jk,nv j,nv k⟩ (fun e => ik e.1)]
    rintro ⟨col,good,r,s⟩
    have actual : Actual Q v col := ⟨good.1,col,good,fun _ _ _ _ _ => rfl⟩
    have hit := forced col (actual_survive bad L ok col actual)
    simp [r,s] at hit
  refine ⟨_,_,_,⟨a.adj i,a.adj j,a.adj k,ij,jk,ik,fun h => ne (a.inj h),fail⟩,?_⟩
  intro t
  have inj (r) : a.f t = a.f r ↔ t = r := ⟨fun h => a.inj h,congrArg a.f⟩
  simp only [eq,pathSet,inj]

/-- The remaining catalogue obligation is before the path test. -/
def SeedAdmission (Q : Host) : Prop :=
  ∀ v, support Q v → degree Q v ≤ 9 →
    ∃ g ∈ book, ∃ m ∈ g.masks, ∃ a : Chart Q v g m, Projection a

theorem SeedAdmission.cover (adm : SeedAdmission Q) (k : K4Free Q)
    (bad : ¬ Colourable Q) : CatalogueCover Q := by
  intro v h d
  obtain ⟨g,hg,m,hm,a,p⟩ := adm v h d
  exact ⟨g,hg,m,hm,a,p.forces k bad⟩

#print axioms SeedAdmission.cover
end Erdos151.Order67.PathRank
