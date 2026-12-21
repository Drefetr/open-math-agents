import order67_lean.master.PrivRup
import order67_lean.master.NineCost22
import order67_lean.master.SmallPrice20Chart

/-! Label each link with the mask of its actual vertices of degree at
least ten. The same numbering is used for common-neighbour counts. -/
namespace Erdos151.Order67.Master.Price22
open Reduction Exterior41 PathRank
open scoped Classical
variable {Q : Host} {x : V} {g : Group} {m t : Nat}

def NineBound (Q : Host) : Prop :=
  ∀ {x : V} {g : Group} {m t : Nat}, degree Q x = 9 → g ∈ book → m ∈ g.masks →
    ∀ c : Chart Q x g m, g.accept m = true → PriceSmall.valid g m = true →
      t &&& m = t → (∀ i, t.testBit i.val = true ↔ 10 ≤ degree Q (c.f i)) →
      cost g m t ≤ 120 + 24*(bits g.rows.length t : Int) +
        (if ∃ i, 11 ≤ degree Q (c.f i) then (61 : Int) else 0)

theorem chooseMask (c : Chart Q x g m) :
    ∃ t : Nat, t < 2^g.rows.length ∧ t &&& m = t ∧
      ∀ i : Fin g.rows.length, t.testBit i.val = true ↔ 10 ≤ degree Q (c.f i) := by
  let L := ((List.finRange g.rows.length).filter (fun i => decide (10 ≤ degree Q (c.f i)))).map Fin.val
  let t := Priv.mask L % 2^g.rows.length
  have mask (i : Fin g.rows.length) : t.testBit i.val = true ↔ 10 ≤ degree Q (c.f i) := by
    simp only [t,Nat.testBit_mod_two_pow,i.isLt,decide_true,Bool.true_and,Priv.occurs,
      L,List.mem_map,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
    exact ⟨fun ⟨j,h,e⟩ => Fin.ext e ▸ h,fun h => ⟨i,h,rfl⟩⟩
  refine ⟨t,Nat.mod_lt _ (by exact Nat.pow_pos (by decide)),?_,mask⟩
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases h : j < g.rows.length
  · let i : Fin g.rows.length := ⟨j,h⟩
    change (t.testBit i.val && m.testBit i.val) = t.testBit i.val
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,mask,c.heavy]
    omega
  simp [t,Nat.testBit_mod_two_pow,h]

theorem jointMask (c : Chart Q x g m)
    (mask : ∀ i : Fin g.rows.length, t.testBit i.val = true ↔ 10 ≤ degree Q (c.f i))
    (i : Fin g.rows.length) :
    bits g.rows.length (g.rows.get i &&& t) = joint Q x (c.f i) (fun z => 10 ≤ degree Q z) := by
  unfold bits
  rw [List.countP_eq_length_filter,← List.length_map (f := c.f)]
  apply List.Perm.length_eq
  apply c.perm _ _ (fun _ h => h.1)
  intro j
  simp only [Nat.testBit_and,Bool.and_eq_true,c.row,mask,c.adj,true_and]

theorem manyMask (c : Chart Q x g m)
    (mask : ∀ i : Fin g.rows.length, t.testBit i.val = true ↔ 10 ≤ degree Q (c.f i)) :
    bits g.rows.length t = count (fun i => Q.adj x i ∧ 10 ≤ degree Q i) := by
  unfold bits
  rw [List.countP_eq_length_filter,← List.length_map (f := c.f)]
  apply List.Perm.length_eq
  apply c.perm _ _ (fun _ h => h.1)
  intro j
  simp only [mask,c.adj,true_and]

end Erdos151.Order67.Master.Price22
