import order67_lean.pathrank.SeedSlack
import order67_lean.pathrank.Pivot
import order67_lean.pathrank.Accounting

/-! Extract two induced light-degree restrictions directly from the
pre-order-filter book. Neither proof assumes that any path has passed. -/
namespace Erdos151.Order67.PathRank
open Reduction Exterior41
open scoped Classical

private def pop8 (a : Nat) := (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*a)) &&& 15

set_option maxRecDepth 2048 in
private theorem pop8_eq : ∀ a : Fin 256, pop8 a.val = bits 8 a.val := by decide +kernel

def lights (d m a : Nat) :=
  let x := (a &&& (m ^^^ (2^d-1))) % 2^d
  if d = 8 then pop8 x else bits d x

theorem lights_eq (d m a : Nat) : lights d m a =
    ((List.finRange d).countP fun t => a.testBit t.val && !(m.testBit t.val)) := by
  have aux (x : Nat) : x % 2^8 < 256 := Nat.mod_lt _ (by decide)
  have fast (x : Nat) : (if d = 8 then pop8 (x%2^d) else bits d (x%2^d)) = bits d (x%2^d) := by
    split
    · subst d; exact pop8_eq ⟨_,aux x⟩
    · rfl
  simp only [lights, fast]
  unfold bits
  apply List.countP_congr
  intro i _
  simp [Nat.testBit_mod_two_pow,i.isLt,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]

def Group.localOK (g : Group) (m : Nat) : Bool :=
  (List.finRange g.rows.length).all fun i =>
    if m.testBit i.val then
      (List.finRange g.rows.length).all fun j =>
        (i == j) || !m.testBit j.val ||
          decide (lights g.rows.length m (g.rows.get i &&& g.rows.get j) ≤ 2)
    else decide (lights g.rows.length m (g.rows.get i) ≤ 1)

def Group.lightCheck (g : Group) := g.rows.length != 8 || g.masks.all g.localOK

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checked_light : book.all Group.lightCheck = true := by decide +kernel

variable {Q : Host} {v : V} {g : Group} {m : Nat}

private theorem projection (a : Chart Q v g m) (lo : MinEight Q)
    (P : Set67) (b : Nat) (eq : ∀ t : Fin g.rows.length, b.testBit t.val = true ↔ P (a.f t)) :
    lights g.rows.length m b =
      count (fun t => Q.adj v t ∧ P t ∧ degree Q t = 8) := by
  rw [lights_eq]
  rw [List.countP_eq_length_filter, ← List.length_map (f := a.f)]
  apply List.Perm.length_eq
  apply a.perm _ _ (fun _ h => h.1)
  intro t
  have d := lo _ ⟨v,Q.symm (a.adj t)⟩
  simp only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,eq,a.adj,a.heavy,true_and]
  have he : ¬ 9 ≤ degree Q (a.f t) ↔ degree Q (a.f t) = 8 := by omega
  rw [he]

private theorem check_at {X : Set67} (a : Chart Q v g m X) (hg : g ∈ book) (hm : m ∈ g.masks)
    (d : degree Q v = 8) : g.localOK m = true := by
  have t := List.all_eq_true.mp checked_light g hg
  simp [Group.lightCheck,a.size,d] at t
  exact t _ hm

/-- No restoration at a prescribed position is needed for this deduction. -/
theorem RawCover.outsideDiamond {X : Set67} (cov : RawCover Q X)
    (lo : ∀ w, outsideSet Q X w → 8 ≤ degree Q w) : OutsideDiamond Q X := by
  intro w u j t ow ou oj ot dw du dj dt wu wj wt uj ut
  obtain ⟨g,hg,m,hm,⟨a⟩⟩ := cov w ⟨⟨_,wu⟩,ow⟩ (by omega)
  obtain ⟨i,rfl⟩ := a.onto u wu
  have h := List.all_eq_true.mp (check_at a hg hm dw) i (List.mem_finRange i)
  have off : m.testBit i.val = false := by
    rw [← Bool.not_eq_true,a.mark lo]
    exact fun n => n ⟨ou,du⟩
  simp only [off,Bool.false_eq_true,if_false,decide_eq_true_eq] at h
  let P := fun z => Q.adj w z ∧ Q.adj (a.f i) z ∧ outsideLight Q X z
  have proj : lights g.rows.length m (g.rows.get i) = count P := by
    rw [lights_eq,List.countP_eq_length_filter, ← List.length_map (f := a.f)]
    apply List.Perm.length_eq
    apply a.perm _ _ (fun _ t => t.1)
    intro r
    simp only [P,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,a.adj,a.row,
      a.mark lo,Classical.not_not,true_and]
  rw [proj] at h
  apply Classical.byContradiction
  intro ne
  have two := count_disjoint_le (S := fun x => x = j) (T := fun x => x = t) (U := P)
    (fun _ e => e.symm ▸ ⟨wj,uj,oj,dj⟩) (fun _ e => e.symm ▸ ⟨wt,ut,ot,dt⟩)
    (fun _ e f => ne (e.symm.trans f))
  rw [count_singleton,count_singleton] at two
  omega

theorem CatalogueCover.diamond (cov : CatalogueCover Q) (lo : MinEight Q) :
    LightDiamond Q := fun w i j t =>
  cov.raw.outsideDiamond (fun x h => lo x h.1) w i j t id id id id

theorem CatalogueCover.pair (cov : CatalogueCover Q) (lo : MinEight Q) :
    ∀ w i j, degree Q w = 8 → 9 ≤ degree Q i → 9 ≤ degree Q j → i ≠ j →
      Q.adj w i → Q.adj w j →
      count (fun t => Q.adj w t ∧ Q.adj i t ∧ Q.adj j t ∧ degree Q t = 8) ≤ 2 := by
  intro w x y dw dx dy ne wx wy
  obtain ⟨g,hg,m,hm,a,_⟩ := cov w ⟨_,wx⟩ (by omega)
  obtain ⟨i,rfl⟩ := a.onto x wx
  obtain ⟨j,rfl⟩ := a.onto y wy
  have h := List.all_eq_true.mp (check_at a hg hm dw) i (List.mem_finRange i)
  have mi := (a.heavy i).mpr dx
  have mj := (a.heavy j).mpr dy
  simp only [mi,if_true] at h
  have bound := List.all_eq_true.mp h j (List.mem_finRange j)
  have ne' : i ≠ j := fun e => ne (congrArg a.f e)
  simp [ne',mj] at bound
  have eq := projection a lo (fun t => Q.adj (a.f i) t ∧ Q.adj (a.f j) t)
    (g.rows.get i &&& g.rows.get j) (fun t => by
      simp only [Nat.testBit_and,Bool.and_eq_true,a.row])
  have h2 := Nat.le_trans (Nat.le_of_eq eq.symm) bound
  simpa only [and_assoc] using h2

#print axioms checked_light
#print axioms CatalogueCover.diamond
#print axioms CatalogueCover.pair
end Erdos151.Order67.PathRank
