import order67_lean.host38.Placement

/-! Exact projected Y vertex at the mixed point. The coordinates are in
the insertion order of System.table and Host.columns after projection. -/
namespace Erdos151.Order67.Host38
open Reduction Certificates Certificates.H38
open scoped Classical
noncomputable section

abbrev Terms := List (Nat × Int)

def pack : Terms → Nat
  | [] => 0
  | (i,a) :: ts => i + 1024 * (a + 1048576).toNat + 4294967296 * pack ts

def row (ts : Terms) (i : Nat) : Int :=
  sumBy (fun t => if t.1 = i then t.2 else 0) ts

/-- Source order is Y, balance, x, angle, toC, clip, s, link, root.
The zero-user cap at degree thirteen is proved by MixedRoot.no_zero. -/
def projected (G : Net) (y : V) : Terms :=
  [(2,1), (350,-(p G y : Int)), (5,((bareDegree G y - 9 : Nat) : Int)),
   (596,2 * (p G y : Int) * (d G y - 1)),
   (586,-2 * (count (users G y) : Int) + 2 * (count (zeros G y) : Int)),
   (359,4 * (count (users G y) : Int)), (217,p G y),
   (154,count (pureAnchors G y)), (557,direct mixed22.u mixed22.v)]

def reference : Terms :=
  [(2,1),(350,-4),(5,4),(596,96),(586,-52),(359,104),(217,4),(154,9),(557,605992)]

def code (G : Net) (y : V) := pack (projected G y)

variable {G : Net} {y : V}

theorem projection (r : MixedRoot G y) : projected G y = reference := by
  have h : (bareDegree G y : Int) = degree G y := pure_deg r.pure
  have b : bareDegree G y = 13 := by have := r.deg; omega
  have e : direct mixed22.u mixed22.v = 605992 := Root.coefficient.2.2.1
  unfold projected d
  rw [b, r.deg, r.anchors, r.no_zero, r.sizes.2.1, r.sizes.2.2.2, e]
  rfl

theorem column_eq (r : MixedRoot G y) : code G y = mixed22.witness := by
  rw [code, projection r]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- The check includes fixed zero-price rows and the objective at n. -/
theorem check_rows :
    (List.range 598).all (fun i =>
      decide (Sparse.bill (Sparse.unit i) 13 mixed22.witness = row reference i)) = true := by
  decide +kernel

theorem coordinates (r : MixedRoot G y) {i : Nat} (hi : i ≤ mixed22.n) :
    Sparse.bill (Sparse.unit i) 13 (code G y) = row (projected G y) i := by
  rw [column_eq r,projection r]
  have n : mixed22.n = 597 := by decide
  exact of_decide_eq_true (List.all_eq_true.mp check_rows i (List.mem_range.mpr (by omega)))

theorem objective (r : MixedRoot G y) :
    Sparse.bill (Sparse.unit mixed22.n) 13 (code G y) = 0 := by
  rw [coordinates r (Nat.le_refl _),projection r]
  decide +kernel

theorem scored (r : MixedRoot G y) : mixed22.score (code G y) = -290560 := by
  rw [column_eq r]
  exact mixed_attains.2

theorem covers_bill (ram : Ramsey11) (r : MixedRoot G y) (pl : Placement G) :
    sigma (G.adj y) (anchorBill G) ≤ Sparse.bill (Sparse.unit 557) 13 (code G y) := by
  obtain ⟨u,v⟩ := caps r pl
  obtain ⟨a,b⟩ := root557 ram r u v
  rw [column_eq r, Root.coefficient.2.2.2.1, ← b]
  exact a

theorem placement_key :
    (⟨38,29,28,33,28,1,2^101⟩ : Record) ∈ records ∧
    mixedPoint ∈ points ∧ mixedPoint = ⟨28,33,101,1,5,5,1378⟩ ∧
    mixed22.v = 510 ∧ mixed22.cap = 22 ∧ mixed22.eqs = 351 ∧ mixed22.n = 597 := by
  decide +kernel

end
end Erdos151.Order67.Host38
