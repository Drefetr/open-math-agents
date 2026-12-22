import order67_lean.host38.Charge

/-! Width caps from Lean 03 counts. The Hall input is only for the initial
bare cap. No equality of induced marks with an individual witness is used. -/
namespace Erdos151.Order67.Host38
open Reduction Certificates Certificates.H38
open scoped Classical
noncomputable section

variable {G : Net} {y : V}
def extra (G : Net) : Domain := fun x => positive G x ∧ ¬active G x
def pureSet (G : Net) : Domain := fun x => ¬positive G x
def bareIn (G : Net) (S : Domain) := edges (within (bareNet G) S)
def actualB (G : Net) := bareIn G (positive G)

structure Placement (G : Net) : Prop where
  free : K4Free G
  debt33 : debt G = 33
  mixed5 : vol (marked G) (extra G) = 5
  excess101 : bareExcess G = 101

def mixedHigh (G : Net) : Domain := fun x => 6 ≤ bareDegree G x ∧ positive G x

/-- Entry from high and witness counts. The individual order floor is a
separate H38 input. Its conclusion here is equality of supports only. -/
theorem from_counts (free : K4Free G) (cap : Cap G) (high : highCount G = 38)
    (a : supportSize G = 29) (low : ∀ x, active G x → bareDegree G x ≤ 5)
    (floor : ∀ Q, Witness G Q → 29 ≤ count (fun x => ∃ z, Q.adj x z))
    (m : count (mixedHigh G) = 1) (t : vol (marked G) (mixedHigh G) = 5)
    (debt33 : debt G = 33) (excess101 : bareExcess G = 101)
    (pure : ¬positive G y) (deg : degree G y = 13) (anchors : p G y = 4) :
    MixedRoot G y ∧ Placement G := by
  have span (Q : Net) (h : Witness G Q) (x : V) (hx : active G x) : ∃ z, Q.adj x z := by
    apply Classical.byContradiction
    intro miss
    have lt : count (fun v => ∃ z, Q.adj v z) < supportSize G :=
      count_lt (fun _ ⟨z,e⟩ => ⟨z,Q,h,e⟩) hx miss
    have := floor Q h
    omega
  have full (x : V) (hx : ¬active G x) : 6 ≤ bareDegree G x := by
    apply Classical.byContradiction
    intro small
    let L := fun z => bareDegree G z ≤ 5
    have lt : supportSize G < count L := count_lt low (v := x) (by omega) hx
    have sum : count L + highCount G ≤ 67 := by
      conv => rhs; rw [← count_all 67]
      exact count_disjoint_le (fun _ _ => trivial) (fun _ _ => trivial)
        (fun _ h k => Nat.not_lt.mpr h k)
    omega
  have eq : extra G = mixedHigh G := by
    funext x
    exact propext ⟨fun h => ⟨full x h.2,h.1⟩,
      fun h => ⟨h.2,fun act => Nat.not_lt.mpr (low x act) h.1⟩⟩
  have sz : supportSize G + count (extra G) = count (positive G) := by
    apply Nat.le_antisymm
    · exact count_disjoint_le (fun _ h => active_pos h) (fun _ h => h.1)
        (fun _ h k => k.2 h)
    · exact count_cover_le fun x h => (Classical.em (active G x)).imp id (And.intro h)
  rw [eq,m,a] at sz
  exact ⟨⟨cap,a,sz.symm,span,pure,deg,anchors⟩,⟨free,debt33,eq.symm ▸ t,excess101⟩⟩

theorem split_pos (G : Net) (f : V → Int) :
    sigma (active G) f + sigma (extra G) f = sigma (positive G) f := by
  have e : (fun x => positive G x ∧ active G x) = active G :=
    funext fun _ => propext ⟨And.right,fun h => ⟨active_pos h,h⟩⟩
  have a := sigma_split (positive G) (active G) f
  rw [e] at a
  exact a

theorem split_pure (G : Net) (f : V → Int) :
    sigma (positive G) f + sigma (pureSet G) f = sigma allV f := by
  have a := sigma_split allV (positive G) f
  simp only [allV,true_and] at a
  exact a

theorem class_sizes (r : MixedRoot G y) : count (extra G) = 1 ∧ count (pureSet G) = 37 := by
  have a := split_pos G (fun _ => 1)
  have b := split_pure G (fun _ => 1)
  have h : count (active G) = 29 := r.activeSize
  simp only [sigma_const, Int.mul_one,h,r.posSize,show count allV = 67 from count_all 67] at a b
  omega

theorem sigma_total (f : V → Nat) :
    sigma allV (fun x => (f x : Int)) = (Reduction.total f : Int) := by
  unfold sigma vertices Reduction.total
  rw [List.filter_eq_self.mpr (by intro _ _; exact decide_eq_true trivial)]
  induction List.finRange 67 with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons,List.sum_cons,Int.natCast_add,sumBy,ih]

theorem active_bare (r : MixedRoot G y) (pl : Placement G) :
    vol (bareNet G) (active G) = 112 := by
  have h := pl.debt33
  unfold debt at h
  rw [r.activeSize, ← sigma_total] at h
  have a : vol (bareNet G) (active G) =
      sigma allV (fun x => ((if active G x then bareDegree G x else 0 : Nat) : Int)) := by
    unfold vol
    rw [mask]
    apply sigma_congr
    intro x _
    by_cases hx : active G x <;> simp [gate,hx] <;> rfl
  rw [a]
  omega

theorem sigma_degree (r : MixedRoot G y) (pl : Placement G) (S : Domain) :
    vol G S ≤ (count S : Int) * 13 := by
  rw [← sigma_const]
  exact sigma_le fun x _ => Int.ofNat_le.mpr (degree_le pl.free r.cap x)

theorem extra_bare (r : MixedRoot G y) (pl : Placement G) :
    vol (bareNet G) (extra G) ≤ 8 := by
  have a := sigma_degree r pl (extra G)
  rw [(class_sizes r).1] at a
  have b : vol (marked G) (extra G) + vol (bareNet G) (extra G) = vol G (extra G) := by
    unfold vol
    rw [← sigma_add]
    apply sigma_congr
    intro x _
    change (degree (marked G) x : Int) + bareDegree G x = degree G x
    rw [← Int.natCast_add,degree_split]
  rw [pl.mixed5] at b
  omega

theorem caps (r : MixedRoot G y) (pl : Placement G) :
    width G allV ≤ 1378 ∧ width G (positive G) ≤ 510 := by
  have a : vol (bareNet G) (active G) + vol (bareNet G) (extra G) =
      vol (bareNet G) (positive G) := split_pos _ _
  have b := sigma_degree r pl (positive G)
  rw [r.posSize] at b
  have v : width G (positive G) ≤ 510 := by
    unfold width
    have := active_bare r pl
    have := extra_bare r pl
    omega
  let exc := fun x => ((bareDegree G x - 9 : Nat) : Int)
  have all : sigma allV exc = 101 := (sigma_total _).trans (congrArg Int.ofNat pl.excess101)
  have nonneg : 0 ≤ sigma (positive G) exc := by
    have h := sigma_le (S := positive G) (f := fun _ => 0) (g := exc)
      (fun x _ => Int.natCast_nonneg _)
    simpa [sigma_const] using h
  have ex := split_pure G exc
  have u : sigma (pureSet G) (w G) ≤ sigma (pureSet G) (fun x => 18 + 2 * exc x) := by
    apply sigma_le
    intro x hx
    unfold w
    rw [← pure_deg hx]
    change (bareDegree G x : Int) + bareDegree G x ≤ 18 + 2 * ((bareDegree G x - 9 : Nat) : Int)
    omega
  rw [sigma_add,sigma_mul,sigma_const,(class_sizes r).2] at u
  have t : width G (positive G) + sigma (pureSet G) (w G) = width G allV := by
    have e (S : Domain) : width G S = sigma S (w G) := (sigma_add S _ _).symm
    rw [e,e]
    exact split_pure G (w G)
  exact ⟨by omega,v⟩

theorem bare_total (G : Net) (S : Domain) :
    sigma S (hits (bareNet G) S) = 2 * bareIn G S := by
  have onS : On (within (bareNet G) S) S := fun _ _ e => e.2.1
  rw [bareIn, ← handshake, ← vol_on onS]
  apply sigma_congr
  intro x hx
  rw [hits_count]
  change _ = (count (fun z => Bare G x z ∧ S x ∧ S z) : Int)
  simp [bareNet,hx]

theorem sigma_nonneg {S : Domain} {f : V → Int} (h : ∀ x, S x → 0 ≤ f x) :
    0 ≤ sigma S f := by
  have a := sigma_le (S := S) (f := fun _ => 0) h
  simpa [sigma_const] using a

theorem bare_cap (r : MixedRoot G y) (pl : Placement G)
    (hall : bareIn G (active G) ≤ 14) : 0 ≤ actualB G ∧ actualB G ≤ 22 := by
  let A := active G
  let M := extra G
  let C := positive G
  let B := bareNet G
  have add (x : V) : hits B C x = hits B A x + hits B M x := (split_pos _ _).symm
  have cross : sigma A (hits B M) = sigma M (hits B A) := by
    unfold hits
    rw [sigma_swap A M (arc B)]
    apply sigma_congr
    intro y _
    exact sigma_congr (fun x _ => arc_symm B x y)
  have upper (S : Domain) : sigma M (hits B S) ≤ 8 := by
    refine Int.le_trans ?_ (extra_bare r pl)
    apply sigma_le
    intro x _
    rw [hits_count]
    exact Int.ofNat_le.mpr (count_mono (fun _ h => h.1))
  have e : sigma A (hits B A) + sigma M (hits B A) + sigma M (hits B C) =
      2 * actualB G := by
    rw [← cross, ← sigma_add, actualB, ← bare_total G (positive G)]
    rw [sigma_congr (S := A) (fun x _ => (add x).symm)]
    exact split_pos _ _
  have z : 0 ≤ sigma C (hits B C) := sigma_nonneg fun x _ => by
    rw [hits_count]
    exact Int.natCast_nonneg _
  have c : sigma C (hits B C) = 2 * actualB G := bare_total _ _
  have a : sigma A (hits B A) = 2 * bareIn G (active G) := bare_total _ _
  have := upper A
  have := upper C
  omega

end
end Erdos151.Order67.Host38
