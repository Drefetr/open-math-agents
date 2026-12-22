import order67_lean.host38.Column

/-! The whole row for this root type. Edge columns are counted once under
the vertex order, and include both charges when both endpoints have the type. -/
namespace Erdos151.Order67.Host38
open Reduction Certificates Certificates.H38
open scoped Classical
noncomputable section

def kind (G : Net) : Domain := fun x => ¬positive G x ∧ degree G x = 13 ∧ p G x = 4

def sideCost (G : Net) (x z : V) : Int :=
  gate (G.adj x z) (gate (kind G x) (anchorBill G z))

def edgeCosts (G : Net) : Int :=
  sigma allV fun x => sigma allV fun z =>
    gate (x < z) (sideCost G x z + sideCost G z x)

def otherVertex (G : Net) (y : V) : Domain := fun x => kind G x ∧ x ≠ y

/-- The unscaled sum on the other vertex columns, minus the unscaled
sum of incident charges on **all** edges, including edges out of y. -/
def remaining557 (G : Net) (y : V) : Int :=
  sigma (otherVertex G y) (fun _ => direct mixed22.u mixed22.v) - edgeCosts G

variable {G : Net} {y : V}

theorem edge_double_count (G : Net) :
    edgeCosts G = sigma (kind G) (fun x => sigma (G.adj x) (anchorBill G)) := by
  let f := fun x z => gate (x < z) (sideCost G x z)
  let g := fun x z => gate (x < z) (sideCost G z x)
  have h : edgeCosts G = sigma allV (fun x => sigma allV (f x)) +
      sigma allV (fun x => sigma allV (g x)) := by
    rw [← sigma_add]
    apply sigma_congr
    intro x _
    rw [← sigma_add]
    apply sigma_congr
    intro z _
    by_cases lt : x < z <;> simp [f,g,gate,lt]
  rw [h, sigma_swap allV allV g, ← sigma_add, mask (kind G)]
  apply sigma_congr
  intro x _
  rw [← sigma_add,mask (G.adj x)]
  have k : gate (kind G x) (sigma allV (fun z => gate (G.adj x z) (anchorBill G z))) =
      sigma allV (fun z => sideCost G x z) := by
    by_cases hx : kind G x
    · simp [gate,sideCost,hx]
    · simp [gate,sideCost,hx,sigma_const]
  rw [k]
  apply sigma_congr
  intro z _
  rcases Nat.lt_trichotomy x.val z.val with a|a|a
  · simp [f,g,gate,show x < z from a, show ¬(z < x) from Nat.not_lt.mpr (Nat.le_of_lt a)]
  · have : x = z := Fin.ext a
    subst z
    simp [f,g,gate,sideCost,G.loopless]
  · simp [f,g,gate,show z < x from a, show ¬(x < z) from Nat.not_lt.mpr (Nat.le_of_lt a)]

theorem sigma_remove {S : Domain} (h : S y) (f : V → Int) :
    sigma S f = f y + sigma (fun x => S x ∧ x ≠ y) f := by
  have eq : (fun x => S x ∧ x = y) = fun x => x = y :=
    funext fun _ => propext ⟨And.right,fun e => ⟨e.symm ▸ h,e⟩⟩
  have a := sigma_split S (fun x => x = y) f
  rw [eq,sigma_congr (S := fun x => x = y) (g := fun _ => f y)
    (fun x e => congrArg f e),sigma_const,count_singleton,Int.natCast_one,Int.one_mul] at a
  exact a.symm

theorem remaining_bound (ram : Ramsey11) (r : MixedRoot G y) (pl : Placement G) :
    -sigma (G.adj y) (anchorBill G) ≤ remaining557 G y := by
  have h : kind G y := ⟨r.pure,r.deg,r.anchors⟩
  have a : sigma (otherVertex G y) (fun x => sigma (G.adj x) (anchorBill G)) ≤
      sigma (otherVertex G y) (fun _ => direct mixed22.u mixed22.v) := by
    apply sigma_le
    intro x hx
    have s : MixedRoot G x :=
      ⟨r.cap,r.activeSize,r.posSize,r.span,hx.1.1,hx.1.2.1,hx.1.2.2⟩
    exact (root557 ram s (caps r pl).1 (caps r pl).2).1
  rw [remaining557,edge_double_count,sigma_remove h]
  unfold otherVertex at a ⊢
  omega

end
end Erdos151.Order67.Host38
