import order67_lean.host38.Comparison

/-! Doubling the two comparison bounds and restoring the deleted incidences. -/
namespace Erdos151.Order67.Host38
open Reduction Certificates.H38
open scoped Classical
noncomputable section

variable {G : Net} {y : V} {c : Colour}

def bareNet (G : Net) : Net where
  adj := Bare G
  symm e := ⟨G.symm e.1,fun ⟨z,a,b⟩ => e.2 ⟨z,b,a⟩⟩
  loopless _ e := G.loopless _ e.1

def width (G : Net) (S : Domain) := vol G S + vol (bareNet G) S
def saved (G : Net) (y : V) (S : Domain) :=
  vol (within G (outside G y)) S + vol (within (bareNet G) (outside G y)) S
def w (G : Net) (x : V) := d G x + d (bareNet G) x
def R (G : Net) (x : V) := hits (bareNet G) (positive G) x

theorem w_eq (G : Net) (x : V) :
    w G x = 2 * (bareDegree G x : Int) + degree (marked G) x := by
  change (degree G x : Int) + bareDegree G x = _
  have := degree_split G x
  omega

theorem pair_vol (good : Good (inherited G y) c) (S : Domain) :
    saved G y S = vol (keep G y c good false) S + vol (keep G y c good true) S := by
  unfold saved vol
  rw [← sigma_add, ← sigma_add]
  apply sigma_congr
  intro x _
  simp only [← hits_all, hits]
  rw [← sigma_add, ← sigma_add]
  apply sigma_congr
  intro z _
  by_cases hx : outside G y x
  · by_cases hz : outside G y z
    · by_cases e : G.adj x z
      · by_cases a : Common G x z <;> cases eq : c x z <;>
          simp [arc,gate,within,keep,bareNet,Bare,marked,hx,hz,e,a,eq]
      · simp [arc,gate,within,keep,bareNet,Bare,marked,hx,hz,e]
    · simp [arc,gate,within,keep,bareNet,Bare,hz]
  · simp [arc,gate,within,keep,bareNet,Bare,hx]

theorem restrict_vol {K : Net} (r : MixedRoot G y) (h : On K (outside G y)) :
    vol K (users G y) = vol K (positive G) := by
  unfold vol
  rw [mask,mask (positive G),users_eq r]
  apply sigma_congr
  intro x _
  by_cases hx : outside G y x
  · simp [hx,gate]
  · have z : degree K x = 0 := count_empty fun _ e => hx (h e)
    simp [d,z,gate]

theorem four_fees (ram : Ramsey11) (r : MixedRoot G y) :
    4 * Root.fee ≤ 1000 * saved G y allV + 200 * saved G y (positive G) := by
  obtain ⟨c,good⟩ := r.colour
  have a := colour_fee ram r good false
  have b := colour_fee ram r good true
  rw [restrict_vol r (keep_on good false)] at a
  rw [restrict_vol r (keep_on good true)] at b
  rw [pair_vol good, pair_vol good, handshake, handshake]
  omega

theorem positive_hits (G : Net) (x : V) :
    hits G (positive G) x = R G x + d G x - d (bareNet G) x := by
  have a : hits G (positive G) x + d (bareNet G) x = R G x + d G x := by
    unfold R
    rw [← hits_all, ← hits_all G]
    unfold hits
    rw [mask (positive G), mask (positive G), ← sigma_add, ← sigma_add]
    apply sigma_congr
    intro z _
    by_cases hz : positive G z
    · simp [gate,hz,Int.add_comm]
    · have e : Bare G x z ↔ G.adj x z := by
        refine ⟨And.left,fun e => ?_⟩
        exact ⟨e,fun h => hz ⟨x,(marked G).symm (show (marked G).adj x z from ⟨e,h⟩)⟩⟩
      simp [arc,bareNet,e,gate,hz]
  omega

theorem pure_deg {x : V} (hx : ¬positive G x) : d (bareNet G) x = d G x := by
  have eq : (bareNet G).adj x = G.adj x :=
    funext fun _ => propext ⟨And.left,pure_bare hx⟩
  unfold d degree
  rw [eq]

def cLoss (G : Net) (x : V) : Int :=
  if positive G x then d G x + R G x else (p G x : Int)

theorem width_loss (r : MixedRoot G y) :
    width G allV = saved G y allV + 2 * sigma (G.adj y) (w G) ∧
    width G (positive G) = saved G y (positive G) + 2 * sigma (G.adj y) (cLoss G) := by
  have combined (S : Domain) :
      width G S = saved G y S + sigma (G.adj y) (fun x =>
        (gate (S x) (d G x) + hits G S x) +
        (gate (S x) (d (bareNet G) x) + hits (bareNet G) S x)) := by
    have a := loss (G := G) (fun _ _ e => e) y r.ind S
    have b := loss (G := bareNet G) (fun _ _ e => e.1) y r.ind S
    unfold width saved
    rw [sigma_add]
    omega
  constructor
  · rw [combined, ← sigma_mul]
    congr 1
    apply sigma_congr
    intro x _
    simp only [hits_all, gate, show ∀ z, allV z from fun _ => trivial, if_true,w]
    omega
  · rw [combined, ← sigma_mul]
    congr 1
    apply sigma_congr
    intro x _
    have a := positive_hits G x
    change hits G (positive G) x = hits (bareNet G) (positive G) x + _ - _ at a
    by_cases hx : positive G x
    · simp only [gate,cLoss,hx,if_true,R]
      omega
    · have b : hits G (positive G) x = (p G x : Int) := hits_count _ _ _
      have e := pure_deg hx
      simp only [gate,cLoss,hx,if_false]
      omega

/-- Cross and Y–Y terms of Host.columns for the (13,4,100) root row.
Each endpoint in this root class contributes separately on the diagonal. -/
def anchorBill (G : Net) (x : V) : Int :=
  if positive G x then 2000 * w G x + 400 * (d G x + R G x)
  else 4000 * d G x + 400 * (p G x : Int)

theorem bill_eq (G : Net) (x : V) :
    anchorBill G x = 2000 * w G x + 400 * cLoss G x := by
  by_cases hx : positive G x
  · simp [anchorBill,cLoss,hx]
  · simp [anchorBill,cLoss,hx,w,pure_deg hx]
    omega

def direct (W Vcap : Int) := 1000 * W + 200 * Vcap - 4 * Root.fee

theorem root_inequality (ram : Ramsey11) (r : MixedRoot G y) :
    sigma (G.adj y) (anchorBill G) ≤ direct (width G allV) (width G (positive G)) := by
  have a := four_fees ram r
  obtain ⟨b,h⟩ := width_loss r
  rw [sigma_congr (S := G.adj y) (fun x _ => bill_eq G x), sigma_add, sigma_mul, sigma_mul, direct]
  omega

theorem root557 (ram : Ramsey11) (r : MixedRoot G y)
    (whole : width G allV ≤ 1378) (inside : width G (positive G) ≤ 510) :
    sigma (G.adj y) (anchorBill G) ≤ direct mixed22.u mixed22.v ∧
    direct mixed22.u mixed22.v = 605992 := by
  have e : direct mixed22.u mixed22.v = 605992 := Root.coefficient.2.2.1
  have a := root_inequality ram r
  rw [direct,Root.coefficient.1] at a
  exact ⟨by rw [e]; omega,e⟩

end
end Erdos151.Order67.Host38
