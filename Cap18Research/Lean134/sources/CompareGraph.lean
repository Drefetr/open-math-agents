import CompareInfra
import CompareData

/-!
# Ordinary comparison and one-level tagged prices at cap 18

The only table input is the existing unconditional core-13 floor. Each
new floor is obtained from integral supporting lines, with an independent
strict deficiency check at the first impossible order. The multipliers
on terminal degree sums need not have the same parity as the order.
-/

namespace Erdos151.Cap18

open Finset Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.GeneralAllowance Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n C m : ℕ} {F G : SimpleGraph (Fin n)} {P S : Finset (Fin n)}

/-- Price ordinary and tagged degrees, allowing an arbitrary denominator
of two by doubling the existing summed deficiency bound. -/
theorem priced_side {child : ℕ → ℕ} {r t u v : ℤ}
    (inc : S ⊆ P) (sz : P.card = m) (tf : F.CliqueFree 3)
    (sub : ∀ ⦃x y⦄, F.Adj x y → x ∈ P ∧ y ∈ P)
    (cap : ∀ A : Finset (Fin n), A ⊆ P → F.IsIndepSet A → A.card ≤ C)
    (valid : ∀ k, ComparisonEdgeFloor (N := n) (C-1) k (child k))
    (lines : ∀ d : Nat, d ≤ C →
      max (u-r*d) (v-(r+2*t)*d) ≤
        2*((d : ℤ)*d + child (m-d-1)) - (m : ℤ)*d) :
    (m : ℤ)*u + (v-u)*S.card ≤ 2*r*graphEdgeCount F +
      2*t*(∑ x ∈ S, (graphDegree F x : ℤ)) := by
  let d (x : Fin n) : ℤ := graphDegree F x
  let fee (x : Fin n) := d x*d x + child (m-graphDegree F x-1)
  let adj (x : Fin n) := if x ∈ S then v-u - 2*t*d x else 0
  have closed (a : ℕ) (_ : a ≤ C) (_ : a < m) :
      ComparisonEdgeFloor (N := n) (C-1) (m-a-1) (child (m-a-1)) := valid _
  have bound : (∑ x ∈ P, fee x) ≤ (m : ℤ)*graphEdgeCount F := by
    simpa only [zero_mul, mul_zero, zero_add, add_zero] using
      comparison_supporting_line_with_bonus (slope := 0) (intercept := 0)
        (b := fun a => child (m-a-1)) sz tf sub cap closed fee
        (fun x _ _ _ => by simp only [fee, d, zero_mul, zero_add, le_refl])
  have degree : (∑ x ∈ P, d x) = 2 * graphEdgeCount F := by
    rw [← supported_mass sub]
    exact sum_congr rfl fun x _ => (supported_degree sub x).symm
  have single (x : Fin n) (hx : x ∈ P) :
      ((m : ℤ)-r)*d x + u + adj x ≤ 2 * fee x := by
    have hd := (comparison_closed_charge (b := fun a => child (m-a-1))
      sz tf sub cap hx closed).1
    have a : max (u-r*d x) (v-(r+2*t)*d x) ≤ 2*fee x - (m : ℤ)*d x := lines _ hd
    unfold adj
    split
    · linarith only [(max_le_iff.mp a).2]
    · linarith only [(max_le_iff.mp a).1]
  have total := sum_le_sum single
  have load : (∑ x ∈ P, adj x) = (S.card : ℤ)*(v-u) - 2*t*(∑ x ∈ S, d x) := by
    unfold adj
    rw [sum_ite_mem, inter_eq_right.mpr inc, sum_sub_distrib, sum_const,
      nsmul_eq_mul, ← mul_sum]
  rw [sum_add_distrib, sum_add_distrib, load, ← mul_sum, degree, sum_const,
    nsmul_eq_mul, sz, ← mul_sum] at total
  change _ ≤ _ + 2*t*(∑ x ∈ S, d x)
  linarith only [total, bound]

/-- A strictly positive minimum deficiency rules out the whole order. -/
theorem strict_floor {f : ℕ} {child : ℕ → ℕ}
    (pos : 0 < m) (valid : ∀ k, ComparisonEdgeFloor (N := n) (C-1) k (child k))
    (strict : ∀ d : ℕ, d ≤ C → (m : ℤ)*d < 2*((d : ℤ)*d + child (m-d-1))) :
    ComparisonEdgeFloor (N := n) C m f := by
  intro P F sz tf sub cap
  have row := priced_side (S := P) (r := 0) (t := 0) (u := 1) (v := 1)
    (Subset.refl _) sz tf sub cap valid (fun d hd => by
      simp only [mul_zero, zero_mul, add_zero, sub_zero, max_self]
      have := strict d hd
      omega)
  simp only [mul_zero, zero_mul, mul_one, add_zero, sub_self] at row
  omega

/-- Nonzero floor entries are certified by one supporting line.
Each slope and intercept is stored in a 12-bit field at the order index. -/
def lineOK (C m : ℕ) (child current : ℕ → ℕ) (slopes intercepts : ℕ) : Bool :=
  let a : ℤ := entry slopes m
  let u : ℤ := entry intercepts m
  current m == 0 || (decide (0 < (m : ℤ)-2*a ∧
    ((m : ℤ)-2*a)*((current m : ℤ)-1) < (m : ℤ)*u) &&
    (List.range (C+1)).all fun d =>
      decide (a*d + u ≤ (d : ℤ)*d + child (m-d-1)))

theorem advance {child current : ℕ → ℕ} (top slopes intercepts : ℕ)
    (valid : ∀ m, ComparisonEdgeFloor (N := n) (C-1) m (child m))
    (rows : ((List.range top).all fun m =>
      lineOK C m child current slopes intercepts) = true)
    (stop : ((List.range (C+1)).all fun d =>
      decide ((top : ℤ)*d < 2*((d : ℤ)*d + child (top-d-1)))) = true)
    (pos : 0 < top) (m : ℕ) :
    ComparisonEdgeFloor (N := n) C m (current m) := by
  by_cases big : top ≤ m
  · apply comparisonEdgeFloor_lift_order big
    apply strict_floor pos valid
    exact fun d hd => of_decide_eq_true
      (List.all_eq_true.mp stop d (List.mem_range.mpr (by omega)))
  have check := List.all_eq_true.mp rows m (List.mem_range.mpr (by omega))
  unfold lineOK at check
  dsimp only at check
  rcases Bool.or_eq_true_iff.mp check with zero | checked
  · rw [eq_of_beq zero]
    exact fun _ _ _ _ _ _ => Nat.zero_le _
  obtain ⟨arith,lines⟩ := Bool.and_eq_true_iff.mp checked
  have h := of_decide_eq_true arith
  apply comparisonEdgeFloor_supportingLine (slope := entry slopes m)
    (intercept := entry intercepts m) (b := fun d => child (m-d-1))
  · exact fun _ _ _ => valid _
  · exact fun d hd _ => of_decide_eq_true
      (List.all_eq_true.mp lines d (List.mem_range.mpr (by omega)))
  intro e he
  by_contra! small
  have mult := mul_le_mul_of_nonneg_left
    (show (e : ℤ) ≤ (current m : ℤ)-1 by omega) h.1.le
  linarith only [mult,h.2,he]

-- Floors for cap 14. The first impossible order is 89 in this test.
def flo14 (m : ℕ) : ℕ :=
  if m < 89 then entry 0x26024D23A2272142021F11E01D01C11B01A019218417516715914B13E13112511910C1000F50EB0E10D50CC0C20B80AE0A609E09408B08407D07607006A06305C05605004A04504003A03603102C02802302001D01A01701401100E00D00C00B00A009008007006005004003002001000000000000000000000000000000000000000000000 m
  else 100000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem floor14 (m : ℕ) : ComparisonEdgeFloor (N := n) 14 m (flo14 m) :=
  advance (C := 14) (child := CoreBand.core13Floor) (current := flo14) 89
    0x00E00C00B00B00B00A00B00B00B00900900900A008009008006008007005007006006006007006005006004004004006005003003005005004003004003003003003002003002002003002002001001002002002002001001001002002002002002002002002001001001001001000000000000000000000000000000000000000000000000
    0x19E1AA1A819818818616B15D15015A14C13E12813111A11811F1000FE1040E80E60DB0D00BF0BE0BC0AB0B00A709E08908808C08307006A06906705D05C05605004A04803F03E03903103002B02902501F01C01901601501200F00C00B00A009008007006005005004003002001001000000000000000000000000000000000000000000000
    CoreBand.core13Floor_valid (by decide +kernel) (by decide +kernel) (by decide) m

-- Floors for cap 15. The first impossible order is 100 in this test.
def flo15 (m : ℕ) : ℕ :=
  if m < 100 then entry 0x2E22CE2BA2A629328126E25A2482372262162041F41E41D41C41B51A619718917C16D15F15114513A12E12211510B1000F50EA0DF0D60CD0C30B90AF0A709F09809008908307C07406D06706005A05504F04A04403F03A03503102C02802402101E01B01801501200F00E00D00C00B00A009008007006005004003002001000000000000000000000000000000000000000000000000 m
  else 100000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem floor15 (m : ℕ) : ComparisonEdgeFloor (N := n) 15 m (flo15 m) :=
  advance (C := 15) (child := flo14) (current := flo15) 100
    0x01100D00C00D00D00C00A00B00A00B00C00A00B00A009009007008008009009007007007008008007007005008006005005005005005005004004004005005004005005004002003003003003003002003001003002002002001001002002002002002001001001002002002002002002002002002001001001001001000000000000000000000000000000000000000000000000000
    0x1E420F20D1EE1DE1DD1E81CA1C71AC19119C18117F17D16F17715F15213B12F13712A11E1090FE0FD0F30F90D50DC0DA0D00C60BC0B40AC0A90A009708A08308207607006F07206606005A05404E04D04404603A03903402F02E02902302001D01A01701601301000D00C00B00A009008007006005005004003002001001000000000000000000000000000000000000000000000000
    floor14 (by decide +kernel) (by decide +kernel) (by decide) m

-- Floors for cap 16. The first impossible order is 111 in this test.
def flo16 (m : ℕ) : ℕ :=
  if m < 111 then entry 0x36E35734132C3183042F02DD2C82B52A329027D26B25A2482372262162061F71E61D61C71B71A919D19018217516615B14F14313612A11E11410A0FF0F40EA0DF0D50CC0C30BC0B40AC0A409D09608D08607F07807106A06505F05A05404E04904303E03A03503102D02802502201F01C01901601301000F00E00D00C00B00A009008007006005004003002001000000000000000000000000000000000000000000000000000 m
  else 100000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem floor16 (m : ℕ) : ComparisonEdgeFloor (N := n) 16 m (flo16 m) :=
  advance (C := 16) (child := flo15) (current := flo16) 111
    0x01200C00D00E00D00C00D00B00D00D00B00B00B00B00A00B00A00A00900A00800900800700900A009007008006009008006006006006006006006005005004004005005006005003004006004003004002003002003004003003002001002002002003002001001001002002002002001001001001002002002002002002002002002002001001001001001000000000000000000000000000000000000000000000000000000
    0x24E29A27825725525323424021220220E1FE1EE1DE1DC1C01BE1AF1AD19419D18318017D15B14514414C13613D11511411B1101050FA0EF0E60DD0DB0D10CE0C40B50AD09F09E0A209508308808607907C07106F06405A05905305205004704203D03503403202E02A02402101E01B01A01701401100E00D00C00B00A009008007006005005004003002001001000000000000000000000000000000000000000000000000000
    floor15 (by decide +kernel) (by decide +kernel) (by decide) m

-- Floors for cap 17. The first impossible order is 122 in this test.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem floor17 (m : ℕ) : ComparisonEdgeFloor (N := n) 17 m (flo17 m) :=
  advance (C := 17) (child := flo16) (current := flo17) 122
    0x00E00C00F00F00E00D00D00D00C00D00B00C00C00C00B00B00C00A00800A00A00900700A00B00A00900700800700A009007008007007007006008007006006004006004005006005005007006006005006006004003004004004003002003005003004003002002003001002003002002001001001002002002002002001001001001002002002002002002002002002002001001001001001001000000000000000000000000000000000000000000000000000000000
    0x31031D2D72C52C32C02AD29B29827828426425324224023021321E2271FD1EE1EB1F31C11A91A81A61AE19619216616516D15715414813C13911D11C11A10F1140FA0FF0ED0DC0DA0D10BC0BB0B30B20A409D0A209F09208B08408208007406506905F05E05C05604D04F04603E03D03803703302E02802502201F01C01B01801501200F00E00D00C00B00A009008007006006005004003002001001000000000000000000000000000000000000000000000000000000
    floor16 (by decide +kernel) (by decide +kernel) (by decide) m

/-- An order-134 triangle-free comparison of independence cap 18
would have strictly positive signed deficiency at each vertex. -/
theorem impossible134 (f : ℕ) : ComparisonEdgeFloor (N := n) 18 134 f := by
  apply strict_floor (child := flo17) (by decide) floor17
  intro d hd
  have h := tangent_le 134 0 d hd
  rw [impossible_price, Z, zero_mul, add_zero] at h
  omega

/-- At the root, a good colouring of all marked edges gives an
impossible comparison graph on the original vertex labels. -/
theorem no_colourable134 {G : SimpleGraph (Fin 134)} (cap : graphCap G 18)
    (good : Colourable G) : False := by
  obtain ⟨c,hc⟩ := good
  have h : GoodColouring (restrict (markedGraph G) univ) c :=
    ⟨hc.1, fun x y z xy yz zx => hc.2 x y z xy.1 yz.1 zx.1⟩
  let t := untrimmed h
  let F := side t false
  have bad := impossible134 (n := 134) (F.edgeFinset.card+1) univ F
    (by simp) (side_triangleFree t false) (fun {_ _} e => e.2) (side_cap_of t false cap)
  omega

/-- The terminal lower bound in the form used by the cap-18 cost test.
The price of the payment is r+t since both the width and load bounds
retain it. Nonnegativity is needed only to discard the slack in those
two bounds. -/
theorem terminal {G : SimpleGraph (Fin 134)} (h4 : G.CliqueFree 4) (cap : graphCap G 18)
    {j P p credit} (w : Walk G j P p credit)
    (good : GraphColourable (restrict (markedGraph G) P))
    (r t : Int) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    2*((134-(supportSize G : Int))*tangent (134-j) r+
      ((supportSize G : Int)-j)*tangent (134-j) (r+2*t))+
      (r+t)*p-t*(56*supportSize G-16*(j:Int)) ≤ r*graphWidth G-2*t*exc (J G) := by
  obtain ⟨c,ok⟩ := good
  obtain ⟨len,_,nonneg,_⟩ := accounting w
  let S := P ∩ activeSet G
  have inc : S ⊆ P := inter_subset_left
  have sz : P.card = 134-j := by omega
  have lines (d : ℕ) (hd : d ≤ 18) :
      max (tangent (134-j) r-r*d) (tangent (134-j) (r+2*t)-(r+2*t)*d) ≤
      2*((d : ℤ)*d + flo17 (134-j-d-1)) - ((134-j : ℕ) : ℤ)*d := by
    have a := tangent_le (134-j) r d hd
    have b := tangent_le (134-j) (r+2*t) d hd
    unfold Z at a b
    exact max_le (by omega) (by omega)
  have price (b : Bool) := priced_side inc sz (side_triangleFree (untrimmed ok) b)
    (fun {_ _} e => e.2) (side_cap_of (untrimmed ok) b cap) floor17 lines
  have both := add_le_add (price false) (price true)
  obtain ⟨count,load⟩ := walk_active_load h4 cap w
  have card : (S.card : Int) = (supportSize G : Int)-j := by dsimp [S]; omega
  have eq := sides_active_load inc (untrimmed ok)
  rw [card, Nat.cast_sub (by omega : j ≤ 134)] at both
  rw [← eq] at load
  have savings := mul_le_mul_of_nonneg_left load ht
  have extra := mul_nonneg hr nonneg
  rw [raw_terminal_width w ok]
  simp only [Nat.cast_ofNat] at both savings
  linarith only [both, savings, extra]

#print axioms floor17
#print axioms impossible134
#print axioms no_colourable134
#print axioms terminal

end
end Erdos151.Cap18
