import order67_lean.exterior41.Induced

/-! Public entry points include order27, entry26, entry33, induced124,
order28 and high39. The order-27 corollary uses two independent inputs
on the same 27-set. No projection, union support or H39 verdict enters. -/

namespace Erdos151.Order67.Exterior41
open Reduction

structure Local27 (G : Host) (S : Set67) : Prop where
  four : K4Free G
  cap : Cap G
  diam : Complete G
  size : count S = 27
  minimum : ∀ x, S x → 8 ≤ degree (inherited G S) x
  exterior : Colourable (inherited G (complement S))

/-- e = 2I−216, 2B counts both orientations, u is the sum of the
ambient shortfalls in S. None of these is read from a union record. -/
def Hall27 (G : Host) : Prop :=
  ∀ S, Local27 G S → 125 ≤ edges (inherited G S) →
    269*(markedPairs G S - 216) + 257*barePairs G S + 185*shortfall G S ≤ 10623

/-- Graph coverage of the weighted comparison, including the final
*ambient* neighbourhood test. Only one singleton is needed. -/
def Histogram27 (G : Host) : Prop :=
  ∀ S, Local27 G S → 125 ≤ edges (inherited G S) → barePairs G S ≤ 4 →
    mass G (complement S) S ≤ 101 →
      ∃ y, ¬ S y ∧ into G S y = 1 ∧ count (near G S y) = 5 ∧ mass G (near G S y) S = 9

/-- Round 14 and Round 15, for an individual witness within their interval. -/
def Floor125 (G : Host) : Prop :=
  K4Free G → Cap G → (∀ v, degree G v ≤ 13) → 33 ≤ highCount G → highCount G ≤ 43 →
    ∀ Q, Witness G Q → order Q = 27 → 125 ≤ edges Q

variable {G Q : Host} {S : Set67} {rows : Catalogue}

theorem induced124 (local27 : Local27 G S) (hall : Hall27 G) (hist : Histogram27 G) :
    edges (inherited G S) ≤ 124 := by
  by_cases many : 125 ≤ edges (inherited G S)
  · have price := hall S local27 many
    have eq : markedPairs G S = 2 * edges (inherited G S) := twice_edges _
    have bare : barePairs G S = 2 * (edges (cut G S) - edges (inherited G S)) := by
      unfold barePairs
      rw [twice_edges,eq]
      omega
    have := short_nonneg local27.four local27.cap S
    have := bare_nonneg G S
    have budget := cross_mass G S
    rw [local27.size] at budget
    obtain ⟨y,out,single,size,mass9⟩ := hist S local27 many (by omega) (by omega)
    have := singleton_bound local27.four local27.cap local27.diam local27.size out single
    rw [size,mass9] at this
    omega
  · omega

theorem supported (w : Witness G Q) : Sub Q (inherited G (support Q)) :=
  WitnessCore.sub_own_support w

theorem seven_outside (h4 : K4Free G) (cap : Cap G) (h : 33 ≤ highCount G)
    (w : Witness G Q) (n : order Q = 27) :
    count (lowIn G (outside Q)) ≤ 7 := by
  have sum := count_disjoint_le (U := outside Q) (S := high G) (T := lowIn G (outside Q))
    (outside_high h4 cap w) (fun _ hx => hx.1) (fun _ hx hy => hy.2 hx)
  change highCount G + _ ≤ _ at sum
  have := outside_count Q
  omega

theorem local27_of_witness (h4 : K4Free G) (cap : Cap G) (diam : Complete G)
    (h : 33 ≤ highCount G)
    (w : Witness G Q) (n : order Q = 27) : Local27 G (support Q) := by
  refine ⟨h4,cap,diam,n,fun x hx => Nat.le_trans (minimum h4 w x hx)
    (degree_mono (supported w) x),?_⟩
  apply small_colourable (Y := outside Q) h4 cap
  intro R wr
  have := seven_outside h4 cap h w n
  have := nine wr (minimum h4 wr)
  omega

theorem exclude27 (h4 : K4Free G) (cap : Cap G) (diam : Complete G)
    (h : 33 ≤ highCount G)
    (floor : Floor125 G) (hall : Hall27 G) (hist : Histogram27 G)
    (w : Witness G Q) (n : order Q = 27) : False := by
  have := order_add_high h4 cap w
  have bottom := floor h4 cap (degree_le h4 cap) h (by omega) Q w n
  have top := induced124 (local27_of_witness h4 cap diam h w n) hall hist
  have mono := twice_mono (supported w)
  rw [twice_edges,twice_edges] at mono
  omega

theorem order28 (h4 : K4Free G) (cap : Cap G) (diam : Complete G)
    (h : 33 ≤ highCount G) (data : Inputs G rows)
    (floor : Floor125 G) (hall : Hall27 G) (hist : Histogram27 G)
    (w : Witness G Q) : 28 ≤ order Q := by
  have := order27 h4 cap (room_of_33 h4 h) data w
  have ne : order Q ≠ 27 := exclude27 h4 cap diam h floor hall hist w
  omega

theorem high39 (h4 : K4Free G) (cap : Cap G) (diam : Complete G)
    (bad : ¬ Colourable (marked G)) (h : 33 ≤ highCount G) (data : Inputs G rows)
    (floor : Floor125 G) (hall : Hall27 G) (hist : Histogram27 G) : highCount G ≤ 39 := by
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp bad
  have := order28 h4 cap diam h data floor hall hist w
  have := order_add_high h4 cap w
  omega

/-- Apply only the original lower bound to G. The numerical inputs
are required on the resulting reduced host H, with its own labels. -/
theorem reduced_range (h4 : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (h₀ : 33 ≤ highCount G)
    (localData : ∀ H : Host, K4Free H → Cap H → ¬ Colourable (marked H) →
      NoSigning H → Complete H → 33 ≤ highCount H →
      (∃ book, Inputs H book) ∧ Floor125 H ∧ Hall27 H ∧ Histogram27 H) :
    ∃ H : Host, K4Free H ∧ Cap H ∧ ¬ Colourable (marked H) ∧ NoSigning H ∧ Complete H ∧
      highCount G ≤ highCount H ∧ 33 ≤ highCount H ∧ highCount H ≤ 39 ∧
      (∀ Q, Witness H Q ↔ Witness G Q) ∧ WitnessCore.OrderFloor H 28 := by
  obtain ⟨H,k,c,b,_,_,_,mono,_,_,eq,stop,done,_⟩ := reduce67 G h4 cap bad
  have h := Nat.le_trans h₀ mono
  obtain ⟨⟨book,data⟩,floor,hall,hist⟩ := localData H k c b stop done h
  have q : WitnessCore.OrderFloor H 28 :=
    fun _ w => order28 k c done h data floor hall hist w
  have := WitnessCore.floor_add_highCount67 k c q b
  exact ⟨H,k,c,b,stop,done,mono,h,by omega,eq,q⟩

end Erdos151.Order67.Exterior41
