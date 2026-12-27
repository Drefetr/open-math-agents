import LiveClients
import ClientPrices
import IntrinsicTerminal

/-! Aggregate the added reward on the same graph record as the density
    and four-tens prices. The last vertex contributes to the ten count. -/
namespace Erdos151.PriceCheck.Paired.Live
open Erdos151.Cap19 (Bounds)
open Erdos151.Adaptive Erdos151.Adaptive.Intrinsic
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {M : Model} {G : SimpleGraph (Fin M.n)} {T : Finset (Fin M.n)} {z : Fin M.n}
  {D : Fin M.n → Finset (Fin M.n)} {k : ℕ} {p a U m : ℤ}
  {d : Offer} {l : Bounds}

theorem TenCut.record (c : TenCut) {n : ℕ} {H : SimpleGraph (Fin n)}
    {P : Finset (Fin n)} {x : Fin n} (hz : PaidDeletion.Live H P x) :
    (∑ y ∈ P.erase x ∩ activeSet H, c.row (label H P x y)) + c.last (extraAt H P x) =
      c.tens * (liveTens H P).card + c.count * ((liveSet H P).card - 1:ℤ) +
        c.excess * extraAt H P x + c.energy * PaidDeletion.energy H P - c.contacts * (eights H P x).card := by
  let S := P.erase x ∩ activeSet H
  let f y := c.tens*(if extraAt H P y = 2 then (1:ℤ) else 0) + c.count +
    c.energy * extraAt H P y - c.contacts * (if (markedGraph H).Adj x y ∧ extraAt H P y = 0 then 1 else 0)
  have mem : x ∈ liveSet H P := mem_filter.mpr ⟨hz.mem,hz⟩
  have point (y) : c.row (label H P x y) = if y ∈ liveSet H P then f y else 0 := by
    by_cases live : y ∈ liveSet H P
    · by_cases ad : (markedGraph H).Adj x y <;> simp [TenCut.row,label,f,live,incidence,ad]
    · simp [TenCut.row,label,live]
  have small : S.filter (fun y => y ∈ liveSet H P) = (liveSet H P).erase x := by
    ext y
    simp only [S,mem_filter,mem_inter,mem_erase]
    exact ⟨fun h => ⟨h.1.1.1,h.2⟩,fun h =>
      ⟨⟨⟨h.1,(mem_filter.mp h.2).1⟩,(mem_inter.mp (live_in_active h.2)).2⟩,h.2⟩⟩
  have total : ∑ y ∈ liveSet H P, f y =
      c.tens * (liveTens H P).card + ((liveSet H P).card:ℤ)*c.count +
        c.energy * PaidDeletion.energy H P - c.contacts * (eights H P x).card := by
    simp only [f,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_boole,sum_const,nsmul_eq_mul,liveTens,eights]
    simp only [energy_sum,extraAt]
  have final : c.last (extraAt H P x) + c.count = f x + c.excess*extraAt H P x := by
    simp [TenCut.last,f]
    ring
  have all := sum_erase_add (liveSet H P) f mem
  rw [total] at all
  simp_rw [point]
  rw [← sum_filter,small]
  linear_combination all + final

def Rule.paid (r : Rule) (M : Model) (d : Offer) (G : SimpleGraph (Fin M.n))
    (T : Finset (Fin M.n)) (z : Fin M.n) (D : Fin M.n → Finset (Fin M.n))
    (v : Bool → Fin M.n → ℕ) : Prop :=
  let t := Trial.record G T z D v
  r.bonus M ≤ (∑ y ∈ T.erase z ∩ activeSet G,
    r.reward d (cutRow G y) (degrees v y) (label G T z y)) +
    r.final (t.e z) + (d.crossing:ℤ)*t.seven.crossing + (d.b.paid:ℤ)*t.seven.slack2

theorem TenCut.extend_paid (c : TenCut) (rate : ℕ) {r : Rule} {v : Bool → Fin M.n → ℕ}
    (s : Series M.C M.q M.beta G T z D univ k p)
    (old : r.paid M d G T z D v)
    (bound : c.target ≤ (∑ y ∈ T.erase z ∩ activeSet G, c.row (label G T z y)) +
      c.last (extraAt G T z)) :
    (c.extend r rate).paid M d G T z D v := by
  have pay := mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg rate)
  let t := Trial.record G T z D v
  have eq : t.e z = extraAt G T z := by
    change extraAt G (D z) z = _
    rw [s.last.2.2.2.2]
  rw [← eq] at pay
  unfold Rule.paid at old ⊢
  simp only [TenCut.reward_add,sum_add_distrib,← mul_sum]
  change r.bonus M + (rate:ℤ)*c.target ≤ _ +
    (r.final (t.e z) + (rate:ℤ)*c.last (t.e z)) + _ + _
  dsimp only [t] at pay ⊢
  linarith only [old,pay]

#print axioms TenCut.record
#print axioms TenCut.extend_paid

namespace Client
variable {w : Prices}

theorem client_record {n C : ℕ} {H : SimpleGraph (Fin n)} {P : Finset (Fin n)} {x : Fin n}
    (h4 : H.CliqueFree 4) (hz : PaidDeletion.Live H P x) (peak : LowPeak C H P m) :
    41 ≤ (∑ y ∈ P.erase x ∩ activeSet H, cut.row (label H P x y)) + cut.last (extraAt H P x) := by
  rw [cut.record hz]
  have := clients_cut h4 hz peak
  simp only [cut,zero_mul,one_mul]
  omega

theorem strong_record (w : Prices) (d : Offer)
    (s : Series M.C M.q M.beta G T z D univ k p) (h4 : G.CliqueFree 4) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (peak : LowPeak M.C G T m) :
    w.strong.paid M d G T z D (fun i => graphDegree (side (untrimmed good) i)) :=
    cut.extend_paid w.clients (M:=M) (r:=w.base.strong) s
      (Sharp.strong_record (M:=M) w.base d s h4 good peak)
      (client_record h4 s.last.2.1 peak)

set_option maxHeartbeats 1600000 in
theorem terminal (floor : ChildFloor M) (s : Series M.C M.q M.beta G T z D univ k p)
    (L : Ledger M.C M.q M.beta G (T.erase z) k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G M.C) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (low : ∀ y ∈ liveSet G T, -m ≤ adaptiveScore M.C G T y)
    (fit : Fits M d w (supportSize G) k m l) :
    let r := w.rule M m
    let t := Trial.record G T z D (fun i => graphDegree (side (untrimmed good) i));
    -(d.b.paid:ℤ)*(graphWidth G-p-2*a) - d.b.inactive*(loadOn G univ (univ \ activeSet G)-U) +
        r.bonus M ≤
      2*((M.n-supportSize G:ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1):ℕ):ℤ)*l.d1 +
      (∑ y ∈ T.erase z ∩ activeSet G, d.cost (cutRow G y)) +
      r.final (t.e z) + (d.crossing:ℤ)*t.seven.crossing + (d.b.paid:ℤ)*t.seven.slack2 := by
  apply terminalRule floor s L h4 cap good low fit
  rw [Prices.rule]
  split
  · rename_i small
    exact strong_record (M:=M) w d s h4 good (m:=m) ⟨small,low⟩
  · exact paid_record (M:=M) w.base.base d s h4 good

#print axioms client_record
#print axioms strong_record
#print axioms terminal
end Client
end
end Erdos151.PriceCheck.Paired.Live
