import LiveClients
import ClientPrices
import IntrinsicTerminal

/-! Aggregate the added reward on the same graph record as the density
    and four-tens prices. The last vertex contributes to the ten count. -/
namespace Erdos151.PriceCheck.Paired.Live.Client
open Erdos151.Cap19 (Bounds)
open Erdos151.Adaptive Erdos151.Adaptive.Intrinsic
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {M : Model} {G : SimpleGraph (Fin M.n)} {T : Finset (Fin M.n)} {z : Fin M.n}
  {D : Fin M.n → Finset (Fin M.n)} {k : ℕ} {p a U m : ℤ}
  {d : Offer} {l : Bounds} {w : Prices}

theorem client_record {n C : ℕ} {H : SimpleGraph (Fin n)} {P : Finset (Fin n)} {x : Fin n}
    (h4 : H.CliqueFree 4) (hz : PaidDeletion.Live H P x) (peak : LowPeak C H P m) :
    41 ≤ (∑ y ∈ P.erase x ∩ activeSet H, weight (label H P x y)) + lastWeight (extraAt H P x) := by
  let S := P.erase x ∩ activeSet H
  let f y := (if extraAt H P y = 2 then (1:ℤ) else 0) + 2 -
    (if (markedGraph H).Adj x y ∧ extraAt H P y = 0 then 1 else 0)
  have mem : x ∈ liveSet H P := mem_filter.mpr ⟨hz.mem,hz⟩
  have point (y) : weight (label H P x y) = if y ∈ liveSet H P then f y else 0 := by
    by_cases live : y ∈ liveSet H P
    · by_cases ad : (markedGraph H).Adj x y <;> simp [weight,label,f,live,incidence,ad]
    · simp [weight,label,live]
  have small : S.filter (fun y => y ∈ liveSet H P) = (liveSet H P).erase x := by
    ext y
    simp only [S,mem_filter,mem_inter,mem_erase]
    exact ⟨fun h => ⟨h.1.1.1,h.2⟩,fun h =>
      ⟨⟨⟨h.1,(mem_filter.mp h.2).1⟩,(mem_inter.mp (live_in_active h.2)).2⟩,h.2⟩⟩
  have total : ∑ y ∈ liveSet H P, f y =
      (liveTens H P).card + ((liveSet H P).card:ℤ)*2 - (eights H P x).card := by
    simp only [f,sum_sub_distrib,sum_add_distrib,sum_boole,sum_const,nsmul_eq_mul,liveTens,eights]
  have final : lastWeight (extraAt H P x) + 2 = f x + 3*extraAt H P x := by
    simp [lastWeight,f]
    ring
  have all := sum_erase_add (liveSet H P) f mem
  rw [total] at all
  have cut := clients_cut h4 hz peak
  simp_rw [point]
  rw [← sum_filter,small]
  omega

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
    intro v t
    have peak : LowPeak M.C G T m := ⟨small,low⟩
    have old := Sharp.strong_record (M:=M) w.base d s h4 good peak
    have pay := mul_le_mul_of_nonneg_left (client_record h4 s.last.2.1 peak)
      (Int.natCast_nonneg w.clients)
    have last : t.e z = extraAt G T z := by
      change extraAt G (D z) z = _
      rw [s.last.2.2.2.2]
    simp only [reward_eq,sum_add_distrib,← mul_sum]
    change w.base.strong.bonus M + (w.clients:ℤ)*41 ≤ _ +
      (w.base.strong.final (t.e z) + (w.clients:ℤ)*lastWeight (t.e z)) + _ + _
    rw [← last] at pay
    dsimp only [v,t] at pay ⊢
    linarith only [old,pay]
  · exact paid_record (M:=M) w.base.base d s h4 good

#print axioms client_record
#print axioms terminal
end
end Erdos151.PriceCheck.Paired.Live.Client
