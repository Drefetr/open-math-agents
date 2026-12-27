import LiveTens
import IntrinsicPrices
import LiveTerminal

/-! Price both intrinsic inequalities on the very same labels and peak
    used by the terminal estimate. -/
namespace Erdos151.PriceCheck.Paired.Live.Sharp
open Erdos151.Cap19 (Bounds)
open Erdos151.Adaptive Erdos151.Adaptive.Intrinsic
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {M : Model} {G : SimpleGraph (Fin M.n)} {T : Finset (Fin M.n)} {z : Fin M.n}
  {D : Fin M.n → Finset (Fin M.n)} {k : ℕ} {p a U m : ℤ}
  {d : Offer} {l : Bounds} {w : Prices}

theorem links {n : ℕ} (H : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) :
    (∑ y ∈ P.erase x ∩ activeSet H, tenLink (label H P x y)) = (tens H P x).card := by
  let A := P.erase x ∩ activeSet H
  have sub : tens H P x ⊆ A := by
    intro y hy
    obtain ⟨mem,adj,_⟩ := mem_filter.mp hy
    have alive := mem_inter.mp (live_in_active mem)
    exact mem_inter.mpr ⟨mem_erase.mpr ⟨adj.ne.symm,alive.1⟩,alive.2⟩
  have point (y) : tenLink (label H P x y) = if y ∈ tens H P x then (1:ℤ) else 0 := by
    by_cases mem : y ∈ liveSet H P
    · by_cases ad : (markedGraph H).Adj x y <;> simp [tenLink,label,tens,mem,incidence,ad]
    · simp [tenLink,label,tens,mem]
  simp_rw [point]
  rw [← sum_filter,show A.filter (fun y => y ∈ tens H P x) = tens H P x by
    ext y; exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub h,h⟩⟩]
  simp

theorem cuts_record (s : Series M.C M.q M.beta G T z D univ k p) (h4 : G.CliqueFree 4)
    (peak : LowPeak M.C G T m) :
    let S := T.erase z ∩ activeSet G
    let u := label G T z
    Cuts 1 (∑ y ∈ S, (u y).onSet) (∑ y ∈ S, (u y).extra)
      (extraAt G (D z) z) (∑ y ∈ S, tenLink (u y)) := by
  intro S u
  have hz := s.last.2.1
  have mem : z ∈ liveSet G T := mem_filter.mpr ⟨hz.mem,hz⟩
  have smaller : S.filter (fun y => y ∈ liveSet G T) = (liveSet G T).erase z := by
    ext y
    simp only [S,mem_filter,mem_inter,mem_erase]
    exact ⟨fun h => ⟨h.1.1.1,h.2⟩,fun h =>
      ⟨⟨⟨h.1,(mem_filter.mp h.2).1⟩,(mem_inter.mp (live_in_active h.2)).2⟩,h.2⟩⟩
  have size : (∑ y ∈ S, (u y).onSet) + 1 = ((liveSet G T).card:ℤ) := by
    simp only [u,label,← sum_filter,smaller,sum_const,nsmul_eq_mul,mul_one]
    have := card_erase_add_one mem
    omega
  have total : (∑ y ∈ S, (u y).extra) + extraAt G T z = energy G T := by
    simp only [u,label,← sum_filter,smaller,extraAt,energy_sum]
    exact sum_erase_add _ _ mem
  have count : (∑ y ∈ S, tenLink (u y)) = (tens G T z).card := links G T z
  rw [Cuts,s.last.2.2.2.2,count]
  have hi := (density h4 hz peak).2.2
  have more := contact h4 hz peak
  omega

theorem strong_record (w : Prices) (d : Offer)
    (s : Series M.C M.q M.beta G T z D univ k p) (h4 : G.CliqueFree 4) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (peak : LowPeak M.C G T m) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    w.strong.bonus M ≤
      (∑ y ∈ T.erase z ∩ activeSet G,
        w.strong.reward d (cutRow G y) (degrees v y) (label G T z y)) +
      w.strong.final (t.e z) + (d.crossing:ℤ)*t.seven.crossing + (d.b.paid:ℤ)*t.seven.slack2 := by
  intro v t
  have old := paid_record (M:=M) w.base d s h4 good
  have cut := extra_payment (cuts_record (M:=M) s h4 (m:=m) peak) w
  simp only [one_mul] at cut
  have last : t.e z = extraAt G (D z) z := rfl
  simp only [reward_eq,sum_add_distrib,Prices.added,← mul_sum]
  change w.base.bonus M + w.target ≤ _ + (w.base.final (t.e z) + w.last*t.e z) + _ + _
  rw [← last] at cut
  dsimp only [v,t] at cut ⊢
  linarith only [old,cut]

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
  · exact paid_record (M:=M) w.base d s h4 good

#print axioms strong_record
#print axioms links
#print axioms cuts_record
#print axioms terminal
end
end Erdos151.PriceCheck.Paired.Live.Sharp
