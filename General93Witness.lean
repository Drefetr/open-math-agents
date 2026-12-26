import General94Floors

/-!
## The first witness gate at host order 93

With 71 exterior vertices, the envelope and the light limit rule out adjacent tens.
Count the cut at the tens in both directions to exclude support order 22.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q : SimpleGraph (Fin n)}

/-- The vertices above degree nine are counted together before the
degree cap is proved. The bound uses the order of the support only. -/
theorem envelope_sum (k : Q.CliqueFree 4) (m : Minimal Q) (lim : Envelope Q 0) :
    11 * load Q (sites Q) + 3 * (large Q (sites Q)).card ≤ 13 * order Q := by
  have point (i) (hi : i ∈ sites Q) :
      11 * wt Q i + (if 10 ≤ Q.degree i then 3 else 0) + load Q (Q.neighborFinset i) ≤
        13 + Q.degree i * wt Q i := by
    have p := (lim i hi).1
    have h := minimum k m hi
    have ds : Q.degree i = 8 ∨ Q.degree i = 9 ∨ Q.degree i = 10 ∨ Q.degree i = 11 := by
      unfold limit94 at p
      split at p <;> omega
    rcases ds with d|d|d|d <;> norm_num [wt, d, limit94] at p ⊢ <;> omega
  have h := sum_le_sum point
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, smul_eq_mul,
    reverse_load, sum_add_distrib, sum_const, smul_eq_mul, sites_card] at h
  unfold load large
  omega

/-- The two possible censuses before using the cut at the tens. -/
theorem order22_profiles {L N T E : ℕ} (size : L + N + T = 22)
    (weight : E = N + 2*T) (even : E % 2 = 0) (price : 11*E + 3*T ≤ 286)
    (light : 4*L ≤ 3*T) (other : 3*(N+L) ≤ 10*T) :
    (L = 4 ∧ N = 12 ∧ T = 6 ∧ E = 24) ∨
    (L = 5 ∧ N = 10 ∧ T = 7 ∧ E = 24) := by
  omega

section Cut

variable (k : Q.CliqueFree 4) (m : Minimal Q)
    (top : ∀ i ∈ sites Q, Q.degree i ≤ 10) (lim : Envelope Q 0)
include k m top

/-- On the support the load of a link is its size minus the number of
lights plus the number of tens. -/
theorem link_ten_balance (x : Fin n) :
    load Q (Q.neighborFinset x) + degIn Q (lights Q (sites Q)) x =
      Q.degree x + degIn Q (large Q (sites Q)) x := by
  have h := weight_balance (neighbors_in Q x) k m top
  rw [card_neighborFinset_eq_degree] at h
  rw [lights, large, within, within]
  exact h

include lim

/-- A ten touching a ten would have load at most seven and at least
eight. Hence the tens are independent. -/
theorem ten_no_ten (few : ∀ i ∈ large Q (sites Q), degIn Q (lights Q (sites Q)) i ≤ 3)
    (x) (hx : x ∈ large Q (sites Q)) : degIn Q (large Q (sites Q)) x = 0 := by
  obtain ⟨hs, ge⟩ := mem_filter.mp hx
  have d := le_antisymm (top x hs) ge
  by_contra! ne
  have pos : (large Q (Q.neighborFinset x)).Nonempty := by
    rw [large, within] at ne
    exact card_pos.mp (Nat.pos_of_ne_zero ne)
  have ceiling := (lim x hs).2 d pos
  have balance := link_ten_balance k m top x
  have lights_le := few x hx
  omega

/-- Count into the tens from the other vertices. A nine has at most
two more tens than lights. For a light, charge its entire degree and
return the part going to non-tens. This cancels the reversed light cut. -/
theorem ten_cut_bound (few : ∀ i ∈ large Q (sites Q), degIn Q (lights Q (sites Q)) i ≤ 3) :
    10 * (large Q (sites Q)).card ≤
      8 * (lights Q (sites Q)).card +
        2 * ((sites Q \ large Q (sites Q)) \ lights Q (sites Q)).card := by
  let S := sites Q
  let L := lights Q S
  let T := large Q S
  let U := S \ T
  have sub : T ⊆ S := filter_subset _ _
  have lit : U.filter (fun i => Q.degree i = 8) = L := by
    ext i
    simp only [U, S, L, T, large, lights, mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨hs, d⟩ => ⟨⟨hs, by omega⟩, d⟩⟩
  have lu : L ⊆ U := by
    rw [← lit]
    exact filter_subset _ _
  have tens (i) (hi : i ∈ T) : into Q U i = 10 := by
    have d : Q.degree i = 10 := le_antisymm (top i (sub hi)) (mem_filter.mp hi).2
    have zero : degIn Q T i = 0 := ten_no_ten k m top lim few i hi
    have dist : degIn Q T i + degIn Q U i = Q.degree i :=
      (deg_split Q sub i).trans (deg_site Q i)
    rw [valence]
    omega
  have row (i) (hi : i ∈ U) :
      into Q T i + (if Q.degree i = 8 then into Q U i else 0) ≤
        2 + (if Q.degree i = 8 then 6 else 0) + into Q L i := by
    obtain ⟨hs, nt⟩ := mem_sdiff.mp hi
    rw [valence, valence, valence]
    split
    next d =>
      have dist : degIn Q T i + degIn Q U i = Q.degree i :=
        (deg_split Q sub i).trans (deg_site Q i)
      omega
    next nd =>
      have low := minimum k m hs
      have b : ¬ 10 ≤ Q.degree i := fun h => nt (mem_filter.mpr ⟨hs,h⟩)
      have d : Q.degree i = 9 := by omega
      have h := (lim i hs).1
      rw [d] at h
      change load Q (Q.neighborFinset i) + 2 ≤ 13 + 2*0 at h
      have bal : load Q (Q.neighborFinset i) + degIn Q L i =
          Q.degree i + degIn Q T i := link_ten_balance k m top i
      omega
  have cut : cutMass Q U T = (T.card : ℤ) * 10 := by
    rw [cross_comm, cutMass, sum_congr rfl tens, sum_const, nsmul_eq_mul]
  have h := sum_le_sum row
  rw [sum_add_distrib, ← sum_filter, lit, sum_add_distrib, sum_add_distrib,
    ← sum_filter, lit, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
  change cutMass Q U T + cutMass Q L U ≤ (U.card : ℤ)*2 + (L.card : ℤ)*6 + cutMass Q U L at h
  rw [cut, cross_comm Q L U] at h
  have := card_sdiff_add_card_eq_card lu
  change 10*T.card ≤ 8*L.card + 2*(U \ L).card
  omega

end Cut

/-- The small-star lemmas are stated on 67 labels. The number of
nonisolated vertices is still just 22. -/
theorem no_order22 {R : SimpleGraph (Fin 67)} (k : R.CliqueFree 4) (m : Minimal R)
    (q : order R = 22) (lim : Envelope R 0) : False := by
  have total := envelope_sum k m lim
  rw [q] at total
  have edge := total_load k m
  have small : R.edgeFinset.card ≤ 101 := by omega
  have few := small.trans (show 101 ≤ 105 by decide)
  have top := small_top k m lim few
  have resp := responds67 k m (fun i hi => (top i hi).trans (by decide))
  have thin : Thin R := by unfold Thin; omega
  let S := sites R
  let L := lights R S
  let T := large R S
  have sub : T ⊆ S := filter_subset _ _
  have lit (x) (hx : x ∈ L) : 4 ≤ degIn R T x := by
    have d := (mem_filter.mp hx).2
    exact (four_tens k m d top (eight_survives k m thin d (resp x))).trans_eq
      (within R (fun y => 10 ≤ R.degree y) x).symm
  have first (x) (hx : x ∈ L) : 4 ≤ into R T x := by
    rw [valence]
    exact_mod_cast lit x hx
  have second (x) (hx : x ∈ S \ T) : 3 ≤ into R T x := by
    obtain ⟨h,no⟩ := mem_sdiff.mp hx
    have b : ¬ 10 ≤ R.degree x := fun r => no (mem_filter.mpr ⟨h,r⟩)
    rw [valence]
    have lo := minimum k m h
    by_cases d : R.degree x = 8
    · exact_mod_cast (show 3 ≤ degIn R T x from le_trans (by decide) (lit x (mem_filter.mpr ⟨h,d⟩)))
    have v := nine_tens k m top (x := x) (by omega) few ((resp x).outcomes k m)
    change 3 ≤ (degIn R (large R (sites R)) x : ℤ)
    rw [large,within]
    exact_mod_cast v
  have pay (x) (hx : x ∈ T) : degIn R L x ≤ 3 := by
    have d : R.degree x = 10 := le_antisymm (top x (sub hx)) (mem_filter.mp hx).2
    exact (within R (fun i => R.degree i = 8) x).trans_le
      (ten_light_limit k m top lim d few ((resp x).outcomes k m))
  have full (x) (hx : x ∈ T) : degIn R (S \ T) x ≤ 10 := by
    apply (deg_mono R (show S \ T ⊆ S from sdiff_subset) x).trans
    rw [show S = sites R from rfl,deg_site]
    exact top _ (sub hx)
  -- Demand from lights and from all non-tens, against the two ten-side budgets.
  have t := (sum_le_sum first).trans ((cross_comm R L T).trans_le (link_mono pay))
  have u := (sum_le_sum second).trans ((cross_comm R (S \ T) T).trans_le (link_mono full))
  rw [sum_const,nsmul_eq_mul] at t u
  have e : load R S + L.card = S.card + T.card := weight_balance (Subset.refl S) k m top
  let U := S \ T
  let N := U \ L -- the degree-nine vertices, since supported degrees lie in [8, 10]
  have lu : L ⊆ U := by
    intro x hx
    obtain ⟨s, d⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨s, fun h => by have := (mem_filter.mp h).2; omega⟩
  have size : S.card = 22 := (sites_card R).trans q
  have su : U.card + T.card = S.card := card_sdiff_add_card_eq_card sub
  have sn : N.card + L.card = U.card := card_sdiff_add_card_eq_card lu
  change load R S + 8 * order R = 2 * R.edgeFinset.card at edge
  change (U.card : ℤ) * 3 ≤ _ at u
  -- Keep the census independent of the new cut, so both exceptions are visible.
  have profiles := order22_profiles (L := L.card) (N := N.card) (T := T.card)
    (E := load R S) (by omega) (by omega) (by omega) total (by omega) (by omega)
  have cut : 10*T.card ≤ 8*L.card + 2*N.card := ten_cut_bound k m top lim pay
  rcases profiles with h | h <;> omega

theorem excludes_22 (k : Q.CliqueFree 4) (m : Minimal Q) (q : order Q = 22)
    (lim : Envelope Q 0) : False := by
  obtain ⟨R,⟨l⟩⟩ := Relabel.exists_copy (t := 67) Q (by omega) (by omega)
  exact no_order22 (from_four (l.free k)) (l.minimal m) (l.order_eq.symm.trans q)
    (envelope_copy l lim)

/-- A literal safe-set cap of fifteen forces every minimal marked
witness in a K₄-free host of order at least 93 to use at least 23 vertices. -/
theorem floor23_of_cap15 {G : SimpleGraph (Fin n)} (lo : 93 ≤ n) (k : G.CliqueFree 4)
    (cap : graphCap G 15) : OrderFloor G 23 := by
  intro Q w
  have sub : Q ≤ G := fun _ _ e => (w.1 e).1
  have free := k.anti sub
  have eight (x) (hx : x ∈ sites Q) := minimum free w.2 hx
  by_contra! short
  by_cases small : order Q ≤ 21
  · have lim := limits_of_exterior_seven k cap sub eight (by omega)
    have := order_of_limits free w.2 lim
    omega
  exact excludes_22 free w.2 (by omega) (envelope94 k cap sub eight (by omega))

end
end Erdos151.GeneralLower.Order27
