import General93Witness
import GeneralCap14Pool
import General94Profile

/-! The exterior budget and exclusion of elevens at support order 23. -/

/-
# An eleven cannot attain the exterior load ceiling at supported order 23

Use the existing small comparison floors and the private-group prices.
The only possible equality has seven pool vertices and eleven full groups.
It would leave no degree at any pool vertex to meet the root or its link.
-/

namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion Erdos151.Order67 SafeDensity
open scoped Classical

noncomputable section

variable {n : ℕ} {G Q : SimpleGraph (Fin n)} {A W : Finset (Fin n)}
  {p : Fin n → Finset (Fin n)}

/-- At pool sizes eight through thirteen the same local prices as in
the 71-position estimate already exclude the required credit. -/
private theorem eleven_prices :
    ((List.range 14).all fun z =>
      let a := (numerator94 4 z).1
      let u := (numerator94 4 z).2
      decide (8 ≤ z → 11*u + 2*(z*4 - 2*ComparisonFloors.val (rowAt 4) z) <
        a*(69 - 2*z))) = true := by decide +kernel

private theorem eleven_extremal (T : Family G A W p 4) (k : G.CliqueFree 4)
    (anchors : A.card = 11) (need : 69 ≤ 2*W.card + credit7 4 A p) :
    W.card = 7 ∧ ∀ b ∈ A, (p b).card = 5 := by
  obtain ⟨size,floor⟩ := small_charge_seven k T.cap (by decide)
  change W.card ≤ 13 at size
  have small : W.card ≤ 7 := by
    by_contra! high
    have test := List.all_eq_true.mp prices94 4 (by decide)
    have ok := List.all_eq_true.mp test W.card
      (List.mem_range.mpr (by change W.card < 13 + 1; omega))
    unfold test94 at ok
    dsimp only at ok
    have localTest := (Bool.and_eq_true_iff.mp ok).1
    let a := (numerator94 4 W.card).1
    let u := (numerator94 4 W.card).2
    have price (b) (hb : b ∈ A) :
        a * allowance7 4 (p b).card ≤ u + 2 * charge G W (p b) := by
      have sz := T.size hb
      have result := List.all_eq_true.mp localTest (p b).card (List.mem_range.mpr (by omega))
      exact (of_decide_eq_true result).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (T.cost k hb)) u)
    have aggregate := sum_le_sum price
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,anchors,← mul_sum] at aggregate
    have total := T.total k
    have limit : (∑ b ∈ A, charge G W (p b)) ≤
        W.card*4 - 2*ComparisonFloors.val (rowAt 4) W.card := by omega
    have row := List.all_eq_true.mp eleven_prices W.card (List.mem_range.mpr (by omega))
    have strict := of_decide_eq_true row high
    have low := Nat.mul_le_mul_left a (show 69 - 2*W.card ≤ credit7 4 A p by omega)
    exact strict.not_ge ((low.trans aggregate).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 limit) (11*u)))
  have bound (b) (hb : b ∈ A) : allowance7 4 (p b).card ≤ 5 := by
    have := T.size hb
    simp only [allowance7,if_neg (show ¬ 4 ≤ 1 by decide)]
    omega
  have upper := sum_le_sum bound
  rw [sum_const,smul_eq_mul,anchors] at upper
  unfold credit7 at need
  refine ⟨by omega,?_⟩
  have eq : ∀ b ∈ A, allowance7 4 (p b).card = 5 := by
    apply (sum_eq_sum_iff_of_le bound).mp
    rw [sum_const,smul_eq_mul,anchors]
    omega
  intro b hb
  have := eq b hb
  simp only [allowance7,if_neg (show ¬ 4 ≤ 1 by decide)] at this
  omega

/-- A full group leaves cap zero on its avoiders in the pool. -/
private theorem eleven_meets (T : Family G A W p 4) (k : G.CliqueFree 4)
    (full : ∀ b ∈ A, (p b).card = 5) {u b : Fin n} (hu : u ∈ W) (hb : b ∈ A) :
    0 < degIn G (p b) u := by
  by_contra! zero
  have h := SafeDensity.size k (T.avoiders hb)
  rw [full b hb] at h
  have : 0 < (blank G (p b) W).card :=
    card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,by omega⟩⟩
  omega

/-- The six internal incidences and at least two units of charge
per group saturate the four available places at each pool vertex. -/
private theorem eleven_saturated (T : Family G A W p 4) (k : G.CliqueFree 4)
    (anchors : A.card = 11) (seven : W.card = 7) (full : ∀ b ∈ A, (p b).card = 5) :
    ∀ u ∈ W, degIn G W u + ∑ b ∈ A, (degIn G (p b) u - 1) = 4 := by
  have floor := (small_charge_seven k T.cap (by decide)).2
  rw [seven] at floor
  change (6 : ℤ) ≤ mass G W at floor
  have eq : mass G W = ↑(∑ u ∈ W, degIn G W u) := by simp [mass,valence]
  rw [eq] at floor
  have cost (b) (hb : b ∈ A) : 2 ≤ charge G W (p b) := by
    have := T.full k hb (full b hb)
    omega
  have lower := sum_le_sum cost
  rw [sum_const,smul_eq_mul,anchors] at lower
  have row (u) (_ : u ∈ W) := T.at_vertex k u
  apply (sum_eq_sum_iff_of_le row).mp
  apply le_antisymm (sum_le_sum row)
  rw [sum_add_distrib,sum_comm (s := W) (t := A),sum_const,smul_eq_mul,seven]
  unfold charge at lower
  omega

/-- Restoring the first contact in each of the eleven groups accounts
for the entire ambient neighbourhood, even if the pool was abstracted. -/
private theorem eleven_closed (T : Family G A W p 4) (k : G.CliqueFree 4)
    (cap : graphCap G 15) (anchors : A.card = 11) (seven : W.card = 7)
    (full : ∀ b ∈ A, (p b).card = 5) (u : Fin n) (hu : u ∈ W) :
    G.degree u = 15 ∧ G.neighborFinset u ⊆ W ∪ A.biUnion p := by
  have sat := eleven_saturated T k anchors seven full u hu
  have sep : Disjoint W (A.biUnion p) :=
    (disjoint_biUnion_right ..).mpr fun b hb => T.sep b hb
  have pw : (A : Set (Fin n)).PairwiseDisjoint fun b => (p b).filter (G.Adj u) :=
    fun b hb c hc ne => disjoint_filter_filter (T.pw hb hc ne)
  have used : degIn G (W ∪ A.biUnion p) u = 15 := by
    rw [degIn,filter_union,card_union_of_disjoint (disjoint_filter_filter sep),
      filter_biUnion,card_biUnion pw]
    change degIn G W u + ∑ b ∈ A, degIn G (p b) u = 15
    have count : ∑ b ∈ A, degIn G (p b) u =
        ∑ b ∈ A, (degIn G (p b) u - 1 + 1) := by
      apply sum_congr rfl
      intro b hb
      have := eleven_meets T k full hu hb
      omega
    rw [count,sum_add_distrib,sum_const,smul_eq_mul,anchors]
    omega
  have top := DirectBand.degree_cap k cap u
  have split := deg_split G (subset_univ (W ∪ A.biUnion p)) u
  rw [deg_all,used] at split
  refine ⟨by omega,?_⟩
  intro y hy
  by_contra miss
  have : 0 < degIn G (univ \ (W ∪ A.biUnion p)) u :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,miss⟩,
      (mem_neighborFinset _ _ _).mp hy⟩⟩
  omega

/-- No vertex outside the pool and groups can miss all the groups.
It would have no common neighbour with a full-degree pool vertex. -/
private theorem eleven_collision (T : Family G A W p 4) (k : G.CliqueFree 4)
    (cap : graphCap G 15) (anchors : A.card = 11) (seven : W.card = 7)
    (full : ∀ b ∈ A, (p b).card = 5) (x : Fin n) (off : x ∉ A.biUnion p)
    (miss : ∀ y ∈ A.biUnion p, ¬ G.Adj x y) : False := by
  have closed := eleven_closed T k cap anchors seven full
  have out : x ∉ W := by
    intro hx
    obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < A.card)
    obtain ⟨y,hy⟩ := card_pos.mp (eleven_meets T k full hx hb)
    exact miss y (mem_biUnion.mpr ⟨b,hb,(mem_filter.mp hy).1⟩) (mem_filter.mp hy).2
  have far (y) (hy : y ∈ W) (e : G.Adj x y) : False := by
    have mem := (closed y hy).2 ((mem_neighborFinset _ _ _).mpr e.symm)
    exact off ((mem_union.mp mem).resolve_left out)
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < W.card)
  have outsider : u ∈ G12.coverOutsiders G x :=
    G12.mem_coverOutsiders.mpr ⟨fun eq => out (eq ▸ hu),far u hu⟩
  have meet := DirectBand.full_meets k (DirectBand.cap_finset cap) (closed u hu).1 outsider
  obtain ⟨y,hy⟩ := card_pos.mp meet
  obtain ⟨inX,adj⟩ := mem_filter.mp hy
  have mem := (closed u hu).2 ((mem_neighborFinset _ _ _).mpr adj)
  have e := (mem_neighborFinset _ _ _).mp inX
  exact (mem_union.mp mem).elim (fun h => far y h e) (fun h => miss y h e)

/-- With at least seventy exterior vertices, an eleven in an order-23
witness has total neighbour excess at most five. -/
theorem eleven_cap93 (lo : 93 ≤ n) (k : G.CliqueFree 4) (cap : graphCap G 15)
    (w : Witness G Q) (q : order Q = 23) (x : Fin n) (d : Q.degree x = 11) :
    load Q (Q.neighborFinset x) ≤ 5 := by
  let Y := univ \ sites Q
  let A := Q.neighborFinset x
  have sub : Q ≤ G := fun _ _ e => (w.1 e).1
  have eight (i) (hi : i ∈ sites Q) := minimum (k.anti sub) w.2 hi
  have enough : 70 ≤ Y.card := by
    unfold Y
    rw [card_sdiff_of_subset (subset_univ _),sites_card,card_univ,Fintype.card_fin,q]
    omega
  have sep : Disjoint A Y := (sdiff_disjoint.mono_right (neighbors_in Q x)).symm
  obtain ⟨few,budget⟩ := exterior_load k cap sub eight (neighbors_in Q x) (Subset.refl _)
  have safe : Safe G A := safe_link k (neighbors_mono sub x)
  have anchors : A.card = 11 := (card_neighborFinset_eq_degree ..).trans d
  obtain ⟨W,T,_,bound⟩ := exterior_family_seven (h := 4) k cap safe sep (by omega) few
  change load Q A + clipped G A Y ≤ 7*A.card at budget
  change load Q A ≤ 5
  by_contra! high
  obtain ⟨seven,full⟩ := eleven_extremal T k anchors (by omega)
  apply eleven_collision T k cap anchors seven full x
  · intro hx
    obtain ⟨b,hb,bare⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp bare).2.2 (w.1 ((mem_neighborFinset _ _ _).mp hb).symm).2
  · intro y hy e
    obtain ⟨b,hb,bare⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp bare).2.2 ⟨x,sub ((mem_neighborFinset _ _ _).mp hb),e⟩

end
end Erdos151.GeneralLower.Order27

/-
# Maximum witness degree at support order 23

At least 70 exterior vertices leave at most five units of neighbouring
excess at an eleven. A lost centre would have a stable five-set with
no budget for a cut. If every prescription keeps the centre, count
each edge from a heavy position to a paired light twice.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {G Q : SimpleGraph (Fin n)} {x : Fin n}

theorem envelope23_sum (k : Q.CliqueFree 4) (m : Minimal Q) (lim : Envelope Q 1)
    (q : order Q = 23) :
    11*load Q (sites Q) + 3*(large Q (sites Q)).card ≤ 345 := by
  have point (i) (hi : i ∈ sites Q) :
      11*wt Q i + (if 10 ≤ Q.degree i then 3 else 0) + load Q (Q.neighborFinset i) ≤
        15 + Q.degree i * wt Q i := by
    have price := (lim i hi).1
    have lo := minimum k m hi
    by_cases hi' : 11 ≤ Q.degree i
    · have cost := Nat.mul_le_mul_right (wt Q i) hi'
      unfold limit94 at price
      split at price <;> split_ifs <;> omega
    rcases show Q.degree i = 8 ∨ Q.degree i = 9 ∨ Q.degree i = 10 by omega with d|d|d <;>
      norm_num [wt,d,limit94] at price ⊢ <;> omega
  have h := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul,
    reverse_load,sum_add_distrib,sum_const,smul_eq_mul,sites_card,q] at h
  unfold load large
  omega

theorem edge23_ceiling (k : Q.CliqueFree 4) (m : Minimal Q) (lim : Envelope Q 1)
    (q : order Q = 23) (top : ∀ i ∈ sites Q, Q.degree i ≤ 10) :
    Q.edgeFinset.card ≤ 106 := by
  have h := envelope23_sum k m lim q
  have b := weight_balance (Q := Q) (Subset.refl (sites Q)) k m top
  rw [sites_card] at b
  have := total_load k m
  omega

section
open Erdos151.Order67 SafeDensity

/-- Only the number of exterior vertices matters for the small-room test. -/
private theorem cap13_on_23 (lo : 93 ≤ n) (k : G.CliqueFree 4) (cap : graphCap G 15)
    (w : Witness G Q) (q : order Q = 23) (x) : Q.degree x ≤ 13 := by
  let Y := univ \ sites Q
  let A := Q.neighborFinset x
  have sub : Q ≤ G := fun _ _ e => (w.1 e).1
  have eight (i) (hi : i ∈ sites Q) := minimum (k.anti sub) w.2 hi
  have enough : 70 ≤ Y.card := by
    unfold Y
    rw [card_sdiff_of_subset (subset_univ _),sites_card,card_univ,Fintype.card_fin]
    omega
  have sep : Disjoint A Y := (sdiff_disjoint.mono_right (neighbors_in Q x)).symm
  obtain ⟨few,budget⟩ := exterior_load k cap sub eight (neighbors_in Q x) (Subset.refl _)
  have safe : Safe G A := safe_link k (neighbors_mono sub x)
  have size : A.card = Q.degree x := card_neighborFinset_eq_degree ..
  have high := DirectBand.cap_finset cap A safe
  by_contra! bad
  let h := 15-A.card
  have little : h ≤ 1 := by unfold h; omega
  obtain ⟨W,T,_,bound⟩ := exterior_family_seven (h := h) k cap safe sep
    (by unfold h; omega) few
  have room := (small_charge_seven k T.cap (by omega)).1
  have val : W.card ≤ 2 := by
    apply room.trans
    rcases show h = 0 ∨ h = 1 by omega with e|e <;> rw [e] <;> decide
  have score : credit7 h A (group G A Y) ≤ 30 := by
    simp only [credit7,allowance7,if_pos little,sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul high (show h+1 ≤ 2 by omega)).trans (by decide)
  change load Q A + clipped G A Y ≤ 7*A.card at budget
  omega
end

/-- At most six missing positions fit in the loss bill. Hence the
survivors are exactly the heavy positions. A second prescription at
one of them forces two exits, which those positions cannot afford. -/
private theorem eleven_kept93 (k : Q.CliqueFree 4) (d : Q.degree x = 11)
    (cheap : load Q (Q.neighborFinset x) ≤ 5) (small : Q.edgeFinset.card ≤ 107)
    (out : Outcomes Q (Q.neighborFinset x)) :
    ∀ v ∈ Q.neighborFinset x, Nonempty (Kept Q (Q.neighborFinset x) v) := by
  let H := Q.neighborFinset x
  have size : H.card = 11 := (card_neighborFinset_eq_degree ..).trans d
  change load Q H ≤ 5 at cheap
  change Outcomes Q H at out
  have forced {A} (s : Stable Q H A)
      (bill : 120 + lossBill Q H (H \ A) ≤ 2 * (Q.edgeFinset.card : ℤ)) :
      A.card = 5 ∧ A = heavy Q H := by
    have b := link_bound k (show H \ A ⊆ H from sdiff_subset)
    have parts := card_sdiff_add_card_eq_card s.sub
    have few : (H \ A).card ≤ 6 := by
      rw [lossBill,size] at bill
      by_contra! high
      have cases : (H \ A).card = 7 ∨ (H \ A).card = 8 ∨ (H \ A).card = 9 ∨
          (H \ A).card = 10 ∨ (H \ A).card = 11 := by omega
      rcases cases with t|t|t|t|t <;> rw [t] at bill b <;> norm_num at bill b <;> omega
    have := heavy_load Q H
    have := s.size
    exact ⟨by omega,eq_of_subset_of_card_le s.heavy_sub (by omega)⟩
  intro v hv
  apply (out v hv).resolve_right
  rintro ⟨A,s,_,bill⟩
  obtain ⟨a,eq⟩ := forced s bill
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < A.card by omega)
  rcases out y (s.sub hy) with yes|⟨B,t,miss,cost⟩
  · obtain ⟨r⟩ := yes
    have parts := card_sdiff_add_card_eq_card s.sub
    have cut := exit_after k (Subset.refl H) s.sub hy (by omega) (by omega) r.after
    have := s.price
    have := load_le Q s.sub
    omega
  · exact miss ((eq.trans (forced t cost).2.symm) ▸ hy)

/-- A light has at least two heavy neighbours, or one heavy neighbour
and a light partner. In the latter case charge that incidence twice.
Each heavy can afford at most two units, by propagating the absences
in its own retained prescription. -/
theorem eleven_retained93 (k : Q.CliqueFree 4) (m : Minimal Q) (d : Q.degree x = 11)
    (all : ∀ v ∈ Q.neighborFinset x, Nonempty (Kept Q (Q.neighborFinset x) v)) :
    6 ≤ load Q (Q.neighborFinset x) := by
  let H := Q.neighborFinset x
  let L := lights Q H
  let B := H \ L
  let P := L.filter fun i => 0 < degIn Q L i
  have size : H.card = 11 := (card_neighborFinset_eq_degree ..).trans d
  have sub : L ⊆ H := filter_subset _ _
  have pair : P ⊆ L := filter_subset _ _
  have inside : B ⊆ H := sdiff_subset
  have low (i) (hi : i ∈ L) :
      2 ≤ into Q B i + (if 0 < degIn Q L i then into Q B i else 0) := by
    have a : degIn Q L i ≤ 1 := eleven_light k (Subset.refl H) (two_link m x) size all hi
    have b : 2 ≤ degIn Q H i := two_link m x i (sub hi)
    have c : degIn Q L i + degIn Q B i = degIn Q H i := deg_split Q sub i
    rw [valence]
    split <;> omega
  have high (v) (hv : v ∈ B) : into Q L v + into Q P v ≤ 2 := by
    obtain ⟨r⟩ := all v (inside hv)
    have bound : degIn Q L v + 1 ≤ r.gone.card := r.light_bound
    have room : r.gone.card + 8 ≤ H.card := r.space
    have le := deg_mono Q pair v
    rw [valence,valence]
    by_contra! large
    obtain ⟨i,hit⟩ := card_pos.mp (show 0 < (P.filter (Q.Adj v)).card by
      change 0 < degIn Q P v
      omega)
    obtain ⟨hp,vi⟩ := mem_filter.mp hit
    obtain ⟨hi,paired⟩ := mem_filter.mp hp
    obtain ⟨u,hu⟩ := card_pos.mp paired
    obtain ⟨ut,iu⟩ := mem_filter.mp hu
    have more : 2 ≤ degIn Q L v := by omega
    obtain ⟨j,hj,vj,ne⟩ : ∃ j ∈ L, Q.Adj v j ∧ i ≠ j := by
      obtain ⟨a,ha,b,hb,ab,va,vb⟩ := two_iff.mp more
      by_cases t : i = a
      · exact ⟨b,hb,vb,t.symm ▸ ab⟩
      exact ⟨a,ha,va,t⟩
    have uv : u ≠ v := fun eq => (mem_sdiff.mp hv).2 (eq ▸ ut)
    have uj : u ≠ j := fun eq => tf_link k (Subset.refl H) v i j
      (inside hv) (sub hi) (sub hj) ⟨vi,eq ▸ iu,vj.symm⟩
    have gone := r.spread _ r.selected _ (sub hi) (mem_filter.mp hi).2 vi
    exact r.no_three size gone
      (r.spread _ r.selected _ (sub hj) (mem_filter.mp hj).2 vj)
      (r.spread _ gone _ (sub ut) (mem_filter.mp ut).2 iu)
      vi.ne.symm vj.ne.symm uv ne iu.ne uj.symm
  have a := sum_le_sum low
  have b := sum_le_sum high
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← sum_filter] at a
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at b
  change (L.card : ℤ)*2 ≤ cutMass Q L B + cutMass Q P B at a
  change cutMass Q B L + cutMass Q B P ≤ (B.card : ℤ)*2 at b
  rw [cross_comm Q B L,cross_comm Q B P] at b
  have part : B.card + L.card = H.card := card_sdiff_add_card_eq_card sub
  have fund := heavy_load Q H
  rw [← sdiff_lights k m (neighbors_in Q x)] at fund
  change B.card ≤ load Q H at fund
  change 6 ≤ load Q H
  omega

private theorem link_load_copy93 {R : SimpleGraph (Fin 67)} (l : Relabel.Labels Q R)
    {x y : Fin n} (xy : Q.Adj x y) :
    load Q (Q.neighborFinset x) = load R (R.neighborFinset (l.f x)) := by
  unfold load
  apply sum_bij' (fun u _ => l.f u) (fun i _ => l.b i)
  · exact fun _ h => (mem_neighborFinset _ _ _).mpr (l.up ((mem_neighborFinset _ _ _).mp h))
  · intro i hi
    have e := l.down ((mem_neighborFinset _ _ _).mp hi)
    rw [l.left xy] at e
    exact (mem_neighborFinset _ _ _).mpr e
  · exact fun _ h => l.left ((mem_neighborFinset _ _ _).mp h).symm
  · exact fun _ h => l.right ((mem_neighborFinset _ _ _).mp h).symm
  · intro u hu
    have e := l.degrees ((mem_neighborFinset _ _ _).mp hu).symm
    rw [DirectBand.degree_eq,DirectBand.degree_eq] at e
    exact congrArg (· - 8) e

/-- The relabelling uses only the support of the witness. The degree
and exterior load bounds still come from the original host. -/
theorem top23_of_cap15 (lo : 93 ≤ n) (k : G.CliqueFree 4) (cap : graphCap G 15)
    (w : Witness G Q) (q : order Q = 23) : ∀ x ∈ sites Q, Q.degree x ≤ 10 := by
  have sub : Q ≤ G := fun _ _ e => (w.1 e).1
  have free := k.anti sub
  have env := envelope94 (r := 1) k cap sub (fun _ h => minimum free w.2 h) (by omega)
  obtain ⟨R,⟨l⟩⟩ := Relabel.exists_copy (t := 67) Q (by omega) (by omega)
  have f := from_four (l.free free)
  have m := l.minimal w.2
  have top := small_copy_cap l (fun i _ => cap13_on_23 lo k cap w q i)
  have top15 (i) (hi : i ∈ sites R) := (top i hi).trans (show 13 ≤ 15 by decide)
  have b := envelope_copy l env
  have size := l.order_eq.symm.trans q
  have total := envelope23_sum f m b size
  have edges := total_load f m
  have small : R.edgeFinset.card ≤ 107 := by omega
  intro x hx
  obtain ⟨y,xy⟩ := mem_sites.mp hx
  have same := l.degrees xy
  rw [DirectBand.degree_eq,DirectBand.degree_eq] at same
  have hx' := member (l.up xy)
  have ok := responds67 f m top15 (l.f x)
  have bound : R.degree (l.f x) ≤ 11 := by
    by_contra! tall
    have max := top _ hx'
    have t : load R (R.neighborFinset (l.f x)) ≤ 1 := by
      have := (b _ hx').1
      unfold limit94 at this
      split at this <;> omega
    have sz := split_light f m (neighbors_in R (l.f x))
    rw [card_neighborFinset_eq_degree] at sz
    have := heavy_load R (R.neighborFinset (l.f x))
    have := twelve_thirteen f m ok tall max (by omega)
    omega
  by_contra! tall
  have d : Q.degree x = 11 := by omega
  have dr := same.symm.trans d
  have cheap := eleven_cap93 lo k cap w q x d
  rw [link_load_copy93 l xy] at cheap
  have all := eleven_kept93 f dr cheap small (ok.outcomes f m)
  have := eleven_retained93 f m dr all
  omega

end
end Erdos151.GeneralLower.Order27
