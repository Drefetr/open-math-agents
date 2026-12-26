import MarkedProfiles

/-! Express the marked-edge cut using the existing signed inactive
    balance and the paid sum. All arithmetic uses integer numerators. -/
open Erdos151.Adaptive.Trial Erdos151.GeneralLower.PaidDeletion.DirectBand

namespace Erdos151.Cap20.Limit
def exteriorMarked (L : Profile) := ws L fun y => if y.gone then (y.x.r : ℤ) else 0

/- Keep the inactive balance explicit. The host list may contain
    obsolete terminal rows, which `withTags` discards. -/
set_option maxHeartbeats 1000000 in
private theorem payment (L : Profile) (tags : List Tag)
    (v : ∀ a ∈ L, a.2.gone → a.2.x.q ≤ a.2.x.m) :
    (jointEdges L tags).availableTwice - 2*(jointEdges L tags).required =
      ws (withTags L tags) Sample.paid - ws (withTags L tags) Sample.inactive -
        2*exteriorMarked L := by
  induction L with
  | nil =>
    induction tags with
    | nil => rfl
    | cons a ts ih =>
      simp [jointEdges,edgeTotals,EdgeTotals.availableTwice,EdgeTotals.lost,EdgeTotals.terminalMarked,
        tagSum,withTags,terminalSide,exteriorMarked,ws,Function.comp_def,Tag.degree,
        Sample.paid,Sample.inactive,Sample.graph,Sample.gone] at ih ⊢
      linarith only [ih]
  | cons a L ih =>
    obtain ⟨c,⟨r,x,e,B,d⟩⟩ := a
    have h := v _ (List.mem_cons_self ..)
    specialize ih (fun b hb => v b (List.mem_cons_of_mem _ hb))
    simp only [jointEdges,edgeTotals,EdgeTotals.availableTwice,EdgeTotals.lost,EdgeTotals.terminalMarked,
      withTags,terminalSide,exteriorMarked,ws,List.map_append,List.sum_append] at ih ⊢
    cases r <;> simp [Sample.gone] at h
    all_goals
      simp [Sample.graph,Sample.paid,Sample.inactive,Sample.gone,CutRow.width,CutRow.d,CutRow.r,
        Nat.cast_sub, *] at ih ⊢
      linarith only [ih]

/-- After cancellation, twice the spare edge count equals the paid
    surplus less twice the deleted-to-inactive marked crossing. -/
theorem paid_slack20 {n : ℕ} {D : ℤ} {L : Profile} {tags : List Tag} (h : joint n D L tags) :
    (jointEdges L tags).availableTwice - 2*(jointEdges L tags).required =
      ws (withTags L tags) Sample.paid - 2*exteriorMarked L := by
  obtain ⟨_,ok,_,_,_,_,_,_,_,_,off,_⟩ := h.2.1
  rw [payment L tags ?_,off,sub_zero]
  intro a ha gone
  have g : a.2.graph := by
    rcases gone with e|e <;> simp [Sample.graph,e]
  have mem : a ∈ withTags L tags := by
    simp [withTags,ha,g]
  exact ((of_decide_eq_true (List.all_eq_true.mp ok a mem)).1 g).1.2.2.2.1

theorem edge_paid20 {n : ℕ} {D : ℤ} {L : Profile} {tags : List Tag} (h : joint n D L tags) :
    (jointEdges L tags).Fits ↔ 2*exteriorMarked L ≤ ws (withTags L tags) Sample.paid := by
  rw [EdgeTotals.Fits,← sub_nonneg,paid_slack20 h,sub_nonneg]

#print axioms paid_slack20
#print axioms edge_paid20
end Erdos151.Cap20.Limit

namespace Erdos151.Cap21.Limit
def exteriorMarked (L : Profile) := ws L fun y => if y.gone then (y.x.r : ℤ) else 0

/- Keep the inactive balance explicit. The host list may contain
    obsolete terminal rows, which `withTags` discards. -/
set_option maxHeartbeats 1000000 in
private theorem payment (L : Profile) (tags : List Tag)
    (v : ∀ a ∈ L, a.2.gone → a.2.x.q ≤ a.2.x.m) :
    (jointEdges L tags).availableTwice - 2*(jointEdges L tags).required =
      ws (withTags L tags) Sample.paid - ws (withTags L tags) Sample.inactive -
        2*exteriorMarked L := by
  induction L with
  | nil =>
    induction tags with
    | nil => rfl
    | cons a ts ih =>
      simp [jointEdges,edgeTotals,EdgeTotals.availableTwice,EdgeTotals.lost,EdgeTotals.terminalMarked,
        tagSum,withTags,terminalSide,exteriorMarked,ws,Function.comp_def,Tag.degree,
        Sample.paid,Sample.inactive,Sample.graph,Sample.gone] at ih ⊢
      linarith only [ih]
  | cons a L ih =>
    obtain ⟨c,⟨r,x,e,B,d⟩⟩ := a
    have h := v _ (List.mem_cons_self ..)
    specialize ih (fun b hb => v b (List.mem_cons_of_mem _ hb))
    simp only [jointEdges,edgeTotals,EdgeTotals.availableTwice,EdgeTotals.lost,EdgeTotals.terminalMarked,
      withTags,terminalSide,exteriorMarked,ws,List.map_append,List.sum_append] at ih ⊢
    cases r <;> simp [Sample.gone] at h
    all_goals
      simp [Sample.graph,Sample.paid,Sample.inactive,Sample.gone,CutRow.width,CutRow.d,CutRow.r,
        Nat.cast_sub, *] at ih ⊢
      linarith only [ih]

/-- After cancellation, twice the spare edge count equals the paid
    surplus less twice the deleted-to-inactive marked crossing. -/
theorem paid_slack21 {n : ℕ} {D : ℤ} {L : Profile} {tags : List Tag} (h : joint n D L tags) :
    (jointEdges L tags).availableTwice - 2*(jointEdges L tags).required =
      ws (withTags L tags) Sample.paid - 2*exteriorMarked L := by
  obtain ⟨_,ok,_,_,_,_,_,_,_,_,off,_⟩ := h.2.1
  rw [payment L tags ?_,off,sub_zero]
  intro a ha gone
  have g : a.2.graph := by
    rcases gone with e|e <;> simp [Sample.graph,e]
  have mem : a ∈ withTags L tags := by
    simp [withTags,ha,g]
  exact ((of_decide_eq_true (List.all_eq_true.mp ok a mem)).1 g).1.2.2.2.1

theorem edge_paid21 {n : ℕ} {D : ℤ} {L : Profile} {tags : List Tag} (h : joint n D L tags) :
    (jointEdges L tags).Fits ↔ 2*exteriorMarked L ≤ ws (withTags L tags) Sample.paid := by
  rw [EdgeTotals.Fits,← sub_nonneg,paid_slack21 h,sub_nonneg]

#print axioms paid_slack21
#print axioms edge_paid21
end Erdos151.Cap21.Limit
