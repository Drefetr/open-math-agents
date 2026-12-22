import Order67ThirteenHighTwelveNoEightTenRetained

/-! The highs missing an eight-spoke row form a clique when no eight-spoke ten exists. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_eight_ten_missing_eight_spokes_clique
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hvH : v ∈ H) (hv8 : spokes G H v = 8) :
    let C := (lows H).filter (Bare G v)
    let M := H.filter (fun x => ∀ l ∈ C, ¬ G.Adj x l)
    G.IsClique (M : Set (Fin 67)) := by
  intro C M x hx y hy hne
  obtain ⟨hxH,hxC⟩ := mem_filter.mp hx
  obtain ⟨hyH,hyC⟩ := mem_filter.mp hy
  by_contra hxy
  have hC8 : C.card = 8 := hv8
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) v
  have hCH (l : Fin 67) (hl : l ∈ C) : l ∉ H := (mem_sdiff.mp (mem_filter.mp hl).1).2
  have hyN : y ∉ C := fun h => hCH y h hyH
  have hxN : x ∉ insert y C := fun h =>
    (mem_insert.mp h).elim hne (fun hc => hCH x hc hxH)
  have hJ : G.IsIndepSet (insert x (insert y C) : Finset (Fin 67)) :=
    indep_insert_of_misses (indep_insert_of_misses hC hyC) (fun l hl =>
      (mem_insert.mp hl).elim (fun h => h ▸ hxy) (fun h => hxC l h))
  let J := insert x (insert y C)
  have hJ10 : J.card = 10 := by change (insert x (insert y C)).card = 10; rw [card_insert_of_notMem hxN,card_insert_of_notMem hyN,hC8]
  have hCSub : C ⊆ (J \ H).filter (Bare G v) := fun l hl => mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hl),hCH l hl⟩,(mem_filter.mp hl).2⟩
  have hRet := card_le_card hCSub
  change C.card ≤ bareContacts G (J \ H) v at hRet
  exact rank_twelve_no_eight_ten_no_ten_retaining_eight ctx hH hAlpha hP hvH hJ hJ10 (hC8 ▸ hRet)

open Classical in
theorem rank_twelve_no_eight_ten_eight_spoke_low_purity
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hv8 : spokes G H v = 8)
    (hxH : x ∉ H) (hvx : G.Adj v x) : Bare G v x := by
  by_contra hn
  let C := (lows H).filter (Bare G v)
  have hC8 : C.card = 8 := hv8
  have hxC : x ∉ C := fun h => hn (mem_filter.mp h).2
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) v
  have hI : G.IsIndepSet (insert x C : Finset (Fin 67)) :=
    indep_insert_of_misses hC (fun l hl hxl => (mem_filter.mp hl).2.2 ⟨x,hvx.symm,hxl⟩)
  have hLow : insert x C ⊆ lows H := insert_subset (mem_sdiff.mpr ⟨mem_univ _,hxH⟩) (filter_subset _ _)
  have h := rank_twelve_no_eight_ten_low_independent_card_le_eight ctx hH hAlpha hP hI hLow
  rw [card_insert_of_notMem hxC,hC8] at h
  omega

open Classical in
theorem rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v p q : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hvH : v ∈ H) (hv8 : spokes G H v = 8)
    (hpH : p ∈ H) (hqH : q ∈ H) (hp : Bare G v p) (hq : G.Adj v q) :
    p = q := by
  let C := (lows H).filter (Bare G v)
  let M := H.filter (fun x => ∀ l ∈ C, ¬ G.Adj x l)
  have hM : G.IsClique M := rank_twelve_no_eight_ten_missing_eight_spokes_clique ctx hH hAlpha hP hvH hv8
  have hIn (x : Fin 67) (hxH : x ∈ H) (hvx : G.Adj v x) : x ∈ M := mem_filter.mpr
    ⟨hxH,fun l hl hxl => (mem_filter.mp hl).2.2 ⟨x,hvx.symm,hxl⟩⟩
  by_contra hne
  have he := hM (hIn p hpH hp.1) (hIn q hqH hq) hne
  exact hp.2 ⟨q,hq.symm,he.symm⟩

#print axioms rank_twelve_no_eight_ten_missing_eight_spokes_clique
#print axioms rank_twelve_no_eight_ten_eight_spoke_low_purity
#print axioms rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique
end Erdos151.Order67
