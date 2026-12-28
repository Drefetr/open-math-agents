import NestedExterior

namespace Erdos151.Cap21.Nested
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralAllowance Erdos151.Adaptive Order27
open scoped Classical
noncomputable section

variable {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n} {P T : Finset (Fin n)}

theorem short_colour (h4 : G.CliqueFree 4) (few : (P ∩ activeSet G).card < 20) :
    GraphColourable (restrict (markedGraph G) P) := by
  by_contra bad
  obtain ⟨x,Q,w,sub,hit⟩ := exists_live_of_bad bad
  have inc : sites Q ⊆ P ∩ activeSet G := by
    intro y hy
    have e := mem_sites.mp hy
    exact live_in_active (G:=G) (P:=P) (mem_filter.mpr ⟨sub y e,Q,w,sub,e⟩)
  have b := card_le_card inc
  rw [sites_card] at b
  have := (intrinsic20 h4 w).1
  omega

theorem nonnegative (sub : T ⊆ link G x) (ind : G.IsIndepSet (T : Set (Fin n)))
    (cap : graphCap G 21) (ok : GraphColourable (restrict (markedGraph G) (kept G x T))) :
    0 ≤ deficitOn G (kept G x T) (exterior G (kept G x T)) := by
  obtain ⟨c,h⟩ := ok
  let t := untrimmed h
  let I := exterior G (kept G x T)
  have inc : I ⊆ kept G x T := sdiff_subset
  have ub (b : Bool) : (∑ y ∈ I, (graphDegree (side t b) y : ℤ)) ≤ I.card * (20:ℤ) := by
    have pt (y) (hy : y ∈ I) : (graphDegree (side t b) y:ℤ) ≤ 20 := by
      exact_mod_cast (reduce rfl (side_triangleFree t b) (fun _ _ e => e.2)
        (cap_kept sub ind cap t b) (inc hy)).1
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum pt
  have a := sides_active_load inc t
  change 0 ≤ 40*(I.card:ℤ) - loadOn G (kept G x T) I
  linarith only [a,ub true,ub false]

def Bound (n s d b q a p : ℕ) (E : ℤ) : Prop :=
  let m := n-1-d+p
  let j := (q:ℤ)-p
  6*(s:ℤ)+E+2+2*a-2*(j*j/4) + max 0 (2*((n:ℤ)-s-d+q+a)-26*p-bill21 d b) ≤
    40*(m:ℤ)-4*flo20 m

theorem pivot_bound (h4 : G.CliqueFree 4) (cap : graphCap G 21) (xa : x ∈ activeSet G)
    (sub : T ⊆ link G x) (ind : G.IsIndepSet (T : Set (Fin n)))
    (ok : GraphColourable (restrict (markedGraph G) (kept G x T))) :
    let row := cutRow G x
    Bound n (supportSize G) row.d row.b row.q row.a T.card (exc (J G)) := by
  let P := kept G x T
  let K := P ∩ activeSet G
  let I := exterior G P
  have eq : I ∪ K = P := by ext; simp [K,I,exterior]; tauto
  have dis : Disjoint I K := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp a).2 (mem_inter.mp b).2)
  have card := card_union_of_disjoint dis
  rw [eq] at card
  have cost : deficitOn G P I + deficitOn G P K = 40*(P.card:ℤ) - loadOn G P P := by
    have sum := sum_union (f:=weighted G P) dis
    rw [eq] at sum
    unfold deficitOn loadOn
    omega
  have len := active_size sub xa
  have sz := keep_size sub
  have ne : G.degree x < n := G.degree_lt_card_verts x |>.trans_eq (Fintype.card_fin _)
  change K.card + 1 + _ + _ = _ at len
  change P.card = _ at sz
  have i : (I.card:ℤ) = (n:ℤ)-supportSize G-G.degree x+(cutRow G x).q+(cutRow G x).a := by omega
  have a := active_cost h4 cap xa sub
  have b := outside_cost h4 cap sub
  have c := nonnegative sub ind cap ok
  have d := kept_cost sub ind cap ok
  dsimp only [Bound] at *
  rw [row_degree] at b
  rw [row_degree,← sz,← i]
  dsimp only [K,I,P] at *
  omega

theorem small_bound (h4 : G.CliqueFree 4) (cap : graphCap G 21) (xa : x ∈ activeSet G)
    {p : ℕ} (hp : p ≤ 5) (size : p = 0 ∨ limit (p-1) < (cutRow G x).q)
    (small : supportSize G + p ≤ 20 + (cutRow G x).q + (cutRow G x).a) :
    let row := cutRow G x
    Bound n (supportSize G) row.d row.b row.q row.a p (exc (J G)) := by
  obtain ⟨T,sub,rfl,ind⟩ := retain h4 (link_near (x:=x)) hp size
  have len := active_size sub xa
  exact pivot_bound h4 cap xa sub ind (short_colour h4 (by omega))

#print axioms small_bound
end
end Erdos151.Cap21.Nested
