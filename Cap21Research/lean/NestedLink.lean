import NestedPivot

namespace Erdos151.Cap21.Nested
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical
noncomputable section

variable {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n} {L T : Finset (Fin n)}

theorem transfer (F : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    (∑ y ∈ A, into F B y) = ∑ y ∈ B, into F A y := by
  simp only [into_card]
  exact_mod_cast cut_symm F A B

theorem partition_in (F : SimpleGraph (Fin n)) {A B} (sub : B ⊆ A) (y : Fin n) :
    into F A y = into F B y + into F (A \ B) y := by
  unfold into
  rw [add_comm,Finset.sum_sdiff sub]

theorem link_mass (h4 : G.CliqueFree 4) (near : ∀ y ∈ L, G.Adj x y) :
    4*mass (markedGraph G) L ≤ 2*(L.card:ℤ)*L.card := by
  let F := markedGraph G
  rcases L.eq_empty_or_nonempty with e|ne
  · simp [e,mass]
  obtain ⟨y,hy,top⟩ := exists_max_image L (into F L) ne
  let N := L.filter (F.Adj y)
  have sub : N ⊆ L := filter_subset ..
  have nn (z) (hz : z ∈ N) : G.Adj y z := (mem_filter.mp hz).2.1
  have none (u) (hu : u ∈ N) (v) (hv : v ∈ N) : ¬ F.Adj u v := by
    intro uv
    have a := near y hy
    have b := near u (sub hu)
    have c := near v (sub hv)
    have p := nn u hu
    have q := nn v hv
    apply h4 {x,y,u,v}
    have t := SimpleGraph.is3Clique_triple_iff.mpr ⟨p,q,uv.1⟩
    have adj (z) (hz : z ∈ ({y,u,v} : Finset (Fin n))) : G.Adj x z := by
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> assumption
    have off : x ∉ ({y,u,v} : Finset (Fin n)) := fun h => G.irrefl (adj _ h)
    refine ⟨?_,by rw [card_insert_of_notMem off,t.2]⟩
    intro i hi j hj ne
    rcases mem_insert.mp hi with rfl|hi'
    · exact adj _ ((mem_insert.mp hj).resolve_left ne.symm)
    rcases mem_insert.mp hj with rfl|hj'
    · exact (adj _ hi').symm
    exact t.1 hi' hj' ne
  have zero (u) (hu : u ∈ N) : into F N u = 0 := by
    apply sum_eq_zero
    intro v hv
    simp [incidence,none u hu v hv]
  have bn : (∑ u ∈ N, into F L u) ≤ ∑ u ∈ L \ N, into F L u := by
    have rwN (u) (hu : u ∈ N) : into F L u = into F (L \ N) u := by
      rw [partition_in F sub,zero u hu,zero_add]
    rw [sum_congr rfl rwN,transfer]
    exact sum_le_sum (fun u _ => into_mono F sub u)
  have b := sum_le_sum (s:= L \ N) fun z hz => top z (mem_sdiff.mp hz).1
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,into_card,
    Nat.cast_sub (card_le_card sub)] at b
  change _ ≤ ((L.card:ℤ)-N.card)*N.card at b
  have eq := sum_sdiff sub (f:=into F L)
  change 4*(∑ z ∈ L, into F L z) ≤ _
  nlinarith only [eq,b,bn,sq_nonneg ((L.card:ℤ)-2*N.card)]

theorem removed_link (h4 : G.CliqueFree 4) (xa : x ∈ activeSet G)
    (sub : T ⊆ link G x) :
    let j := ((cutRow G x).q:ℤ)-T.card
    4*mass (markedGraph G) (activeSet G \ kept G x T) ≤ 8*j + 2*j*j := by
  let F := markedGraph G
  let U := activeSet G \ kept G x T
  let L := link G x \ T
  have xt : x ∉ T := fun e => G.irrefl (link_near x (sub e))
  have xu : x ∈ U := mem_sdiff.mpr ⟨xa,by simp [kept,mem_outer,xt]⟩
  have near (y) (hy : y ∈ L) := link_near y (mem_sdiff.mp hy).1
  have eq : U.filter (F.Adj x) = L := by
    ext y
    simp only [U,kept,mem_sdiff,mem_union,mem_outer,mem_filter,L,link,F,mem_univ,true_and]
    by_cases e : (markedGraph G).Adj x y
    · simp [e,e.1,and_comm]
    · simp [e]
  have inc : L ⊆ U.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨(near _ hy).ne.symm,(mem_filter.mp (eq.symm ▸ hy)).1⟩
  have close (u) (hu : u ∈ U.erase x) : G.Adj x u := by
    have a := mem_erase.mp hu
    by_contra h
    exact (mem_sdiff.mp a.2).2 (mem_union_left _ (mem_outer.mpr ⟨mem_univ _,a.1.symm,h⟩))
  have inside (u v) (hu : u ∈ U.erase x) (hv : v ∈ U.erase x) (e : F.Adj u v) : u ∈ L := by
    rw [← eq]
    exact mem_filter.mpr ⟨mem_of_mem_erase hu,close u hu,v,(close v hv).symm,e.1.symm⟩
  have same : mass F (U.erase x) = mass F L := by
    have row (u) (hu : u ∈ L) : into F L u = into F (U.erase x) u := by
      apply sum_subset inc
      intro v hv vn
      simp [incidence, show ¬ F.Adj u v from fun e => vn (inside _ _ hv (inc hu) e.symm)]
    unfold mass
    rw [sum_congr (s₁:=L) rfl row]
    symm
    apply sum_subset inc
    intro u hu un
    apply sum_eq_zero
    intro v hv
    simp [incidence, show ¬ F.Adj u v from fun e => un (inside _ _ hu hv e)]
  have len : (L.card:ℤ) = (cutRow G x).q - (T.card:ℤ) := by
    unfold L
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),link_card]
  have m := link_mass h4 near
  rw [len] at m
  have loss := mass_erase F xu
  rw [same,into_card,eq,len] at loss
  change 4*mass F U ≤ _
  dsimp only [F] at *
  linarith only [m,loss]

#print axioms removed_link
end
end Erdos151.Cap21.Nested
