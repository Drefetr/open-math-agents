import GeneralCap14Contact

/-!
# Lower density from an ambient safe-set bound

Delete the closed neighbourhood of a *minimum* degree vertex. This lowers
the safe-set bound by one. A Mantel estimate on the open neighbourhood
shows that at least 3 d² / 2 ordered incidences disappear. All safety
tests, including the ones on the remainders, use the original host.
-/
namespace Erdos151.GeneralLower.PaidDeletion.SafeDensity

open Finset SimpleGraph Erdos151.GeneralContactEstimates Erdos151.Order67
open scoped Classical

variable {n c : ℕ} {G : SimpleGraph (Fin n)} {P : Finset (Fin n)} {v : Fin n}

def CapOn (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (c : ℕ) : Prop :=
  ∀ T ⊆ P, Safe G T → T.card ≤ c

theorem subcap (cap : CapOn G P (c+1)) (hv : v ∈ P) :
    CapOn G (P \ insert v (P.filter (G.Adj v))) c := by
  intro T sub safe
  have none (x) (hx : x ∈ T) : ¬ G.Adj v x := fun a =>
    (mem_sdiff.mp (sub hx)).2 (mem_insert_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp (sub hx)).1,a⟩))
  have t := cap (insert v T) (insert_subset hv (sub.trans sdiff_subset))
    (safe_insert safe (fun x hx b => none x hx b.1) (fun x hx _ _ b => none x hx b.1))
  have off : v ∉ T := fun h => (mem_sdiff.mp (sub h)).2 (mem_insert_self ..)
  rw [card_insert_of_notMem off] at t
  omega

theorem link_cap (k : G.CliqueFree 4) (cap : CapOn G P c) (v : Fin n) :
    (P.filter (G.Adj v)).card ≤ c := by
  have s := Erdos151.Pack_Clique151Pivot_good_neighborhood G k v
  have inN {x} (hx : x ∈ P.filter (G.Adj v)) : x ∈ G.neighborFinset v :=
    (mem_neighborFinset _ _ _).mpr (mem_filter.mp hx).2
  exact cap _ (filter_subset _ _) ⟨fun _ hx _ hy _ hz => s.1 _ (inN hx) _ (inN hy) _ (inN hz),
    fun _ hx _ hy => s.2 _ (inN hx) _ (inN hy)⟩

theorem counts (G : SimpleGraph (Fin n)) (hv : v ∈ P) :
    (P \ insert v (P.filter (G.Adj v))).card + (P.filter (G.Adj v)).card + 1 = P.card := by
  have sub : insert v (P.filter (G.Adj v)) ⊆ P := insert_subset hv (filter_subset _ _)
  have off : v ∉ P.filter (G.Adj v) := fun h => G.irrefl (mem_filter.mp h).2
  have t := card_le_card sub
  rw [card_sdiff_of_subset sub]
  rw [card_insert_of_notMem off] at t ⊢
  omega

/-- Removing one closed neighbourhood costs at most c+1 vertices. -/
theorem size (k : G.CliqueFree 4) (cap : CapOn G P c) : 2*P.card ≤ c*(c+3) := by
  induction c generalizing P with
  | zero =>
    by_cases empty : P = ∅
    · simp [empty]
    obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr empty
    have h := cap {u} (singleton_subset_iff.mpr hu) (by
      constructor
      · intro a ha b hb t _ tri
        exact G.irrefl ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm ▸ tri.1)
      · intro a ha b hb bare
        exact G.irrefl ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm ▸ bare.1))
    simp at h
  | succ c ih =>
    by_cases empty : P = ∅
    · simp [empty]
    obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr empty
    have h := ih (subcap cap hu)
    have j := counts G hu
    have t := link_cap k cap u
    nlinarith

/-- Mantel on any subset of the open neighbourhood. -/
theorem link_mass (k : G.CliqueFree 4) (L : Finset (Fin n))
    (inside : ∀ x ∈ L, G.Adj v x) :
    2 * mass G L ≤ (L.card : ℤ)^2 := by
  by_cases empty : L = ∅
  · simp [mass,empty]
  obtain ⟨x,hx,best⟩ := exists_max_image L (into G L) (nonempty_iff_ne_empty.mpr empty)
  let A := L.filter (G.Adj x)
  have sub : A ⊆ L := filter_subset _ _
  have bound (y) (hy : y ∈ A) : into G L y ≤ ((L \ A).card : ℤ) := by
    rw [into_card]
    apply Int.ofNat_le.mpr
    apply card_le_card
    intro z hz
    obtain ⟨uy,xy⟩ := mem_filter.mp hy
    obtain ⟨uz,yz⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨uz,fun h => graphCliqueFour_false k (inside x hx) (inside y uy)
      (inside z uz) xy yz (mem_filter.mp h).2.symm⟩
  have other (y) (hy : y ∈ L \ A) : into G L y ≤ (A.card : ℤ) := by
    simpa only [into_card,A] using best y (mem_sdiff.mp hy).1
  have h := add_le_add (sum_le_sum other) (sum_le_sum bound)
  rw [sum_sdiff sub,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  have eq : (L.card : ℤ) = ((L \ A).card : ℤ) + (A.card : ℤ) := by
    rw [card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  unfold mass
  rw [eq]
  nlinarith only [h,sq_nonneg (((L \ A).card : ℤ) - A.card)]

/-- A closed-neighbourhood deletion loses all incident edges, each
counted in both directions. -/
theorem drop (k : G.CliqueFree 4) (hv : v ∈ P)
    (least : ∀ x ∈ P, into G P v ≤ into G P x) :
    let L := P.filter (G.Adj v)
    mass G (P \ insert v L) + 14 * ((L.card : ℤ) + 1) ≤ mass G P + 49 := by
  let L := P.filter (G.Adj v)
  let A := insert v L
  have sub : A ⊆ P := insert_subset hv (filter_subset _ _)
  have off : v ∉ L := fun h => G.irrefl (mem_filter.mp h).2
  have d : into G P v = (L.card : ℤ) := into_card G P v
  have center : into G A v = (L.card : ℤ) := by
    rw [into_card]
    have h : A.filter (G.Adj v) = L := by
      ext x
      simp only [A,L,mem_filter,mem_insert]
      exact ⟨fun t => ⟨t.1.elim (fun h => h.symm ▸ hv) (fun p => p.1),t.2⟩,fun t => ⟨.inr t,t.2⟩⟩
    rw [h]
  have lower := sum_le_sum (s := A) fun x h => least x (sub h)
  rw [d,sum_const,nsmul_eq_mul,show A.card = L.card+1 from card_insert_of_notMem off] at lower
  have full : ∑ x ∈ A, into G P x = mass G A + cutMass G A (P \ A) := by
    unfold mass cutMass
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    unfold into
    rw [add_comm,sum_sdiff sub]
  rw [full] at lower
  have erase : mass G A = mass G L + 2*(L.card : ℤ) := by
    have e := mass_erase G (P := A) (x := v) (mem_insert_self ..)
    rw [center,show A.erase v = L from erase_insert off] at e
    exact e
  have link := link_mass (v := v) k L (fun _ h => (mem_filter.mp h).2)
  have part := mass_partition G sub
  push_cast at lower
  change mass G (P \ A) + 14 * ((L.card : ℤ) + 1) ≤ mass G P + 49
  nlinarith only [lower,erase,link,part,sq_nonneg (3 * (L.card : ℤ) - 14)]


/-- At capacity seven at most 35 vertices remain. Carry the degree
lower bound back across each larger capacity. If the next set drops
below its size threshold, the chosen minimum degree already suffices. -/
theorem density (k : G.CliqueFree 4) (cap : CapOn G P c)
    (seven : 7 ≤ c) (large : 7*c ≤ P.card + 13) :
    14*(P.card : ℤ) + 91 ≤ mass G P + 49*c := by
  induction c,seven using Nat.le_induction generalizing P with
  | base =>
    have := size k cap
    omega
  | succ c hc ih =>
    obtain ⟨u,hu,least⟩ := exists_min_image P (into G P) (card_pos.mp (by omega))
    let L := P.filter (G.Adj u)
    let R := P \ insert u L
    have count : R.card + L.card + 1 = P.card := counts G hu
    by_cases enough : 7*c ≤ R.card+13
    · have step := ih (P := R) (subcap cap hu) enough
      have loss : mass G R + 14 * ((L.card : ℤ) + 1) ≤ mass G P + 49 := drop k hu least
      omega
    have all : (P.card : ℤ) * L.card ≤ mass G P := by
      have t := sum_le_sum least
      rw [sum_const,nsmul_eq_mul,into_card] at t
      exact t
    have bound : (P.card : ℤ) ≤ 7*(c+1) - 20 + L.card := by omega
    have mul := mul_nonneg (show 0 ≤ (P.card : ℤ) - 7 by omega)
      (show 0 ≤ (L.card : ℤ) - 7 by omega)
    push_cast
    linarith only [all,bound,mul]

theorem degree_sum14 (k : G.CliqueFree 4) (cap : graphCap G 14) (lo : 85 ≤ n) :
    14*(n : ℤ) ≤ twice G + 595 := by
  have on : CapOn G univ 14 := fun T _ => DirectBand.cap_finset cap T
  have h := density k on (by decide) (by simpa using (show 7*14 ≤ n+13 by omega))
  rw [mass_univ,card_univ,Fintype.card_fin] at h
  omega

end Erdos151.GeneralLower.PaidDeletion.SafeDensity
