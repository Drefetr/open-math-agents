import GeneralCap14Direct
import GeneralSafeDensity

/-!
# A safe 16-set from non-neighbourhoods

Each non-neighbourhood inherits a cap one smaller. We take width in
the *induced graph*, since an ambient triangle may disappear. A bare
edge has disjoint endpoint neighbourhoods. For an ambient marked edge,
one fixed triangle suffices to bound the number of times it can become
bare. This gives the same summed upper bound as for triangle-free hosts.

The only colourability theorem used here is the cap-fourteen one.
-/

namespace Erdos151.GeneralLower.PaidDeletion

open Finset Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical
noncomputable section

variable {n m C : ℕ} {G : SimpleGraph (Fin n)} {P : Finset (Fin n)}

namespace NonNeighbours

open DirectBand SafeDensity

def outside (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  univ \ insert v (univ.filter (G.Adj v))

def weight (G : SimpleGraph (Fin n)) (x y : Fin n) : ℤ :=
  incidence G x y + incidence (bare G) x y

theorem width_sum (G : SimpleGraph (Fin n)) :
    graphWidth G = ∑ x, ∑ y, weight G x y := by
  simp only [weight,sum_add_distrib]
  change graphWidth G = mass G univ + mass (bare G) univ
  rw [mass_univ,mass_univ]
  simp only [graphWidth,twice,sum_add_distrib]
  rfl

theorem cap_comap (e : Fin m ↪ Fin n) (cap : CapOn G P C) (inP : ∀ i, e i ∈ P) :
    graphCap (G.comap e) C := by
  apply (graphCap_iff_order67Cap _ _).mpr
  intro S safe
  rw [← card_map (f := e)]
  have sub : S.map e ⊆ P := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact inP i
  refine cap _ sub ⟨?_,?_⟩
  · intro a ha b hb c hc t
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hc
    exact safe.1 _ hi _ hj _ hk t
  · intro a ha b hb edge
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    apply safe.2 _ hi _ hj
    refine ⟨edge.1,?_⟩
    rintro ⟨k,p,q⟩
    exact edge.2 ⟨e k,p,q⟩

theorem free_comap (e : Fin m ↪ Fin n) (h4 : G.CliqueFree 4) :
    (G.comap e).CliqueFree 4 :=
  h4.comap (SimpleGraph.isContained_iff_exists_le_comap.mpr ⟨e,le_rfl⟩)

/-- Relabelling a restriction preserves both adjacency and the presence
of a triangle *within* the selected set. The ambient isolates have zero
width. -/
theorem width_comap (e : Fin m ↪ Fin n) (image : univ.map e = P) :
    graphWidth (G.comap e) = graphWidth (restrict G P) := by
  have inside (i) : e i ∈ P := image ▸ mem_map.mpr ⟨i,mem_univ i,rfl⟩
  let R := restrict G P
  have row (i j) : weight (G.comap e) i j = weight R (e i) (e j) := by
    have base : (G.comap e).Adj i j ↔ R.Adj (e i) (e j) :=
      ⟨fun h => ⟨h,inside i,inside j⟩,fun h => h.1⟩
    have bareEq : (bare (G.comap e)).Adj i j ↔ (bare R).Adj (e i) (e j) := by
      constructor
      · rintro ⟨a,miss⟩
        refine ⟨base.mp a,?_⟩
        rintro ⟨z,zi,zj⟩
        have pos : z ∈ univ.map e := by rw [image]; exact zi.2.1
        obtain ⟨k,_,rfl⟩ := mem_map.mp pos
        exact miss ⟨k,zi.1,zj.1⟩
      · rintro ⟨a,miss⟩
        refine ⟨base.mpr a,?_⟩
        rintro ⟨k,ki,kj⟩
        exact miss ⟨e k,⟨ki,inside k,inside i⟩,⟨kj,inside k,inside j⟩⟩
    simp only [weight,incidence,base,bareEq]
  have zero (x y) (off : x ∉ P ∨ y ∉ P) : weight R x y = 0 := by
    have no : ¬ R.Adj x y := fun h => off.elim (fun a => a h.2.1) (fun a => a h.2.2)
    have notBare : ¬ (bare R).Adj x y := fun h => no h.1
    simp [weight,incidence,no,notBare]
  rw [width_sum,width_sum]
  calc
    _ = ∑ x ∈ P, ∑ y ∈ P, weight R x y := by
      conv_rhs => rw [← image]
      simp only [sum_map,row]
    _ = ∑ x ∈ P, ∑ y, weight R x y :=
      sum_congr rfl fun x _ => sum_subset (subset_univ _) fun y _ hy => zero x y (.inr hy)
    _ = _ := sum_subset (subset_univ _) fun x _ hx => sum_eq_zero fun y _ => zero x y (.inl hx)

theorem width_on (h4 : G.CliqueFree 4) (cap : CapOn G P C)
    {L : ℤ} (price : ∀ F : SimpleGraph (Fin P.card),
      F.CliqueFree 4 → graphCap F C → L ≤ graphWidth F) :
    L ≤ graphWidth (restrict G P) := by
  let e : Fin P.card ↪ Fin n := P.equivFin.symm.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ P))
  have image : univ.map e = P := by
    ext x
    constructor
    · rintro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact (P.equivFin.symm i).property
    · intro hx
      refine mem_map.mpr ⟨P.equivFin ⟨x,hx⟩,mem_univ _,?_⟩
      simp [e]
  rw [← width_comap e image]
  exact price _ (free_comap e h4) (cap_comap e cap fun i => (P.equivFin.symm i).property)

theorem mem_outside {x v : Fin n} : x ∈ outside G v ↔ x ≠ v ∧ ¬ G.Adj x v := by
  simp [outside, G.adj_comm v x]

theorem incidence_sum (G : SimpleGraph (Fin n)) (x : Fin n) :
    ∑ v, incidence G x v = (graphDegree G x : ℤ) := by
  change into G univ x = _
  rw [into_card]
  rfl

def price (G : SimpleGraph (Fin n)) (x : Fin n) : ℤ :=
  n - 2*(graphDegree G x : ℤ)

/-- Bare edges lose two disjoint sets of centres. If a marked edge
becomes bare, the third vertex of a fixed triangle must be adjacent
to the centre. The centre cannot itself be that third vertex. -/
theorem edge_sum (room : 5*C ≤ n) (limit : ∀ u, graphDegree G u ≤ C) (x y : Fin n) :
    (∑ v, weight (restrict G (outside G v)) x y) ≤
      (price G x + price G y) * incidence G x y := by
  by_cases edge : G.Adj x y
  · rw [show incidence G x y = 1 by simp [incidence,edge],mul_one]
    by_cases t : ∃ z, G.Adj z x ∧ G.Adj z y
    · obtain ⟨z,zx,zy⟩ := t
      have h (v) : weight (restrict G (outside G v)) x y ≤ 1 + incidence G z v := by
        let R := restrict G (outside G v)
        have bareOnly (a : (bare R).Adj x y) : G.Adj z v := by
          by_contra missed
          have ne : z ≠ v := fun eq => (mem_outside.mp a.1.2.1).2 (eq ▸ zx.symm)
          have mem := mem_outside.mpr ⟨ne,missed⟩
          exact a.2 ⟨z,⟨zx,mem,a.1.2.1⟩,⟨zy,mem,a.1.2.2⟩⟩
        change incidence R x y + incidence (bare R) x y ≤ _
        unfold incidence
        split_ifs <;> first | omega | exact (absurd (bareOnly (by assumption)) (by assumption))
      have total := sum_le_sum (s := univ) (fun v _ => h v)
      rw [sum_add_distrib,incidence_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
      unfold price
      have := limit x
      have := limit y
      have := limit z
      omega
    have h (v) : weight (restrict G (outside G v)) x y ≤
        2 - 2*incidence G x v - 2*incidence G y v := by
      let R := restrict G (outside G v)
      have off (a : R.Adj x y) : ¬ G.Adj x v ∧ ¬ G.Adj y v :=
        ⟨(mem_outside.mp a.2.1).2,(mem_outside.mp a.2.2).2⟩
      have no : ¬ (G.Adj x v ∧ G.Adj y v) := fun p => t ⟨v,p.1.symm,p.2.symm⟩
      have base (a : (bare R).Adj x y) : R.Adj x y := a.1
      change incidence R x y + incidence (bare R) x y ≤ _
      unfold incidence
      split_ifs <;> first | omega | grind
    have total := sum_le_sum (s := univ) (fun v _ => h v)
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,incidence_sum,incidence_sum,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
    unfold price
    omega
  have no (v) : ¬ (restrict G (outside G v)).Adj x y := fun h => edge h.1
  have nb (v) : ¬ (bare (restrict G (outside G v))).Adj x y := fun h => no v h.1
  simp [weight,incidence,no,nb,edge]

/-- The degree-squared inequality needs no colouring of G itself. -/
theorem width_sum_le (room : 5*C ≤ n) (limit : ∀ u, graphDegree G u ≤ C) :
    (∑ v, graphWidth (restrict G (outside G v))) ≤
      2 * ∑ x, ((n : ℤ) - 2*graphDegree G x) * graphDegree G x := by
  let f (x y) := price G x * incidence G x y
  have rev : (∑ x, ∑ y, price G y * incidence G x y) = ∑ x, ∑ y, f x y := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    exact sum_congr rfl fun y _ => by simp only [f,incidence,G.adj_comm y x]
  have eq (x) : ∑ y, f x y = price G x * graphDegree G x := by
    unfold f
    rw [← mul_sum, incidence_sum]
  simp_rw [width_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ x, ∑ y, (price G x + price G y) * incidence G x y := by
      apply sum_le_sum
      intro x _
      rw [sum_comm]
      exact sum_le_sum fun y _ => edge_sum room limit x y
    _ = _ := by
      simp only [add_mul,sum_add_distrib]
      rw [rev]
      change (∑ x, ∑ y, f x y) + (∑ x, ∑ y, f x y) = _
      simp only [eq,price,two_mul]

/-- A uniform lower bound on width at the preceding cap excludes a
host whenever it exceeds the degree bound on the mean width. -/
theorem impossible {b : ℕ} {L : ℤ} (room : 5*(C+1) ≤ n) (size : b+(C+1)+1 ≤ n)
    (floor : ∀ {m : ℕ}, b ≤ m → ∀ F : SimpleGraph (Fin m),
      F.CliqueFree 4 → graphCap F C → L ≤ graphWidth F)
    (strict : 2*((n : ℤ)-2*(C+1))*(C+1) < L)
    (h4 : G.CliqueFree 4) (cap : graphCap G (C+1)) : False := by
  have limit (x) := graphDegree_le_of_cap h4 cap x
  have less (v) : L ≤ graphWidth (restrict G (outside G v)) := by
    have start : CapOn G univ (C+1) := fun T _ => (graphCap_iff_order67Cap G _).mp cap T
    have sub : CapOn G (outside G v) C := subcap start (mem_univ v)
    have num : (outside G v).card + graphDegree G v + 1 = n := by
      simpa only [outside,graphDegree,card_univ,Fintype.card_fin] using counts G (mem_univ v)
    exact width_on h4 sub (floor (by have := limit v; omega))
  have high := (sum_le_sum (s := univ) fun v _ => less v).trans (width_sum_le room limit)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  have per (x) : ((n : ℤ) - 2*graphDegree G x) * graphDegree G x ≤
      ((n : ℤ)-2*(C+1))*(C+1) := by
    have := limit x
    have h := mul_nonneg (show 0 ≤ (C : ℤ)+1-graphDegree G x by omega)
      (show 0 ≤ (n : ℤ)-2*(C+1)-2*graphDegree G x by omega)
    linarith only [h]
  have bound := sum_le_sum (s := univ) fun x _ => per x
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
  have gap := mul_lt_mul_of_pos_left strict (show (0:ℤ) < n by omega)
  linarith only [high,bound,gap]

/-- The cap-fourteen result at order 85 and above gives two sides
with at least 551 unordered edges each. -/
theorem cap14_width (lo : 85 ≤ n) (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (cap : graphCap G 14) : 2204 ≤ graphWidth G := by
  obtain ⟨c,sym,ok⟩ := colourable_of_cap14 lo h4 cap
  have good : GoodColouring (restrict (markedGraph G) univ) c :=
    ⟨sym,fun x y z xy yz zx => ok x y z xy.1 yz.1 zx.1⟩
  let t := untrimmed good
  have floor : GeneralAllowance.ComparisonEdgeFloor (N := n) 14 n 551 :=
    comparisonEdgeFloor_lift_order lo (edgeFloor (m := 85) (by decide) (by decide))
  have low (b : Bool) : 551 ≤ GeneralAllowance.graphEdgeCount (side t b) := by
    unfold GeneralAllowance.graphEdgeCount
    exact_mod_cast floor univ _ (by simp) (side_triangleFree t b)
      (fun {_ _} e => e.2) (side_cap14 t b cap)
  have total := side_mass t
  rw [supported_mass (F := side t false) (fun {_ _} e => e.2),
    supported_mass (F := side t true) (fun {_ _} e => e.2)] at total
  rw [← residual_root_eq_graphWidth]
  unfold residual
  have := low false
  have := low true
  omega

theorem impossible101 {G : SimpleGraph (Fin 101)} (h4 : G.CliqueFree 4)
    (cap : graphCap G 15) : False :=
  impossible (C := 14) (b := 85) (L := 2204) (by decide) (by decide)
    cap14_width (by decide) h4 cap

theorem lift_exclusion (lo : m ≤ n)
    (base : ∀ {F : SimpleGraph (Fin m)}, F.CliqueFree 4 → graphCap F C → False)
    (h4 : G.CliqueFree 4) : ¬ graphCap G C := by
  intro cap
  let e := Fin.castLEEmb lo
  have small : CapOn G univ C := fun S _ => (graphCap_iff_order67Cap G C).mp cap S
  exact base (free_comap e h4) (cap_comap e small (fun _ => mem_univ _))

end NonNeighbours

/-- A literal cap of 15 is impossible, regardless of H(n). -/
theorem no_cap15_of_101_le (lo : 101 ≤ n) (h4 : G.CliqueFree 4) : ¬ graphCap G 15 :=
  NonNeighbours.lift_exclusion lo NonNeighbours.impossible101 h4

theorem safe_sixteen_of_101_le (lo : 101 ≤ n) (h4 : G.CliqueFree 4) :
    ∃ S, 16 ≤ S.card ∧ Erdos151.Order67.Safe G S := by
  have h := no_cap15_of_101_le lo h4
  rw [graphCap_iff_order67Cap] at h
  push Not at h
  obtain ⟨S,safe,large⟩ := h
  exact ⟨S,large,safe⟩

theorem transversal_sixteen_of_101_le (lo : 101 ≤ n) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - 16 :=
  (Order67.exists_safe_iff_transversal_le h4 (by omega : 16 ≤ n)).mp
    (safe_sixteen_of_101_le lo h4)

end
end Erdos151.GeneralLower.PaidDeletion
