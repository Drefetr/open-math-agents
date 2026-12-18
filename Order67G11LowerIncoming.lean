import Order67G11LowerLinks

/-!
For a fixed recipient x, bound the total marked price from the live
neighbours. The structural input at every bare-degree-five donor is a
witnessing core. The last field is the conclusion of Critical.great_price
for a triangle of that core. The witness may vary with the donor.
-/
namespace Erdos151.Order67.G11.LowerLinks

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))
    (F : ∀ y, SimpleGraph {z // z ∈ marks G y})

noncomputable abbrev price (y x : Fin n) : ℕ :=
  if hx : x ∈ marks G y then
    2 * bareDegree G y + ((marks G y).card - 1 - (F y).degree ⟨x,hx⟩)
  else 0

noncomputable def allowance (y : Fin n) : ℕ :=
  if bareDegree G y = 5 then 14 else 11 + bareDegree G y

noncomputable def common (x y : Fin n) : ℕ :=
  (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card

/-- Use the core witnessing y in the live set. At h(y)=8 every
marked neighbour of y, including x, occurs in this core. -/
structure Witness (x y : Fin n) (S : Finset (Fin n)) where
  Q : SimpleGraph (Fin n)
  sub : Q ≤ G
  edge : Q.Adj x y
  live : ∀ z, Q.Adj x z → z ∈ S
  triangles : ∀ z, Q.Adj x z → ∃ a b, a ≠ b ∧ Q.Adj x a ∧ Q.Adj z a ∧
    Q.Adj x b ∧ Q.Adj z b
  costly : price G F y x = 15 → ∀ z, Q.Adj x z → Q.Adj y z →
    9 ≤ G.degree z - bareDegree G z

private theorem price_upper
    (extendsG : ∀ y a b, G.Adj a.val b.val → (F y).Adj a b)
    {x y : Fin n} (hy : y ∈ marks G x) :
    price G F y x + common G x y + 1 ≤ bareDegree G y + G.degree y := by
  obtain ⟨xy,no⟩ := (mem_filter.mp hy).2
  have hx : x ∈ marks G y := mem_filter.mpr ⟨mem_univ _,xy.symm,
    fun h => no ⟨xy,fun ⟨z,zx,zy⟩ => h.2 ⟨z,zy,zx⟩⟩⟩
  let t : {z // z ∈ marks G y} := ⟨x,hx⟩
  have c : common G x y ≤ (F y).degree t := by
    rw [← card_neighborFinset_eq_degree]
    apply le_trans _ (card_image_le (f := Subtype.val))
    apply card_le_card
    intro z hz
    obtain ⟨xz,yz⟩ := (mem_filter.mp hz).2
    let u : {z // z ∈ marks G y} := ⟨z,in_marks G yz xy.symm xz.symm⟩
    exact mem_image.mpr ⟨u,((F y).mem_neighborFinset _ _).mpr
      (extendsG y t u xz),rfl⟩
  have bound := (F y).degree_lt_card_verts t
  rw [Fintype.card_coe] at bound
  let N := G.neighborFinset y
  have b : N.filter (Bare G y) = univ.filter (Bare G y) := by
    ext u
    simp only [N, mem_filter, mem_neighborFinset, mem_univ, true_and]
    exact and_iff_right_of_imp fun h => h.1
  have m : N.filter (fun u => ¬ Bare G y u) = marks G y := by
    ext u
    simp [N, marks]
  have part := card_filter_add_card_filter_not (s := N) (Bare G y)
  rw [b,m] at part
  change bareDegree G y + (marks G y).card = (G.neighborFinset y).card at part
  rw [G.card_neighborFinset_eq_degree] at part
  rw [price,dif_pos hx]
  change 2 * bareDegree G y + ((marks G y).card - 1 - (F y).degree t) + _ + _ ≤ _
  omega

private theorem sum_mono (S : Finset (Fin n)) {a b : Fin n → ℕ}
    (h : ∀ i ∈ S, a i ≤ b i) : ∑ i ∈ S, a i ≤ ∑ i ∈ S, b i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact Nat.add_le_add (h _ (mem_insert_self _ _))
      (ih fun j hj => h _ (mem_insert_of_mem hj))

/-- The gain over 14 on incoming edges from bare-degree-five vertices
is covered by the spare allowance on the remaining live neighbours.
A recipient with an overcharging donor can use a different core for each one. -/
theorem incoming_bound (hd : ∀ y, G.degree y ≤ 13)
    (extendsG : ∀ y a b, G.Adj a.val b.val → (F y).Adj a b)
    (x : Fin n) (S : Finset (Fin n)) (inside : S ⊆ marks G x)
    (witness : ∀ y ∈ S, bareDegree G y = 5 → Nonempty (Witness G F x y S)) :
    (∑ y ∈ S, price G F y x) ≤ ∑ y ∈ S, allowance G y := by
  let sends (y z : Fin n) := bareDegree G y = 5 ∧ price G F y x = 15 ∧
    G.Adj y z ∧ bareDegree G z ≤ 4 ∧ 2 ≤ common G x z
  have charge (y) (hy : y ∈ S) :
      price G F y x + price G F y x + (S.filter (fun z => sends z y)).card ≤
      allowance G y + allowance G y + (S.filter (sends y)).card := by
    have u := price_upper G F extendsG (inside hy)
    have d := hd y
    unfold allowance
    split
    next by5 =>
      obtain ⟨w⟩ := witness y hy by5
      have two (z) (xz : w.Q.Adj x z) : 2 ≤ common G x z := by
        obtain ⟨a,b,ab,xa,za,xb,zb⟩ := w.triangles z xz
        exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,w.sub xa,w.sub za⟩,
          b,mem_filter.mpr ⟨mem_univ _,w.sub xb,w.sub zb⟩,ab⟩
      have c := two y w.edge
      have nil : (S.filter (fun z => sends z y)).card = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro z hz
        have := (mem_filter.mp hz).2.2.2.2.1
        omega
      by_cases big : price G F y x = 15
      · have num : 1 < (S.filter (sends y)).card := by
          obtain ⟨a,b,ab,xa,ya,xb,yb⟩ := w.triangles y w.edge
          have paid (z) (xz : w.Q.Adj x z) (yz : w.Q.Adj y z) :
              z ∈ S.filter (sends y) := by
            have := w.costly big z xz yz
            have := hd z
            exact mem_filter.mpr ⟨w.live z xz,by5,big,w.sub yz,by omega,two z xz⟩
          exact one_lt_card.mpr ⟨a,paid a xa ya,b,paid b xb yb,ab⟩
        omega
      omega
    next =>
      have le : (S.filter (fun z => sends z y)).card ≤ common G x y := by
        apply card_le_card
        intro z hz
        obtain ⟨sz,_,_,zy,_⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (inside sz)).2.1,zy.symm⟩
      by_cases some : (S.filter (fun z => sends z y)).Nonempty
      · obtain ⟨z,hz⟩ := some
        have := (mem_filter.mp hz).2.2.2.2.2
        omega
      have nil := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp some)
      have pos : 0 < common G x y := by
        obtain ⟨xy,no⟩ := (mem_filter.mp (inside hy)).2
        obtain ⟨z,zx,zy⟩ := Classical.byContradiction fun hn => no ⟨xy,hn⟩
        exact card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,zx.symm,zy.symm⟩⟩
      omega
  have total := sum_mono S charge
  simp only [sum_add_distrib,card_filter] at total
  have eq : (∑ y ∈ S, ∑ z ∈ S, if sends z y then 1 else 0) =
      ∑ z ∈ S, ∑ y ∈ S, if sends z y then 1 else 0 := sum_comm
  omega

#print axioms incoming_bound
end Erdos151.Order67.G11.LowerLinks
