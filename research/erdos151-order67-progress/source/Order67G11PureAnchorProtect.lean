import Order67G11PureAnchorSupport
import Order67G11Spare

/-! Every full private group has a neighbour shielding it from each
zero-contact outsider. If all shields were bare they would force a
new high vertex with no common neighbour with the pure root. -/
namespace Erdos151.Order67.G11.PureAnchor
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

noncomputable def full (G : SimpleGraph V) (x : V) :=
  (S G x).filter (fun y => m G x y = 0)

noncomputable def A (G : SimpleGraph V) (x z : V) :=
  (S G x).filter fun a => G.Adj a z

noncomputable def rZ (G : SimpleGraph V) (x z : V) := ((Z G x).filter (G.Adj z)).card

noncomputable def loadZ (G : SimpleGraph V) (x z : V) :=
  rZ G x z + (A G x z).card + (full G x).card

variable {G : SimpleGraph V} {x y z : V}

theorem full_size (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (hy : y ∈ full G x) :
    (P G x y).card = r G x := by
  obtain ⟨sy,eq⟩ := mem_filter.mp hy
  have := card_P pure cap sy
  unfold m at eq
  omega

theorem P_disjoint_Z (hy : y ∈ S G x) : Disjoint (P G x y) (Z G x) :=
  disjoint_left.mpr fun _ hp hz => zero_contact hy hz (private_contact hp).1

theorem P_disjoint {a : V} (hy : y ∈ S G x) (ne : y ≠ a) :
    Disjoint (P G x y) (P G x a) := by
  refine disjoint_left.mpr fun p hp ha => ne ?_
  exact (mem_filter.mp ha).2.2 y hy (private_contact hp).1

theorem private_independent (G : SimpleGraph V) (x y : V) : G.IsIndepSet (P G x y) := by
  intro a ha b hb _ e
  exact (private_contact ha).1.2 ⟨b,(private_contact hb).1.1.symm,e.symm⟩

theorem protect (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (hz : z ∈ Z G x) (hy : y ∈ full G x) :
    ∃ p ∈ P G x y, G.Adj z p ∧ (Bare G z p ∨
      ∃ a ∈ (S G x).erase y, G.Adj z a ∧ G.Adj p a) := by
  by_contra no
  let B := (S G x).erase y
  have sy := (mem_filter.mp hy).1
  have i : G.IsIndepSet B := fun _ ha _ hb =>
    independent pure (mem_of_mem_erase ha) (mem_of_mem_erase hb)
  have j := private_independent G x y
  have safe : Safe G (B ∪ P G x y) :=
    safe_union_of_independent i j (fun a ha p hp => (private_contact hp).2 a ha)
  have ext : Safe G (insert z (B ∪ P G x y)) := by
    apply safe_insert safe
    · intro p hp e
      rcases mem_union.mp hp with h|h
      · exact zero_contact (mem_of_mem_erase h) hz ⟨e.1.symm,fun ⟨w,a,b⟩ => e.2 ⟨w,b,a⟩⟩
      exact no ⟨p,h,e.1,Or.inl e⟩
    · rintro a ha b hb ⟨za,zb,ab⟩
      rcases mem_union.mp ha with h|h <;> rcases mem_union.mp hb with g|g
      · exact i h g ab.ne ab
      · exact no ⟨b,g,zb,Or.inr ⟨a,h,za,ab.symm⟩⟩
      · exact no ⟨a,h,za,Or.inr ⟨b,g,zb,ab⟩⟩
      · exact j h g ab.ne ab
  have nz : z ∉ B ∪ P G x y := by
    intro h
    rcases mem_union.mp h with b|p
    · exact disjoint_left.mp (disjoint_Z G x) (mem_of_mem_erase b) hz
    exact disjoint_left.mp (P_disjoint_Z sy) p hz
  have num := cap _ ext
  rw [card_insert_of_notMem nz,
    card_union_of_disjoint ((disjoint_P G x y).mono_left (erase_subset y _)),
    card_erase_of_mem sy,card_S,full_size pure cap hy,r] at num
  omega

/-- A lower bound by counting disjoint subfamilies of the full private groups. -/
theorem count_private (G : SimpleGraph V) (x : V) (F : V → Finset V)
    (sub : ∀ y ∈ full G x, F y ⊆ P G x y) :
    ((full G x).biUnion F).card = ∑ y ∈ full G x, (F y).card := by
  apply card_biUnion
  intro y hy a ha ne
  exact (P_disjoint (mem_filter.mp hy).1 ne).mono (sub y hy) (sub a ha)

theorem A_nonempty (spare : Spare G) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : 6 ≤ G.degree x)
    (f : 6 ≤ (full G x).card) (hz : z ∈ Z G x) : (A G x z).Nonempty := by
  by_contra empty
  let F := fun y => (P G x y).filter (Bare G z)
  have step (y) (hy : y ∈ full G x) : 1 ≤ (F y).card := by
    obtain ⟨p,hp,zp,e|⟨a,ha,za,_⟩⟩ := protect pure cap hz hy
    · exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,e⟩⟩
    exact (empty ⟨a,mem_filter.mpr ⟨mem_of_mem_erase ha,za.symm⟩⟩).elim
  have total : (full G x).card ≤ ((full G x).biUnion F).card := by
    rw [count_private G x F (fun _ _ => filter_subset _ _)]
    simpa using sum_le_sum step
  have high : 6 ≤ bareDegree G z := by
    apply (f.trans total).trans
    apply card_le_card
    intro p hp
    obtain ⟨y,_,py⟩ := mem_biUnion.mp hp
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp py).2⟩
  obtain ⟨ne,no⟩ := (mem_filter.mp (mem_filter.mp hz).1).2
  obtain ⟨y,xy,zy⟩ := spare x z (pure ▸ d) high ne.symm no
  exact empty ⟨y,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,zy.symm⟩⟩

#print axioms protect
#print axioms A_nonempty
end Erdos151.Order67.G11.PureAnchor
