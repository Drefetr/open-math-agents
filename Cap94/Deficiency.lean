import GeneralActiveLoad

/-!
# Tagged deficiency identities

For a triangle-free comparison graph with ambient support P,
delete each closed neighbourhood in turn. Every oriented edge
uv survives exactly |P| - d(u) - d(v) times. The endpoint sets
can differ, which handles both a degree sum and an induced sum.
-/

namespace Erdos151.GeneralLower.PaidDeletion.Tagged

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical
noncomputable section

variable {n C m : ℕ} {P S T : Finset (Fin n)} {F : SimpleGraph (Fin n)} {x : Fin n}


def away (F : SimpleGraph (Fin n)) (x y : Fin n) := y ≠ x ∧ ¬ F.Adj x y

def child (F : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) :=
  P.filter (away F x)

def Bounded (F : SimpleGraph (Fin n)) (P : Finset (Fin n)) (C : ℕ) :=
  ∀ A : Finset (Fin n), A ⊆ P → F.IsIndepSet (A : Set (Fin n)) → A.card ≤ C

theorem child_sub (F : SimpleGraph (Fin n)) (inc : S ⊆ P) (x) :
    child F S x ⊆ child F P x := filter_subset_filter _ inc

theorem child_size (F : SimpleGraph (Fin n)) (hx : x ∈ P) :
    (child F P x).card + (P.filter (F.Adj x)).card + 1 = P.card := by
  have miss : x ∈ P \ P.filter (F.Adj x) :=
    mem_sdiff.mpr ⟨hx,fun h => F.irrefl (mem_filter.mp h).2⟩
  have e : child F P x = (P \ P.filter (F.Adj x)).erase x := by
    ext
    simp only [child,mem_filter,away,mem_erase,mem_sdiff]
    tauto
  rw [e]
  have := card_erase_add_one miss
  have := card_sdiff_add_card_eq_card (filter_subset (F.Adj x) P)
  omega

theorem degree_bound (tf : F.CliqueFree 3) (cap : Bounded F P C) (x) :
    (P.filter (F.Adj x)).card ≤ C := by
  apply cap _ (filter_subset _ _)
  intro y hy z hz _ e
  exact tf {x,y,z} (is3Clique_triple_iff.mpr
    ⟨(mem_filter.mp hy).2,(mem_filter.mp hz).2,e⟩)

theorem child_cap (cap : Bounded F P C) (hx : x ∈ P) :
    Bounded F (child F P x) (C-1) := by
  intro A inc ind
  have no (u) (hu : u ∈ A) := (mem_filter.mp (inc hu)).2
  have inP : insert x A ⊆ P :=
    insert_subset hx (inc.trans (filter_subset _ _))
  have ok : F.IsIndepSet (insert x A : Finset _) := by
    intro y hy z hz yz e
    rcases mem_insert.mp hy with rfl|hi
    · exact (no _ ((mem_insert.mp hz).resolve_left yz.symm)).2 e
    rcases mem_insert.mp hz with rfl|hj
    · exact (no _ hi).2 e.symm
    exact ind hi hj yz e
  have h := cap _ inP ok
  rw [card_insert_of_notMem (fun t => (no x t).1 rfl)] at h
  omega

theorem away_edge (tf : F.CliqueFree 3) (x u v : Fin n) :
    (if away F x u ∧ away F x v then incidence F u v else 0) =
      incidence F u v - incidence F u x * incidence F u v -
        incidence F v x * incidence F u v := by
  by_cases e : F.Adj u v
  · by_cases a : F.Adj u x
    · have b : ¬ F.Adj v x := fun b => tf {u,v,x} (is3Clique_triple_iff.mpr ⟨e,a,b⟩)
      simp [away,incidence,e,a.symm,a,b]
    by_cases b : F.Adj v x
    · simp [away,incidence,e,b.symm,a,b]
    have nx : u ≠ x := fun t => b (t ▸ e.symm)
    have ny : v ≠ x := fun t => a (t ▸ e)
    simp [away,incidence,e,nx,ny,a,b,show ¬ F.Adj x u from mt Adj.symm a,
      show ¬ F.Adj x v from mt Adj.symm b]
  simp [incidence,e]

theorem survive_edge (tf : F.CliqueFree 3) (P : Finset (Fin n)) (u v) :
    (∑ x ∈ P, if away F x u ∧ away F x v then incidence F u v else 0) =
      (P.card : ℤ)*incidence F u v - into F P u*incidence F u v -
        into F P v*incidence F u v := by
  simp_rw [away_edge tf]
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,← sum_mul]
  rfl

theorem cut_children (tf : F.CliqueFree 3) (P S T : Finset (Fin n)) :
    (∑ x ∈ P, cutMass F (child F S x) (child F T x)) =
    (P.card : ℤ)*cutMass F S T - (∑ u ∈ S, into F P u * into F T u) -
      ∑ v ∈ T, into F P v * into F S v := by
  have one (x : Fin n) : cutMass F (child F S x) (child F T x) =
      ∑ u ∈ S, ∑ v ∈ T, if away F x u ∧ away F x v then incidence F u v else 0 := by
    unfold cutMass child into
    simp_rw [sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases h : away F x u <;> simp [h]
  have col : (∑ u ∈ S, ∑ v ∈ T, into F P v * incidence F u v) =
      ∑ v ∈ T, into F P v * into F S v := by
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    unfold into
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by simp only [incidence,F.adj_comm u v]
  simp_rw [one]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext u
    rw [sum_comm]
  simp_rw [survive_edge tf P,sum_sub_distrib,← mul_sum]
  rw [col]
  rfl

theorem tags_children (F : SimpleGraph (Fin n)) (inc : S ⊆ P) :
    (∑ x ∈ P, ((child F S x).card : ℤ)) =
      ((P.card : ℤ)-1)*S.card - cutMass F S P := by
  have count (x) : ((child F S x).card : ℤ) =
      ∑ u ∈ S, if away F x u then (1 : ℤ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp_rw [count]
  rw [sum_comm]
  have eq (u) (hu : u ∈ S) : (∑ x ∈ P, if away F x u then (1 : ℤ) else 0) =
      ((P.card : ℤ)-1) - into F P u := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,into_card]
    rw [show P.filter (fun x => away F x u) = child F P u by
      ext x
      simp [child,away,ne_comm,F.adj_comm]]
    have := child_size F (inc hu)
    omega
  rw [sum_congr rfl eq,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm]
  rfl

end
end Erdos151.GeneralLower.PaidDeletion.Tagged
