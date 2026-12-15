import Order67G11CoreExcessSound
import Order67G11CoreSixData
import Order67G11ActiveFourBridge

/-! Use one labelled copy of a physical link. Degree in the link equals
codegree in the core, and the sum is twice the incident triangle count. -/
namespace Erdos151.Order67.G11Core.Excess
open Finset SimpleGraph
open scoped Classical
variable {m n : Nat} {G Q : SimpleGraph (Fin n)} {v : Fin n}

noncomputable def cd (Q : SimpleGraph (Fin n)) (v x : Fin n) :=
  ((Q.neighborFinset v).filter (Q.Adj x)).card

noncomputable def score (Q : SimpleGraph (Fin n)) (v : Fin n) :=
  ∑ x ∈ Q.neighborFinset v, cd Q v x

theorem cd_symm (Q : SimpleGraph (Fin n)) (a b : Fin n) : cd Q a b = cd Q b a := by
  unfold cd
  congr 1
  ext
  simp [and_comm]

theorem score_total (core : Critical G Q) :
    ∃ r : Nat, Q.edgeFinset.card ≤ r ∧ ∑ v ∈ active Q, score Q v = 6*r := by
  have rank := OMA.ramsey_core_incident_triangle_count Q core.oma_bad core.oma_del univ
  have all : Clique151Rank.selected Q univ = Q.edgeFinset := by
    ext e
    simp only [Clique151Rank.selected,mem_filter]
    refine ⟨And.left,fun h => ⟨h,?_⟩⟩
    rcases e with ⟨a,b⟩
    exact ⟨a,mem_univ _,by simp⟩
  rw [all] at rank
  refine ⟨_,rank,?_⟩
  have h := Clique151Rank.global_weight_sum Q univ
  rw [← h]
  refine (sum_subset (subset_univ _) ?_).trans (sum_congr rfl ?_)
  · intro v _ hv
    have zero : (Q.neighborFinset v).card = 0 := by
      rw [card_neighborFinset_eq_degree]
      simp [active] at hv
      omega
    simp [score,card_eq_zero.mp zero]
  · intro v _
    have h := FullNeighborhood.Case53Support.link_eq_twice_tri Q v
    simpa [score,cd,Clique151Rank.triangleWeight,mul_comm] using h

structure Chart (Q : SimpleGraph (Fin n)) (v : Fin n) (m : Nat) where
  f : Fin m → Fin n
  inj : Function.Injective f
  adj : ∀ i, Q.Adj v (f i)
  onto : ∀ x, Q.Adj v x → ∃ i, f i = x
  full : Profile (Q.comap f) ∧
    (∀ p : Tree m, valid 0 0 p = true → study 0 p = true → Studied (Q.comap f))

theorem Chart.ok (ch : Chart Q v m) : Profile (Q.comap ch.f) := ch.full.1

theorem Chart.allowed (ch : Chart Q v 8) :
    ∃ y ∈ allowed8, rel (Q.comap ch.f) = (fun i j => i != j && Nine.atBit y i j) := by
  obtain ⟨y,eq,row⟩ := ch.full.2 plan8 checked8 studied8
  have mem : allowed8.contains y = true := (Bool.and_eq_true_iff.mp row).1
  exact ⟨y,by simpa using mem,eq⟩

theorem Chart.budget (ch : Chart Q v 8) : lightBudget (rel (Q.comap ch.f)) = true := by
  obtain ⟨y,_,row⟩ := ch.full.2 plan8 checked8 studied8
  exact (Bool.and_eq_true_iff.mp row).2

theorem cd_at {f : Fin m → Fin n} (inj : Function.Injective f)
    (adj : ∀ i, Q.Adj v (f i)) (onto : ∀ x, Q.Adj v x → ∃ i, f i = x) (i) :
    (Q.comap f).degree i = cd Q v (f i) := by
  rw [← card_neighborFinset_eq_degree]
  apply card_bij (fun j _ => f j)
  · intro j hj
    exact mem_filter.mpr ⟨(Q.mem_neighborFinset _ _).mpr (adj j),
      ((Q.comap f).mem_neighborFinset _ _).mp hj⟩
  · exact fun _ _ _ _ eq => inj eq
  · intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨j,rfl⟩ := onto x ((Q.mem_neighborFinset _ _).mp a)
    exact ⟨j,((Q.comap f).mem_neighborFinset _ _).mpr b,rfl⟩

theorem chart_exists (core : Critical G Q) (hv : v ∈ active Q) (hm : Q.degree v = m)
    (small : m ≤ 9) (t : Tree m) (cert : valid 0 0 t = true) :
    Nonempty (Chart Q v m) := by
  let E := Fin m ≃ Q.neighborSet v
  have non : Nonempty E := ⟨Fintype.equivFinOfCardEq ((Q.card_neighborSet_eq_degree v).trans hm) |>.symm⟩
  let value (e : E) := code (rel (Q.comap (fun i => (e i).val)))
  obtain ⟨e,_,maximal⟩ := exists_max_image (s := univ) value (univ_nonempty_iff.mpr non)
  let f (i : Fin m) := (e i).val
  have inj : Function.Injective f := fun _ _ eq => e.injective (Subtype.ext eq)
  have adj (i) : Q.Adj v (f i) := (e i).property
  have onto (x) (h : Q.Adj v x) : ∃ i, f i = x :=
    ⟨e.symm ⟨x,h⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  refine ⟨f,inj,adj,onto,full_sound small ?_ ?_ ?_ ?_ t cert⟩
  · intro T ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    exact FullNeighborhood.Case53Support.not_four_clique core.four (adj a) (adj b) (adj c) ab ac bc
  · rintro ⟨side,a,b,h⟩
    apply core.not_near hv
    refine ⟨fun z => side (e.symm z),e a,e b,?_⟩
    intro x y xy same
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    simp only [e.symm_apply_apply] at same
    simpa only [e.injective.eq_iff] using h i j xy same
  · intro i
    refine le_trans ?_ (cd_at inj adj onto i).ge
    obtain ⟨a,b,ne,va,ia,vb,ib⟩ := core.triangles _ _ (adj i)
    exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨(Q.mem_neighborFinset _ _).mpr va,ia⟩,
      b,mem_filter.mpr ⟨(Q.mem_neighborFinset _ _).mpr vb,ib⟩,ne⟩
  · intro p
    exact maximal (p.trans e) (mem_univ _)

theorem Chart.degree (ch : Chart Q v m) (i) :
    deg (rel (Q.comap ch.f)) i = cd Q v (ch.f i) :=
  (deg_eq _ _).trans (cd_at ch.inj ch.adj ch.onto i)

theorem Chart.total (ch : Chart Q v m) : mass (rel (Q.comap ch.f)) = score Q v := by
  rw [mass,← List.sum_toFinset _ (List.nodup_finRange m),List.toFinset_finRange]
  apply sum_bij (fun i _ => ch.f i)
  · exact fun i _ => (Q.mem_neighborFinset _ _).mpr (ch.adj i)
  · exact fun _ _ _ _ eq => ch.inj eq
  · intro x hx
    obtain ⟨i,rfl⟩ := ch.onto x ((Q.mem_neighborFinset _ _).mp hx)
    exact ⟨i,mem_univ _,rfl⟩
  · exact fun i _ => ch.degree i

theorem Chart.hub_bound (ch : Chart Q v 9) : score Q v ≤ 32 := by
  obtain ⟨y,_,row⟩ := ch.full.2 plan9 checked9 studied9
  rw [← ch.total]
  exact of_decide_eq_true row

#print axioms Chart.allowed
#print axioms Chart.hub_bound
#print axioms chart_exists
#print axioms score_total
end Erdos151.Order67.G11Core.Excess
