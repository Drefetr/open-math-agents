import NestedRamsey
import NestedFull
import Intrinsic20

/-! Retain an independent set of marked neighbours at a pivot. Each
    independent set in either signed side then extends by the pivot. -/
namespace Erdos151.Cap21.Nested
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralAllowance
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical
noncomputable section

variable {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n} {T P : Finset (Fin n)}

def link (G : SimpleGraph (Fin n)) (x : Fin n) :=
  (activeSet G).filter ((markedGraph G).Adj x)

def kept (G : SimpleGraph (Fin n)) (x : Fin n) (T : Finset (Fin n)) :=
  outer G univ x ∪ T

theorem link_card : (link G x).card = (cutRow G x).q := rfl

theorem link_near (y) (hy : y ∈ link G x) : G.Adj x y := (mem_filter.mp hy).2.1

theorem keep_size (sub : T ⊆ link G x) :
    (kept G x T).card = n-1-G.degree x+T.card := by
  have sep : Disjoint (outer G univ x) T :=
    disjoint_left.mpr fun y hy t => (mem_outer.mp hy).2.2 (link_near y (sub t))
  have notin : x ∉ (univ.filter (G.Adj x)) := by simp
  have out : x ∈ univ \ univ.filter (G.Adj x) := mem_sdiff.mpr ⟨mem_univ _,notin⟩
  rw [kept,card_union_of_disjoint sep,outer,card_erase_of_mem out,card_sdiff_of_subset
    (subset_univ _),card_univ,Fintype.card_fin,← neighborFinset_eq_filter,card_neighborFinset_eq_degree]
  omega

theorem active_size (sub : T ⊆ link G x) (xa : x ∈ activeSet G) :
    (kept G x T ∩ activeSet G).card + 1 + (cutRow G x).q + (cutRow G x).a =
      supportSize G + T.card := by
  have sep : Disjoint (outer G univ x ∩ activeSet G) T :=
    disjoint_left.mpr fun y hy t => (mem_outer.mp (mem_inter.mp hy).1).2.2 (link_near y (sub t))
  have eq : kept G x T ∩ activeSet G = (outer G univ x ∩ activeSet G) ∪ T := by
    rw [kept,union_inter_distrib_right,inter_eq_left.mpr (sub.trans (filter_subset ..))]
  have p : outer G univ x ∩ activeSet G = ((activeSet G) \ (activeSet G).filter (G.Adj x)).erase x := by
    ext y
    simp [mem_outer,ne_comm]
    tauto
  have out : x ∈ (activeSet G) \ (activeSet G).filter (G.Adj x) := by simp [xa]
  rw [eq,card_union_of_disjoint sep,p]
  have c := card_erase_add_one out
  have d := card_le_card (filter_subset (G.Adj x) (activeSet G))
  have j := degTo_partition G (activeSet G) x
  change ((activeSet G).filter (G.Adj x)).card = (cutRow G x).a+(cutRow G x).q at j
  rw [card_sdiff_of_subset (filter_subset ..)] at c
  rw [show supportSize G = (activeSet G).card from rfl]
  omega

theorem cap_kept (sub : T ⊆ link G x) (ind : G.IsIndepSet (T : Set (Fin n)))
    (cap : graphCap G 21) {D c} (t : Trim G (kept G x T) D c) (b : Bool)
    (Y : Finset (Fin n)) (inc : Y ⊆ kept G x T) (good : (side t b).IsIndepSet Y) :
    Y.card ≤ 20 := by
  have nx : x ∉ Y := by
    intro yes
    rcases mem_union.mp (inc yes) with h|h
    · exact (mem_outer.mp h).2.1 rfl
    · exact G.irrefl (link_near x (sub h))
  have adj {y} (hy : y ∈ Y) (a : G.Adj x y) : y ∈ T :=
    (mem_union.mp (inc hy)).resolve_left fun h => (mem_outer.mp h).2.2 a
  have miss {y z} (hy : y ∈ Y) (hz : z ∈ Y) (a : G.Adj x y) (a' : G.Adj x z) (e : G.Adj y z) :
      False := ind (adj hy a) (adj hz a') e.ne e
  have bare {y} (hy : y ∈ Y) (e : graphBare G x y) : False :=
    e.2 (mem_filter.mp (sub (adj hy e.1))).2.2
  have safe : graphSafe G (· ∈ insert x Y) := by
    constructor
    · intro y hy z hz w hw tri
      obtain ⟨yz,zw,wy⟩ := tri
      rcases mem_insert.mp hy with rfl|hy'
      · exact miss ((mem_insert.mp hz).resolve_left yz.ne.symm)
          ((mem_insert.mp hw).resolve_left wy.ne) yz wy.symm zw
      rcases mem_insert.mp hz with rfl|hz'
      · exact miss ((mem_insert.mp hw).resolve_left zw.ne.symm) hy' zw yz.symm wy
      rcases mem_insert.mp hw with rfl|hw'
      · exact miss hy' hz' wy zw.symm yz
      have no {u v} (hu : u ∈ Y) (hv : v ∈ Y) (e : D.Adj u v ∧ c u v = b) : False :=
        good hu hv e.1.ne ⟨Or.inr e, inc hu, inc hv⟩
      exact (t.both y z w (inc hy') (inc hz') (inc hw') yz zw wy b).elim
        (no hy' hz') (fun h => h.elim (no hz' hw') (no hw' hy'))
    · intro y hy z hz e
      rcases mem_insert.mp hy with rfl|hy'
      · exact bare ((mem_insert.mp hz).resolve_left e.1.ne.symm) e
      rcases mem_insert.mp hz with rfl|hz'
      · exact bare hy' (graphBare_symm _ e)
      exact good hy' hz' e.1.ne ⟨Or.inl e,inc hy',inc hz'⟩
  have h := cap _ safe
  rw [show gcount (· ∈ insert x Y) = (insert x Y).card by
    unfold gcount graphSupport
    congr 1
    ext z
    simp,card_insert_of_notMem nx] at h
  omega

theorem kept_cost (sub : T ⊆ link G x) (ind : G.IsIndepSet (T : Set (Fin n)))
    (cap : graphCap G 21) (ok : GraphColourable (restrict (markedGraph G) (kept G x T))) :
    4*(flo20 (kept G x T).card:ℤ) ≤ loadOn G (kept G x T) (kept G x T) := by
  obtain ⟨c,h⟩ := ok
  let t := untrimmed h
  have bound (b : Bool) : 2*(flo20 (kept G x T).card:ℤ) ≤
      ∑ y ∈ kept G x T, (graphDegree (side t b) y : ℤ) := by
    rw [deg_sum (G:=side t b) (fun _ _ e => e.2)]
    have a := floor20 _ _ _ rfl (side_triangleFree t b) (fun _ _ e => e.2) (cap_kept sub ind cap t b)
    unfold graphEdgeCount
    omega
  rw [← sides_active_load (Subset.refl _) t]
  linarith only [bound true,bound false]

#print axioms cap_kept
#print axioms kept_cost
end
end Erdos151.Cap21.Nested
