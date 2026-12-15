import Order67Generalisation12TriangleBound
import Order67Generalisation12ContactBounds
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Order67Generalisation12ContactObjects
import Order67Generalisation12ContactCount
import Order67Reduction

/-! The G12 per-root charge argument: addable pool, repair groups, half charges, and the clipped contact lower bound. -/

namespace Erdos151.Order67.G12
open Finset SimpleGraph
open scoped Classical

variable {n s : ℕ}


private theorem capacity_of_meeting_pool (G : SimpleGraph (Fin n)) (A R S C : Finset (Fin n))
    (hRS : Disjoint R S) (hRC : Disjoint R C) (hSC : Disjoint S C)
    (hDeg : ∀ a ∈ A, G.degree a ≤ s) (hMeet : ∀ x ∈ C, ∃ a ∈ A, G.Adj a x) :
    (∑ a ∈ A,(R.filter (G.Adj a)).card)+(∑ a ∈ A,(S.filter (G.Adj a)).card)+C.card ≤ s * A.card := by
  classical
  have hEach (a : Fin n) (ha : a∈A) :
      (R.filter (G.Adj a)).card + (S.filter (G.Adj a)).card + (C.filter (G.Adj a)).card ≤ s := by
    have h₁ : Disjoint (R.filter (G.Adj a)) (S.filter (G.Adj a)) :=
      hRS.mono (filter_subset _ _) (filter_subset _ _)
    have h₂ : Disjoint (R.filter (G.Adj a) ∪ S.filter (G.Adj a)) (C.filter (G.Adj a)) :=
      disjoint_union_left.mpr ⟨hRC.mono (filter_subset _ _) (filter_subset _ _),
        hSC.mono (filter_subset _ _) (filter_subset _ _)⟩
    rw [←card_union_of_disjoint h₁,←card_union_of_disjoint h₂]
    apply le_trans (card_le_card (t := G.neighborFinset a) ?_)
    · simpa using hDeg a ha
    · intro x hx
      rcases mem_union.mp hx with h | h
      · rcases mem_union.mp h with h | h <;> exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2
      · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2
  have hCross : (∑ a ∈ A,(C.filter (G.Adj a)).card) = ∑ x ∈ C,(A.filter fun a => G.Adj a x).card := by
    simp only [card_filter]; exact sum_comm
  have hPay := sum_le_sum (s:=C) (f:=fun _ => 1) (g:=fun x => (A.filter fun a => G.Adj a x).card)
    (fun x hx => by
      obtain ⟨a,ha,hax⟩ := hMeet x hx
      exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hax⟩⟩)
  simp only [sum_const,smul_eq_mul,mul_one] at hPay
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,hCross] at hSum
  rw [Nat.mul_comm A.card] at hSum
  omega



private theorem pool_degree_defects (G : SimpleGraph (Fin n)) {R A : Finset (Fin n)} (hA : A ⊆ R)
    (hInd : G.IsIndepSet A)
    (hMax : ∀ x ∈ R \ A, ∃ a ∈ A, G.Adj a x) :
    2 * (R.card-A.card) ≤ (∑ a ∈ A,(R.filter (G.Adj a)).card) +
      (∑ a ∈ A,((R \ A).filter fun x => G.Adj a x ∧ (A.filter fun z => G.Adj z x).card=1).card) := by
  classical
  let T := R \ A
  let f (x : Fin n) := (A.filter fun z => G.Adj z x).card
  have hRow (a : Fin n) (ha : a∈A) : R.filter (G.Adj a) = T.filter (G.Adj a) := by
    ext x
    simp only [T,mem_filter,mem_sdiff]
    exact ⟨fun h => ⟨⟨h.1,fun hx => hInd ha hx h.2.ne h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have sumR : (∑ a ∈ A,(R.filter (G.Adj a)).card) = ∑ x ∈ T,f x := by
    rw [sum_congr rfl (fun a ha => congrArg card (hRow a ha))]
    simp only [f,card_filter]
    exact sum_comm
  have sumP : (∑ a ∈ A,(T.filter fun x => G.Adj a x ∧ f x=1).card) =
      ∑ x ∈ T,if f x=1 then 1 else 0 := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    by_cases he : f x=1
    · rw [if_pos he]
      simp only [he,and_true]
      simpa only [f,card_filter] using he
    · simp [he]
  change _ ≤ _ + ∑ a ∈ A,(T.filter fun x => G.Adj a x ∧ f x=1).card
  rw [sumR,sumP,←sum_add_distrib]
  have he := sum_le_sum (s:=T) (f:=fun _ => 2) (g:=fun x => f x+(if f x=1 then 1 else 0))
    (fun x hx => by
      obtain ⟨a,ha,he⟩ := hMax x hx
      have hp : 0<f x := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,he⟩⟩
      split <;> omega)
  simpa [T,card_sdiff_of_subset hA,Nat.mul_comm] using he

private theorem charge_bare_symm {G : SimpleGraph (Fin n)} {a b : Fin n} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨w, hwb, hwa⟩ => h.2 ⟨w, hwa, hwb⟩⟩

private theorem charge_safe_insert_compatible {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x : Fin n} (hS : Erdos151.Order67.Safe G S) (hx : x ∉ S)
    (hNoBare : ∀ y ∈ S, ¬ Bare G x y)
    (hNoTriangle : ∀ y ∈ S, ∀ z ∈ S,
      ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)) :
    Erdos151.Order67.Safe G (insert x S) := by
  constructor
  · intro a ha b hb c hc hTri
    simp only [Finset.mem_insert] at ha hb hc
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact G.irrefl hTri.1
      · rcases hc with rfl | hc
        · exact G.irrefl hTri.2.1
        · exact hNoTriangle b hb c hc hTri
    · rcases hb with rfl | hb
      · rcases hc with rfl | hc
        · exact G.irrefl hTri.2.2
        · apply hNoTriangle a ha c hc
          exact ⟨hTri.1.symm, hTri.2.2, hTri.2.1⟩
      · rcases hc with rfl | hc
        · apply hNoTriangle a ha b hb
          exact ⟨hTri.2.1.symm, hTri.2.2.symm, hTri.1⟩
        · exact hS.1 a ha b hb c hc hTri
  · intro a ha b hb hab
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact (G.irrefl hab.1).elim
      · exact hNoBare b hb hab
    · rcases hb with rfl | hb
      · exact hNoBare a ha (charge_bare_symm hab)
      · exact hS.2 a ha b hb hab

noncomputable def addableSet (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (coverOutsiders G v).filter fun x => Erdos151.Order67.Safe G (insert x (G.neighborFinset v))

theorem mem_coverOutsiders {G : SimpleGraph (Fin n)} {v x : Fin n} :
    x ∈ coverOutsiders G v ↔ x ≠ v ∧ ¬ G.Adj v x := by
  simp [coverOutsiders, eq_comm]

theorem addable_iff_zero_contacts (G : SimpleGraph (Fin n)) (v x : Fin n)
    (hS : Erdos151.Order67.Safe G (G.neighborFinset v))
    (hx : x ∈ coverOutsiders G v) :
    Erdos151.Order67.Safe G (insert x (G.neighborFinset v)) ↔
      contactB G v x = 0 ∧ contactU G v x = 0 := by
  constructor
  · intro hAdd
    have hB : contactB G v x = 0 := by
      rw [contactB]
      apply Finset.card_eq_zero.mpr
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨hyS, hyBare⟩ := mem_filter.mp hy
      exact hAdd.2 x (mem_insert_self _ _) y (mem_insert_of_mem hyS) hyBare
    have hU : contactU G v x = 0 := by
      rw [contactU]
      apply Finset.card_eq_zero.mpr
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨hyCommon, z, hzCommon, hyz⟩ := mem_filter.mp hy
      obtain ⟨hyv, hyx⟩ := by
        simpa only [commonNeighbours, mem_filter, mem_univ, true_and] using hyCommon
      obtain ⟨hzv, hzx⟩ := by
        simpa only [commonNeighbours, mem_filter, mem_univ, true_and] using hzCommon
      exact hAdd.1 x (mem_insert_self _ _) y (mem_insert_of_mem ((G.mem_neighborFinset v y).mpr hyv))
        z (mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hzv))
        ⟨hyx, hzx, hyz⟩
    exact ⟨hB, hU⟩
  · rintro ⟨hB, hU⟩
    have hxProps := (mem_coverOutsiders (G := G) (v := v) (x := x)).mp hx
    have hxNotS : x ∉ G.neighborFinset v := by
      intro hxS
      exact hxProps.2 ((G.mem_neighborFinset v x).mp hxS)
    have hNoBare : ∀ y ∈ G.neighborFinset v, ¬ Bare G x y := by
      intro y hy hyBare
      have : 1 ≤ contactB G v x := by
        rw [contactB]
        exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hyBare⟩⟩
      omega
    have hNoTri : ∀ y ∈ G.neighborFinset v, ∀ z ∈ G.neighborFinset v,
        ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) := by
      intro y hy z hz hTri
      have hyz : y ≠ z := by
        intro heq
        subst z
        exact G.irrefl hTri.2.2
      have hyCommon : y ∈ commonNeighbours G v x := by
        simp only [commonNeighbours, mem_filter, mem_univ, true_and]
        exact ⟨(G.mem_neighborFinset v y).mp hy, hTri.1⟩
      have hzCommon : z ∈ commonNeighbours G v x := by
        simp only [commonNeighbours, mem_filter, mem_univ, true_and]
        exact ⟨(G.mem_neighborFinset v z).mp hz, hTri.2.1⟩
      have : 1 ≤ contactU G v x := by
        rw [contactU]
        exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hyCommon, z, hzCommon, hTri.2.2⟩⟩
      omega
    exact charge_safe_insert_compatible hS hxNotS hNoBare hNoTri


noncomputable def repairGroup (G : SimpleGraph (Fin n)) (v y : Fin n) : Finset (Fin n) :=
  (coverOutsiders G v \ addableSet G v).filter
    fun x => Erdos151.Order67.Safe G (insert x ((G.neighborFinset v).erase y))

noncomputable def charge2 (G : SimpleGraph (Fin n)) (v x : Fin n) : ℕ :=
  ∑ y ∈ G.neighborFinset v,
    if x ∈ repairGroup G v y then (if Bare G x y then 2 else 1) else 0

theorem mem_repairGroup {G : SimpleGraph (Fin n)} {v y x : Fin n} :
    x ∈ repairGroup G v y ↔
      x ∈ coverOutsiders G v ∧ x ∉ addableSet G v ∧
        Erdos151.Order67.Safe G (insert x ((G.neighborFinset v).erase y)) := by
  simp [repairGroup, and_assoc]

theorem meets_of_mem_repairGroup (G : SimpleGraph (Fin n)) (v y x : Fin n)
    (hS : Erdos151.Order67.Safe G (G.neighborFinset v))
    (hy : y ∈ G.neighborFinset v) (hx : x ∈ repairGroup G v y) :
    G.Adj x y := by
  by_contra hAdj
  obtain ⟨hxOut, hxNotAdd, hSafeX⟩ := (mem_repairGroup (G := G) (v := v) (y := y) (x := x)).mp hx
  have hxProps := (mem_coverOutsiders (G := G) (v := v) (x := x)).mp hxOut
  have hxNotS : x ∉ G.neighborFinset v := by
    intro hxS
    exact hxProps.2 ((G.mem_neighborFinset v x).mp hxS)
  have hxNeY : x ≠ y := by
    intro h
    subst h
    exact hxNotS hy
  have hyNotX : y ∉ insert x ((G.neighborFinset v).erase y) := by
    intro h
    rcases mem_insert.mp h with rfl | hErase
    · exact hxNeY rfl
    · exact (mem_erase.mp hErase).1 rfl
  have hNoBare : ∀ z ∈ insert x ((G.neighborFinset v).erase y), ¬ Bare G y z := by
    intro z hz hBare
    rcases mem_insert.mp hz with rfl | hzErase
    · exact hAdj hBare.1.symm
    · have hzS : z ∈ G.neighborFinset v := (mem_erase.mp hzErase).2
      exact hS.2 y hy z hzS hBare
  have hNoTri : ∀ a ∈ insert x ((G.neighborFinset v).erase y),
      ∀ b ∈ insert x ((G.neighborFinset v).erase y),
        ¬ (G.Adj y a ∧ G.Adj y b ∧ G.Adj a b) := by
    intro a ha b hb hTri
    rcases mem_insert.mp ha with rfl | haErase <;> rcases mem_insert.mp hb with rfl | hbErase
    · exact hAdj hTri.1.symm
    · exact hAdj hTri.1.symm
    · exact hAdj hTri.2.1.symm
    · exact hS.1 y hy a (mem_erase.mp haErase).2 b (mem_erase.mp hbErase).2 hTri
  have hSafeY := charge_safe_insert_compatible hSafeX hyNotX hNoBare hNoTri
  have hEq : insert y (insert x ((G.neighborFinset v).erase y)) =
      insert x (G.neighborFinset v) := by
    ext z
    simp only [mem_insert, mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨hzy, hzS⟩)
      · exact Or.inr hy
      · exact Or.inl rfl
      · exact Or.inr hzS
    · rintro (rfl | hzS)
      · exact Or.inr (Or.inl rfl)
      · by_cases hzy : z = y
        · exact Or.inl hzy
        · exact Or.inr (Or.inr ⟨hzy, hzS⟩)
  rw [hEq] at hSafeY
  exact hxNotAdd (mem_filter.mpr ⟨hxOut, hSafeY⟩)


theorem not_adj_of_bare_root {G : SimpleGraph (Fin n)} {v y z : Fin n}
    (hBare : Bare G v y) (hz : z ∈ G.neighborFinset v) : ¬ G.Adj y z := by
  intro hyz
  exact hBare.2 ⟨z, ((G.mem_neighborFinset v z).mp hz).symm, hyz.symm⟩

theorem bare_of_mem_repairGroup_of_bare_root (G : SimpleGraph (Fin n)) (v y x : Fin n)
    (hS : Erdos151.Order67.Safe G (G.neighborFinset v))
    (hyBare : Bare G v y) (hx : x ∈ repairGroup G v y) :
    Bare G x y := by
  by_contra hNotBare
  have hyS : y ∈ G.neighborFinset v := (G.mem_neighborFinset v y).mpr hyBare.1
  have hxy : G.Adj x y := meets_of_mem_repairGroup G v y x hS hyS hx
  obtain ⟨hxOut, hxNotAdd, hSafeX⟩ :=
    (mem_repairGroup (G := G) (v := v) (y := y) (x := x)).mp hx
  have hxProps := (mem_coverOutsiders (G := G) (v := v) (x := x)).mp hxOut
  have hxNotS : x ∉ G.neighborFinset v := by
    intro hxS
    exact hxProps.2 ((G.mem_neighborFinset v x).mp hxS)
  have hNoBare : ∀ z ∈ G.neighborFinset v, ¬ Bare G x z := by
    intro z hz hBareXZ
    by_cases hzy : z = y
    · subst z
      exact hNotBare hBareXZ
    · have hzErase : z ∈ (G.neighborFinset v).erase y := mem_erase.mpr ⟨hzy, hz⟩
      exact hSafeX.2 x (mem_insert_self _ _) z (mem_insert_of_mem hzErase) hBareXZ
  have hNoTri : ∀ z ∈ G.neighborFinset v, ∀ w ∈ G.neighborFinset v,
      ¬ (G.Adj x z ∧ G.Adj x w ∧ G.Adj z w) := by
    intro z hz w hw hTri
    by_cases hzy : z = y
    · subst z
      exact not_adj_of_bare_root hyBare hw hTri.2.2
    · by_cases hwy : w = y
      · subst w
        exact not_adj_of_bare_root hyBare hz hTri.2.2.symm
      · have hzErase : z ∈ (G.neighborFinset v).erase y := mem_erase.mpr ⟨hzy, hz⟩
        have hwErase : w ∈ (G.neighborFinset v).erase y := mem_erase.mpr ⟨hwy, hw⟩
        exact hSafeX.1 x (mem_insert_self _ _) z (mem_insert_of_mem hzErase)
          w (mem_insert_of_mem hwErase) hTri
  have hSafeAdd := charge_safe_insert_compatible hS hxNotS hNoBare hNoTri
  exact hxNotAdd (mem_filter.mpr ⟨hxOut, hSafeAdd⟩)


noncomputable def nonisolatedCommon (G : SimpleGraph (Fin n)) (v x : Fin n) : Finset (Fin n) :=
  (commonNeighbours G v x).filter
    fun y => ∃ z ∈ commonNeighbours G v x, G.Adj y z

theorem contactU_eq_card_nonisolated (G : SimpleGraph (Fin n)) (v x : Fin n) :
    contactU G v x = (nonisolatedCommon G v x).card := rfl

theorem mem_nonisolatedCommon {G : SimpleGraph (Fin n)} {v x y : Fin n} :
    y ∈ nonisolatedCommon G v x ↔
      y ∈ commonNeighbours G v x ∧
        ∃ z ∈ commonNeighbours G v x, G.Adj y z := by
  simp [nonisolatedCommon]

theorem commonNeighbours_subset_neighbor {G : SimpleGraph (Fin n)} {v x y : Fin n}
    (hy : y ∈ commonNeighbours G v x) : y ∈ G.neighborFinset v := by
  obtain ⟨hyv, _⟩ := by
    simpa only [commonNeighbours, mem_filter, mem_univ, true_and] using hy
  exact (G.mem_neighborFinset v y).mpr hyv

theorem neighbor_commonLink_of_mem {G : SimpleGraph (Fin n)} {v x y : Fin n}
    (hy : y ∈ nonisolatedCommon G v x) :
    y ∈ commonNeighbours G v x ∧
      ∃ z ∈ commonNeighbours G v x, G.Adj y z :=
  (mem_nonisolatedCommon).mp hy

theorem nonisolated_of_adj_common {G : SimpleGraph (Fin n)} {v x y z : Fin n}
    (hy : y ∈ commonNeighbours G v x) (hz : z ∈ commonNeighbours G v x)
    (hyz : G.Adj y z) :
    y ∈ nonisolatedCommon G v x ∧ z ∈ nonisolatedCommon G v x := by
  refine ⟨?_, ?_⟩
  · exact mem_nonisolatedCommon.mpr ⟨hy, z, hz, hyz⟩
  · exact mem_nonisolatedCommon.mpr ⟨hz, y, hy, hyz.symm⟩

theorem contactU_ne_one (G : SimpleGraph (Fin n)) (v x : Fin n) : contactU G v x ≠ 1 := by
  intro hU
  let L := nonisolatedCommon G v x
  have hL : L.card = 1 := hU
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hL
  have hyL : y ∈ L := by rw [hy]; simp
  obtain ⟨hyCommon, z, hzCommon, hyz⟩ := (mem_nonisolatedCommon).mp hyL
  have hzL : z ∈ L :=
    (nonisolated_of_adj_common hyCommon hzCommon hyz).2
  have hzy : z = y := by
    rw [hy] at hzL
    simpa using hzL
  exact G.irrefl (hzy ▸ hyz)

theorem exists_unique_bare_of_contactB_eq_one (G : SimpleGraph (Fin n)) (v x : Fin n)
    (hB : contactB G v x = 1) :
    ∃ y, y ∈ G.neighborFinset v ∧ Bare G x y ∧
      ∀ z ∈ G.neighborFinset v, Bare G x z → z = y := by
  let B := (G.neighborFinset v).filter (Bare G x)
  have hCard : B.card = 1 := hB
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hCard
  have hyB : y ∈ B := by rw [hy]; simp
  refine ⟨y, ?_, ?_, ?_⟩
  · exact (mem_filter.mp hyB).1
  · exact (mem_filter.mp hyB).2
  · intro z hz hzBare
    have hzB : z ∈ B := mem_filter.mpr ⟨hz, hzBare⟩
    rw [hy] at hzB
    simpa using hzB


theorem safe_erase_of_safe {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {y : Fin n}
    (hS : Erdos151.Order67.Safe G S) : Erdos151.Order67.Safe G (S.erase y) := by
  constructor
  · intro a ha b hb c hc hTri
    exact hS.1 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc) hTri
  · intro a ha b hb hBare
    exact hS.2 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hBare

theorem exists_two_repairs_of_contactU_eq_two (G : SimpleGraph (Fin n)) (v x : Fin n)
    (_hG : G.CliqueFree 4) (hS : Erdos151.Order67.Safe G (G.neighborFinset v))
    (hx : x ∈ coverOutsiders G v) (hB : contactB G v x = 0)
    (hU : contactU G v x = 2) :
    ∃ y ∈ G.neighborFinset v, ∃ z ∈ G.neighborFinset v,
      y ≠ z ∧ G.Adj y z ∧
        Erdos151.Order67.Safe G (insert x ((G.neighborFinset v).erase y)) ∧
        Erdos151.Order67.Safe G (insert x ((G.neighborFinset v).erase z)) := by
  classical
  let S := G.neighborFinset v
  let L := nonisolatedCommon G v x
  have hLcard : L.card = 2 := hU
  obtain ⟨y, z, hyz, hEq⟩ := Finset.card_eq_two.mp hLcard
  have hyL : y ∈ L := by rw [hEq]; simp
  have hzL : z ∈ L := by rw [hEq]; simp
  have hyCommon : y ∈ commonNeighbours G v x := (mem_nonisolatedCommon.mp hyL).1
  have hzCommon : z ∈ commonNeighbours G v x := (mem_nonisolatedCommon.mp hzL).1
  have hyS : y ∈ S := commonNeighbours_subset_neighbor hyCommon
  have hzS : z ∈ S := commonNeighbours_subset_neighbor hzCommon
  have hyAdjZ : G.Adj y z := by
    obtain ⟨_, w, hwCommon, hyw⟩ := mem_nonisolatedCommon.mp hyL
    have hwL : w ∈ L := (nonisolated_of_adj_common hyCommon hwCommon hyw).2
    rw [hEq] at hwL
    simp only [mem_insert, mem_singleton] at hwL
    rcases hwL with hwy | hwz
    · subst w
      exact (G.irrefl hyw).elim
    · subst w
      exact hyw
  have hxProps := (mem_coverOutsiders (G := G) (v := v) (x := x)).mp hx
  have hxNotS : x ∉ S := by
    intro hxS
    exact hxProps.2 ((G.mem_neighborFinset v x).mp hxS)
  have hNoBare : ∀ t ∈ S.erase y, ¬ Bare G x t := by
    intro t ht htBare
    have : 1 ≤ contactB G v x := by
      rw [contactB]
      exact card_pos.mpr ⟨t, mem_filter.mpr ⟨(mem_erase.mp ht).2, htBare⟩⟩
    omega
  have hNoTri : ∀ a ∈ S.erase y, ∀ b ∈ S.erase y,
      ¬ (G.Adj x a ∧ G.Adj x b ∧ G.Adj a b) := by
    intro a ha b hb hTri
    have haCommon : a ∈ commonNeighbours G v x := by
      simp only [commonNeighbours, mem_filter, mem_univ, true_and]
      exact ⟨(G.mem_neighborFinset v a).mp (mem_erase.mp ha).2, hTri.1⟩
    have hbCommon : b ∈ commonNeighbours G v x := by
      simp only [commonNeighbours, mem_filter, mem_univ, true_and]
      exact ⟨(G.mem_neighborFinset v b).mp (mem_erase.mp hb).2, hTri.2.1⟩
    have haL : a ∈ L := (nonisolated_of_adj_common haCommon hbCommon hTri.2.2).1
    have hbL : b ∈ L := (nonisolated_of_adj_common haCommon hbCommon hTri.2.2).2
    rw [hEq] at haL hbL
    simp only [mem_insert, mem_singleton] at haL hbL
    have hay : a ≠ y := (mem_erase.mp ha).1
    have hby : b ≠ y := (mem_erase.mp hb).1
    rcases haL with hay' | haz
    · exact hay hay'
    · rcases hbL with hby' | hbz
      · exact hby hby'
      · rw [haz, hbz] at hTri
        exact G.irrefl hTri.2.2
  have hSafeY : Erdos151.Order67.Safe G (insert x (S.erase y)) :=
    charge_safe_insert_compatible (safe_erase_of_safe hS) (by
      intro h
      exact hxNotS (mem_of_mem_erase h)) hNoBare hNoTri
  have hNoBareZ : ∀ t ∈ S.erase z, ¬ Bare G x t := by
    intro t ht htBare
    have : 1 ≤ contactB G v x := by
      rw [contactB]
      exact card_pos.mpr ⟨t, mem_filter.mpr ⟨(mem_erase.mp ht).2, htBare⟩⟩
    omega
  have hNoTriZ : ∀ a ∈ S.erase z, ∀ b ∈ S.erase z,
      ¬ (G.Adj x a ∧ G.Adj x b ∧ G.Adj a b) := by
    intro a ha b hb hTri
    have haCommon : a ∈ commonNeighbours G v x := by
      simp only [commonNeighbours, mem_filter, mem_univ, true_and]
      exact ⟨(G.mem_neighborFinset v a).mp (mem_erase.mp ha).2, hTri.1⟩
    have hbCommon : b ∈ commonNeighbours G v x := by
      simp only [commonNeighbours, mem_filter, mem_univ, true_and]
      exact ⟨(G.mem_neighborFinset v b).mp (mem_erase.mp hb).2, hTri.2.1⟩
    have haL : a ∈ L := (nonisolated_of_adj_common haCommon hbCommon hTri.2.2).1
    have hbL : b ∈ L := (nonisolated_of_adj_common haCommon hbCommon hTri.2.2).2
    rw [hEq] at haL hbL
    simp only [mem_insert, mem_singleton] at haL hbL
    have haz : a ≠ z := (mem_erase.mp ha).1
    have hbz : b ≠ z := (mem_erase.mp hb).1
    rcases haL with hay | haz'
    · rcases hbL with hby | hbz'
      · rw [hay, hby] at hTri
        exact G.irrefl hTri.2.2
      · exact hbz hbz'
    · exact haz haz'
  have hSafeZ : Erdos151.Order67.Safe G (insert x (S.erase z)) :=
    charge_safe_insert_compatible (safe_erase_of_safe hS) (by
      intro h
      exact hxNotS (mem_of_mem_erase h)) hNoBareZ hNoTriZ
  exact ⟨y, hyS, z, hzS, hyz, hyAdjZ, hSafeY, hSafeZ⟩


theorem cliqueFreeOn_neighborSet (G : SimpleGraph (Fin n)) (v : Fin n) (hG : G.CliqueFree 4) :
    G.CliqueFreeOn (G.neighborSet v) 3 := by
  have h4 : G.CliqueFreeOn (Set.univ : Set (Fin n)) 4 :=
    hG.cliqueFreeOn (s := Set.univ)
  simpa only [Set.univ_inter] using
    (SimpleGraph.CliqueFreeOn.of_succ G h4 (Set.mem_univ v))

theorem no_triangle_in_neighborSet (G : SimpleGraph (Fin n)) (v : Fin n) (hG : G.CliqueFree 4)
    {a b c : Fin n} (ha : a ∈ G.neighborFinset v) (hb : b ∈ G.neighborFinset v)
    (hc : c ∈ G.neighborFinset v) :
    ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  intro hTri
  have hfree := cliqueFreeOn_neighborSet G v hG
  have hclique : G.IsNClique 3 ({a, b, c} : Finset (Fin n)) :=
    is3Clique_triple_iff.mpr hTri
  have hsub : (↑({a, b, c} : Finset (Fin n)) : Set (Fin n)) ⊆ G.neighborSet v := by
    intro x hx
    have hx' : x ∈ ({a, b, c} : Finset (Fin n)) := hx
    simp only [mem_insert, mem_singleton] at hx'
    rcases hx' with hxa | hxb | hxc
    · rw [hxa]; exact (G.mem_neighborSet v a).mpr ((G.mem_neighborFinset v a).mp ha)
    · rw [hxb]; exact (G.mem_neighborSet v b).mpr ((G.mem_neighborFinset v b).mp hb)
    · rw [hxc]; exact (G.mem_neighborSet v c).mpr ((G.mem_neighborFinset v c).mp hc)
  exact hfree hsub hclique

private theorem three_vertices_center {G : SimpleGraph (Fin n)} {a b c : Fin n}
    (ha : G.Adj a b ∨ G.Adj a c)
    (hb : G.Adj a b ∨ G.Adj b c)
    (hc : G.Adj a c ∨ G.Adj b c)
    (hnoTri : ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) :
    (G.Adj a b ∧ G.Adj a c ∧ ¬ G.Adj b c) ∨
    (G.Adj a b ∧ G.Adj b c ∧ ¬ G.Adj a c) ∨
    (G.Adj a c ∧ G.Adj b c ∧ ¬ G.Adj a b) := by
  by_cases hab : G.Adj a b <;> by_cases hac : G.Adj a c <;> by_cases hbc : G.Adj b c
  · exact False.elim (hnoTri ⟨hab, hac, hbc⟩)
  · exact Or.inl ⟨hab, hac, hbc⟩
  · exact Or.inr (Or.inl ⟨hab, hbc, hac⟩)
  · rcases hc with h | h
    · exact False.elim (hac h)
    · exact False.elim (hbc h)
  · exact Or.inr (Or.inr ⟨hac, hbc, hab⟩)
  · rcases hb with h | h
    · exact False.elim (hab h)
    · exact False.elim (hbc h)
  · rcases ha with h | h
    · exact False.elim (hab h)
    · exact False.elim (hac h)
  · rcases ha with h | h
    · exact False.elim (hab h)
    · exact False.elim (hac h)


theorem safe_repair_of_meets_all_edges (G : SimpleGraph (Fin n)) (v x c : Fin n)
    (hS : Erdos151.Order67.Safe G (G.neighborFinset v))
    (hx : x ∈ coverOutsiders G v) (hB : contactB G v x = 0)
    (hEdges : ∀ u ∈ nonisolatedCommon G v x,
      ∀ w ∈ nonisolatedCommon G v x, G.Adj u w → u = c ∨ w = c) :
    Erdos151.Order67.Safe G (insert x ((G.neighborFinset v).erase c)) := by
  classical
  let S := G.neighborFinset v
  let L := nonisolatedCommon G v x
  have hxProps := (mem_coverOutsiders (G := G) (v := v) (x := x)).mp hx
  have hxNotS : x ∉ S := by
    intro hxS
    exact hxProps.2 ((G.mem_neighborFinset v x).mp hxS)
  have hNoBare : ∀ t ∈ S.erase c, ¬ Bare G x t := by
    intro t ht htBare
    have : 1 ≤ contactB G v x := by
      rw [contactB]
      exact card_pos.mpr ⟨t, mem_filter.mpr ⟨(mem_erase.mp ht).2, htBare⟩⟩
    omega
  have hNoTri : ∀ a ∈ S.erase c, ∀ b ∈ S.erase c,
      ¬ (G.Adj x a ∧ G.Adj x b ∧ G.Adj a b) := by
    intro a ha b hb hTri
    have haCommon : a ∈ commonNeighbours G v x := by
      simp only [commonNeighbours, mem_filter, mem_univ, true_and]
      exact ⟨(G.mem_neighborFinset v a).mp (mem_erase.mp ha).2, hTri.1⟩
    have hbCommon : b ∈ commonNeighbours G v x := by
      simp only [commonNeighbours, mem_filter, mem_univ, true_and]
      exact ⟨(G.mem_neighborFinset v b).mp (mem_erase.mp hb).2, hTri.2.1⟩
    have haL : a ∈ L := (nonisolated_of_adj_common haCommon hbCommon hTri.2.2).1
    have hbL : b ∈ L := (nonisolated_of_adj_common haCommon hbCommon hTri.2.2).2
    have hcenter := hEdges a haL b hbL hTri.2.2
    have hac : a ≠ c := (mem_erase.mp ha).1
    have hbc : b ≠ c := (mem_erase.mp hb).1
    rcases hcenter with hac' | hbc'
    · exact hac hac'
    · exact hbc hbc'
  exact charge_safe_insert_compatible (safe_erase_of_safe hS) (by
    intro h
    exact hxNotS (mem_of_mem_erase h)) hNoBare hNoTri


private lemma edges_meet_a {G : SimpleGraph (Fin n)} {a b c u w : Fin n}
    (h : G.Adj a b ∧ G.Adj a c ∧ ¬ G.Adj b c)
    (hu : u = a ∨ u = b ∨ u = c) (hw : w = a ∨ w = b ∨ w = c)
    (huw : G.Adj u w) : u = a ∨ w = a := by
  rcases hu with hua | hub | huc
  · left; exact hua
  · rw [hub] at huw ⊢
    rcases hw with hwa | hwb | hwc
    · right; exact hwa
    · rw [hwb] at huw; exact False.elim (G.irrefl huw)
    · rw [hwc] at huw; exact False.elim (h.2.2 huw)
  · rw [huc] at huw ⊢
    rcases hw with hwa | hwb | hwc
    · right; exact hwa
    · rw [hwb] at huw; exact False.elim (h.2.2 huw.symm)
    · rw [hwc] at huw; exact False.elim (G.irrefl huw)

private lemma edges_meet_b {G : SimpleGraph (Fin n)} {a b c u w : Fin n}
    (h : G.Adj a b ∧ G.Adj b c ∧ ¬ G.Adj a c)
    (hu : u = a ∨ u = b ∨ u = c) (hw : w = a ∨ w = b ∨ w = c)
    (huw : G.Adj u w) : u = b ∨ w = b := by
  rcases hu with hua | hub | huc
  · rw [hua] at huw ⊢
    rcases hw with hwa | hwb | hwc
    · rw [hwa] at huw; exact False.elim (G.irrefl huw)
    · right; exact hwb
    · rw [hwc] at huw; exact False.elim (h.2.2 huw)
  · left; exact hub
  · rw [huc] at huw ⊢
    rcases hw with hwa | hwb | hwc
    · rw [hwa] at huw; exact False.elim (h.2.2 huw.symm)
    · right; exact hwb
    · rw [hwc] at huw; exact False.elim (G.irrefl huw)

private lemma edges_meet_c {G : SimpleGraph (Fin n)} {a b c u w : Fin n}
    (h : G.Adj a c ∧ G.Adj b c ∧ ¬ G.Adj a b)
    (hu : u = a ∨ u = b ∨ u = c) (hw : w = a ∨ w = b ∨ w = c)
    (huw : G.Adj u w) : u = c ∨ w = c := by
  rcases hu with hua | hub | huc
  · rw [hua] at huw ⊢
    rcases hw with hwa | hwb | hwc
    · rw [hwa] at huw; exact False.elim (G.irrefl huw)
    · rw [hwb] at huw; exact False.elim (h.2.2 huw)
    · right; exact hwc
  · rw [hub] at huw ⊢
    rcases hw with hwa | hwb | hwc
    · rw [hwa] at huw; exact False.elim (h.2.2 huw.symm)
    · rw [hwb] at huw; exact False.elim (G.irrefl huw)
    · right; exact hwc
  · left; exact huc

theorem exists_repair_of_contactU_eq_three (G : SimpleGraph (Fin n)) (v x : Fin n)
    (hG : G.CliqueFree 4) (hS : Erdos151.Order67.Safe G (G.neighborFinset v))
    (hx : x ∈ coverOutsiders G v) (hB : contactB G v x = 0)
    (hU : contactU G v x = 3) :
    ∃ c ∈ G.neighborFinset v,
      Erdos151.Order67.Safe G (insert x ((G.neighborFinset v).erase c)) := by
  classical
  let S := G.neighborFinset v
  let L := nonisolatedCommon G v x
  have hLcard : L.card = 3 := hU
  obtain ⟨a, b, c, hab, hac, hbc, hEq⟩ := Finset.card_eq_three.mp hLcard
  have haL : a ∈ L := by rw [hEq]; simp
  have hbL : b ∈ L := by rw [hEq]; simp
  have hcL : c ∈ L := by rw [hEq]; simp
  have haCommon : a ∈ commonNeighbours G v x := (mem_nonisolatedCommon.mp haL).1
  have hbCommon : b ∈ commonNeighbours G v x := (mem_nonisolatedCommon.mp hbL).1
  have hcCommon : c ∈ commonNeighbours G v x := (mem_nonisolatedCommon.mp hcL).1
  have haS : a ∈ S := commonNeighbours_subset_neighbor haCommon
  have hbS : b ∈ S := commonNeighbours_subset_neighbor hbCommon
  have hcS : c ∈ S := commonNeighbours_subset_neighbor hcCommon
  have haEdge : G.Adj a b ∨ G.Adj a c := by
    obtain ⟨_, w, hwCommon, haw⟩ := mem_nonisolatedCommon.mp haL
    have hwL : w ∈ L := (nonisolated_of_adj_common haCommon hwCommon haw).2
    rw [hEq] at hwL
    simp only [mem_insert, mem_singleton] at hwL
    rcases hwL with hwa | hwb | hwc
    · subst w; exact False.elim (G.irrefl haw)
    · subst w; exact Or.inl haw
    · subst w; exact Or.inr haw
  have hbEdge : G.Adj a b ∨ G.Adj b c := by
    obtain ⟨_, w, hwCommon, hbw⟩ := mem_nonisolatedCommon.mp hbL
    have hwL : w ∈ L := (nonisolated_of_adj_common hbCommon hwCommon hbw).2
    rw [hEq] at hwL
    simp only [mem_insert, mem_singleton] at hwL
    rcases hwL with hwa | hwb | hwc
    · subst w; exact Or.inl hbw.symm
    · subst w; exact False.elim (G.irrefl hbw)
    · subst w; exact Or.inr hbw
  have hcEdge : G.Adj a c ∨ G.Adj b c := by
    obtain ⟨_, w, hwCommon, hcw⟩ := mem_nonisolatedCommon.mp hcL
    have hwL : w ∈ L := (nonisolated_of_adj_common hcCommon hwCommon hcw).2
    rw [hEq] at hwL
    simp only [mem_insert, mem_singleton] at hwL
    rcases hwL with hwa | hwb | hwc
    · subst w; exact Or.inl hcw.symm
    · subst w; exact Or.inr hcw.symm
    · subst w; exact False.elim (G.irrefl hcw)
  have hnoTri : ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :=
    no_triangle_in_neighborSet G v hG haS hbS hcS
  have hcenter := three_vertices_center haEdge hbEdge hcEdge hnoTri
  rcases hcenter with h | h | h
  · refine ⟨a, haS, safe_repair_of_meets_all_edges G v x a hS hx hB ?_⟩
    intro u hu w hw huw
    have huL : u ∈ L := hu
    have hwL : w ∈ L := hw
    rw [hEq] at huL hwL
    simp only [mem_insert, mem_singleton] at huL hwL
    exact edges_meet_a h huL hwL huw
  · refine ⟨b, hbS, safe_repair_of_meets_all_edges G v x b hS hx hB ?_⟩
    intro u hu w hw huw
    have huL : u ∈ L := hu
    have hwL : w ∈ L := hw
    rw [hEq] at huL hwL
    simp only [mem_insert, mem_singleton] at huL hwL
    exact edges_meet_b h huL hwL huw
  · refine ⟨c, hcS, safe_repair_of_meets_all_edges G v x c hS hx hB ?_⟩
    intro u hu w hw huw
    have huL : u ∈ L := hu
    have hwL : w ∈ L := hw
    rw [hEq] at huL hwL
    simp only [mem_insert, mem_singleton] at huL hwL
    exact edges_meet_c h huL hwL huw


theorem exists_repair_of_contactB_eq_one_U_zero (G : SimpleGraph (Fin n)) (v x : Fin n)
    (hS : Erdos151.Order67.Safe G (G.neighborFinset v))
    (hx : x ∈ coverOutsiders G v) (hB : contactB G v x = 1)
    (hU : contactU G v x = 0) :
    ∃ y ∈ G.neighborFinset v, Bare G x y ∧
      Erdos151.Order67.Safe G (insert x ((G.neighborFinset v).erase y)) := by
  classical
  let S := G.neighborFinset v
  obtain ⟨y, hyS, hyBare, huniq⟩ := exists_unique_bare_of_contactB_eq_one G v x hB
  have hxProps := (mem_coverOutsiders (G := G) (v := v) (x := x)).mp hx
  have hxNotS : x ∉ S := by
    intro hxS
    exact hxProps.2 ((G.mem_neighborFinset v x).mp hxS)
  have hNoBare : ∀ t ∈ S.erase y, ¬ Bare G x t := by
    intro t ht htBare
    have hty : t = y := huniq t (mem_erase.mp ht).2 htBare
    exact (mem_erase.mp ht).1 hty
  have hNoTri : ∀ a ∈ S.erase y, ∀ b ∈ S.erase y,
      ¬ (G.Adj x a ∧ G.Adj x b ∧ G.Adj a b) := by
    intro a ha b hb hTri
    have haCommon : a ∈ commonNeighbours G v x := by
      simp only [commonNeighbours, mem_filter, mem_univ, true_and]
      exact ⟨(G.mem_neighborFinset v a).mp (mem_erase.mp ha).2, hTri.1⟩
    have hbCommon : b ∈ commonNeighbours G v x := by
      simp only [commonNeighbours, mem_filter, mem_univ, true_and]
      exact ⟨(G.mem_neighborFinset v b).mp (mem_erase.mp hb).2, hTri.2.1⟩
    have : 1 ≤ contactU G v x := by
      rw [contactU]
      exact card_pos.mpr ⟨a, mem_filter.mpr ⟨haCommon, b, hbCommon, hTri.2.2⟩⟩
    omega
  have hSafe := charge_safe_insert_compatible (safe_erase_of_safe hS) (by
    intro h
    exact hxNotS (mem_of_mem_erase h)) hNoBare hNoTri
  exact ⟨y, hyS, hyBare, hSafe⟩


theorem not_bare_of_contactB_eq_zero (G : SimpleGraph (Fin n)) (v x y : Fin n)
    (hy : y ∈ G.neighborFinset v) (hB : contactB G v x = 0) : ¬ Bare G x y := by
  intro hyBare
  have : 0 < contactB G v x := by
    rw [contactB]
    exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hyBare⟩⟩
  omega

theorem mem_repairGroup_of_safe {G : SimpleGraph (Fin n)} {v y x : Fin n}
    (hxOut : x ∈ coverOutsiders G v) (hxNotAdd : x ∉ addableSet G v)
    (hSafe : Erdos151.Order67.Safe G (insert x ((G.neighborFinset v).erase y))) :
    x ∈ repairGroup G v y :=
  (mem_repairGroup (G := G) (v := v) (y := y) (x := x)).mpr ⟨hxOut, hxNotAdd, hSafe⟩

theorem le_charge2_of_mem (G : SimpleGraph (Fin n)) (v x y : Fin n)
    (hy : y ∈ G.neighborFinset v) (hxy : x ∈ repairGroup G v y) :
    (if Bare G x y then 2 else 1) ≤ charge2 G v x := by
  classical
  let f (z : Fin n) :=
    if x ∈ repairGroup G v z then (if Bare G x z then 2 else 1) else 0
  have hfy : f y = (if Bare G x y then 2 else 1) := by simp [f, hxy]
  have hnonneg : ∀ z ∈ G.neighborFinset v, 0 ≤ f z := by
    intro z hz; exact Nat.zero_le _
  have hsingle := Finset.single_le_sum (s := G.neighborFinset v) (f := f) (a := y) hnonneg hy
  rw [hfy] at hsingle
  simpa [charge2, f] using hsingle

theorem two_terms_le_charge2 (G : SimpleGraph (Fin n)) (v x y z : Fin n)
    (hy : y ∈ G.neighborFinset v) (hz : z ∈ G.neighborFinset v) (hyz : y ≠ z)
    (hxy : x ∈ repairGroup G v y) (hxz : x ∈ repairGroup G v z) :
    (if Bare G x y then 2 else 1) + (if Bare G x z then 2 else 1) ≤ charge2 G v x := by
  classical
  unfold charge2
  let f (t : Fin n) := if x ∈ repairGroup G v t then (if Bare G x t then 2 else 1) else 0
  have hsub : ({y, z} : Finset (Fin n)) ⊆ G.neighborFinset v := by
    intro t ht
    rw [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hy
    · exact hz
  have hnonneg : ∀ t ∈ G.neighborFinset v, t ∉ ({y, z} : Finset (Fin n)) → 0 ≤ f t := by
    intro t _ _; exact Nat.zero_le _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (s := ({y,z} : Finset (Fin n)))
    (t := G.neighborFinset v) hsub hnonneg (f := f)
  have hpair : (∑ t ∈ ({y,z} : Finset (Fin n)), f t) = f y + f z := by
    rw [sum_insert (by simp [hyz]), sum_singleton]
  have hfy : f y = (if Bare G x y then 2 else 1) := by simp [f, hxy]
  have hfz : f z = (if Bare G x z then 2 else 1) := by simp [f, hxz]
  rw [hpair, hfy, hfz] at hle
  exact hle


theorem pointwise_charge_bound (G : SimpleGraph (Fin n)) (v x : Fin n)
    (hG : G.CliqueFree 4) (hS : Erdos151.Order67.Safe G (G.neighborFinset v))
    (hx : x ∈ coverOutsiders G v) (hxR : x ∉ addableSet G v) :
    4 ≤ contactLambda2 G v x + charge2 G v x := by
  classical
  by_cases hB0 : contactB G v x = 0
  · by_cases hU0 : contactU G v x = 0
    · have hAdd : Erdos151.Order67.Safe G (insert x (G.neighborFinset v)) :=
        (addable_iff_zero_contacts G v x hS hx).mpr ⟨hB0, hU0⟩
      exact False.elim (hxR (mem_filter.mpr ⟨hx, hAdd⟩))
    · have hU1 : contactU G v x ≠ 1 := contactU_ne_one G v x
      by_cases hU2 : contactU G v x = 2
      · obtain ⟨y, hyS, z, hzS, hyz, hyAdjZ, hSafeY, hSafeZ⟩ :=
          exists_two_repairs_of_contactU_eq_two G v x hG hS hx hB0 hU2
        have hxy : x ∈ repairGroup G v y := mem_repairGroup_of_safe hx hxR hSafeY
        have hxz : x ∈ repairGroup G v z := mem_repairGroup_of_safe hx hxR hSafeZ
        have hcharge := two_terms_le_charge2 G v x y z hyS hzS hyz hxy hxz
        have hny : ¬ Bare G x y := not_bare_of_contactB_eq_zero G v x y hyS hB0
        have hnz : ¬ Bare G x z := not_bare_of_contactB_eq_zero G v x z hzS hB0
        simp [hny, hnz] at hcharge
        have hlam : contactLambda2 G v x = 2 := by
          rw [contactLambda2, hB0, hU2]
          norm_num
        omega
      · by_cases hU3 : contactU G v x = 3
        · obtain ⟨c, hcS, hSafeC⟩ :=
            exists_repair_of_contactU_eq_three G v x hG hS hx hB0 hU3
          have hxc : x ∈ repairGroup G v c := mem_repairGroup_of_safe hx hxR hSafeC
          have hcharge := le_charge2_of_mem G v x c hcS hxc
          have hnc : ¬ Bare G x c := not_bare_of_contactB_eq_zero G v x c hcS hB0
          simp [hnc] at hcharge
          have hlam : contactLambda2 G v x = 3 := by
            rw [contactLambda2, hB0, hU3]
            norm_num
          omega
        · have hUge4 : 4 ≤ contactU G v x := by omega
          have hlam : contactLambda2 G v x = 4 := by
            rw [contactLambda2]
            exact min_eq_left (a := 4) (b := 2 * contactB G v x + contactU G v x) (by omega)
          omega
  · have hBpos : 0 < contactB G v x := Nat.pos_of_ne_zero hB0
    by_cases hB1 : contactB G v x = 1
    · by_cases hU0 : contactU G v x = 0
      · obtain ⟨y, hyS, hyBare, hSafeY⟩ :=
          exists_repair_of_contactB_eq_one_U_zero G v x hS hx hB1 hU0
        have hxy : x ∈ repairGroup G v y := mem_repairGroup_of_safe hx hxR hSafeY
        have hcharge := le_charge2_of_mem G v x y hyS hxy
        have hbare : Bare G x y := hyBare
        simp [hbare] at hcharge
        have hlam : contactLambda2 G v x = 2 := by
          rw [contactLambda2, hB1, hU0]
          norm_num
        omega
      · have hUge2 : 2 ≤ contactU G v x := by
          have hne1 := contactU_ne_one G v x
          omega
        have hlam : contactLambda2 G v x = 4 := by
          rw [contactLambda2]
          exact min_eq_left (a := 4) (b := 2 * contactB G v x + contactU G v x) (by omega)
        omega
    · have hBge2 : 2 ≤ contactB G v x := by omega
      have hlam : contactLambda2 G v x = 4 := by
        rw [contactLambda2]
        exact min_eq_left (a := 4) (b := 2 * contactB G v x + contactU G v x) (by omega)
      omega


theorem safe_subset {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    (hS : Erdos151.Order67.Safe G S) (hTS : T ⊆ S) :
    Erdos151.Order67.Safe G T := by
  constructor
  · intro a ha b hb c hc hTri
    exact hS.1 a (hTS ha) b (hTS hb) c (hTS hc) hTri
  · intro a ha b hb hBare
    exact hS.2 a (hTS ha) b (hTS hb) hBare

theorem independent_addable_union {G : SimpleGraph (Fin n)} {S A : Finset (Fin n)}
    (hs : Erdos151.Order67.Safe G S) (hi : G.IsIndepSet A)
    (add : ∀ a∈A, Erdos151.Order67.Safe G (insert a S)) :
    Erdos151.Order67.Safe G (S ∪ A) := by
  constructor
  · intro x hx y hy z hz tri
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy <;>
      rcases mem_union.mp hz with hz | hz
    · exact hs.1 _ hx _ hy _ hz tri
    · exact (add z hz).1 x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) z (mem_insert_self _ _) tri
    · exact (add y hy).1 x (mem_insert_of_mem hx) y (mem_insert_self _ _) z (mem_insert_of_mem hz) tri
    · exact hi hy hz tri.2.2.ne tri.2.2
    · exact (add x hx).1 x (mem_insert_self _ _) y (mem_insert_of_mem hy) z (mem_insert_of_mem hz) tri
    · exact hi hx hz tri.2.1.ne tri.2.1
    · exact hi hx hy tri.1.ne tri.1
    · exact hi hx hy tri.1.ne tri.1
  · intro x hx y hy edge
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hs.2 _ hx _ hy edge
    · exact (add y hy).2 x (mem_insert_of_mem hx) y (mem_insert_self _ _) edge
    · exact (add x hx).2 x (mem_insert_self _ _) y (mem_insert_of_mem hy) edge
    · exact hi hx hy edge.1.ne edge.1

theorem addableSet_subset_coverOutsiders (G : SimpleGraph (Fin n)) (v : Fin n) :
    addableSet G v ⊆ coverOutsiders G v := by
  intro x hx
  exact (mem_filter.mp hx).1

theorem disjoint_neighbor_coverOutsiders (G : SimpleGraph (Fin n)) (v : Fin n) :
    Disjoint (G.neighborFinset v) (coverOutsiders G v) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hxS hxX
  exact (mem_coverOutsiders.mp hxX).2 ((G.mem_neighborFinset v x).mp hxS)

noncomputable def missingA (G : SimpleGraph (Fin n)) (v : Fin n) (A : Finset (Fin n))
    (y : Fin n) : Finset (Fin n) :=
  (repairGroup G v y).filter fun x => ∀ a ∈ A, ¬ G.Adj x a

theorem repair_independence_cap (G : SimpleGraph (Fin n)) (v : Fin n) (A I : Finset (Fin n))
    (y : Fin n) (hS : Erdos151.Order67.Safe G (G.neighborFinset v))
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hAR : A ⊆ addableSet G v) (hAind : G.IsIndepSet A)
    (hy : y ∈ G.neighborFinset v)
    (hI : I ⊆ missingA G v A y) (hIind : G.IsIndepSet I) :
    I.card + (G.neighborFinset v).card + A.card ≤ s + 1 := by
  classical
  let S := G.neighborFinset v
  let B := S.erase y ∪ A
  have hAsubX : A ⊆ coverOutsiders G v := hAR.trans (addableSet_subset_coverOutsiders G v)
  have hSdisjA : Disjoint (S.erase y) A :=
    (disjoint_neighbor_coverOutsiders G v).mono_left (erase_subset y S) |>.mono_right hAsubX
  have hAadd : ∀ a∈A, Erdos151.Order67.Safe G (insert a S) := by
    intro a ha
    exact (mem_filter.mp (hAR ha)).2
  have hAaddErase : ∀ a∈A, Erdos151.Order67.Safe G (insert a (S.erase y)) := by
    intro a ha
    apply safe_subset (hAadd a ha)
    intro z hz
    rcases mem_insert.mp hz with rfl | hz'
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_of_mem_erase hz')
  have hBsafe : Erdos151.Order67.Safe G B :=
    independent_addable_union (safe_erase_of_safe hS) hAind hAaddErase
  have hxadd : ∀ x∈I, Erdos151.Order67.Safe G (insert x B) := by
    intro x hx
    have hxmiss : x ∈ missingA G v A y := hI hx
    have hxRep : x ∈ repairGroup G v y := (mem_filter.mp hxmiss).1
    have hxNoA : ∀ a∈A, ¬ G.Adj x a := (mem_filter.mp hxmiss).2
    obtain ⟨hxOut, hxNotAdd, hxSafeErase⟩ := (mem_repairGroup (G := G) (v := v) (y := y) (x := x)).mp hxRep
    have hxNotS : x ∉ S := by
      intro hxS
      exact (mem_coverOutsiders.mp hxOut).2 ((G.mem_neighborFinset v x).mp hxS)
    have hxNotA : x ∉ A := by
      intro hxA
      exact hxNotAdd (mem_filter.mpr ⟨hxOut, (mem_filter.mp (hAR hxA)).2⟩)
    have hxNotB : x ∉ B := by
      intro hxB
      rcases mem_union.mp hxB with hxE | hxA
      · exact hxNotS (mem_of_mem_erase hxE)
      · exact hxNotA hxA
    have hNoBare : ∀ t ∈ B, ¬ Bare G x t := by
      intro t ht htBare
      rcases mem_union.mp ht with htE | htA
      · exact hxSafeErase.2 x (mem_insert_self _ _) t (mem_insert_of_mem htE) htBare
      · exact hxNoA t htA htBare.1
    have hNoTri : ∀ a ∈ B, ∀ b ∈ B,
        ¬ (G.Adj x a ∧ G.Adj x b ∧ G.Adj a b) := by
      intro a ha b hb hTri
      rcases mem_union.mp ha with haE | haA <;> rcases mem_union.mp hb with hbE | hbA
      · exact hxSafeErase.1 x (mem_insert_self _ _) a (mem_insert_of_mem haE)
          b (mem_insert_of_mem hbE) hTri
      · exact hxNoA b hbA hTri.2.1
      · exact hxNoA a haA hTri.1
      · exact hAind haA hbA hTri.2.2.ne hTri.2.2
    exact charge_safe_insert_compatible hBsafe hxNotB hNoBare hNoTri
  have hUnion := independent_addable_union hBsafe hIind hxadd
  have hcapUnionSize : (B ∪ I).card ≤ s := cap (B ∪ I) hUnion
  have hIdisjS : Disjoint (S.erase y) I := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxS hxI
    have hxRep : x ∈ repairGroup G v y := (mem_filter.mp (hI hxI)).1
    have hxOut : x ∈ coverOutsiders G v := (mem_repairGroup.mp hxRep).1
    exact (mem_coverOutsiders.mp hxOut).2 ((G.mem_neighborFinset v x).mp (mem_of_mem_erase hxS))
  have hIdisjA : Disjoint A I := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxA hxI
    have hxRep : x ∈ repairGroup G v y := (mem_filter.mp (hI hxI)).1
    have hxNotAdd : x ∉ addableSet G v := (mem_repairGroup.mp hxRep).2.1
    exact hxNotAdd (hAR hxA)
  have hdisjBI : Disjoint B I := disjoint_union_left.mpr ⟨hIdisjS, hIdisjA⟩
  have hBcard : B.card = (S.card - 1) + A.card := by
    rw [card_union_of_disjoint hSdisjA, card_erase_of_mem hy]
  have hUnionCard : (B ∪ I).card = B.card + I.card :=
    card_union_of_disjoint hdisjBI
  have hScard : S.card = (G.neighborFinset v).card := rfl
  omega


noncomputable def groupCharge2 (G : SimpleGraph (Fin n)) (v : Fin n) (A : Finset (Fin n))
    (y : Fin n) : ℕ :=
  ∑ x ∈ missingA G v A y, (if Bare G x y then 2 else 1)

theorem indep_card_le_j (G : SimpleGraph (Fin n)) (v : Fin n) (A I : Finset (Fin n)) (y : Fin n)
    (hS : Erdos151.Order67.Safe G (G.neighborFinset v))
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hAR : A ⊆ addableSet G v) (hAind : G.IsIndepSet A)
    (hy : y ∈ G.neighborFinset v)
    (hI : I ⊆ missingA G v A y) (hIind : G.IsIndepSet I) :
    I.card ≤ s + 1 - (G.neighborFinset v).card - A.card := by
  have h := repair_independence_cap G v A I y hS cap hAR hAind hy hI hIind
  omega

theorem group_charge_bare_le (G : SimpleGraph (Fin n)) (v : Fin n) (A : Finset (Fin n)) (y : Fin n)
    (hS : Erdos151.Order67.Safe G (G.neighborFinset v))
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hAR : A ⊆ addableSet G v) (hAind : G.IsIndepSet A)
    (hy : y ∈ G.neighborFinset v) (hyBare : Bare G v y) :
    groupCharge2 G v A y ≤
      2 * (s + 1 - (G.neighborFinset v).card - A.card) := by
  classical
  let I := missingA G v A y
  have hBareAll : ∀ x ∈ I, Bare G x y := by
    intro x hx
    have hxRep : x ∈ repairGroup G v y := (mem_filter.mp hx).1
    exact bare_of_mem_repairGroup_of_bare_root G v y x hS hyBare hxRep
  have hIind : G.IsIndepSet I := by
    intro x hx z hz hxz hAdj
    have hxBare : Bare G x y := hBareAll x hx
    have hzRep : z ∈ repairGroup G v y := (mem_filter.mp hz).1
    have hzy : G.Adj z y := meets_of_mem_repairGroup G v y z hS hy hzRep
    exact hxBare.2 ⟨z, hAdj.symm, hzy⟩
  have hcard : I.card ≤ s + 1 - (G.neighborFinset v).card - A.card :=
    indep_card_le_j G v A I y hS cap hAR hAind hy (subset_rfl) hIind
  have hsum : groupCharge2 G v A y = 2 * I.card := by
    unfold groupCharge2
    rw [sum_congr rfl (fun x hx => if_pos (hBareAll x hx))]
    simp [Nat.mul_comm]
  omega


private lemma isNIndepSet_map_of_induce2 {α : Type*} [Fintype α]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (F : Set α) (s : Finset {x // x ∈ F}) (n : ℕ)
    (h : (H.induce F).IsNIndepSet n s) :
    H.IsNIndepSet n (s.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [SimpleGraph.induce_eq_coe_induce_top] at h
  simpa using (SimpleGraph.isNIndepSet_induce (G := H) (F := F) (s := s) (n := n)).mp h

theorem group_charge_marked_le (G : SimpleGraph (Fin n)) (v : Fin n) (A : Finset (Fin n)) (y : Fin n)
    (hG : G.CliqueFree 4) (hS : Erdos151.Order67.Safe G (G.neighborFinset v))
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hAR : A ⊆ addableSet G v) (hAind : G.IsIndepSet A)
    (hy : y ∈ G.neighborFinset v) (_hyMarked : ¬ Bare G v y) :
    groupCharge2 G v A y ≤
      privateCap (s + 1 - (G.neighborFinset v).card - A.card) := by
  classical
  let S := G.neighborFinset v
  let I := missingA G v A y
  let Bset := I.filter (fun x => Bare G x y)
  let J := I \ Bset
  let j := s + 1 - (G.neighborFinset v).card - A.card
  change groupCharge2 G v A y ≤ privateCap j
  let z := Bset.card
  have hBsetIso : ∀ x∈Bset, ∀ w∈I, ¬ G.Adj x w := by
    intro x hx w hw hxw
    have hxBare : Bare G x y := (mem_filter.mp hx).2
    have hwRep : w ∈ repairGroup G v y := (mem_filter.mp hw).1
    have hwy : G.Adj w y := meets_of_mem_repairGroup G v y w hS hy hwRep
    exact hxBare.2 ⟨w, hxw.symm, hwy⟩
  have hBJ : Bset ∪ J = I := by
    ext x
    simp only [J, Bset, mem_union, mem_sdiff, mem_filter]
    tauto
  have hdisjBJ : Disjoint Bset J := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxj
    exact (mem_sdiff.mp hxj).2 hx
  have hzle : z ≤ j := by
    have hBind : G.IsIndepSet Bset := by
      intro x hx w hw hxw hAdj
      exact hBsetIso x hx w ((mem_filter.mp hw).1) hAdj
    have hBsub : Bset ⊆ I := filter_subset _ _
    have h := indep_card_le_j G v A Bset y hS cap hAR hAind hy hBsub hBind
    simpa [j, z, I] using h
  have hJind : (G.induce (↑J : Set (Fin n))).indepNum ≤ j - z := by
    by_contra hnot
    have hgt : j - z < (G.induce (↑J : Set (Fin n))).indepNum := Nat.lt_of_not_ge hnot
    obtain ⟨s, hs⟩ := (G.induce (↑J : Set (Fin n))).exists_isNIndepSet_indepNum
    let T := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have hTnice : G.IsNIndepSet (G.induce (↑J : Set (Fin n))).indepNum T :=
      isNIndepSet_map_of_induce2 G (↑J : Set (Fin n)) s _ hs
    have hTind : G.IsIndepSet T := hTnice.isIndepSet
    have hTsub : T ⊆ J := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hx
      exact w.property
    have hTsubI : T ⊆ I := hTsub.trans (sdiff_subset)
    have hTmiss : T ⊆ missingA G v A y := by simpa [I] using hTsubI
    have hUnionInd : G.IsIndepSet ((Bset ∪ T : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx w hw hxw hAdj
      rw [Finset.mem_coe] at hx hw
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hw with hw | hw
      · exact hBsetIso x hx w (mem_filter.mp hw).1 hAdj
      · exact hBsetIso x hx w (mem_sdiff.mp (hTsub hw)).1 hAdj
      · exact hBsetIso w hw x (mem_sdiff.mp (hTsub hx)).1 hAdj.symm
      · exact hTind hx hw hxw hAdj
    have hUnionSub : Bset ∪ T ⊆ missingA G v A y := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact (mem_filter.mp hx).1
      · exact hTmiss hx
    have hcapUnion := indep_card_le_j G v A (Bset ∪ T) y hS cap hAR hAind hy hUnionSub hUnionInd
    have hdisjBT : Disjoint Bset T := hdisjBJ.mono_right hTsub
    have hcardUnion : (Bset ∪ T).card = z + T.card := by
      rw [card_union_of_disjoint hdisjBT]
    have hTcard : T.card = (G.induce (↑J : Set (Fin n))).indepNum := hTnice.card_eq
    omega
  have htriJ : (G.induce (↑J : Set (Fin n))).CliqueFree 3 := by
    intro t ht
    have hmap : G.IsNClique 3 (t.map ⟨Subtype.val, Subtype.val_injective⟩) :=
      (SimpleGraph.isNClique_induce_iff (G := G) (↑J : Set (Fin n)) t 3).mp ht
    have hfree := cliqueFreeOn_neighborSet G y hG
    have hsub : (↑(t.map ⟨Subtype.val, Subtype.val_injective⟩) : Set (Fin n)) ⊆ G.neighborSet y := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hx
      have hwJ : (w : Fin n) ∈ J := w.property
      have hwI : (w : Fin n) ∈ I := (mem_sdiff.mp hwJ).1
      have hwRep : (w : Fin n) ∈ repairGroup G v y := (mem_filter.mp hwI).1
      have hwy : G.Adj (w : Fin n) y := meets_of_mem_repairGroup G v y w hS hy hwRep
      exact (G.mem_neighborSet y (w : Fin n)).mpr hwy.symm
    exact hfree hsub hmap
  have hJcard : J.card ≤ privateCap (j - z) := by
    have := triangle_free_card_le_privateCap (j := j - z)
      (H := G.induce (↑J : Set (Fin n))) htriJ hJind
    simpa using this
  have hsplit : groupCharge2 G v A y = 2 * z + J.card := by
    unfold groupCharge2
    change (∑ x ∈ I, (if Bare G x y then 2 else 1)) = 2 * z + J.card
    rw [← hBJ, sum_union hdisjBJ]
    have hBsum : (∑ x ∈ Bset, (if Bare G x y then 2 else 1)) = 2 * z := by
      rw [sum_congr rfl (fun x hx => if_pos (mem_filter.mp hx).2)]
      simp [Bset, z, Nat.mul_comm]
    have hJsum : (∑ x ∈ J, (if Bare G x y then 2 else 1)) = J.card := by
      rw [sum_congr rfl (fun x hx => if_neg ?_)]
      · simp
      · intro hBare
        exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, hBare⟩)
    rw [hBsum, hJsum]
  have harith : 2 * z + privateCap (j - z) ≤ privateCap j := by
    have := privateCap_sub_add_two_mul_le j z hzle
    omega
  omega


noncomputable def repairVertices (G : SimpleGraph (Fin n)) (v x : Fin n) : Finset (Fin n) :=
  (G.neighborFinset v).filter fun y => x ∈ repairGroup G v y

theorem charge2_eq_repair_card_of_no_bare (G : SimpleGraph (Fin n)) (v x : Fin n)
    (hB0 : contactB G v x = 0) :
    charge2 G v x = (repairVertices G v x).card := by
  classical
  let S := G.neighborFinset v
  let Rv := repairVertices G v x
  have hterm : ∀ y ∈ S, (if x ∈ repairGroup G v y then (if Bare G x y then 2 else 1) else 0)
      = if x ∈ repairGroup G v y then 1 else 0 := by
    intro y hy
    by_cases h : x ∈ repairGroup G v y
    · simp [h, not_bare_of_contactB_eq_zero G v x y hy hB0]
    · simp [h]
  unfold charge2
  simp only [S] at hterm ⊢
  rw [sum_congr rfl hterm]
  rw [← sum_filter]
  simp [repairVertices]

theorem repair_meets_edges_of_no_bare (G : SimpleGraph (Fin n)) (v x y u w : Fin n)
    (_hS : Erdos151.Order67.Safe G (G.neighborFinset v))
    (_hB0 : contactB G v x = 0) (_hxR : x ∉ addableSet G v)
    (hyRep : x ∈ repairGroup G v y)
    (hu : u ∈ commonNeighbours G v x) (hw : w ∈ commonNeighbours G v x)
    (huw : G.Adj u w) : y = u ∨ y = w := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨hyu, hyw⟩ := hnot
  obtain ⟨_, _, hSafe⟩ := (mem_repairGroup (G := G) (v := v) (y := y) (x := x)).mp hyRep
  have huS : u ∈ G.neighborFinset v := commonNeighbours_subset_neighbor hu
  have hwS : w ∈ G.neighborFinset v := commonNeighbours_subset_neighbor hw
  have huErase : u ∈ (G.neighborFinset v).erase y := mem_erase.mpr ⟨hyu.symm, huS⟩
  have hwErase : w ∈ (G.neighborFinset v).erase y := mem_erase.mpr ⟨hyw.symm, hwS⟩
  obtain ⟨huv, hxu⟩ := by
    simpa only [commonNeighbours, mem_filter, mem_univ, true_and] using hu
  obtain ⟨_, hxw⟩ := by
    simpa only [commonNeighbours, mem_filter, mem_univ, true_and] using hw
  exact hSafe.1 x (mem_insert_self _ _) u (mem_insert_of_mem huErase) w (mem_insert_of_mem hwErase)
    ⟨hxu, hxw, huw⟩

theorem exists_edge_of_contactU_pos (G : SimpleGraph (Fin n)) (v x : Fin n)
    (hU : 0 < contactU G v x) :
    ∃ u ∈ commonNeighbours G v x, ∃ w ∈ commonNeighbours G v x, G.Adj u w := by
  classical
  let L := nonisolatedCommon G v x
  have hL : 0 < L.card := hU
  obtain ⟨y, hyL⟩ := Finset.card_pos.mp hL
  obtain ⟨hyCommon, w, hwCommon, hyw⟩ := (mem_nonisolatedCommon).mp hyL
  exact ⟨y, hyCommon, w, hwCommon, hyw⟩

theorem charge2_le_two (G : SimpleGraph (Fin n)) (v x : Fin n)
    (hS : Erdos151.Order67.Safe G (G.neighborFinset v))
    (hx : x ∈ coverOutsiders G v) (hxR : x ∉ addableSet G v) :
    charge2 G v x ≤ 2 := by
  classical
  by_cases hB0 : contactB G v x = 0
  · have hUpos : 0 < contactU G v x := by
      by_contra h
      have hU0 : contactU G v x = 0 := by omega
      have hAdd : Erdos151.Order67.Safe G (insert x (G.neighborFinset v)) :=
        (addable_iff_zero_contacts G v x hS hx).mpr ⟨hB0, hU0⟩
      exact hxR (mem_filter.mpr ⟨hx, hAdd⟩)
    obtain ⟨u, hu, w, hw, huw⟩ := exists_edge_of_contactU_pos G v x hUpos
    have hsub : repairVertices G v x ⊆ ({u, w} : Finset (Fin n)) := by
      intro y hy
      have hyRep : x ∈ repairGroup G v y := (mem_filter.mp hy).2
      have hyS : y ∈ G.neighborFinset v := (mem_filter.mp hy).1
      have hmeet := repair_meets_edges_of_no_bare G v x y u w hS hB0 hxR hyRep hu hw huw
      rw [mem_insert, mem_singleton]
      exact hmeet
    have hpaircard : ({u, w} : Finset (Fin n)).card = 2 := by simp [huw.ne]
    have hcard : (repairVertices G v x).card ≤ 2 := by
      have := card_le_card hsub
      simpa [hpaircard] using this
    rw [charge2_eq_repair_card_of_no_bare G v x hB0]
    omega
  · have hBpos : 0 < contactB G v x := Nat.pos_of_ne_zero hB0
    by_cases hB1 : contactB G v x = 1
    · obtain ⟨y0, hy0S, hy0Bare, huniq⟩ := exists_unique_bare_of_contactB_eq_one G v x hB1
      have hsub : repairVertices G v x ⊆ ({y0} : Finset (Fin n)) := by
        intro y hy
        have hyRep : x ∈ repairGroup G v y := (mem_filter.mp hy).2
        have hyS : y ∈ G.neighborFinset v := (mem_filter.mp hy).1
        by_contra hyne
        have hyy0 : y ≠ y0 := by simpa using hyne
        obtain ⟨_, _, hSafe⟩ := (mem_repairGroup (G := G) (v := v) (y := y) (x := x)).mp hyRep
        have hy0Erase : y0 ∈ (G.neighborFinset v).erase y := mem_erase.mpr ⟨hyy0.symm, hy0S⟩
        exact hSafe.2 x (mem_insert_self _ _) y0 (mem_insert_of_mem hy0Erase) hy0Bare
      have hcard : (repairVertices G v x).card ≤ 1 := by
        have := card_le_card hsub
        simpa using this
      -- each term is at most 2, so charge2 is at most twice the repaired count
      have hterm : ∀ y ∈ G.neighborFinset v,
          (if x ∈ repairGroup G v y then (if Bare G x y then 2 else 1) else 0) ≤
            (if x ∈ repairGroup G v y then 2 else 0) := by
        intro y hy
        by_cases h : x ∈ repairGroup G v y <;> by_cases hb : Bare G x y <;> simp [h, hb]
      have hsum1 := sum_le_sum hterm
      have hsum2 : (∑ y ∈ G.neighborFinset v,
          (if x ∈ repairGroup G v y then 2 else 0)) = 2 * (repairVertices G v x).card := by
        rw [← sum_filter]
        simp [repairVertices, Nat.mul_comm]
      have hsum : charge2 G v x ≤ 2 * (repairVertices G v x).card := by
        unfold charge2
        exact hsum1.trans_eq hsum2
      omega
    · have hBge2 : 2 ≤ contactB G v x := by omega
      have hempty : repairVertices G v x = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        have hyRep : x ∈ repairGroup G v y := (mem_filter.mp hy).2
        have hyS : y ∈ G.neighborFinset v := (mem_filter.mp hy).1
        have hBcard : contactB G v x =
            ((G.neighborFinset v).filter (Bare G x)).card := rfl
        -- there is a bare contact other than y
        have hgt : 1 < ((G.neighborFinset v).filter (Bare G x)).card := by omega
        obtain ⟨z, hzB, hzy⟩ := Finset.exists_mem_ne hgt y
        have hzS : z ∈ G.neighborFinset v := (mem_filter.mp hzB).1
        have hzBare : Bare G x z := (mem_filter.mp hzB).2
        have hzy' : z ≠ y := hzy
        obtain ⟨_, _, hSafe⟩ := (mem_repairGroup (G := G) (v := v) (y := y) (x := x)).mp hyRep
        have hzErase : z ∈ (G.neighborFinset v).erase y := mem_erase.mpr ⟨hzy', hzS⟩
        exact hSafe.2 x (mem_insert_self _ _) z (mem_insert_of_mem hzErase) hzBare
      unfold charge2
      have hzero : (∑ y ∈ G.neighborFinset v,
          (if x ∈ repairGroup G v y then (if Bare G x y then 2 else 1) else 0)) = 0 := by
        apply sum_eq_zero
        intro y hy
        have hyNot : y ∉ repairVertices G v x := by rw [hempty]; simp
        have hxNot : x ∉ repairGroup G v y := by
          intro hxr
          exact hyNot (mem_filter.mpr ⟨hy, hxr⟩)
        simp [hxNot]
      rw [hzero]
      omega


theorem indep_insert_misses {G : SimpleGraph (Fin n)} {I : Finset (Fin n)} {x : Fin n}
    (hI : G.IsIndepSet (I : Set (Fin n)))
    (hMiss : ∀ y ∈ I, ¬ G.Adj x y) :
    G.IsIndepSet ((insert x I : Finset (Fin n)) : Set (Fin n)) := by
  intro a ha b hb hab hadj
  rw [Finset.mem_coe, mem_insert] at ha hb
  rcases ha with rfl | haI <;> rcases hb with rfl | hbI
  · exact hab rfl
  · exact hMiss b hbI hadj
  · exact hMiss a haI hadj.symm
  · exact hI haI hbI hab hadj
noncomputable def privateFiber (G : SimpleGraph (Fin n)) (R A : Finset (Fin n)) (a : Fin n) :
    Finset (Fin n) :=
  (R \ A).filter (fun x => G.Adj a x ∧ ((A.filter fun z => G.Adj z x).card = 1))

theorem private_fiber_unique_anchor {G : SimpleGraph (Fin n)} {A R : Finset (Fin n)}
    {a x : Fin n} (ha : a ∈ A) (hx : x ∈ privateFiber G R A a) :
    x ∉ A ∧ G.Adj a x ∧ ∀ z ∈ A.erase a, ¬ G.Adj z x := by
  unfold privateFiber at hx
  obtain ⟨hxRA, hAdj, hCard⟩ := mem_filter.mp hx
  obtain ⟨hxR, hxA⟩ := mem_sdiff.mp hxRA
  have hAfilter : a ∈ A.filter fun z => G.Adj z x := mem_filter.mpr ⟨ha, hAdj⟩
  have hUnique : ∀ z ∈ A.filter (fun z => G.Adj z x), z = a := by
    intro z hz
    by_contra hne
    have hNe : a ≠ z := by intro heq; exact hne heq.symm
    have hpairSub : ({a, z} : Finset (Fin n)) ⊆ A.filter (fun z => G.Adj z x) := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hAfilter
      · exact hz
    have hpair : ({a, z} : Finset (Fin n)).card = 2 := by simp [hNe]
    have htwo : 2 ≤ (A.filter fun z => G.Adj z x).card := hpair ▸ card_le_card hpairSub
    omega
  refine ⟨hxA, hAdj, ?_⟩
  intro z hz hzx
  have hzMem : z ∈ A.filter (fun z => G.Adj z x) := mem_filter.mpr ⟨mem_of_mem_erase hz, hzx⟩
  exact (ne_of_mem_erase hz) (hUnique z hzMem)

theorem private_fiber_pair_adj {G : SimpleGraph (Fin n)} {A R : Finset (Fin n)}
    {a x y : Fin n} (hA : G.IsIndepSet A) (hAR : A ⊆ R)
    (hMax : ∀ J ⊆ R, G.IsIndepSet J → J.card ≤ A.card)
    (ha : a ∈ A) (hx : x ∈ privateFiber G R A a) (hy : y ∈ privateFiber G R A a)
    (hxy : x ≠ y) : G.Adj x y := by
  have hxFacts := private_fiber_unique_anchor ha hx
  have hyFacts := private_fiber_unique_anchor ha hy
  by_contra hNo
  have hQ : G.IsIndepSet ((A.erase a : Finset (Fin n)) : Set (Fin n)) := by
    intro u hu w hw huw hAdj
    exact hA (mem_of_mem_erase hu) (mem_of_mem_erase hw) huw hAdj
  have hxMiss : ∀ z ∈ A.erase a, ¬ G.Adj x z :=
    fun z hz hAdj => hxFacts.2.2 z hz hAdj.symm
  have hyMiss : ∀ z ∈ A.erase a, ¬ G.Adj y z :=
    fun z hz hAdj => hyFacts.2.2 z hz hAdj.symm
  have hZX : ∀ z ∈ insert y (A.erase a), ¬ G.Adj x z := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hzQ
    · exact hNo
    · exact hxMiss z hzQ
  have hInd : G.IsIndepSet ((insert x (insert y (A.erase a)) : Finset (Fin n)) : Set (Fin n)) :=
    indep_insert_misses (indep_insert_misses hQ hyMiss) hZX
  have hSub : insert x (insert y (A.erase a)) ⊆ R := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact (mem_sdiff.mp (mem_filter.mp hx).1).1
    · rcases mem_insert.mp hz with rfl | hz
      · exact (mem_sdiff.mp (mem_filter.mp hy).1).1
      · exact hAR (mem_of_mem_erase hz)
  have hxNotA : x ∉ A := hxFacts.1
  have hyNotA : y ∉ A := hyFacts.1
  have hxyCard : (insert x (insert y (A.erase a))).card = A.card + 1 := by
    have hyN : y ∉ A.erase a := fun hh => hyNotA (mem_of_mem_erase hh)
    have hxN : x ∉ insert y (A.erase a) := by
      intro hh
      rcases mem_insert.mp hh with hEq | hQ
      · exact hxy hEq
      · exact hxNotA (mem_of_mem_erase hQ)
    have hAc : 1 ≤ A.card := card_pos.mpr ⟨a, ha⟩
    simp [hxN, hyN, ha]
    omega
  have hle := hMax _ hSub hInd
  omega

theorem private_fiber_card_le_two {G : SimpleGraph (Fin n)} {A R : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hA : G.IsIndepSet A) (hAR : A ⊆ R)
    (hMax : ∀ J ⊆ R, G.IsIndepSet J → J.card ≤ A.card)
    {a : Fin n} (ha : a ∈ A) : (privateFiber G R A a).card ≤ 2 := by
  by_contra h
  have hthree : 3 ≤ (privateFiber G R A a).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hthree
  have hClique : G.IsClique (T : Set (Fin n)) := by
    intro x hx y hy hxy
    exact private_fiber_pair_adj hA hAR hMax ha (hTsub hx) (hTsub hy) hxy
  have hT : G.IsNClique 3 T := ⟨hClique, hTcard⟩
  have hFour : G.IsNClique 4 (insert a T) := hT.insert (a := a) (by
    intro x hx
    exact (private_fiber_unique_anchor ha (hTsub hx)).2.1)
  exact hG _ hFour


theorem exists_max_independent_addable (G : SimpleGraph (Fin n)) (v : Fin n) :
    ∃ A ⊆ addableSet G v, G.IsIndepSet (A : Set (Fin n)) ∧
      ∀ J ⊆ addableSet G v, G.IsIndepSet (J : Set (Fin n)) → J.card ≤ A.card := by
  classical
  let R := addableSet G v
  let Q := R.powerset.filter (fun A : Finset (Fin n) => G.IsIndepSet (A : Set (Fin n)))
  have hQ : Q.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset R), ?_⟩⟩
    intro x hx y hy hxy
    exact False.elim (Finset.notMem_empty x hx)
  obtain ⟨A, hA, hMax⟩ := Finset.exists_max_image Q Finset.card hQ
  have hAS : A ⊆ R := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  have hInd : G.IsIndepSet (A : Set (Fin n)) := (Finset.mem_filter.mp hA).2
  refine ⟨A, ?_, hInd, ?_⟩
  · simpa [R] using hAS
  · intro J hJR hJ
    exact hMax J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simpa [R] using hJR), hJ⟩)

theorem pool_degree_lower (G : SimpleGraph (Fin n)) (v : Fin n) (A : Finset (Fin n))
    (hG : G.CliqueFree 4) (hAR : A ⊆ addableSet G v)
    (hAind : G.IsIndepSet A)
    (hMax : ∀ J ⊆ addableSet G v, G.IsIndepSet J → J.card ≤ A.card) :
    2 * (addableSet G v).card ≤
      (∑ a ∈ A, ((addableSet G v).filter (G.Adj a)).card) + 4 * A.card := by
  classical
  let R := addableSet G v
  have hDom : ∀ x ∈ R \ A, ∃ a ∈ A, G.Adj a x := by
    intro x hx
    by_contra h
    push Not at h
    have hInd : G.IsIndepSet ((insert x A : Finset (Fin n)) : Set (Fin n)) :=
      indep_insert_misses hAind (fun y hy hAdj => h y hy hAdj.symm)
    have hSub : insert x A ⊆ R := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hzA
      · exact (mem_sdiff.mp hx).1
      · exact hAR hzA
    have hcard := hMax _ hSub hInd
    have hxNotA : x ∉ A := (mem_sdiff.mp hx).2
    have : (insert x A).card = A.card + 1 := card_insert_of_notMem hxNotA
    omega
  have hpd := pool_degree_defects G (by simpa [R] using hAR) hAind
    (by simpa [R] using hDom)
  have hU : (∑ a ∈ A, ((R \ A).filter fun x =>
        G.Adj a x ∧ (A.filter fun z => G.Adj z x).card = 1).card) ≤ 2 * A.card := by
    have hsum := sum_le_sum (s := A) (f := fun a =>
      ((R \ A).filter fun x => G.Adj a x ∧ (A.filter fun z => G.Adj z x).card = 1).card)
      (g := fun _ => 2) (fun a ha => by
        have := private_fiber_card_le_two hG hAind (by simpa [R] using hAR) (by simpa [R] using hMax) ha
        simpa [privateFiber, R] using this)
    simpa [mul_comm] using hsum
  have hpd' : 2 * (R.card - A.card) ≤
      (∑ a ∈ A, (R.filter (G.Adj a)).card) +
        (∑ a ∈ A, ((R \ A).filter fun x =>
          G.Adj a x ∧ (A.filter fun z => G.Adj z x).card = 1).card) := hpd
  simp only [R] at hpd' hU ⊢
  omega

noncomputable def meetA (G : SimpleGraph (Fin n)) (v : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  (coverOutsiders G v \ addableSet G v).filter fun x => ∃ a ∈ A, G.Adj a x

theorem meetA_card_le (G : SimpleGraph (Fin n)) (v : Fin n) (A : Finset (Fin n))
    (hDeg : ∀ a ∈ A, G.degree a ≤ s) :
    (meetA G v A).card +
      (∑ a ∈ A, ((addableSet G v).filter (G.Adj a)).card) +
      (∑ a ∈ A, ((G.neighborFinset v).filter (G.Adj a)).card) ≤ s * A.card := by
  classical
  have hRS : Disjoint (addableSet G v) (G.neighborFinset v) := by
    have hSR : Disjoint (G.neighborFinset v) (addableSet G v)  :=
      (disjoint_neighbor_coverOutsiders G v).mono_right (addableSet_subset_coverOutsiders G v)
    exact hSR.symm
  have hRC : Disjoint (addableSet G v) (meetA G v A) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxR hxC
    have hxNotR : x ∉ addableSet G v := (mem_sdiff.mp (mem_filter.mp hxC).1).2
    exact hxNotR hxR
  have hSC : Disjoint (G.neighborFinset v) (meetA G v A) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxS hxC
    have hxX : x ∈ coverOutsiders G v := (mem_sdiff.mp (mem_filter.mp hxC).1).1
    exact (mem_coverOutsiders.mp hxX).2 ((G.mem_neighborFinset v x).mp hxS)
  have hMeet : ∀ x ∈ meetA G v A, ∃ a ∈ A, G.Adj a x := by
    intro x hx
    exact (mem_filter.mp hx).2
  have h := capacity_of_meeting_pool G A (addableSet G v)
    (G.neighborFinset v) (meetA G v A) hRS hRC hSC hDeg hMeet
  omega


theorem sum_groupCharge_le (G : SimpleGraph (Fin n)) (v : Fin n) (A : Finset (Fin n))
    (hG : G.CliqueFree 4) (hS : Erdos151.Order67.Safe G (G.neighborFinset v))
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hAR : A ⊆ addableSet G v) (hAind : G.IsIndepSet A) :
    let S := G.neighborFinset v
    let j := s + 1 - S.card - A.card
    (∑ y ∈ S, groupCharge2 G v A y) ≤
      2 * (S.filter (Bare G v)).card * j +
        (S.filter (fun y => ¬ Bare G v y)).card * privateCap j := by
  classical
  intro S j
  let Sb := S.filter (Bare G v)
  let Sm := S.filter (fun y => ¬ Bare G v y)
  have hdisj : Disjoint Sb Sm := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    exact (mem_filter.mp hx').2 (mem_filter.mp hx).2
  have hunion : Sb ∪ Sm = S := by
    ext x
    simp only [Sb, Sm, mem_union, mem_filter]
    tauto
  have hsplit : (∑ y ∈ S, groupCharge2 G v A y) =
      (∑ y ∈ Sb, groupCharge2 G v A y) + (∑ y ∈ Sm, groupCharge2 G v A y) := by
    rw [← hunion, sum_union hdisj]
  rw [hsplit]
  have hbare : (∑ y ∈ Sb, groupCharge2 G v A y) ≤ 2 * Sb.card * j := by
    have h := sum_le_sum (s := Sb) (f := fun y => groupCharge2 G v A y)
      (g := fun _ => 2 * j) (fun y hy => by
        have hyS : y ∈ S := (mem_filter.mp hy).1
        have hyB : Bare G v y := (mem_filter.mp hy).2
        exact (group_charge_bare_le G v A y hS cap hAR hAind hyS hyB).trans_eq (by ring))
    simpa [Sb, mul_assoc, mul_comm, mul_left_comm] using h
  have hmark : (∑ y ∈ Sm, groupCharge2 G v A y) ≤ Sm.card * privateCap j := by
    have h := sum_le_sum (s := Sm) (f := fun y => groupCharge2 G v A y)
      (g := fun _ => privateCap j) (fun y hy => by
        have hyS : y ∈ S := (mem_filter.mp hy).1
        have hyM : ¬ Bare G v y := (mem_filter.mp hy).2
        exact group_charge_marked_le G v A y hG hS cap hAR hAind hyS hyM)
    simpa [Sm, mul_comm] using h
  calc
    (∑ y ∈ Sb, groupCharge2 G v A y) + (∑ y ∈ Sm, groupCharge2 G v A y)
        ≤ 2 * Sb.card * j + Sm.card * privateCap j := add_le_add hbare hmark
    _ = 2 * (S.filter (Bare G v)).card * j +
        (S.filter (fun y => ¬ Bare G v y)).card * privateCap j := by simp [Sb, Sm]


noncomputable def missA (G : SimpleGraph (Fin n)) (v : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  (coverOutsiders G v \ addableSet G v).filter fun x => ∀ a ∈ A, ¬ G.Adj x a

theorem missA_eq_filter_repair {G : SimpleGraph (Fin n)} {v : Fin n} {A : Finset (Fin n)} {y x : Fin n} :
    x ∈ (missA G v A).filter (fun x => x ∈ repairGroup G v y) ↔
      x ∈ missingA G v A y := by
  simp only [missA, missingA, repairGroup, mem_filter, mem_sdiff]
  tauto
theorem sum_charge2_missA_eq_sum_groupCharge (G : SimpleGraph (Fin n)) (v : Fin n) (A : Finset (Fin n)) :
    (∑ x ∈ missA G v A, charge2 G v x) =
      ∑ y ∈ G.neighborFinset v, groupCharge2 G v A y := by
  classical
  unfold charge2 groupCharge2
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  have hEqSet : (missA G v A).filter (fun x => x ∈ repairGroup G v y) =
      missingA G v A y := by
    ext x
    exact missA_eq_filter_repair
  rw [← sum_filter]
  rw [hEqSet]


theorem charge_total_bound (G : SimpleGraph (Fin n)) (v : Fin n) (A : Finset (Fin n))
    (hG : G.CliqueFree 4) (hS : Erdos151.Order67.Safe G (G.neighborFinset v))
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hAR : A ⊆ addableSet G v) (hAind : G.IsIndepSet A)
    (hMax : ∀ J ⊆ addableSet G v, G.IsIndepSet J → J.card ≤ A.card) :
    let S := G.neighborFinset v
    let j := s + 1 - S.card - A.card
    let b := (S.filter (Bare G v)).card
    let h := (S.filter (fun y => ¬ Bare G v y)).card
    4 * (addableSet G v).card +
        (∑ x ∈ (coverOutsiders G v \ addableSet G v), charge2 G v x) ≤
      2 * (s + 4) * A.card + 2 * b * j + h * privateCap j := by
  classical
  intro S j b h
  let X := coverOutsiders G v
  let R := addableSet G v
  let M := meetA G v A
  let N := missA G v A
  have hpart : M ∪ N = X \ R := by
    ext x
    simp only [M, N, meetA, missA, mem_union, mem_filter, mem_sdiff]
    constructor
    · rintro (⟨hx, ha⟩ | ⟨hx, ha⟩) <;> exact hx
    · intro hx
      by_cases h : ∃ a ∈ A, G.Adj a x
      · exact Or.inl ⟨hx, h⟩
      · refine Or.inr ⟨hx, ?_⟩
        push Not at h
        exact fun a ha hax => h a ha hax.symm
  have hdisj : Disjoint M N := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxM hxN
    have hxM' : x ∈ meetA G v A := hxM
    have hxN' : x ∈ missA G v A := hxN
    simp only [meetA, missA, mem_filter, mem_sdiff] at hxM' hxN'
    obtain ⟨a, ha, hax⟩ := hxM'.2
    exact hxN'.2 a ha hax.symm
  have hsplit : (∑ x ∈ (X \ R), charge2 G v x) =
      (∑ x ∈ M, charge2 G v x) + (∑ x ∈ N, charge2 G v x) := by
    rw [← hpart, sum_union hdisj]
  have hmeet : (∑ x ∈ M, charge2 G v x) ≤ 2 * M.card := by
    have h := sum_le_sum (s := M) (f := fun x => charge2 G v x) (g := fun _ => 2)
      (fun x hx => by
        have hxXR : x ∈ X \ R := (mem_filter.mp hx).1
        have hxX : x ∈ X := (mem_sdiff.mp hxXR).1
        have hxR : x ∉ R := (mem_sdiff.mp hxXR).2
        exact charge2_le_two G v x hS hxX hxR)
    simpa [mul_comm] using h
  have hmiss : (∑ x ∈ N, charge2 G v x) = ∑ y ∈ S, groupCharge2 G v A y := by
    simpa [N, S] using sum_charge2_missA_eq_sum_groupCharge G v A
  have hgroup : (∑ y ∈ S, groupCharge2 G v A y) ≤ 2 * b * j + h * privateCap j := by
    simpa [S, j, b, h] using sum_groupCharge_le G v A hG hS cap hAR hAind
  have hdeg : ∀ a ∈ A, G.degree a ≤ s := by
    intro a ha
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG a)
  have hcap := meetA_card_le G v A hdeg
  have hD := pool_degree_lower G v A hG hAR hAind hMax
  have hXcard : (X \ R).card = X.card - R.card := by
    exact card_sdiff_of_subset (addableSet_subset_coverOutsiders G v)
  simp only [X, R, M, N] at hsplit hmeet hmiss hcap hD hXcard ⊢
  rw [Nat.mul_assoc 2 (s + 4), Nat.add_mul s 4]
  omega


theorem coverOutsiders_card (G : SimpleGraph (Fin n)) (v : Fin n) :
    (coverOutsiders G v).card = n - 1 - G.degree v := by
  classical
  have hEq : coverOutsiders G v = univ \ insert v (G.neighborFinset v) := by
    ext x
    simp [coverOutsiders]
  have hvS : v ∉ G.neighborFinset v := by simp
  have hins : (insert v (G.neighborFinset v)).card = (G.neighborFinset v).card + 1 := by
    rw [card_insert_of_notMem hvS]
  have hcard : (coverOutsiders G v).card = n - (insert v (G.neighborFinset v)).card := by
    rw [hEq, card_sdiff_of_subset (by simp), card_univ, Fintype.card_fin]
  have hdeg : (G.neighborFinset v).card = G.degree v := G.card_neighborFinset_eq_degree v
  omega

theorem bareDegree_eq_neighborFilter (G : SimpleGraph (Fin n)) (v : Fin n) :
    Erdos151.Order67.bareDegree G v =
      ((G.neighborFinset v).filter (Bare G v)).card := by
  classical
  have hset : (univ.filter (Bare G v)) = (G.neighborFinset v).filter (Bare G v) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, G.mem_neighborFinset]
    constructor
    · intro h
      exact ⟨h.1, h⟩
    · intro h
      exact h.2
  change (univ.filter (Bare G v)).card = _
  rw [hset]

theorem nonbare_filter_card (G : SimpleGraph (Fin n)) (v : Fin n) :
    ((G.neighborFinset v).filter (fun y => ¬ Bare G v y)).card =
      (G.neighborFinset v).card - ((G.neighborFinset v).filter (Bare G v)).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := G.neighborFinset v) (p := fun y => Bare G v y)
  rw [← h, Nat.add_sub_cancel_left]

private lemma le_foldl_max_init (l : List Nat) (acc : Nat) :
    acc ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
      rw [List.foldl_cons]
      exact le_trans (le_max_left _ _) (ih (max acc a))

private lemma le_foldl_max_acc (l : List Nat) (acc x : Nat) (hx : x ∈ l) :
    x ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => simp at hx
  | cons a t ih =>
      rw [List.mem_cons] at hx
      rw [List.foldl_cons]
      rcases hx with hxa | hx
      · rw [hxa]
        exact le_trans (le_max_right _ _) (le_foldl_max_init t (max acc a))
      · exact ih (max acc a) hx

private lemma le_foldl_max (l : List Nat) (x : Nat) (hx : x ∈ l) :
    x ≤ l.foldl max 0 :=
  le_foldl_max_acc l 0 x hx

theorem poolBudget_ge_term (A : Stage) (d b a : Nat) (ha : a ≤ A.s - d) :
    2 * (A.s + 4) * a + 2 * b * (A.s + 1 - d - a) +
        (d - b) * privateCap (A.s + 1 - d - a) ≤ poolBudget A d b := by
  classical
  unfold poolBudget
  let f (p : Nat) :=
    2 * (A.s + 4) * p + 2 * b * (A.s + 1 - d - p) +
      (d - b) * privateCap (A.s + 1 - d - p)
  have hmem : f a ∈ (List.range (A.s - d + 1)).map f := by
    apply List.mem_map.mpr
    exact ⟨a, List.mem_range.mpr (by omega), rfl⟩
  exact le_foldl_max ((List.range (A.s - d + 1)).map f) (f a) hmem

theorem lambda_eq_zero_of_mem_addable (G : SimpleGraph (Fin n)) (v x : Fin n)
    (hS : Erdos151.Order67.Safe G (G.neighborFinset v))
    (hx : x ∈ addableSet G v) : contactLambda2 G v x = 0 := by
  have hxX : x ∈ coverOutsiders G v := addableSet_subset_coverOutsiders G v hx
  have hSafe : Erdos151.Order67.Safe G (insert x (G.neighborFinset v)) := (mem_filter.mp hx).2
  obtain ⟨hB, hU⟩ := (addable_iff_zero_contacts G v x hS hxX).mp hSafe
  simp [contactLambda2, hB, hU]

/-- The per-root lower bound: `contactFloor (d,b)` is at most twice the clipped
contact sum `Λ_v = ∑_{x∉N[v]} min(2, B_x + U_x/2)`.  The summand here is
`contactLambda2 = 2 * λ`. -/
theorem contactFloor_le_lambdaSum_stage (P : Stage) (hn : P.n = n) (G : SimpleGraph (Fin n)) (v : Fin n)
    (hG : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ P.s) :
    contactFloor P (G.degree v) (Erdos151.Order67.bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x := by
  classical
  let S := G.neighborFinset v
  let X := coverOutsiders G v
  let R := addableSet G v
  let d := G.degree v
  let bf := (S.filter (Bare G v)).card
  obtain ⟨A, hAR, hAind, hMax⟩ := exists_max_independent_addable G v
  let aa := A.card
  let j := P.s + 1 - S.card - aa
  let hmark := (S.filter (fun y => ¬ Bare G v y)).card
  have hSsafe : Erdos151.Order67.Safe G S :=
    Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v
  have hSA : Disjoint S A := by
    have hSX : Disjoint S X := disjoint_neighbor_coverOutsiders G v
    exact hSX.mono_right (hAR.trans (addableSet_subset_coverOutsiders G v))
  have hAadd : ∀ x ∈ A, Erdos151.Order67.Safe G (insert x S) := by
    intro x hx
    exact (mem_filter.mp (hAR hx)).2
  have hunion := independent_addable_union hSsafe hAind hAadd
  have hcardSA := cap _ hunion
  have hcardSA' : S.card + A.card ≤ P.s := by
    rwa [card_union_of_disjoint hSA] at hcardSA
  have haa_le : aa ≤ P.s - S.card := by omega
  have hSdeg : S.card = d := by simp [S, d]
  have hj : j = P.s + 1 - d - aa := by simp [j, hSdeg]
  have hmark_eq : hmark = d - bf := by
    simp [hmark, bf, S, nonbare_filter_card G v, hSdeg]
  have hbdeg : Erdos151.Order67.bareDegree G v = bf := bareDegree_eq_neighborFilter G v
  have hagg := charge_total_bound G v A hG hSsafe cap hAR hAind hMax
  have hagg' : 4 * R.card + (∑ x ∈ (X \ R), charge2 G v x) ≤
      2 * (P.s + 4) * aa + 2 * bf * (P.s + 1 - d - aa) +
        (d - bf) * privateCap (P.s + 1 - d - aa) := by
    simpa [R, X, S, aa, j, bf, hmark, hj, hmark_eq, mul_assoc, mul_comm, mul_left_comm] using hagg
  have hpool := poolBudget_ge_term P d bf aa (by simpa [hSdeg] using haa_le)
  have htotal : 4 * R.card + (∑ x ∈ (X \ R), charge2 G v x) ≤
      poolBudget P d bf := by
    calc
      4 * R.card + (∑ x ∈ (X \ R), charge2 G v x)
          ≤ 2 * (P.s + 4) * aa + 2 * bf * (P.s + 1 - d - aa) +
              (d - bf) * privateCap (P.s + 1 - d - aa) := hagg'
      _ ≤ poolBudget P d bf := hpool
  have hlamzero : (∑ x ∈ R, contactLambda2 G v x) = 0 := by
    apply sum_eq_zero
    intro x hx
    exact lambda_eq_zero_of_mem_addable G v x hSsafe hx
  have hpart : R ∪ (X \ R) = X := Finset.union_sdiff_of_subset (addableSet_subset_coverOutsiders G v)
  have hdisj : Disjoint R (X \ R) := disjoint_sdiff_self_right
  have hXcard : X.card = R.card + (X \ R).card := by
    have h := card_union_of_disjoint hdisj
    rw [hpart] at h
    exact h
  have hsumX : (∑ x ∈ X, contactLambda2 G v x) = ∑ x ∈ (X \ R), contactLambda2 G v x := by
    have hsplit := sum_union hdisj (f := fun x => contactLambda2 G v x)
    rw [hpart] at hsplit
    rw [hsplit, hlamzero, Nat.zero_add]
  have hpoint : 4 * (X \ R).card ≤
      (∑ x ∈ (X \ R), contactLambda2 G v x) + (∑ x ∈ (X \ R), charge2 G v x) := by
    have h := sum_le_sum (s := X \ R) (f := fun _ => (4 : Nat))
      (g := fun x => contactLambda2 G v x + charge2 G v x)
      (fun x hx => by
        have hxXR : x ∈ X \ R := hx
        have hxX : x ∈ X := (mem_sdiff.mp hxXR).1
        have hxR : x ∉ R := (mem_sdiff.mp hxXR).2
        exact pointwise_charge_bound G v x hG hSsafe hxX hxR)
    simpa [sum_add_distrib, mul_comm] using h
  have hmain : 4 * X.card - poolBudget P d bf ≤
      ∑ x ∈ (X \ R), contactLambda2 G v x := by
    omega
  have hXcardOut : X.card = n - 1 - d := by simpa [X, d] using coverOutsiders_card G v
  have hfloor : contactFloor P d (Erdos151.Order67.bareDegree G v) =
      4 * X.card - poolBudget P d bf := by
    rw [show Erdos151.Order67.bareDegree G v = bf from hbdeg]
    unfold contactFloor
    rw [hXcardOut]
    rw [hn]
  rw [hfloor, hsumX]
  exact hmain


/-- Both signed bounds for the actual stage. No separate contact floor is needed. -/
theorem contact_score_bounds_stage (P : Stage) (hn : P.n = n)
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ P.s)
    (F : (y : Fin n) → SimpleGraph {v // v ∈ markedNbrs G y})
    (hT : ∀ y, (F y).CliqueFree 3)
    (hExt : ∀ y a b, G.Adj a.val b.val → (F y).Adj a b) :
    let L := fun v => contactFloor P (G.degree v) (bareDegree G v)
    (-(4 * (contactPairBudget G : Int)) ≤
      (contactAllBudget2 G F : Int) - (∑ v, L v) - contactW2 G) ∧
    (-(4 * (contactPairBudget G : Int)) ≤
      (contactHighBudget2 G P.s : Int) - (∑ v ∈ highSet G, L v) - contactW2 G) := by
  have hd (y : Fin n) : G.degree y ≤ P.s := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG y)
  exact doubled_contact_score_bounds G P.s hd F hT hExt _
    (fun v => contactFloor_le_lambdaSum_stage P hn G v hG cap)

theorem firstStage_contactFloor_le_lambdaSum (G : SimpleGraph (Fin 60)) (v : Fin 60)
    (hG : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 12) :
    contactFloor firstStage (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x :=
  contactFloor_le_lambdaSum_stage firstStage rfl G v hG cap

#print axioms firstStage_contactFloor_le_lambdaSum
#print axioms contact_score_bounds_stage
#print axioms contactFloor_le_lambdaSum_stage
#print axioms poolBudget_ge_term
#print axioms charge_total_bound
#print axioms sum_charge2_missA_eq_sum_groupCharge
#print axioms sum_groupCharge_le
#print axioms pool_degree_lower
#print axioms meetA_card_le
#print axioms private_fiber_card_le_two
#print axioms charge2_le_two
#print axioms group_charge_marked_le
#print axioms group_charge_bare_le
#print axioms repair_independence_cap
#print axioms pointwise_charge_bound
#print axioms two_terms_le_charge2
#print axioms exists_repair_of_contactB_eq_one_U_zero
#print axioms exists_repair_of_contactU_eq_three
#print axioms no_triangle_in_neighborSet
#print axioms exists_two_repairs_of_contactU_eq_two
#print axioms contactU_ne_one
#print axioms exists_unique_bare_of_contactB_eq_one
#print axioms bare_of_mem_repairGroup_of_bare_root
#print axioms meets_of_mem_repairGroup
#print axioms addable_iff_zero_contacts
end Erdos151.Order67.G12
