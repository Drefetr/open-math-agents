import TwoExit

/-! Three extra edges cannot include two disjoint edges. -/
namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G Q : SimpleGraph (Fin n)}
  {P T U K A R : Finset (Fin n)} {x y z : Fin n} {D : Fin n → Finset (Fin n)}

def extras (G : SimpleGraph (Fin n)) (K : Finset (Fin n)) (x : Fin n) :=
  (K ×ˢ ((activeSet G \ K).erase x)).filter fun t => (markedGraph G).Adj t.1 t.2

theorem mem_extras {i j : Fin n} : (i,j) ∈ extras G K x ↔
    i ∈ K ∧ j ≠ x ∧ j ∈ activeSet G ∧ j ∉ K ∧ (markedGraph G).Adj i j := by
  simp [extras,and_assoc]

/-- An initial witness using i must use every one of its eight contacts. -/
theorem full_eight (h4 : G.CliqueFree 4) (w : Witness G Q) {i : Fin n}
    (hi : i ∈ sites Q) (eight : into (markedGraph G) (activeSet G) i = 8) :
    Q.neighborFinset i = (activeSet G).filter ((markedGraph G).Adj i) := by
  have free : Q.CliqueFree 4 := h4.anti (fun _ _ e => (w.1 e).1)
  refine eq_of_subset_of_card_le ?_ ?_
  · intro j hj
    have e := (mem_neighborFinset _ _ _).mp hj
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Q,w,i,e.symm⟩,w.1 e⟩
  · rw [card_neighborFinset_eq_degree]
    rw [into_card] at eight
    have := Order27.minimum free w.2 hi
    omega

variable {i j a b : Fin n}

def third (G : SimpleGraph (Fin n)) (i j v : Fin n) :=
  v ∈ activeSet G ∧ (markedGraph G).Adj i v ∧ (markedGraph G).Adj j v

theorem two_thirds (h4 : G.CliqueFree 4) (on : i ∈ activeSet G)
    (eight : into (markedGraph G) (activeSet G) i = 8) (e : (i,j) ∈ extras G K x) :
    ∃ v w, v ≠ w ∧ third G i j v ∧ third G i j w := by
  obtain ⟨Q,q,y,iy⟩ := (mem_filter.mp on).2
  have top := full_eight h4 q (member iy) eight
  obtain ⟨_,_,ja,_,ij⟩ := mem_extras.mp e
  have hj : j ∈ Q.neighborFinset i := top.symm ▸ mem_filter.mpr ⟨ja,ij⟩
  obtain ⟨v,hv,w,hw,ne,jv,jw⟩ := two_iff.mp (two_link q.2 i j hj)
  rw [top] at hv hw
  exact ⟨v,w,ne,⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2,q.1 jv⟩,
    ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2,q.1 jw⟩⟩

private def nextEdge (K : Finset (Fin n)) (i j v : Fin n) :=
  if v ∈ K then (v,j) else (i,v)

private theorem step {v : Fin n} (e : (i,j) ∈ extras G K x) (h : third G i j v) (ne : v ≠ x) :
    nextEdge K i j v ∈ extras G K x ∧ nextEdge K i j v ≠ (i,j) := by
  obtain ⟨ik,jx,ja,jk,ij⟩ := mem_extras.mp e
  obtain ⟨va,iv,jv⟩ := h
  unfold nextEdge
  split
  · rename_i vk
    exact ⟨mem_extras.mpr ⟨vk,jx,ja,jk,jv.symm⟩,fun eq => iv.ne (Prod.mk.inj eq).1.symm⟩
  · rename_i vk
    exact ⟨mem_extras.mpr ⟨ik,ne,va,vk,iv⟩,fun eq => jv.ne (Prod.mk.inj eq).2.symm⟩

/-- In a disjoint pair each edge has a triangle through x, since its
    two triangles could otherwise use two more distinct extra edges. -/
private theorem through (h4 : G.CliqueFree 4) (sub : K ⊆ activeSet G)
    (eight : ∀ i ∈ K, into (markedGraph G) (activeSet G) i = 8)
    (few : (extras G K x).card ≤ 3) (e : (i,j) ∈ extras G K x) (f : (a,b) ∈ extras G K x)
    (ia : i ≠ a) (jb : j ≠ b) : G.Adj x i ∧ G.Adj x j := by
  let E := extras G K x
  have inside : i ∈ K := (mem_extras.mp e).1
  obtain ⟨v,w,ne,hv,hw⟩ := two_thirds h4 (sub inside) (eight i inside) e
  suffices third G i j x from ⟨this.2.1.1.symm,this.2.2.1.symm⟩
  by_contra off
  have keep (z) (h : third G i j z) : nextEdge K i j z ∈ (E.erase (i,j)).erase (a,b) := by
    obtain ⟨mem,eq⟩ := step e h (fun r => off (r ▸ h))
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨eq,mem⟩⟩
    unfold nextEdge
    split <;> simp [ia,jb]
  have f' : (a,b) ∈ E.erase (i,j) :=
    mem_erase.mpr ⟨fun eq => ia (Prod.mk.inj eq.symm).1,f⟩
  have small : ((E.erase (i,j)).erase (a,b)).card ≤ 1 := by
    rw [card_erase_of_mem f',card_erase_of_mem e]
    omega
  have eq := card_le_one.mp small _ (keep v hv) _ (keep w hw)
  unfold nextEdge at eq
  split_ifs at eq
  · exact ne (Prod.mk.inj eq).1
  · exact hv.2.1.ne (Prod.mk.inj eq).1.symm
  · exact hw.2.1.ne (Prod.mk.inj eq).1
  · exact ne (Prod.mk.inj eq).2

theorem no_matching (h4 : G.CliqueFree 4) (sub : K ⊆ activeSet G)
    (eight : ∀ i ∈ K, into (markedGraph G) (activeSet G) i = 8)
    (few : (extras G K x).card ≤ 3) (e : (i,j) ∈ extras G K x) (f : (a,b) ∈ extras G K x) :
    i = a ∨ j = b := by
  by_contra! dis
  obtain ⟨xi,xj⟩ := through h4 sub eight few e f dis.1 dis.2
  obtain ⟨xa,xb⟩ := through h4 sub eight few f e dis.1.symm dis.2.symm
  have inside := (mem_extras.mp e).1
  obtain ⟨v,w,ne,hv,hw⟩ := two_thirds h4 (sub inside) (eight _ inside) e
  obtain ⟨t,ht,tx⟩ : ∃ t, third G i j t ∧ t ≠ x := by
    by_cases eq : v = x
    · exact ⟨w,hw,eq ▸ ne.symm⟩
    · exact ⟨v,hv,eq⟩
  have xt : G.Adj x t := by
    have hit := (step e ht tx).1
    unfold nextEdge at hit
    split at hit
    · by_cases ta : t = a
      · exact ta.symm ▸ xa
      exact (through h4 sub eight few hit f ta dis.2).1
    · by_cases tb : t = b
      · exact tb.symm ▸ xb
      exact (through h4 sub eight few hit f dis.1 tb).2
  exact graphCliqueFour_false h4 xi xj xt (mem_extras.mp e).2.2.2.2.1 ht.2.2.1 ht.2.1.1.symm

#print axioms full_eight
#print axioms two_thirds
#print axioms no_matching
end
end Erdos151.Adaptive.Component
