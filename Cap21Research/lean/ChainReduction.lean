import ChainColour

namespace Erdos151.Adaptive.Component.Five
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n : ℕ} {Q G : SimpleGraph (Fin n)} {x a b c d e i j v w : Fin n}
  {L R K : Finset (Fin n)}

/-- Delete all four crossings in a minimal witness. The untouched triangle
    xbd controls the only possible conflict between the two ends. -/
theorem Chain.reducible (p : Chain Q x a b c d e L R) : False := by
  obtain ⟨f,hf⟩ := p.minimal.2 (trimmed Q L R) (fun _ _ h => h.1)
    (fun h => (h p.ab).2 (.inl ⟨p.al,p.br⟩))
  have sym := hf.1
  have off (i) : ¬ crosses L R x i := by simp [crosses,p.offL,p.offR]
  have rev (i) : ¬ crosses L R i x := fun h => off i h.symm
  have onL {i j} (il : i ∈ L) (jl : j ∈ L) : ¬ crosses L R i j :=
    fun h => h.elim (fun z => p.apart jl z.2) (fun z => p.apart il z.2)
  have onR {i j} (ir : i ∈ R) (jr : j ∈ R) : ¬ crosses L R i j :=
    fun h => h.elim (fun z => p.apart z.1 ir) (fun z => p.apart z.1 jr)
  obtain ⟨xb,xd⟩ := p.ends
  have good := hf.2 x b d ⟨xb,off b⟩ ⟨p.bd,onR p.br p.dr⟩ ⟨xd.symm,rev d⟩
  obtain ⟨q,r,left,mid,right⟩ := extend_chain _ _ _ (f a c) (f c e) good
  let colour (i j : Fin n) :=
    if i = a then !(f x b) else if i = e then !(f d x) else if j = b then q else r
  let g (i j : Fin n) :=
    if i ∈ L ∧ j ∈ R then colour i j else if j ∈ L ∧ i ∈ R then colour j i else f i j
  have gs (i j) : g i j = g j i := by
    unfold g
    rw [sym i j]
    split_ifs with h k <;> try rfl
    exact (p.apart h.1 k.2).elim
  have same {i j} (h : ¬ crosses L R i j) : g i j = f i j := by
    unfold crosses at h
    push Not at h
    unfold g
    split_ifs <;> grind
  have ab : g a b = !(f x b) := by simp [g,p.al,p.br,colour]
  have cb : g c b = q := by simp [g,p.cl,p.br,colour,p.ca.ne,p.ce.ne]
  have cd : g c d = r := by simp [g,p.cl,p.dr,colour,p.ca.ne,p.ce.ne,p.bd.ne.symm]
  have ed : g e d = !(f d x) := by simp [g,p.el,p.dr,colour,p.ae.symm]
  have protect {i j k} (il : i ∈ L) (jr : j ∈ R) (ij : Q.Adj i j)
      (jk : Q.Adj j k) (ki : Q.Adj k i) :
      ¬ (g i j = g j k ∧ g j k = g k i) := by
    rcases p.triangles il jr ij jk ki with
      ⟨rfl,rfl,rfl|rfl⟩ | ⟨rfl,rfl,rfl|rfl⟩ | ⟨rfl,rfl,rfl|rfl⟩ | ⟨rfl,rfl,rfl|rfl⟩
    · rw [ab,gs _ _,same (off _)]
      simp
    · rw [ab,gs _ _,cb,same (onL p.cl p.al),sym k i]
      exact left
    · rw [cb,gs _ _,ab,same (onL p.al p.cl)]
      grind
    · rw [cb,same (onR p.br p.dr),gs k i,cd]
      grind
    · rw [cd,same (onR p.dr p.br),sym j k,gs k i,cb]
      grind
    · rw [cd,gs _ _,ed,same (onL p.el p.cl),sym k i]
      exact right
    · rw [ed,gs _ _,cd,same (onL p.cl p.el)]
      grind
    · rw [ed,same (rev _)]
      simp
  have safe {i j k} (h : crosses L R i j) (ij : Q.Adj i j) (jk : Q.Adj j k)
      (ki : Q.Adj k i) : ¬ (g i j = g j k ∧ g j k = g k i) := by
    rcases h with ⟨il,jr⟩|⟨jl,ir⟩
    · exact protect il jr ij jk ki
    · rw [gs i j,gs j k,gs k i]
      have := protect jl ir ij.symm ki.symm jk.symm
      grind
  apply p.minimal.1
  refine ⟨g,gs,?_⟩
  intro i j k ij jk ki mono
  by_cases u : crosses L R i j
  · exact safe u ij jk ki mono
  by_cases v : crosses L R j k
  · exact safe v jk ki ij ⟨mono.2,(mono.1.trans mono.2).symm⟩
  by_cases w : crosses L R k i
  · exact safe w ki ij jk ⟨(mono.1.trans mono.2).symm,mono.1⟩
  rw [same u,same v,same w] at mono
  exact hf.2 i j k ⟨ij,u⟩ ⟨jk,v⟩ ⟨ki,w⟩ mono

theorem impossible (s : Split Q x L R) : False := by
  rcases classify s with ⟨_,_,_,_,_,p⟩|⟨_,_,_,_,_,p⟩ <;> exact p.reducible

#print axioms Chain.reducible
#print axioms impossible
end
end Erdos151.Adaptive.Component.Five
