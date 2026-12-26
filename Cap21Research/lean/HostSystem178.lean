import TerminalBound178

/-! Project the original feasibility and assignment predicates to lower
    bounds on integer sums over the hosts. Forget the degree stored in
    the sample. Keep the role, cut row and both deletion labels. -/
namespace Erdos151.Cap21.Limit.At178
open Erdos151.PriceCheck Erdos151.Adaptive.Trial Role

def host (y : Sample) : Sample := {y with d := 0}

structure Form where
  coeff : Sample → ℤ
  rhs : ℤ

def total (L : Profile) (f : Sample → ℤ) := ws L fun y => f (host y)
def Form.Holds (L : Profile) (a : Form) := a.rhs ≤ total L a.coeff
def Valid (L : Profile) (S : List Form) := ∀ a ∈ S, Form.Holds L a

def neg (a : Form) : Form := ⟨fun y => -a.coeff y, -a.rhs⟩

theorem total_neg (L : Profile) (f : Sample → ℤ) :
    total L (fun y => -f y) = -total L f := by
  induction L with
  | nil => simp [total,ws]
  | cons a L ih =>
    simp only [total,ws,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

def role (r : Role) (n : ℤ) : Form := ⟨fun y => if y.role = r then 1 else 0,n⟩

def equations : List Form := [
  role stay 58, role Role.pre 35, role last 1, role idle 84,
  ⟨Sample.bareFlow,0⟩, ⟨Sample.markFlow,0⟩]

def lower : List Form := [
  ⟨fun y => y.f 178,888⟩, ⟨Sample.g,0⟩, ⟨Sample.h,0⟩,
  ⟨Sample.crossing,0⟩, ⟨Sample.reserve,19⟩, ⟨Sample.root,296⟩,
  ⟨Sample.energy,247⟩, ⟨score,0⟩]

def thresholds (r : ℤ) : List Form := [
  ⟨fun y => y.c r,296⟩, ⟨fun y => y.t r,296⟩,
  ⟨fun y => y.c r - y.loss r,247⟩, ⟨fun y => y.t r - y.loss r,247⟩]

def system : List Form :=
  equations ++ equations.map neg ++ lower ++ (signed (-19) 13).flatMap thresholds

variable {L : Profile} {tags : List Tag}

private theorem eqs (fit : feasible 178 1 (withTags L tags)) :
    ∀ a ∈ equations, total L a.coeff = a.rhs := by
  obtain ⟨_,_,s,p,l,i,_,_,b,m,_⟩ := fit
  unfold count at s p l i
  simp only [equations,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,role,total]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact (hostSum_eq L tags (f := fun y => if y.role = stay then 1 else 0)
        (by rintro ⟨r,_,_,_,_⟩; cases r <;> simp [Sample.graph])).symm.trans s
  · exact (hostSum_eq L tags (f := fun y => if y.role = Role.pre then 1 else 0)
        (by rintro ⟨r,_,_,_,_⟩; cases r <;> simp [Sample.graph])).symm.trans p
  · exact (hostSum_eq L tags (f := fun y => if y.role = Role.last then 1 else 0)
        (by rintro ⟨r,_,_,_,_⟩; cases r <;> simp [Sample.graph])).symm.trans l
  · exact (hostSum_eq L tags (f := fun y => if y.role = idle then 1 else 0)
        (by rintro ⟨r,_,_,_,_⟩; cases r <;> simp [Sample.graph])).symm.trans i
  · exact (hostSum_eq L tags (f := Sample.bareFlow)
        (by intro y h; simp [Sample.bareFlow,h])).symm.trans b
  · exact (hostSum_eq L tags (f := Sample.markFlow)
        (by intro y h; simp [Sample.markFlow,h])).symm.trans m

private theorem lowers (h : joint 178 1 L tags) : Valid L lower := by
  have sc := score_nonneg h.1 h.2.1 h.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,cr,f,g,b,rt,en,re,_⟩ := h.2.1
  have e : (fun y => score (host y)) = score := by
    funext y
    rcases y with ⟨r,x,i,j,d⟩
    cases r <;> rfl
  simp only [Valid,lower,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,Form.Holds,total,e]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,sc⟩
  · rw [hostSum_eq L tags (f := fun y => y.f 178) (by intro y h; simp [Sample.f,h])] at f
    exact f
  · rw [hostSum_eq L tags (f := Sample.g) (by intro y h; simp [Sample.g,h])] at g
    exact g
  · rw [hostSum_eq L tags (f := Sample.h) (by intro y h; simp [Sample.h,h])] at b
    exact b
  · rw [hostSum_eq L tags (f := Sample.crossing)
      (by rintro ⟨r,_,_,_,_⟩; cases r <;> simp [Sample.crossing,Sample.gone,Sample.graph])] at cr
    exact cr
  · rw [hostSum_eq L tags (f := Sample.reserve)
      (by rintro ⟨r,_,_,_,_⟩; cases r <;> simp [Sample.reserve,Sample.graph])] at re
    exact re
  · rw [hostSum_eq L tags (f := Sample.root)
      (by intro y hy; simp [Sample.root,hy])] at rt
    exact rt
  · rw [hostSum_eq L tags (f := Sample.energy)
      (by rintro ⟨r,_,_,_,_⟩; cases r <;> simp [Sample.energy,Sample.root,Sample.graph])] at en
    exact en

private theorem cuts (h : joint 178 1 L tags) (r : ℤ) (hr : r ∈ signed (-19) 13) :
    Valid L (thresholds r) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := h.2.1
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true ((List.all_eq_true.mp all) r hr)
  have off (y : Sample) (e : ¬y.graph) : y.c r = 0 ∧ y.t r = 0 ∧ y.loss r = 0 := by
    rcases y with ⟨g,x,m,B,k⟩
    cases g <;> simp [Sample.graph,Sample.c,Sample.t,Sample.loss,Sample.onSet,Sample.gone] at e ⊢
  rw [hostSum_eq L tags (fun y e => (off y e).1)] at a
  rw [hostSum_eq L tags (fun y e => (off y e).2.1)] at b
  rw [hostSum_eq L tags (f := fun y => y.c r - y.loss r)
    (fun y e => by rw [(off y e).1,(off y e).2.2,sub_zero])] at c
  rw [hostSum_eq L tags (f := fun y => y.t r - y.loss r)
    (fun y e => by rw [(off y e).2.1,(off y e).2.2,sub_zero])] at d
  simp only [Valid,thresholds,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,Form.Holds,total]
  exact ⟨a,b,c,d⟩

theorem system_valid (h : joint 178 1 L tags) : Valid L system := by
  have eq := eqs h.2.1
  intro a ha
  simp only [system,List.mem_append,List.mem_map,List.mem_flatMap] at ha
  rcases ha with ((ha|⟨b,hb,rfl⟩)|ha)|⟨r,hr,ha⟩
  · exact le_of_eq (eq a ha).symm
  · unfold Form.Holds neg
    simp only [total_neg,eq b hb,le_refl]
  · exact lowers h a ha
  · exact cuts h r hr a ha

#print axioms system_valid
end Erdos151.Cap21.Limit.At178
