import order67_lean.r13survival.Certificate
import order67_lean.floor125.Survival

/-! The finite link at a Round 15 root. Both closures and the loss of
any additional position depend only on the numbered adjacency matrix
and excess vector. The least-closure definitions do not choose an order
of updates. -/
namespace Erdos151.Order67.Master.Joint
open Reduction Exterior41 Floor125 R13
open scoped Classical

variable {n : Nat} {Q : Host} {x : V} {L : Link n} {a : Numbering Q x L}
  {P : Set67} {s : Fin n → Prop}

def Shut (L : Link n) (after : Bool) (s : Fin n → Prop) :=
  ∀ i, (after = true ∨ L.w i ≤ 1) →
    L.w i < count (fun j => s j ∧ L.adj i j) + (if after then 1 else 0) → s i

def closure (L : Link n) (after : Bool) (s : Fin n → Prop) :=
  fun i => ∀ t, Shut L after t → (∀ j, s j → t j) → t i

def starts (L : Link n) (i : Fin n) :=
  ¬ L.Strong (fun j => ¬ closure L false (· = i) j)

theorem shut {b} (im : Image a P s) :
    Floor125.Closed Q x b P ↔ Shut L b s := by
  have eq (i) : count (fun z => Q.adj (a.f i) z ∧ P z) =
      count (fun j => s j ∧ L.adj i j) := by
    rw [← im.degree_into_mask]
    unfold into
    congr 1
    funext z
    exact propext and_comm
  constructor
  · intro cl i flag bound
    apply (im.2 i).mp
    apply cl _ (a.adj i)
    · rw [a.label]
      exact flag.imp_right fun _ => by omega
    rw [a.label,eq i]
    omega
  · intro cl y xy flag bound
    obtain ⟨i,rfl⟩ := a.onto y xy
    rw [a.label] at flag
    rw [a.label,eq i] at bound
    exact (im.2 i).mpr (cl i (flag.imp_right fun _ => by omega) (by omega))

theorem closureImage (b : Bool) (im : Image a P s) :
    Image a (losses Q x b P) (closure L b s) := by
  refine ⟨fun _ p => p.1,fun i => ?_⟩
  constructor
  · intro gone t cl ini
    let T := fun z => ∃ j, a.f j = z ∧ t j
    have lift : Image a T t :=
      ⟨fun _ ⟨j,h,_⟩ => h ▸ a.adj j,
        fun j => ⟨fun ⟨_,e,h⟩ => a.inj e ▸ h,fun h => ⟨j,rfl,h⟩⟩⟩
    apply (lift.2 i).mp
    apply gone.2 T ((shut lift).mpr cl)
    intro z e p
    obtain ⟨j,rfl⟩ := a.onto z e
    exact ⟨j,rfl,ini j ((im.2 j).mp p)⟩
  intro ci
  have pull : Image a (losses Q x b P) (fun j => losses Q x b P (a.f j)) :=
    ⟨fun _ p => p.1,fun _ => Iff.rfl⟩
  exact ci _ ((shut pull).mp (losses_closed _ _ _ _)) (fun j p =>
    ⟨a.adj j,fun _ _ sub => sub _ (a.adj j) ((im.2 j).mpr p)⟩)

theorem same (a : Numbering Q x L) (i : Fin n) :
    Image a (· = a.f i) (· = i) :=
  ⟨fun _ p => p.symm ▸ a.adj i,fun _ => ⟨a.inj,congrArg a.f⟩⟩

theorem starts_iff (a : Numbering Q x L) (i : Fin n) :
    Start Q x (a.f i) ↔ starts L i := by
  have im : Image a (fun z => Q.adj x z ∧ ¬ losses Q x false (· = a.f i) z)
      (fun j => ¬ closure L false (· = i) j) :=
    ⟨fun _ p => p.1,fun j => (and_iff_right (a.adj j)).trans
      (not_congr ((closureImage false (same a i)).2 j))⟩
  exact (and_iff_right (a.adj i)).trans (not_congr im.strong_eq)

theorem after_eq (L : Link n) (s : Fin n → Prop) : closure L true s = L.gone s := by
  have sh (t) : Shut L true t ↔ L.Closed t := by
    simp only [Shut,Link.Closed,if_true,true_or,forall_const,Nat.lt_succ_iff]
  funext i
  simp only [closure,sh,Link.gone]

theorem omission (a : Numbering Q x L) (i : Fin n) :
    Image a (Floor125.gone Q x (a.f i)) (L.omitted i) := by
  rw [Link.omitted,← after_eq]
  exact closureImage true (same a i)

theorem extra (a : Numbering Q x L) (i j : Fin n) :
    Image a (losses Q x true (fun t => Floor125.gone Q x (a.f i) t ∨ t = a.f j))
      (L.extra i j) := by
  rw [Link.extra,← after_eq]
  apply closureImage
  exact ⟨fun z p => p.elim ((omission a i).1 z) ((same a j).1 z),
    fun k => or_congr ((omission a i).2 k) ((same a j).2 k)⟩

theorem cost_eq (im : Image a P s) : cost Q x P = L.loss s := by
  rw [← im.loss_eq]
  unfold cost loss
  rw [twice_edges]
  omega

def must (L : Link n) (i j : Fin n) := ¬ L.omitted i j ∧ 59 < L.loss (L.extra i j)

theorem must_iff (a : Numbering Q x L) (i j : Fin n) :
    Required true Q x (a.f i) (a.f j) ↔ must L i j := by
  rw [Required,(omission a i).2 j,cost_eq (extra a i j)]
  rfl

def needs (L : Link n) (j : Fin n) (s : Fin n → Prop) :=
  ∃ i, starts L i ∧ must L i j ∧ ∀ z, s z → L.omitted i z

def gives (L : Link n) (j : Fin n) (s : Fin n → Prop) :=
  L.Strong (fun i => i ≠ j ∧ ¬ s i)

theorem needs_iff (im : Image a P s) (j : Fin n) :
    Requests true Q x (a.f j) P ↔ needs L j s := by
  constructor
  · rintro ⟨v,start,require,all⟩
    obtain ⟨i,rfl⟩ := a.onto v start.1
    exact ⟨i,(starts_iff a i).mp start,(must_iff a i j).mp require,
      fun z hz => ((omission a i).2 z).mp (all _ ((im.2 z).mpr hz))⟩
  rintro ⟨i,start,require,all⟩
  refine ⟨a.f i,(starts_iff a i).mpr start,(must_iff a i j).mpr require,?_⟩
  intro v hv
  obtain ⟨z,rfl⟩ := a.onto v (im.1 v hv)
  exact ((omission a i).2 z).mpr (all _ ((im.2 z).mp hv))

theorem gives_iff (im : Image a P s) (j : Fin n) :
    Offers Q x (a.f j) P ↔ gives L j s := by
  have h : Image a (fun t => Q.adj x t ∧ t ≠ a.f j ∧ ¬ P t)
      (fun i => i ≠ j ∧ ¬ s i) := by
    refine ⟨fun _ t => t.1,fun i => ?_⟩
    exact (and_iff_right (a.adj i)).trans (and_congr
      (not_congr ⟨a.inj,congrArg a.f⟩) (not_congr (im.2 i)))
  exact h.strong_eq

end Erdos151.Order67.Master.Joint
