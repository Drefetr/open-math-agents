import order67_lean.partition.Chain

namespace Erdos151.Order67.Partition

abbrev Table := List Row
def inputs (t : Table) := t.map Row.input
def removals (t : Table) := t.flatMap Row.cuts
def residuals (t : Table) := (t.map Row.output).filter (fun i => i.mask != 0)

structure Valid (t : Table) : Prop where
  unique : ((inputs t).map Entry.key).Nodup
  rows : ∀ w ∈ t, w.check = true

structure Closed (t : Table) : Prop extends Valid t where
  empty : residuals t = []

/-- Multiset equality on each of the three supplied tables, independently.
In particular, extra copies of an otherwise legitimate cut cannot be dropped. -/
structure Joined (t : Table) (ins : List Entry) (cuts : List Removal) (outs : List Entry) :
    Prop where
  valid : Valid t
  start : ins.Perm (inputs t)
  ledger : cuts.Perm (removals t)
  finish : outs.Perm (residuals t)

variable {t : Table} {ins outs : List Entry} {cuts : List Removal}

theorem Valid.join (v : Valid t) : Joined t (inputs t) (removals t) (residuals t) :=
  ⟨v, .refl _, .refl _, .refl _⟩

theorem Joined.permute (j : Joined t ins cuts outs) {is os : List Entry} {cs : List Removal}
    (p : is.Perm ins) (q : cs.Perm cuts) (r : os.Perm outs) : Joined t is cs os :=
  ⟨j.valid, p.trans j.start, q.trans j.ledger, r.trans j.finish⟩

theorem Joined.unique (j : Joined t ins cuts outs) : (ins.map Entry.key).Nodup :=
  (j.start.map Entry.key).nodup_iff.mpr j.valid.unique

theorem Joined.noOrphan (j : Joined t ins cuts outs) {c : Removal} (hc : c ∈ cuts) :
    c.item.mask ≠ 0 ∧ ∃ i ∈ ins, c.item.key = i.key ∧ subset c.item.mask i.mask = true := by
  obtain ⟨w,hw,hc⟩ := List.mem_flatMap.mp (j.ledger.mem_iff.mp hc)
  obtain ⟨a,b,d⟩ := chain_shape (Row.sound (j.valid.rows w hw)) c hc
  exact ⟨b,w.input,j.start.mem_iff.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),a,subset_iff.mpr d⟩

theorem Joined.remaining (j : Joined t ins cuts outs) (o : Entry) :
    o ∈ outs ↔ o.mask ≠ 0 ∧ ∃ w ∈ t, w.output = o := by
  rw [j.finish.mem_iff]
  simp only [residuals, List.mem_filter, List.mem_map, bne_iff_ne, and_comm]

private theorem balance_rows (ok : ∀ w ∈ t, w.check = true) (k : Key) (x : Nat) :
    (removals t).countP (assigned k x) + (residuals t).countP (hit k x) =
      (inputs t).countP (hit k x) := by
  induction t with
  | nil => rfl
  | cons w ws ih =>
    have br := chain_balance (Row.sound (ok w (by simp))) k x
    have tail := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz))
    unfold unitBit at br
    unfold removals residuals inputs at tail ⊢
    simp only [List.flatMap_cons, List.map_cons, List.countP_append, List.countP_cons,
      List.filter_cons, Row.output] at *
    split
    next =>
      rw [List.countP_cons]
      simp only [hit_iff] at br ⊢
      omega
    next h =>
      simp only [bne_iff_ne, Decidable.not_not] at h
      simp [h, hit_iff] at br
      simp only [hit_iff]
      omega

theorem Joined.balance (j : Joined t ins cuts outs) (k : Key) (x : Nat) :
    cuts.countP (assigned k x) + outs.countP (hit k x) = ins.countP (hit k x) := by
  rw [j.start.countP_eq, j.ledger.countP_eq, j.finish.countP_eq]
  exact balance_rows j.valid.rows k x

def Contains (is : List Entry) (k : Key) (x : Nat) : Prop := ∃ i ∈ is, hit k x i = true

theorem input_once {k : Key} {x : Nat} (nd : (ins.map Entry.key).Nodup)
    (h : Contains ins k x) : ins.countP (hit k x) = 1 := by
  induction ins with
  | nil => simp [Contains] at h
  | cons i is ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.countP_cons]
    split
    next hi =>
      have z : is.countP (hit k x) = 0 := by
        apply List.countP_eq_zero.mpr
        intro a ha eq
        exact nd.1 (List.mem_map.mpr
          ⟨a,ha,(hit_iff.mp eq).1.trans (hit_iff.mp hi).1.symm⟩)
      rw [z]
    next hi =>
      obtain ⟨a,ha,eq⟩ := h
      rcases List.mem_cons.mp ha with rfl | ha
      · contradiction
      · exact ih nd.2 ⟨a,ha,eq⟩

/-- A partial join retains exactly the incoming bits with no assigned occurrence. -/
theorem Joined.leftover (j : Joined t ins cuts outs) (k : Key) (x : Nat) :
    Contains outs k x ↔ Contains ins k x ∧ cuts.countP (assigned k x) = 0 := by
  have b := j.balance k x
  constructor
  · intro h
    have pos : 0 < outs.countP (hit k x) := List.countP_pos_iff.mpr h
    have ent : Contains ins k x := List.countP_pos_iff.mp (by omega : 0 < ins.countP (hit k x))
    have one := input_once j.unique ent
    exact ⟨ent,by omega⟩
  · rintro ⟨ent,z⟩
    have one := input_once j.unique ent
    exact List.countP_pos_iff.mp (by omega : 0 < outs.countP (hit k x))

theorem Joined.once (j : Joined t ins cuts []) {k : Key} {x : Nat} (h : Contains ins k x) :
    cuts.countP (assigned k x) = 1 := by
  simpa [input_once j.unique h] using j.balance k x

theorem Closed.join (c : Closed t) : Joined t (inputs t) (removals t) [] :=
  c.empty ▸ c.toValid.join

theorem Closed.once (c : Closed t) {k : Key} {x : Nat} (h : Contains (inputs t) k x) :
    (removals t).countP (assigned k x) = 1 :=
  c.join.once h

variable {G : Type} {eligible : G → Prop} {realizes : G → Key → Nat → Prop}

/-- The caller must supply an actual common refinement of one of the input bits. -/
def Bridge (t : Table) (eligible : G → Prop) (realizes : G → Key → Nat → Prop) : Prop :=
  ∀ g, eligible g → ∃ k x, Contains (inputs t) k x ∧ realizes g k x

/-- One obligation per label, over every realization of every bit it spends. -/
def Obligation (t : Table) (realizes : G → Key → Nat → Prop) (l : Label) : Prop :=
  ∀ c ∈ removals t, c.label = l → ∀ x, live c.item.mask x → ∀ g, realizes g c.item.key x → False

def labels (t : Table) := (removals t).map Removal.label

theorem Closed.exclude (cl : Closed t) (bridge : Bridge t eligible realizes)
    (sound : ∀ l ∈ labels t, Obligation t realizes l) : ∀ g, ¬ eligible g := by
  intro g hg
  obtain ⟨k,x,incoming,hg'⟩ := bridge g hg
  have pos : 0 < (removals t).countP (assigned k x) := by rw [cl.once incoming]; decide
  obtain ⟨c,hc,hx⟩ := List.countP_pos_iff.mp pos
  obtain ⟨eq,bit⟩ := hit_iff.mp hx
  exact sound c.label (List.mem_map.mpr ⟨c,hc,rfl⟩) c hc rfl x bit g (eq.symm ▸ hg')

end Erdos151.Order67.Partition
