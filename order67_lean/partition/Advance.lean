import order67_lean.partition.Checkpoint
import order67_lean.partition.Accounting

namespace Erdos151.Order67.Partition

theorem chain_le {k : Key} {m r : Mask} {cs : List Removal} (ok : chain k m cs r = true) :
    r ≤ m := by
  have sub : subset r m = true := by
    apply subset_iff.mpr
    intro x hx
    have h := chain_balance ok k x
    by_cases hm : live m x
    · exact hm
    · simp [unitBit,hit_iff,hx,hm] at h
  exact (beq_iff_eq.mp sub) ▸ (show r &&& m ≤ m from Nat.and_le_right)

private theorem next_rest {w v : Row} (eq : nextRow w = some v) : v.rest = w.rest := by
  unfold nextRow at eq
  split at eq
  · contradiction
  · split at eq
    · contradiction
    · cases eq; rfl

private theorem keys_sublist (t : Table) :
    ((inputs (advance t)).map Entry.key).Sublist ((inputs t).map Entry.key) := by
  induction t with
  | nil => exact .refl _
  | cons w ws ih =>
    simp only [advance,inputs,List.map_cons,List.filterMap_cons] at *
    cases eq : nextRow w with
    | none => exact .cons _ ih
    | some v =>
      have he : v.input.key = w.input.key := by
        unfold nextRow at eq
        split at eq
        · contradiction
        · split at eq
          · contradiction
          · cases eq; rfl
      simp only [List.map_cons, he]
      exact .cons_cons _ ih

/-- Reuse the unspent suffix as a checked table in its own right. -/
theorem Block.advanceBlock {t : Table} {lo hi n b : Nat} (a : Block t lo hi n b) :
    Block (advance t) lo hi (advance t).length (weight (advance t)) := by
  refine { unique := List.Pairwise.sublist (keys_sublist t) a.unique, rows := ?_,
           empty := ?_, ordered := a.ordered, bounds := ?_, width := ?_,
           keys := rfl, pairs := rfl }
  · intro v hv
    obtain ⟨w,hw,eq⟩ := List.mem_filterMap.mp hv
    exact (nextRow_sound (a.rows w hw) eq).1
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi'
    obtain ⟨hu,hz⟩ := List.mem_filter.mp hi'
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    obtain ⟨w,hw,eq⟩ := List.mem_filterMap.mp hv
    have h : w.output ∈ residuals t := List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨w,hw,rfl⟩,by simpa only [Row.output, next_rest eq] using hz⟩
    rw [a.empty] at h
    contradiction
  · intro v hv
    obtain ⟨w,hw,eq⟩ := List.mem_filterMap.mp hv
    obtain ⟨_,_,he,_⟩ := (nextRow_sound (a.rows w hw) eq).2
    rw [he]
    exact a.bounds w hw
  · intro v hv
    obtain ⟨w,hw,eq⟩ := List.mem_filterMap.mp hv
    obtain ⟨_,ok,_⟩ := (nextRow_sound (a.rows w hw) eq).2
    exact Nat.lt_of_le_of_lt (chain_le ok) (a.width w hw)

def Row.first (w : Row) : Row :=
  match w.phases with
  | [] => w
  | p :: _ => ⟨w.input,[p],p.after⟩

def firstPhase (t : Table) := t.map Row.first

theorem split_ledger {t : Table} (v : Valid t) {c : Removal} (hc : c ∈ removals t) :
    c ∈ removals (firstPhase t) ∨ c ∈ removals (advance t) := by
  obtain ⟨w,hw,hc⟩ := List.mem_flatMap.mp hc
  cases he : w.phases with
  | nil => simp [Row.cuts,he] at hc
  | cons p ps =>
    simp only [Row.cuts,he,List.flatMap_cons,List.mem_append] at hc
    rcases hc with first | later
    · left
      exact List.mem_flatMap.mpr ⟨w.first,List.mem_map.mpr ⟨w,hw,rfl⟩,
        by simpa [Row.first,he,Row.cuts] using first⟩
    · have ok := v.rows w hw
      simp only [Row.check,he,replay,Bool.and_eq_true] at ok
      have nz : p.after ≠ 0 := by
        intro z
        obtain ⟨_,ne,sub⟩ := chain_shape (replay_chain ok.2.2) c later
        have bad := subset_iff.mpr sub
        simp [subset,z] at bad
        exact ne bad.symm
      right
      exact List.mem_flatMap.mpr ⟨⟨⟨w.input.key,p.after⟩,ps,w.rest⟩,
        List.mem_filterMap.mpr ⟨w,hw,by simp [nextRow,he,nz]⟩,later⟩

variable {G : Type} {R : G → Key → Nat → Prop}

/-- Discharge phase-specific obligations using only the roster seen by that phase. -/
theorem Sound.of_phases {t : Table} (v : Valid t) (a : Sound (firstPhase t) R)
    (d : Sound (advance t) R) : Sound t R := by
  intro l _ c hc eq
  rcases split_ledger v hc with h | h
  · exact a l (List.mem_map.mpr ⟨c,h,eq⟩) c h eq
  · exact d l (List.mem_map.mpr ⟨c,h,eq⟩) c h eq

theorem H37.sound_of_transfer (prior : Sound (firstPhase H37.table) R)
    (floorProof : Obligation Transfer.table R Transfer.floor132)
    (mixedProof : Obligation Transfer.table R Transfer.mixed)
    (pureProof : Obligation Transfer.table R Transfer.pureCase)
    (saturatedProof : Obligation Transfer.table R Transfer.saturated) : Sound H37.table R := by
  apply Sound.of_phases H37.verified.toValid prior
  rw [H37.transfer_eq]
  intro l hl
  rcases Transfer.only_four l hl with rfl | rfl | rfl | rfl
  · exact floorProof
  · exact mixedProof
  · exact pureProof
  · exact saturatedProof

end Erdos151.Order67.Partition
