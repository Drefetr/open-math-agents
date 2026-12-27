import SpectrumFixed

/-! Addition of assignments. Row indices in a tag refer to the filtered
    list of surviving hosts. Shift exactly the right summand's indices. -/
namespace Erdos151.Cap21.Limit.Spectrum
open Erdos151.Adaptive.Trial
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Erdos151.PriceCheck.Paired.Live (Label)
open LiveCell

abbrev Rows := List (ℕ × CutRow)

def shift (k : ℕ) (t : Tag) : Tag := {t with index := k+t.index}

def join (L : Profile) (U V : Entries) : Entries :=
  U ++ V.map (fun u => (shift (stayRows L).length u.1,u.2))

theorem stay_append (L R : Profile) : stayRows (L++R) = stayRows L ++ stayRows R := by
  simp [stayRows]

theorem tags_join (L : Profile) (U V : Entries) :
    tags (join L U V) = tags U ++ (tags V).map (shift (stayRows L).length) := by
  simp [tags,join,Function.comp_def]

variable {A B : Rows} {ts us : List Tag}

theorem index_lt (ok : attached A ts) {t : Tag} (mem : t ∈ ts) : t.index < A.length := by
  have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 t mem
  by_contra! h
  rw [List.getElem?_eq_none h] at check
  contradiction

theorem shifted (A B : Rows) (i : ℕ) :
    (A++B)[A.length+i]? = B[i]? := by
  rw [List.getElem?_append_right (by omega)]
  simp

theorem attached_append (a : attached A ts) (b : attached B us) :
    attached (A++B) (ts ++ us.map (shift A.length)) := by
  have valid := fun t ht => index_lt a (t:=t) ht
  simp only [attached,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    List.length_append] at a b ⊢
  constructor
  · intro i hi
    rw [List.filter_append,List.map_append,List.sum_append]
    by_cases h : i < A.length
    · have zero : ((us.map (shift A.length)).filter fun t => t.index == i) = [] := by
        apply List.filter_eq_nil_iff.mpr
        rintro t ht
        obtain ⟨s,_,rfl⟩ := List.mem_map.mp ht
        simp [shift]
        omega
      rw [zero,List.map_nil,List.sum_nil,add_zero,List.getElem?_append_left h]
      exact a.1 i h
    · have zero : (ts.filter fun t => t.index == i) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro t ht
        simp
        have := valid t ht
        omega
      have filt : ((us.map (shift A.length)).filter fun t => t.index == i) =
          (us.filter (fun t => t.index == i-A.length)).map (shift A.length) := by
        rw [List.filter_map]
        congr 2
        funext t
        apply Bool.eq_iff_iff.mpr
        simp [shift]
        omega
      rw [zero,List.map_nil,List.sum_nil,zero_add,filt,List.map_map,
        List.getElem?_append_right (by omega)]
      exact b.1 (i-A.length) (by omega)
  · intro t ht
    rcases List.mem_append.mp ht with mem|mem
    · rw [List.getElem?_append_left (valid t mem)]
      exact a.2 t mem
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
      simp only [shift,shifted]
      exact b.2 s hs

theorem tag_totals (a : attached A ts) (B : Rows) (us : List Tag) (f : CutRow → ℤ → ℤ) :
    tagTotals (A++B) (ts ++ us.map (shift A.length)) f =
      tagTotals A ts f + tagTotals B us f := by
  simp only [tagTotals,List.map_append,List.sum_append,List.map_map]
  congr 2
  · apply List.map_congr_left
    intro t ht
    simp only [tagCost,List.getElem?_append_left (index_lt a ht)]
  · apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply,tagCost,shift,shifted]

variable {L R : Profile} {U V : Entries}

theorem tally_join (a : attached (stayRows L) (tags U)) (R : Profile) (V : Entries)
    (f : CutRow → ℤ → Label → ℤ) :
    tally (L++R) (join L U V) f = tally L U f + tally R V f := by
  simp only [tally,join,List.map_append,List.sum_append,List.map_map,stay_append]
  congr 2
  · apply List.map_congr_left
    intro u hu
    have h : u.1 ∈ tags U := List.mem_map.mpr ⟨u,hu,rfl⟩
    simp only [List.getElem?_append_left (index_lt a h)]
  · apply List.map_congr_left
    intro u _
    simp only [Function.comp_apply,shift,shifted]

theorem local_join (a : attached (stayRows L) (tags U))
    (left : U.all (localOK L)) (right : V.all (localOK R)) :
    (join L U V).all (localOK (L++R)) := by
  apply List.all_eq_true.mpr
  intro u hu
  rcases List.mem_append.mp hu with h|h
  · have mem : u.1 ∈ tags U := List.mem_map.mpr ⟨u,h,rfl⟩
    simp only [localOK,stay_append,List.getElem?_append_left (index_lt a mem)]
    exact List.all_eq_true.mp left u h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    simp only [localOK,shift,stay_append,shifted]
    exact List.all_eq_true.mp right v hv

#print axioms attached_append
#print axioms tag_totals
#print axioms tally_join
#print axioms local_join
end Erdos151.Cap21.Limit.Spectrum
