import order67_lean.r13survival.Forcing
import order67_lean.r13survival.Packing
import order67_lean.r13survival.Match

/-! Construct one price system from the actual oriented edges. All
quantities in a row refer to the same individual witness. -/

namespace Erdos151.Order67.R13
open Reduction Exterior41
open scoped Classical

noncomputable def members (S : Set67) := (List.finRange 67).filter fun y => decide (S y)

theorem mem_members (S : Set67) (y : V) : y ∈ members S ↔ S y := by
  simp [members,List.mem_finRange]

theorem members_nodup (S : Set67) : (members S).Nodup :=
  (List.nodup_finRange 67).sublist List.filter_sublist

theorem members_sum (S : Set67) (f : V → Int) :
    ((members S).map f).sum = total (fun y => keep (S y) (f y)) := by
  unfold members Exterior41.total
  induction List.finRange 67 with
  | nil => rfl
  | cons x xs ih => by_cases h : S x <;> simp [h,keep] at ih ⊢ <;> omega

noncomputable def word (Q : Host) (x y : V) :=
  (members (shared Q x y)).map fun z => degree Q z - 8

noncomputable def edgeToken (Q : Host) (x y : V) :=
  pack (degree Q y - 8) (encode (word Q x y)) (give Q x y) (ask Q x y)

noncomputable def row (Q : Host) (x : V) : Row :=
  (degree Q x, ((members (Q.adj x)).map (edgeToken Q x)).mergeSort)

theorem word_comm (Q : Host) (x y : V) : word Q x y = word Q y x := by
  unfold word
  rw [shared_comm Q x y]

theorem word_length (Q : Host) (x y : V) : (word Q x y).length = count (shared Q x y) :=
  List.length_map _

variable {Q : Host} {x y : V} {r : Rate}

theorem word_bound (caps : AllCaps Q) : ∀ w ∈ word Q x y, w ≤ 4 := by
  intro w hw
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
  have := (caps z ⟨x,Q.symm (((mem_members _ _).mp hz).1)⟩).range
  omega

structure Decodes (Q : Host) (x y : V) : Prop where
  opp : other (edgeToken Q x y) = degree Q y - 8
  key : code (edgeToken Q x y) = encode (word Q x y)
  cap : supply (edgeToken Q x y) = give Q x y
  need : demand (edgeToken Q x y) = ask Q x y
  size : common (edgeToken Q x y) = count (shared Q x y)
  digit : ∀ i, i ≤ 4 → code (edgeToken Q x y) / 16^i % 16 = (word Q x y).count i
  fits : edgeToken Q x y < 2147483648

theorem decode_edge (k : K4Free Q) (m : Minimal Q) (caps : AllCaps Q) (starts : Starts Q)
    (e : Q.adj x y) : Decodes Q x y := by
  have sz : (word Q x y).length ≤ 8 := by rw [word_length]; exact shared_bound k m caps e
  have a := give_le k m caps e
  have b := ask_le k m caps starts e
  have h := encode_lt sz (word_bound caps)
  have hi := (caps y ⟨x,Q.symm e⟩).range
  refine ⟨other_pack h a b,code_pack h a b,supply_pack a b,demand_pack b,
    (common_pack sz (word_bound caps) a b).trans (word_length Q x y),?_,
    pack_lt (by omega) h a b⟩
  intro i bound
  rw [edgeToken,code_pack h a b]
  exact encode_digit sz (word_bound caps) bound

theorem compatible_edge (k : K4Free Q) (m : Minimal Q) (caps : AllCaps Q) (starts : Starts Q)
    (e : Q.adj x y) : Compatible (degree Q x) (edgeToken Q x y) (degree Q y) (edgeToken Q y x) := by
  have a := decode_edge k m caps starts e
  have b := decode_edge k m caps starts (Q.symm e)
  refine ⟨a.opp,b.opp,?_,?_,?_⟩
  · rw [a.key,b.key,word_comm Q x y]
  · rw [a.need,b.cap]; exact reverse_offer k starts x y
  · rw [b.need,a.cap]; exact reverse_offer k starts y x

theorem row_member {t : Nat} :
    t ∈ (row Q x).2 ↔ ∃ y, Q.adj x y ∧ edgeToken Q x y = t := by
  simp only [row,List.mem_mergeSort,List.mem_map,mem_members]

theorem row_length (Q : Host) (x : V) : (row Q x).2.length = degree Q x := by
  simp only [row,List.length_mergeSort,List.length_map]
  rfl

theorem row_partners (k : K4Free Q) (m : Minimal Q) (caps : AllCaps Q) (starts : Starts Q) :
    Partners Q (row Q) := by
  intro x _ t ht
  obtain ⟨y,e,rfl⟩ := row_member.mp ht
  exact ⟨y,⟨x,Q.symm e⟩,_,row_member.mpr ⟨x,Q.symm e,rfl⟩,
    compatible_edge k m caps starts e⟩

theorem sumInt_sum (l : List Int) : sumInt l = l.sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [sumInt,ih,List.sum_cons]

theorem sumInt_perm {l l' : List Int} (p : l.Perm l') : sumInt l = sumInt l' := by
  induction p with
  | nil => rfl
  | cons _ _ h => rw [sumInt,sumInt,h]
  | swap x y l => exact Int.add_left_comm _ _ _
  | trans _ _ h g => exact h.trans g

theorem pay_mono (rates : PositiveRates r) (a b k : Nat) {i j : Nat} (le : i ≤ j) :
    pay r a b k i ≤ pay r a b k j := by
  let f (n : Nat) := r a b k (n+1)
  suffices ∀ u v : Nat, u ≤ v → v ≤ 9 →
      ((List.range u).map f).sum ≤ ((List.range v).map f).sum by
    rw [pay,pay,sumInt_sum,sumInt_sum]
    exact this _ _ (by omega) (by omega)
  intro u v huv
  induction huv with
  | refl => exact fun _ => Int.le_refl _
  | @step n _ ih =>
    intro hi
    rw [List.range_succ,List.map_append,List.sum_append]
    have nonneg : 0 ≤ f n := rates _ _ _ _ (by omega) hi
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
    exact Int.le_trans (ih (by omega)) (Int.le_add_of_nonneg_right nonneg)

noncomputable def offers (Q : Host) (r : Rate) : Offers where
  supply := give Q
  demand := ask Q
  pay x y := pay r (degree Q x - 8) (degree Q y - 8) (encode (word Q x y))
  skew x y := skew r (degree Q x - 8) (degree Q y - 8) (encode (word Q x y))

theorem reciprocal (k : K4Free Q) (starts : Starts Q) (rates : PositiveRates r) :
    Reciprocal Q (offers Q r) := by
  intro x y _
  refine ⟨reverse_offer k starts x y,?_,fun _ _ le => pay_mono rates _ _ _ le⟩
  simp only [offers,word_comm Q x y,skew]
  split <;> split <;> omega

theorem price_charge (e : Decodes Q x y) (r : Rate) :
    charge r (degree Q x) (edgeToken Q x y) = price (offers Q r) x y := by
  simp only [charge,e.opp,e.key,e.cap,e.need,price,offers,word_comm Q y x]

theorem link_sum (Q : Host) (x : V) :
    linkPairs Q x = neighbours Q (fun y => (count (shared Q x y) : Int)) x := by
  rw [linkPairs,← sum_degree]
  apply total_congr
  intro y
  by_cases e : Q.adj x y
  · have eq : (cut Q (Q.adj x)).adj y = shared Q x y :=
      funext fun _ => propext ⟨fun h => ⟨h.2.2,h.1⟩,fun h => ⟨h.2,e,h.1⟩⟩
    rw [degree,eq,keep,if_pos e]
  · have z : degree (cut Q (Q.adj x)) y = 0 := count_empty fun _ a => e a.2.1
    simp [z,keep,e]

theorem cast_sum (l : List Nat) : (l.sum : Int) = (l.map Int.ofNat).sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem row_links (k : K4Free Q) (m : Minimal Q) (caps : AllCaps Q) (starts : Starts Q)
    (x : V) : linkPairs Q x = links (row Q x).2 := by
  rw [link_sum,neighbours,← members_sum,links]
  simp only [row,((List.mergeSort_perm _ _).map common).sum_nat,cast_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  exact congrArg Int.ofNat (decode_edge k m caps starts ((mem_members _ y).mp hy)).size.symm

theorem row_net (k : K4Free Q) (m : Minimal Q) (caps : AllCaps Q) (starts : Starts Q)
    (r : Rate) (x : V) : adjustment Q (offers Q r) x = net r (degree Q x) (row Q x).2 := by
  rw [adjustment,neighbours,← members_sum,net]
  simp only [row,sumInt_perm ((List.mergeSort_perm _ _).map (charge r (degree Q x))),
    sumInt_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  exact (price_charge (decode_edge k m caps starts ((mem_members _ y).mp hy)) r).symm

theorem covers_of_raw {raw rows : List Row}
    (k : K4Free Q) (m : Minimal Q) (caps : AllCaps Q) (starts : Starts Q)
    (rates : PositiveRates r) (steps : Prunes raw rows)
    (initialRows : ∀ x, support Q x → row Q x ∈ raw) : Covers (book rows r) Q := by
  have finalRows := steps.survive (row_partners k m caps starts) initialRows
  exact ⟨offers Q r,reciprocal k starts rates,fun x hx =>
    ⟨_,finalRows x hx,row_links k m caps starts x,row_net k m caps starts r x⟩⟩

end Erdos151.Order67.R13
