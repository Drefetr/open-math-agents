import Restore109
import Fibres109
import Unordered109

/-! Charge exactly the old marks which survive, with one original spoke
per nonisolated row member. The comparison uses unordered counts. -/
namespace Erdos151.Restore109
open Erdos151.Return78
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Components (BothRows)
open Erdos151.RamseyRelative.Triple (allV)
open Erdos151.RamseyRelative.Gap

variable {V I S : Type} {G : Graph V} {R : V → Prop}

private theorem flipMark {x y : V} (m : MarkedIn G R x y) : MarkedIn G R y x := by
  obtain ⟨xy, z, hz, xz, yz⟩ := m
  exact ⟨G.symm xy, z, hz, yz, xz⟩

noncomputable def mu (G : Graph V) (d : Enumeration V) := unordered d (Mark G)

theorem marks_twice (G : Graph V) (d : Enumeration V) : marks G d = 2 * mu G d :=
  twice (P := Mark G) d (fun _ _ => flipMark) (fun x h => G.loopless x h.1)

noncomputable def m₀ (G : Graph V) (d : Enumeration V) (R : V → Prop) :=
  unordered d (fun p => Mark G p ∧ ¬ (R p.1 ∧ R p.2))

namespace Rows
variable (D : Rows G R I) {F : Sites I S}
  {e : Enumeration I} {f : Enumeration S} {h g : Nat}

def oldPair (p : D.Old × D.Old) :=
  MarkedIn G (BothRows D.T (image D.root allV)) p.1.val p.2.val

def backed := blocks (@Subtype.val V D.T) D.root D.oldPair
    (fun z => D.active z.1 z.2)

noncomputable def lost (d : Enumeration V) :=
  unordered d (fun p => Mark G p ∧ ¬ D.backed p)

noncomputable def sigma (d : Enumeration V) (e : Enumeration I) :=
  (prodEnum e (select d D.T)).card (fun z => D.active z.1 z.2)

theorem old_iff (p : Profile F e f h g) (x y : D.Old) :
    MarkedIn (D.J F) allV (.inl x) (.inl y) ↔ D.oldPair (x,y) := by
  constructor
  · rintro ⟨xy, z|s, _, xz, yz⟩
    · exact ⟨xy, z.val, .inl z.property, xz, yz⟩
    · obtain ⟨i, si, ix⟩ := (show D.contact F s x from xz)
      obtain ⟨j, sj, jy⟩ := (show D.contact F s y from yz)
      obtain rfl := Option.some.inj (si.symm.trans sj)
      exact ⟨xy, D.root i, .inr ⟨i, trivial, rfl⟩, G.symm ix, G.symm jy⟩
  · rintro ⟨xy, z, tz|⟨i, _, rfl⟩, xz, yz⟩
    · exact ⟨xy, .inl ⟨z,tz⟩, trivial, xz, yz⟩
    · have pos : 1 ≤ f.card (fun s => F.owner s = some i) := by rw [p.copies]; omega
      obtain ⟨a, _, ha⟩ := index_set pos
      exact ⟨xy, .inr (a 0), trivial, ⟨i, ha 0, G.symm xz⟩, ⟨i, ha 0, G.symm yz⟩⟩

def copied (F : Sites I S) (z : S × D.Old) :=
  ∃ i, F.owner z.1 = some i ∧ D.active i z.2

theorem spoke_count (d : Enumeration V) (p : Profile F e f h g) :
    (prodEnum f (select d D.T)).card
      (fun z => MarkedIn (D.J F) allV (.inr z.1) (.inl z.2)) = (h+1) * D.sigma d e := by
  simp only [D.spoke_iff F]
  exact copy_count p _ D.active

private theorem output_blocks (p : Profile F e f h g) :
    Mark (D.J F) = blocks Sum.inl Sum.inr D.oldPair (D.copied F) := by
  funext z
  apply propext
  constructor
  · rcases z with ⟨x|s, y|t⟩
    · exact fun m => .inl ⟨(x,y), (D.old_iff p x y).mp m, rfl⟩
    · exact fun m => .inr (.inr ⟨(t,x), (D.spoke_iff F t x).mp (flipMark m), rfl⟩)
    · exact fun m => .inr (.inl ⟨(s,y), (D.spoke_iff F s y).mp m, rfl⟩)
    · exact fun m => False.elim (D.site_bare F s t m)
  · rintro (⟨⟨x,y⟩, m, rfl⟩|⟨⟨s,x⟩, m, rfl⟩|⟨⟨s,x⟩, m, rfl⟩)
    · exact (D.old_iff p x y).mpr m
    · exact (D.spoke_iff F s x).mpr m
    · exact flipMark ((D.spoke_iff F s x).mpr m)

private theorem backed_ok (p : V × V) (b : D.backed p) :
    Mark G p ∧ R p.1 ∧ R p.2 := by
  have ambient {x y} (m : MarkedIn G R x y) : MarkedIn G allV x y := by
    obtain ⟨xy, z, _, xz, yz⟩ := m
    exact ⟨xy, z, trivial, xz, yz⟩
  rcases b with ⟨⟨x,y⟩, ⟨xy,z,_,xz,yz⟩, rfl⟩|⟨⟨i,x⟩, a, rfl⟩|⟨⟨i,x⟩, a, rfl⟩
  · exact ⟨⟨xy, z, trivial, xz, yz⟩, D.keep _ x.property, D.keep _ y.property⟩
  · exact ⟨ambient (D.active_mark i x a), D.root_mem i, D.keep _ x.property⟩
  · exact ⟨ambient (flipMark (D.active_mark i x a)), D.keep _ x.property, D.root_mem i⟩

private theorem backed_flip (p : V × V) (b : D.backed p) : D.backed p.swap := by
  rcases b with ⟨⟨x,y⟩, m, rfl⟩|⟨⟨i,x⟩, a, rfl⟩|⟨⟨i,x⟩, a, rfl⟩
  · exact .inl ⟨(y,x), flipMark m, rfl⟩
  · exact .inr (.inr ⟨(i,x), a, rfl⟩)
  · exact .inr (.inl ⟨(i,x), a, rfl⟩)

theorem exterior_le (d : Enumeration V) : m₀ G d R ≤ D.lost d := by
  apply Enumeration.mono
  rintro p ⟨⟨m, ext⟩, idx⟩
  exact ⟨⟨m, fun b => ext (D.backed_ok p b).2⟩, idx⟩

private theorem original_split (d : Enumeration V) :
    marks G d = (prodEnum d d).card D.backed + 2 * D.lost d := by
  let L := fun z => Mark G z ∧ ¬ D.backed z
  have eq : Mark G = BothRows D.backed L := by
    funext z
    apply propext
    constructor
    · intro m
      by_cases b : D.backed z
      · exact .inl b
      · exact .inr ⟨m, b⟩
    · rintro (b|l)
      · exact (D.backed_ok z b).1
      · exact l.1
  have sym : ∀ x y, L (x,y) → L (y,x) :=
    fun x y l => ⟨flipMark l.1, fun b => l.2 (D.backed_flip (y,x) b)⟩
  have irr : ∀ x, ¬ L (x,x) := fun x l => G.loopless x l.1.1
  unfold marks
  rw [eq, card_union _ (A := D.backed) (B := L) (fun _ b l => l.2 b),
    twice (P := L) d sym irr]
  rfl

/-- Exact net change, independent of the wiring between the sites. -/
theorem mark_identity (d : Enumeration V) (p : Profile F e f h g) :
    mu (D.J F) (D.enum d f) + D.lost d = mu G d + h * D.sigma d e := by
  let w := select d D.T
  have orig := D.original_split d
  unfold backed at orig
  rw [block_count d e w (old := @Subtype.val V D.T) (fun _ _ => Subtype.ext) D.inj
    (fun i x eq => D.out i (eq.symm ▸ x.property)), marks_twice] at orig
  have out := marks_twice (D.J F) (D.enum d f)
  unfold marks at out
  rw [D.output_blocks p, block_count _ f w (fun _ _ => Sum.inl.inj)
    (fun _ _ => Sum.inr.inj) (fun _ _ eq => by cases eq)] at out
  unfold copied at out
  rw [copy_count p w D.active, Nat.add_mul, Nat.one_mul] at out
  unfold sigma
  dsimp only [w] at orig out
  omega

theorem mark_bound (d : Enumeration V) (p : Profile F e f h g) :
    mu (D.J F) (D.enum d f) + m₀ G d R ≤ mu G d + h * D.sigma d e :=
  Nat.le_trans (Nat.add_le_add_left (D.exterior_le d) _) (Nat.le_of_eq (D.mark_identity d p))

#check marks_twice
#print axioms marks_twice
#check old_iff
#print axioms old_iff
#check spoke_count
#print axioms spoke_count
#check exterior_le
#print axioms exterior_le
#check mark_identity
#print axioms mark_identity
#check mark_bound
#print axioms mark_bound
end Rows
end Erdos151.Restore109
