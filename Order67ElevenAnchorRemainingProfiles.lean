import Order67ElevenAnchorProfileData

/-! Catalogue projection for the unresolved eleven-anchor residue shapes. -/
namespace Erdos151.Order67

/-- The score bound and remaining shapes after the verified exclusions. -/
def elevenAnchorRemainingRow (r : List Nat) : Bool :=
  match r with
  | s :: z :: e :: _ => decide (72 ≤ s ∧ ((z = 5 ∧ e = 5) ∨ (z = 6 ∧ e = 9)))
  | _ => false

/-- Distinct triples obtained by projecting away the four private-size counts. -/
def elevenAnchorProjectedTriples : List (Nat × Nat × Nat) := [
  (71,6,7), (72,5,4), (72,5,5), (72,6,7), (72,6,8), (73,4,2),
        (73,4,3), (73,5,4), (73,5,5), (73,5,6), (73,5,7), (73,6,6),
        (73,6,7), (73,6,8), (73,6,9), (73,6,10)]

private def projects (r : List Nat) : Bool :=
  match r with
  | s :: z :: e :: _ => elevenAnchorProjectedTriples.contains (s,z,e)
  | _ => false

private theorem all_project : elevenAnchorProfiles73.all projects = true := by decide +kernel

theorem eleven_anchor_catalogue_projects {s z e c0 c1 c2 c3 : Nat}
    (h : [s,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73) :
    (s,z,e) ∈ elevenAnchorProjectedTriples := by
  have hr := List.all_eq_true.mp all_project _ h
  simpa only [projects, List.contains_iff_mem] using hr

private def accounted (r : List Nat) : Bool :=
  match r with
  | _ :: z :: e :: _ =>
    decide (z = 4 ∨ (z = 5 ∧ (e = 4 ∨ e = 6 ∨ e = 7)) ∨
      (z = 6 ∧ (e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 10))) || elevenAnchorRemainingRow r
  | _ => false

private theorem catalogue_checked : elevenAnchorProfiles73.all accounted = true := by
  decide +kernel

theorem eleven_anchor_catalogue_residue_split {s z e c0 c1 c2 c3 : Nat}
    (h : [s,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73) :
    (z = 4 ∨ (z = 5 ∧ (e = 4 ∨ e = 6 ∨ e = 7)) ∨
      (z = 6 ∧ (e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 10))) ∨
      (72 ≤ s ∧ ((z = 5 ∧ e = 5) ∨ (z = 6 ∧ e = 9))) := by
  have hrow := List.all_eq_true.mp catalogue_checked _ h
  simpa only [accounted, elevenAnchorRemainingRow, Bool.or_eq_true, decide_eq_true_eq] using hrow

/-- Project an actual catalogue row once the eight graph exclusions have been supplied. -/
theorem eleven_anchor_profile_after_exclusions {s z e c0 c1 c2 c3 : Nat}
    (h : [s,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73)
    (four : z ≠ 4)
    (fiveFour : z = 5 → e ≠ 4) (fiveSix : z = 5 → e ≠ 6) (fiveSeven : z = 5 → e ≠ 7)
    (sixSix : z = 6 → e ≠ 6) (sixSeven : z = 6 → e ≠ 7)
    (sixEight : z = 6 → e ≠ 8) (sixTen : z = 6 → e ≠ 10) :
    72 ≤ s ∧ ((z = 5 ∧ e = 5) ∨ (z = 6 ∧ e = 9)) := by
  rcases eleven_anchor_catalogue_residue_split h with closed | live
  · exfalso
    rcases closed with h4 | ⟨h5, he⟩ | ⟨h6, he⟩
    · exact four h4
    · rcases he with h4 | h6 | h7
      · exact fiveFour h5 h4
      · exact fiveSix h5 h6
      · exact fiveSeven h5 h7
    · rcases he with h6e | h7 | h8 | h10
      · exact sixSix h6 h6e
      · exact sixSeven h6 h7
      · exact sixEight h6 h8
      · exact sixTen h6 h10
  · exact live

/-- The surviving rows divide by score into one row at 72 and nine at 73. -/
theorem eleven_anchor_remaining_row_counts :
    let live := elevenAnchorProfiles73.filter elevenAnchorRemainingRow
    live.length = 10 ∧
      (live.filter (fun r => r.head? == some 72)).length = 1 ∧
      (live.filter (fun r => r.head? == some 73)).length = 9 := by
  decide +kernel

private def below72 (r : List Nat) : Bool :=
  match r with
  | s :: z :: e :: _ => decide (s < 72 → z = 6 ∧ e = 7)
  | _ => false

private theorem all_below72 : elevenAnchorProfiles73.all below72 = true := by decide +kernel

theorem eleven_anchor_below_72_shape {s z e c0 c1 c2 c3 : Nat}
    (h : [s,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73) (hs : s < 72) :
    z = 6 ∧ e = 7 := by
  have hr := List.all_eq_true.mp all_below72 _ h
  simp only [below72, decide_eq_true_eq] at hr
  exact hr hs

private def below73 (r : List Nat) : Bool :=
  match r with
  | [s, z, e, c0, c1, c2, c3] =>
    decide (s < 73 → (z = 6 ∧ (e = 7 ∨ e = 8)) ∨
      (z = 5 ∧ ((c0 = 0 ∧ c1 = 0 ∧ c2 = 3) ∨ (c3 = 9 ∧ c2 = 1))))
  | _ => false

private theorem all_below73 : elevenAnchorProfiles73.all below73 = true := by decide +kernel

theorem eleven_anchor_below_73_shapes {s z e c0 c1 c2 c3 : Nat}
    (h : [s,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73) (hs : s < 73) :
    (z = 6 ∧ (e = 7 ∨ e = 8)) ∨
      (z = 5 ∧ ((c0 = 0 ∧ c1 = 0 ∧ c2 = 3) ∨ (c3 = 9 ∧ c2 = 1))) := by
  have hr := List.all_eq_true.mp all_below73 _ h
  simp only [below73, decide_eq_true_eq] at hr
  exact hr hs

private def nineEdgeDisjointProfile (r : List Nat) : Bool :=
  match r with
  | [s, z, e, c0, c1, c2, c3] =>
    decide (z = 6 → e = 9 → 12 ≤ 4 * (c0 + c1) + c2 →
      s = 73 ∧ c0 = 0 ∧ c1 = 3 ∧ c2 = 0 ∧ c3 = 8)
  | _ => false

private theorem all_nine_disjoint : elevenAnchorProfiles73.all nineEdgeDisjointProfile = true := by
  decide +kernel

/-- The support inequality of two disjoint forced triangles singles out one private profile. -/
theorem eleven_nine_edge_disjoint_profile {s c0 c1 c2 c3 : Nat}
    (h : [s,6,9,c0,c1,c2,c3] ∈ elevenAnchorProfiles73)
    (hSupport : 12 ≤ 4 * (c0 + c1) + c2) :
    s = 73 ∧ c0 = 0 ∧ c1 = 3 ∧ c2 = 0 ∧ c3 = 8 := by
  have hr := List.all_eq_true.mp all_nine_disjoint _ h
  simp only [nineEdgeDisjointProfile, decide_eq_true_eq, forall_const] at hr
  exact hr hSupport

/-- The two physical link counts remove three further catalogue rows. -/
theorem eleven_remaining_rows_after_link_counts :
    (elevenAnchorProfiles73.filter fun r =>
      match r with
      | [_,z,_,c0,c1,c2,c3] => elevenAnchorRemainingRow r &&
        decide (¬ (c3 = 9 ∧ 0 < c2) ∧ ¬ (c0 = 0 ∧ c1 = 0 ∧ c2 < z))
      | _ => false) =
    [[73,5,5,0,1,2,8], [73,5,5,0,2,0,9],
     [73,6,9,0,0,6,5], [73,6,9,0,1,4,6], [73,6,9,0,2,2,7],
     [73,6,9,0,3,0,8], [73,6,9,1,1,1,8]] := by decide +kernel

/-- A residue covered by repeated two-links excludes the only three-profile row with four size-two anchors. -/
theorem eleven_three_rows_to_two {s z e c0 c1 c2 c3 : Nat}
    (rows : [s,z,e,c0,c1,c2,c3] ∈
      [[73,5,5,0,0,4,7], [73,5,5,0,1,2,8], [73,5,5,0,2,0,9]])
    (linkBound : c0 = 0 → c1 = 0 → z ≤ c2) :
    [s,z,e,c0,c1,c2,c3] ∈ [[73,5,5,0,1,2,8], [73,5,5,0,2,0,9]] := by
  rcases List.mem_cons.mp rows with excluded | live
  · simp only [List.cons.injEq] at excluded
    have h := linkBound excluded.2.2.2.1 excluded.2.2.2.2.1
    omega
  · exact live

end Erdos151.Order67
