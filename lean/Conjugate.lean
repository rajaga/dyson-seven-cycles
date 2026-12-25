import Adjacent
namespace Seven.Diagram

variable {N : Nat} {i : Fin 7}

-- The isolated S3 is side zero at labels j congruent to three.
def isolated (a : Adjacent N i) : Prop := a.side.val = 0 ∧ a.j%7 = 3
instance (a : Adjacent N i) : Decidable (isolated a) := by unfold isolated; infer_instance

def conjugate (a : Adjacent N i) (h : isolated a) : Adjacent N i where
  p := a.p.star
  j := -1-a.j
  side := 0
  choose := by
    have e := a.choose
    unfold isolated at h
    unfold selected at *
    omega
  ok := by
    have e := a.ok
    unfold member at e
    unfold isolated at h
    refine Or.inl ⟨rfl,?_⟩
    rw [negate,← reflectGamma]
    rcases e with u|u|u
    · exact u.2
    · omega
    · omega

theorem stays (a : Adjacent N i) (h : isolated a) : isolated (conjugate a h) := by
  unfold isolated at *
  change (0:Nat) = 0 ∧ (-1-a.j)%7 = 3
  omega

theorem reverseStar (a : Adjacent N i) (h : isolated a) :
    conjugate (conjugate a h) (stays a h) = a := by
  rcases a with ⟨p,j,q,c,t⟩
  have e : q = 0 := Fin.ext h.1
  subst q
  simp [conjugate,show -1-(-1-j) = j by omega,twice]

theorem starColor (a : Adjacent N i) (h : isolated a) :
    polarity (conjugate a h) = !(polarity a) := by
  have e := h.2
  have f : (-1-a.j)%7 = 3 := (stays _ h).2
  have u : a.side = 0 := Fin.ext h.1
  have d : decide (-1-a.j < 0) = !(decide (a.j < 0)) := by
    apply Bool.eq_iff_iff.mpr; simp; omega
  simp [polarity,conjugate,primaryBit,u,e,f]
  exact d

abbrev Rest (N : Nat) (i : Fin 7) := {a : Adjacent N i // ¬isolated a}

def complete (m : Match (Rest N i) (fun a => polarity a.val)) :
    Match (Adjacent N i) polarity where
  mate a := if h : isolated a then conjugate a h else (m.mate ⟨a,h⟩).val
  back a := by
    by_cases h : isolated a
    · rw [dite_eq_left h,dite_eq_left (stays a h),reverseStar]
    · rw [dite_eq_right h,dite_eq_right (m.mate ⟨a,h⟩).property]
      exact congrArg Subtype.val (m.back ⟨a,h⟩)
  flip a := by
    by_cases h : isolated a
    · rw [dite_eq_left h,starColor]
    · rw [dite_eq_right h]
      exact m.flip ⟨a,h⟩

abbrev Remaining (N : Nat) := ∀ i : Fin 7, 1 ≤ i.val → i.val ≤ 3 →
  Match (Rest N i) (fun a => polarity a.val)

def inner (m : Remaining N) : Interior N :=
  fun i h k => transport (complete (m i h k))

noncomputable def action (m : Remaining N) := orbit (joinCuts (inner m))

theorem seven (m : Remaining N) (p : Diagram N) :
    (action m p 1).residue.val = (p.residue.val+1)%7 ∧
    ∀ k, action m p k = p ↔ 7 ∣ k :=
  cyclesFromInterior _ _
end Seven.Diagram
#print axioms Seven.Diagram.seven
