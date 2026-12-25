import Diagram
namespace Seven.Diagram
variable {N : Nat} {i : Fin 7}

abbrev Outside (N : Nat) (i : Fin 7) :=
  Sum (Fiber (@residue N) 0) (Fiber (@residue N) i)

-- A primary occurrence at j is Gamma j for j<0, minus Gamma (j-1)
-- for j>0, or D for j=0. The secondary occurrence omits exact rank j.
def near (z j : Int) : Prop := (0 ≤ j ∧ j ≤ z) ∨ (z ≤ j ∧ j ≤ 0)
def selected (i : Fin 7) (j : Int) := (j%7).toNat = 0 ∨ (j%7).toNat = i.val

structure Slot (N : Nat) (i : Fin 7) where
  p : Diagram N
  j : Int
  primary : Bool
  chosen : selected i j
  valid : near p.rank j
  forced : p.rank = j → primary = true

def shade (a : Slot N i) : Bool :=
  if (a.j%7).toNat = 0 then a.primary else !a.primary

def enter (x : Outside N i) : Slot N i :=
  match x with
  | .inl a => ⟨a.val,a.val.rank,true,Or.inl (congrArg Fin.val a.property),
      by unfold near; omega,fun _ => rfl⟩
  | .inr a => ⟨a.val,a.val.rank,true,Or.inr (congrArg Fin.val a.property),
      by unfold near; omega,fun _ => rfl⟩

def partner (a : Slot N i) : Sum (Outside N i) (Slot N i) :=
  if h : a.p.rank = a.j then
    if e : a.p.residue = 0 then .inl (.inl ⟨a.p,e⟩)
    else .inl (.inr ⟨a.p,by
      have u := a.chosen
      unfold selected at u
      rw [← h] at u
      apply Fin.ext
      exact u.resolve_left (fun q => e (Fin.ext q))⟩)
  else .inr {a with primary := !a.primary, forced := fun q => False.elim (h q)}

def cross : Sum (Outside N i) (Slot N i) → Sum (Outside N i) (Slot N i) :=
  Sum.elim (fun x => .inr (enter x)) partner

theorem outBack (hi : i.val ≠ 0) (x : Outside N i) :
    partner (enter x) = .inl x := by
  rcases x with ⟨p,h⟩|⟨p,h⟩
  · simp [enter,partner,h]
  · have ne : p.residue ≠ 0 := by rw [h]; omega
    simp [enter,partner,ne]

theorem slotBack (a : Slot N i) : cross (partner a) = .inr a := by
  rcases a with ⟨p,j,b,c,v,h⟩
  by_cases e : p.rank = j
  · subst j
    specialize h rfl
    subst b
    by_cases z : p.residue = 0 <;> simp [cross,partner,enter,z]
  · simp [cross,partner,e]

theorem enterColor (hi : i.val ≠ 0) (x : Outside N i) :
    shade (enter x) = boundarySign x := by
  rcases x with ⟨p,h⟩|⟨p,h⟩
  · have e : (p.rank%7).toNat = 0 := congrArg Fin.val h
    simp [shade,enter,boundarySign,e]
  · have e : (p.rank%7).toNat = i.val := congrArg Fin.val h
    simp [shade,enter,boundarySign,e,hi]

def tint : Sum (Outside N i) (Slot N i) → Bool :=
  Sum.elim boundarySign (fun a => !(shade a))

theorem slotFlip (hi : i.val ≠ 0) (a : Slot N i) :
    tint (partner a) = shade a := by
  by_cases e : a.p.rank = a.j
  · have h := slotBack a
    unfold partner at h ⊢
    rw [dite_eq_left e] at h ⊢
    split <;> rename_i z
    · rw [dite_eq_left z] at h
      exact (enterColor hi _).symm.trans (congrArg shade (Sum.inr.inj h))
    · rw [dite_eq_right z] at h
      exact (enterColor hi _).symm.trans (congrArg shade (Sum.inr.inj h))
  · simp [partner,e,tint,shade]
    split <;> simp

def adjacency (N : Nat) (i : Fin 7) (hi : i.val ≠ 0) :
    Match (Sum (Outside N i) (Slot N i)) (@tint N i) where
  mate := cross
  back x := by
    cases x with
    | inl p => exact outBack hi p
    | inr a => exact slotBack a
  flip x := by
    cases x with
    | inl p => exact congrArg Bool.not (enterColor hi p)
    | inr a =>
      change tint (partner a) = !(!(shade a))
      rw [slotFlip hi,Bool.not_not]
end Seven.Diagram
#print axioms Seven.Diagram.adjacency
