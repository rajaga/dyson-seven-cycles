import InputRel
namespace Seven.Reduction
open Packet Four Gaussian

abbrev upper (k : Nat) : Packet where
  Obj := (v : Nat) × Cutoff k v
  sign _ := false
  wt x := 2*x.2.val.size
  ch x := x.1
abbrev Wsource (k : Nat) := ProductJ.series.times (((belowZero k).plus (upper k)).times inverseEuler)
abbrev tagged (p : Packet) (v : Int) := {p with ch := fun _ => v}
def retag {p q : Packet} (m : Rel p q) (v : Int) : Rel (tagged p v) (tagged q v) where
  mate := m.mate
  back := m.back
  flip := m.flip
  weight := m.weight
  charge := by intro x; generalize m.mate x=y; cases x <;> cases y <;> rfl

abbrev sums (k : Nat) (v : Nat) := tagged (S k v 0) v
abbrev ranks (k : Nat) (v : Nat) := tagged (U k v 0) v
def packSeries (k : Nat) : Iso (nonneg k) (family (sums k)) where
  f x := ⟨x.1,x.2⟩
  g x := (x.1,x.2)
  gf _ := rfl
  fg _ := rfl
  color _ := rfl
  cost _ := (Int.zero_add _).symm
  deg _ := rfl
def packRanks (k : Nat) : Iso (upper k) (family (ranks k)) where
  f x := x
  g x := x
  gf _ := rfl
  fg _ := rfl
  color _ := rfl
  cost _ := (Int.zero_add _).symm
  deg _ := rfl

noncomputable def positives (k : Nat) : Rel (upper k) (nonneg k) :=
  Iso.transport (packRanks k) (packSeries k)
    (familyRel (p:=ranks k) (q:=sums k) (fun v => retag (swapRel (posRel k v 0)) v))

noncomputable def seriesStep (k : Nat) : Rel (Wsource k) (input k) :=
  Quint.Rows7.Normalize.prepend
    (timesRel (parallelRel (reflRel (belowZero k)) (positives k)) inverseEuler) ProductJ.series

theorem inputSlice (k b : Nat) (hk : k ≤ 2) (w l : Int) : Listed (SlotAt (input k) w l) := by
  have h : Listed (SlotAt (rays k b) w l) := by
    apply (originalSlice k b hk w l).emb (fun x => ⟨.inl (.inl x.val),x.property⟩)
    intro x y e
    have a := congrArg Subtype.val e
    exact Subtype.ext (Sum.inl.inj (Sum.inl.inj a))
  let t := (truncatedFinite k b w l).1
  let e := (splitIso k b).rev
  let f : SlotAt (input k) w l → SlotAt (before k b) w l :=
    fun x => ⟨e.f x.val,(e.cost _).symm.trans x.property.1,(e.deg _).symm.trans x.property.2⟩
  let g : SlotAt (before k b) w l → Sum (SlotAt (rays k b) w l) (SlotAt (trunc k b) w l)
    | ⟨.inl x,h⟩ => .inl ⟨x,h⟩
    | ⟨.inr x,h⟩ => .inr ⟨x,h⟩
  let u : Sum (SlotAt (rays k b) w l) (SlotAt (trunc k b) w l) → (before k b).Obj :=
    Sum.elim (fun x => .inl x.val) (fun y => .inr y.val)
  have ug (x) : u (g x) = x.val := by rcases x with ⟨x|x,h⟩ <;> rfl
  apply (h.sum t).emb (fun x => g (f x))
  intro x y a
  have d := congrArg u a
  rw [ug,ug] at d
  exact Subtype.ext ((e.gf x.val).symm.trans ((congrArg e.g d).trans (e.gf y.val)))
end Seven.Reduction
