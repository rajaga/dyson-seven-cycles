import SourceFiber
import ThreeMarks
namespace Seven.Reduction
open Packet Four Gaussian
theorem sourceSlice (k : Nat) (w l : Int) : Listed (SlotAt (Wsource k) w l) := by
  have h : Proper (fiber (Wsource k) l).wt :=
    (sourceIso k l).finite ((finiteW k l 0).add reciprocalProper)
  apply (h.slice w).emb (fun x => ⟨⟨x.val,x.property.2⟩,x.property.1⟩)
  intro x y e
  exact Subtype.ext (congrArg (fun t => t.val.val) e)

noncomputable def toOriginal (k b : Nat) (hk : k ≤ 2) :
    Rel (Wsource k) (original k b) :=
  assemble (fun w l => Match.chain (endpoints (seriesStep k) w l) (endpoints (inputRel k b) w l)
    (sourceSlice k w l) (inputSlice k b hk w l) (originalSlice k b hk w l))

def fixL {p q : Packet} (m : Rel p q) (l : Int) : Rel (fiber p l) (fiber q l) := by
  let d := p.plus q.neg
  let a := (fiber p l).plus (fiber q l).neg
  let f : a.Obj → (fiber d l).Obj
    | .inl x => ⟨.inl x.val,x.property⟩
    | .inr x => ⟨.inr x.val,x.property⟩
  let g : (fiber d l).Obj → a.Obj
    | ⟨.inl x,h⟩ => .inl ⟨x,h⟩
    | ⟨.inr x,h⟩ => .inr ⟨x,h⟩
  let c : Cancel (fiber d l) := {
    mate x := ⟨m.mate x.val,(m.charge _).trans x.property⟩
    back x := Subtype.ext (m.back x.val)
    flip x := m.flip x.val
    weight x := m.weight x.val
    charge _ := rfl }
  apply pullCancel (p:=a) c f g
  · intro x; cases x <;> rfl
  · rintro ⟨x|x,h⟩ <;> rfl
  all_goals intro x; cases x <;> rfl

noncomputable def fixedReduction (k b : Nat) (hk : k ≤ 2) (l : Int) :
    Rel (point k l) (fiber (original k b) l) :=
  Iso.transport (sourceIso k l).rev (Iso.idIso _) (fixL (toOriginal k b hk) l)

theorem fiberFinite (k b : Nat) (hk : k ≤ 2) (l : Int) :
    Proper (fiber (original k b) l).wt := by
  apply smaller (reducedProper k b hk) (fun x => x.val) _ (-(14*b*l))
  · intro x
    have e : index k b x.val=l := x.property
    change (reduced k b).wt x.val ≤ (reduced k b).wt x.val + 14*b*index k b x.val + -(14*b*l)
    rw [e]; omega
  · intro x y e; exact Subtype.ext e

abbrev anchor (k : Nat) (l : Int) :=
  (W k (l%4) (foldCost k (l%4) (l/4))).times inverseEuler

noncomputable def fromAnchor (k b : Nat) (hk : k ≤ 2) (l : Int) :
    Rel (anchor k l) (fiber (original k b) l) := by
  have m := iterateW k hk (l%4) (l/4)
  rw [show l%4+4*(l/4)=l by omega] at m
  exact Exit.Differential.through (timesRel m inverseEuler) (fixedReduction k b hk l)
    ((finiteW _ _ _).add reciprocalProper) ((finiteW _ _ _).add reciprocalProper)
    (fiberFinite k b hk l)
end Seven.Reduction
