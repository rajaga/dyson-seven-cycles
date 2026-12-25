import StripRank
import FoldAction
namespace Seven.Reduction.Mark
open Packet Gaussian Four Exit.Differential
open Exit.Concrete (markedProper)

def distribute (p q : Packet) : Iso (p.marked.plus q.marked) (p.plus q).marked where
  f
    | .inl ⟨x,i⟩ => ⟨.inl x,i⟩
    | .inr ⟨x,i⟩ => ⟨.inr x,i⟩
  g
    | ⟨.inl x,i⟩ => .inl ⟨x,i⟩
    | ⟨.inr x,i⟩ => .inr ⟨x,i⟩
  gf := by rintro (x|y) <;> rfl
  fg := by rintro ⟨x|y,i⟩ <;> rfl
  color := by rintro (x|y) <;> rfl
  cost := by rintro (x|y) <;> rfl
  deg := by rintro (x|y) <;> rfl

def negative (p : Packet) : Iso p.marked.neg p.neg.marked where
  f := id
  g := id
  gf _ := rfl
  fg _ := rfl
  color x := by
    change (!(xor (p.sign x.1) (decide (p.ch x.1 < 0)))) =
      xor (!(p.sign x.1)) (decide (p.ch x.1 < 0))
    cases p.sign x.1 <;> cases decide (p.ch x.1 < 0) <;> rfl
  cost _ := rfl
  deg _ := rfl

def derive {p q : Packet} (m : Rel p q) : Rel p.marked q.marked := by
  let e := distribute p q.neg
  apply pullCancel (p:=p.marked.plus q.marked.neg) (mark m) e.f e.g e.gf e.fg
  · rintro (x|y)
    · rfl
    · exact (negative q).color y
  · exact e.cost
  · exact e.deg

def partitionByCharge (p : Packet) :
    Iso p (family (fun l => tagged (fiber p l) l)) where
  f x := ⟨p.ch x,⟨x,rfl⟩⟩
  g y := y.2.val
  gf _ := rfl
  fg := by rintro ⟨l,⟨x,h⟩⟩; change p.ch x=l at h; subst l; rfl
  color _ := rfl
  cost _ := rfl
  deg _ := rfl

theorem foldFinite (k : Nat) (hk : k ≤ 2) : Proper (Wfold k).wt := by
  apply smaller (energyFinite k hk 0) id (fun _ _ e => e) 0
  intro x
  simp [energy,adjust]

noncomputable def unfoldW (k : Nat) (hk : k ≤ 2) : Rel (Wfold k) (Wsource k) := by
  have h (l : Int) : Rel (anchor k l) (fiber (Wsource k) l) := by
    have m := iterateW k hk (l%4) (l/4)
    rw [show l%4+4*(l/4)=l by omega] at m
    exact Iso.transport (Iso.idIso _) (sourceIso k l) (timesRel m inverseEuler)
  exact Iso.transport (Iso.idIso _) (partitionByCharge _)
    (familyRel (p:=fun l => tagged (anchor k l) l)
      (q:=fun l => tagged (fiber (Wsource k) l) l) (fun l => retag (h l) l))

noncomputable def reduceW (k : Nat) (hk : k ≤ 2) : Rel (Wfold k) (stripped k) :=
  assemble fun w l => Match.chain (endpoints (unfoldW k hk) w l) (endpoints (shorten k) w l)
    (listedSlot (foldFinite k hk) w l) (sourceSlice k w l) (listedSlot (strippedFinite k) w l)
end Seven.Reduction.Mark
