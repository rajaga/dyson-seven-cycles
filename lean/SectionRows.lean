import Zero
import ClearEuler
namespace Seven.Quint
open Packet Shift
abbrev P : Packet := ⟨Rows,fun _ => false,fun p => 2*(p.size:Int),fun _ => 0⟩
abbrev Raw := pieces.times P
def encode (x : Raw.Obj) : Int × Rows := (-index x.1,x.2)
def decode (x : Int × Rows) : Raw.Obj := (splitIndex (-x.1),x.2)
theorem encDec (x : Int × Rows) : encode (decode x) = x := by
  simp [encode,decode,mergeSplit]
theorem decEnc (x : Raw.Obj) : decode (encode x) = x := by
  simp [encode,decode,splitMerge]
theorem encodeWt (x : Raw.Obj) : Four.bilateralCost 0 (encode x) = Raw.wt x := by
  have h := wt x.1
  change pent (-index x.1) = pieces.wt x.1 at h
  change 2*(x.2.size:Int)+pent (-index x.1)+2*0*(-index x.1)=pieces.wt x.1+2*(x.2.size:Int)
  omega
theorem encodeSign (x : Raw.Obj) : color (encode x).1 = Raw.sign x := by
  have h := sign x.1
  change color (index x.1) = pieces.sign x.1 at h
  change color (-index x.1) = xor (pieces.sign x.1) false
  rw [← h]
  simp only [Bool.xor_false]
  unfold color
  apply Bool.eq_iff_iff.mpr
  simp <;> omega

noncomputable def jump (x : Raw.Obj) := decode (Zero.move (encode x))
theorem jumps (x : Raw.Obj) (h : Raw.wt x ≠ 0) :
    jump (jump x) = x ∧ Raw.wt (jump x) = Raw.wt x ∧
    Raw.sign (jump x) = !(Raw.sign x) := by
  obtain ⟨b,w,s⟩ := Zero.moves (encode x) (by rw [encodeWt]; exact h)
  unfold jump
  rw [encDec,b,decEnc,← encodeWt,← encodeSign,encDec,w,s,encodeWt,encodeSign]
  trivial

def offset : Piece → Int := Sum.elim (fun _ => 4) (fun y => off y.1.val)
theorem residue (x : Raw.Obj) :
    Raw.wt x % 14 = (offset x.1 + 2*(x.2.size:Int)) % 14 := by
  have t : pieces.wt x.1 % 14 = offset x.1 % 14 := by
    rw [residues]
    generalize x.1 = u
    cases u <;> rfl
  change (pieces.wt x.1 + 2*(x.2.size:Int)) % 14 = _
  rw [Int.add_emod,t,← Int.add_emod]

def inClass (i : Fin 6) (x : Raw.Obj) :=
  (offset x.1 + 2*(x.2.size:Int)) % 14 = 2*((i.val:Int)+1)
abbrev rowPacket (i : Fin 6) : Packet :=
  ⟨{x : Raw.Obj // inClass i x},fun x => Raw.sign x.val,fun x => Raw.wt x.val,fun _ => 0⟩

theorem stays (i : Fin 6) (x : (rowPacket i).Obj) :
    jump (jump x.val) = x.val ∧ Raw.wt (jump x.val) = Raw.wt x.val ∧
    Raw.sign (jump x.val) = !(Raw.sign x.val) ∧ inClass i (jump x.val) := by
  have e := x.property
  unfold inClass at e
  rw [← residue] at e
  obtain ⟨b,w,s⟩ := jumps x.val (by omega)
  refine ⟨b,w,s,?_⟩
  unfold inClass
  rw [← residue,w,e]

noncomputable def rawCancel (i : Fin 6) : Cancel (rowPacket i) where
  mate x := ⟨jump x.val,(stays i x).2.2.2⟩
  back x := Subtype.ext (stays i x).1
  flip x := (stays i x).2.2.1
  weight x := (stays i x).2.1
  charge _ := rfl
end Seven.Quint
