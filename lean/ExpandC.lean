import Canonical
namespace Seven.Quint.Rows7
open Packet Shift Cross Gaussian
abbrev WA := word [x1,x1,x1,x2]
abbrev WB := word [x1,x3,x3,x3]
abbrev WC := word [x2,x2,x2,x3]
abbrev W := (WB.plus WA).plus WC.neg
abbrev FourIndices := Int × Int × Int × Int × Unit

def tuple (v : FourIndices) : Quartic.V := (v.1,v.2.1,v.2.2.1,v.2.2.2.1)
def uns (v : Quartic.V) : FourIndices := (v.1,v.2.1,v.2.2.1,v.2.2.2,())
def regroup : W.Obj → Quartic.Q
  | .inl (.inl v) => .inr (.inr (tuple v))
  | .inl (.inr v) => .inl (tuple v)
  | .inr v => .inr (.inl (tuple v))
def undo : Quartic.Q → W.Obj
  | .inl v => .inl (.inr (uns v))
  | .inr (.inl v) => .inr (uns v)
  | .inr (.inr v) => .inl (.inl (uns v))

theorem addColor (j k : Int) : color (j+k)=xor (color j) (color k) := by
  unfold color
  by_cases h : j%2=1 <;> by_cases t : k%2=1 <;> simp [h,t] <;> omega

theorem groupedSign (v : W.Obj) : W.sign v=Quartic.abcSign (regroup v) := by
  rcases v with (x|x)|x
  · change xor (color x.1) (xor (color x.2.1) (xor (color x.2.2.1)
      (xor (color x.2.2.2.1) false))) = color (0+x.1+x.2.1+x.2.2.1+x.2.2.2.1)
    simp [Int.zero_add,addColor]
  · change xor (color x.1) (xor (color x.2.1) (xor (color x.2.2.1)
      (xor (color x.2.2.2.1) false))) = color (0+x.1+x.2.1+x.2.2.1+x.2.2.2.1)
    simp [Int.zero_add,addColor]
  · change (!(xor (color x.1) (xor (color x.2.1) (xor (color x.2.2.1)
      (xor (color x.2.2.2.1) false))))) = color (1+x.1+x.2.1+x.2.2.1+x.2.2.2.1)
    simp only [addColor, Bool.xor_assoc,Bool.xor_false]
    change (!_) = xor true _
    cases (xor (color x.1) (xor (color x.2.1) (xor (color x.2.2.1) (color x.2.2.2.1)))) <;> rfl

theorem fourCost (a b c d : A) (v : FourIndices) :
    (word [a,b,c,d]).wt v = Quartic.word a.val b.val c.val d.val (tuple v) := by
  change (X a.val).wt v.1+((X b.val).wt v.2.1+((X c.val).wt v.2.2.1+
    ((X d.val).wt v.2.2.2.1+0))) = _
  rw [Int.add_zero]
  unfold Quartic.word
  rw [Gaussian.expand,Gaussian.expand,Gaussian.expand,Gaussian.expand]
  rfl

theorem groupedCost (v : W.Obj) : W.wt v = Quartic.abcCost (regroup v) := by
  rcases v with (x|x)|x
  · exact fourCost x1 x3 x3 x3 x
  · exact fourCost x1 x1 x1 x2 x
  · exact fourCost x2 x2 x2 x3 x

noncomputable def expandC : Rel WC (WB.plus WA) := by
  apply swapRel
  let q : Packet := ⟨Quartic.Q,Quartic.abcSign,Quartic.abcCost,fun _ => 0⟩
  let r : Cancel q := ⟨Quartic.abc,Quartic.abcWeight,fun _ => rfl⟩
  apply pullCancel (p:=W) r regroup undo
  · rintro ((x|x)|x) <;> rfl
  · rintro (x|x|x) <;> rfl
  · exact groupedSign
  · exact groupedCost
  · rintro ((x|x)|x) <;> rfl
end Seven.Quint.Rows7
