import Evaluate
namespace Seven.Quint.Cross
open Packet Shift

def next (a : Int) : Int := if a=1 then 2 else 7-2*a
def reflect (a j : Int) : Int := if a=1 then j else -j
def g (a : Int) := a*(7-a)
abbrev X (a : Int) : Packet := {factor a with wt := fun j => (factor a).wt j - g a}

theorem shift (a : A) : off a.val - g a.val = 4 - g (next a.val) := by
  have t := a.property
  rcases show a.val=1 ∨ a.val=2 ∨ a.val=3 by omega with e|e|e <;> rw [e] <;> rfl

theorem flipFactor (a j : Int) :
    (factor (2*a)).wt (reflect a j) = (factor (next a)).wt j := by
  change 49*tri (reflect a j)+14*(2*a)*reflect a j = 49*tri j+14*(next a)*j
  unfold reflect next tri
  split <;> grind

abbrev before (a : Int) : Packet :=
  { (V a).times (X a) with wt := fun x => off a + ((V a).times (X a)).wt x }
abbrev afterX (a : Int) : Packet :=
  { largeE.times (X (next a)) with wt := fun x => 4 + (largeE.times (X (next a))).wt x }

def turn (a : Int) : D.Obj → D.Obj
  | .inl x => .inl x
  | .inr (m,j) => .inr (m,reflect a j)

theorem twice (a : Int) (x : D.Obj) : turn a (turn a x) = x := by
  rcases x with x|⟨m,j⟩
  · rfl
  · simp only [turn,reflect]; split <;> simp

abbrev d (a : Int) := (before a).plus (afterX a).neg
abbrev raw (a : Int) := ((V a).times (factor a)).plus (largeE.times (factor (2*a))).neg

theorem colors (a : Int) (x : D.Obj) : (d a).sign x = (raw a).sign (turn a x) := by
  rcases x with x|⟨m,j⟩
  · rfl
  · have e : color (reflect a j) = color j := by
      unfold reflect
      split
      · rfl
      · unfold color; apply Bool.eq_iff_iff.mpr; simp <;> omega
    change (!(xor (color m) (color j))) = !(xor (color m) (color (reflect a j)))
    rw [e]

theorem costs (a : A) (x : D.Obj) :
    (d a.val).wt x = (raw a.val).wt (turn a.val x) + (off a.val-g a.val) := by
  rcases x with ⟨v,j⟩|⟨m,j⟩
  · change off a.val + ((V a.val).wt v+((factor a.val).wt j-g a.val)) =
      (V a.val).wt v+(factor a.val).wt j+(off a.val-g a.val)
    omega
  · change 4 + (largeE.wt m+((factor (next a.val)).wt j-g (next a.val))) =
      largeE.wt m+(factor (2*a.val)).wt (reflect a.val j)+(off a.val-g a.val)
    rw [flipFactor,shift]; omega

def sectionMatch (a : A) : Rel (before a.val) (afterX a.val) where
  mate x := turn a.val ((evaluate a.val).mate (turn a.val x))
  back x := by rw [twice,(evaluate a.val).back,twice]
  flip x := by
    change (d a.val).sign _ = !((d a.val).sign x)
    rw [colors,twice,(evaluate a.val).flip,← colors]
  weight x := by
    change (d a.val).wt _ = (d a.val).wt x
    rw [costs a,costs a,twice,(evaluate a.val).weight]
  charge x := by
    generalize turn a.val ((evaluate a.val).mate (turn a.val x)) = y
    cases y <;> cases x <;> rfl
end Seven.Quint.Cross
