import Quint
namespace Seven.Quint
open Shift Packet

abbrev E : Packet := ⟨Int,color,fun m => pent (-m),fun _ => 0⟩
abbrev A := {a : Int // 1 ≤ a ∧ a ≤ 3}
def off (a : Int) := 3*a*a-7*a+4
abbrev V (a : Int) : Packet where
  Obj := short.Obj
  sign x := xor (short.sign x) (color (short.ch x))
  wt x := 49*short.wt x + 14*a*short.ch x
  ch _ := 0

abbrev Piece := Sum Int (A × short.Obj)
def index : Piece → Int
  | .inl n => 7*n-1
  | .inr (a,false,n) => 7*n+a.val-1
  | .inr (a,true,n) => -7*n-a.val-1

def splitIndex (m : Int) : Piece :=
  let n := (m+4)/7
  let a := (m+4)%7-3
  if h : a=0 then .inl n else if g : 0<a then
    .inr (⟨a,by unfold a at *; omega⟩,false,n)
  else .inr (⟨-a,by unfold a at *; omega⟩,true,-n)

theorem mergeSplit (m : Int) : index (splitIndex m) = m := by
  unfold splitIndex
  dsimp only
  split
  · dsimp only [index]; omega
  split <;> dsimp only [index] <;> omega

theorem inject (x y : Piece) (e : index x=index y) : x=y := by
  rcases x with n|⟨⟨a,ha⟩,(_|_),n⟩ <;>
    rcases y with m|⟨⟨b,hb⟩,(_|_),m⟩ <;>
    simp [index] at e ⊢ <;> omega

theorem splitMerge (x : Piece) : splitIndex (index x) = x :=
  inject _ _ (mergeSplit _)

abbrev pieces : Packet where
  Obj := Piece
  sign := Sum.elim (fun n => !(color n)) (fun x => xor (color (x.1.val-1)) ((V x.1.val).sign x.2))
  wt := Sum.elim (fun n => 4+49*pent (-n)) (fun x => off x.1.val+(V x.1.val).wt x.2)
  ch _ := 0

theorem wt (x : Piece) : E.wt (index x) = pieces.wt x := by
  rcases x with n|⟨a,(_|_),n⟩ <;>
    dsimp only [index,E,pieces,Sum.elim_inl,Sum.elim_inr,off,V,short,pent] <;> grind

theorem sign (x : Piece) : E.sign (index x) = pieces.sign x := by
  rcases x with n|⟨a,(_|_),n⟩
  · change color (7*n-1) = !(color n)
    unfold color; apply Bool.eq_iff_iff.mpr; simp; omega
  · change color (7*n+a.val-1) = xor (color (a.val-1)) (xor false (color (3*n+0)))
    have m : color (3*n+0) = color n := by
      unfold color; apply Bool.eq_iff_iff.mpr; simp; omega
    rw [m]
    unfold color
    by_cases h : (a.val-1)%2=1 <;> by_cases g : n%2=1 <;>
      simp [h,g] <;> omega
  · change color (-7*n-a.val-1) = xor (color (a.val-1)) (xor true (color (3*n+1)))
    have m : color (3*n+1) = !(color n) := by
      unfold color; apply Bool.eq_iff_iff.mpr; simp; omega
    rw [m]
    unfold color
    by_cases h : (a.val-1)%2=1 <;> by_cases g : n%2=1 <;>
      simp [h,g] <;> omega

def dissection : Rel E pieces where
  mate := Sum.elim (fun m => .inr (splitIndex m)) (fun x => .inl (index x))
  back := by intro x; cases x <;> simp [mergeSplit,splitMerge]
  flip := by
    rintro (m|x)
    · have h := sign (splitIndex m); rw [mergeSplit] at h
      exact congrArg Bool.not h.symm
    · exact (sign x).trans (Bool.not_not _).symm
  weight := by
    rintro (m|x)
    · have h := wt (splitIndex m); rw [mergeSplit] at h; exact h.symm
    · exact wt x
  charge := by intro x; cases x <;> rfl

theorem residues (x : Piece) :
    pieces.wt x % 14 = Sum.elim (fun _ => 4) (fun y : A × short.Obj => off y.1.val % 14) x := by
  have even (j : Int) : pent j = 2*(pent j/2) := by
    have e : j=2*(j/2) ∨ j=2*(j/2)+1 := by omega
    rcases e with e|e
    · have h : pent j = 2*((j/2)*(3*j+1)) := by unfold pent; grind
      omega
    · have h : pent j = 2*(j*(3*(j/2)+2)) := by unfold pent; grind
      omega
  rcases x with n|⟨a,(_|_),n⟩ <;>
    simp only [short,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,ite_false,ite_true,Int.mul_assoc] <;>
    have := even n <;> have := even (-n) <;> omega
end Seven.Quint
