import Inverse
import ClearedRows
namespace Seven.Quint.Rows7
open Packet Shift Cross Gaussian Reduction

theorem factorPositive (a : A) (j : Int) (h : j ≠ 0) :
    0 < (factor a.val).wt j := by
  have u := a.property
  have l := positive j
  change 0 < 49*tri j+14*a.val*j
  unfold tri
  have b := positive (j+1)
  have p : 0 < j*j := by
    rcases show j>0 ∨ j<0 by omega with h|h
    · exact Int.mul_pos h h
    · exact Int.mul_pos_of_neg_of_neg h h
  rcases show a.val=1 ∨ a.val=2 ∨ a.val=3 by omega with e|e|e <;> rw [e] <;> grind

def top (a : A) : Leading (factor a.val) where
  z := 0
  sg := rfl
  wt := by change 49*tri 0+14*a.val*0=0; simp [tri]
  ch _ := rfl
  pos := factorPositive a
  finite := by
    apply smaller (xFinite a.val) id (fun _ _ h => h) (-g a.val)
    intro j
    change (factor a.val).wt j-g a.val ≤ (factor a.val).wt j + -g a.val
    omega

abbrev invX (a : A) : Packet :=
  {(top a).inverse with wt := fun x => (top a).inverse.wt x + g a.val}
theorem invProper (a : A) : Proper (invX a).wt :=
  (top a).inverseFinite.offset _

noncomputable def unitX (a : A) : Rel ((X a.val).times (invX a)) one := by
  let u := top a
  let r := u.inverseRel
  let p := ((X a.val).times (invX a)).plus one.neg
  let q := ((factor a.val).times u.inverse).plus one.neg
  apply pullCancel (p:=p) (q:=q) r id id (by intro; rfl) (by intro; rfl)
  · intro x; cases x <;> rfl
  · rintro (⟨j,t⟩|x)
    · change (factor a.val).wt j-g a.val+(u.inverse.wt t+g a.val) =
        (factor a.val).wt j+u.inverse.wt t
      omega
    · rfl
  · intro x; cases x <;> rfl

abbrev x1 : A := ⟨1,by decide⟩
abbrev x2 : A := ⟨2,by decide⟩
abbrev x3 : A := ⟨3,by decide⟩

def den (i : Nat) : List A := match i with
  | 0 => [x3,x3]
  | 1 => [x2,x3]
  | 2 => [x2,x2]
  | 3 => [x1,x3]
  | 4 => [x1,x2]
  | 5 => [x1,x1,x2,x2,x3,x3]
  | _ => [x1,x1]
def invWord : List A → Packet
  | [] => one
  | a::w => (invX a).times (invWord w)
def word : List A → Packet
  | [] => one
  | a::w => (X a.val).times (word w)

theorem singleProper : Proper one.wt := by
  refine ⟨⟨0,fun _ => Int.le_refl _⟩,?_⟩
  intro n
  have unit : Listed Unit := ⟨[()],by simp⟩
  apply unit.emb (fun x => x.val)
  intro x y h; exact Subtype.ext h

theorem wordProper (w : List A) : Proper (word w).wt := by
  induction w with
  | nil => exact singleProper
  | cons a w ih => exact (xFinite a.val).add ih
theorem invWordProper (w : List A) : Proper (invWord w).wt := by
  induction w with
  | nil => exact singleProper
  | cons a w ih => exact (invProper a).add ih

abbrev diagrams (i : Nat) : Packet :=
  ⟨{p : Rows // p.size%7=i},fun _ => false,fun p => 2*(p.val.size:Int),fun _ => 0⟩
abbrev z (i : Nat) := (invWord (den i)).times (diagrams i)
theorem zProper (i : Nat) : Proper (z i).wt := by
  have h : Proper (diagrams i).wt := by
    apply smaller ordinaryProper (fun x => x.val) _ 0
    · intro x
      change (x.val.size:Int) ≤ 2*(x.val.size:Int)+0
      omega
    · intro x y g; exact Subtype.ext g
  exact (invWordProper _).add h
def letters (a b : Nat) :=
  (List.replicate a [x1,x1,x1,x2]).flatten ++ (List.replicate b [x1,x3,x3,x3]).flatten
abbrev canonical (i a b : Nat) := (word (letters a b)).times (z i)
theorem canonicalFinite (i a b : Nat) (w : Int) :
    Listed {x : (canonical i a b).Obj // (canonical i a b).wt x = w} :=
  ((wordProper (letters a b)).add (zProper i)).slice w
end Seven.Quint.Rows7
