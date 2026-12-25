import ProperRows
import Strip
namespace Seven.Quint.Rows7
open Packet Shift Cross Gaussian Reduction

def principal : Leading largeE where
  z := 0
  wt := rfl
  sg := rfl
  ch _ := rfl
  pos j h := by
    change Int at j
    change j ≠ 0 at h
    change 0 < 49*pent (-j)
    have := pentBound (-j)
    omega
  finite := by
    apply smaller pentFinite (fun j => -j) _ 0
    · intro j
      change pent (-j) ≤ 49*pent (-j)+0
      have := pentBound (-j)
      omega
    · intro x y h; exact Int.neg_inj.mp h

abbrev cleared (i : Fin 6) :=
  ((part i 4 true).times xyz).plus (family (fun a : A => (X (next a.val)).times (other i a)))

def insert (i : Fin 6) : (largeE.times (cleared i)).Obj → (right i).Obj
  | (m,.inl x) => .inl (m,x)
  | (m,.inr ⟨a,j,x⟩) => .inr ⟨a,(m,j),x⟩
def take (i : Fin 6) : (right i).Obj → (largeE.times (cleared i)).Obj
  | .inl (m,x) => (m,.inl x)
  | .inr ⟨a,(m,j),x⟩ => (m,.inr ⟨a,j,x⟩)

theorem takeInsert (i : Fin 6) (x : (largeE.times (cleared i)).Obj) :
    take i (insert i x)=x := by rcases x with ⟨m,x|x⟩ <;> rfl
theorem insertTake (i : Fin 6) (x : (right i).Obj) :
    insert i (take i x)=x := by cases x <;> rfl

theorem insertCost (i : Fin 6) (x : (largeE.times (cleared i)).Obj) :
    (right i).wt (insert i x)=4+(largeE.times (cleared i)).wt x := by
  rcases x with ⟨m,y|⟨a,j,t⟩⟩
  · change 4+largeE.wt m+((part i 4 true).times xyz).wt y =
      4+(largeE.wt m+((part i 4 true).times xyz).wt y)
    omega
  · change 4+(largeE.wt m+(X (next a.val)).wt j)+(other i a).wt t =
      4+(largeE.wt m+((X (next a.val)).wt j+(other i a).wt t))
    omega

theorem clearedFinite (i : Fin 6) : Proper (cleared i).wt := by
  apply smaller (rightFinite i) (fun x => insert i (0,x)) _ 4
  · intro x
    rw [insertCost]
    change 4+(0+(cleared i).wt x) ≤ (cleared i).wt x+4
    omega
  · intro x y e
    have d := congrArg (take i) e
    rw [takeInsert,takeInsert] at d
    exact congrArg Prod.snd d

theorem insertSign (i : Fin 6) (x : (largeE.times (cleared i)).Obj) :
    (right i).sign (insert i x) = (largeE.times (cleared i)).sign x := by
  rcases x with ⟨m,y|⟨a,j,t⟩⟩
  · rfl
  · change xor (xor (color m) (color j)) ((other i a).sign t) =
      xor (color m) (xor (color j) ((other i a).sign t))
    cases color m <;> cases color j <;> cases (other i a).sign t <;> rfl

noncomputable def unshift (i : Fin 6) : Cancel (largeE.times (cleared i)) := by
  let s := fun x => take i ((outputCancel i).mate (insert i x))
  have h (x) : insert i (s x) = (outputCancel i).mate (insert i x) := insertTake _ _
  refine ⟨⟨s,?_,?_⟩,?_,?_⟩
  · intro x; unfold s; rw [insertTake,Match.back,takeInsert]
  · intro x; rw [← insertSign,← insertSign,h]; exact (outputCancel i).flip _
  · intro x
    have e := (outputCancel i).weight (insert i x)
    rw [← h,insertCost,insertCost] at e
    exact Int.add_left_cancel e
  · intro x
    change (largeE.times (cleared i)).ch (s x) = (largeE.times (cleared i)).ch x
    generalize s x=y
    rcases x with ⟨m,x|x⟩ <;> rcases y with ⟨n,y|y⟩ <;> rfl

noncomputable def six (i : Fin 6) : Cancel (cleared i) :=
  principal.strip _ (clearedFinite i) (by intro x; cases x <;> rfl) (unshift i)
end Seven.Quint.Rows7
