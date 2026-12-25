import Blocks
namespace Seven.Wiring
open Letter

-- The prefix in each wire is the negative of the displayed target.
def negT13 : Terms :=
  expand false 5 [C,C] ++ expand true 5 [A,A] ++ copies 2 true 3 [B] ++
  copies 3 false 4 [A] ++ expand true 1 [C]
def negT2 : Terms :=
  expand false 5 [B,B] ++ expand true 5 [A,A] ++ copies 3 true 3 [B] ++
  expand false 4 [A] ++ copies 2 false 1 [C]

-- Prefix w is the multiplier of a row, h reverses the row.
def row (i : Fin 6) (h : Bool) (w : List Letter) : Terms :=
  let pos (j : Nat) (v : List Letter) := expand h j (w ++ v)
  let off (j : Nat) (v : List Letter) := expand (!h) j (w ++ v)
  match i.val with
  | 0 => pos 1 [C] ++ off 0 [B] ++ off 6 [A] ++ pos 3 [A]
  | 1 => pos 2 [C] ++ off 1 [B] ++ off 0 [B] ++ pos 4 [A]
  | 2 => pos 3 [] ++ off 2 [] ++ off 1 [] ++ pos 5 [A]
  | 3 => pos 4 [C] ++ off 3 [B] ++ off 2 [C] ++ pos 6 [A]
  | 4 => pos 5 [C] ++ off 4 [] ++ off 3 [] ++ pos 0 []
  | _ => pos 6 [] ++ off 5 [B] ++ off 4 [] ++ pos 1 []

def tail13 := (row 1 true [] ++ row 3 true []) ++ (row 4 true [B] ++ row 5 false [A])
def tail2 := (row 0 true [] ++ row 2 false [C]) ++ (row 3 true [] ++ row 4 true [B])
theorem labels13 : first = negT13 ++ tail13 := by decide
theorem labels2 : second = negT2 ++ tail2 := by decide

structure EulerRows {P : Key → Type} (s : ∀ k, P k → Bool) where
  r1 : Closed s (row 0 true [])
  r2 : Closed s (row 1 true [])
  cr3 : Closed s (row 2 false [C])
  r4 : Closed s (row 3 true [])
  br5 : Closed s (row 4 true [B])
  ar6 : Closed s (row 5 false [A])

variable {P : Key → Type} {s : ∀ k, P k → Bool} (h : ∀ k, Listed (P k))
include h in
noncomputable def close13 (r : EulerRows s) : Closed s negT13 :=
  removeRows s h (u:=tail13) (labels13 ▸ firstWire.lift P s : Closed s (negT13 ++ tail13))
    (appendClosed s (appendClosed s r.r2 r.r4) (appendClosed s r.br5 r.ar6))

include h in
noncomputable def close2 (r : EulerRows s) : Closed s negT2 :=
  removeRows s h (u:=tail2) (labels2 ▸ secondWire.lift P s : Closed s (negT2 ++ tail2))
    (appendClosed s (appendClosed s r.r1 r.cr3) (appendClosed s r.r4 r.br5))
end Seven.Wiring
