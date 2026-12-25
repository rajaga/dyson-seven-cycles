import Reindex
namespace Seven.Bit
open Jacobi
abbrev Pair (b : Nat) := Gap b × Strict 0

-- The second set stores part m by its index m-1, for m ≥ 1.
def exponent {b : Nat} (x : Pair b) : Int :=
  (total x.1.s.a x.1.s.n:Int) - b*x.1.s.n +
  total x.2.a x.2.n + ((b:Int)+1)*x.2.n
def count {b : Nat} (x : Pair b) := x.1.s.n + x.2.n

variable {b : Nat}
noncomputable def roll (x : Pair (b+1)) : Pair b :=
  let t := divide x.1
  (t.2,merge (!t.1) x.2)
noncomputable def unroll (x : Pair b) : Pair (b+1) :=
  let t := splitZero.f x.2
  (advance (!t.1) x.1,t.2)

theorem rollUnroll (x : Pair b) : roll (unroll x) = x := by
  simp only [roll,unroll,divAdv,Bool.not_not]
  have e : merge (splitZero.f x.2).1 (splitZero.f x.2).2 = x.2 := splitZero.gf x.2
  rw [e]
theorem unrollRoll (x : Pair (b+1)) : unroll (roll x) = x := by
  have h (c : Bool) (y : Strict 0) : splitZero.f (merge c y) = (c,y) := splitZero.fg (c,y)
  simp [unroll,roll,h,advDiv]

theorem stepCost (x : Pair (b+1)) :
    exponent (roll x) = exponent x + ((b:Int)+1) ∧
    count (roll x)%2 = (count x+1)%2 := by
  rcases x with ⟨g,s⟩
  have h : g.s = merge (divide g).1 (divide g).2.s :=
    (congrArg Gap.s (advDiv g)).symm.trans (adv _ _)
  dsimp only [exponent,count,roll]
  rw [h,mergeCost,mergeCost,mergeN,mergeN]
  cases (divide g).1 <;> simp [Int.natCast_add] <;> constructor
  all_goals first | omega | grind

noncomputable def flatten : (n : Nat) → Pair n → Pair 0
  | 0,x => x
  | n+1,x => flatten n (roll x)
noncomputable def inflate : (n : Nat) → Pair 0 → Pair n
  | 0,x => x
  | n+1,x => unroll (inflate n x)

theorem left (n : Nat) (x : Pair n) : inflate n (flatten n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [flatten,inflate,ih,unrollRoll]

theorem right (n : Nat) (x : Pair 0) : flatten n (inflate n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [inflate,flatten,rollUnroll,ih]

theorem complementLaw (n : Nat) (x : Pair n) :
    2*exponent (flatten n x) = 2*exponent x + (n:Int)*(n+1 : Int) ∧
    count (flatten n x)%2 = (count x+n)%2 := by
  induction n with
  | zero => simp [flatten]
  | succ n ih =>
    have e := ih (roll x)
    have t := stepCost x
    rw [flatten]
    constructor
    · rw [e.1,t.1,Int.natCast_add,Int.natCast_one]; grind
    · omega

theorem atZero (x : Pair 0) :
    exponent x = (total x.1.s.a x.1.s.n:Int) + total (up x.2).s.a (up x.2).s.n := by
  rw [upCost]
  simp [exponent,Int.add_assoc]

theorem etaCost (k : Int) (n : Nat) (x : Pair n) :
    Shift.pent n + 2*k*n + 14*exponent x =
    2*Shift.eta k n + 14*exponent (flatten n x) := by
  have e := (complementLaw n x).1
  have t := Shift.sectionShift k n
  rw [Int.mul_assoc 7] at t
  omega
end Seven.Bit
#print axioms Seven.Bit.complementLaw
#print axioms Seven.Bit.etaCost
