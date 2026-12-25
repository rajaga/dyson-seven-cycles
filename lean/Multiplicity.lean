import Rectangle
import Euler
namespace Seven.Euler

-- Transposed ordinary rows are tail sums of the part multiplicities.
def cols : State → Nat → Nat
  | [], _ => 0
  | (_,n)::xs,0 => n + cols xs 0
  | _::xs,i+1 => cols xs i

def bits (s : State) := s.map Prod.fst

def combine : List Bool → (Nat → Nat) → State
  | [],_ => []
  | b::bs,f => (b,f 0-f 1)::combine bs (fun i => f (i+1))

theorem combineCols (s : State) : combine (bits s) (cols s) = s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rcases x with ⟨b,n⟩
    change (b,n+cols s 0-cols s 0)::combine (bits s) (cols s) = (b,n)::s
    rw [ih,Nat.add_sub_cancel]

theorem bitsCombine (b : List Bool) (f : Nat → Nat) : bits (combine b f) = b := by
  induction b generalizing f with
  | nil => rfl
  | cons x b ih =>
    change x::bits (combine b (fun i => f (i+1))) = x::b
    rw [ih]

theorem lenCombine (b : List Bool) (f : Nat → Nat) : (combine b f).length = b.length := by
  simpa [bits] using congrArg List.length (bitsCombine b f)

theorem colsCombine (b : List Bool) (f : Nat → Nat) (mono : ∀ i j, i ≤ j → f j ≤ f i)
    (endAt : f b.length = 0) : cols (combine b f) = f := by
  induction b generalizing f with
  | nil =>
    funext i
    change 0 = f i
    change f 0 = 0 at endAt
    have := mono 0 i (by omega)
    omega
  | cons x b ih =>
    specialize ih (fun i => f (i+1)) (by intro i j h; exact mono _ _ (by omega)) endAt
    funext i
    cases i with
    | zero =>
      rw [combine,cols,ih]
      exact Nat.sub_add_cancel (mono 0 1 (by omega))
    | succ i => rw [combine,cols,ih]

theorem colsEnd (s : State) : cols s s.length = 0 := by
  induction s with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem colsMono (s : State) (i j : Nat) (h : i ≤ j) : cols s j ≤ cols s i := by
  induction s generalizing i j with
  | nil => simp [cols]
  | cons a s ih =>
    rcases a with ⟨b,n⟩
    cases i <;> cases j
    · exact Nat.le_refl _
    · rename_i j
      exact Nat.le_trans (ih 0 j (by omega)) (Nat.le_add_left _ _)
    · omega
    · exact ih _ _ (Nat.le_of_succ_le_succ h)

noncomputable def trans (s : State) : Rows :=
  Rows.pack (cols s) (colsMono s) s.length (colsEnd s)
noncomputable def ordinary (s : State) := (trans s).star

theorem bound (s : State) : (trans s).len ≤ s.length := by
  have t := (trans s).pos s.length
  change 0 < cols s s.length ↔ _ at t
  rw [colsEnd] at t
  omega

theorem ordinaryBack (s : State) : combine (bits s) (ordinary s).star.row = s := by
  unfold ordinary
  rw [Rows.starStar]
  exact combineCols s

theorem backOrdinary (b : List Bool) (p : Rows) (h : p.size ≤ b.length) :
    ordinary (combine b p.star.row) = p := by
  have le := p.star.lenBound
  rw [Rows.starSize] at le
  have t := p.star.pos b.length
  have eq : trans (combine b p.star.row) = p.star :=
    Rows.extRow _ _ (congrFun (colsCombine b p.star.row p.star.mono (by omega)))
  unfold ordinary
  rw [eq,Rows.starStar]

def distinctCost : Nat → List Bool → Nat
  | _,[] => 0
  | j,b::xs => j*b.toNat + distinctCost (j+1) xs


def parity : List Bool → Bool
  | [] => false
  | b::bs => xor b (parity bs)

theorem signBits (s : State) : sign s = parity (bits s) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rcases a with ⟨b,n⟩
    change xor b (sign s) = xor b (parity (bits s))
    rw [ih]

theorem sumShift (f : Nat → Nat) (n : Nat) :
    total f (n+1) = f 0 + total (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total f (n+1) + f (n+1) = f 0 + (total _ n + f (n+1))
    rw [ih,Nat.add_assoc]

theorem allCosts (s : State) (j : Nat) :
    wt (j+1) s = distinctCost (j+1) (bits s) + total (cols s) s.length + j*cols s 0 := by
  induction s generalizing j with
  | nil => simp [wt,distinctCost,bits,cols,total]
  | cons a s ih =>
    rcases a with ⟨b,n⟩
    change (j+1)*(n+b.toNat)+wt (j+1+1) s =
      distinctCost (j+1) (b::bits s)+total (cols ((b,n)::s)) (s.length+1) + j*(n+cols s 0)
    rw [ih,distinctCost,sumShift]
    change _ = _ + (n+cols s 0 + total (cols s) s.length) + _
    grind

theorem weight (s : State) : wt 1 s = distinctCost 1 (bits s)+(ordinary s).size := by
  unfold ordinary
  rw [Rows.starSize,← (trans s).totalStable _ (bound s)]
  change wt 1 s = distinctCost 1 (bits s) + total (cols s) s.length
  simpa using allCosts s 0
end Seven.Euler
#print axioms Seven.Euler.ordinaryBack
#print axioms Seven.Euler.weight
