import Compose
namespace Seven.Four
open Shift Gaussian Reduction
abbrev Series (k : Nat) := {x : Nat × Rows //
  (2*(x.2.size:Int)+pent x.1+2*k*x.1)%14=10}
abbrev Head (k : Nat) := {x : Series k // x.val.1 < 7}

def base {k : Nat} (v : Int) (x : Series k) : Int :=
  2*(x.val.2.size:Int)+Shift.term k v x.val.1

theorem section7 (k n : Nat) (p : Rows) :
    (2*(p.size:Int)+pent (n+7 : Nat)+2*k*(n+7 : Nat))%14 =
    (2*(p.size:Int)+pent n+2*k*n)%14 := by
  have h : (2*(p.size:Int)+pent (n+7 : Nat)+2*k*(n+7 : Nat)) =
      (2*(p.size:Int)+pent n+2*k*n)+14*(3*(n:Int)+11+k) := by
    simp only [Int.natCast_add,pent]; grind
  rw [h]; omega

variable {k : Nat}
def advance (x : Series k) : Series k :=
  ⟨(x.val.1+7,x.val.2),(section7 k _ _).trans x.property⟩

def retreat (x : Series k) (h : ¬ x.val.1 < 7) : Series k :=
  ⟨(x.val.1-7,x.val.2),by
    have e := section7 k (x.val.1-7) x.val.2
    rw [Nat.sub_add_cancel (by omega)] at e
    exact e.symm.trans x.property⟩

theorem left (x : Series k) (h : ¬ x.val.1 < 7) :
    advance (retreat x h) = x := by
  apply Subtype.ext; exact Prod.ext (Nat.sub_add_cancel (by omega)) rfl

theorem right (x : Series k) (h : ¬ (advance x).val.1 < 7) :
    retreat (advance x) h = x := by
  apply Subtype.ext; exact Prod.ext (Nat.add_sub_cancel _ _) rfl

abbrev S (k : Nat) (v offset : Int) : Packet where
  Obj := Series k
  sign x := Shift.color x.val.1
  wt x := offset + base v x
  ch _ := 0

abbrev start (k : Nat) (v : Int) :=
  (S k v (98*v)).plus (S k (v-3) (14*(10-(k:Int))))

abbrev last (k : Nat) (v : Int) : Packet where
  Obj := Head k
  sign x := Shift.color x.val.val.1
  wt x := let b : Int := x.val.val.1
          2*(x.val.val.2.size:Int)+pent b+2*k*b+14*(10-k-3*b+b*v)
  ch _ := 0

abbrev State (k : Nat) := Sum (Sum (Series k) (Series k)) (Head k)
def go : State k → State k
  | .inl (.inl x) => .inl (.inr (advance x))
  | .inl (.inr x) => if h : x.val.1 < 7 then .inr ⟨x,h⟩ else .inl (.inl (retreat x h))
  | .inr x => .inl (.inr x.val)

theorem twice (x : State k) : go (go x) = x := by
  rcases x with (x|x)|x
  · have h : ¬ (advance x).val.1 < 7 := by simp [advance]
    rw [go,go,dite_eq_right h,right]
  · rw [go]; split
    · rfl
    · rw [go,left]
  · rw [go,go,dite_eq_left x.property]

theorem changeSign (x : Series k) :
    Shift.color (advance x).val.1 = !(Shift.color x.val.1) := by
  change Shift.color ((x.val.1+7:Nat):Int) = _
  rw [Int.natCast_add]; exact signs _
theorem changeWt (v : Int) (x : Series k) :
    14*(10-(k:Int))+base (v-3) (advance x) = 98*v+base v x := by
  have h := skip k v x.val.1
  simp only [base,advance,Int.natCast_add]
  grind

theorem endWt (v : Int) (x : Head k) :
    (last k v).wt x = 14*(10-(k:Int))+base (v-3) x.val := by
  dsimp only [last,base,Shift.term]
  grind

def cancel (k : Nat) (v : Int) : Packet.Rel (start k v) (last k v) where
  mate := go
  back := twice
  flip := by
    rintro ((x|x)|x)
    · exact changeSign x
    · rw [go]; split
      · rfl
      · rename_i h
        have e := changeSign (retreat x h)
        rw [left] at e
        exact ((congrArg Bool.not e).trans (Bool.not_not _)).symm
    · exact (Bool.not_not _).symm
  weight := by
    rintro ((x|x)|x)
    · exact changeWt v x
    · rw [go]; split
      · exact endWt v _
      · rename_i h
        have t := changeWt v (retreat x h)
        rw [left] at t
        exact t.symm
    · exact (endWt v x).symm
  charge := by
    rintro ((x|x)|x)
    · rfl
    · rw [go]; split <;> rfl
    · rfl

theorem finiteS (k : Nat) (v offset : Int) : Proper (S k v offset).wt := by
  have natP : Proper (fun n : Nat => (n:Int)) := ⟨⟨0,fun _ => by simp⟩,Rays.intBox⟩
  apply smaller (natP.add ordinaryProper) (fun x => x.val) (fun _ _ e => Subtype.ext e)
    (((k:Int)+7*v)*((k:Int)+7*v)-offset)
  intro x
  let n : Int := x.val.1
  let a := (k:Int)+7*v
  have nn (y : Int) : 0 ≤ y*y := by
    by_cases e : 0 ≤ y
    · exact Int.mul_nonneg e e
    · rw [show y*y = -y * -y by grind]
      exact Int.mul_nonneg (by omega) (by omega)
  have h := nn (n+a)
  have t := nn n
  change n+x.val.2.size ≤ offset+(2*(x.val.2.size:Int)+
    (n*(3*n+1)+2*a*n))+(a*a-offset)
  grind

theorem finiteLast (k : Nat) (v : Int) : Proper (last k v).wt := by
  apply smaller (finiteS k (v-3) (14*(10-(k:Int)))) (fun x => x.val)
    (fun _ _ e => Subtype.ext e) 0
  intro x; rw [endWt,Int.add_zero]; exact Int.le_refl _

theorem finiteStart (k : Nat) (v : Int) : Proper (start k v).wt :=
  (finiteS _ _ _).union (finiteS _ _ _)

abbrev remnant (k : Nat) (L : Int) : Packet where
  Obj := Int × Head k
  sign x := xor (Shift.color x.1) (Shift.color x.2.val.val.1)
  wt x := 7*tri x.1+98*x.1+(last k (L-x.1)).wt x.2
  ch _ := L

def turn (x : Int × Head k) : Int × Head k :=
  ((reflection x.2.val.val.1).mate x.1,x.2)
theorem form (L : Int) (j : Int) (x : Head k) :
    (remnant k L).wt (j,x) =
      2*(x.val.val.2.size:Int)+pent x.val.val.1+2*k*x.val.val.1+
        rightCost k x.val.val.1 L j := by
  dsimp only [remnant,last,rightCost]
  omega

def clearRight (k : Nat) (L : Int) : (remnant k L).Cancel where
  mate := turn
  back := by rintro ⟨j,x⟩; simp [turn,Match.back]
  flip := by
    rintro ⟨j,x⟩
    change xor (Shift.color ((reflection x.val.val.1).mate j)) (Shift.color x.val.val.1) =
      !(xor (Shift.color j) (Shift.color x.val.val.1))
    rw [(reflection x.val.val.1).flip j]
    cases Shift.color j <;> cases Shift.color x.val.val.1 <;> rfl
  weight := by
    rintro ⟨j,x⟩
    change (remnant k L).wt ((reflection x.val.val.1).mate j,x) = (remnant k L).wt (j,x)
    rw [form,form,reflected]
  charge _ := rfl

theorem remnantFinite (k : Nat) (L : Int) : Proper (remnant k L).wt := by
  have hp : Proper (fun j : Int => (j.natAbs:Int)) := by
    refine ⟨⟨0,fun _ => by simp⟩,?_⟩
    intro w; apply finiteInt (-w) w; intro j h; change (j.natAbs:Int) ≤ w at h; omega
  apply smaller (hp.add (finiteLast k L)) id (fun _ _ e => e) 1000
  rintro ⟨j,x⟩
  have h : 0 ≤ (x.val.val.1:Int) := by omega
  have t := x.property
  have sq : 0 ≤ j*j := by
    by_cases hj : 0 ≤ j
    · exact Int.mul_nonneg hj hj
    · rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)
  have a := positive (j+8)
  have e : 0 ≤ j*j+15*j+56 := by grind
  have z (b : Int) (u : b = x.val.val.1) :
      (remnant k L).wt (j,x) = (last k L).wt x+7*(j*j)+(91-14*b)*j := by
    subst b; dsimp only [remnant,last,tri]; grind
  change (j.natAbs:Int)+(last k L).wt x ≤ (remnant k L).wt (j,x)+1000
  rw [z _ rfl]
  have z₁ : 7 ≤ 91-14*(x.val.val.1:Int) := by omega
  have z₂ : 91-14*(x.val.val.1:Int) ≤ 91 := by omega
  by_cases hj : 0 ≤ j
  · have := Int.mul_le_mul_of_nonneg_right z₁ hj
    omega
  · have := Int.mul_nonneg (show 0 ≤ 91-(91-14*(x.val.val.1:Int)) by omega)
      (show 0 ≤ -j by omega)
    have hh : 91*j ≤ (91-14*(x.val.val.1:Int))*j := by grind
    omega
end Seven.Four
