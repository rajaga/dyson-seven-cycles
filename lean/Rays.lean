import Evaluation
import Gaussian
import Bridge
namespace Seven.Rays
open Gaussian Evaluation Shift
theorem intBox (m : Int) : Listed {i : Nat // (i:Int) ≤ m} := by
  have f : Listed (Fin (m.toNat+1)) := ⟨List.finRange _,by simp⟩
  apply f.emb (fun i => ⟨i.val,by have := i.property; omega⟩)
  intro i j h
  have := congrArg Fin.val h
  exact Subtype.ext this

theorem rowsBox (m : Int) : Listed {p : Rows // (p.size:Int) ≤ m} := by
  have f : Listed ((i : {n : Nat // (n:Int) ≤ m}) × Diagram i.val) :=
    (intBox m).sigma (fun i => Diagram.listed i.val)
  let toD (x : {p : Rows // (p.size:Int) ≤ m}) :
      ((i : {n : Nat // (n:Int) ≤ m}) × Diagram i.val) :=
    ⟨⟨x.val.size,x.property⟩,x.val.diagram rfl⟩
  apply f.emb toD
  intro x y e
  have t := congrArg (fun z => z.2.rows) e
  simp only [toD,Rows.roundtrip] at t
  exact Subtype.ext t

def lowSet (k : Nat) (x : Nat × Rows) : Prop :=
  x.2.size%7 = 5 ∧ x.2.rank ≤ (k:Int)-7*(x.1+1 : Int)
abbrev Low (k : Nat) := {x : Nat × Rows // lowSet k x}
def lowCost (k b : Nat) (x : Low k) : Int :=
  2*(x.val.2.size:Int)+14*b*(x.val.1+1 : Int)

theorem lowBound (k b : Nat) (hk : k ≤ 2) (x : Low k) :
    (x.val.1:Int) + x.val.2.size ≤ lowCost k b x := by
  have r := x.property.2
  have l := x.val.2.lenBound
  unfold Rows.rank at r
  have p := Int.mul_nonneg (show (0:Int) ≤ 14*b by omega)
    (show (0:Int) ≤ x.val.1+1 by omega)
  unfold lowCost
  omega

theorem lowProper (k b : Nat) (hk : k ≤ 2) : Proper (lowCost k b) := by
  refine ⟨⟨0,fun x => by have := lowBound k b hk x; omega⟩,?_⟩
  intro m
  have bd (x : {x : Low k // lowCost k b x ≤ m}) :
      (x.val.val.1:Int) ≤ m ∧ (x.val.val.2.size:Int) ≤ m := by
    have := x.property; have := lowBound k b hk x.val; omega
  apply ((intBox m).prod (rowsBox m)).emb (fun x =>
    (⟨_,(bd x).1⟩,⟨_,(bd x).2⟩))
  intro x y e
  exact Subtype.ext (Subtype.ext (Prod.ext
    (congrArg (fun z => z.1.val) e) (congrArg (fun z => z.2.val) e)))

abbrev High (k b : Nat) := {x : Nat × Nat × Rows //
  b < x.1 ∧ (2*(x.2.2.size:Int)+pent x.1+2*k*x.1)%14=10}
def highCost (k b : Nat) (x : High k b) : Int :=
  2*(x.val.2.2.size:Int)+pent x.val.1+2*k*x.val.1+
  14*((x.val.1:Int)-b)*x.val.2.1

theorem highBound (k b : Nat) (x : High k b) :
    (x.val.1:Int)+x.val.2.1+x.val.2.2.size ≤ highCost k b x := by
  have t := x.property.1
  have a := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 3*(x.val.1:Int)+1 by omega)
    (show 0 ≤ (x.val.1:Int) by omega)
  rw [Int.mul_one] at a
  have c := Int.mul_nonneg (show (0:Int) ≤ 2*k by omega) (show 0 ≤ (x.val.1:Int) by omega)
  have d := Int.mul_le_mul_of_nonneg_right (show 1 ≤ 14*((x.val.1:Int)-b) by omega)
    (show 0 ≤ (x.val.2.1:Int) by omega)
  rw [Int.one_mul] at d
  unfold highCost pent
  omega

theorem highProper (k b : Nat) : Proper (highCost k b) := by
  refine ⟨⟨0,fun x => by have := highBound k b x; omega⟩,?_⟩
  intro m
  have bd (x : {x : High k b // highCost k b x ≤ m}) :
      (x.val.val.1:Int) ≤ m ∧ (x.val.val.2.1:Int) ≤ m ∧ (x.val.val.2.2.size:Int) ≤ m := by
    have := x.property; have := highBound k b x.val; omega
  apply ((intBox m).prod ((intBox m).prod (rowsBox m))).emb (fun x =>
    (⟨_,(bd x).1⟩,⟨_,(bd x).2.1⟩,⟨_,(bd x).2.2⟩))
  intro x y e
  exact Subtype.ext (Subtype.ext (Prod.ext (congrArg (fun z => z.1.val) e)
    (Prod.ext (congrArg (fun z => z.2.1.val) e) (congrArg (fun z => z.2.2.val) e))))

theorem jacProper (b : Int) : Proper (jc b) := by
  refine ⟨⟨-7*b*(b+1)-7,?_⟩,?_⟩
  · intro j
    have := lower b j
    unfold budget at this
    rw [show -7*b*(b+1) = -(7*b*(b+1)) by grind]; omega
  · intro m
    apply finiteInt (b-budget b m) (b+budget b m)
    intro j h
    have e := linear b j
    unfold budget at *
    omega

abbrev Tail (k b : Nat) := Sum (Low k) (High k b)
def rest (k b : Nat) : Tail k b → Int := Sum.elim (lowCost k b) (highCost k b)
def sign (k b : Nat) : Tail k b → Bool := Sum.elim (fun _ => false) (fun x => color x.val.1)
abbrev node (k b : Nat) : Packet where
  Obj := Int × Tail k b
  wt x := jc b x.1+rest k b x.2
  sign x := xor (color x.1) (sign k b x.2)
  ch _ := 0

theorem finite (k b : Nat) (hk : k ≤ 2) : Proper (node k b).wt :=
  (jacProper b).add ((lowProper k b hk).union (highProper k b))

def cancel (k b : Nat) : (node k b).Cancel where
  mate x := (Evaluation.reflection b x.1,x.2)
  back := by
    rintro ⟨j,t⟩
    change (Evaluation.reflection b (Evaluation.reflection b j),t) = (j,t)
    unfold Evaluation.reflection
    congr 1; omega
  flip := by
    rintro ⟨j,t⟩
    have e : color (Evaluation.reflection b j) = !(color j) := by
      unfold Evaluation.reflection color
      apply Bool.eq_iff_iff.mpr; simp; omega
    change xor (color (Evaluation.reflection b j)) (sign k b t) = !(xor (color j) (sign k b t))
    rw [e]; cases color j <;> cases sign k b t <;> rfl
  weight x := congrArg (fun u => u+rest k b x.2) (reflectCost b x.1)
  charge _ := rfl
end Seven.Rays
#print axioms Seven.Rays.finite
#print axioms Seven.Rays.cancel
