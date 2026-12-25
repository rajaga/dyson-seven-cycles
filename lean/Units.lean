import BitsEuler
import Complement
namespace Seven.Bit
open Jacobi

structure UnitPair (A : Type) where
  w : A → Nat
  s : A → Bool
  f : A → A
  z : A
  back : ∀ x, f (f x) = x
  same : ∀ x, w (f x) = w x
  flip : ∀ x, w x ≠ 0 → s (f x) = !(s x)
  unit : w z = 0
  positive : s z = false
  only : ∀ x, w x = 0 → x = z

namespace UnitPair
variable {A B : Type}

def prod (p : UnitPair A) (q : UnitPair B) : UnitPair (A × B) where
  w x := p.w x.1+q.w x.2
  s x := xor (p.s x.1) (q.s x.2)
  f x := if p.w x.1 = 0 then (x.1,q.f x.2) else (p.f x.1,x.2)
  z := (p.z,q.z)
  back := by
    rintro ⟨a,b⟩
    by_cases h : p.w a = 0 <;> simp [h,p.same,p.back,q.back]
  same := by
    rintro ⟨a,b⟩
    by_cases h : p.w a = 0 <;> simp [h,p.same,q.same]
  flip := by
    rintro ⟨a,b⟩ e
    change p.w a+q.w b ≠ 0 at e
    by_cases h : p.w a = 0
    · simp only [ite_eq_left h,q.flip b (by omega)]
      cases p.s a <;> cases q.s b <;> rfl
    · simp only [ite_eq_right h,p.flip a h]
      cases p.s a <;> cases q.s b <;> rfl
  unit := by simp [p.unit,q.unit]
  positive := by simp [p.positive,q.positive]
  only := by
    rintro ⟨a,b⟩ e
    change p.w a+q.w b = 0 at e
    rw [p.only a (by omega),q.only b (by omega)]

abbrev obj (p : UnitPair A) : Packet :=
  ⟨A,p.s,fun x => 14*(p.w x:Int),fun _ => 0⟩

def rel (p : UnitPair A) : Packet.Rel p.obj Packet.one where
  mate := fun
    | .inl x => if p.w x = 0 then .inr () else .inl (p.f x)
    | .inr _ => .inl p.z
  back := by
    rintro (x|u)
    · by_cases h : p.w x = 0
      · rw [p.only x h]; simp [p.unit]
      · simp [h,p.same,p.back]
    · simp [p.unit]
  flip := by
    rintro (x|u)
    · by_cases h : p.w x = 0
      · rw [p.only x h]; simp [p.unit,p.positive,Packet.neg,Packet.one]
      · simp [h,p.flip x h]
    · simp [p.positive,Packet.neg,Packet.one]
  weight := by
    rintro (x|u)
    · by_cases h : p.w x = 0 <;> simp [h,p.same,Packet.neg,Packet.one]
    · simp [p.unit,Packet.neg,Packet.one]
  charge := by
    rintro (x|u)
    · by_cases h : p.w x = 0 <;> simp [h,Packet.neg,Packet.one]
    · rfl

end UnitPair

noncomputable def single : UnitPair Contents :=
  ⟨costE,signE,turnE,blank,backE,wtE,flipE,blankCost,blankSign,emptyUnique⟩

abbrev Triple := Contents × Contents × Contents
noncomputable def three : UnitPair Triple := single.prod (single.prod single)

abbrev Factors (b : Nat) := Pair b × Strict 0 × Rows × Rows × Rows

noncomputable def normalize {b : Nat} (p : Factors b) : Triple :=
  let t := flatten b p.1
  ((down t.1,p.2.2.1),(t.2,p.2.2.2.1),(p.2.1,p.2.2.2.2))

noncomputable def denormalize (b : Nat) (x : Triple) : Factors b :=
  (inflate b (up x.1.1,x.2.1.1),x.2.2.1,x.1.2,x.2.1.2,x.2.2.2)

theorem normBack {b : Nat} (p : Factors b) : denormalize b (normalize p) = p := by
  simp only [denormalize,normalize,upDown]
  have e : ((flatten b p.1).1,(flatten b p.1).2) = flatten b p.1 := rfl
  rw [e,left]
theorem backNorm (b : Nat) (x : Triple) : normalize (denormalize b x) = x := by
  simp only [denormalize,normalize,right,downUp]

def signD {b : Nat} (p : Factors b) := decide ((count p.1+b+p.2.1.n)%2=1)
def residual {b : Nat} (p : Factors b) : Nat :=
  size p.2.1 + p.2.2.1.size+p.2.2.2.1.size+p.2.2.2.2.size
def costD (k : Int) {b : Nat} (p : Factors b) :=
  Shift.pent b + 2*k*b + 14*(exponent p.1 + residual p)

theorem normCost (k : Int) {b : Nat} (p : Factors b) :
    costD k p = 2*Shift.eta k b + 14*(three.w (normalize p):Int) := by
  have e := etaCost k b p.1
  rw [atZero,upCost] at e
  have h (g : Gap 0) : size (down g) = total g.s.a g.s.n := by
    have t := upCost (down g)
    rw [upDown] at t
    exact t.symm
  simp only [costD,three,UnitPair.prod,single,costE,normalize,h,residual,Int.natCast_add]
  unfold size
  simp only [Int.natCast_add]
  omega

theorem normSign {b : Nat} (p : Factors b) : signD p = three.s (normalize p) := by
  have h := (complementLaw b p.1).2
  unfold count at h
  simp only [signD,count,three,UnitPair.prod,single,signE,normalize,down]
  have add (a b : Nat) : xor (decide (a%2=1)) (decide (b%2=1)) = decide ((a+b)%2=1) := by
    by_cases x : a%2=1 <;> by_cases y : b%2=1 <;> simp [x,y] <;> omega
  rw [add,add]
  refine congrArg (fun n : Nat => decide (n = 1)) (show (p.1.1.s.n+p.1.2.n+b+p.2.1.n)%2 =
    ((flatten b p.1).1.s.n+((flatten b p.1).2.n+p.2.1.n))%2 from ?_)
  rw [← Nat.add_assoc (flatten b p.1).1.s.n, Nat.add_mod _ p.2.1.n,
    Nat.add_mod ((flatten b p.1).1.s.n + (flatten b p.1).2.n) p.2.1.n,h]
end Seven.Bit
#print axioms Seven.Bit.normCost
#print axioms Seven.Bit.normSign
