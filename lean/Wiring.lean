import Paths
namespace Seven.Wiring

-- Slots are A, B or C. Canonical words retain the z index and both multiplicities.
inductive Letter where | A | B | C
open Letter
abbrev Key := Nat × Nat × Nat
abbrev Terms := List (Bool × Key)
def expand (s : Bool) (j : Nat) : List Letter → Terms
  | [] => [(s,j,0,0)]
  | A::w => (expand s j w).map (fun (h,t,a,b) => (h,t,a+1,b))
  | B::w => (expand s j w).map (fun (h,t,a,b) => (h,t,a,b+1))
  | C::w =>
    (expand s j w).map (fun (h,t,a,b) => (h,t,a,b+1)) ++
    (expand s j w).map (fun (h,t,a,b) => (h,t,a+1,b))

def copies (n : Nat) (s : Bool) (j : Nat) (w : List Letter) :=
  (List.replicate n (expand s j w)).flatten

-- T minus its Euler combination, ordered by target occurrence and then row.
def first : Terms :=
  expand false 5 [C,C] ++ expand true 5 [A,A] ++ copies 2 true 3 [B] ++
  copies 3 false 4 [A] ++ expand true 1 [C] ++
  expand true 2 [C] ++ expand false 1 [B] ++ expand false 0 [B] ++ expand true 4 [A] ++
  expand true 4 [C] ++ expand false 3 [B] ++ expand false 2 [C] ++ expand true 6 [A] ++
  expand true 5 [B,C] ++ expand false 4 [B] ++ expand false 3 [B] ++ expand true 0 [B] ++
  expand false 6 [A] ++ expand true 5 [A,B] ++ expand true 4 [A] ++ expand false 1 [A]

def second : Terms :=
  expand false 5 [B,B] ++ expand true 5 [A,A] ++ copies 3 true 3 [B] ++
  expand false 4 [A] ++ copies 2 false 1 [C] ++
  expand true 1 [C] ++ expand false 0 [B] ++ expand false 6 [A] ++ expand true 3 [A] ++
  expand false 3 [C] ++ expand true 2 [C] ++ expand true 1 [C] ++ expand false 5 [C,A] ++
  expand true 4 [C] ++ expand false 3 [B] ++ expand false 2 [C] ++ expand true 6 [A] ++
  expand true 5 [B,C] ++ expand false 4 [B] ++ expand false 3 [B] ++ expand true 0 [B]

structure Wire (ts : Terms) where
  next : Fin ts.length → Fin ts.length
  back : ∀ i, next (next i) = i
  same : ∀ i, (ts.get (next i)).2 = (ts.get i).2
  opp : ∀ i, (ts.get (next i)).1 = !(ts.get i).1

-- Objects within a canonical word are carried unchanged.
def Wire.lift {ts : Terms} (w : Wire ts) (P : Key → Type) (s : (k : Key) → P k → Bool) :
    Match ((i : Fin ts.length) × P (ts.get i).2)
      (fun p => xor (ts.get p.1).1 (s _ p.2)) where
  mate p := ⟨w.next p.1,(w.same p.1).symm ▸ p.2⟩
  back := by
    rintro ⟨i,x⟩
    apply Sigma.ext (w.back i)
    simp
  flip := by
    rintro ⟨i,x⟩
    simp only [w.opp]
    have aux (k l : Key) (e : k = l) (y : P k) : s l (e ▸ y) = s k y := by
      subst l
      rfl
    rw [aux]
    cases (ts.get i).1 <;> cases s (ts.get i).2 x <;> rfl

def firstMap (i : Fin 32) : Fin 32 :=
  ([23,24,29,4,3,19,26,16,18,30,14,31,20,21,10,27,7,25,8,5,12,13,28,0,1,17,6,15,22,2,9,11] : List (Fin 32)).get i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def firstWire : Wire first where
  next := firstMap
  back := by change ∀ i : Fin 32, firstMap (firstMap i) = i; decide
  same := by decide
  opp := by decide
#print axioms firstWire
def secondMap (i : Fin 34) : Fin 34 :=
  ([29,22,15,25,32,24,10,11,19,20,6,7,33,28,16,2,14,26,27,8,9,30,1,31,5,3,17,18,13,0,21,23,4,12] : List (Fin 34)).get i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def secondWire : Wire second where
  next := secondMap
  back := by change ∀ i : Fin 34, secondMap (secondMap i) = i; decide
  same := by decide
  opp := by decide
#print axioms secondWire
#print axioms Wire.lift
end Seven.Wiring
