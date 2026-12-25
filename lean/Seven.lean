import Std

namespace Seven

theorem integral (a b d : Int) :
    (∃ x y : Int, 3*x+y = a+d ∧ -x+2*y = b-d) ↔
    7 ∣ 3*a+2*b+d := by
  constructor
  · rintro ⟨x,y,h,k⟩
    exact ⟨x+y, by omega⟩
  · rintro ⟨c,h⟩
    exact ⟨3*c-a-b,a+b-2*c,by omega,by omega⟩

theorem rows (A B C u v w x y z t : Int) (h : C = A+B) :
    let r1 := C*v-B*u-A*t+A*x
    let r2 := C*w-B*v-B*u+A*y
    let r3 := x-w-v+A*z
    let r4 := C*y-B*x-C*w+A*t
    let r5 := C*z-y-x+u
    let r6 := t-B*z-y+v
    ((-C^2+A^2)*z+2*B*x-3*A*y+C*v = -r2-r4-B*r5+A*r6) ∧
    ((-B^2+A^2)*z+3*B*x-A*y-2*C*v = -r1+C*r3-r4-B*r5) := by
  subst C
  dsimp
  constructor <;> grind

structure Chart (P S : Type) where
  rank : P → Fin 7
  seed : P → S
  entry : S → Fin 7 → P
  residue : ∀ s i, rank (entry s i) = i
  recover : ∀ s i, seed (entry s i) = s
  cover : ∀ p, entry (seed p) (rank p) = p

namespace Chart
variable {P S : Type} (c : Chart P S)
def advance (p : P) (k : Nat) : P :=
  c.entry (c.seed p) ⟨((c.rank p).val + k) % 7, by omega⟩

theorem compose (p : P) (m n : Nat) :
    c.advance (c.advance p m) n = c.advance p (m+n) := by
  unfold advance
  rw [c.recover]
  congr 1
  apply Fin.ext
  simp only [c.residue]
  omega

theorem exactPeriod (p : P) (k : Nat) :
    c.advance p k = p ↔ 7 ∣ k := by
  constructor
  · intro h
    have e := congrArg c.rank h
    unfold advance at e
    rw [c.residue] at e
    have := congrArg Fin.val e
    simp only at this
    omega
  · intro h
    unfold advance
    have e : (⟨((c.rank p).val+k)%7,by omega⟩ : Fin 7) = c.rank p :=
      Fin.ext (by simp only; omega)
    rw [e,c.cover]
def walk (p : P) : Nat → P
  | 0 => p
  | k+1 => c.advance (walk p k) 1

theorem iterate (p : P) (k : Nat) : c.walk p k = c.advance p k := by
  induction k with
  | zero =>
    rw [walk]
    exact ((c.exactPeriod p 0).mpr (by decide)).symm
  | succ k ih =>
    rw [walk, ih, c.compose]

theorem returns (p : P) (k : Nat) : c.walk p k = p ↔ 7 ∣ k := by
  rw [c.iterate, c.exactPeriod]

theorem rankStep (p : P) :
    (c.rank (c.advance p 1)).val = ((c.rank p).val+1)%7 := by
  unfold advance
  rw [c.residue]

end Chart
end Seven
#print axioms Seven.integral
#print axioms Seven.rows
#print axioms Seven.Chart.compose
#print axioms Seven.Chart.exactPeriod
#print axioms Seven.Chart.iterate
#print axioms Seven.Chart.returns
#print axioms Seven.Chart.rankStep
