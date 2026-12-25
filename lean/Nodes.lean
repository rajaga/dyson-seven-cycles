import Height
namespace Seven
def accum (b : Int → Int) : Nat → Int
  | 0 => 0
  | n+1 => accum b n + b n

def prim (b : Int → Int) : Int → Int
  | .ofNat n => accum b n
  | .negSucc n => -accum (fun k => b (-k-1)) (n+1)

theorem primStep (b : Int → Int) (i : Int) : prim b (i+1) = prim b i + b i := by
  cases i with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero => change 0 = -(0+b (-0-1)) + b (-1); simp; omega
    | succ n =>
      change -accum (fun k => b (-k-1)) (n+1) =
        -(accum (fun k => b (-k-1)) (n+1) + b (-↑(n+1 : Nat)-1)) + b (.negSucc (n+1))
      rw [show -↑(n+1 : Nat)-1 = Int.negSucc (n+1) by omega]
      omega

theorem constant (f : Int → Int) (e : ∀ i, f (i+1) = f i) (j : Int) : f j = f 0 := by
  have a : ∀ n : Nat, f n = f 0 ∧ f (-↑n) = f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have u := e (n:Int)
      have v := e (-↑(n+1 : Nat))
      rw [show -↑(n+1 : Nat)+1 = -(n:Int) by omega] at v
      exact ⟨u.trans ih.1,v.symm.trans ih.2⟩
  cases j with
  | ofNat n => exact (a n).1
  | negSucc n => exact (a (n+1)).2

structure Nodes where
  M : Int
  d : Nat
  b : Int → Int
  inc : ∀ i, b i < b (i+1)
  period : ∀ i, b (i+d) = b i + M
  H : Int
  lo : accum b d < H
  hi : H < accum b d + M

namespace Nodes
variable (u : Nodes)
def delta := u.H - accum u.b u.d
def potential (i : Int) := u.M * prim u.b i + u.delta * (u.b i - u.b 0)
def grid : Grid where
  M := u.M
  delta := u.delta
  pos := by unfold delta; have := u.lo; omega
  small := by unfold delta; have := u.hi; omega
  b := u.b
  inc := u.inc
  a := u.potential
  slope i := by
    unfold potential
    rw [primStep]
    grind

theorem window (i : Int) : prim u.b (i+u.d) - prim u.b i = accum u.b u.d + u.M*i := by
  let f := fun j : Int => prim u.b (j+u.d) - prim u.b j - u.M*j
  have he : ∀ j, f (j+1) = f j := by
    intro j
    unfold f
    rw [show j+1+↑u.d = j+↑u.d+1 by omega, primStep, primStep, u.period]
    grind
  have h := constant f he i
  unfold f at h
  rw [Int.zero_add,Int.mul_zero,show prim u.b 0 = 0 by rfl,
    show prim u.b (u.d:Int) = accum u.b u.d by rfl] at h
  omega

theorem translate (i : Int) :
    u.potential (i+u.d) = u.potential i + u.M * (u.H + u.M*i) := by
  have h := u.window i
  unfold potential delta
  rw [u.period,show prim u.b (i+u.d) = prim u.b i + (accum u.b u.d + u.M*i) by omega]
  grind

-- Twice the shift avoids any rational division for negative fold indices.
theorem fold (r n : Int) :
    2*(u.potential (r+u.d*n)-u.potential r) =
    u.M*(2*n*(u.H+u.M*r)+u.M*u.d*n*(n-1)) := by
  let f := fun j : Int => 2*(u.potential (r+u.d*j)-u.potential r) -
    u.M*(2*j*(u.H+u.M*r)+u.M*u.d*j*(j-1))
  have e : ∀ j, f (j+1) = f j := by
    intro j
    unfold f
    rw [show r+u.d*(j+1) = r+u.d*j+u.d by grind,u.translate]
    grind
  have h := constant f e n
  unfold f at h
  simp only [Int.mul_zero,Int.zero_mul,Int.add_zero,Int.sub_self] at h
  omega
end Nodes
end Seven
#print axioms Seven.Nodes.grid
#print axioms Seven.Nodes.fold
