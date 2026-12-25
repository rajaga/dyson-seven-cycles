import Gaussian
namespace Seven.Gaussian

-- A normalized theta product with d moving factors. Static factors do not
-- contribute to charge. H includes 7 times the chosen origin.
structure Family (A : Type) where
  u : Nodes
  M : u.M = 7
  dpos : 0 < u.d
  col : A → Bool
  l : A → Int
  e : Int → A → Int
  proper : ∀ b, Proper (e b)
  low : Int
  floor : ∀ x, low ≤ e 0 x
  affine : ∀ b x, e b x = e 0 x -14*b*l x + u.d*b*(7+b)-2*b*u.H
  up : Int → A → A
  undo : ∀ h x, up (-h) (up h x) = x
  raise : ∀ h x, l (up h x) = l x + u.d*h
  translate : ∀ b h x, e b (up h x) = e (b-7*h) x
  parity : ∀ h x, col (up h x) = xor (decide ((u.d*h)%2=1)) (col x)
  cap : Int
  bounded : ∀ i : Int, 0 ≤ i → i < u.d → u.potential i ≤ cap

namespace Family
variable {A : Type} (f : Family A)

theorem lower (x : A) :
    f.low-2*f.cap ≤ f.e 0 x - 2*f.u.potential (f.l x) := by
  let n := f.l x / (f.u.d:Int)
  let i := f.l x % (f.u.d:Int)
  have hd : (0:Int) < f.u.d := by have := f.dpos; omega
  have m : 0 ≤ i := Int.emod_nonneg _ (by omega)
  have t : i < f.u.d := Int.emod_lt_of_pos _ hd
  have h : i + f.u.d*n = f.l x := Int.emod_add_mul_ediv _ _
  let y := f.up (-n) x
  have hy : f.l y = i := by
    unfold y
    rw [f.raise,Int.mul_neg]; omega
  have k : f.e 0 x = f.e (-7*n) y := by
    unfold y
    rw [f.translate,show -7*n - 7*(-n) = 0 by grind]
  rw [f.affine (-7*n) y,hy] at k
  have a := f.u.fold i n
  rw [h,f.M] at a
  have z : f.e 0 x - 2*f.u.potential (f.l x) = f.e 0 y - 2*f.u.potential i := by
    grind
  have := f.floor y
  have := f.bounded i m t
  omega

structure LocalNode (b : Int) where
  mate : A → A
  back : ∀ x, mate (mate x) = x
  flip : ∀ x, f.col (mate x) = !(f.col x)
  wt : ∀ x, f.e b (mate x) = f.e b x

def lift {b : Int} (m : f.LocalNode b) (h : Int) : f.LocalNode (b+7*h) where
  mate x := f.up h (m.mate (f.up (-h) x))
  back x := by
    rw [f.undo,m.back]
    simpa using f.undo (-h) x
  flip x := by
    rw [f.parity,m.flip,f.parity]
    have e : decide (((f.u.d:Int)*(-h))%2=1) = decide (((f.u.d:Int)*h)%2=1) := by
      rw [Int.mul_neg]; simp
    rw [e]
    cases decide (((f.u.d:Int)*h)%2=1) <;> cases f.col x <;> rfl
  wt x := by
    rw [f.translate,show b+7*h-7*h = b by omega,m.wt,f.translate,show b-7*(-h) = b+7*h by omega]

def theta (nodes : ∀ i : Int, f.LocalNode (f.u.b i)) : Theta A where
  sign := f.col
  grid := f.u.grid
  seven := f.M
  l := f.l
  w := f.e 0
  floor := f.low-2*f.cap
  bound := f.lower
  move r := (nodes r).mate
  flip r := (nodes r).flip
  back r := (nodes r).back
  balance r x := by
    have e := (nodes r).wt x
    rw [f.affine,f.affine (f.u.b r) x] at e
    change f.e 0 _ - 14*f.u.b r*f.l _ = f.e 0 x -14*f.u.b r*f.l x
    omega
  finite r w := by
    let b := f.u.b r
    have h : (fun x => f.e 0 x -14*b*f.l x) =
        (fun x => f.e b x + (2*b*f.u.H - f.u.d*b*(7+b))) := by
      funext x
      rw [f.affine b x]
      omega
    apply Proper.slice
    change Proper (fun x => f.e 0 x -14*b*f.l x)
    rw [h]
    exact (f.proper b).offset _

theorem conserve (nodes : ∀ i, f.LocalNode (f.u.b i)) (b : Int) (x : A) :
    f.e b ((f.theta nodes).fixed.mate x) = f.e b x := by
  have h : f.l ((f.theta nodes).fixed.mate x) = f.l x ∧
      f.e 0 ((f.theta nodes).fixed.mate x) = f.e 0 x := (f.theta nodes).fixedCharge x
  rw [f.affine b _,f.affine b x,h.1,h.2]
end Family
end Seven.Gaussian
