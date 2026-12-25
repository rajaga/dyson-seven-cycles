import Std
namespace Seven

-- a is the scaled potential M * alpha. The argument of b is the charge.
structure Grid where
  M : Int
  delta : Int
  pos : 0 < delta
  small : delta < M
  b : Int → Int
  inc : ∀ i, b i < b (i+1)
  a : Int → Int
  slope : ∀ i, a (i+1) - a i =
    M * b i + delta * (b (i+1) - b i)

namespace Grid
variable (g : Grid)
def eps := min g.delta (g.M - g.delta)
def cost (r l : Int) := g.a l - g.M * g.b r * l

theorem epsPos : 0 < g.eps := by
  unfold eps
  have := g.pos
  have := g.small
  omega

theorem mono (x y : Int) (h : x ≤ y) : g.b x ≤ g.b y := by
  suffices ∀ n : Nat, g.b x ≤ g.b (x+n) by
    simpa only [show x+↑(y-x).toNat = y by omega] using this (y-x).toNat
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have := g.inc (x+n)
    rw [show x+↑(n+1 : Nat) = x+n+1 by omega]
    omega

theorem gap (r i : Int) :
    (r ≤ i → g.cost r i + g.eps ≤ g.cost r (i+1)) ∧
    (i < r → g.cost r (i+1) + g.eps ≤ g.cost r i) := by
  have hp := g.pos
  have hs := g.small
  have hi := g.inc i
  have h := g.slope i
  unfold cost eps
  rw [Int.mul_add (g.M * g.b r),Int.mul_one]
  constructor
  · intro hr
    have hm := Int.mul_le_mul_of_nonneg_left (g.mono r i hr) (show 0 ≤ g.M by omega)
    have hd := Int.mul_le_mul_of_nonneg_left (show 1 ≤ g.b (i+1)-g.b i by omega)
      (show 0 ≤ g.delta by omega)
    rw [Int.mul_one] at hd
    omega
  · intro hr
    have hm := Int.mul_le_mul_of_nonneg_left (g.mono (i+1) r (by omega)) (show 0 ≤ g.M by omega)
    have hd := Int.mul_le_mul_of_nonneg_left (show 1 ≤ g.b (i+1)-g.b i by omega)
      (show 0 ≤ g.M-g.delta by omega)
    rw [Int.mul_one,Int.sub_mul,Int.mul_sub g.M] at hd
    omega

theorem distance (r : Int) (n : Nat) :
    g.cost r r + g.eps*n ≤ g.cost r (r+n) ∧
    g.cost r r + g.eps*n ≤ g.cost r (r-n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u := (g.gap r (r+n)).1 (by omega)
    have v := (g.gap r (r-n-1)).2 (by omega)
    rw [show r-↑n-1+1 = r-↑n by omega] at v
    rw [show (↑(n+1 : Nat) : Int) = ↑n+1 by omega, Int.mul_add, Int.mul_one,
      ← Int.add_assoc r, ← Int.sub_sub]
    omega

theorem strict (r l : Int) (ne : l ≠ r) : g.cost r r + g.eps ≤ g.cost r l := by
  have he := g.epsPos
  by_cases h : r < l
  · have u := (g.distance r (l-r).toNat).1
    rw [show r+↑(l-r).toNat = l by omega] at u
    have t := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ ↑(l-r).toNat by omega)
      (show 0 ≤ g.eps by omega)
    rw [Int.mul_one] at t
    omega
  · have u := (g.distance r (r-l).toNat).2
    rw [show r-↑(r-l).toNat = l by omega] at u
    have t := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ ↑(r-l).toNat by omega)
      (show 0 ≤ g.eps by omega)
    rw [Int.mul_one] at t
    omega

theorem lower (r l w v : Int) (ne : l ≠ r)
    (node : w-g.M*g.b r*r = v-g.M*g.b r*l) :
    v-g.a l + g.eps ≤ w-g.a r := by
  have h := g.strict r l ne
  unfold cost at h
  omega

end Grid
end Seven
#print axioms Seven.Grid.lower
