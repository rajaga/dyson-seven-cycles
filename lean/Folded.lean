import Descent
import Height
namespace Seven

-- I indexes supported anchor slices. K enumerates the other charges of a node.
structure Folded (I : Type) where
  g : Grid
  r : I → Int
  w : I → Int
  floor : Int
  bound : ∀ i, floor ≤ w i - g.a (r i)
  obj : I → Type
  sign : (i : I) → obj i → Bool
  K : I → Type
  dest : (i : I) → K i → I
  l : (i : I) → K i → Int
  different : ∀ i k, l i k ≠ r i
  v : (i : I) → K i → Int
  atNode : ∀ i k, w i - g.M*g.b (r i)*r i = v i k - g.M*g.b (r i)*l i k
  folded : ∀ i k, v i k - g.a (l i k) = w (dest i k) - g.a (r (dest i k))
  twist : (i : I) → K i → Bool
  node : ∀ i, Match (Sum (obj i) ((k : K i) × obj (dest i k)))
    (Sum.elim (sign i) (fun p => xor (twist i p.1) (sign (dest i p.1) p.2)))
  finite : ∀ i, ∃ xs : List (Sum (obj i) ((k : K i) × obj (dest i k))), ∀ a, a ∈ xs

namespace Folded
variable {I : Type} (f : Folded I)
def h (i : I) := f.w i - f.g.a (f.r i)
theorem drop (i : I) (k : f.K i) :
    f.h (f.dest i k) + f.g.eps ≤ f.h i := by
  have e := f.g.lower _ _ _ _ (f.different i k) (f.atNode i k)
  rw [f.folded i k] at e
  exact e

def system : Descent I where
  obj := f.obj
  sign := f.sign
  height i := (f.h i - f.floor).toNat
  other := f.K
  target := f.dest
  lower i k := by
    have e := f.drop i k
    have p := f.g.epsPos
    have b : f.floor ≤ f.h (f.dest i k) := f.bound _
    omega
  twist := f.twist
  node := f.node
  finite := f.finite

noncomputable def anchors (i : I) : Match (f.obj i) (f.sign i) := f.system.solve i

inductive Branch : I → Nat → Prop
  | halt (i) : Branch i 0
  | call (i) (k : f.K i) {n} : Branch (f.dest i k) n → Branch i (n+1)

theorem budget {i n} (p : f.Branch i n) :
    f.floor + (n:Int)*f.g.eps ≤ f.h i := by
  induction p with
  | halt i => simpa [h] using f.bound i
  | call i k p ih =>
    have e := f.drop i k
    rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem depth {i n} (p : f.Branch i n) :
    (n:Int) ≤ (f.h i - f.floor) / f.g.eps := by
  apply (Int.le_ediv_iff_mul_le f.g.epsPos).mpr
  have := f.budget p
  omega

end Folded
end Seven
#print axioms Seven.Folded.anchors
#print axioms Seven.Folded.depth
