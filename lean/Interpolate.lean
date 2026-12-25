import Local
import Nodes
namespace Seven

-- A supported anchor slice i has anchor charge r i and original weight w i.
-- K i lists the other supported charges at the node after literal folding.
structure Samples (I : Type) where
  u : Nodes
  r : I → Int
  w : I → Int
  floor : Int
  bound : ∀ i, floor ≤ w i - u.potential (r i)
  obj : I → Type
  sign : (i : I) → obj i → Bool
  slices : ∀ i, Listed (obj i)
  K : I → Type
  dest : (i : I) → K i → I
  n : (i : I) → K i → Int
  l : (i : I) → K i → Int
  translated : ∀ i k, l i k = r (dest i k) + u.d*n i k
  different : ∀ i k, l i k ≠ r i
  unique : ∀ i j k, l i j = l i k → j = k
  v : (i : I) → K i → Int
  atNode : ∀ i k, w i - u.M*u.b (r i)*r i = v i k - u.M*u.b (r i)*l i k
  shifts : ∀ i k, 2*(v i k - w (dest i k)) =
    u.M*(2*n i k*(u.H+u.M*r (dest i k))+u.M*u.d*n i k*(n i k-1))
  node : ∀ i, Match (Sum (obj i) ((k : K i) × obj (dest i k)))
    (Sum.elim (sign i) (fun p => xor (decide ((u.d*n i p.1)%2=1)) (sign (dest i p.1) p.2)))

namespace Samples
variable {I : Type} (s : Samples I)
theorem preserve (i : I) (k : s.K i) : s.v i k - s.u.potential (s.l i k) =
    s.w (s.dest i k) - s.u.potential (s.r (s.dest i k)) := by
  rw [s.translated]
  have h := s.u.fold (s.r (s.dest i k)) (s.n i k)
  have e := s.shifts i k
  omega

def model : Folded I where
  g := s.u.grid
  r := s.r
  w := s.w
  floor := s.floor
  bound := s.bound
  obj := s.obj
  sign := s.sign
  K := s.K
  dest := s.dest
  l := s.l
  different := s.different
  v := s.v
  atNode := s.atNode
  folded := s.preserve
  twist i k := decide ((s.u.d*s.n i k)%2=1)
  node := s.node
  finite i := s.u.grid.localNode (s.r i) (s.w i) s.floor (s.l i) (s.v i)
    (s.unique i) (s.atNode i)
    (fun k => Int.le_trans (s.bound (s.dest i k)) (Int.le_of_eq (s.preserve i k).symm))
    (s.slices i) (fun k => s.slices (s.dest i k))

noncomputable def interpolate (i : I) : Match (s.obj i) (s.sign i) := s.model.anchors i

theorem depth {i : I} {n : Nat} (h : s.model.Branch i n) :
    (n:Int) ≤ (s.w i-s.u.potential (s.r i)-s.floor) /
      min s.u.delta (s.u.M-s.u.delta) := s.model.depth h
end Samples
end Seven
#print axioms Seven.Samples.interpolate
#print axioms Seven.Samples.depth
