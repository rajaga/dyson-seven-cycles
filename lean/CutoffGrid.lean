import FourAction
namespace Seven.Reduction.FourAction
open Packet Gaussian
variable {p : Packet} {k : Nat}
noncomputable def localAt (a : FourAction k p) (g : GridData k) (b : Int)
    (c : Cancel (p.eval (14*b))) : (a.asFamily g).LocalNode b where
  mate := c.mate
  back := c.back
  flip := c.flip
  wt x := congrArg (·+adjust k b) (c.weight x)

noncomputable def interpolate (a : FourAction k p) (g : GridData k)
    (nodes : ∀ i, (a.asFamily g).LocalNode (g.u.b i)) : Cancel p := by
  let f := a.asFamily g
  let t := f.theta nodes
  refine ⟨t.fixed,?_,?_⟩
  · intro x
    have h : total k p 0 (t.fixed.mate x) = total k p 0 x := (t.fixedCharge x).2
    unfold total at h; simp at h; exact h
  · intro x; exact (t.fixedCharge x).1

def grid0 : GridData 0 where
  u := cutoff0
  m := rfl
  d := rfl
  H := rfl
  bounded := by
    intro i h t
    change i < ((4:Nat):Int) at t
    rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with rfl|rfl|rfl|rfl <;> decide

noncomputable def interp0 (a : FourAction 0 p)
    (n0 : Cancel (p.eval (14*0))) (n1 : Cancel (p.eval (14*1)))
    (n2 : Cancel (p.eval (14*2))) (n3 : Cancel (p.eval (14*3))) : Cancel p := by
  apply a.interpolate grid0
  intro i
  change (a.asFamily grid0).LocalNode (cutoff0Node i)
  unfold cutoff0Node
  rw [Int.add_comm]
  split
  · exact (a.asFamily grid0).lift (a.localAt _ 0 n0) _
  split
  · exact (a.asFamily grid0).lift (a.localAt _ 1 n1) _
  split
  · exact (a.asFamily grid0).lift (a.localAt _ 2 n2) _
  · exact (a.asFamily grid0).lift (a.localAt _ 3 n3) _

def grid1 : GridData 1 where
  u := cutoff1
  m := rfl
  d := rfl
  H := rfl
  bounded := by
    intro i h t
    change i < ((4:Nat):Int) at t
    rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with rfl|rfl|rfl|rfl <;> decide

noncomputable def interp1 (a : FourAction 1 p)
    (n0 : Cancel (p.eval (14*0))) (n1 : Cancel (p.eval (14*1)))
    (n2 : Cancel (p.eval (14*2))) (n3 : Cancel (p.eval (14*3))) : Cancel p := by
  apply a.interpolate grid1
  intro i
  change (a.asFamily grid1).LocalNode (cutoff1Node i)
  unfold cutoff1Node
  rw [Int.add_comm]
  split
  · exact (a.asFamily grid1).lift (a.localAt _ 0 n0) _
  split
  · exact (a.asFamily grid1).lift (a.localAt _ 1 n1) _
  split
  · exact (a.asFamily grid1).lift (a.localAt _ 2 n2) _
  · exact (a.asFamily grid1).lift (a.localAt _ 3 n3) _

def grid2 : GridData 2 where
  u := cutoff2
  m := rfl
  d := rfl
  H := rfl
  bounded := by
    intro i h t
    change i < ((4:Nat):Int) at t
    rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with rfl|rfl|rfl|rfl <;> decide

noncomputable def interp2 (a : FourAction 2 p)
    (n0 : Cancel (p.eval (14*0))) (n1 : Cancel (p.eval (14*1)))
    (n2 : Cancel (p.eval (14*2))) (n3 : Cancel (p.eval (14*5))) : Cancel p := by
  apply a.interpolate grid2
  intro i
  change (a.asFamily grid2).LocalNode (cutoff2Node i)
  unfold cutoff2Node
  rw [Int.add_comm]
  split
  · exact (a.asFamily grid2).lift (a.localAt _ 0 n0) _
  split
  · exact (a.asFamily grid2).lift (a.localAt _ 1 n1) _
  split
  · exact (a.asFamily grid2).lift (a.localAt _ 2 n2) _
  · exact (a.asFamily grid2).lift (a.localAt _ 5 n3) _
end Seven.Reduction.FourAction
