import Cubic
namespace Seven.Gaussian.Cubic

def p1 : Params where
  u := cubic1
  i := 1
  origin := 1
  mod7 := rfl
  three := rfl
  h := by decide
  cap k h t := by
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> decide

def nodes1 (k : Int) : (family p1).LocalNode ((family p1).u.b k) := by
  change (family p1).LocalNode (cubic1Node k)
  unfold cubic1Node
  rw [Int.add_comm]
  split
  · exact (family p1).lift (zeroNode p1) _
  · split
    · exact (family p1).lift (oneNode p1) _
    · exact (family p1).lift (threeNode p1) _

noncomputable def fixed1 : Match P sign := ((family p1).theta nodes1).fixed
theorem conserve1 (x : P) :
    degree (fixed1.mate x) = degree x ∧ energy 1 0 (fixed1.mate x) = energy 1 0 x := by
  have e : degree (fixed1.mate x) - p1.origin = degree x - p1.origin :=
    (((family p1).theta nodes1).fixedCharge x).1
  exact ⟨by omega,(((family p1).theta nodes1).fixedCharge x).2⟩
#print axioms conserve1

def p2 : Params where
  u := cubic2
  i := 2
  origin := 1
  mod7 := rfl
  three := rfl
  h := by decide
  cap k h t := by
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> decide

def nodes2 (k : Int) : (family p2).LocalNode ((family p2).u.b k) := by
  change (family p2).LocalNode (cubic2Node k)
  unfold cubic2Node
  rw [Int.add_comm]
  split
  · exact (family p2).lift (zeroNode p2) _
  · split
    · exact (family p2).lift (oneNode p2) _
    · exact (family p2).lift (threeNode p2) _

noncomputable def fixed2 : Match P sign := ((family p2).theta nodes2).fixed
theorem conserve2 (x : P) :
    degree (fixed2.mate x) = degree x ∧ energy 2 0 (fixed2.mate x) = energy 2 0 x := by
  have e : degree (fixed2.mate x) - p2.origin = degree x - p2.origin :=
    (((family p2).theta nodes2).fixedCharge x).1
  exact ⟨by omega,(((family p2).theta nodes2).fixedCharge x).2⟩
#print axioms conserve2

def p3 : Params where
  u := cubic3
  i := 3
  origin := 0
  mod7 := rfl
  three := rfl
  h := by decide
  cap k h t := by
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> decide

def nodes3 (k : Int) : (family p3).LocalNode ((family p3).u.b k) := by
  change (family p3).LocalNode (cubic3Node k)
  unfold cubic3Node
  rw [Int.add_comm]
  split
  · exact (family p3).lift (zeroNode p3) _
  · split
    · rw [show 2 + 7*(k/3) = 3*p3.i + 7*(k/3-1) by change 2+7*(k/3) = 3*3 + 7*(k/3-1); omega]
      exact (family p3).lift (threeNode p3) _
    · exact (family p3).lift (oneNode p3) _

noncomputable def fixed3 : Match P sign := ((family p3).theta nodes3).fixed
theorem conserve3 (x : P) :
    degree (fixed3.mate x) = degree x ∧ energy 3 0 (fixed3.mate x) = energy 3 0 x := by
  have e : degree (fixed3.mate x) - p3.origin = degree x - p3.origin :=
    (((family p3).theta nodes3).fixedCharge x).1
  exact ⟨by omega,(((family p3).theta nodes3).fixedCharge x).2⟩
#print axioms conserve3
end Seven.Gaussian.Cubic
