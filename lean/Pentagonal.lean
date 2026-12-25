import Stairs
namespace Seven.Pentagonal
open Jacobi

-- A positive integer can label exactly one factor at J(q²;q³).
inductive Factor where
  | pos (i : Nat)
  | neg (i : Nat)
  | zero (i : Nat)
def part : Factor → Nat
  | .pos i => 3*i+2
  | .neg i => 3*i+1
  | .zero i => 3*i+3
def classify (n : Nat) : Factor :=
  if n%3=2 then .pos (n/3) else if n%3=1 then .neg (n/3) else .zero (n/3-1)
theorem pos (f : Factor) : 0 < part f := by cases f <;> simp [part] <;> omega
theorem sectionPart (n : Nat) (h : 0 < n) : part (classify n) = n := by
  unfold classify; split <;> try split
  all_goals simp only [part]; omega
theorem classifyPart (f : Factor) : classify (part f) = f := by
  have inj (x y : Factor) (e : part x = part y) : x = y := by
    cases x <;> cases y <;> simp [part] at * <;> omega
  exact inj _ _ (sectionPart _ (pos f))

-- Doubled q-exponents after the substitution. Each term uses all three
-- factor families through the canonical staircase coordinates.
def exp (j : Int) (x : Sum (Term j) Unit) := 3*grade j x + 4*j
theorem exposed (j : Int) : exp j (.inr ()) = j*(3*j+1) := by
  change 3*(j*(j-1))+4*j = _
  grind

theorem residueWeight {j : Int} (t : Term j) :
    let s := Sets.insert t.box
    exp j (.inl t) =
      2*(3*(total s.pos.a s.pos.n:Int)+2*s.pos.n+
         (3*(total s.neg.a s.neg.n:Int)-2*s.neg.n)+3*Euler.distinctCost 1 t.ds) := by
  dsimp only [exp,grade,Sum.elim_inl]
  rw [Sets.fullWeight]
  have h := (Sets.insert t.box).charge
  omega

abbrev Pool := (j : Int) × Sum (Term j) Unit
def sign (p : Pool) := side p.1 p.2
def cost (p : Pool) := exp p.1 p.2
noncomputable def matchE : Match Pool sign where
  mate p := ⟨p.1,(matchJ p.1).mate p.2⟩
  back := by rintro ⟨j,x⟩; simp [Match.back]
  flip p := (matchJ p.1).flip p.2
theorem conservedE (p : Pool) : cost (matchE.mate p) = cost p := by
  change 3*grade p.1 ((matchJ _).mate p.2)+4*p.1 = _
  rw [conserved]
  rfl

noncomputable def atWeight (w : Int) :
    Match {x : Pool // cost x = 2*w} (fun x => sign x.val) where
  mate p := ⟨matchE.mate p.val,(conservedE p.val).trans p.property⟩
  back p := Subtype.ext (matchE.back p.val)
  flip p := matchE.flip p.val
end Seven.Pentagonal
#print axioms Seven.Pentagonal.atWeight
