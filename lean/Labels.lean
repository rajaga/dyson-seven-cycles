import Std
namespace Seven.Labels

-- Signed Laurent monomials in q,X,Y,Z. The zero case is a cancelled factor.
structure Word where
  s : Int
  w : Int
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def O : Word := ⟨0,0,0,0,0⟩
def U : Word := ⟨1,0,0,0,0⟩
def X : Word := ⟨1,0,1,0,0⟩
def Y : Word := ⟨1,0,0,1,0⟩
def Z : Word := ⟨1,0,0,0,1⟩
def q (k : Int) : Word := ⟨1,k,0,0,0⟩
instance : Mul Word where
  mul a b := if a.s*b.s = 0 then O else ⟨a.s*b.s,a.w+b.w,a.x+b.x,a.y+b.y,a.z+b.z⟩
instance : Neg Word where
  neg a := {a with s := -a.s}
def inv (a : Word) : Word := ⟨a.s,-a.w,-a.x,-a.y,-a.z⟩
def sq (a : Word) := a*a
def cube (a : Word) := a*a*a
def A := cube X*Y
def B := X*cube Z
def C := cube Y*Z
def g (a : Int) := a*(7-a)/2
def J (a : Int) : Word :=
  let j := a%7
  let v := if j=0 then O else if j=1 ∨ j=6 then X else if j=2 ∨ j=5 then Y else Z
  q (g a) * (if a/7%2=0 then v else -v)
def quartic (r t : Int) := q (r*r-2*g t)*J (t+r)*J (t-r)

theorem quarticNodes :
    [quartic 0 0,quartic 1 0,quartic 2 0] = [O,-sq X,-sq Y] ∧
    [quartic 0 1,quartic 1 1,quartic 2 1] = [sq X,O,-(Z*X)] ∧
    [quartic 0 3,quartic 1 3,quartic 2 3] = [sq Z,Z*Y,Y*X] := by decide

def left (i b : Int) := cube (J (i-b))
def part1 (i b : Int) :=
  sq (J i)*J (3*i-b)*J (i-b)*J (-i-b)*inv (J (3*i)*J (-i))
def part2 (i b : Int) :=
  sq (J (2*i))*J (-b)*J (i-b)*J (2*i-b)*inv (J (3*i)*J i)

def f (i : Int) := -(cube (J (2*i))*inv (cube (J i)*J (3*i)))

theorem cubicNodes : ∀ a : Fin 3,
    let i : Int := a.val+1
    J i ≠ O ∧ J (-i) ≠ O ∧ J (3*i) ≠ O ∧
    left i 0 = part1 i 0 ∧ part2 i 0 = O ∧
    left i i = O ∧ part1 i i = O ∧ part2 i i = O ∧
    left i (3*i) = part2 i (3*i) ∧ part1 i (3*i) = O := by decide

theorem markedCubic :
    [f 1,f 2,f 3] =
    [-(cube Y*inv (cube X*Z)),-(cube Z*inv (cube Y*X)),cube X*inv (cube Z*Y)] := by decide

def nodes (k : Int) : List Int := [0,1,2,if k=2 then 5 else 3]
def slots (k b : Int) := ((nodes k).erase b) ++ [11+k-(nodes k).sum+b]
def eta (k b : Int) := (k-3)*b-2*b*b
def packet (j : Int) :=
  if j=0 then sq Z else if j=1 then Y*Z else if j=2 then sq Y else if j=3 then X*Z
  else if j=4 then X*Y else if j=5 then sq (X*Y*Z) else sq X
def prod (ws : List Word) : Word := ws.foldl (· * ·) U
def sample (k b : Int) : Int × Word :=
  let j := (5-eta k b)%7
  let den := prod ((slots k b).map (fun a => J (a-b)))
  let num := prod (((slots k b).erase 0).map J)
  let v := -(q (eta k b)*X*Y*Z*packet j*num*inv den)
  if v = O then (0,O) else (j,v)

set_option maxHeartbeats 2000000 in
theorem samples :
    ((nodes 0).tail.map (sample 0) = [(3,B),(0,O),(4,-A)]) ∧
    ((nodes 1).tail.map (sample 1) = [(0,O),(3,B),(1,-C)]) ∧
    ((nodes 2).tail.map (sample 2) = [(1,C),(0,O),(4,-A)]) := by decide

theorem slotSum : ∀ a : Fin 3, ∀ t : Fin 4,
    let k : Int := a.val
    let b := ((nodes k)[t.val]?).getD 0
    (slots k b).sum = 11+k ∧ (slots k b).length = 4 ∧
      ((slots k b).all (fun v => (v-b)%7 != 0)) = true := by decide

def scale (i : Int) :=
  if i=1 then X*Y else if i=2 then X*Z else if i=3 then inv (Y*Z)
  else if i=4 then Y*Z else if i=5 then inv (X*Z) else inv (X*Y)
def euler (i : Int) :=
  [scale i*Y*inv X*packet i,scale i*Z*inv Y*packet ((i-1)%7),
   scale i*packet ((i-2)%7),scale i*X*inv Z*packet ((i-5)%7)]
theorem rows :
    [1,2,3,4,5,6].map euler =
      [[C,B,A,A],[C,B,B,A],[U,U,U,A],[C,B,C,A],[C,U,U,U],[U,B,U,U]] := by decide
end Seven.Labels
#print axioms Seven.Labels.samples
#print axioms Seven.Labels.rows
