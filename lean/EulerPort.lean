import Rules
namespace Seven.Quint.Rows7.Normalize
open Packet Iso Gaussian Wiring
abbrev ordered (p : Fin 4 → Packet) := (p 0).plus ((p 1).plus ((p 2).plus (p 3)))
def reorder (p : Fin 4 → Packet) : Iso (ordered p) (four p) where
  f
    | .inl x => .inr (.inl x)
    | .inr (.inl x) => .inr (.inr (.inl x))
    | .inr (.inr (.inl x)) => .inl x
    | .inr (.inr (.inr x)) => .inr (.inr (.inr x))
  g
    | .inl x => .inr (.inr (.inl x))
    | .inr (.inl x) => .inl x
    | .inr (.inr (.inl x)) => .inr (.inl x)
    | .inr (.inr (.inr x)) => .inr (.inr (.inr x))
  gf := by rintro (x|x|x|x) <;> rfl
  fg := by rintro (x|x|x|x) <;> rfl
  color := by rintro (x|x|x|x) <;> rfl
  cost := by rintro (x|x|x|x) <;> rfl
  deg := by rintro (x|x|x|x) <;> rfl

abbrev cell (i : Fin 6) (p : Packet) (s : Bool) (j : Fin 4) :=
  raw (xor s (negative j)) p (word (factors (sym i j))) (idx i j)
def place (i : Fin 6) (p : Packet) (s : Bool) :
    Iso (ordered (cell i p s)) ((four (factorTerm i)).times (tint s p)) :=
  (((reorder _).thenIso (map4 (p:=cell i p s) (q:=fun j => (tint s p).times (factorTerm i j))
    (fun _ => (combine _ _ _ _ _).rev))).thenIso (dist4 _ _).rev).thenIso (commute _ _)

noncomputable def build (i : Fin 6) (p : Packet) (s : Bool) (hp : Proper p.wt)
    {a b c d : Terms} (m0 : Rel (cell i p s 0) (out a))
    (m1 : Rel (cell i p s 1) (out b)) (m2 : Rel (cell i p s 2) (out c))
    (m3 : Rel (cell i p s 3) (out d)) : Cancel (out (a++(b++(c++d)))) := by
  let e := place i p s
  let f := ((idIso (out a)).join ((idIso (out b)).join (append c d))).thenIso
    (((idIso (out a)).join (append b _)).thenIso (append a _))
  let m := parallelRel m0 (parallelRel m1 (parallelRel m2 m3))
  exact follow (e.pull (spectator (signedRow i) _)) (transport (idIso _) f.rev m)
    (e.finite ((signedFinite i).add hp)) (outFinite _) (zeroOut _)

noncomputable def R1 : Cancel (out (row 0 true [])) :=
  build 0 Packet.one true (wordProper [])
    (ruleIC true 1) (ruleIB false 0) (ruleIA false 6) (ruleIA true 3)

noncomputable def R2 : Cancel (out (row 1 true [])) :=
  build 1 Packet.one true (wordProper [])
    (ruleIC true 2) (ruleIB false 1) (ruleIB false 0) (ruleIA true 4)

noncomputable def R3 : Cancel (out (row 2 false [Letter.C])) :=
  build 2 WC false (wordProper [x2,x2,x2,x3])
    (ruleCI false 3) (ruleCI true 2) (ruleCI true 1) (ruleCA false 5)

noncomputable def R4 : Cancel (out (row 3 true [])) :=
  build 3 Packet.one true (wordProper [])
    (ruleIC true 4) (ruleIB false 3) (ruleIC false 2) (ruleIA true 6)

noncomputable def R5 : Cancel (out (row 4 true [Letter.B])) :=
  build 4 WB true (wordProper [x1,x3,x3,x3])
    (ruleBC true 5) (ruleBI false 4) (ruleBI false 3) (ruleBI true 0)

noncomputable def R6 : Cancel (out (row 5 false [Letter.A])) :=
  build 5 WA false (wordProper [x1,x1,x1,x2])
    (ruleAI false 6) (ruleAB true 5) (ruleAI true 4) (ruleAI false 1)

noncomputable def eulerRows (w : Int) : Wiring.EulerRows (paint w) :=
  ⟨ports R1 w,ports R2 w,ports R3 w,ports R4 w,ports R5 w,ports R6 w⟩
end Seven.Quint.Rows7.Normalize
