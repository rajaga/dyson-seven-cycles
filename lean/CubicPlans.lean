import Nine
namespace Seven.Exit.Differential.Plan
open Packet Quint.Rows7 Quint.Rows7.Normalize
abbrev Pos (l : List Quint.A) : List Token := l.map (fun a => (false,a))
abbrev Inv (l : List Quint.A) : List Token := l.map (fun a => (true,a))
def baseIndex (i : Fin 3) : Quint.A := match i.val with
  | 0 => x1
  | 1 => x2
  | _ => x3
def tripled (i : Fin 3) : Quint.A := match i.val with
  | 0 => x3
  | 1 => x1
  | _ => x2
def doubled (i : Fin 3) : Quint.A := match i.val with
  | 0 => x2
  | 1 => x3
  | _ => x1
def denominator (i : Fin 3) :=
  let u := baseIndex i
  Inv [u,u,u,u,tripled i]
def numerator (i : Fin 3) (j : Fin 4) :=
  let u := baseIndex i
  let v := tripled i
  let a := doubled i
  Pos (match j.val with
    | 0 => [v,u,u,u]
    | 1 => [u,u,u,u]
    | 2 => [u,u,u,u,v]
    | _ => [a,a,a,u])
def glyph (i : Fin 3) : List Quint.A := match i.val with
  | 0 => [x2,x2,x2,x3]
  | 1 => [x1,x3,x3,x3]
  | _ => [x1,x1,x1,x2]
def destination (i : Fin 3) (j : Fin 4) : List Token := match j.val with
  | 0 => Inv [baseIndex i]
  | 1 => Inv [tripled i]
  | 2 => []
  | _ => Pos (glyph i ++ glyph i) ++ Inv (den 5) ++ Inv [x1,x2,x3]
def instructions (i : Fin 3) (j : Fin 4) : List Nat × List Nat := match i.val,j.val with
  | 0,0 => ([4,3,2,1,0,5,4,3,2,1,6,5,4,3,2,7,6,5,4,3,0,1,2,7,6,5,4,3,0,1,2,0,1,0],[])
  | 0,1 => ([4,3,2,1,0,5,4,3,2,1,6,5,4,3,2,7,6,5,4,3,0,1,2,3,0,1,2,0,1,0],[])
  | 0,2 => ([4,3,2,1,0,5,4,3,2,1,6,5,4,3,2,7,6,5,4,3,8,7,6,5,4,0,1,2,3,4,0,1,2,3,0,1,2,0,1,0],[])
  | 0,3 => ([4,3,2,1,0,5,4,3,2,1,6,5,4,3,2,7,6,5,4,3,3],[0,1,2,3,4,5,6,9,8,7,0,1,2,3,4,5,8,7,6,0,1,2,3,4,10,9,8,7,6,5,0,1,2,3,6,5,4,5,4,3])
  | 1,0 => ([4,3,2,1,0,5,4,3,2,1,6,5,4,3,2,7,6,5,4,3,0,1,2,7,6,5,4,3,0,1,2,0,1,0],[])
  | 1,1 => ([4,3,2,1,0,5,4,3,2,1,6,5,4,3,2,7,6,5,4,3,0,1,2,3,0,1,2,0,1,0],[])
  | 1,2 => ([4,3,2,1,0,5,4,3,2,1,6,5,4,3,2,7,6,5,4,3,8,7,6,5,4,0,1,2,3,4,0,1,2,3,0,1,2,0,1,0],[])
  | 1,3 => ([4,3,2,1,0,5,4,3,2,1,6,5,4,3,2,7,6,5,4,3,3,5,4,3],[0,1,2,3,4,5,6,7,0,1,2,3,4,5,9,8,7,6,0,1,2,3,4,8,7,6,5,0,1,2,3,9,8,7,6,5,4,0,1,2,3,4,3])
  | 2,0 => ([4,3,2,1,0,5,4,3,2,1,6,5,4,3,2,7,6,5,4,3,0,1,2,7,6,5,4,3,0,1,2,0,1,0],[])
  | 2,1 => ([4,3,2,1,0,5,4,3,2,1,6,5,4,3,2,7,6,5,4,3,0,1,2,3,0,1,2,0,1,0],[])
  | 2,2 => ([4,3,2,1,0,5,4,3,2,1,6,5,4,3,2,7,6,5,4,3,8,7,6,5,4,0,1,2,3,4,0,1,2,3,0,1,2,0,1,0],[])
  | 2,3 => ([4,3,2,1,0,5,4,3,2,1,6,5,4,3,2,7,6,5,4,3,3,5,4,3],[0,1,2,3,4,5,6,7,0,1,2,3,4,5,6,0,1,2,3,4,9,8,7,6,5,0,1,2,3,4,3,4,3])
  | _,_ => ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem paths : ∀ i j,
    run (denominator i ++ numerator i j) (instructions i j).1 =
    run (destination i j) (instructions i j).2 := by decide

noncomputable def convert (i : Fin 3) (j : Fin 4) :
    Rel ((readWord (denominator i)).times (readWord (numerator i j))) (readWord (destination i j)) :=
  Iso.transport (separate _ _).rev (Iso.idIso _) (compare _ _ _ _ (paths i j))
end Seven.Exit.Differential.Plan
