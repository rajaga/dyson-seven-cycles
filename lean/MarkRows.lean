import FinalRows
import Labels
namespace Seven.Wiring
open Letter
-- 0..6 are scaled z terms, 8 is D, 11..13 are marked D terms,
-- 20..22 are the three cutoff sums. All have the same overall normalization.
def atom (h : Bool) (k : Nat) : Terms := [(h,k,0,0)]
def markSlots (k : Int) (h : Bool) : Terms :=
  (Labels.slots k 0).map fun a =>
    if a ≤ 3 then (h,10+a.toNat,0,0) else (!h,10+(7-a).toNat,0,0)
theorem repeats :
    markSlots 0 false = [(false,11,0,0),(false,12,0,0),(false,13,0,0),(true,12,0,0)] ∧
    markSlots 1 false = [(false,11,0,0),(false,12,0,0),(false,13,0,0),(true,11,0,0)] ∧
    markSlots 2 false = [(false,11,0,0),(false,12,0,0),(true,12,0,0),(true,12,0,0)] := by decide

def u0 (h : Bool) := atom h 20 ++ markSlots 0 h ++ expand h 3 [B] ++ expand (!h) 4 [A]
def u1 (h : Bool) := atom h 21 ++ markSlots 1 h ++ expand h 3 [B] ++ expand (!h) 1 [C]
def u2 (h : Bool) := atom h 22 ++ markSlots 2 h ++ expand h 1 [C] ++ expand (!h) 4 [A]

-- Negative copies of the cubic relations, including the constant where present.
def c1 := copies 3 true 11 [] ++ atom false 13 ++ atom false 8 ++ expand true 5 [C,C]
def c2 := atom true 11 ++ copies 3 true 12 [] ++ atom false 8 ++ expand true 5 [B,B]
def c3 := atom false 12 ++ copies 3 true 13 [] ++ expand false 5 [A,A]

def boundary (r : Nat) : Terms :=
  [ (true,20,0,0), (true,20,0,0), (true,8,0,0), (true,19+r,0,0) ] ++
    if r=3 then [] else [(false,20+r,0,0)]
def rest1 := ((u0 false ++ u0 false) ++ (u0 false ++ u1 true)) ++ ((c1 ++ c3) ++ negT13)
def rest2 := ((u0 false ++ u0 false) ++ (u1 false ++ u2 true)) ++ ((c2 ++ c3) ++ negT2)
def rest3 := ((u0 false ++ u0 false) ++ u2 false) ++ ((c1 ++ c3) ++ negT13)

def route1 (i : Fin 60) := ([5,12,38,19,26,0,27,9,29,7,31,55,1,34,16,44,14,53,56,3,35,23,45,21,54,57,4,6,43,8,36,10,58,59,13,20,30,46,2,48,49,50,47,28,15,22,37,42,39,40,41,52,51,17,24,11,18,25,32,33] : List (Fin 60)).get i
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
def bridge1 : Wire (boundary 1 ++ rest1) where
  next := route1
  back := by change ∀ i : Fin 60, route1 (route1 i) = i; decide
  same := by decide
  opp := by decide

def route2 (i : Fin 56) := ([5,12,39,19,27,0,23,9,42,7,48,34,1,28,16,43,14,49,51,3,35,29,44,6,50,52,53,4,13,21,36,37,54,55,11,20,30,31,41,2,46,38,8,15,22,47,40,45,10,17,24,18,25,26,32,33] : List (Fin 56)).get i
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
def bridge2 : Wire (boundary 2 ++ rest2) where
  next := route2
  back := by change ∀ i : Fin 56, route2 (route2 i) = i; decide
  same := by decide
  opp := by decide

def route3 (i : Fin 52) := ([4,11,30,18,0,26,8,36,6,45,47,1,27,15,37,13,46,48,3,28,21,20,35,50,51,49,5,12,19,38,2,40,41,42,39,22,7,14,29,34,31,32,33,44,43,9,16,10,17,25,23,24] : List (Fin 52)).get i
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
def bridge3 : Wire (boundary 3 ++ rest3) where
  next := route3
  back := by change ∀ i : Fin 52, route3 (route3 i) = i; decide
  same := by decide
  opp := by decide
end Seven.Wiring
