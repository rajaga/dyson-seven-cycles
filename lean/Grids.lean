import Nodes
namespace Seven

def quarticNode (i : Int) := 7*(i / 2) + (if i % 2 = 0 then (-1) else 0)
def quartic : Nodes where
  M := 7
  d := 2
  b := quarticNode
  H := 0
  inc := by
    intro i; unfold quarticNode
    repeat
      first | omega | split
  period := by
    intro i; change quarticNode (i+2) = quarticNode i + 7; unfold quarticNode
    repeat
      first | omega | split
  lo := by decide
  hi := by decide
#print axioms quartic

def cubic1Node (i : Int) := 7*(i / 3) + (if i % 3 = 0 then (0) else if i % 3 = 1 then (1) else 3)
def cubic1 : Nodes where
  M := 7
  d := 3
  b := cubic1Node
  H := 10
  inc := by
    intro i; unfold cubic1Node
    repeat
      first | omega | split
  period := by
    intro i; change cubic1Node (i+3) = cubic1Node i + 7; unfold cubic1Node
    repeat
      first | omega | split
  lo := by decide
  hi := by decide
#print axioms cubic1

def cubic2Node (i : Int) := 7*(i / 3) + (if i % 3 = 0 then (0) else if i % 3 = 1 then (2) else 6)
def cubic2 : Nodes where
  M := 7
  d := 3
  b := cubic2Node
  H := 13
  inc := by
    intro i; unfold cubic2Node
    repeat
      first | omega | split
  period := by
    intro i; change cubic2Node (i+3) = cubic2Node i + 7; unfold cubic2Node
    repeat
      first | omega | split
  lo := by decide
  hi := by decide
#print axioms cubic2

def cubic3Node (i : Int) := 7*(i / 3) + (if i % 3 = 0 then (0) else if i % 3 = 1 then (2) else 3)
def cubic3 : Nodes where
  M := 7
  d := 3
  b := cubic3Node
  H := 9
  inc := by
    intro i; unfold cubic3Node
    repeat
      first | omega | split
  period := by
    intro i; change cubic3Node (i+3) = cubic3Node i + 7; unfold cubic3Node
    repeat
      first | omega | split
  lo := by decide
  hi := by decide
#print axioms cubic3

def cutoff0Node (i : Int) := 7*(i / 4) + (if i % 4 = 0 then (0) else if i % 4 = 1 then (1) else if i % 4 = 2 then (2) else 3)
def cutoff0 : Nodes where
  M := 7
  d := 4
  b := cutoff0Node
  H := 11
  inc := by
    intro i; unfold cutoff0Node
    repeat
      first | omega | split
  period := by
    intro i; change cutoff0Node (i+4) = cutoff0Node i + 7; unfold cutoff0Node
    repeat
      first | omega | split
  lo := by decide
  hi := by decide
#print axioms cutoff0

def cutoff1Node (i : Int) := 7*(i / 4) + (if i % 4 = 0 then (0) else if i % 4 = 1 then (1) else if i % 4 = 2 then (2) else 3)
def cutoff1 : Nodes where
  M := 7
  d := 4
  b := cutoff1Node
  H := 12
  inc := by
    intro i; unfold cutoff1Node
    repeat
      first | omega | split
  period := by
    intro i; change cutoff1Node (i+4) = cutoff1Node i + 7; unfold cutoff1Node
    repeat
      first | omega | split
  lo := by decide
  hi := by decide
#print axioms cutoff1

def cutoff2Node (i : Int) := 7*(i / 4) + (if i % 4 = 0 then (0) else if i % 4 = 1 then (1) else if i % 4 = 2 then (2) else 5)
def cutoff2 : Nodes where
  M := 7
  d := 4
  b := cutoff2Node
  H := 13
  inc := by
    intro i; unfold cutoff2Node
    repeat
      first | omega | split
  period := by
    intro i; change cutoff2Node (i+4) = cutoff2Node i + 7; unfold cutoff2Node
    repeat
      first | omega | split
  lo := by decide
  hi := by decide
#print axioms cutoff2
end Seven
