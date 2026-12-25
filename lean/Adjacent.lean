import Finite
namespace Seven.Diagram
-- At label j, side 0 is Gamma j, side 1 is minus Gamma (j-1), and side 2 is D.
def gamma (r a : Int) := (a < 0 ∧ r ≤ a) ∨ (0 ≤ a ∧ a < r)

theorem reflectGamma (r a : Int) : gamma r a ↔ gamma (-r) (-1-a) := by
  unfold gamma
  omega

def member (r j : Int) (q : Fin 3) : Prop :=
  (q.val = 0 ∧ gamma r j) ∨ (q.val = 1 ∧ gamma r (j-1)) ∨ (q.val = 2 ∧ j = 0)

def primaryBit (j : Int) (q : Fin 3) : Bool :=
  if q.val = 0 then decide (j < 0) else if q.val = 1 then decide (0 < j) else true

def sideOf (r j : Int) (b : Bool) : Fin 3 :=
  if b then (if j < 0 then 0 else if j = 0 then 2 else 1)
  else if j > 0 ∨ (j=0 ∧ r>0) then 0 else 1

theorem correct (r j : Int) (b : Bool) (h : near r j) (e : r = j → b = true) :
    member r j (sideOf r j b) ∧ primaryBit j (sideOf r j b) = b := by
  unfold near at h
  cases b <;> simp [sideOf,member,gamma,primaryBit] at * <;> (repeat first | omega | split | simp_all [primaryBit])

theorem original (r j : Int) (q : Fin 3) (h : member r j q) :
    near r j ∧ (r = j → primaryBit j q = true) ∧ sideOf r j (primaryBit j q) = q := by
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;>
    simp [near,member,gamma,primaryBit,sideOf] at * <;> (repeat first | omega | split)

structure Adjacent (N : Nat) (i : Fin 7) where
  p : Diagram N
  j : Int
  side : Fin 3
  choose : selected i j
  ok : member p.rank j side

variable {N : Nat} {i : Fin 7}
def unpack (a : Slot N i) : Adjacent N i :=
  ⟨a.p,a.j,sideOf a.p.rank a.j a.primary,a.chosen,(correct _ _ _ a.valid a.forced).1⟩
def pack (a : Adjacent N i) : Slot N i :=
  ⟨a.p,a.j,primaryBit a.j a.side,a.choose,(original _ _ _ a.ok).1,(original _ _ _ a.ok).2.1⟩

def coordinates (N : Nat) (i : Fin 7) : Pairing (Slot N i) (Adjacent N i) where
  f := unpack
  g := pack
  gf a := by
    rcases a with ⟨p,j,b,h,e,t⟩
    have k := (correct _ _ _ e t).2
    simp [pack,unpack,k]
  fg a := by
    rcases a with ⟨p,j,q,h,e⟩
    have k := (original _ _ _ e).2.2
    simp [pack,unpack,k]

def polarity (a : Adjacent N i) :=
  if (a.j%7).toNat = 0 then primaryBit a.j a.side else !(primaryBit a.j a.side)

theorem polarityUnpack (a : Slot N i) : polarity (unpack a) = shade a := by
  simp [polarity,unpack,shade,(correct _ _ _ a.valid a.forced).2]

def transport (m : Match (Adjacent N i) polarity) : Match (Slot N i) (fun a => !(shade a)) where
  mate a := pack (m.mate (unpack a))
  back a := by
    have h (x : Adjacent N i) : unpack (pack x) = x := (coordinates N i).fg x
    rw [h,m.back]
    exact (coordinates N i).gf a
  flip a := by
    have h (x : Adjacent N i) : shade (pack x) = polarity x := rfl
    rw [h,m.flip,polarityUnpack]

end Seven.Diagram
#print axioms Seven.Diagram.transport
