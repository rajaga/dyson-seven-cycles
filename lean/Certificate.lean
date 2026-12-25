import ExitMap
namespace Seven.Wiring
def halves (i : Fin 16) : Fin 16 := ⟨(i.val+8)%16,by omega⟩
def opp1 : Wire (u1 true ++ u1 false) where
  next := halves
  back := by change ∀ i : Fin 16, halves (halves i)=i; decide
  same := by decide
  opp := by decide
def opp2 : Wire (u2 true ++ u2 false) where
  next := halves
  back := by change ∀ i : Fin 16, halves (halves i)=i; decide
  same := by decide
  opp := by decide

structure Inputs {P : Key → Type} (s : ∀ k, P k → Bool) where
  cut0 : Closed s (u0 false)
  cut1 : Closed s (u1 false)
  cut2 : Closed s (u2 false)
  cubic1 : Closed s c1
  cubic2 : Closed s c2
  cubic3 : Closed s c3
  euler : EulerRows s

noncomputable def Inputs.rows {P : Key → Type} {s : ∀ k, P k → Bool}
    (r : Inputs s) (h : ∀ k, Listed (P k)) : MatchedRows s :=
  ⟨r.cut0,r.cut1,r.cut2,
   removeRows s h (opp1.lift P s) r.cut1,
   removeRows s h (opp2.lift P s) r.cut2,
   r.cubic1,r.cubic2,r.cubic3,r.euler⟩
end Seven.Wiring
namespace Seven.Exit
open Wiring
structure Certificate (N : Nat) where
  aux : Key → Type
  sign : ∀ k, aux k → Bool
  finite : ∀ k, Listed (aux k)
  inputs : Inputs (paint N sign)

noncomputable def assemble {N : Nat} (c : Certificate N) : Diagram.Remaining N :=
  remaining c.sign c.finite (c.inputs.rows (finite N c.finite))

theorem orbit {n : Nat} (c : Certificate (7*n+5)) (p : Diagram (7*n+5)) :
    (Diagram.action (assemble c) p 1).residue.val = (p.residue.val+1)%7 ∧
    ∀ k, Diagram.action (assemble c) p k = p ↔ 7 ∣ k :=
  Diagram.seven _ _
end Seven.Exit
