import Sections
namespace Seven.Quint.Cross
open Packet Shift
abbrev J : Packet := ⟨Int,color,tri,id⟩
abbrev J2 : Packet := ⟨Int,color,tri,fun k => 2*k⟩
abbrev signedShort : Packet := {short with sign := fun x => xor x.1 (color (short.ch x))}
abbrev L := signedShort.times J
abbrev R := E.times J2
abbrev D := L.plus R.neg

def obj (r : Int) (c : Bool) (n : Int) : L.Obj := ((c,n),r-(3*n+c.toNat))
def send (r : Int) (c : Bool) (n : Int) : D.Obj :=
  if r%2=0 then .inr (if c then 2*n+1-r/2 else r/2-2*n,r/2)
  else .inl (obj r (!c) (r/2-n))

def recover (m k : Int) : L.Obj :=
  if (k-m)%2=0 then obj (2*k) false ((k-m)/2)
  else obj (2*k) true ((m+k-1)/2)

def step : D.Obj → D.Obj
  | .inl ((c,n),j) => send (3*n+c.toNat+j) c n
  | .inr (m,k) => .inl (recover m k)

theorem start (r n : Int) (c : Bool) : step (.inl (obj r c n)) = send r c n := by
  unfold obj
  rw [step,show 3*n+(c.toNat:Int)+(r-(3*n+c.toNat))=r by omega]

theorem again (r n : Int) (c : Bool) : step (send r c n) = .inl (obj r c n) := by
  unfold send
  split
  · cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true,step,recover] <;>
      split <;> first | omega | congr 2 <;> omega
  · rename_i h
    rw [start,send,ite_eq_right h,Bool.not_not,show r/2-(r/2-n)=n by omega]

theorem endStep (m k : Int) : step (.inl (recover m k)) = .inr (m,k) := by
  unfold recover
  split <;> rw [start,send,ite_eq_left (by omega)] <;> simp <;> omega

theorem round (x : D.Obj) : step (step x) = x := by
  rcases x with ⟨⟨c,n⟩,j⟩|⟨m,k⟩
  · rw [step,again]
    unfold obj
    rw [show 3*n+(c.toNat:Int)+j-(3*n+c.toNat)=j by omega]
  · exact endStep m k

theorem col (r n : Int) (c : Bool) : L.sign (obj r c n) = xor c (color r) := by
  change xor (xor c (color (3*n+c.toNat))) (color (r-(3*n+c.toNat))) = _
  generalize 3*n+(c.toNat:Int) = t
  unfold color
  cases c <;> by_cases a : t%2=1 <;> by_cases b : r%2=1 <;> simp [a,b] <;> omega

theorem checkLeft (r n : Int) (c : Bool) :
    D.sign (send r c n) = !(L.sign (obj r c n)) ∧
    D.wt (send r c n) = L.wt (obj r c n) ∧
    D.ch (send r c n) = L.ch (obj r c n) := by
  rw [col]
  unfold send
  split
  · rename_i h
    have e : r=2*(r/2) := by omega
    constructor
    · change (!(xor (color (if c then 2*n+1-r/2 else r/2-2*n)) (color (r/2)))) = _
      have zero : color r=false := by unfold color; simp [h]
      rw [zero]
      cases c
      · have u : color (r/2-2*n)=color (r/2) := by
          unfold color; apply Bool.eq_iff_iff.mpr; simp
        simp [u]
      · have u : color (2*n+1-r/2)= !(color (r/2)) := by
          unfold color; apply Bool.eq_iff_iff.mpr; simp; omega
        simp only [ite_true,u]
        cases color (r/2) <;> rfl
    · cases c <;> dsimp [obj,L,R,D,E,J,J2,signedShort,short,pent,tri] <;> grind
  · rename_i h
    have e : r=2*(r/2)+1 := by omega
    constructor
    · change L.sign (obj r (!c) (r/2-n)) = _
      rw [col]; cases c <;> cases color r <;> rfl
    · cases c <;> dsimp [obj,L,D,J,signedShort,short,pent,tri] <;> grind

theorem left (x : L.Obj) :
    D.sign (step (.inl x)) = !(L.sign x) ∧ D.wt (step (.inl x)) = L.wt x ∧
      D.ch (step (.inl x)) = L.ch x := by
  rcases x with ⟨⟨c,n⟩,j⟩
  have h := checkLeft (3*n+c.toNat+j) n c
  have e : obj (3*n+c.toNat+j) c n = ((c,n),j) := by
    unfold obj; rw [show 3*n+(c.toNat:Int)+j-(3*n+c.toNat)=j by omega]
  rw [e] at h
  exact h

def identity : Rel L R where
  mate := step
  back := round
  flip := by
    rintro (x|⟨m,k⟩)
    · exact (left x).1
    · have e := (left (recover m k)).1
      rw [endStep] at e
      exact (Bool.not_not _).symm.trans (congrArg Bool.not e.symm)
  weight := by
    rintro (x|⟨m,k⟩)
    · exact (left x).2.1
    · have e := (left (recover m k)).2.1
      rw [endStep] at e
      exact e.symm
  charge := by
    rintro (x|⟨m,k⟩)
    · exact (left x).2.2
    · have e := (left (recover m k)).2.2
      rw [endStep] at e
      exact e.symm
end Seven.Quint.Cross
