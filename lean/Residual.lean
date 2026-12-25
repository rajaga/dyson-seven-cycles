import Zero
import Quint
namespace Seven.Quint
open Packet Shift
abbrev P2 : Packet := ⟨Rows, fun _ => false, fun p => 4*(p.size:Int), fun _ => 0⟩
abbrev tail := evenEuler.times P2
def nilRows : Rows := ⟨fun _ => 0,0,by intros; exact Nat.le_refl _,by simp⟩
def origin : tail.Obj := (0,nilRows)

theorem onlyEmpty (x : tail.Obj) (h : Four.bilateralCost 0 x = 0) : x=origin := by
  rcases x with ⟨j,p⟩
  change Int at j
  change Rows at p
  change 2*(p.size:Int)+pent j+2*0*j=0 at h
  have a : j=0 := by
    apply Classical.byContradiction
    intro hj
    have t : 0 < pent j := by
      unfold pent
      rcases show j>0 ∨ j<0 by omega with v|v
      · exact Int.mul_pos v (by omega)
      · exact Int.mul_pos_of_neg_of_neg v (by omega)
    omega
  subst j
  have l := p.lenBound
  have z : pent 0=0 := rfl
  have eq : p=nilRows := by
    apply Rows.extRow
    intro i
    have := p.pos i
    change p.row i=0
    omega
  rw [eq]; rfl

abbrev rest := tail.plus one.neg
noncomputable def step : rest.Obj → rest.Obj
  | .inl x => if Four.bilateralCost 0 x = 0 then .inr () else .inl (Zero.move x)
  | .inr _ => .inl origin

theorem resWt (x : tail.Obj) : tail.wt x = 2*Four.bilateralCost 0 x := by
  change 2*pent x.1+4*(x.2.size:Int)=2*(2*(x.2.size:Int)+pent x.1+2*0*x.1)
  omega

noncomputable def removeEven : Rel tail one where
  mate := step
  back := by
    rintro (x|⟨⟩)
    · by_cases h : Four.bilateralCost 0 x=0
      · rw [step,ite_eq_left h,step,onlyEmpty x h]
      obtain ⟨b,w,_⟩ := Zero.moves x h
      rw [step,ite_eq_right h,step,w,ite_eq_right h,b]
    · rfl
  flip := by
    rintro (x|⟨⟩)
    · by_cases h : Four.bilateralCost 0 x=0
      · rw [onlyEmpty x h]; rfl
      rw [step,ite_eq_right h]
      change xor (color (Zero.move x).1) false = !(xor (color x.1) false)
      rw [(Zero.moves x h).2.2]
      cases color x.1 <;> rfl
    · rfl
  weight := by
    rintro (x|⟨⟩)
    · by_cases h : Four.bilateralCost 0 x=0
      · rw [onlyEmpty x h]; rfl
      rw [step,ite_eq_right h]
      exact (resWt _).trans ((congrArg (2*·) (Zero.moves x h).2.1).trans (resWt _).symm)
    · rfl
  charge := by
    rintro (x|⟨⟩)
    · rw [step]; split <;> rfl
    · rfl
end Seven.Quint
