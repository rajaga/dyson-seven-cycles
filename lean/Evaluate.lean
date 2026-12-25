import Cross
namespace Seven.Quint.Cross
open Packet Shift
abbrev factor (a : Int) : Packet := ⟨Int,color,fun j => 49*tri j+14*a*j,fun _ => 0⟩
abbrev largeE : Packet := ⟨Int,color,fun m => 49*pent (-m),fun _ => 0⟩

def evaluate (a : Int) : Rel ((V a).times (factor a)) (largeE.times (factor (2*a))) where
  mate := step
  back := round
  flip := identity.flip
  weight := by
    let p := ((V a).times (factor a)).plus (largeE.times (factor (2*a))).neg
    have eq (x : D.Obj) : p.wt x = 49*D.wt x + 14*a*D.ch x := by
      rcases x with ⟨y,j⟩|⟨m,k⟩
      · change 49*short.wt y+14*a*short.ch y+(49*tri j+14*a*j) =
          49*(short.wt y+tri j)+14*a*(short.ch y+j)
        grind
      · change 49*pent (-m)+(49*tri k+14*(2*a)*k) =
          49*(pent (-m)+tri k)+14*a*(0+2*k)
        grind
    intro x
    change p.wt (identity.mate x) = p.wt x
    rw [eq,eq,identity.weight,identity.charge]
  charge := by
    intro x
    generalize step x = y
    cases y <;> cases x <;> rfl
end Seven.Quint.Cross
