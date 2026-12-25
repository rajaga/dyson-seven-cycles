import Quartic
import CubicCases
import Stairs
namespace Seven.Gaussian
-- Doubled q-weights. Denominators common to every row are spectators.
abbrev normalized (i : Int) : Packet := ⟨Int,Shift.color,G i,id⟩
abbrev denominator (n : Nat) : Packet :=
  ⟨Fin (3*n) → Rows,fun _ => false,
    fun x => 98*((List.finRange (3*n)).map (fun i => (x i).size)).sum,fun _ => 0⟩

namespace Quartic
abbrev difference : Packet := ⟨Q,abcSign,abcCost,fun _ => 0⟩
noncomputable def cancelled : difference.Cancel where
  toMatch := abc
  weight := abcWeight
  charge _ := rfl

noncomputable def withDenominators : (difference.times (denominator 4)).Cancel :=
  Packet.spectator cancelled _
end Quartic

namespace Cubic
abbrev difference (i : Int) : Packet := ⟨P,sign,energy i 0,degree⟩
noncomputable def cancelled (i : Int) (hi : 1 ≤ i ∧ i ≤ 3) : (difference i).Cancel := by
  by_cases e : i = 1
  · subst i; exact ⟨fixed1,fun x => (conserve1 x).2,fun x => (conserve1 x).1⟩
  by_cases t : i = 2
  · subst i; exact ⟨fixed2,fun x => (conserve2 x).2,fun x => (conserve2 x).1⟩
  · have : i=3 := by omega
    subst i; exact ⟨fixed3,fun x => (conserve3 x).2,fun x => (conserve3 x).1⟩

noncomputable def marked (i : Int) (hi : 1 ≤ i ∧ i ≤ 3) :
    ((difference i).times (denominator 5)).marked.Cancel :=
  Packet.mark (Packet.spectator (cancelled i hi) _)

theorem shifts (i : Int) :
    (3*i)*(7-3*i)+4*i*(7-i) =
      2*i*(7-i)+(3*i)*(7-3*i)+i*(7-i)+(-i)*(7+i)+14*i ∧
    (3*i)*(7-3*i)+4*i*(7-i) =
      3*(2*i)*(7-2*i)+i*(7-i) := by constructor <;> grind
end Cubic

-- Jacobi's signed product and its integer sum in a single graded packet.
-- The left branch is an actual product term in staircase coordinates.
abbrev jacobi (d a : Int) : Packet where
  Obj := (j : Int) × Sum (Jacobi.Term j) Unit
  sign x := Jacobi.side x.1 x.2
  ch x := x.1
  wt x := d*Jacobi.grade x.1 x.2 + 2*a*x.1

noncomputable def productSum (d a : Int) : (jacobi d a).Cancel where
  mate x := ⟨x.1,(Jacobi.matchJ x.1).mate x.2⟩
  back := by rintro ⟨j,x⟩; simp [Match.back]
  flip x := (Jacobi.matchJ x.1).flip x.2
  weight := by
    rintro ⟨j,x⟩
    change d*Jacobi.grade j ((Jacobi.matchJ j).mate x)+2*a*j = _
    rw [Jacobi.conserved]
  charge _ := rfl

theorem sumWeight (a j : Int) :
    (jacobi 49 (7*a)).wt ⟨j,.inr ()⟩ - a*(7-a) = (normalized a).wt j := by
  change 49*(j*(j-1))+2*(7*a)*j-a*(7-a) = G a j
  unfold G; grind

theorem productWeight {j : Int} (t : Jacobi.Term j) (d a : Int) :
    let s := Jacobi.Sets.insert t.box
    (jacobi d a).wt ⟨j,.inl t⟩ =
    d*(2*((total s.pos.a s.pos.n:Int)+total s.neg.a s.neg.n+Euler.distinctCost 1 t.ds))+2*a*j := by
  change d*Jacobi.raw t+2*a*j = _
  rw [Jacobi.Sets.fullWeight]
end Seven.Gaussian
#print axioms Seven.Gaussian.Cubic.marked
#print axioms Seven.Gaussian.Quartic.withDenominators
