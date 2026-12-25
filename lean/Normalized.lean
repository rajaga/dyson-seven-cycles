import Columns
namespace Seven.Quint.Rows7.Normalize
open Packet Iso Gaussian Reduction

abbrev scale (i : Fin 6) := multiplier i ++ [(true,x1),(true,x2),(true,x3)]
abbrev terms (i : Fin 6) (f : Fin 6 → Fin 4 → List Token) (j : Fin 4) :=
  (readWord (f i j)).times (D i j)
abbrev scaled (i : Fin 6) := (readWord (scale i)).times (cleared i)
def dist4 (r : Packet) (p : Fin 4 → Packet) :
    Iso (r.times (four p)) (four (fun j => r.times (p j))) :=
  (distribute r _ _).thenIso ((idIso _).join ((distribute r _ _).thenIso
    ((idIso _).join (distribute r _ _))))

noncomputable def expand (i : Fin 6) : Iso (four (terms i source)) (scaled i) := by
  have h (j : Fin 4) : Iso (terms i source j) ((readWord (scale i)).times (bare i j)) :=
    ((separate (scale i) (col j)).tensor (idIso _)).thenIso (assoc _ _ _)
  exact (((h 2).join ((h 0).join ((h 1).join (h 3)))).thenIso (dist4 _ (bare i)).rev).thenIso
    ((idIso _).tensor (layout i))

theorem Dfinite (i : Fin 6) (j : Fin 4) : Proper (D i j).wt := by
  apply smaller ordinaryProper (fun x => x.val) _ 0
  · intro x; change (x.val.size:Int) ≤ 2*(x.val.size:Int)+0; omega
  · intro x y h; exact Subtype.ext h

theorem rowsFinite (i : Fin 6) (f : Fin 6 → Fin 4 → List Token) :
    Proper (four (terms i f)).wt := by
  have h (j : Fin 4) : Proper (terms i f j).wt := (bounded _).add (Dfinite i j)
  exact (h 2).union ((h 0).union ((h 1).union (h 3)))

theorem neutral (l : List Token) (x : (readWord l).Obj) : (readWord l).ch x=0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    change (atom t).ch x.1+(readWord l).ch x.2=0
    rw [ih,Int.add_zero]
    generalize x.1=y
    revert y
    rcases t with ⟨_|_,a⟩
    · intro y; rfl
    · intro y
      change cost (top a).residual.ch y=0
      induction y with
      | nil => rfl
      | cons j t ih =>
        change 0+cost (top a).residual.ch t=0
        rw [ih]; rfl

theorem uncharged (i : Fin 6) (f : Fin 6 → Fin 4 → List Token)
    (x : (four (terms i f)).Obj) : (four (terms i f)).ch x=0 := by
  have h (j : Fin 4) (y : (terms i f j).Obj) : (terms i f j).ch y=0 := by
    change (readWord (f i j)).ch y.1+0=0
    rw [neutral]; rfl
  rcases x with x|x|x|x
  · exact h 2 x
  · exact h 0 x
  · exact h 1 x
  · exact h 3 x

noncomputable def normalized (i : Fin 6) : Cancel (four (terms i target)) := by
  let c := ((expand i).thenIso (commute _ _)).pull (spectator (six i) _)
  let m (j : Fin 4) := timesRel (reduce i j) (D i j)
  exact follow c (parallelRel (m 2) (parallelRel (m 0) (parallelRel (m 1) (m 3))))
    (rowsFinite i source) (rowsFinite i target) (uncharged i target)

theorem classes (i : Fin 6) (j : Fin 4) (p : Rows) :
    (shiftCol j + 2*(p.size:Int))%14=2*((i.val:Int)+1) ↔ p.size%7=idx i j := by
  have r : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases r with rfl|rfl|rfl|rfl <;> simp [shiftCol,idx] <;> omega
abbrev signedD (i : Fin 6) (j : Fin 4) :=
  {(diagrams (idx i j)) with sign := fun _ => negative j}
def identify (i : Fin 6) (j : Fin 4) : Iso (D i j) (signedD i j) where
  f p := ⟨p.val,(classes i j _).mp p.property⟩
  g p := ⟨p.val,(classes i j _).mpr p.property⟩
  gf _ := rfl
  fg _ := rfl
  color _ := rfl
  cost _ := rfl
  deg _ := rfl
end Seven.Quint.Rows7.Normalize
