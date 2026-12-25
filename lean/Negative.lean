import Tail
namespace Seven.Rows

def star (p : Rows) := (p.diagram (N := p.size) rfl).star.rows
theorem starSize (p : Rows) : p.star.size = p.size := Diagram.sizeRows _
theorem starRank (p : Rows) : p.star.rank = -p.rank := by
  unfold star
  rw [Diagram.rankRows,Diagram.negate,← Diagram.rankRows,roundtrip]

theorem starStar (p : Rows) : p.star.star = p := by
  have aux {n : Nat} (q : Diagram n) : q.rows.star = q.star.rows := by
    have gen (r : Rows) (w : Nat) (h : r.size = w) :
        r.star = (r.diagram h).star.rows := by subst w; rfl
    rw [gen q.rows n q.sizeRows,Diagram.roundtrip]
  unfold star at *
  rw [show ∀ {n : Nat} (q : Diagram n), (q.rows.diagram (N := q.rows.size) rfl).star.rows = q.star.rows from @aux]
  rw [Diagram.twice,roundtrip]

abbrev Below (m : Nat) := {p : Rows // p.rank ≤ -(m:Int)}
theorem above {m : Nat} (p : Below m) : (m:Int) ≤ p.val.star.rank := by
  rw [starRank]
  have := p.property
  omega

def reduce (m : Nat) (hm : 1 ≤ m) (p : Below m) : Low (m+2) :=
  ⟨p.val.star.pop m hm (above p), (actual _ _).mpr (by
    have := p.val.star.low m hm (above p)
    omega)⟩

theorem canPush {m : Nat} (x : Low (m+2)) : x.val.rank ≤ (m:Int)+2 := by
  have := (actual _ _).mp x.property
  omega

noncomputable def raiseNeg (m : Nat) (x : Low (m+2)) : Below m :=
  ⟨(x.val.push m (canPush x)).star,by
    rw [starRank]
    have := x.val.high m (canPush x)
    omega⟩

noncomputable def negative (m : Nat) (hm : 1 ≤ m) : Pairing (Below m) (Low (m+2)) where
  f := reduce m hm
  g := raiseNeg m
  gf p := by
    apply Subtype.ext
    change ((p.val.star.pop m hm (above p)).push m _).star = p.val
    rw [pushPop,starStar]
  fg x := by
    apply Subtype.ext
    have aux (q r : Rows) (e : q = r) (h : (m:Int) ≤ q.rank) (k : (m:Int) ≤ r.rank) :
        q.pop m hm h = r.pop m hm k := by subst q; rfl
    exact (aux _ _ (starStar (x.val.push m (canPush x))) (above (raiseNeg m x))
      (x.val.high m (canPush x))).trans (x.val.popPush m hm (canPush x))

theorem negWeight (m : Nat) (x : Low (m+2)) :
    (raiseNeg m x).val.size = x.val.size + m + 1 := by
  dsimp [raiseNeg]
  rw [starSize,gain]

theorem negShift (m k : Nat) :
    let n : Int := -(k:Int)-1
    2*((shift (m+2) k : Int)+m+1) = n*(3*n+1)-2*m*n := by
  have h := congrArg (fun v : Nat => (v:Int)) (formula (m+2) k)
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one] at h
  dsimp
  grind
end Seven.Rows
#print axioms Seven.Rows.negative
#print axioms Seven.Rows.negShift
