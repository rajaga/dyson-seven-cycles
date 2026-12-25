import Multiplicity
namespace Seven.Jacobi
open Euler
-- Staircase coordinates. Below is already transposed. The distinct set is
-- represented by presence bits up to the total residual weight.
structure Term (j : Int) where
  box : Rows.Pieces j
  ds : List Bool
  canonical : ds.length = distinctCost 1 ds + box.glue.size

variable {j : Int}
def chargeSign (j : Int) := decide (j%2=1)
def color (t : Term j) := xor (chargeSign j) (parity t.ds)

theorem parityLengths (t : Term j) :
    chargeSign j = decide ((t.box.u+t.box.v)%2=1) := by
  have := t.box.diff
  unfold chargeSign
  simp
  omega

-- Twice the original z-weight, before completing the rectangle.
def raw (t : Term j) : Int :=
  let u : Int := t.box.u
  let v : Int := t.box.v
  u*(u-1)+v*(v+1)+2*(↑t.box.right.size+↑t.box.below.size+↑(distinctCost 1 t.ds))

theorem rawCost (t : Term j) : raw t = j*(j-1)+2*(t.ds.length:Int) := by
  dsimp [raw]
  rw [Rows.staircase,t.box.diff,t.canonical,t.box.weight]
  simp only [Int.natCast_add,Int.natCast_mul]
  grind

abbrev Stream := {s : State // s.length = wt 1 s}
noncomputable def encode (t : Term j) : Stream := by
  let p := t.box.glue
  have h : p.size ≤ t.ds.length := by have e := t.canonical; unfold p; omega
  refine ⟨combine t.ds p.star.row,?_⟩
  rw [lenCombine,weight,bitsCombine,backOrdinary t.ds p h]
  exact t.canonical

noncomputable def decode (j : Int) (s : Stream) : Term j where
  box := (Rows.rectangle j).f (ordinary s.val)
  ds := bits s.val
  canonical := by
    have e : ((Rows.rectangle j).f (ordinary s.val)).glue = ordinary s.val :=
      (Rows.rectangle j).gf _
    rw [e,← weight,← s.property]
    simp [bits]

theorem decodeEncode (t : Term j) : decode j (encode t) = t := by
  have h : t.box.glue.size ≤ t.ds.length := by have := t.canonical; omega
  have a : (decode j (encode t)).box = t.box := by
    change (Rows.rectangle j).f (ordinary (combine t.ds t.box.glue.star.row)) = t.box
    rw [backOrdinary _ _ h]
    exact (Rows.rectangle j).fg t.box
  have b : (decode j (encode t)).ds = t.ds := bitsCombine _ _
  generalize decode j (encode t) = y at *
  cases y; cases t; cases a; cases b; rfl

theorem encodeDecode (j : Int) (s : Stream) : encode (decode j s) = s := by
  apply Subtype.ext
  change combine (bits s.val) (((Rows.rectangle j).f (ordinary s.val)).glue.star.row) = s.val
  have e : ((Rows.rectangle j).f (ordinary s.val)).glue = ordinary s.val :=
    (Rows.rectangle j).gf _
  rw [e,ordinaryBack]

def wire (s : Stream) : Stream :=
  ⟨toggle s.val,by rw [len,same,s.property]⟩

noncomputable def partner (j : Int) : Sum (Term j) Unit → Sum (Term j) Unit
  | .inl t => if (encode t).val.length = 0 then .inr () else .inl (decode j (wire (encode t)))
  | .inr _ => .inl (decode j ⟨[],rfl⟩)

theorem wired (s : Stream) : wire (wire s) = s := Subtype.ext (back s.val)

theorem reversePath (x : Sum (Term j) Unit) : partner j (partner j x) = x := by
  cases x with
  | inr u => simp [partner,encodeDecode]
  | inl t =>
    by_cases e : (encode t).val.length = 0
    · have h : (⟨[],rfl⟩ : Stream) = encode t :=
        Subtype.ext (List.eq_nil_of_length_eq_zero e).symm
      simp only [partner,e,ite_true,h,decodeEncode]
    · have h : (wire (encode t)).val.length ≠ 0 := by
        change (toggle _).length ≠ 0
        rw [len]
        exact e
      simp [partner,e,encodeDecode,h,wired,decodeEncode]

def side (j : Int) : Sum (Term j) Unit → Bool :=
  Sum.elim color (fun _ => !(chargeSign j))

theorem colorEncode (t : Term j) :
    color t = xor (chargeSign j) (sign (encode t).val) := by
  unfold color
  rw [signBits]
  change _ = xor _ (parity (bits (combine t.ds t.box.glue.star.row)))
  rw [bitsCombine]

noncomputable def matchJ (j : Int) : Match (Sum (Term j) Unit) (side j) where
  mate := partner j
  back := reversePath
  flip := by
    rintro (t|u)
    · by_cases e : (encode t).val.length = 0
      · have h := List.eq_nil_of_length_eq_zero e
        simp [partner,side,colorEncode,h,sign]
      · have w : wt 1 (encode t).val ≠ 0 := by rw [← (encode t).property]; exact e
        simp only [partner,ite_eq_right e,side,Sum.elim_inl,colorEncode,encodeDecode]
        change xor _ (sign (toggle _)) = _
        rw [Euler.reverse _ 1 w]
        cases chargeSign j <;> cases sign (encode t).val <;> rfl
    · simp [partner,side,colorEncode,encodeDecode,sign]

def grade (j : Int) : Sum (Term j) Unit → Int := Sum.elim raw (fun _ => j*(j-1))

theorem conserved (x : Sum (Term j) Unit) : grade j ((matchJ j).mate x) = grade j x := by
  change grade j (partner j x) = _
  cases x with
  | inr => simp [grade,partner,rawCost,decode,bits]
  | inl t =>
    have h : (encode t).val.length = t.ds.length := lenCombine _ _
    by_cases e : (encode t).val.length = 0
    · simp [partner,e,grade,rawCost,← h]
    · rw [partner,ite_eq_right e]
      simp [grade,rawCost,decode,bits,wire,len,h]
end Seven.Jacobi
#print axioms Seven.Jacobi.matchJ
#print axioms Seven.Jacobi.conserved
