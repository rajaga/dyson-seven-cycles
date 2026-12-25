import Zero
namespace Seven.Four
open Packet Reduction Shift Gaussian

abbrev W (k : Nat) (L off : Int) : Packet where
  Obj := {x : Int × Rows // x.2.size%7=5 ∧ x.2.rank ≤ (k:Int)+7*(L-x.1)}
  sign x := color x.val.1
  wt x := 7*tri x.val.1 + 2*x.val.2.size + off
  ch _ := 0

theorem finiteW (k : Nat) (L off : Int) : Proper (W k L off).wt := by
  apply smaller ((Rays.jacProper 0).add ordinaryProper) (fun x => x.val)
    (fun _ _ h => Subtype.ext h) (-off)
  intro x
  change Evaluation.jc 0 x.val.1 + (x.val.2.size:Int) ≤
    7*tri x.val.1+2*x.val.2.size+off+ -off
  unfold Evaluation.jc; omega

abbrev debt (k : Nat) (L : Int) := 14*(11+(k:Int)+7*L)
abbrev leftPair (k : Nat) (L : Int) :=
  (W k L (debt k L)).plus (neg (W k (L+4) 0))

abbrev headAt (k : Nat) (L : Int) : Packet :=
  {remnant k L with wt := fun x => (remnant k L).wt x + 14*(11+(k:Int)), ch := fun _ => 0}

abbrev convolved (k : Nat) (L : Int) : Packet where
  Obj := (j : Int) × ((Both k (L-j)).plus (neg (last k (L-j)))).Obj
  sign x := xor (color x.1)
    (((Both k (L-x.1)).plus (neg (last k (L-x.1)))).sign x.2)
  wt x := 7*tri x.1+98*x.1+
    (((Both k (L-x.1)).plus (neg (last k (L-x.1)))).wt x.2)+14*(11+(k:Int))
  ch _ := 0

noncomputable def conv (k : Nat) (hk : k ≤ 2) (L : Int) : (convolved k L).Cancel := by
  let m (j : Int) := sevenTerms k hk (L-j)
  refine ⟨⟨fun x => ⟨x.1,(m x.1).mate x.2⟩,?_,?_⟩,?_,?_⟩
  · rintro ⟨j,x⟩; simp [Match.back]
  · rintro ⟨j,x⟩
    let p := (Both k (L-j)).plus (neg (last k (L-j)))
    change xor (color j) (p.sign ((m j).mate x)) = !(xor (color j) (p.sign x))
    have r : p.sign ((m j).mate x) = !(p.sign x) := (m j).flip _
    rw [r]; cases color j <;> cases p.sign x <;> rfl
  · rintro ⟨j,x⟩
    exact congrArg (fun z => 7*tri j+98*j+z+14*(11+(k:Int))) ((m j).weight x)
  · intro x; rfl

abbrev Scene (k : Nat) (L : Int) := (leftPair k L).plus (neg (headAt k L))

def into (k : Nat) (L : Int) : (Scene k L).Obj → (convolved k L).Obj
  | .inl (.inl x) => ⟨x.val.1,.inl (.inl ⟨x.val.2,x.property⟩)⟩
  | .inl (.inr x) => ⟨x.val.1-7,.inl (.inr ⟨x.val.2,x.property.1,by
      rw [show L-(x.val.1-7)-3=L+4-x.val.1 by omega]; exact x.property.2⟩)⟩
  | .inr x => ⟨x.1,.inr x.2⟩

def out (k : Nat) (L : Int) : (convolved k L).Obj → (Scene k L).Obj
  | ⟨j,.inl (.inl x)⟩ => .inl (.inl ⟨(j,x.val),x.property⟩)
  | ⟨j,.inl (.inr x)⟩ => .inl (.inr ⟨(j+7,x.val),x.property.1,by
      change x.val.rank ≤ (k:Int)+7*(L+4-(j+7))
      rw [show L+4-(j+7)=L-j-3 by omega]; exact x.property.2⟩)
  | ⟨j,.inr x⟩ => .inr (j,x)

theorem backInto (k : Nat) (L : Int) (x : (Scene k L).Obj) :
    out k L (into k L x) = x := by
  rcases x with (x|x)|x
  · rfl
  · apply congrArg Sum.inl; apply congrArg Sum.inr; apply Subtype.ext
    change (x.val.1-7+7,x.val.2) = x.val
    rw [Int.sub_add_cancel]
  · rfl

theorem backOut (k : Nat) (L : Int) (x : (convolved k L).Obj) :
    into k L (out k L x) = x := by
  rcases x with ⟨j,(x|x)|x⟩
  · rfl
  · have aux (i : Int) (h : i=j) (p : Cutoff k (L-i-3)) (t : p.val=x.val) :
        (⟨i,.inl (.inr p)⟩ : (convolved k L).Obj) = ⟨j,.inl (.inr x)⟩ := by
      subst i; rw [Subtype.ext t]
    exact aux _ (Int.add_sub_cancel j 7) _ rfl
  · rfl

noncomputable def convolve (k : Nat) (hk : k ≤ 2) (L : Int) : (Scene k L).Cancel := by
  apply pullCancel (conv k hk L) (into k L) (out k L) (backInto k L) (backOut k L)
  · rintro ((x|x)|x)
    · change color x.val.1 = xor (color x.val.1) false
      cases color x.val.1 <;> rfl
    · change (!(color x.val.1)) = xor (color (x.val.1-7)) false
      have e := signs (x.val.1-7)
      rw [Int.sub_add_cancel] at e
      rw [e]; cases color (x.val.1-7) <;> rfl
    · change (!(xor (color x.1) (color x.2.val.val.1))) =
        xor (color x.1) (!(color x.2.val.val.1))
      cases color x.1 <;> cases color x.2.val.val.1 <;> rfl
  · rintro ((x|x)|x)
    · change 7*tri x.val.1+2*(x.val.2.size:Int)+debt k L =
        7*tri x.val.1+98*x.val.1+(98*(L-x.val.1)+2*x.val.2.size)+14*(11+(k:Int))
      unfold debt; omega
    · have e := leftSecond k (x.val.1-7)
      rw [Int.sub_add_cancel] at e
      change 7*tri x.val.1+2*(x.val.2.size:Int)+0 =
        7*tri (x.val.1-7)+98*(x.val.1-7)+(14*(10-(k:Int))+2*x.val.2.size)+14*(11+(k:Int))
      omega
    · rfl
  · rintro ((x|x)|x) <;> rfl

noncomputable def shiftFour (k : Nat) (hk : k ≤ 2) (L : Int) :
    Rel (W k L (debt k L)) (W k (L+4) 0) := by
  let a := leftPair k L
  let b := headAt k L
  let r := clearRight k L
  let m : b.Cancel := {
    mate := r.mate
    back := r.back
    flip := r.flip
    weight := fun x => congrArg (fun z => z+14*(11+(k:Int))) (r.weight x)
    charge := fun _ => rfl }
  have ha : Proper a.wt := (finiteW _ _ _).union (finiteW _ _ _)
  have hb : Proper b.wt := (remnantFinite k L).offset _
  apply gather a (by intro x; cases x <;> rfl)
  intro w
  let t : Match (SlotAt b w 0) (fun x => !(tone b w 0 x)) := {
    mate := (slice m w 0).mate
    back := (slice m w 0).back
    flip := fun x => congrArg Bool.not ((slice m w 0).flip x) }
  exact Match.cancel (endpoints (convolve k hk L) w 0) t
    ((listedSlot ha w 0).sum (listedSlot hb w 0))

noncomputable def shiftWithEuler (k : Nat) (hk : k ≤ 2) (L : Int) :=
  spectator (shiftFour k hk L) inverseEuler
end Seven.Four
