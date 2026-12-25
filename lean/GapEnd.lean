import ProductJ
import PacketIso
namespace Seven.Reduction
open Packet Iso

abbrev rays (k b : Nat) : Packet :=
  let p := (Rays.node k b).times inverseEuler
  {p with ch := fun x => rayCharge x.1, wt := fun x => p.wt x+14*b*rayCharge x.1}
abbrev before (k b : Nat) := (rays k b).plus (trunc k b)
abbrev afterGap (k b : Nat) := (rays k b).plus (gaps k b)
def collect (k b : Nat) : (original k b).Obj → (afterGap k b).Obj
  | .inl (.inl x) => .inl x
  | .inl (.inr ⟨i,x⟩) => .inr ⟨⟨i.val,by omega⟩,x⟩
  | .inr x => .inr ⟨⟨b,by omega⟩,ungroup x⟩
def distributeGap (k b : Nat) (i : Nat) (h : i<b+1) (x : (holes k i).Obj) :
    (original k b).Obj :=
  if e : i<b then .inl (.inr ⟨⟨i,e⟩,x⟩)
  else .inr (regroup (k:=k) (b:=b) (by
    have a : i=b := by omega
    subst i; exact x))

def unpack (k b : Nat) : (afterGap k b).Obj → (original k b).Obj
  | .inl x => .inl (.inl x)
  | .inr ⟨i,x⟩ => distributeGap k b i.val i.isLt x

theorem lower (k b i : Nat) (h : i<b) (x : (holes k i).Obj) :
    distributeGap k b i (by omega) x = .inl (.inr ⟨⟨i,h⟩,x⟩) := by
  unfold distributeGap; rw [dite_eq_left h]
theorem finalGap (k b : Nat) (x : (holes k b).Obj) :
    distributeGap k b b (by omega) x = .inr (regroup x) := by
  unfold distributeGap; rw [dite_eq_right (by omega)]

theorem again (k b : Nat) (x : (original k b).Obj) : unpack k b (collect k b x)=x := by
  rcases x with (x|⟨i,x⟩)|x
  · rfl
  · exact lower k b i.val i.isLt x
  · exact finalGap k b (ungroup x)
theorem back (k b : Nat) (x : (afterGap k b).Obj) : collect k b (unpack k b x)=x := by
  rcases x with x|⟨⟨i,h⟩,x⟩
  · rfl
  · change collect k b (distributeGap k b i h x) = _
    by_cases a : i<b
    · rw [lower k b i a]; rfl
    · have e : i=b := by omega
      subst i; rw [finalGap]; rfl

def gapIso (k b : Nat) : Iso (original k b) (afterGap k b) where
  f := collect k b
  g := unpack k b
  gf := again k b
  fg := back k b
  color := by
    rintro ((x|⟨i,x⟩)|x)
    · rfl
    · rfl
    · exact regroupSign (k:=k) (b:=b) (ungroup x)
  cost := by
    rintro ((x|⟨i,x⟩)|x)
    · rfl
    · exact deletedOriginal k i.val b x
    · change (surviving k b).wt x+14*b*gapCharge (k:=k) (n:=b) (b:=b) (ungroup x) =
        (holes k b).wt (ungroup x)
      have e : (surviving k b).wt x=(atGap k b b).wt (ungroup x) := regroupWeight (ungroup x)
      rw [e]
      exact deletedOriginal k b b (ungroup x)
  deg := by
    rintro ((x|⟨i,x⟩)|x)
    · rfl
    · exact Int.sub_eq_add_neg
    · exact Int.sub_eq_add_neg

noncomputable def reduceGaps (k b : Nat) : Rel (before k b) (original k b) :=
  transport (idIso _) (gapIso k b) (parallelRel (reflRel (rays k b)) (eliminateThrough k b))
end Seven.Reduction
