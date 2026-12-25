import Reindex
import Multiplicity
namespace Seven.Bit
open Jacobi

def empty : Strict 0 where
  n := 0
  a _ := 0
  dec := by intros; omega
  minPart _ _ := Nat.zero_le _
  tail _ _ := rfl

def size (s : Strict 0) := total s.a s.n + s.n

def fromBits : List Bool → Strict 0
  | [] => empty
  | c::bs => merge c (fromBits bs)
noncomputable def toBits : Nat → Strict 0 → List Bool
  | 0,_ => []
  | k+1,s => (splitZero.f s).1 :: toBits k (splitZero.f s).2

theorem mergeSplit (s : Strict 0) : merge (splitZero.f s).1 (splitZero.f s).2 = s :=
  splitZero.gf _
theorem splitMerge (c : Bool) (s : Strict 0) : splitZero.f (merge c s) = (c,s) :=
  splitZero.fg (c,s)

theorem bitLength (k : Nat) (s : Strict 0) : (toBits k s).length = k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp [toBits,ih]
theorem decodeBits (bs : List Bool) : toBits bs.length (fromBits bs) = bs := by
  induction bs with
  | nil => rfl
  | cons c bs ih => simp [fromBits,toBits,splitMerge,ih]

theorem encodeBits (k : Nat) (s : Strict 0) (e : size s ≤ k) :
    fromBits (toBits k s) = s := by
  induction k generalizing s with
  | zero =>
    unfold size at e
    have h : s.n = 0 := by omega
    apply strictExt
    · exact h.symm
    · intro i; exact (s.tail i (by omega)).symm
  | succ k ih =>
    obtain ⟨c,t,h⟩ : ∃ c t, splitZero.f s = (c,t) := ⟨_,_,rfl⟩
    have r := mergeSplit s
    rw [h] at r
    change merge c t = s at r
    rw [toBits,h,fromBits]
    rw [← r] at e
    unfold size at e
    rw [mergeCost,mergeN] at e
    have z : size t ≤ k := by
      unfold size
      by_cases a : t.n = 0
      · simp [a,total]
      · omega
    exact (congrArg (merge c) (ih t z)).trans r

theorem price (bs : List Bool) (j : Nat) :
    Euler.distinctCost j bs = total (fromBits bs).a (fromBits bs).n + j*(fromBits bs).n := by
  induction bs generalizing j with
  | nil => simp [fromBits,empty,total,Euler.distinctCost]
  | cons c bs ih =>
    rw [Euler.distinctCost,ih,fromBits,mergeCost,mergeN]
    grind

theorem priceOne (bs : List Bool) : Euler.distinctCost 1 bs = size (fromBits bs) := by
  rw [price,Nat.one_mul]; rfl
theorem bitParity (bs : List Bool) :
    Euler.parity bs = decide ((fromBits bs).n%2=1) := by
  induction bs with
  | nil => rfl
  | cons c bs ih =>
    rw [Euler.parity,ih,fromBits,mergeN]
    cases c <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

abbrev Contents := Strict 0 × Rows
def costE (p : Contents) := size p.1 + p.2.size
def signE (p : Contents) := decide (p.1.n%2=1)

noncomputable def encode (p : Contents) : Jacobi.Stream := by
  let bs := toBits (costE p) p.1
  have len : bs.length = costE p := bitLength _ _
  have h : p.2.size ≤ bs.length := by rw [len]; unfold costE; omega
  refine ⟨Euler.combine bs p.2.star.row,?_⟩
  rw [Euler.lenCombine,Euler.weight,Euler.bitsCombine,Euler.backOrdinary _ _ h,priceOne,len]
  have e : fromBits bs = p.1 := encodeBits _ _ (by unfold costE; omega)
  rw [e]; rfl

noncomputable def decodeE (s : Jacobi.Stream) : Contents :=
  (fromBits (Euler.bits s.val),Euler.ordinary s.val)
theorem decodeCost (s : Jacobi.Stream) : costE (decodeE s) = s.val.length := by
  dsimp [decodeE,costE]
  rw [← priceOne,← Euler.weight, s.property]
theorem decodeSign (s : Jacobi.Stream) : signE (decodeE s) = Euler.sign s.val := by
  dsimp [decodeE,signE]
  rw [Euler.signBits,bitParity]

theorem encodeDecodeE (s : Jacobi.Stream) : encode (decodeE s) = s := by
  apply Subtype.ext
  change Euler.combine (toBits (costE (decodeE s)) (fromBits (Euler.bits s.val)))
    (Euler.ordinary s.val).star.row = s.val
  have e : costE (decodeE s) = (Euler.bits s.val).length := by rw [decodeCost]; simp [Euler.bits]
  rw [e,decodeBits,Euler.ordinaryBack]

theorem decodeEncodeE (p : Contents) : decodeE (encode p) = p := by
  let bs := toBits (costE p) p.1
  have l : bs.length = costE p := bitLength _ _
  have h : p.2.size ≤ bs.length := by rw [l]; unfold costE; omega
  change (fromBits (Euler.bits (Euler.combine bs p.2.star.row)),
    Euler.ordinary (Euler.combine bs p.2.star.row)) = p
  rw [Euler.bitsCombine,Euler.backOrdinary _ _ h]
  have e : fromBits bs = p.1 := encodeBits _ _ (by unfold costE; omega)
  rw [e]

theorem encodeCost (p : Contents) : (encode p).val.length = costE p := by
  rw [← decodeCost,decodeEncodeE]
theorem encodeSign (p : Contents) : Euler.sign (encode p).val = signE p := by
  rw [← decodeSign,decodeEncodeE]

noncomputable def turnE (p : Contents) := decodeE (Jacobi.wire (encode p))
theorem backE (p : Contents) : turnE (turnE p) = p := by
  unfold turnE
  rw [encodeDecodeE,Jacobi.wired,decodeEncodeE]
theorem wtE (p : Contents) : costE (turnE p) = costE p := by
  unfold turnE
  rw [decodeCost]
  exact (Euler.len _).trans (encodeCost p)

theorem flipE (p : Contents) (e : costE p ≠ 0) : signE (turnE p) = !(signE p) := by
  unfold turnE
  rw [decodeSign,← encodeSign p]
  exact Euler.reverse _ 1 (by rw [← (encode p).property,encodeCost]; exact e)

noncomputable def blank := decodeE ⟨[],rfl⟩
theorem blankCost : costE blank = 0 := decodeCost _
theorem blankSign : signE blank = false := decodeSign _
theorem emptyUnique (x : Contents) (e : costE x = 0) : x = blank := by
  have h : encode x = (⟨[],rfl⟩ : Jacobi.Stream) :=
    Subtype.ext (List.eq_nil_of_length_eq_zero ((encodeCost x).trans e))
  exact (decodeEncodeE x).symm.trans (congrArg decodeE h)
end Seven.Bit
#print axioms Seven.Bit.flipE
