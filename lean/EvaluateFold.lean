import FixedReduction
namespace Seven.Reduction
open Packet Gaussian Four Shift
abbrev offset (p : Packet) (d : Int) := {p with wt := fun x => p.wt x + d}
def offsetRel {p q : Packet} (m : Rel p q) (d : Int) : Rel (offset p d) (offset q d) where
  mate := m.mate
  back := m.back
  flip := m.flip
  weight := by
    let a := (offset p d).plus (offset q d).neg
    let e := p.plus q.neg
    have h (x : a.Obj) : a.wt x=e.wt x+d := by cases x <;> rfl
    intro x; change a.wt (m.mate x)=a.wt x
    rw [h,h]; exact congrArg (·+d) (m.weight x)
  charge := m.charge

abbrev sampled (k b : Nat) := family (fun l : Int => offset (anchor k l) (-(14*b*l)))
abbrev joined (k b : Nat) :=
  family (fun l : Int => offset (fiber (original k b) l) (-(14*b*l)))
def unfoldSample (k b : Nat) : Iso (reduced k b) (joined k b) where
  f x := ⟨index k b x,⟨x,rfl⟩⟩
  g x := x.2.val
  gf _ := rfl
  fg := by rintro ⟨l,⟨x,h⟩⟩; change index k b x=l at h; subst l; rfl
  color _ := rfl
  cost x := by
    change (reduced k b).wt x=(reduced k b).wt x+14*b*index k b x+ -(14*b*index k b x)
    omega
  deg := by rintro ((x|x)|x) <;> rfl

noncomputable def reduceSample (k b : Nat) (hk : k ≤ 2) : Rel (sampled k b) (reduced k b) :=
  Iso.transport (Iso.idIso _) (unfoldSample k b)
    (familyRel (p:=fun l => offset (anchor k l) (-(14*b*l)))
      (q:=fun l => offset (fiber (original k b) l) (-(14*b*l)))
      (fun l => offsetRel (fromAnchor k b hk l) _))

theorem foldEstimate (k b : Nat) (hk : k ≤ 2) (hb : b ≤ 6) (l : Int) :
    let c := foldCost k (l%4) (l/4) + -(14*b*l);
    -c-3000 ≤ l ∧ l ≤ c+3000 := by
  let r := l%4
  let d := l/4
  let a := (k:Int)-3+7*r-4*b
  have hr : 0 ≤ r ∧ r ≤ 3 := by unfold r; omega
  have hl : l=r+4*d := by unfold r d; omega
  have ha : -27 ≤ a ∧ a ≤ 20 := by unfold a; omega
  have t : b*r ≤ 18 := by
    have y := Int.mul_le_mul_of_nonneg_left hr.2 (Int.natCast_nonneg b)
    omega
  have eq : foldCost k r d+ -(14*b*l)=196*(d*d)+14*(d*a)-14*(b*r) := by
    unfold foldCost a
    rw [hl]; grind
  change -(foldCost k r d + -(14*b*l))-3000 ≤ l ∧ l ≤ foldCost k r d + -(14*b*l)+3000
  rw [eq]
  by_cases h : 0 ≤ d
  · have e := Int.mul_le_mul_of_nonneg_left ha.1 h
    have p : 0 ≤ d*d-3*d+2 := by
      have := Gaussian.positive (d-1); grind
    omega
  · have e := Int.mul_le_mul_of_nonneg_left ha.2 (show 0 ≤ -d by omega)
    have e' : -(d*a) ≤ -20*d := by grind
    have p : 0 ≤ d*d+3*d+2 := by
      have := Gaussian.positive (d+2); grind
    omega

theorem estimate (k b : Nat) (hk : k ≤ 2) (hb : b ≤ 6) (x : (sampled k b).Obj) :
    -(sampled k b).wt x-3000 ≤ x.1 ∧ x.1 ≤ (sampled k b).wt x+3000 := by
  rcases x with ⟨l,p,z⟩
  have t := foldEstimate k b hk hb l
  have a : 0 ≤ tri p.val.1 := Gaussian.positive _
  have u : 0 ≤ inverseEuler.wt z := by
    change 0 ≤ 14*((z.1.size:Int)+z.2.1.size+z.2.2.size); omega
  let c := 7*tri p.val.1+2*(p.val.2.size:Int)+foldCost k (l%4) (l/4)+inverseEuler.wt z+ -(14*b*l)
  change -c-3000 ≤ l ∧ l ≤ c+3000
  unfold c; dsimp only at t; omega

theorem sampledFinite (k b : Nat) (hk : k ≤ 2) (hb : b ≤ 6) :
    Proper (sampled k b).wt := by
  refine ⟨⟨-3000,fun x => by have := estimate k b hk hb x; omega⟩,?_⟩
  intro n
  let I := {l : Int // -n-3000 ≤ l ∧ l ≤ n+3000}
  have hi : Listed I := finiteInt _ _ (fun _ h => h)
  let R := fun l => offset (anchor k l) (-(14*b*l))
  have h (l) : Proper (R l).wt := ((finiteW _ _ _).add reciprocalProper).offset _
  let V (i : I) := {x : (R i.val).Obj // (R i.val).wt x ≤ n}
  have hv : Listed ((i : I) × V i) := hi.sigma (fun i => (h i.val).2 n)
  let forget : ((i : I) × V i) → (sampled k b).Obj := fun x => ⟨x.1.val,x.2.val⟩
  apply hv.emb (fun x => ⟨⟨x.val.1,by have := estimate k b hk hb x.val; have := x.property; omega⟩,
    ⟨x.val.2,x.property⟩⟩)
  intro x y e
  exact Subtype.ext (congrArg forget e)

noncomputable def evaluateFold (k b : Nat) (hk : k ≤ 2) (hb : b ≤ 6) :
    Rel (sampled k b) (value k b) :=
  Exit.Differential.through (reduceSample k b hk) (sampleMatch k b)
    (sampledFinite k b hk hb) (reducedProper k b hk) (valueProper k b)
end Seven.Reduction
