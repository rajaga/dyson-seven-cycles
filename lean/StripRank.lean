import Threshold
namespace Seven.Reduction.Mark
open Packet Gaussian Quint.Rows7 Jacobi Bit
noncomputable abbrev charged : Packet :=
  {three.obj with ch := fun t => (t.1.1.n:Int)-t.2.1.1.n}
noncomputable abbrev stripped (k : Nat) := charged.times (threshold k)
abbrev rest (k : Nat) : Packet where
  Obj := Strict 0 × Strict 0 × (threshold k).Obj × inverseEuler.Obj
  wt x := 14*((size x.1:Int)+size x.2.1)+(threshold k).wt x.2.2.1+inverseEuler.wt x.2.2.2
  sign x := xor (decide (x.1.n%2=1)) (decide (x.2.1.n%2=1))
  ch x := start k x.2.2.1.val-x.1.n
noncomputable abbrev both (k : Nat) := (raw k).plus (stripped k).neg
abbrev box (k : Nat) := (packet 0).times (rest k)
noncomputable def enter (k : Nat) : (both k).Obj → (box k).Obj
  | .inl ((a,b,c),n,p,z) => (.inl (n,a),b,c,p,z)
  | .inr (((a,x),(b,y),(c,z)),p) => (.inr (up a),b,c,p,x,y,z)
noncomputable def leave (k : Nat) : (box k).Obj → (both k).Obj
  | (.inl (n,a),b,c,p,z) => .inl ((a,b,c),n,p,z)
  | (.inr g,b,c,p,x,y,z) => .inr (((down g,x),(b,y),(c,z)),p)
noncomputable def strip (k : Nat) : Rel (raw k) (stripped k) := by
  apply pullCancel (p:=both k) (spectator (delete 0) (rest k)) (enter k) (leave k)
  · rintro (x|⟨⟨⟨a,x⟩,b,c⟩,p⟩)
    · rfl
    · simp only [enter,leave,downUp]
  · rintro ⟨x|g,y⟩
    · rfl
    · simp only [enter,leave,upDown]
  · rintro (⟨⟨a,b,c⟩,n,p,z⟩|⟨⟨⟨a,x⟩,⟨b,y⟩,⟨c,z⟩⟩,p⟩)
    · have add (a b : Nat) : decide ((a+b)%2=1) = xor (decide (a%2=1)) (decide (b%2=1)) := by
        by_cases u : a%2=1 <;> by_cases v : b%2=1 <;> simp [u,v] <;> omega
      change xor (xor (decide ((a.n+b.n)%2=1)) (decide (c.n%2=1))) false =
        xor (decide (a.n%2=1)) (xor (decide (b.n%2=1)) (decide (c.n%2=1)))
      rw [add]; cases decide (a.n%2=1) <;> cases decide (b.n%2=1) <;> cases decide (c.n%2=1) <;> rfl
    · change (!(xor (xor (decide (a.n%2=1)) (xor (decide (b.n%2=1)) (decide (c.n%2=1)))) false)) =
        xor (!(decide (a.n%2=1))) (xor (decide (b.n%2=1)) (decide (c.n%2=1)))
      cases decide (a.n%2=1) <;> cases decide (b.n%2=1) <;> cases decide (c.n%2=1) <;> rfl
  · rintro (⟨⟨a,b,c⟩,n,p,z⟩|⟨⟨⟨a,x⟩,⟨b,y⟩,⟨c,z⟩⟩,p⟩)
    · change 14*((Seven.total a.a a.n:Int)+size b+size c)+((threshold k).wt p+inverseEuler.wt z) =
        14*((0*n+Seven.total a.a a.n:Nat):Int)+(14*((size b:Int)+size c)+(threshold k).wt p+inverseEuler.wt z)
      omega
    · change 14*((costE (a,x)+(costE (b,y)+costE (c,z)):Nat):Int)+(threshold k).wt p =
        14*(Seven.total (up a).s.a (up a).s.n:Int)+(14*((size b:Int)+size c)+(threshold k).wt p+
          14*((x.size:Int)+y.size+z.size))
      rw [upCost]; simp only [costE,size]; omega
  · rintro (⟨⟨a,b,c⟩,n,p,z⟩|⟨⟨⟨a,x⟩,⟨b,y⟩,⟨c,z⟩⟩,p⟩)
    · change (a.n:Int)-b.n+(n+start k p.val)=((n+a.n:Nat):Int)+(start k p.val-b.n)
      omega
    · change (a.n:Int)-b.n+start k p.val=a.n+(start k p.val-b.n)
      omega

theorem chargedFinite : Proper charged.wt := by
  have h := staircaseProper.add ordinaryProper
  apply smaller (h.add (h.add h)) id (fun _ _ e => e) 21
  rintro ⟨⟨a,x⟩,⟨b,y⟩,⟨c,z⟩⟩
  have u := gapLower 0 a
  have v := gapLower 0 b
  have w := gapLower 0 c
  change (a.n:Int)+a.rest.size+x.size+(b.n+b.rest.size+y.size+(c.n+(c.rest.size:Int)+z.size)) ≤
    14*((costE (a,x)+(costE (b,y)+costE (c,z)):Nat):Int)+21
  simp only [costE,size]; omega

theorem strippedFinite (k : Nat) : Proper (stripped k).wt :=
  chargedFinite.add Exit.Differential.Plan.dFinite5

noncomputable def shorten (k : Nat) : Rel (Wsource k) (stripped k) :=
  assemble fun w l => Match.chain (endpoints (jacobiStep k) w l) (endpoints (strip k) w l)
    (sourceSlice k w l) (rawSlices k w l) (listedSlot (strippedFinite k) w l)
end Seven.Reduction.Mark
