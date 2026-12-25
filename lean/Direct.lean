import Packet
namespace Seven.Packet
namespace Direct
variable {p q r : Packet}
def lift (f : q.Obj → p.Obj) : Sum q.Obj r.Obj → Sum p.Obj r.Obj :=
  Sum.map f id

def route (m : Rel p q) (f : q.Obj → p.Obj) (n : Rel q r) :
    Sum p.Obj r.Obj → Sum p.Obj r.Obj
  | .inl x => match m.mate (.inl x) with
    | .inl y => .inl y
    | .inr y => lift (p:=p) (q:=q) (r:=r) f (n.mate (.inl y))
  | .inr z => lift (p:=p) (q:=q) (r:=r) f (n.mate (.inr z))

def compose (m : Rel p q) (f : q.Obj → p.Obj) (h : ∀ y, m.mate (.inr y) = .inl (f y))
    (n : Rel q r) : Rel p r := by
  let d := p.plus r.neg
  let e := q.plus r.neg
  let embed := lift (p:=p) (q:=q) (r:=r) f
  have toRight (y : q.Obj) : m.mate (.inl (f y)) = .inr y := by rw [← h,m.back]
  have next (a : e.Obj) : route (p:=p) (q:=q) (r:=r) m f n (embed a) = embed (n.mate a) := by
    cases a with
    | inl y =>
      change route (p:=p) (q:=q) (r:=r) m f n (.inl (f y)) = _
      rw [route,toRight]
    | inr z => rfl
  have agree (a : e.Obj) :
      d.sign (embed a) = e.sign a ∧ d.wt (embed a) = e.wt a ∧ d.ch (embed a) = e.ch a := by
    cases a with
    | inr z => exact ⟨rfl,rfl,rfl⟩
    | inl y =>
      have s := m.flip (.inr y)
      have w := m.weight (.inr y)
      have c := m.charge (.inr y)
      rw [h] at s w c
      exact ⟨s.trans (Bool.not_not _),w,c⟩
  let good (a : d.Obj) := route (p:=p) (q:=q) (r:=r) m f n (route (p:=p) (q:=q) (r:=r) m f n a) = a ∧
    d.sign (route (p:=p) (q:=q) (r:=r) m f n a) = !(d.sign a) ∧ d.wt (route (p:=p) (q:=q) (r:=r) m f n a) = d.wt a ∧
    d.ch (route (p:=p) (q:=q) (r:=r) m f n a) = d.ch a
  have valid (a : e.Obj) : good (embed a) := by
    unfold good
    rw [next,next,n.back,(agree _).1,(agree a).1,(agree _).2.1,(agree a).2.1,
      (agree _).2.2,(agree a).2.2]
    exact ⟨rfl,n.flip a,n.weight a,n.charge a⟩
  have allGood (a : d.Obj) : good a := by
    cases a with
    | inr z => exact valid (.inr z)
    | inl x =>
      cases v : m.mate (.inl x) with
      | inr y =>
        have b := m.back (.inl x)
        rw [v,h] at b
        rw [← Sum.inl.inj b]
        exact valid (.inl y)
      | inl y =>
        have b := m.back (.inl x)
        have s := m.flip (.inl x)
        have w := m.weight (.inl x)
        have c := m.charge (.inl x)
        rw [v] at b s w c
        have a1 : route (p:=p) (q:=q) (r:=r) m f n (.inl x) = .inl y := by rw [route,v]
        have a2 : route (p:=p) (q:=q) (r:=r) m f n (.inl y) = .inl x := by rw [route,b]
        unfold good
        rw [a1,a2]
        exact ⟨rfl,s,w,c⟩
  exact ⟨⟨route (p:=p) (q:=q) (r:=r) m f n,fun a => (allGood a).1,fun a => (allGood a).2.1⟩,
    fun a => (allGood a).2.2.1,fun a => (allGood a).2.2.2⟩
end Direct
end Seven.Packet
