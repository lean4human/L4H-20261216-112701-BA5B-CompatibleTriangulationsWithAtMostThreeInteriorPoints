import Target
import Small
import Visibility
import MeshCriteria

/- ThreeData -/
namespace CT

structure Drawing {n h : ℕ} (p : Fin n → CTPoint) where
  v : ℕ → Fin n
  u : Fin 3 → Fin n
  hv : HullOrder p h v
  bv : ∀ a, a ∈ ctBoundary p ↔ ∃ i < h, v i = a
  hu : Function.Injective u
  bu : ∀ a, a ∉ ctBoundary p ↔ ∃ i, u i = a
  hi : ∀ j, Inside p h v (p (u j))
  hos : 0 < ctDet (p (u 0)) (p (u 1)) (p (u 2))
  hne : ∀ i < h, ∀ j : Fin 3,
    ctDet (p (u j)) (p (u (j+1))) (p (v i)) ≠ 0
  hm : ∀ i < h, ∃ j : Fin 3,
    ctDet (p (u j)) (p (u (j+1))) (p (v i)) < 0
  he : ∀ j : Fin 3, ∃ i < h,
    ctDet (p (u j)) (p (u (j+1))) (p (v i)) < 0
  ht : ∀ i j k : ℕ, i < j → j < k → k < h →
    0 < ctDet (p (v i)) (p (v j)) (p (v k))

private theorem orderedInner {n : ℕ} {p : Fin n → CTPoint}
    (gp : ctGeneral p) (hk : n - (ctBoundary p).ncard = 3) :
    ∃ u : Fin 3 → Fin n, Function.Injective u ∧
      (∀ a, a ∉ ctBoundary p ↔ ∃ i, u i = a) ∧
      0 < ctDet (p (u 0)) (p (u 1)) (p (u 2)) := by
  obtain ⟨u, hu, bu⟩ := labelInner hk
  have hdet := gp.2 (u 0) (u 1) (u 2)
    (hu.ne (by decide)) (hu.ne (by decide)) (hu.ne (by decide))
  rcases hdet.lt_or_gt with hneg | hpos
  · let σ : Fin 3 → Fin 3 := fun i => if i = 0 then 0 else if i = 1 then 2 else 1
    have hinv : Function.Involutive σ := by
      change ∀ i, σ (σ i) = i
      unfold σ
      decide
    refine ⟨u ∘ σ, hu.comp hinv.injective, ?_, ?_⟩
    · intro a
      rw [bu a]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨σ i, congrArg u (hinv i)⟩
      · rintro ⟨i, hi⟩
        exact ⟨σ i, hi⟩
    · change 0 < ctDet (p (u 0)) (p (u 2)) (p (u 1))
      unfold ctDet at hneg ⊢
      linarith
  exact ⟨u, hu, bu, hpos⟩

theorem drawing {n h : ℕ} {p : Fin n → CTPoint} (hn : 3 ≤ n)
    (gp : ctGeneral p) (eq : (ctBoundary p).ncard = h) (hk : n - h = 3) :
    Nonempty (Drawing (h := h) p) := by
  subst h
  obtain ⟨v, hv, htri, bv⟩ := CT.enumerate hn gp
  obtain ⟨u, hu, bu, hos⟩ := orderedInner gp hk
  have hi (j : Fin 3) : u j ∉ ctBoundary p := (bu _).mpr ⟨j, rfl⟩
  have hnext : ∀ j : Fin 3, j ≠ j+1 := by decide
  have hstep (j : Fin 3) : u j ≠ u (j+1) := hu.ne (hnext j)
  refine ⟨⟨v, u, hv, bv, hu, bu, fun j => innerInside gp hv bv (hi j), hos, ?_,
    seesSome gp hv bv hi hos, fun j => seesEdge gp hv bv (hi j) (hstep j), htri⟩⟩
  intro i ih j
  have hb : v i ∈ ctBoundary p := (bv _).mpr ⟨i, ih, rfl⟩
  have hd (r : Fin 3) : u r ≠ v i := fun e => hi r (e.symm ▸ hb)
  exact gp.2 _ _ _ (hstep j) (hd (j+1)) (hd j).symm

end CT

/- Correspond -/
namespace CT
namespace Drawing
variable {n h : ℕ} {p q : Fin n → CTPoint} (d : Drawing (h := h) p) (e : Drawing (h := h) q)

def sees (k : Fin h) (j : Fin 3) :=
  ctDet (p (d.u j)) (p (d.u (j+1))) (p (d.v k.val)) < 0

theorem ordered : SlotOrder d.sees := by
  obtain ⟨s,hs,rest⟩ := maskOrder d.hv d.hi d.ht d.hos d.hne d.hm
  exact ⟨s,fun k => hs _ k.isLt,rest⟩

theorem seen (j : Fin 3) : ∃ k, d.sees k j := by
  obtain ⟨i,hi,a⟩ := d.he j
  exact ⟨⟨i,hi⟩,a⟩

theorem back {k : Fin h} {j : Fin 3} (hn : ¬ d.sees k j) :
    ctDet (p (d.u (j+1))) (p (d.u j)) (p (d.v k.val)) < 0 := by
  have hp := lt_of_le_of_ne (not_lt.mp (show ¬ ctDet (p (d.u j)) (p (d.u (j+1)))
      (p (d.v k.val)) < 0 from hn)) (d.hne _ k.isLt j).symm
  unfold ctDet at *
  linarith

theorem central (i : Fin 3) : 0 < ctDet (p (d.u i)) (p (d.u (i+1))) (p (d.u (i+2))) := by
  have hc := d.hos
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i
  rcases hi with rfl|rfl|rfl
  · exact hc
  · change 0 < ctDet (p (d.u 1)) (p (d.u 2)) (p (d.u 0))
    unfold ctDet at *
    linarith
  · change 0 < ctDet (p (d.u 2)) (p (d.u 0)) (p (d.u 1))
    unfold ctDet at *
    linarith

def ix (j : Fin 3) (rev : Bool) (k : Fin 3) := j + (if rev then -k else k)

theorem correspond (gq : ctGeneral q) (i j : Fin 3) (rev : Bool) :
    ∃ f : Fin n ≃ Fin n, ctGeneral (q ∘ f) ∧ HullOrder (q ∘ f) h d.v ∧
      (∀ x, (∃ r < h, d.v r = x) ∨ x = d.u i ∨ x = d.u (i+1) ∨ x = d.u (i+2)) ∧
      (∀ x, x = d.u i ∨ x = d.u (i+1) ∨ x = d.u (i+2) →
        Inside p h d.v (p x) ∧ Inside (q ∘ f) h d.v (q (f x))) ∧
      (∀ r, f (roll h d.v r) = roll h e.v r) ∧
      f (d.u i) = e.u j ∧ f (d.u (i+1)) = e.u (ix j rev 1) ∧
      f (d.u (i+2)) = e.u (ix j rev 2) := by
  have inj : ∀ r s, Function.Injective (ix r s) := by
    unfold Function.Injective
    decide
  have sur : ∀ r s, Function.Surjective (ix r s) := by
    unfold Function.Surjective
    decide
  have bu {p' : Fin n → CTPoint} (D : Drawing (h := h) p') (r s) (a : Fin n) :
      a ∉ ctBoundary p' ↔ ∃ k, (D.u ∘ ix r s) k = a := by
    rw [D.bu]
    constructor
    · rintro ⟨k,rfl⟩
      obtain ⟨l,rfl⟩ := sur r s k
      exact ⟨l,rfl⟩
    · rintro ⟨k,rfl⟩
      exact ⟨_,rfl⟩
  obtain ⟨f,fv,fu,hf⟩ := relabel d.hv e.hv d.bv e.bv
    (d.hu.comp (inj i false)) (e.hu.comp (inj j rev)) (bu d i false) (bu e j rev)
  have fu' (k : Fin 3) : f (d.u (i+k)) = e.u (ix j rev k) := fu k
  have z : ∀ r s, ix r s 0 = r := by decide
  have f0 := fu 0
  simp only [Function.comp_apply,z] at f0
  have ins (r : Fin 3) : Inside p h d.v (p (d.u r)) ∧
      Inside (q ∘ f) h d.v (q (f (d.u r))) := by
    refine ⟨d.hi r,?_⟩
    obtain ⟨k,rfl⟩ := sur i false r
    intro l hl
    simp only [Function.comp_apply,fv l hl.le,fv (l+1) hl]
    exact (show f (d.u (ix i false k)) = e.u (ix j rev k) from fu k).symm ▸ e.hi _ l hl
  refine ⟨f,⟨gq.1.comp f.injective,fun a b c ab bc ca => gq.2 _ _ _
    (f.injective.ne ab) (f.injective.ne bc) (f.injective.ne ca)⟩,hf,?_,?_,?_,f0,fu' 1,fu' 2⟩
  · intro x
    by_cases hx : x ∈ ctBoundary p
    · exact .inl ((d.bv x).mp hx)
    right
    obtain ⟨k,rfl⟩ := (bu d i false x).mp hx
    have hk := (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) k
    rcases hk with rfl|rfl|rfl
    · exact .inl (by simp [z])
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rintro x (rfl|rfl|rfl) <;> exact ins _
  · intro r
    exact fv _ (Nat.mod_lt r (by have := d.hv.1; omega : 0 < h)).le


end Drawing
end CT

/- ThreeWalk -/
namespace CT

variable {I : Type} [Fintype I] {p q : I → CTPoint} {v : ℕ → I} {h : ℕ} {a b c : I}

theorem triWalk
    (gp : ctGeneral p) (gq : ctGeneral q) (hp : HullOrder p h v) (hq : HullOrder q h v)
    (allv : ∀ i, (∃ j < h, v j = i) ∨ i = a ∨ i = b ∨ i = c)
    (ins : ∀ i, i = a ∨ i = b ∨ i = c → Inside p h v (p i) ∧ Inside q h v (q i))
    {x y z : ℕ} (hx : x < h) (xy : x ≤ y) (yz : y ≤ z) (ze : z ≤ x+h)
    (sx : Step p q (roll h v x) a b) (sy : Step p q (roll h v y) b c)
    (sz : Step p q (roll h v z) c a) (cp : Face.pos p ⟨a,b,c⟩)
    (cq : Face.pos q ⟨a,b,c⟩) : ctCompatible p q := by
  have hh := Nat.zero_lt_of_lt hx
  have he := hp.2.1
  obtain ⟨pa,qa⟩ := ins a (.inl rfl)
  obtain ⟨pb,qb⟩ := ins b (.inr (.inl rfl))
  obtain ⟨pc,qc⟩ := ins c (.inr (.inr rfl))
  have ax := roll_arc xy hh he pb qb
  have ay := roll_arc yz hh he pc qc
  have az := roll_arc ze hh he pa qa
  unfold Arc at ax ay az
  have fans := ax.join (ay.join az)
  have steps := sx.patch.join (sy.patch.join sz.patch)
  apply (fans.join (steps.join (Patch.single _ cp cq))).finish gp gq hp hq
  · intro i
    rcases allv i with ⟨j,hj,rfl⟩ | hi
    · left
      obtain ⟨k,hk,ke,eq⟩ := roll_mem (v := v) hx hj
      rcases lt_or_ge k y with ky | ky
      · exact .inl ⟨k,hk,ky,eq⟩
      rcases lt_or_ge k z with kz | kz
      · exact .inr (.inl ⟨k,ky,kz,eq⟩)
      exact .inr (.inr ⟨k,kz,ke,eq⟩)
    exact .inr (.inr hi)
  · intro w hw
    simp only [Face.weight,roll_sum he,roll_add]
    rw [hw b a,hw c b,hw a c]
    ring

theorem treeWalk
    (gp : ctGeneral p) (gq : ctGeneral q) (hp : HullOrder p h v) (hq : HullOrder q h v)
    (allv : ∀ i, (∃ j < h, v j = i) ∨ i = a ∨ i = b ∨ i = c)
    (ins : ∀ i, i = a ∨ i = b ∨ i = c → Inside p h v (p i) ∧ Inside q h v (q i))
    {x y z t : ℕ} (hx : x < h) (xy : x ≤ y) (yz : y ≤ z) (zt : z ≤ t) (te : t ≤ x+h)
    (sx : Step p q (roll h v x) c a) (sy : Step p q (roll h v y) a b)
    (sz : Step p q (roll h v z) b a) (st : Step p q (roll h v t) a c) :
    ctCompatible p q := by
  have hh := Nat.zero_lt_of_lt hx
  have he := hp.2.1
  obtain ⟨pa,qa⟩ := ins a (.inl rfl)
  obtain ⟨pb,qb⟩ := ins b (.inr (.inl rfl))
  obtain ⟨pc,qc⟩ := ins c (.inr (.inr rfl))
  have ax := roll_arc xy hh he pa qa
  have ay := roll_arc yz hh he pb qb
  have az := roll_arc zt hh he pa qa
  have at' := roll_arc te hh he pc qc
  unfold Arc at ax ay az at'
  have fans := ax.join (ay.join (az.join at'))
  have steps := sx.patch.join (sy.patch.join (sz.patch.join st.patch))
  apply (fans.join steps).finish gp gq hp hq
  · intro i
    rcases allv i with ⟨j,hj,rfl⟩ | hi | hi | hi
    · left
      obtain ⟨k,hk,ke,eq⟩ := roll_mem (v := v) hx hj
      rcases lt_or_ge k y with ky | ky
      · exact .inl ⟨k,hk,ky,eq⟩
      rcases lt_or_ge k z with kz | kz
      · exact .inr (.inl ⟨k,ky,kz,eq⟩)
      rcases lt_or_ge k t with kt | kt
      · exact .inr (.inr (.inl ⟨k,kz,kt,eq⟩))
      exact .inr (.inr (.inr ⟨k,kt,ke,eq⟩))
    · exact .inr (.inl (.inr hi))
    · exact .inr (.inr (.inl (.inr hi)))
    · exact .inr (.inl (.inl hi))
  · intro w hw
    rw [roll_sum he,roll_add,hw b a,hw a c]
    ring



end CT

/- Three -/
namespace CT

theorem three {n : ℕ} {p q : Fin n → CTPoint} (hn : 3 ≤ n)
    (gp : ctGeneral p) (gq : ctGeneral q)
    (eq : (ctBoundary p).ncard = (ctBoundary q).ncard)
    (hk : n - (ctBoundary p).ncard = 3) :
    ∃ f : Fin n ≃ Fin n, ctCompatible p (q ∘ f) := by
  obtain ⟨d⟩ := drawing hn gp rfl hk
  obtain ⟨e⟩ := drawing hn gq eq.symm hk
  have s1 : ∀ i : Fin 3, i + 1 + 1 = i + 2 := by decide
  have s2 : ∀ i : Fin 3, i + 2 + 1 = i := by decide
  rcases anchorSelect d.sees e.sees d.seen e.seen (fun k => d.hm _ k.isLt)
      (fun k => e.hm _ k.isLt) d.ordered e.ordered with
    ⟨x,y,z,xy,yz,i,j,ax,ay,az,bx,byy,bz⟩ | ⟨hh,x,y,z,t,hx,xy,yz,zt,te,i,j,ax,bx,ay,byy,az,bz,at',bt⟩
  · obtain ⟨f,gf,hf,av,ins,fv,fa,fb,fc⟩ := d.correspond e gq i j false
    unfold Drawing.sees at ax ay az bx byy bz
    rw [s1] at ay byy
    rw [s2] at az bz
    refine ⟨f,triWalk gp gf d.hv hf av ins x.isLt (show x.val ≤ y.val from xy)
      (show y.val ≤ z.val from yz) (by omega) ?_ ?_ ?_ (d.central i) ?_⟩
    · simp only [Step,Function.comp_apply,fa,fb,fv]
      simp only [roll,Nat.mod_eq_of_lt x.isLt]
      exact ⟨ax,bx⟩
    · simp only [Step,Function.comp_apply,fb,fc,fv]
      simp only [roll,Nat.mod_eq_of_lt y.isLt]
      exact ⟨ay,byy⟩
    · simp only [Step,Function.comp_apply,fc,fa,fv]
      simp only [roll,Nat.mod_eq_of_lt z.isLt]
      exact ⟨az,bz⟩
    · simp only [Face.pos,Function.comp_apply,fa,fb,fc]
      exact e.central j
  · obtain ⟨f,gf,hf,av,ins,fv,fa,fb,fc⟩ := d.correspond e gq i j true
    have fb' : f (d.u (i+1)) = e.u (j+2) := fb
    have fc' : f (d.u (i+2)) = e.u (j+1) := fc
    have bx' := e.back bx
    have by' := e.back byy
    have az' := d.back az
    have at'' := d.back at'
    unfold Drawing.sees at ax ay bz bt
    rw [s2] at ax by' bz at''
    refine ⟨f,treeWalk gp gf d.hv hf av ins hx xy yz.le zt te.le ?_ ?_ ?_ ?_⟩
    · simp only [Step,Function.comp_apply,fc',fa,fv]
      exact ⟨ax,bx'⟩
    · simp only [Step,Function.comp_apply,fa,fb',fv]
      exact ⟨ay,by'⟩
    · simp only [Step,Function.comp_apply,fb',fa,fv]
      exact ⟨az',bz⟩
    · simp only [Step,Function.comp_apply,fa,fc',fv]
      exact ⟨at'',bt⟩


end CT
