import Target
import MeshCriteria
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin

/- HullSupport -/
namespace CT

theorem support {n : ℕ} {p : Fin n → CTPoint} (hn : 3 ≤ n) (hg : ctGeneral p) :
    3 ≤ (ctBoundary p).ncard ∧ ∀ a b, (∀ j ∈ ctBoundary p, 0 ≤ ctDet (p a) (p b) (p j)) →
    ∀ j, 0 ≤ ctDet (p a) (p b) (p j) := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have ij : i ≠ j := by simp [i,j]
  have jk : j ≠ k := by simp [j,k]
  have ki : k ≠ i := by simp [k,i]
  have ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ _⟩
  have ext (a b : Fin n) (hab : a ≠ b) :
      ∃ c ∈ ctBoundary p, ∀ d, ctDet (p a) (p b) (p c) ≤ ctDet (p a) (p b) (p d) := by
    obtain ⟨c,_,hc⟩ := Finset.exists_min_image Finset.univ
      (fun d => ctDet (p a) (p b) (p d)) ne
    refine ⟨c,⟨(p b).2 - (p a).2, (p a).1 - (p b).1,?_,?_⟩,fun d => hc d (Finset.mem_univ _)⟩
    · by_contra! h
      exact hab (hg.1 (Prod.ext (sub_eq_zero.mp h.2) (sub_eq_zero.mp h.1).symm))
    · intro d
      have e := hc d (Finset.mem_univ _)
      dsimp [ctDet] at e
      linarith
  have allp (a b : Fin n) (h : ∀ d ∈ ctBoundary p, 0 ≤ ctDet (p a) (p b) (p d)) :
      ∀ d, 0 ≤ ctDet (p a) (p b) (p d) := by
    by_cases hab : a = b
    · subst b
      simp [ctDet]
    obtain ⟨c,hc,he⟩ := ext a b hab
    exact fun d => (h c hc).trans (he d)
  refine ⟨?_,allp⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ (fun d => (p d).1) ne
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ (fun d => (p d).1) ne
  have hab : a ≠ b := by
    rintro rfl
    have eq (d) : (p a).1 = (p d).1 :=
      le_antisymm (ha d (Finset.mem_univ _)) (hb d (Finset.mem_univ _))
    apply hg.2 i j k ij jk ki
    simp [ctDet, ← eq i, ← eq j, ← eq k]
  have ah : a ∈ ctBoundary p := by
    refine ⟨-1,0,Or.inl (by norm_num), fun d => ?_⟩
    simpa using neg_le_neg (ha d (Finset.mem_univ _))
  have bh : b ∈ ctBoundary p := by
    refine ⟨1,0,Or.inl one_ne_zero, fun d => ?_⟩
    simpa using hb d (Finset.mem_univ _)
  have third : ∃ c ∈ ctBoundary p, a ≠ c ∧ b ≠ c := by
    by_contra! h
    have zero (x y : Fin n) (hy : (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
        ∀ d, 0 ≤ ctDet (p x) (p y) (p d) := by
      apply allp
      intro d hd
      have hd' : a = d ∨ b = d := or_iff_not_imp_left.mpr (h d hd)
      rcases hy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases hd' with rfl | rfl <;> simp [ctDet,mul_comm]
    have find : ∃ d, b ≠ d ∧ d ≠ a := by
      by_cases u : b ≠ i ∧ i ≠ a
      · exact ⟨i,u⟩
      by_cases v : b ≠ j ∧ j ≠ a
      · exact ⟨j,v⟩
      exact ⟨k,by grind⟩
    obtain ⟨d,hbd,hda⟩ := find
    have h₁ := zero a b (.inl ⟨rfl,rfl⟩) d
    have h₂ := zero b a (.inr ⟨rfl,rfl⟩) d
    apply hg.2 a b d hab hbd hda
    unfold ctDet at *
    linarith
  obtain ⟨c,ch,hac,hbc⟩ := third
  have hsub : ({a,b,c} : Set (Fin n)) ⊆ ctBoundary p := by
    intro d hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl
    · exact ah
    · exact bh
    · exact ch
  simpa [Set.ncard_insert_of_notMem,hab,hac,hbc] using Set.ncard_le_ncard hsub


end CT

/- HullEnum -/
namespace CT

namespace EnumHull

variable {I : Type} {p : I → CTPoint}

-- A generic shear makes every first coordinate distinct.
private theorem shear [Fintype I] [Nonempty I] (hg : ctGeneral p) :
    ∃ m : ℝ, Function.Injective (fun i => (p i).1 + m * (p i).2) := by
  classical
  let bad : I × I → ℝ := fun z =>
    ((p z.2).1 - (p z.1).1) / ((p z.1).2 - (p z.2).2)
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ bad Finset.univ_nonempty
  let m := bad k + 1
  refine ⟨m, ?_⟩
  intro i j he
  dsimp at he
  by_cases h : (p i).2 = (p j).2
  · rw [h] at he
    exact hg.1 (Prod.ext (add_right_cancel he) h)
  · exfalso
    have eq : bad (i,j) = m :=
      (div_eq_iff (sub_ne_zero.mpr h)).mpr (by dsimp; linarith)
    exact (not_le.mpr (show bad k < m by unfold m; linarith))
      (eq ▸ hk (i,j) (Finset.mem_univ _))

private theorem angles [Fintype I] [Nonempty I] (hg : ctGeneral p) :
    ∃ (o : I) (key : I → ℝ), o ∈ ctBoundary p ∧ Function.Injective key ∧
      (∀ i, i ≠ o → key o < key i) ∧
      ∀ i j, i ≠ o → key i < key j → 0 < ctDet (p o) (p i) (p j) := by
  classical
  obtain ⟨m, hm⟩ := shear hg
  let d := fun i => (p i).1 + m * (p i).2
  obtain ⟨o, _, ho⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  have hmin (i : I) : d o ≤ d i := ho i (Finset.mem_univ _)
  have hpos (i : I) (hi : i ≠ o) : 0 < d i - d o :=
    sub_pos.mpr (lt_of_le_of_ne (hmin i) (fun h => hi (hm h.symm)))
  let s := fun i => ((p i).2 - (p o).2) / (d i - d o)
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ s Finset.univ_nonempty
  let key := fun i => if i = o then s k - 1 else s i
  have less (i : I) (hi : i ≠ o) : key o < key i := by
    simp only [key, ite_eq_left rfl, ite_eq_right hi]
    linarith only [hk i (Finset.mem_univ _)]
  have formula (i j : I) :
      ctDet (p o) (p i) (p j) =
        ((p j).2 - (p o).2) * (d i - d o) - ((p i).2 - (p o).2) * (d j - d o) := by
    unfold ctDet d
    ring
  refine ⟨o, key, ⟨-1, -m, Or.inl (by norm_num), ?_⟩, ?_, less, ?_⟩
  · intro j
    have ht := hmin j
    unfold d at ht
    linarith only [ht]
  · intro i j h
    by_contra hne
    have hi : i ≠ o := by
      rintro rfl
      exact (less j (Ne.symm hne)).ne h
    have hj : j ≠ o := by
      rintro rfl
      exact (less i hne).ne h.symm
    simp only [key, ite_eq_right hi, ite_eq_right hj] at h
    apply hg.2 o i j hi.symm hne hj
    rw [formula, sub_eq_zero]
    exact ((div_eq_div_iff (hpos i hi).ne' (hpos j hj).ne').mp h).symm
  · intro i j hi h
    have hj : j ≠ o := by
      rintro rfl
      exact (less i hi).not_gt h
    simp only [key, ite_eq_right hi, ite_eq_right hj] at h
    rw [formula, sub_pos]
    exact (div_lt_div_iff₀ (hpos i hi) (hpos j hj)).mp h

private theorem ordered [Fintype I] (s : Set I) (o : I) (key : I → ℝ)
    (ho : o ∈ s) (hk : Function.Injective key)
    (hmin : ∀ i, i ≠ o → key o < key i) :
    ∃ v : ℕ → I, v 0 = o ∧ v s.ncard = v 0 ∧ Set.InjOn v (Set.Iio s.ncard) ∧
      (∀ i j, i < j → j < s.ncard → key (v i) < key (v j)) ∧
      (∀ a, a ∈ s ↔ ∃ i < s.ncard, v i = a) := by
  classical
  let _ : LinearOrder I := LinearOrder.lift' key hk
  let e := s.toFinset.orderIsoOfFin (Set.ncard_eq_toFinset_card' s).symm
  let v : ℕ → I := fun i => if hi : i < s.ncard then ↑(e ⟨i,hi⟩) else o
  have hval (i : ℕ) (hi : i < s.ncard) : v i = ↑(e ⟨i,hi⟩) := by
    simp only [v, dite_eq_left hi]
  have hinc (i j : ℕ) (hij : i < j) (hj : j < s.ncard) : key (v i) < key (v j) := by
    rw [hval i (hij.trans hj), hval j hj]
    exact e.strictMono (show (⟨i,hij.trans hj⟩ : Fin s.ncard) < ⟨j,hj⟩ from hij)
  have mem (a : I) : a ∈ s ↔ ∃ i < s.ncard, v i = a := by
    constructor
    · intro ha
      obtain ⟨i, he⟩ := e.surjective ⟨a, Set.mem_toFinset.mpr ha⟩
      exact ⟨i.val, i.isLt, (hval i.val i.isLt).trans (congrArg Subtype.val he)⟩
    · rintro ⟨i,hi,rfl⟩
      rw [hval i hi]
      exact Set.mem_toFinset.mp (e ⟨i,hi⟩).property
  have first : v 0 = o := by
    obtain ⟨i, hi, he⟩ := (mem o).mp ho
    by_cases iz : i = 0
    · exact iz ▸ he
    have h := hinc 0 i (Nat.pos_of_ne_zero iz) hi
    rw [he] at h
    exact by_contra fun hne => (hmin _ hne).not_gt h
  refine ⟨v, first, ?_, ?_, hinc, mem⟩
  · rw [first]
    simp [v]
  · intro i hi j hj he
    exact (lt_trichotomy i j).elim
      (fun h => ((hinc i j h hj).ne (congrArg key he)).elim)
      (fun h => h.resolve_right (fun h => (hinc j i h hi).ne (congrArg key he.symm)))

-- A clockwise turn would put the middle vertex in the triangle of the
-- other three points. Evaluate its supporting functional in barycentric form.
private theorem turn {o a b c : I} (hb : b ∈ ctBoundary p)
    (hab : 0 < ctDet (p o) (p a) (p b)) (hbc : 0 < ctDet (p o) (p b) (p c))
    (hne : ctDet (p a) (p b) (p c) ≠ 0) :
    0 < ctDet (p a) (p b) (p c) := by
  obtain ⟨u,v,huv,h⟩ := hb
  let d := fun i => u * (p b).1 + v * (p b).2 - (u * (p i).1 + v * (p i).2)
  have nn (i : I) : 0 ≤ d i := sub_nonneg.mpr (h i)
  have balance : ctDet (p a) (p b) (p c) * d o =
      ctDet (p o) (p b) (p c) * d a + ctDet (p o) (p a) (p b) * d c := by
    unfold ctDet d
    ring
  by_contra! hneg
  have hsum := mul_nonpos_of_nonpos_of_nonneg hneg (nn o)
  rw [balance] at hsum
  have ha : d a = 0 := by
    apply le_antisymm _ (nn a)
    by_contra! ha
    exact (not_lt.mpr hsum)
      (add_pos_of_pos_of_nonneg (mul_pos hbc ha) (mul_nonneg hab.le (nn c)))
  have hc : d c = 0 := by
    apply le_antisymm _ (nn c)
    by_contra! hc
    exact (not_lt.mpr hsum)
      (add_pos_of_nonneg_of_pos (mul_nonneg hbc.le (nn a)) (mul_pos hab hc))
  rcases huv with hu | hv
  · apply mul_ne_zero hne hu
    calc
      _ = d a * ((p c).2 - (p b).2) - d c * ((p a).2 - (p b).2) := by
        unfold ctDet d
        ring
      _ = 0 := by simp [ha,hc]
  · apply mul_ne_zero hne hv
    calc
      _ = d c * ((p a).1 - (p b).1) - d a * ((p c).1 - (p b).1) := by
        unfold ctDet d
        ring
      _ = 0 := by simp [ha,hc]

private theorem cycle (a b c : CTPoint) : ctDet a b c = ctDet b c a := by
  unfold ctDet
  ring

end EnumHull

open EnumHull

/-- Order the boundary labels counterclockwise and close the polygon. -/
theorem enumerate {n : ℕ} {p : Fin n → CTPoint} (hn : 3 ≤ n) (hg : ctGeneral p) :
    ∃ v : ℕ → Fin n, HullOrder p (ctBoundary p).ncard v ∧
      (∀ i j k : ℕ, i < j → j < k → k < (ctBoundary p).ncard →
        0 < ctDet (p (v i)) (p (v j)) (p (v k))) ∧
      (∀ a, a ∈ ctBoundary p ↔ ∃ i < (ctBoundary p).ncard, v i = a) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨h3, sup⟩ := support hn hg
  obtain ⟨o, key, ho, hk, hmin, angle⟩ := angles hg
  obtain ⟨v, first, close, inj, inc, mem⟩ := ordered (ctBoundary p) o key ho hk hmin
  let h := (ctBoundary p).ncard
  have distinct (i j : ℕ) (ij : i < j) (jh : j < h) : v i ≠ v j :=
    fun e => (inc i j ij jh).ne (congrArg key e)
  have fan (i j : ℕ) (iz : 0 < i) (ij : i < j) (jh : j < h) :
      0 < ctDet (p o) (p (v i)) (p (v j)) :=
    angle _ _ (by rw [← first]; exact (distinct 0 i iz (ij.trans jh)).symm) (inc i j ij jh)
  have tri (i j k : ℕ) (ij : i < j) (jk : j < k) (kh : k < h) :
      0 < ctDet (p (v i)) (p (v j)) (p (v k)) := by
    have hj := jk.trans kh
    have hb := (mem (v j)).mpr ⟨j,hj,rfl⟩
    have hbc := fan j k (by omega) jk kh
    by_cases hi : i = 0
    · rw [hi,first]
      exact hbc
    exact turn hb (fan i j (Nat.pos_of_ne_zero hi) ij hj) hbc
      (hg.2 _ _ _ (distinct i j ij hj) (distinct j k jk kh)
        (distinct i k (ij.trans jk) kh).symm)
  refine ⟨v, ⟨h3, close, inj, ?_⟩, tri, mem⟩
  intro i ih
  apply sup
  intro a ha
  obtain ⟨j,jh,rfl⟩ := (mem a).mp ha
  by_cases e : i + 1 = (ctBoundary p).ncard
  · rw [e,close]
    by_cases j0 : j = 0
    · simp [j0,ctDet,mul_comm]
    by_cases ji : j = i
    · simp [ji,ctDet]
    rw [cycle]
    exact (tri 0 j i (by omega) (by omega) ih).le
  have hi : i+1 < (ctBoundary p).ncard := by omega
  rcases lt_trichotomy j i with hji | hji | hji
  · rw [← cycle]
    exact (tri j i (i+1) hji (by omega) hi).le
  · simp [hji,ctDet]
  · by_cases js : j = i+1
    · simp [js,ctDet,mul_comm]
    exact (tri i (i+1) j (by omega) (by omega) jh).le


end CT

/- Relabel -/
namespace CT

theorem labelInner {n k : ℕ} {p : Fin n → CTPoint}
    (hk : n - (ctBoundary p).ncard = k) :
    ∃ u : Fin k → Fin n, Function.Injective u ∧
      ∀ a, a ∉ ctBoundary p ↔ ∃ i, u i = a := by
  classical
  let S := (ctBoundary p)ᶜ
  have hs : Fintype.card S = k := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    unfold S
    rw [Set.ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin, hk]
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq hs).symm
  refine ⟨fun i => (e i).val, fun _ _ hij => e.injective (Subtype.ext hij), ?_⟩
  intro a
  constructor
  · intro ha
    let x : S := ⟨a, ha⟩
    exact ⟨e.symm x, congrArg Subtype.val (e.apply_symm_apply x)⟩
  · rintro ⟨i, rfl⟩
    exact (e i).property

private theorem indexBijective {n h k : ℕ} {p : Fin n → CTPoint}
    {v : ℕ → Fin n} {u : Fin k → Fin n}
    (hv : HullOrder p h v)
    (bv : ∀ a, a ∈ ctBoundary p ↔ ∃ i < h, v i = a)
    (hu : Function.Injective u)
    (bu : ∀ a, a ∉ ctBoundary p ↔ ∃ i, u i = a) :
    Function.Bijective (Sum.elim (fun i : Fin h => v i) u) := by
  have hdis (i : Fin h) (j : Fin k) : v i ≠ u j := by
    intro he
    exact (bu _).mpr ⟨j, rfl⟩ ((bv _).mpr ⟨i, i.isLt, he⟩)
  constructor
  · rintro (i | i) (j | j) he
    · exact congrArg Sum.inl (Fin.ext (hv.2.2.1 i.isLt j.isLt he))
    · exact (hdis i j he).elim
    · exact (hdis j i he.symm).elim
    · exact congrArg Sum.inr (hu he)
  · intro a
    by_cases ha : a ∈ ctBoundary p
    · obtain ⟨i, hi, he⟩ := (bv a).mp ha
      exact ⟨Sum.inl ⟨i, hi⟩, he⟩
    · obtain ⟨i, he⟩ := (bu a).mp ha
      exact ⟨Sum.inr i, he⟩

theorem relabel {n h k : ℕ} {p q : Fin n → CTPoint} {v w : ℕ → Fin n}
    {u t : Fin k → Fin n} (hv : HullOrder p h v) (hw : HullOrder q h w)
    (bv : ∀ a, a ∈ ctBoundary p ↔ ∃ i < h, v i = a)
    (bw : ∀ a, a ∈ ctBoundary q ↔ ∃ i < h, w i = a)
    (hu : Function.Injective u) (ht : Function.Injective t)
    (bu : ∀ a, a ∉ ctBoundary p ↔ ∃ i, u i = a)
    (bt : ∀ a, a ∉ ctBoundary q ↔ ∃ i, t i = a) :
    ∃ f : Fin n ≃ Fin n, (∀ i ≤ h, f (v i) = w i) ∧
      (∀ i, f (u i) = t i) ∧ HullOrder (q ∘ f) h v := by
  let ev := Equiv.ofBijective _ (indexBijective hv bv hu bu)
  let ew := Equiv.ofBijective _ (indexBijective hw bw ht bt)
  let f := ev.symm.trans ew
  have hf (i : Fin h ⊕ Fin k) : f (ev i) = ew i :=
    congrArg ew (ev.symm_apply_apply i)
  have hvw (i : ℕ) (hi : i ≤ h) : f (v i) = w i := by
    rcases hi.eq_or_lt with rfl | hi'
    · rw [hv.2.1, hw.2.1]
      exact hf (Sum.inl ⟨0, by have := hv.1; omega⟩)
    · exact hf (Sum.inl ⟨i, hi'⟩)
  refine ⟨f, hvw, fun i => hf (Sum.inr i), hv.1, hv.2.1, hv.2.2.1, ?_⟩
  intro i hi j
  simp only [Function.comp_apply, hvw i hi.le, hvw (i+1) hi]
  exact hw.2.2.2 i hi (f j)

end CT

/- Support -/
namespace CT

variable {I : Type} {p : I → CTPoint} {h : ℕ} {v : ℕ → I}

private theorem detMinimum (hg : ctGeneral p) {a b c : I} (hne : a ≠ b)
    (hm : ∀ j, ctDet (p a) (p b) (p c) ≤ ctDet (p a) (p b) (p j)) :
    c ∈ ctBoundary p := by
  refine ⟨(p b).2 - (p a).2, (p a).1 - (p b).1, ?_, ?_⟩
  · by_cases h2 : (p b).2 - (p a).2 = 0
    · refine Or.inr (fun h1 => hne (hg.1 (Prod.ext ?_ ?_)))
      · exact sub_eq_zero.mp h1
      · exact (sub_eq_zero.mp h2).symm
    exact Or.inl h2
  · intro j
    have h' := hm j
    unfold ctDet at h'
    linarith only [h']

theorem innerInside [Fintype I] (hg : ctGeneral p) (hv : HullOrder p h v)
    (hb : ∀ a, a ∈ ctBoundary p ↔ ∃ i < h, v i = a)
    {a : I} (ha : a ∉ ctBoundary p) : Inside p h v (p a) := by
  intro i hi
  have hne : v i ≠ v (i+1) := by
    intro he
    rcases (Nat.succ_le_of_lt hi).eq_or_lt with heq | hlt
    · rw [show i + 1 = h from heq, hv.2.1] at he
      have hi0 : i = 0 := hv.2.2.1 hi (show 0 < h by have := hv.1; omega) he
      have := hv.1
      omega
    · have : i = i+1 := hv.2.2.1 hi hlt he
      omega
  have hleft : v i ≠ a := fun hia => ha ((hb a).mpr ⟨i, hi, hia⟩)
  have hright : v (i+1) ≠ a := by
    intro he
    rcases (Nat.succ_le_of_lt hi).eq_or_lt with heq | hlt
    · rw [show i + 1 = h from heq, hv.2.1] at he
      exact ha ((hb a).mpr ⟨0, by have := hv.1; omega, he⟩)
    exact ha ((hb a).mpr ⟨i+1, hlt, he⟩)
  exact (hv.2.2.2 i hi a).lt_of_ne (Ne.symm (hg.2 _ _ _ hne hright hleft.symm))

theorem seesEdge [Fintype I] (hg : ctGeneral p) (hv : HullOrder p h v)
    (hb : ∀ a, a ∈ ctBoundary p ↔ ∃ i < h, v i = a)
    {a : I} (ha : a ∉ ctBoundary p) {b : I} (hne : a ≠ b) :
    ∃ i < h, ctDet (p a) (p b) (p (v i)) < 0 := by
  obtain ⟨c, _, hc⟩ := Finset.exists_min_image (Finset.univ : Finset I)
    (fun j => ctDet (p a) (p b) (p j)) ⟨v h, Finset.mem_univ _⟩
  have hm (j : I) : ctDet (p a) (p b) (p c) ≤ ctDet (p a) (p b) (p j) :=
    hc j (Finset.mem_univ _)
  obtain ⟨i, hi, hic⟩ := (hb c).mp (detMinimum hg hne hm)
  refine ⟨i, hi, ?_⟩
  rw [hic]
  apply lt_of_not_ge
  intro h0
  have hba : a ∈ ctBoundary p := by
    refine detMinimum hg hne ?_
    intro j
    have hj := h0.trans (hm j)
    simpa [ctDet] using hj
  obtain ⟨k, hk, hka⟩ := (hb a).mp hba
  have hside := innerInside hg hv hb ha k hk
  simp [hka, ctDet] at hside

theorem seesSome [Fintype I] (hg : ctGeneral p) (hv : HullOrder p h v)
    (hb : ∀ a, a ∈ ctBoundary p ↔ ∃ i < h, v i = a)
    {u : Fin 3 → I} (hu : ∀ i, u i ∉ ctBoundary p)
    (hos : 0 < ctDet (p (u 0)) (p (u 1)) (p (u 2))) :
    ∀ i < h, ∃ j : Fin 3, ctDet (p (u j)) (p (u (j+1))) (p (v i)) < 0 := by
  intro i hi
  by_contra hn
  have hnn (j : Fin 3) : 0 ≤ ctDet (p (u j)) (p (u (j+1))) (p (v i)) :=
    le_of_not_gt (fun h' => hn ⟨j, h'⟩)
  let t : Face I := ⟨u 0, u 1, u 2⟩
  have ht : t.pos p := hos
  have hm : p (v i) ∈ ctArea p t.verts :=
    (faceArea ht _).mpr ⟨hnn 0, hnn 1, hnn 2⟩
  let D := ctDet (p (v i)) (p (v (i+1)))
  have hc : Convex ℝ {z | 0 < D z} := by
    intro x hx y hy a b ha hb' he
    change 0 < ctDet _ _ _
    rw [detCombo _ _ x y he]
    rcases ha.eq_or_lt with h0 | hpos
    · have h1 : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha (le_of_lt hx)) (mul_pos h1 hy)
    exact add_pos_of_pos_of_nonneg (mul_pos hpos hx) (mul_nonneg hb' (le_of_lt hy))
  have hs : p '' t.verts ⊆ {z | 0 < D z} := by
    rintro _ ⟨j, hj, rfl⟩
    simp only [t, Face.verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases hj with rfl | rfl | rfl
    · exact innerInside hg hv hb (hu 0) i hi
    · exact innerInside hg hv hb (hu 1) i hi
    · exact innerInside hg hv hb (hu 2) i hi
  have hfalse : 0 < D (p (v i)) := convexHull_min hs hc hm
  simp [D, ctDet] at hfalse

end CT

/- Small -/
namespace CT
namespace Few

variable {I : Type} {p q : I → CTPoint} {h : ℕ} {v : ℕ → I}

private theorem cycle (a b c : CTPoint) : ctDet a b c = ctDet b c a := by
  unfold ctDet
  ring

private theorem flip (a b c : CTPoint) : ctDet b a c = -ctDet a b c := by
  unfold ctDet
  ring

-- Retain the center and both endpoints of a nonempty fan.
private theorem fan {a b : ℕ} {u : I} (ab : a < b)
    (hp : ∀ j, a ≤ j → j < b → 0 < ctDet (p (v j)) (p (v (j+1))) (p u))
    (hq : ∀ j, a ≤ j → j < b → 0 < ctDet (q (v j)) (q (v (j+1))) (q u)) :
    Patch p q (fun i => i = u ∨ ∃ j, a ≤ j ∧ j ≤ b ∧ v j = i)
      (fun w => pathSum v b w - pathSum v a w + w (v b) u - w (v a) u) := by
  cases b with
  | zero => omega
  | succ b =>
    have ha := arc (v := v) (u := u) (p := p) (q := q) (a := a) (b := b) (by omega)
      (fun j hj hk => hp j hj (by omega)) (fun j hj hk => hq j hj (by omega))
    have ht := Patch.single (p := p) (q := q) ⟨v b,v (b+1),u⟩
      (hp b (by omega) (by omega)) (hq b (by omega) (by omega))
    unfold Arc at ha
    apply (ha.join ht).change
    · rintro i (rfl|⟨j,hj,hk,rfl⟩)
      · right
        simp [Face.verts]
      rcases lt_or_ge j b with hjb|hjb
      · exact .inl ⟨j,hj,hjb,rfl⟩
      right
      have : j = b ∨ j = b + 1 := by omega
      rcases this with rfl|rfl <;> simp [Face.verts]
    · intro w hw
      simp only [pathSum, Finset.sum_range_succ, Face.weight]
      rw [hw u (v b)]
      ring

private theorem splitFans [Fintype I] (gp : ctGeneral p) (gq : ctGeneral q)
    (hv : HullOrder p h v) (hw : HullOrder q h v) {x y : I}
    (points : ∀ a, (∃ j < h, v j = a) ∨ a = x ∨ a = y)
    (px : Inside p h v (p x)) (py : Inside p h v (p y))
    (qx : Inside q h v (q x)) (qy : Inside q h v (q y))
    {i j : ℕ} (ij : i < j) (jh : j < h)
    (pi : 0 < ctDet (p x) (p y) (p (v i))) (pj : 0 < ctDet (p y) (p x) (p (v j)))
    (qi : 0 < ctDet (q x) (q y) (q (v i))) (qj : 0 < ctDet (q y) (q x) (q (v j))) :
    ctCompatible p q := by
  have a := arc (p := p) (q := q) (u := y) (v := v) (Nat.zero_le i)
    (fun k _ hk => py k (by omega)) (fun k _ hk => qy k (by omega))
  have b := arc (p := p) (q := q) (u := x) (v := v) ij.le
    (fun k _ hk => px k (by omega)) (fun k _ hk => qx k (by omega))
  have c := arc (p := p) (q := q) (u := y) (v := v) jh.le
    (fun k _ hk => py k hk) (fun k _ hk => qy k hk)
  have l := Patch.single (p := p) (q := q) ⟨x,y,v i⟩ pi qi
  have r := Patch.single (p := p) (q := q) ⟨y,x,v j⟩ pj qj
  unfold Arc at a b c
  apply ((a.join (b.join c)).join (l.join r)).finish gp gq hv hw
  · intro z
    rcases points z with ⟨k,hk,rfl⟩|rfl|rfl
    · left
      by_cases ki : k < i
      · exact .inl ⟨k,by omega,ki,rfl⟩
      by_cases kj : k < j
      · exact .inr (.inl ⟨k,by omega,kj,rfl⟩)
      exact .inr (.inr ⟨k,by omega,hk,rfl⟩)
    · exact .inr (.inl (by simp [Face.verts]))
    · exact .inr (.inl (by simp [Face.verts]))
  · intro w rev
    have z : pathSum v 0 w = 0 := by simp [pathSum]
    simp only [z,hv.2.1,Face.weight]
    rw [rev y (v i), rev x (v j), rev y x]
    ring

private def Both (h : ℕ) (s : ℕ → ℝ) : Prop :=
  (∀ i < h, s i ≠ 0) ∧ (∃ i < h, 0 < s i) ∧ (∃ j < h, s j < 0)

private theorem both [Fintype I] (gp : ctGeneral p) (hv : HullOrder p h v)
    (bv : ∀ a, a ∈ ctBoundary p ↔ ∃ i < h, v i = a)
    {u : Fin 2 → I} (hu : Function.Injective u)
    (bu : ∀ a, a ∉ ctBoundary p ↔ ∃ i, u i = a) :
    Both h (fun i => ctDet (p (u 0)) (p (u 1)) (p (v i))) := by
  have hi (k : Fin 2) := (bu _).mpr ⟨k,rfl⟩
  have ne : u 0 ≠ u 1 := fun he => (by decide : (0 : Fin 2) ≠ 1) (hu he)
  obtain ⟨i,ih,is⟩ := seesEdge gp hv bv (hi 1) ne.symm
  rw [flip] at is
  refine ⟨?_, ⟨i,ih,neg_neg_iff_pos.mp is⟩, seesEdge gp hv bv (hi 0) ne⟩
  intro j jh
  have hb := (bv (v j)).mpr ⟨j,jh,rfl⟩
  exact gp.2 _ _ _ ne (fun he => hi 1 (he.symm ▸ hb)) (fun he => hi 0 (he ▸ hb))

-- Two nonconstant binary colorings share a bichromatic pair.
private theorem pair {s t : ℕ → ℝ} (hs : Both h s) (ht : Both h t) :
    ∃ i < h, ∃ j < h, 0 < s i ∧ s j < 0 ∧
      ((0 < t i ∧ t j < 0) ∨ (t i < 0 ∧ 0 < t j)) := by
  obtain ⟨sn,⟨i,ih,si⟩,⟨j,jh,sj⟩⟩ := hs
  obtain ⟨tn,⟨k,kh,tk⟩,⟨l,lh,tl⟩⟩ := ht
  rcases (tn i ih).lt_or_gt with ti | ti <;> rcases (tn j jh).lt_or_gt with tj | tj
  · rcases (sn k kh).lt_or_gt with sk | sk
    · exact ⟨i,ih,k,kh,si,sk,.inr ⟨ti,tk⟩⟩
    exact ⟨k,kh,j,jh,sk,sj,.inl ⟨tk,tj⟩⟩
  · exact ⟨i,ih,j,jh,si,sj,.inr ⟨ti,tj⟩⟩
  · exact ⟨i,ih,j,jh,si,sj,.inl ⟨ti,tj⟩⟩
  · rcases (sn l lh).lt_or_gt with sl | sl
    · exact ⟨i,ih,l,lh,si,sl,.inl ⟨ti,tl⟩⟩
    exact ⟨l,lh,j,jh,sl,sj,.inr ⟨tl,tj⟩⟩

private theorem general (gq : ctGeneral q) (f : I ≃ I) : ctGeneral (q ∘ f) :=
  ⟨gq.1.comp f.injective,fun _ _ _ ab bc ca =>
    gq.2 _ _ _ (f.injective.ne ab) (f.injective.ne bc) (f.injective.ne ca)⟩

variable {n : ℕ} {p q : Fin n → CTPoint} {v w : ℕ → Fin n}

private theorem two (gp : ctGeneral p) (gq : ctGeneral q)
    (hv : HullOrder p h v) (hw : HullOrder q h w)
    (bv : ∀ a, a ∈ ctBoundary p ↔ ∃ i < h, v i = a)
    (bw : ∀ a, a ∈ ctBoundary q ↔ ∃ i < h, w i = a)
    (kp : n - (ctBoundary p).ncard = 2) (kq : n - (ctBoundary q).ncard = 2) :
    ∃ f : Fin n ≃ Fin n, ctCompatible p (q ∘ f) := by
  obtain ⟨u,hu,bu⟩ := labelInner kp
  obtain ⟨t,ht,bt⟩ := labelInner kq
  obtain ⟨i,ih,j,jh,pi,pj,st⟩ := pair (both gp hv bv hu bu) (both gq hw bw ht bt)
  have pick : ∃ e : Fin 2 ≃ Fin 2,
      0 < ctDet (q (t (e 0))) (q (t (e 1))) (q (w i)) ∧
      0 < ctDet (q (t (e 1))) (q (t (e 0))) (q (w j)) := by
    rcases st with ⟨qi,qj⟩|⟨qi,qj⟩
    · refine ⟨Equiv.refl _,qi,?_⟩
      rw [flip]
      exact neg_pos.mpr qj
    · refine ⟨Equiv.swap 0 1,?_⟩
      rw [Equiv.swap_apply_left,Equiv.swap_apply_right]
      exact ⟨by rw [flip]; exact neg_pos.mpr qi, qj⟩
  obtain ⟨e,qi,qj⟩ := pick
  have be (a : Fin n) : a ∉ ctBoundary q ↔ ∃ k, (t ∘ e) k = a := by
    rw [bt]
    exact ⟨fun ⟨k,hk⟩ => ⟨e.symm k, by simpa using hk⟩,fun ⟨k,hk⟩ => ⟨e k,hk⟩⟩
  obtain ⟨f,fv,fu,hf⟩ := relabel hv hw bv bw hu (ht.comp e.injective) bu be
  refine ⟨f,?_⟩
  have px (k : Fin 2) := innerInside gp hv bv ((bu _).mpr ⟨k,rfl⟩)
  have qx (k : Fin 2) : Inside (q ∘ f) h v ((q ∘ f) (u k)) := by
    intro r rh
    simp only [Function.comp_apply, fv r rh.le, fv (r+1) rh, fu]
    exact innerInside gq hw bw ((bt _).mpr ⟨e k,rfl⟩) r rh
  have qi' : 0 < ctDet ((q ∘ f) (u 0)) ((q ∘ f) (u 1)) ((q ∘ f) (v i)) := by
    simpa only [Function.comp_apply,fu,fv i ih.le] using qi
  have qj' : 0 < ctDet ((q ∘ f) (u 1)) ((q ∘ f) (u 0)) ((q ∘ f) (v j)) := by
    simpa only [Function.comp_apply,fu,fv j jh.le] using qj
  have pj' : 0 < ctDet (p (u 1)) (p (u 0)) (p (v j)) := by
    rw [flip]
    exact neg_pos.mpr pj
  have pts (a) : (∃ k < h, v k = a) ∨ a = u 0 ∨ a = u 1 := by
    by_cases ha : a ∈ ctBoundary p
    · exact .inl ((bv a).mp ha)
    obtain ⟨k,rfl⟩ := (bu a).mp ha
    right
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> simp
  rcases lt_trichotomy i j with ij|ij|ij
  · exact splitFans gp (general gq f) hv hf pts (px 0) (px 1) (qx 0) (qx 1) ij jh pi pj' qi' qj'
  · subst j
    exact (lt_asymm pi pj).elim
  · exact splitFans gp (general gq f) hv hf (fun a => (pts a).imp_right Or.symm)
      (px 1) (px 0) (qx 1) (qx 0) ij ih pj' pi qj' qi'

end Few

open Few

theorem small {n : ℕ} {p q : Fin n → CTPoint} (hn : 3 ≤ n)
    (gp : ctGeneral p) (gq : ctGeneral q) (eq : (ctBoundary p).ncard = (ctBoundary q).ncard)
    (hk : n - (ctBoundary p).ncard ≤ 2) : ∃ f : Fin n ≃ Fin n, ctCompatible p (q ∘ f) := by
  obtain ⟨v,hv,pv,bv⟩ := enumerate hn gp
  obtain ⟨w,hw,qw,bw⟩ := enumerate hn gq
  rw [← eq] at hw qw bw
  let h := (ctBoundary p).ncard
  have hh : 3 ≤ h := hv.1
  rcases (show n - (ctBoundary p).ncard = 0 ∨ n - (ctBoundary p).ncard = 1 ∨
      n - (ctBoundary p).ncard = 2 by omega) with k|k|k
  · obtain ⟨u,hu,bu⟩ := labelInner k
    obtain ⟨t,ht,bt⟩ := labelInner (p := q) (k := 0) (eq ▸ k)
    obtain ⟨f,fv,_,hf⟩ := relabel hv hw bv bw hu ht bu bt
    refine ⟨f,?_⟩
    have a := fan (p := p) (q := q ∘ f) (a := 1) (b := h-1) (v := v)
      (u := v 0) (by omega)
      (by
        intro j lo hi
        rw [← cycle]
        exact pv 0 j (j+1) lo (by omega) (by change j+1 < h; omega))
      (by
        intro j lo hi
        have jh : j+1 < h := by omega
        simp only [Function.comp_apply, fv j (by exact (Nat.le_succ j).trans jh.le),
          fv (j+1) jh.le, fv 0 (Nat.zero_le _)]
        rw [← cycle]
        exact qw 0 j (j+1) lo (by omega) jh)
    apply a.finish gp (general gq f) hv hf
    · intro i
      have bi : i ∈ ctBoundary p := by
        by_contra hni
        obtain ⟨k',_⟩ := (bu i).mp hni
        exact Fin.elim0 k'
      obtain ⟨j,hj,rfl⟩ := (bv i).mp bi
      change j < h at hj
      by_cases j0 : j = 0
      · exact .inl (by rw [j0])
      exact .inr ⟨j,by omega,by omega,rfl⟩
    · intro W rev
      have last : pathSum v h W = pathSum v (h-1) W + W (v (h-1)) (v 0) := by
        have e : h-1+1 = h := by omega
        have close : v h = v 0 := hv.2.1
        have z := Finset.sum_range_succ (fun j => W (v j) (v (j+1))) (h-1)
        rw [e,close] at z
        exact z
      have front : pathSum v 1 W = W (v 0) (v 1) := by simp [pathSum]
      change _ = pathSum v h W
      rw [last,front,rev (v 1) (v 0)]
      ring
  · obtain ⟨u,hu,bu⟩ := labelInner k
    obtain ⟨t,ht,bt⟩ := labelInner (p := q) (k := 1) (eq ▸ k)
    obtain ⟨f,fv,fu,hf⟩ := relabel hv hw bv bw hu ht bu bt
    refine ⟨f,?_⟩
    have px := innerInside gp hv bv ((bu _).mpr ⟨0,rfl⟩)
    have qx := innerInside gq hw bw ((bt _).mpr ⟨0,rfl⟩)
    have a := fan (p := p) (q := q ∘ f) (a := 0) (b := h) (v := v) (u := u 0)
      (by omega) (fun j _ hj => px j hj) (by
        intro j _ hj
        simp only [Function.comp_apply, fv j hj.le, fv (j+1) hj, fu]
        exact qx j hj)
    apply a.finish gp (general gq f) hv hf
    · intro i
      by_cases bi : i ∈ ctBoundary p
      · obtain ⟨j,hj,rfl⟩ := (bv i).mp bi
        exact .inr ⟨j,Nat.zero_le _,hj.le,rfl⟩
      obtain ⟨k',rfl⟩ := (bu i).mp bi
      exact .inl (congrArg u (Subsingleton.elim _ _))
    · intro W _
      have close : v h = v 0 := hv.2.1
      change _ = pathSum v h W
      have z : pathSum v 0 W = 0 := by simp [pathSum]
      rw [z,close]
      ring
  · exact two gp gq hv hw bv bw k (eq ▸ k)


end CT
