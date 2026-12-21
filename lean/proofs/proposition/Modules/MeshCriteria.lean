import Target
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.BigOperators

/- SignedFaces -/
namespace CT

structure Face (I : Type) where
  a : I
  b : I
  c : I

variable {I : Type}

def Face.verts (t : Face I) : Set I := {t.a, t.b, t.c}

def Face.pos (p : I → CTPoint) (t : Face I) : Prop :=
  0 < ctDet (p t.a) (p t.b) (p t.c)

def Face.strict (p : I → CTPoint) (t : Face I) (x : CTPoint) : Prop :=
  0 < ctDet (p t.a) (p t.b) x ∧ 0 < ctDet (p t.b) (p t.c) x ∧
    0 < ctDet (p t.c) (p t.a) x

def Face.weight (w : I → I → ℤ) (t : Face I) : ℤ :=
  w t.a t.b + w t.b t.c + w t.c t.a

def Generic (p : I → CTPoint) (x : CTPoint) : Prop :=
  ∀ i j, i ≠ j → ctDet (p i) (p j) x ≠ 0

def HullOrder (p : I → CTPoint) (h : ℕ) (v : ℕ → I) : Prop :=
  3 ≤ h ∧ v h = v 0 ∧ Set.InjOn v (Set.Iio h) ∧
    ∀ i < h, ∀ j, 0 ≤ ctDet (p (v i)) (p (v (i+1))) (p j)

def Inside (p : I → CTPoint) (h : ℕ) (v : ℕ → I) (x : CTPoint) : Prop :=
  ∀ i < h, 0 < ctDet (p (v i)) (p (v (i+1))) x

def Edges (h : ℕ) (v : ℕ → I) {J : Type} [Fintype J] (f : J → Face I) : Prop :=
  ∀ w : I → I → ℤ, (∀ a b, w a b = -w b a) →
    (∑ j, Face.weight w (f j)) = ∑ i ∈ Finset.range h, w (v i) (v (i+1))

end CT

/- GeneralPoint -/
namespace CT
open Filter Topology
variable {I : Type} [Fintype I] {p : I → CTPoint}

def Keeps (p : I → CTPoint) (x y : CTPoint) : Prop :=
  ∀ i j, 0 < ctDet (p i) (p j) x → 0 < ctDet (p i) (p j) y

omit [Fintype I] in
theorem Keeps.ne {x y : CTPoint} (h : Keeps p x y)
    (i j : I) (hne : ctDet (p i) (p j) x ≠ 0) : ctDet (p i) (p j) y ≠ 0 := by
  rcases hne.lt_or_gt with hl | hg
  · have rev (z : CTPoint) : ctDet (p j) (p i) z = -ctDet (p i) (p j) z := by
      unfold ctDet
      ring
    have hv := h j i (by rw [rev]; linarith)
    rw [rev] at hv
    linarith
  · exact (h i j hg).ne'

theorem blend (a b x y : CTPoint) (t : ℝ) :
    ctDet a b ((1-t) • x + t • y) =
      (1-t)*ctDet a b x + t*ctDet a b y := by
  simp only [ctDet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem step (p : I → CTPoint) (x y : CTPoint) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Keeps p x ((1-t) • x + t • y) := by
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, Keeps p x ((1-t) • x + t • y) := by
    unfold Keeps
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : 0 < ctDet (p i) (p j) x
    · have hc : Continuous (fun t : ℝ =>
          (1-t)*ctDet (p i) (p j) x + t*ctDet (p i) (p j) y) :=
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
      have hv := hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)
      have he := hv.eventually (lt_mem_nhds (show (0:ℝ) <
        (1-0)*ctDet (p i) (p j) x + 0*ctDet (p i) (p j) y by simpa using h))
      exact he.mono fun t ht _ => by rw [blend]; exact ht
    · exact Eventually.of_forall fun _ hi => (h hi).elim
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hl : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num) : ∀ᶠ t : ℝ in 𝓝 0, t < 1).filter_mono
      nhdsWithin_le_nhds
  exact (ht.and (hl.and hs)).exists

theorem generic_point {h : ℕ} {v : ℕ → I}
    (hg : ctGeneral p) (hh : HullOrder p h v)
    (x : CTPoint) (hx : x ∈ convexHull ℝ (Set.range p)) :
    ∃ y ∈ convexHull ℝ (Set.range p), Generic p y ∧ Keeps p x y := by
  classical
  have three (a b : I) : ∃ k, b ≠ k ∧ k ≠ a := by
    have hm := hh.1
    have hv := hh.2.2.1
    have dist (i j : ℕ) (hi : i < h) (hj : j < h) (hne : i ≠ j) : v i ≠ v j :=
      fun he => hne (hv hi hj he)
    have e := dist 0 1 (by omega) (by omega) (by decide)
    have f := dist 0 2 (by omega) (by omega) (by decide)
    have g := dist 1 2 (by omega) (by omega) (by decide)
    by_contra hn
    have h0 : b = v 0 ∨ v 0 = a := by by_contra! c; exact hn ⟨_, c⟩
    have h1 : b = v 1 ∨ v 1 = a := by by_contra! c; exact hn ⟨_, c⟩
    have h2 : b = v 2 ∨ v 2 = a := by by_contra! c; exact hn ⟨_, c⟩
    grind
  suffices ∀ s : Finset (I × I), ∃ y ∈ convexHull ℝ (Set.range p), Keeps p x y ∧
      ∀ z ∈ s, z.1 ≠ z.2 → ctDet (p z.1) (p z.2) y ≠ 0 by
    obtain ⟨y,hy,hk,hn⟩ := this Finset.univ
    exact ⟨y,hy,fun i j => hn (i,j) (Finset.mem_univ _),hk⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨x,hx,fun _ _ h => h,by simp⟩
  | @insert z s _ ih =>
    obtain ⟨a,b⟩ := z
    obtain ⟨y,hy,hk,hn⟩ := ih
    by_cases ht : a ≠ b ∧ ctDet (p a) (p b) y = 0
    · obtain ⟨k,hb,ha⟩ := three a b
      obtain ⟨t,htp,htl,hs⟩ := step p y (p k)
      refine ⟨_,convex_convexHull ℝ _ hy (subset_convexHull ℝ _ ⟨k,rfl⟩)
        (sub_nonneg.mpr htl.le) htp.le (sub_add_cancel _ _),
        fun i j h => hs i j (hk i j h), ?_⟩
      intro z hz hne
      rcases Finset.mem_insert.mp hz with rfl | hz
      · change ctDet (p a) (p b) _ ≠ 0
        rw [blend, ht.2, mul_zero, zero_add]
        exact mul_ne_zero htp.ne' (hg.2 a b k ht.1 hb ha)
      · exact hs.ne _ _ (hn z hz hne)
    · refine ⟨y,hy,hk,?_⟩
      intro z hz hne
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact fun he => ht ⟨hne,he⟩
      · exact hn z hz hne

omit [Fintype I] in
theorem generic_inside {h : ℕ} {v : ℕ → I}
    (hh : HullOrder p h v) {x : CTPoint} (hx : x ∈ convexHull ℝ (Set.range p))
    (gx : Generic p x) : Inside p h v x := by
  intro i hi
  have hv : v i ≠ v (i+1) := by
    by_cases hn : i+1 < h
    · exact fun he => (show i ≠ i+1 by omega) (hh.2.2.1 hi hn he)
    · have hb := hh.1
      rw [show i+1=h by omega, hh.2.1]
      exact fun he => (show i ≠ 0 by omega) (hh.2.2.1 hi (show 0 < h by omega) he)
  apply lt_of_le_of_ne _ (gx _ _ hv).symm
  let D := ctDet (p (v i)) (p (v (i+1)))
  have hs : Set.range p ⊆ {z | 0 ≤ D z} := by
    rintro _ ⟨j,rfl⟩
    exact hh.2.2.2 i hi j
  have hc : Convex ℝ {z | 0 ≤ D z} := by
    intro a ha b hb u w hu hw huw
    change 0 ≤ D (u • a + w • b)
    rw [show u=1-w by linarith]
    unfold D
    rw [blend]
    exact add_nonneg (mul_nonneg (by linarith) ha) (mul_nonneg hw hb)
  exact convexHull_min hs hc hx



end CT

/- FaceArea -/
namespace CT
variable {I : Type} {p : I → CTPoint} {t : Face I}

theorem detCombo (a b x y : CTPoint) {s r : ℝ} (h : s + r = 1) :
    ctDet a b (s • x + r • y) = s * ctDet a b x + r * ctDet a b y := by
  have hr : r = 1 - s := by linarith
  rw [hr]
  simp only [ctDet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem areaTest {S : Set I} (a b : CTPoint)
    (h : ∀ i ∈ S, 0 ≤ ctDet a b (p i)) {x : CTPoint} (hx : x ∈ ctArea p S) :
    0 ≤ ctDet a b x := by
  have hc : Convex ℝ {y | 0 ≤ ctDet a b y} := by
    intro y hy z hz s r hs hr he
    change 0 ≤ ctDet a b _
    rw [detCombo a b y z he]
    exact add_nonneg (mul_nonneg hs hy) (mul_nonneg hr hz)
  apply convexHull_min (s := p '' S) _ hc hx
  rintro _ ⟨i, hi, rfl⟩
  exact h i hi

private theorem pairMem {S : Set CTPoint} (hc : Convex ℝ S) {a b : CTPoint}
    {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (he : s + r = 1)
    (ha : 0 < s → a ∈ S) (hb : 0 < r → b ∈ S) : s • a + r • b ∈ S := by
  rcases hs.eq_or_lt with h | h
  · have hr' : r = 1 := by linarith
    simpa [← h, hr'] using hb (by linarith)
  rcases hr.eq_or_lt with k | k
  · have hs' : s = 1 := by linarith
    simpa [← k, hs'] using ha h
  exact hc (ha h) (hb k) hs hr he

private theorem tripleMem {S : Set CTPoint} (hc : Convex ℝ S) {a b c : CTPoint}
    {s r q : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hq : 0 ≤ q) (he : s + r + q = 1)
    (ha : 0 < s → a ∈ S) (hb : 0 < r → b ∈ S) (hc' : 0 < q → c ∈ S) :
    s • a + r • b + q • c ∈ S := by
  rcases (add_nonneg hs hr).eq_or_lt with h | h
  · have hs' : s = 0 := by linarith
    have hr' : r = 0 := by linarith
    have hq' : q = 1 := by linarith
    simpa [hs', hr', hq'] using hc' (by linarith)
  have hm := pairMem hc (a := a) (b := b) (div_nonneg hs h.le) (div_nonneg hr h.le)
    (by rw [← add_div, div_self h.ne']) (fun hh => ha ((div_pos_iff_of_pos_right h).mp hh))
    (fun hh => hb ((div_pos_iff_of_pos_right h).mp hh))
  have hf := pairMem hc h.le hq he (fun _ => hm) hc'
  rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne'] at hf

theorem barySum (a b c x : CTPoint) :
    ctDet b c x + ctDet c a x + ctDet a b x = ctDet a b c := by
  unfold ctDet
  ring

theorem baryMem {S : Set CTPoint} (hc : Convex ℝ S) {a b c x : CTPoint}
    (ht : 0 < ctDet a b c)
    (hab : 0 ≤ ctDet a b x) (hbc : 0 ≤ ctDet b c x) (hca : 0 ≤ ctDet c a x)
    (ha : 0 < ctDet b c x → a ∈ S) (hb : 0 < ctDet c a x → b ∈ S)
    (hc' : 0 < ctDet a b x → c ∈ S) : x ∈ S := by
  have hm := tripleMem hc (a := a) (b := b) (c := c)
    (div_nonneg hbc ht.le) (div_nonneg hca ht.le) (div_nonneg hab ht.le)
    (by rw [← add_div, ← add_div, barySum, div_self ht.ne'])
    (fun h => ha ((div_pos_iff_of_pos_right ht).mp h))
    (fun h => hb ((div_pos_iff_of_pos_right ht).mp h))
    (fun h => hc' ((div_pos_iff_of_pos_right ht).mp h))
  have he : (ctDet b c x / ctDet a b c) • a + (ctDet c a x / ctDet a b c) • b +
      (ctDet a b x / ctDet a b c) • c = x := by
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp <;> unfold ctDet <;> ring
  rwa [he] at hm

theorem vertArea {S : Set I} {i : I} (hi : i ∈ S) : p i ∈ ctArea p S :=
  subset_convexHull ℝ _ ⟨i, hi, rfl⟩

theorem faceArea (ht : Face.pos p t) (x : CTPoint) :
    x ∈ ctArea p t.verts ↔ 0 ≤ ctDet (p t.a) (p t.b) x ∧
    0 ≤ ctDet (p t.b) (p t.c) x ∧ 0 ≤ ctDet (p t.c) (p t.a) x := by
  constructor
  · intro hx
    refine ⟨areaTest _ _ ?_ hx, areaTest _ _ ?_ hx, areaTest _ _ ?_ hx⟩ <;>
      intro i hi <;> simp only [Face.verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hi <;>
      rcases hi with rfl | rfl | rfl <;> unfold Face.pos at ht <;>
      unfold ctDet at ht ⊢ <;> linarith only [ht]
  · rintro ⟨hab, hbc, hca⟩
    refine baryMem (convex_convexHull ℝ _) ht hab hbc hca ?_ ?_ ?_ <;>
      intro _ <;> apply vertArea <;> simp [Face.verts]

end CT

/- ClosedCover -/
namespace CT

variable {I J : Type} {p : I → CTPoint} {f : J → Face I} {h : ℕ} {v : ℕ → I}

theorem area_in_hull {S : Set I} : ctArea p S ⊆ convexHull ℝ (Set.range p) :=
  convexHull_mono (Set.image_subset_range _ _)

theorem strict_area {t : Face I} {x : CTPoint} (ht : Face.pos p t)
    (he : Face.strict p t x) : x ∈ ctArea p t.verts :=
  (faceArea ht x).mpr ⟨he.1.le,he.2.1.le,he.2.2.le⟩

theorem Keeps.strict {x y : CTPoint} {t : Face I} (hk : Keeps p x y)
    (hs : Face.strict p t x) : Face.strict p t y :=
  ⟨hk _ _ hs.1,hk _ _ hs.2.1,hk _ _ hs.2.2⟩

theorem closed_test {x y : CTPoint} {a b : I} (hk : Keeps p x y)
    (ht : 0 < ctDet (p a) (p b) y) : 0 ≤ ctDet (p a) (p b) x := by
  have rev (z : CTPoint) : ctDet (p b) (p a) z = -ctDet (p a) (p b) z := by
    unfold ctDet
    ring
  by_contra! hn
  have he := hk b a (by rw [rev]; linarith)
  rw [rev] at he
  linarith

variable [Fintype I]

theorem closed_cover (hg : ctGeneral p) (hh : HullOrder p h v)
    (hp : ∀ j, Face.pos p (f j))
    (count : ∀ x, Generic p x → Inside p h v x → ∃! j, Face.strict p (f j) x) :
    (∀ x, x ∈ convexHull ℝ (Set.range p) ↔ ∃ j, x ∈ ctArea p (f j).verts) ∧
    (∀ i j, i ≠ j → ∀ x, Face.strict p (f i) x → Face.strict p (f j) x → False) := by
  constructor
  · intro x
    constructor
    · intro hx
      obtain ⟨y,hy,hn,hk⟩ := generic_point hg hh x hx
      obtain ⟨j,hj,_⟩ := count y hn (generic_inside hh hy hn)
      exact ⟨j,(faceArea (hp j) x).mpr
        ⟨closed_test hk hj.1,closed_test hk hj.2.1,closed_test hk hj.2.2⟩⟩
    · rintro ⟨j,hj⟩
      exact area_in_hull hj
  · intro i j hij x hi hj
    obtain ⟨y,hy,hn,hk⟩ := generic_point hg hh x (area_in_hull (strict_area (hp i) hi))
    exact hij ((count y hn (generic_inside hh hy hn)).unique (hk.strict hi) (hk.strict hj))


end CT

/- SignedMesh -/
namespace CT

variable {I J : Type} [Fintype I] {p : I → CTPoint} {f : J → Face I} {h : ℕ} {v : ℕ → I}

theorem mesh_of_count (hg : ctGeneral p) (hh : HullOrder p h v)
    (hp : ∀ j, Face.pos p (f j)) (used : ∀ i, ∃ j, i ∈ (f j).verts)
    (count : ∀ x, Generic p x → Inside p h v x → ∃! j, Face.strict p (f j) x)
    (meet : ∀ t u : Face I, Face.pos p t → Face.pos p u →
      (∀ x, Face.strict p t x → Face.strict p u x → False) →
      ctArea p t.verts ∩ ctArea p u.verts = ctArea p (t.verts ∩ u.verts)) :
    ctMesh p (convexHull ℝ (Set.range p)) (Set.range fun j => (f j).verts) := by
  obtain ⟨cov,disj⟩ := closed_cover hg hh hp count
  refine ⟨hg.1,?_,?_,?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    exact ⟨(f j).a,(f j).b,(f j).c,rfl,(hp j).ne'⟩
  · intro i
    obtain ⟨j,hj⟩ := used i
    exact ⟨_, ⟨j,rfl⟩, hj⟩
  · intro x
    rw [cov]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨_,⟨j,rfl⟩,hj⟩
    · rintro ⟨_,⟨j,rfl⟩,hj⟩
      exact ⟨j,hj⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    by_cases hij : i = j
    · subst j
      simp
    · exact meet (f i) (f j) (hp i) (hp j) (disj i j hij)


end CT

/- FaceMeet -/
namespace CT

variable {I : Type} {p : I → CTPoint} {t u : Face I} {x y : CTPoint}

private def goesIn (p : I → CTPoint) (t : Face I) (x y : CTPoint) : Prop :=
  (ctDet (p t.a) (p t.b) x = 0 → 0 < ctDet (p t.a) (p t.b) y) ∧
  (ctDet (p t.b) (p t.c) x = 0 → 0 < ctDet (p t.b) (p t.c) y) ∧
  (ctDet (p t.c) (p t.a) x = 0 → 0 < ctDet (p t.c) (p t.a) y)

private theorem bound {a b : ℝ} (ha : 0 ≤ a) (h : a = 0 → 0 < b) :
    ∃ M : ℝ, ∀ r ≥ M, 0 < r * a + b := by
  rcases ha.eq_or_lt with he | hp
  · exact ⟨0, fun r _ => by simpa [← he] using h he.symm⟩
  refine ⟨(1-b)/a, fun r hr => ?_⟩
  linarith only [(div_le_iff₀ hp).mp hr]

private theorem strictStep (ht : t.pos p) (hx : x ∈ ctArea p t.verts) (h : goesIn p t x y) :
    ∃ z, t.strict p z ∧ (∀ S : Set CTPoint, Convex ℝ S → x ∈ S → y ∈ S → z ∈ S) ∧
      ∀ a b, 0 ≤ ctDet a b x → 0 < ctDet a b y → 0 < ctDet a b z := by
  obtain ⟨ha, hb, hc⟩ := (faceArea ht x).mp hx
  obtain ⟨A, hA⟩ := bound ha h.1
  obtain ⟨B, hB⟩ := bound hb h.2.1
  obtain ⟨C, hC⟩ := bound hc h.2.2
  let r := max 0 (max A (max B C))
  have hr : 0 ≤ r := le_max_left _ _
  have hp : 0 < r+1 := by linarith
  have he : r/(r+1) + 1/(r+1) = 1 := by rw [← add_div, div_self hp.ne']
  refine ⟨(r/(r+1)) • x + (1/(r+1)) • y, ?_,
    (fun _ hs h1 h2 => hs h1 h2 (div_nonneg hr hp.le) (div_nonneg zero_le_one hp.le) he), ?_⟩
  have aux (a b : CTPoint) (hxy : 0 < r * ctDet a b x + ctDet a b y) :
      0 < ctDet a b ((r/(r+1)) • x + (1/(r+1)) • y) := by
    rw [detCombo a b x y he, div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, ← add_div]
    exact div_pos hxy hp
  exact ⟨aux _ _ (hA _ (le_max_of_le_right (le_max_left _ _))),
    aux _ _ (hB _ (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))),
    aux _ _ (hC _ (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))⟩

  intro a b h1 h2
  rw [detCombo a b x y he]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hr hp.le) h1)
    (mul_pos (div_pos zero_lt_one hp) h2)

private theorem strictExists (ht : t.pos p) : ∃ y, t.strict p y := by
  refine ⟨((1/3 : ℝ) • (p t.a + p t.b + p t.c)), ?_⟩
  unfold Face.strict
  unfold Face.pos at ht
  simp only [ctDet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at ht ⊢
  exact ⟨by linarith only [ht], by linarith only [ht], by linarith only [ht]⟩

private theorem notStrict (ht : t.pos p) (hu : u.pos p)
    (hd : ∀ z, t.strict p z → u.strict p z → False)
    (hx : x ∈ ctArea p t.verts) (hy : x ∈ ctArea p u.verts) : ¬t.strict p x := by
  intro h
  obtain ⟨c, hc⟩ := strictExists hu
  obtain ⟨z, hz, _, hz'⟩ := strictStep ht hx (y := c)
    ⟨fun f => (h.1.ne f.symm).elim, fun f => (h.2.1.ne f.symm).elim, fun f => (h.2.2.ne f.symm).elim⟩
  obtain ⟨h1, h2, h3⟩ := (faceArea hu x).mp hy
  exact hd z hz ⟨hz' _ _ h1 hc.1, hz' _ _ h2 hc.2.1, hz' _ _ h3 hc.2.2⟩

private theorem sameEdgeLabel (hg : ctGeneral p) {a b j : I} (hab : a ≠ b)
    (h : ctDet (p a) (p b) (p j) = 0) : j = a ∨ j = b := by
  by_cases ha : j = a
  · exact Or.inl ha
  exact Or.inr (Classical.byContradiction fun hb => hg.2 a b j hab (Ne.symm hb) ha h)

private theorem faceDistinct (ht : t.pos p) : t.a ≠ t.b ∧ t.b ≠ t.c ∧ t.c ≠ t.a := by
  unfold Face.pos at ht
  refine ⟨?_, ?_, ?_⟩ <;> intro he <;> rw [he] at ht <;> unfold ctDet at ht <;> linarith

private theorem vertexOf (hg : ctGeneral p) (hu : u.pos p) {j : I}
    (hx : p j ∈ ctArea p u.verts) (hs : ¬u.strict p (p j)) : j ∈ u.verts := by
  obtain ⟨ha, hb, hc⟩ := (faceArea hu _).mp hx
  obtain ⟨hab, hbc, hca⟩ := faceDistinct hu
  by_contra hj
  simp only [Face.verts, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hj
  exact hs ⟨ha.lt_of_ne (Ne.symm (hg.2 _ _ _ hab (Ne.symm hj.2.1) hj.1)),
    hb.lt_of_ne (Ne.symm (hg.2 _ _ _ hbc (Ne.symm hj.2.2) hj.2.1)),
    hc.lt_of_ne (Ne.symm (hg.2 _ _ _ hca (Ne.symm hj.1) hj.2.2))⟩

private theorem edgeMeet (hg : ctGeneral p) (ht : t.pos p) (hu : u.pos p)
    (hd : ∀ z, t.strict p z → u.strict p z → False)
    (hx : x ∈ ctArea p t.verts) (hy : x ∈ ctArea p u.verts)
    {a b : I} (ha : a ∈ t.verts) (hb : b ∈ t.verts) (hab : a ≠ b)
    (hx0 : ctDet (p a) (p b) x = 0)
    (hdir : ∀ q, 0 < ctDet (p a) (p b) q → goesIn p t x q) :
    x ∈ ctArea p (t.verts ∩ u.verts) := by
  let D := ctDet (p a) (p b)
  have hs (j : I) (hj : j ∈ u.verts) : D (p j) ≤ 0 := by
    apply le_of_not_gt
    intro h
    obtain ⟨z, hz, hconv, _⟩ := strictStep ht hx (hdir _ h)
    have hz' : z ∈ ctArea p u.verts :=
      hconv _ (convex_convexHull ℝ _) hy (vertArea hj)
    exact notStrict ht hu hd ((faceArea ht z).mpr ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) hz' hz
  have ok (j : I) (hj : j ∈ u.verts) {r : ℝ} (he : r * D (p j) = 0) (hr : 0 < r) :
      p j ∈ ctArea p (t.verts ∩ u.verts) := by
    refine vertArea ⟨?_, hj⟩
    rcases sameEdgeLabel hg hab ((mul_eq_zero.mp he).resolve_left hr.ne') with h | h
    · exact h.symm ▸ ha
    · exact h.symm ▸ hb
  have hA : u.a ∈ u.verts := by simp [Face.verts]
  have hB : u.b ∈ u.verts := by simp [Face.verts]
  have hC : u.c ∈ u.verts := by simp [Face.verts]
  obtain ⟨h1, h2, h3⟩ := (faceArea hu _).mp hy
  have hEq :
      ctDet (p u.b) (p u.c) x * D (p u.a) +
      ctDet (p u.c) (p u.a) x * D (p u.b) +
      ctDet (p u.a) (p u.b) x * D (p u.c) = 0 := by
    calc
      _ = ctDet (p u.a) (p u.b) (p u.c) * ctDet (p a) (p b) x := by
        unfold D ctDet
        ring
      _ = 0 := by rw [hx0, mul_zero]
  have hA' := mul_nonpos_of_nonneg_of_nonpos h2 (hs _ hA)
  have hB' := mul_nonpos_of_nonneg_of_nonpos h3 (hs _ hB)
  have hC' := mul_nonpos_of_nonneg_of_nonpos h1 (hs _ hC)
  refine baryMem (convex_convexHull ℝ _) hu h1 h2 h3 (ok _ hA ?_) (ok _ hB ?_) (ok _ hC ?_)
    <;> linarith only [hEq, hA', hB', hC']

theorem meet (hg : ctGeneral p) (t u : Face I) (ht : Face.pos p t) (hu : Face.pos p u)
    (hd : ∀ x, Face.strict p t x → Face.strict p u x → False) :
    ctArea p t.verts ∩ ctArea p u.verts = ctArea p (t.verts ∩ u.verts) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hy⟩
    obtain ⟨hab, hbc, hca⟩ := faceDistinct ht
    obtain ⟨ha, hb, hc⟩ := (faceArea ht _).mp hx
    have hA : t.a ∈ t.verts := by simp [Face.verts]
    have hB : t.b ∈ t.verts := by simp [Face.verts]
    have hC : t.c ∈ t.verts := by simp [Face.verts]
    have hv (j : I) (hj : j ∈ t.verts) (he : x ∈ ({p j} : Set CTPoint)) :
        x ∈ ctArea p (t.verts ∩ u.verts) := by
      have hs := notStrict hu ht (fun z h k => hd z k h) hy hx
      have h : x = p j := he
      subst x
      exact vertArea ⟨hj, vertexOf hg hu hy hs⟩
    rcases ha.eq_or_lt with e1 | e1
    · rcases hb.eq_or_lt with e2 | e2
      · refine hv _ hB (baryMem (convex_singleton _) ht ha hb hc ?_ ?_ ?_)
        · exact fun h => (h.ne e2).elim
        · exact fun _ => rfl
        · exact fun h => (h.ne e1).elim
      rcases hc.eq_or_lt with e3 | e3
      · refine hv _ hA (baryMem (convex_singleton _) ht ha hb hc ?_ ?_ ?_)
        · exact fun _ => rfl
        · exact fun h => (h.ne e3).elim
        · exact fun h => (h.ne e1).elim
      exact edgeMeet hg ht hu hd hx hy hA hB hab e1.symm
        (fun _ h => ⟨fun _ => h, fun f => (e2.ne f.symm).elim, fun f => (e3.ne f.symm).elim⟩)
    rcases hb.eq_or_lt with e2 | e2
    · rcases hc.eq_or_lt with e3 | e3
      · refine hv _ hC (baryMem (convex_singleton _) ht ha hb hc ?_ ?_ ?_)
        · exact fun h => (h.ne e2).elim
        · exact fun h => (h.ne e3).elim
        · exact fun _ => rfl
      exact edgeMeet hg ht hu hd hx hy hB hC hbc e2.symm
        (fun _ h => ⟨fun f => (e1.ne f.symm).elim, fun _ => h, fun f => (e3.ne f.symm).elim⟩)
    rcases hc.eq_or_lt with e3 | e3
    · exact edgeMeet hg ht hu hd hx hy hC hA hca e3.symm
        (fun _ h => ⟨fun f => (e1.ne f.symm).elim, fun f => (e2.ne f.symm).elim, fun _ => h⟩)
    exact (notStrict ht hu hd hx hy ⟨e1, e2, e3⟩).elim
  · intro x hx
    exact ⟨convexHull_mono (Set.image_mono Set.inter_subset_left) hx,
      convexHull_mono (Set.image_mono Set.inter_subset_right) hx⟩

end CT

/- RayCount -/
namespace CT

namespace Ray

private noncomputable def rise (a b : ℝ) : ℤ :=
  if a ≤ 0 ∧ 0 < b then 1 else 0

private noncomputable def cross (a b r : ℝ) : ℤ :=
  if 0 < r then rise a b else if r < 0 then -rise b a else 0

private theorem cross_pos {a b r : ℝ} (hr : 0 < r) : cross a b r = rise a b := by
  rw [cross, ite_eq_left hr]

private theorem cross_neg {a b r : ℝ} (hr : r < 0) : cross a b r = -rise b a := by
  rw [cross, ite_eq_right hr.not_gt, ite_eq_left hr]

private theorem rise_add {a b c u v w : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hw : 0 < w) (eq : u * a + w * c = v * b) :
    rise a b + rise b c = rise a c := by
  rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb <;>
    rcases le_or_gt c 0 with hc | hc <;>
    simp [rise, ha, hb, hc, not_lt.mpr, not_le.mpr]
  · linarith only [eq, mul_nonpos_of_nonneg_of_nonpos hu.le ha,
      mul_nonpos_of_nonneg_of_nonpos hw.le hc, mul_pos hv hb]
  · linarith only [eq, mul_pos hu ha, mul_pos hw hc,
      mul_nonpos_of_nonneg_of_nonpos hv.le hb]

private theorem mixed {a b c r s t : ℝ} (eq : s*a + t*b + r*c = 0)
    (hs : (0 < r ∧ 0 < s ∧ t < 0) ∨ (r < 0 ∧ s < 0 ∧ 0 < t)) :
    cross a b r + cross b c s + cross c a t = 0 := by
  rcases hs with ⟨hr, hs, ht⟩ | ⟨hr, hs, ht⟩
  · rw [cross_pos hr, cross_pos hs, cross_neg ht,
      rise_add hs (neg_pos.mpr ht) hr (by linarith only [eq]), add_neg_cancel]
  · rw [cross_neg hr, cross_neg hs, cross_pos ht]
    have h := rise_add (a := c) (b := b) (c := a)
      (neg_pos.mpr hr) ht (neg_pos.mpr hs) (by linarith only [eq])
    linarith only [h]

private theorem all_pos {a b c r s t : ℝ} (eq : s*a + t*b + r*c = 0)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hne : a ≠ 0 ∨ b ≠ 0) :
    cross a b r + cross b c s + cross c a t = 1 := by
  rw [cross_pos hr, cross_pos hs, cross_pos ht]
  rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb <;>
    rcases le_or_gt c 0 with hc | hc <;>
    simp [rise, ha, hb, hc, not_lt.mpr, not_le.mpr]
  · have hrc := mul_nonpos_of_nonneg_of_nonpos hr.le hc
    rcases hne with h | h
    · linarith only [eq, hrc, mul_neg_of_pos_of_neg hs (lt_of_le_of_ne ha h),
        mul_nonpos_of_nonneg_of_nonpos ht.le hb]
    · linarith only [eq, hrc, mul_neg_of_pos_of_neg ht (lt_of_le_of_ne hb h),
        mul_nonpos_of_nonneg_of_nonpos hs.le ha]
  · linarith only [eq, mul_pos hs ha, mul_pos ht hb, mul_pos hr hc]

private theorem signs {a b c r s t : ℝ} (eq : s*a + t*b + r*c = 0)
    (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (hp : 0 < r + s + t)
    (hne : a ≠ 0 ∨ b ≠ 0) :
    cross a b r + cross b c s + cross c a t =
      if 0 < r ∧ 0 < s ∧ 0 < t then 1 else 0 := by
  have eq' : t*b + r*c + s*a = 0 := by linarith only [eq]
  have eq'' : r*c + s*a + t*b = 0 := by linarith only [eq]
  rcases hr.lt_or_gt with hr | hr <;> rcases hs.lt_or_gt with hs | hs <;>
    rcases ht.lt_or_gt with ht | ht
  · linarith only [hp, hr, hs, ht]
  · rw [ite_eq_right (fun h => hr.not_gt h.1)]
    exact mixed eq (.inr ⟨hr, hs, ht⟩)
  · rw [ite_eq_right (fun h => hr.not_gt h.1)]
    linarith only [mixed eq'' (.inr ⟨ht, hr, hs⟩)]
  · rw [ite_eq_right (fun h => hr.not_gt h.1)]
    linarith only [mixed eq' (.inl ⟨hs, ht, hr⟩)]
  · rw [ite_eq_right (fun h => hs.not_gt h.2.1)]
    linarith only [mixed eq' (.inr ⟨hs, ht, hr⟩)]
  · rw [ite_eq_right (fun h => hs.not_gt h.2.1)]
    linarith only [mixed eq'' (.inl ⟨ht, hr, hs⟩)]
  · rw [ite_eq_right (fun h => ht.not_gt h.2.2)]
    exact mixed eq (.inl ⟨hr, hs, ht⟩)
  · rw [ite_eq_left ⟨hr, hs, ht⟩]
    exact all_pos eq hr hs ht hne

variable {I : Type} {p : I → CTPoint} {x : CTPoint}

private noncomputable def edge (p : I → CTPoint) (o : I) (x : CTPoint) (a b : I) : ℤ :=
  cross (ctDet (p o) (p a) x) (ctDet (p o) (p b) x) (ctDet (p a) (p b) x)

private theorem edge_rev (p : I → CTPoint) (o : I) (x : CTPoint) (a b : I) :
    edge p o x a b = -edge p o x b a := by
  have hr : ctDet (p b) (p a) x = -ctDet (p a) (p b) x := by unfold ctDet; ring
  unfold edge
  rw [hr]
  rcases lt_trichotomy (ctDet (p a) (p b) x) 0 with h | h | h
  · rw [cross_neg h, cross_pos (neg_pos.mpr h)]
  · simp [h, cross]
  · rw [cross_pos h, cross_neg (neg_neg_of_pos h), neg_neg]

-- Barycentric balance for the linear test defining the two sides of the ray.
private theorem balance (o a b c x : CTPoint) :
    ctDet b c x * ctDet o a x + ctDet c a x * ctDet o b x +
      ctDet a b x * ctDet o c x = 0 := by
  unfold ctDet
  ring

private theorem face_count (o : I) (t : Face I) (hp : Face.pos p t)
    (hx : Generic p x) [Decidable (Face.strict p t x)] :
    Face.weight (edge p o x) t = if Face.strict p t x then 1 else 0 := by
  unfold Face.pos at hp
  have hab : t.a ≠ t.b := by
    intro h
    rw [h] at hp
    simp [ctDet] at hp
  have hbc : t.b ≠ t.c := by
    intro h
    rw [h] at hp
    simp [ctDet, mul_comm] at hp
  have hca : t.c ≠ t.a := by
    intro h
    rw [h] at hp
    simp [ctDet] at hp
  have hne : ctDet (p o) (p t.a) x ≠ 0 ∨ ctDet (p o) (p t.b) x ≠ 0 := by
    by_cases h : o = t.a
    · exact .inr (hx o t.b (h.symm ▸ hab))
    · exact .inl (hx o t.a h)
  have hsum : 0 < ctDet (p t.a) (p t.b) x + ctDet (p t.b) (p t.c) x +
      ctDet (p t.c) (p t.a) x := by
    convert hp using 1
    unfold ctDet
    ring
  have hr := signs (balance (p o) (p t.a) (p t.b) (p t.c) x)
    (hx _ _ hab) (hx _ _ hbc) (hx _ _ hca) hsum hne
  by_cases h : Face.strict p t x
  · rw [ite_eq_left h]
    exact hr.trans (ite_eq_left h)
  · rw [ite_eq_right h]
    exact hr.trans (ite_eq_right h)

private theorem ray_identity (o y a b x : CTPoint) :
    ctDet a b o * ctDet o y x =
      ctDet o a x * ctDet o y b - ctDet o b x * ctDet o y a := by
  unfold ctDet
  ring

private theorem hull_count {h : ℕ} {v : ℕ → I}
    (hg : ctGeneral p) (hh : HullOrder p h v) (hi : Inside p h v x) :
    (∑ i ∈ Finset.range h, edge p (v 0) x (v i) (v (i+1))) = 1 := by
  obtain ⟨hh, close, inj, supp⟩ := hh
  have hz : 0 < h := by omega
  have ho : ctDet (p (v 0)) (p (v 0)) x = 0 := by simp [ctDet]
  have hy : 0 < ctDet (p (v 0)) (p (v 1)) x := hi 0 hz
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hz)]
  · rw [edge, cross_pos hy, rise, ite_eq_left ⟨ho.le, hy⟩]
  intro i imem ine
  have ih := Finset.mem_range.mp imem
  rw [edge, cross_pos (hi i ih), rise, ite_eq_right]
  rintro ⟨ha, hb⟩
  have il : i + 1 < h := by
    rcases (Nat.succ_le_of_lt ih).eq_or_lt with hi' | hi'
    · change i + 1 = h at hi'
      rw [hi', close, ho] at hb
      exact (lt_irrefl _ hb).elim
    · exact hi'
  have hne : ctDet (p (v i)) (p (v (i+1))) (p (v 0)) ≠ 0 := by
    apply hg.2
    · exact fun h => (Nat.ne_of_lt (Nat.lt_succ_self i)) (inj ih il h)
    · exact fun h => (Nat.succ_ne_zero i) (inj il hz h)
    · exact fun h => ine (inj ih hz h.symm)
  have hpos := lt_of_le_of_ne (supp i ih (v 0)) (Ne.symm hne)
  have hn := mul_pos hpos hy
  rw [ray_identity] at hn
  exact (not_lt.mpr (sub_nonpos.mpr (le_trans
    (mul_nonpos_of_nonpos_of_nonneg ha (supp 0 hz (v (i+1))))
    (mul_nonneg hb.le (supp 0 hz (v i)))))) hn

end Ray

/-- A generic query on the inner side of every hull edge belongs strictly
to exactly one face of a positive family with the specified boundary. -/
theorem count {I J : Type} [Fintype I] [Fintype J] {p : I → CTPoint} {h : ℕ}
    {v : ℕ → I} {f : J → Face I} (hg : ctGeneral p) (hh : HullOrder p h v)
    (hp : ∀ j, Face.pos p (f j)) (he : Edges h v f) (x : CTPoint)
    (hx : Generic p x) (hi : Inside p h v x) : ∃! j, Face.strict p (f j) x := by
  classical
  have hs := (he (Ray.edge p (v 0) x) (Ray.edge_rev p (v 0) x)).trans
    (Ray.hull_count hg hh hi)
  have hsum : (∑ j, if Face.strict p (f j) x then (1 : ℤ) else 0) = 1 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) hs
    exact fun j _ => (Ray.face_count (v 0) (f j) (hp j) hx).symm
  rw [← Finset.sum_filter] at hsum
  have hc : (Finset.univ.filter fun j => Face.strict p (f j) x).card = 1 := by
    simpa using hsum
  simpa using Finset.card_eq_one_iff_existsUnique.mp hc

end CT

/- Patches -/
namespace CT
variable {I : Type} {p q : I → CTPoint} {v : ℕ → I} {h : ℕ}

abbrev Wt (I : Type) := I → I → ℤ

def Patch (p q : I → CTPoint) (S : I → Prop) (E : Wt I → ℤ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (f : J → Face I),
    (∀ j, Face.pos p (f j)) ∧ (∀ j, Face.pos q (f j)) ∧
    (∀ i, S i → ∃ j, i ∈ (f j).verts) ∧
    ∀ w : Wt I, (∀ a b, w a b = -w b a) → ∑ j, Face.weight w (f j) = E w

variable {S T : I → Prop} {E F : Wt I → ℤ}

theorem Patch.single (t : Face I) (a : Face.pos p t) (b : Face.pos q t) :
    Patch p q (fun i => i ∈ t.verts) (fun w => t.weight w) := by
  refine ⟨Unit,inferInstance,fun _ => t,fun _ => a,fun _ => b,fun _ hi => ⟨(),hi⟩,?_⟩
  intros
  simp

theorem Patch.join (x : Patch p q S E) (y : Patch p q T F) :
    Patch p q (fun i => S i ∨ T i) (fun w => E w + F w) := by
  obtain ⟨J,inst,f,a,b,c,d⟩ := x
  obtain ⟨K,inst',g,a',b',c',d'⟩ := y
  refine ⟨J ⊕ K,inferInstance,Sum.elim f g,?_,?_,?_,?_⟩
  · rintro (i|i)
    · exact a i
    · exact a' i
  · rintro (i|i)
    · exact b i
    · exact b' i
  · rintro i (hi|hi)
    · obtain ⟨j,hj⟩ := c i hi
      exact ⟨.inl j,hj⟩
    · obtain ⟨j,hj⟩ := c' i hi
      exact ⟨.inr j,hj⟩
  · intro w hw
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (d w hw) (d' w hw)

theorem Patch.change (x : Patch p q S E) (s : ∀ i, T i → S i)
    (e : ∀ w, (∀ a b, w a b = -w b a) → E w = F w) : Patch p q T F := by
  obtain ⟨J,inst,f,a,b,c,d⟩ := x
  exact ⟨J,inst,f,a,b,fun i hi => c i (s i hi),fun w hw => (d w hw).trans (e w hw)⟩

def pathSum (v : ℕ → I) (r : ℕ) (w : Wt I) : ℤ :=
  ∑ i ∈ Finset.range r, w (v i) (v (i+1))

theorem Patch.finish [Fintype I] (x : Patch p q S E)
    (gp : ctGeneral p) (gq : ctGeneral q) (hp : HullOrder p h v) (hq : HullOrder q h v)
    (s : ∀ i, S i) (e : ∀ w, (∀ a b, w a b = -w b a) → E w = pathSum v h w) :
    ctCompatible p q := by
  obtain ⟨J,inst,f,a,b,c,d⟩ := x
  have he : Edges h v f := fun w hw => (d w hw).trans (e w hw)
  exact ⟨_,mesh_of_count gp hp a (fun i => c i (s i)) (count gp hp a he) (meet gp),
    mesh_of_count gq hq b (fun i => c i (s i)) (count gq hq b he) (meet gq)⟩

def Arc (p q : I → CTPoint) (v : ℕ → I) (a b : ℕ) (u : I) :=
  Patch p q (fun i => ∃ j, a ≤ j ∧ j < b ∧ v j = i)
    (fun w => pathSum v b w - pathSum v a w + w (v b) u - w (v a) u)

theorem arc {a b : ℕ} {u : I} (ab : a ≤ b)
    (hp : ∀ j, a ≤ j → j < b → 0 < ctDet (p (v j)) (p (v (j+1))) (p u))
    (hq : ∀ j, a ≤ j → j < b → 0 < ctDet (q (v j)) (q (v (j+1))) (q u)) :
    Arc p q v a b u := by
  induction b, ab using Nat.le_induction with
  | base =>
    unfold Arc Patch
    refine ⟨Empty,inferInstance,(Empty.elim : Empty → Face I),?_,?_,?_,?_⟩
    · intro j
      cases j
    · intro j
      cases j
    · rintro i ⟨j,hj,hk,_⟩
      omega
    · intros
      simp
  | succ b ab ih =>
    have h₁ := ih (fun j hj hk => hp j hj (by omega)) (fun j hj hk => hq j hj (by omega))
    have h₂ := Patch.single (p := p) (q := q) ⟨v b,v (b+1),u⟩
      (hp b ab (by omega)) (hq b ab (by omega))
    unfold Arc at *
    apply (h₁.join h₂).change
    · rintro i ⟨j,hj,hk,rfl⟩
      by_cases e : j = b
      · right
        simp [e, Face.verts]
      exact .inl ⟨j,hj,by omega,rfl⟩
    · intro w hw
      simp only [Face.weight,pathSum,Finset.sum_range_succ]
      rw [hw u (v b)]
      ring



end CT

/- Periodic -/
namespace CT

variable {I : Type} {p q : I → CTPoint} {v : ℕ → I} {h : ℕ}

def roll (h : ℕ) (v : ℕ → I) (x : ℕ) := v (x % h)

theorem roll_add (x : ℕ) : roll h v (x+h) = roll h v x := by simp [roll]

theorem roll_eq (he : v h = v 0) {i : ℕ} (hi : i ≤ h) : roll h v i = v i := by
  rcases hi.eq_or_lt with rfl | lt
  · simp [roll,he]
  · simp [roll,Nat.mod_eq_of_lt lt]

theorem roll_next (he : v h = v 0) (hh : 0 < h) (i : ℕ) :
    roll h v (i+1) = v (i%h+1) := by
  have hl := Nat.mod_lt i hh
  rw [← roll_eq he (show i%h+1 ≤ h by omega)]
  simp [roll]

theorem roll_sum (he : v h = v 0) (x : ℕ) (w : Wt I) :
    pathSum (roll h v) (x+h) w = pathSum (roll h v) x w + pathSum v h w := by
  induction x with
  | zero =>
    simp only [pathSum,Finset.range_zero,Finset.sum_empty,zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [roll_eq he hi'.le,roll_eq he hi']
  | succ x ih =>
    rw [show x.succ+h = (x+h)+1 by omega]
    unfold pathSum at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ _ x,ih,
      show x+h+1 = x+1+h by omega,roll_add,roll_add]
    ring

theorem roll_mem {x : ℕ} (hx : x < h) {j : ℕ} (hj : j < h) :
    ∃ i, x ≤ i ∧ i < x+h ∧ roll h v i = v j := by
  have e : roll h v j = v j := by simp [roll,Nat.mod_eq_of_lt hj]
  by_cases h' : x ≤ j
  · exact ⟨j,h',by omega,e⟩
  exact ⟨j+h,by omega,by omega,(roll_add j).trans e⟩

theorem roll_arc {a b : ℕ} {u : I} (ab : a ≤ b) (hh : 0 < h) (he : v h = v 0)
    (hp : Inside p h v (p u)) (hq : Inside q h v (q u)) :
    Arc p q (roll h v) a b u := by
  apply arc ab
  · intro i _ _
    rw [roll_next he hh]
    exact hp _ (Nat.mod_lt i hh)
  · intro i _ _
    rw [roll_next he hh]
    exact hq _ (Nat.mod_lt i hh)

def Step (p q : I → CTPoint) (x a b : I) : Prop :=
  ctDet (p a) (p b) (p x) < 0 ∧ ctDet (q a) (q b) (q x) < 0

theorem Step.patch {x a b : I} (s : Step p q x a b) :
    Patch p q (fun i => i = a ∨ i = b) (fun w => w b a + w x b - w x a) := by
  have pos (r : I → CTPoint) (hr : ctDet (r a) (r b) (r x) < 0) :
      Face.pos r ⟨b,a,x⟩ := by
    simp only [Face.pos,ctDet] at *
    linarith
  apply (Patch.single _ (pos p s.1) (pos q s.2)).change
  · rintro i (rfl|rfl) <;> simp [Face.verts]
  · intro w hw
    simp only [Face.weight]
    rw [hw a x]
    ring


end CT
