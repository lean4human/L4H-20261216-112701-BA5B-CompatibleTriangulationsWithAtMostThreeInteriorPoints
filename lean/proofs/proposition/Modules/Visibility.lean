import Target
import MeshCriteria
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/- MaskOrder -/
namespace CT

def slotSees (m : ℕ) (j : Fin 3) : Prop :=
  m = 2*j.val ∨ m = (2*j.val+1)%6 ∨ m = (2*j.val+5)%6

private theorem slot_exists (f : Fin 3 → ℝ) (h : ∃ j, f j < 0)
    (hs : 0 < f 0 + f 1 + f 2) :
    ∃ t : Fin 6, ∀ j, f j < 0 ↔ slotSees t.val j := by
  classical
  have hm : f 0 < 0 ∨ f 1 < 0 ∨ f 2 < 0 := by
    obtain ⟨j,hj⟩ := h
    have hj' := (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) j
    rcases hj' with rfl | rfl | rfl <;> simp [hj]
  have hn : ¬ (f 0 < 0 ∧ f 1 < 0 ∧ f 2 < 0) := by
    rintro ⟨a,b,c⟩
    linarith
  have table : ∀ a b c : Bool, (a ∨ b ∨ c) → ¬ (a ∧ b ∧ c) →
      ∃ t : Fin 6, (a ↔ slotSees t.val 0) ∧ (b ↔ slotSees t.val 1) ∧
        (c ↔ slotSees t.val 2) := by
    intro a b c hp hn'
    refine ⟨if a then (if b then 1 else if c then 5 else 0)
      else if b then (if c then 3 else 2) else 4, ?_⟩
    revert hp hn'
    unfold slotSees
    cases a <;> cases b <;> cases c <;> decide
  obtain ⟨t,h0,h1,h2⟩ := table (decide (f 0 < 0)) (decide (f 1 < 0)) (decide (f 2 < 0))
    (by simpa using hm) (by simpa using hn)
  refine ⟨t,?_⟩
  intro j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  rcases hj with rfl | rfl | rfl
  · simpa using h0
  · simpa using h1
  · simpa using h2

private theorem slot_drop : ∀ s t : Fin 6,
    (∀ j : Fin 3, (slotSees s.val (j+1) ↔ slotSees t.val j) →
      (slotSees s.val j ↔ slotSees t.val (j+1))) →
    t.val < s.val → slotSees s.val 2 ∧ ¬ slotSees t.val 2 := by
  unfold slotSees
  decide

private theorem slot_sign {a b c d : ℝ}
    (h : b*c < a*d) (hbc : b < 0 ↔ c < 0) : (a < 0 ↔ d < 0) := by
  have h0 : 0 ≤ b*c := by
    by_cases hb : b < 0
    · exact mul_nonneg_of_nonpos_of_nonpos hb.le (hbc.mp hb).le
    · exact mul_nonneg (le_of_not_gt hb) (le_of_not_gt (mt hbc.mpr hb))
  have h1 := h0.trans_lt h
  constructor
  · intro hx
    exact lt_of_not_ge fun hge => (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hx.le hge)) h1
  · intro hy
    exact lt_of_not_ge fun hge => (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hge hy.le)) h1

private theorem slot_det (a b c x y : CTPoint) :
    ctDet a b x * ctDet b c y - ctDet b c x * ctDet a b y =
      ctDet a b c * ctDet x y b := by
  unfold ctDet
  ring

private theorem slot_no_cross (a b x y z w : CTPoint)
    (h1 : ctDet a b x < 0) (h2 : 0 < ctDet a b y)
    (h3 : ctDet a b z < 0) (h4 : 0 < ctDet a b w)
    (h5 : 0 < ctDet x y z) (h6 : 0 ≤ ctDet x y w)
    (h7 : 0 ≤ ctDet z w x) (h8 : 0 ≤ ctDet z w y) : False := by
  have e : ctDet x y z * ctDet a b w - ctDet x y w * ctDet a b z +
      ctDet z w x * ctDet a b y - ctDet z w y * ctDet a b x = 0 := by
    unfold ctDet
    ring
  linarith only [e, mul_pos h5 h4, mul_nonpos_of_nonneg_of_nonpos h6 h3.le,
    mul_nonneg h7 h2.le, mul_nonpos_of_nonneg_of_nonpos h8 h1.le]

private theorem slot_lift {h : ℕ} (hh : 0 < h) (m : ℕ → Fin 6) (he : m h = m 0)
    (once : ∀ i j, i < j → j < h → m (i+1) < m i → m (j+1) < m j → False) :
    ∃ s : ℕ → ℕ, (∀ i, s i % 6 = (m i).val) ∧
      (∀ i j, i ≤ j → j ≤ h → s i ≤ s j) ∧ s h = s 0 + 6 ∧ s 0 < 6 := by
  classical
  let passed (i : ℕ) := i = h ∨ ∃ t < i, m (t+1) < m t
  let s (i : ℕ) := (m i).val + if passed i then 6 else 0
  have step (i : ℕ) (hi : i < h) : s i ≤ s (i+1) := by
    by_cases hp : passed i
    · obtain ⟨j,hj,hj'⟩ := hp.resolve_left hi.ne
      have hp' : passed (i+1) := Or.inr ⟨j,by omega,hj'⟩
      have hm := le_of_not_gt (once j i hj hi hj')
      simp only [s,ite_eq_left hp,ite_eq_left hp']
      omega
    · by_cases hp' : passed (i+1)
      · simp only [s,ite_eq_left hp',ite_eq_right hp]
        omega
      · have hm : m i ≤ m (i+1) := le_of_not_gt fun hlt =>
          hp' (Or.inr ⟨i,by omega,hlt⟩)
        simp only [s,ite_eq_right hp,ite_eq_right hp']
        omega
  have h0 : ¬ passed 0 := by simp [passed,hh.ne]
  have h₀ : s 0 = (m 0).val := by simp [s,h0]
  refine ⟨s,?_,?_,?_,by rw [h₀]; exact (m 0).isLt⟩
  · intro i
    dsimp [s]
    split <;> omega
  · intro i j hij
    induction hij with
    | refl => exact fun _ => le_rfl
    | step h ih =>
      intro hj
      exact (ih (by omega)).trans (step _ hj)
  · have h' : passed h := Or.inl rfl
    rw [h₀]
    simp [s,he,h']

theorem maskOrder {I : Type} {p : I → CTPoint} {h : ℕ} {v : ℕ → I} {u : Fin 3 → I}
    (hv : HullOrder p h v) (hi : ∀ j, Inside p h v (p (u j)))
    (ht : ∀ i j k : ℕ, i < j → j < k → k < h → 0 < ctDet (p (v i)) (p (v j)) (p (v k)))
    (hos : 0 < ctDet (p (u 0)) (p (u 1)) (p (u 2)))
    (hne : ∀ i < h, ∀ j : Fin 3, ctDet (p (u j)) (p (u (j+1))) (p (v i)) ≠ 0)
    (hm : ∀ i < h, ∃ j : Fin 3, ctDet (p (u j)) (p (u (j+1))) (p (v i)) < 0) :
    ∃ s : ℕ → ℕ, (∀ i < h, ∀ j : Fin 3,
        ctDet (p (u j)) (p (u (j+1))) (p (v i)) < 0 ↔ slotSees (s i % 6) j) ∧
      (∀ i j, i ≤ j → j ≤ h → s i ≤ s j) ∧ s h = s 0 + 6 ∧ s 0 < 6 := by
  classical
  let D (i : ℕ) (j : Fin 3) := ctDet (p (u j)) (p (u (j+1))) (p (v i))
  have hh : 0 < h := lt_of_lt_of_le (by decide : 0 < 3) hv.1
  have slots : ∀ i : ℕ, ∃ t : Fin 6, i < h → ∀ j, D i j < 0 ↔ slotSees t.val j := by
    intro i
    by_cases hx : i < h
    · have he : D i 0 + D i 1 + D i 2 = ctDet (p (u 0)) (p (u 1)) (p (u 2)) := by
        unfold D
        rw [show (0:Fin 3)+1 = 1 by decide, show (1:Fin 3)+1 = 2 by decide,
          show (2:Fin 3)+1 = 0 by decide]
        unfold ctDet
        ring
      obtain ⟨t,ht'⟩ := slot_exists (D i) (hm i hx) (he.symm ▸ hos)
      exact ⟨t,fun _ => ht'⟩
    · exact ⟨0,fun hbad => (hx hbad).elim⟩
  choose t ht' using slots
  let m (i : ℕ) := if i = h then t 0 else t i
  have dots (i : ℕ) (hx : i ≤ h) : ∀ j, D i j < 0 ↔ slotSees (m i).val j := by
    rcases hx.eq_or_lt with rfl | hx
    · simpa [D,m,hv.2.1] using ht' 0 hh
    · simpa [m,hx.ne] using ht' i hx
  have neD (i : ℕ) (hx : i ≤ h) : ∀ j, D i j ≠ 0 := by
    rcases hx.eq_or_lt with rfl | hx
    · simpa [D,hv.2.1] using hne 0 hh
    · exact hne i hx
  have cyclic (j : Fin 3) : 0 < ctDet (p (u j)) (p (u (j+1))) (p (u (j+1+1))) := by
    have he : ctDet (p (u j)) (p (u (j+1))) (p (u (j+1+1))) =
        ctDet (p (u 0)) (p (u 1)) (p (u 2)) := by
      have hj := (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) j
      rcases hj with rfl | rfl | rfl <;>
        simp only [show (0:Fin 3)+1 = 1 by decide, show (1:Fin 3)+1 = 2 by decide,
          show (2:Fin 3)+1 = 0 by decide] <;> unfold ctDet <;> ring
    exact he.symm ▸ hos
  have drop (i : ℕ) (hx : i < h) (hlt : m (i+1) < m i) :
      D i 2 < 0 ∧ 0 < D (i+1) 2 := by
    have rule (j : Fin 3) : (slotSees (m i).val (j+1) ↔ slotSees (m (i+1)).val j) →
        (slotSees (m i).val j ↔ slotSees (m (i+1)).val (j+1)) := by
      simp only [← dots i hx.le, ← dots (i+1) hx]
      apply slot_sign
      apply sub_pos.mp
      unfold D
      rw [slot_det]
      exact mul_pos (cyclic j) (hi (j+1) i hx)
    obtain ⟨h1,h2⟩ := slot_drop _ _ rule hlt
    exact ⟨(dots i hx.le 2).mpr h1, lt_of_le_of_ne (le_of_not_gt (mt (dots (i+1) hx 2).mp h2))
      (neD _ hx 2).symm⟩
  have once (i j : ℕ) (hij : i < j) (hj : j < h) (ha : m (i+1) < m i)
      (hb : m (j+1) < m j) : False := by
    have hi' := hij.trans hj
    obtain ⟨a,b⟩ := drop i hi' ha
    obtain ⟨c,d⟩ := drop j hj hb
    have hgap : i+1 < j := lt_of_le_of_ne hij (by
      intro he
      rw [he] at b
      exact (not_lt.mpr b.le) c)
    exact slot_no_cross _ _ _ _ _ _ a b c d (ht i (i+1) j (by omega) hgap hj)
      (hv.2.2.2 i hi' _) (hv.2.2.2 j hj _) (hv.2.2.2 j hj _)
  obtain ⟨s,hs,hmono,hl,h0⟩ := slot_lift hh m (by simp [m]) once
  refine ⟨s,?_,hmono,hl,h0⟩
  intro i hx j
  rw [hs]
  exact dots i hx.le j


end CT

/- ThreeAnchors -/
namespace ThreeAnchors

abbrev Edge := Fin 3

def Matching (R : Edge → Edge → Prop) : Prop :=
  (R 0 0 ∧ R 1 1 ∧ R 2 2) ∨ (R 0 1 ∧ R 1 2 ∧ R 2 0) ∨
  (R 0 2 ∧ R 1 0 ∧ R 2 1) ∨ (R 0 0 ∧ R 1 2 ∧ R 2 1) ∨
  (R 0 1 ∧ R 1 0 ∧ R 2 2) ∨ (R 0 2 ∧ R 1 1 ∧ R 2 0)

def Cross (R : Edge → Edge → Prop) : Prop :=
  ∃ i j, ∀ x y, R x y → x = i ∨ y = j

-- Every non-central vertex of a cross sees only the opposite centre.
theorem dichotomy (R : Edge → Edge → Prop)
    (row : ∀ x, ∃ y, R x y) (col : ∀ y, ∃ x, R x y) :
    Matching R ∨ Cross R := by
  classical
  have values : ∀ k : Edge, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have r (x : Edge) : R x 0 ∨ R x 1 ∨ R x 2 := by
    obtain ⟨y, h⟩ := row x
    have hy := values y
    rcases hy with rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (.inl h)
    · exact Or.inr (.inr h)
  have c (y : Edge) : R 0 y ∨ R 1 y ∨ R 2 y := by
    obtain ⟨x, h⟩ := col y
    have hx := values x
    rcases hx with rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (.inl h)
    · exact Or.inr (.inr h)
  by_cases hm : Matching R
  · exact .inl hm
  right
  by_contra h
  have outside (i j : Edge) : ∃ x y, R x y ∧ x ≠ i ∧ y ≠ j := by
    by_contra ho
    apply h
    refine ⟨i,j,?_⟩
    intro x y hxy
    by_cases hxi : x = i
    · exact Or.inl hxi
    · exact Or.inr (by_contra fun hy => ho ⟨x,y,hxy,hxi,hy⟩)
  have sub (i j a b d e : Edge) (h₁ : ∀ k, k ≠ i → k = a ∨ k = b)
      (h₂ : ∀ k, k ≠ j → k = d ∨ k = e) : R a d ∨ R a e ∨ R b d ∨ R b e := by
    obtain ⟨x,y,hxy,hx,hy⟩ := outside i j
    rcases h₁ x hx with rfl | rfl <;> rcases h₂ y hy with rfl | rfl <;> tauto
  have h0 : ∀ k : Edge, k ≠ 0 → k = 1 ∨ k = 2 := by decide
  have h1 : ∀ k : Edge, k ≠ 1 → k = 0 ∨ k = 2 := by decide
  have h2 : ∀ k : Edge, k ≠ 2 → k = 0 ∨ k = 1 := by decide
  unfold Matching at hm
  have a := r 0
  have b := r 1
  have d := r 2
  have e := c 0
  have f := c 1
  have g := c 2
  have s00 := sub 0 0 _ _ _ _ h0 h0
  have s01 := sub 0 1 _ _ _ _ h0 h1
  have s02 := sub 0 2 _ _ _ _ h0 h2
  have s10 := sub 1 0 _ _ _ _ h1 h0
  have s11 := sub 1 1 _ _ _ _ h1 h1
  have s12 := sub 1 2 _ _ _ _ h1 h2
  have s20 := sub 2 0 _ _ _ _ h2 h0
  have s21 := sub 2 1 _ _ _ _ h2 h1
  have s22 := sub 2 2 _ _ _ _ h2 h2
  grind (splits := 32) only

variable {I : Type}

def paired (A B : I → Edge → Prop) (i j : Edge) : Prop :=
  ∃ k, A k i ∧ B k j

theorem visible (A B : I → Edge → Prop)
    (a : ∀ i, ∃ k, A k i) (b : ∀ i, ∃ k, B k i)
    (ha : ∀ k, ∃ i, A k i) (hb : ∀ k, ∃ i, B k i) :
    Matching (paired A B) ∨
      ∃ i j, (∀ k x, A k x → x ≠ i → ∀ y, B k y ↔ y = j) ∧
        (∀ k y, B k y → y ≠ j → ∀ x, A k x ↔ x = i) := by
  have row (i) : ∃ j, paired A B i j := by
    obtain ⟨k, h⟩ := a i
    obtain ⟨j, h'⟩ := hb k
    exact ⟨j,k,h,h'⟩
  have col (j) : ∃ i, paired A B i j := by
    obtain ⟨k, h⟩ := b j
    obtain ⟨i, h'⟩ := ha k
    exact ⟨i,k,h',h⟩
  rcases dichotomy _ row col with h | ⟨i,j,h⟩
  · exact .inl h
  right
  refine ⟨i,j,?_,?_⟩
  · intro k x hx hn y
    have one (z) (hz : B k z) := (h x z ⟨k,hx,hz⟩).resolve_left hn
    obtain ⟨z, hz⟩ := hb k
    exact ⟨one y, fun eq => (eq.trans (one z hz).symm).symm ▸ hz⟩
  · intro k y hy hn x
    have one (z) (hz : A k z) := (h z y ⟨k,hz,hy⟩).resolve_right hn
    obtain ⟨z, hz⟩ := ha k
    exact ⟨one x, fun eq => (eq.trans (one z hz).symm).symm ▸ hz⟩


end ThreeAnchors

/- AnchorSelect -/
namespace CT

variable {h : ℕ}

def wrap (hh : 0 < h) (x : ℕ) : Fin h := ⟨x % h, Nat.mod_lt x hh⟩

def SlotOrder (A : Fin h → Fin 3 → Prop) : Prop :=
  ∃ s : ℕ → ℕ, (∀ k : Fin h, ∀ i, A k i ↔ slotSees (s k.val % 6) i) ∧
    (∀ i j, i ≤ j → j ≤ h → s i ≤ s j) ∧ s h = s 0 + 6 ∧ s 0 < 6

def TriAnchors (A B : Fin h → Fin 3 → Prop) : Prop :=
  ∃ x y z : Fin h, x ≤ y ∧ y ≤ z ∧ ∃ i j : Fin 3,
    A x i ∧ A y (i+1) ∧ A z (i+2) ∧ B x j ∧ B y (j+1) ∧ B z (j+2)

def TreeAnchors (A B : Fin h → Fin 3 → Prop) : Prop :=
  ∃ (hh : 0 < h) (x y z t : ℕ), x < h ∧ x ≤ y ∧ y < z ∧ z ≤ t ∧ t < x+h ∧
    ∃ i j : Fin 3, A (wrap hh x) (i+2) ∧ ¬ B (wrap hh x) j ∧
      A (wrap hh y) i ∧ ¬ B (wrap hh y) (j+2) ∧
      ¬ A (wrap hh z) i ∧ B (wrap hh z) (j+2) ∧
      ¬ A (wrap hh t) (i+2) ∧ B (wrap hh t) j

namespace Anchor

def Cyc {α : Type} [LE α] (a b c : α) : Prop :=
  (a ≤ b ∧ b ≤ c) ∨ (b ≤ c ∧ c ≤ a) ∨ (c ≤ a ∧ a ≤ b)

def Rot (P Q R : Fin 3 → Prop) : Prop :=
  (P 0 ∧ Q 1 ∧ R 2) ∨ (P 1 ∧ Q 2 ∧ R 0) ∨ (P 2 ∧ Q 0 ∧ R 1)

def Fits (P Q R : Fin 3 → Prop) : Prop :=
  ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ P i ∧ Q j ∧ R k

private theorem triples (P Q R : Fin 3 → Prop) (hfit : Fits P Q R) :
    Rot P Q R ∨ Rot P R Q := by
  have six : ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i →
      (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) ∨
      (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by
    have d : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    intro i j k
    rcases d i with rfl | rfl | rfl <;> rcases d j with rfl | rfl | rfl <;>
      rcases d k with rfl | rfl | rfl <;> decide
  obtain ⟨i,j,k,hi,hj,hk,x,y,z⟩ := hfit
  rcases six i j k hi hj hk with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact .inl (.inl ⟨x,y,z⟩)
  · exact .inl (.inr (.inl ⟨x,y,z⟩))
  · exact .inl (.inr (.inr ⟨x,y,z⟩))
  · exact .inr (.inl ⟨x,z,y⟩)
  · exact .inr (.inr (.inl ⟨x,z,y⟩))
  · exact .inr (.inr (.inr ⟨x,z,y⟩))

private theorem Cyc.next {α : Type} [LE α] {x y z : α} (ord : Cyc x y z) : Cyc y z x := by
  rcases ord with a | a | a
  · exact .inr (.inr a)
  · exact .inl a
  · exact .inr (.inl a)

-- A reverse labelling of cyclic slots is possible only at a shared slot.
private theorem collision {a b c : Fin 6} (ord : Cyc a b c)
    (ha : slotSees a.val 0) (hc : slotSees c.val 1) (hb : slotSees b.val 2) :
    a = b ∨ b = c ∨ c = a := by
  change a.val = 0 ∨ a.val = 1 ∨ a.val = 5 at ha
  change c.val = 2 ∨ c.val = 3 ∨ c.val = 1 at hc
  change b.val = 4 ∨ b.val = 5 ∨ b.val = 3 at hb
  unfold Cyc at ord
  omega

private theorem table : ∀ a b c : Fin 6, Cyc a b c →
    Rot (slotSees a.val) (slotSees c.val) (slotSees b.val) →
    Rot (slotSees a.val) (slotSees b.val) (slotSees c.val) := by
  intro a b c ord rev
  have eq : a = b ∨ b = c ∨ c = a := by
    rcases rev with ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩
    · exact collision ord x y z
    · rcases collision ord.next z x y with e | e | e
      · exact .inr (.inl e)
      · exact .inr (.inr e)
      · exact .inl e
    · rcases collision ord.next.next y z x with e | e | e
      · exact .inr (.inr e)
      · exact .inl e
      · exact .inr (.inl e)
  rcases eq with rfl | rfl | rfl
  · rcases rev with ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩
    · exact .inr (.inr ⟨z,x,y⟩)
    · exact .inl ⟨z,x,y⟩
    · exact .inr (.inl ⟨z,x,y⟩)
  · exact rev
  · rcases rev with ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩
    · exact .inr (.inl ⟨y,z,x⟩)
    · exact .inr (.inr ⟨y,z,x⟩)
    · exact .inl ⟨y,z,x⟩

private theorem sorted_mod {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hca : c ≤ a+6) :
    Cyc (a % 6) (b % 6) (c % 6) := by
  unfold Cyc
  omega

variable {A B : Fin h → Fin 3 → Prop} {x y z : Fin h}

private theorem slots_cyc (s : ℕ → ℕ)
    (mono : ∀ i j, i ≤ j → j ≤ h → s i ≤ s j) (he : s h = s 0 + 6)
    (ord : Cyc x y z) : Cyc (s x.val % 6) (s y.val % 6) (s z.val % 6) := by
  have H (a b c : Fin h) (ha : a ≤ b) (hb : b ≤ c) :
      Cyc (s a.val % 6) (s b.val % 6) (s c.val % 6) := by
    apply sorted_mod (mono _ _ ha b.isLt.le) (mono _ _ hb c.isLt.le)
    have lo := mono 0 a.val (by omega) a.isLt.le
    have hi := mono c.val h c.isLt.le le_rfl
    omega
  rcases ord with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact H _ _ _ a b
  · rcases H _ _ _ a b with c | c | c
    · exact .inr (.inl c)
    · exact .inr (.inr c)
    · exact .inl c
  · rcases H _ _ _ a b with c | c | c
    · exact .inr (.inr c)
    · exact .inl c
    · exact .inr (.inl c)

theorem reorder (oa : SlotOrder A) (ord : Cyc x y z) (f : Fits (A x) (A y) (A z)) :
    ∃ i, A x i ∧ A y (i+1) ∧ A z (i+2) := by
  have R : Rot (A x) (A y) (A z) := by
    rcases triples _ _ _ f with a | a
    · exact a
    obtain ⟨s,hs,hm,he,_⟩ := oa
    let d (i : Fin h) : Fin 6 := ⟨s i.val % 6,Nat.mod_lt _ (by decide)⟩
    have H := table (d x) (d y) (d z)
      (show Cyc (s x.val % 6) (s y.val % 6) (s z.val % 6) from slots_cyc s hm he ord)
    simp only [Rot,d,← hs] at H
    exact H a
  rcases R with a | a | a
  · exact ⟨0,a⟩
  · exact ⟨1,a⟩
  · exact ⟨2,a⟩

private theorem Fits.swap {P Q R : Fin 3 → Prop} (f : Fits P Q R) : Fits Q P R := by
  obtain ⟨i,j,k,a,b,c,p,q,r⟩ := f
  exact ⟨j,i,k,a.symm,c.symm,b.symm,q,p,r⟩

private theorem Fits.next {P Q R : Fin 3 → Prop} (f : Fits P Q R) : Fits Q R P := by
  obtain ⟨i,j,k,a,b,c,p,q,r⟩ := f
  exact ⟨j,k,i,b,c,a,q,r,p⟩

private theorem tri (oa : SlotOrder A) (ob : SlotOrder B)
    (fa : Fits (A x) (A y) (A z)) (fb : Fits (B x) (B y) (B z)) : TriAnchors A B := by
  have H (u v w : Fin h) (hu : u ≤ v) (hv : v ≤ w)
      (fx : Fits (A u) (A v) (A w)) (fy : Fits (B u) (B v) (B w)) : TriAnchors A B := by
    obtain ⟨i,a,b,c⟩ := reorder oa (Or.inl ⟨hu,hv⟩) fx
    obtain ⟨j,d,e,f⟩ := reorder ob (Or.inl ⟨hu,hv⟩) fy
    exact ⟨u,v,w,hu,hv,i,j,a,b,c,d,e,f⟩
  rcases le_total x y with h1 | h1
  · rcases le_total y z with h2 | h2
    · exact H _ _ _ h1 h2 fa fb
    rcases le_total x z with h3 | h3
    · exact H _ _ _ h3 h2 fa.swap.next fb.swap.next
    · exact H _ _ _ h3 h1 fa.next.next fb.next.next
  · rcases le_total x z with h2 | h2
    · exact H _ _ _ h1 h2 fa.swap fb.swap
    rcases le_total y z with h3 | h3
    · exact H _ _ _ h3 h2 fa.next fb.next
    · exact H _ _ _ h3 h1 fa.next.swap fb.next.swap

private theorem matching (oa : SlotOrder A) (ob : SlotOrder B)
    (hm : ThreeAnchors.Matching (ThreeAnchors.paired A B)) : TriAnchors A B := by
  have build (i j k : Fin 3) (a : i ≠ j) (b : j ≠ k) (c : k ≠ i)
      (a0 : ThreeAnchors.paired A B 0 i) (a1 : ThreeAnchors.paired A B 1 j)
      (a2 : ThreeAnchors.paired A B 2 k) : TriAnchors A B := by
    obtain ⟨x,hx,ix⟩ := a0
    obtain ⟨y,hy,jy⟩ := a1
    obtain ⟨z,hz,kz⟩ := a2
    exact tri (x := x) (y := y) (z := z) oa ob
      ⟨0,1,2,by decide,by decide,by decide,hx,hy,hz⟩ ⟨i,j,k,a,b,c,ix,jy,kz⟩
  rcases hm with ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩
  · exact build 0 1 2 (by decide) (by decide) (by decide) p q r
  · exact build 1 2 0 (by decide) (by decide) (by decide) p q r
  · exact build 2 0 1 (by decide) (by decide) (by decide) p q r
  · exact build 0 2 1 (by decide) (by decide) (by decide) p q r
  · exact build 1 0 2 (by decide) (by decide) (by decide) p q r
  · exact build 2 1 0 (by decide) (by decide) (by decide) p q r

private theorem liftOne (hh : 0 < h) (X P : Fin h) :
    ∃ n : ℕ, X.val ≤ n ∧ n < X.val+h ∧ wrap hh n = P := by
  by_cases hx : X.val ≤ P.val
  · exact ⟨P.val,hx,by omega,Fin.ext (Nat.mod_eq_of_lt P.isLt)⟩
  refine ⟨P.val+h,by omega,by omega,Fin.ext ?_⟩
  exact (Nat.add_mod_right _ _).trans (Nat.mod_eq_of_lt P.isLt)

private theorem liftCyc (hh : 0 < h) {X : Fin h} {m n : ℕ}
    (hm : X.val ≤ m) (hmn : m ≤ n) (hn : n < X.val+h) :
    Cyc X (wrap hh m) (wrap hh n) := by
  have alt (p : ℕ) (hp : p < X.val+h) :
      (p < h ∧ p % h = p) ∨ (h ≤ p ∧ p % h = p - h) := by
    rcases lt_or_ge p h with a | a
    · exact .inl ⟨a,Nat.mod_eq_of_lt a⟩
    exact .inr ⟨a,(Nat.mod_eq_sub_mod a).trans (Nat.mod_eq_of_lt (by omega))⟩
  have am := alt m (hmn.trans_lt hn)
  have an := alt n hn
  simp only [Cyc,Fin.le_def,wrap]
  omega

private theorem forcePair (oa : SlotOrder A) (ord : Cyc x y z)
    (f : Fits (A x) (A y) (A z)) {i : Fin 3} (one : ∀ k, A x k ↔ k = i+1) :
    A y (i+2) ∧ A z i := by
  obtain ⟨k,hk,hy,hz⟩ := reorder oa ord f
  rw [(one k).mp hk,(show ∀ j : Fin 3, j+1+1 = j+2 by decide) i] at hy
  rw [(one k).mp hk,(show ∀ j : Fin 3, j+1+2 = j by decide) i] at hz
  exact ⟨hy,hz⟩

private theorem cross (oa : SlotOrder A) (ob : SlotOrder B)
    (a : ∀ i, ∃ k, A k i) (b : ∀ i, ∃ k, B k i) (i j : Fin 3)
    (sa : ∀ k u, A k u → u ≠ i+1 → ∀ v, B k v ↔ v = j+1)
    (sb : ∀ k v, B k v → v ≠ j+1 → ∀ u, A k u ↔ u = i+1) :
    TreeAnchors A B := by
  have n01 : ∀ k : Fin 3, k ≠ k+1 := by decide
  have n21 : ∀ k : Fin 3, k+2 ≠ k+1 := by decide
  have n02 : ∀ k : Fin 3, k ≠ k+2 := by decide
  obtain ⟨X,hX⟩ := a (i+2)
  obtain ⟨Y,hY⟩ := a i
  obtain ⟨Z,hZ⟩ := b (j+2)
  obtain ⟨T,hT⟩ := b j
  have hh : 0 < h := Nat.zero_lt_of_lt X.isLt
  have hx : wrap hh X.val = X := Fin.ext (Nat.mod_eq_of_lt X.isLt)
  obtain ⟨y,xy,yh,ey⟩ := liftOne hh X Y
  obtain ⟨z,xz,zh,ez⟩ := liftOne hh X Z
  obtain ⟨t,xt,th,et⟩ := liftOne hh X T
  rw [← ey] at hY
  rw [← ez] at hZ
  rw [← et] at hT
  have one := sa _ _ hX (n21 i)
  have xz' : X.val < z := lt_of_le_of_ne xz (by
    intro e
    rw [← e,hx] at hZ
    exact n21 j ((one _).mp hZ))
  have xt' : X.val < t := lt_of_le_of_ne xt (by
    intro e
    rw [← e,hx] at hT
    exact n01 j ((one _).mp hT))
  have sorted (p q : ℕ) (xp : X.val < p) (pq : p ≤ q) (qh : q < X.val+h)
      (f : Fits (B X) (B (wrap hh p)) (B (wrap hh q))) : TreeAnchors A B := by
    obtain ⟨hp,hq⟩ := forcePair ob (liftCyc hh xp.le pq qh) f one
    have leftOne := sb _ _ hp (n21 j)
    have finish (r : ℕ) (xr : X.val ≤ r) (rp : r < p) (hr : A (wrap hh r) i) :
        TreeAnchors A B := by
      refine ⟨hh,X.val,r,p,q,X.isLt,xr,rp,pq,qh,i,j,?_,?_,hr,?_,?_,hp,?_,hq⟩
      · rwa [hx]
      · rw [hx,one]
        exact n01 j
      · rw [sa _ _ hr (n01 i)]
        exact n21 j
      · rw [leftOne]
        exact n01 i
      · rw [sb _ _ hq (n01 j)]
        exact n21 i
    rcases lt_or_ge y p with yp | py
    · exact finish _ xy yp hY
    -- If Y occurs too late, cyclic order forces X to carry both labels.
    have fA : Fits (A (wrap hh p)) (A (wrap hh y)) (A X) :=
      ⟨i+1,i,i+2,(n01 i).symm,n02 i,n21 i,(leftOne _).mpr rfl,hY,hX⟩
    have hx' := (forcePair oa (liftCyc hh xp.le py yh).next fA leftOne).2
    exact finish _ le_rfl xp (by rwa [hx])
  have fB : Fits (B X) (B (wrap hh z)) (B (wrap hh t)) :=
    ⟨j+1,j+2,j,(n21 j).symm,(n02 j).symm,n01 j,(one _).mpr rfl,hZ,hT⟩
  rcases le_total z t with zt | tz
  · exact sorted _ _ xz' zt th fB
  · exact sorted _ _ xt' tz zh fB.swap.next

end Anchor

theorem anchorSelect (A B : Fin h → Fin 3 → Prop)
    (a : ∀ i, ∃ k, A k i) (b : ∀ i, ∃ k, B k i)
    (ha : ∀ k, ∃ i, A k i) (hb : ∀ k, ∃ i, B k i)
    (oa : SlotOrder A) (ob : SlotOrder B) : TriAnchors A B ∨ TreeAnchors A B := by
  rcases ThreeAnchors.visible A B a b ha hb with hm | ⟨i,j,sa,sb⟩
  · exact .inl (Anchor.matching oa ob hm)
  have shift : ∀ k : Fin 3, k+2+1 = k := by decide
  right
  apply Anchor.cross oa ob a b (i+2) (j+2)
  · rwa [shift,shift]
  · rwa [shift,shift]


end CT
