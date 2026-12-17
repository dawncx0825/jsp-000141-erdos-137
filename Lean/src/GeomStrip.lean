import GeomMovingScore

/- Concrete radial profiles for the power comparison. The available
   profile is raised to the noise depth only inside a physical band,
   away from its upper endpoint. At a terminal slot it may be raised
   up to infinity. -/
noncomputable section
namespace Erdos137.Relative.Cascade
open OAI.NumberTheory.Beal.Profile Set Filter
open scoped Classical Topology

def raised (r₀ f φ r : ℝ) := if r₀ ≤ r then f + φ/r else 0

theorem radial_raised {r₀ f φ : ℝ} (hr : 0 < r₀) (hf : 0 ≤ f) (hp : 0 ≤ φ) :
    Radial 0 (raised r₀ f φ) := by
  refine ⟨Measurable.ite measurableSet_Ici (measurable_const.add
      (measurable_const.div measurable_id)) measurable_const,?_,⟨f+φ/r₀,?_⟩,?_⟩
  · intro r h
    unfold raised
    split
    · exact add_nonneg hf (div_nonneg hp h.le)
    exact le_rfl
  · intro r _
    unfold raised
    split
    · exact add_le_add le_rfl (div_le_div_of_nonneg_left hp hr ‹_›)
    exact add_nonneg hf (div_nonneg hp hr.le)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with r h
    exact ite_eq_right (not_le.mpr h)

structure Strip (n : ℕ) (u B : ℝ) where
  r₀ : ℝ
  t : ℕ → ℝ
  gap : ℕ → ℝ
  h : ℕ → ℝ
  f : ℕ → ℝ
  φ : ℕ → ℝ
  l : ℕ → ℝ
  δ : ℕ → ℝ
  pos : 0 < r₀
  margin : 0 ≤ u
  budget : 0 ≤ B
  lo : ∀ i < n, r₀ ≤ l i
  mono : ∀ i j, i ≤ j → j < n → l i ≤ l j
  close : ∀ i < n, |gap i - (t i - t (i+1))| ≤ B/4
  sep : ∀ i < n, 0 < gap i
  wide : ∀ i < n, 2*B ≤ gap i *u
  small : ∀ i < n, |δ i| ≤ B/2 * r₀
  score : ∀ i < n, 0 ≤ gap i *l i + δ i
  start : f 0 = t 0
  flat : φ 0 = 0
  positive : ∀ i ≤ n, 0 ≤ f i
  nonneg : ∀ i ≤ n, 0 ≤ φ i
  below : ∀ i ≤ n, t i - B/8 ≤ f i
  above : ∀ i ≤ n, f i + φ i/r₀ ≤ t i + B/8
  tap : ∀ i < n, f (i+1) + φ (i+1)/r₀ ≤ h i
  upper : ∀ i < n, h i ≤ t (i+1) + B/8

namespace Strip
variable {n : ℕ} {u B : ℝ} (s : Strip n u B)

def band (i : ℕ) := {r : ℝ | s.l i < r ∧ (i+1 < n → r*(1+u) < s.l (i+1))}
def P (i : ℕ) := raised s.r₀ (s.f i) (s.φ i)
def G (i : ℕ) (r : ℝ) := max (s.P (i+1) r) (rise 0 (s.h i) (s.band i) r)

theorem mem (i : ℕ) (hi : i < n) {r : ℝ} (h : r ∈ s.band i) : s.r₀ < r :=
  (s.lo i hi).trans_lt h.1

theorem radial (i : ℕ) (hi : i ≤ n) : Radial 0 (s.P i) :=
  radial_raised s.pos (s.positive i hi) (s.nonneg i hi)

theorem available (i : ℕ) (hi : i < n) : Radial 0 (s.G i) := by
  apply (s.radial _ hi).sup
  apply radial_rise
  · by_cases he : i+1 < n
    · simp only [band,he,true_implies,ofPred_and]
      exact measurableSet_Ioi.inter (measurableSet_lt
        (measurable_id.mul measurable_const) measurable_const)
    · simp [band,he,show {r | s.l i < r} = Ioi (s.l i) by rfl,measurableSet_Ioi]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds s.pos)] with r h
    exact fun he => (s.mem i hi he).not_ge (le_of_lt h)

theorem low (i : ℕ) (hi : i < n) {r : ℝ} (h : r < s.r₀) : s.G i r = 0 := by
  have he : r ∉ s.band i := fun he => (s.mem _ hi he).not_ge h.le
  rw [G,rise_of_notMem _ _ he,P,raised,ite_eq_right (not_le.mpr h),max_self]

theorem tap_bound (i : ℕ) (hi : i < n) {r : ℝ} (_hr : 0 < r) : s.G i r ≤ s.h i := by
  have hp := (s.nonneg (i+1) hi)
  have ht := s.tap i hi
  have hh := (add_nonneg (s.positive _ hi) (div_nonneg hp s.pos.le)).trans ht
  apply max_le
  · unfold P raised
    split
    · exact (add_le_add le_rfl (div_le_div_of_nonneg_left hp s.pos ‹_›)).trans ht
    exact hh
  · unfold rise
    split
    · exact max_le hh le_rfl
    exact hh

theorem bounds (i : ℕ) (hi : i ≤ n) {r : ℝ} (h : s.r₀ ≤ r) :
    s.t i - B/8 ≤ s.P i r ∧ s.P i r ≤ s.t i + B/8 := by
  rw [P,raised,ite_eq_left h]
  exact ⟨(s.below i hi).trans (le_add_of_nonneg_right
    (div_nonneg (s.nonneg i hi) (s.pos.le.trans h))),
    (add_le_add le_rfl (div_le_div_of_nonneg_left (s.nonneg i hi) s.pos h)).trans (s.above i hi)⟩

theorem supply_bounds (i : ℕ) (hi : i < n) {r : ℝ} (h : s.r₀ ≤ r) :
    s.t (i+1) - B/8 ≤ s.G i r ∧ s.G i r ≤ s.t (i+1) + B/8 :=
  ⟨(s.bounds _ hi h).1.trans (le_max_left ..),
    (s.tap_bound i hi (s.pos.trans_le h)).trans (s.upper i hi)⟩

def column : Column n 0 u B where
  H := s.t 0
  h := s.h
  l := s.l
  gap := s.gap
  δ := s.δ
  r₀ := s.r₀
  P := s.P
  G := s.G
  pos := s.pos
  lo := s.lo
  mono := s.mono
  sep := s.sep
  wide := s.wide
  small := s.small
  score := s.score
  radial := s.radial
  available := s.available
  low _ _ _ _ h := ite_eq_right (not_le.mpr h)
  top r h := by rw [P,raised,ite_eq_left h,s.start,s.flat,zero_div,add_zero]
  cover _ _ _ _ := le_max_left ..
  offset i hi r h := by
    obtain ⟨h₁,h₂⟩ := s.bounds i hi.le h
    obtain ⟨h₃,h₄⟩ := s.supply_bounds i hi h
    obtain ⟨hc,hd⟩ := abs_le.mp (s.close i hi)
    exact abs_le.mpr ⟨by linarith only [h₁,h₄,hd],by linarith only [h₂,h₃,hc]⟩
  slack i hi r h := by
    linarith only [(s.bounds _ hi h).1,s.upper i hi,s.budget]
  extra i hi r hl h hn := by
    have he : r ∈ s.band i := by
      refine ⟨hl,fun hj => ?_⟩
      have hr := h (i+1) hj (Nat.lt_succ_self i)
      have hp := s.pos.trans_le (s.lo _ hj)
      have hs := le_mul_of_one_le_right hp.le (le_add_of_nonneg_right s.margin)
      have hr' : r < s.l (i+1) / (1+u) := lt_of_not_ge fun ht =>
        hn (i+1) hj ⟨ht,hr.trans hs⟩
      exact (lt_div_iff₀ (by linarith only [s.margin] : 0 < 1+u)).mp hr'
    rw [G,rise_of_mem _ _ he]
    exact le_max_of_le_right (le_max_right ..)

end Strip
end Erdos137.Relative.Cascade
#print axioms Erdos137.Relative.Cascade.Strip.column
