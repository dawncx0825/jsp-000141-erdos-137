import GeomStripFit

/- A concrete late strip, with the actual heights of the original
   mux. All finite allowances are independent of T. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Prelude
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Cascade
open scoped Classical
variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ}
  {P : Mux K A J D N} {i : D} {γ : Fin (N+1) → ℝ} {T u B r₀ : ℝ}

def elevation (P : Mux K A J D N) (i : D) (j : ℕ) :=
  if h : j < N then P.top i ⟨j,h⟩ else 0

def noise (P : Mux K A J D N) (i : D) (T : ℝ) : ℕ → ℝ
  | 0 => top P T i 1 + portion T (P.start i) * elevation P i 0
  | j+1 => top P T i (j+1+1) + elevation P i j

theorem level_eq (P : Mux K A J D N) (i : D) (T : ℝ) (j : Fin (N+1)) :
    noise P i T (j.val+1) = P.level 1 T ⟨i,j,P.core i⟩ := by
  have he : elevation P i j.val = Fin.lastCases (motive := fun _ => ℝ) 0 (P.top i) j := by
    cases j using Fin.lastCases with
    | last => simp [elevation]
    | cast k => simp [elevation,k.isLt]
  rw [noise,he,top]
  simp [Mux.level,Mux.core]

theorem prelude_eq (P : Mux K A J D N) (i : D) (hT : P.start i+1 < T) :
    T^2 - noise P i T 0 = portion T (P.start i) *
      (T^2 - P.level 1 T ⟨i,0,P.core i⟩) := by
  rw [← level_eq]
  simp only [Fin.val_zero,noise,top,Nat.cast_zero,portion]
  have hp : 0 < T-P.start i := by linarith
  field_simp
  ring

structure Bounds (P : Mux K A J D N) (i : D) (γ : Fin (N+1) → ℝ)
    (u B r₀ : ℝ) where
  φ : ℕ → ℝ
  δ : ℕ → ℝ
  positive : 0 < r₀
  budget : 0 < B
  margin : 0 < u
  narrow : u ≤ 1
  base : r₀ ≤ (P.base i).lo
  amount : ∀ j, |γ j| ≤ B/8*r₀
  taps : ∀ j, |P.top i j| ≤ B/16
  costs : ∀ j < N+2, 0 ≤ φ j ∧ φ j ≤ B/16*r₀
  diff : ∀ j < N+2, |δ j| ≤ B/2*r₀

structure Late (P : Mux K A J D N) (i : D) (u B T : ℝ) : Prop where
  late : P.start i + 1 < T
  root_lo : (P.base i).lo ≤ root P T i
  root_hi : root P T i ≤ (P.base i).hi
  clear : ∀ j < N+2, B/8 ≤ top P T i (j+1)
  far : ∀ j < N+2, 3*B ≤ step P T i j*u

theorem late (P : Mux K A J D N) (i : D) (hu : 0 < u) (B : ℝ) :
    ∀ᶠ T in atTop, Late P i u B T := by
  have hp : 0 < P.start i - (N:ℝ) := sub_pos.mpr (P.start_gt i)
  filter_upwards [root_inside P i,eventually_gt_atTop (P.start i + 2),
    eventually_ge_atTop (3*B/u),eventually_ge_atTop ((B/8)/(P.start i-N))]
    with T hr ht hs hh
  have h₀ : 0 < T := by linarith only [ht,start_pos P i]
  refine ⟨by linarith,hr.1,hr.2.le,?_,?_⟩
  · intro j hj
    rw [top]
    have hj' : (j:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast Nat.le_of_lt_succ hj
    exact ((div_le_iff₀ hp).mp hh).trans (by
      rw [mul_comm T]
      exact mul_le_mul_of_nonneg_right (by linarith only [hj']) h₀.le)
  · intro j _
    refine ((div_le_iff₀ hu).mp hs).trans (mul_le_mul_of_nonneg_right ?_ hu.le)
    cases j with
    | zero =>
      rw [step_first]
      nlinarith only [mul_pos (sub_pos.mpr ht) h₀]
    | succ j => rw [step_succ]

namespace Bounds
variable (b : Bounds P i γ u B r₀)

include b in
theorem elevations (j : ℕ) : |elevation P i j| ≤ B/16 := by
  unfold elevation
  split
  · exact b.taps _
  rw [abs_zero]
  linarith only [b.budget]

include b in
theorem heights (h : Late P i u B T) (j : ℕ) :
    |noise P i T j - top P T i (j+1)| ≤ B/16 := by
  cases j with
  | zero =>
    rw [noise,add_sub_cancel_left,abs_mul,abs_of_pos (portion_bounds h.late).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (portion_bounds h.late).2.le).trans
      (b.elevations 0)
  | succ j => rw [noise,add_sub_cancel_left]; exact b.elevations j

include b in
theorem increments (h : Late P i u B T) (j : ℕ) (hj : j < N+2) :
    |inc P T i γ j| ≤ B/4*r₀ := by
  let t := portion T (P.start i)
  have ht : 0 < t ∧ t < 1 := portion_bounds h.late
  have h₁ (k : Fin (N+2)) : |split t γ k| ≤ B/8*r₀ := by
    cases k using Fin.cases with
    | zero =>
      simp only [split,prepend,Fin.cases_zero,abs_mul,abs_of_pos ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans (b.amount 0)
    | succ k => simpa only [split,prepend,Fin.cases_succ] using b.amount k
  have h₂ (k : Fin (N+2)) : |increment (split t γ) k| ≤ B/4*r₀ := by
    cases k using Fin.cases with
    | zero =>
      rw [increment,Fin.cases_zero]
      linarith only [h₁ 0,abs_nonneg (split t γ 0)]
    | succ k =>
      rw [increment,Fin.cases_succ]
      exact (abs_sub _ _).trans (by linarith only [h₁ k.succ,h₁ k.castSucc])
  rw [inc,dite_eq_left hj]
  exact h₂ _

def fit (h : Late P i u B T) : Fit P i γ T u B r₀ where
  h := noise P i T
  φ := b.φ
  δ := b.δ
  positive := b.positive
  budget := b.budget
  margin := b.margin
  narrow := b.narrow
  base := b.base
  late := h.late
  root_lo := h.root_lo
  root_hi := h.root_hi
  clear := h.clear
  far := h.far
  amount := b.increments h
  taps j _ := b.heights h j
  costs := b.costs
  diff := b.diff

end Bounds
end Erdos137.Relative.Multiplex.Prelude
#print axioms Erdos137.Relative.Multiplex.Prelude.late
#print axioms Erdos137.Relative.Multiplex.Prelude.Bounds.fit

namespace Erdos137.Relative.Multiplex.Prelude
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Cascade
open scoped Classical
variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ}
  {P : Mux K A J D N} {i : D} {γ : Fin (N+1) → ℝ} {T u B r₀ : ℝ}

theorem late_head (P : Mux K A J D N) (i : D) (B : ℝ) :
    ∀ᶠ T : ℝ in atTop, T^2+B ≤ 2*step P T i 0 := by
  filter_upwards [eventually_ge_atTop (2*(P.start i + 1)+1),
    eventually_ge_atTop B] with T h h'
  have hp : 0 < T := by linarith only [start_pos P i,h]
  rw [step_first]
  linarith only [mul_le_mul_of_nonneg_right h hp.le,h']

theorem Fit.head (a : Fit P i γ T u B r₀)
    (hh : T^2+B ≤ 2*step P T i 0) (hr : 2*r₀ ≤ (P.base i).lo) :
    a.strip.column.H*r₀ ≤ a.strip.column.d 0 + a.δ 0 := by
  have hp : T^2+B/2 ≤ 2*gap P T i γ 0 := by
    linarith only [hh,(abs_le.mp (a.close 0 (by omega))).1]
  have hs := mul_le_mul_of_nonneg_right hp a.positive.le
  have ht := mul_le_mul_of_nonneg_left (hr.trans a.root_lo) (a.sep 0 (by omega)).le
  change T^2*r₀ ≤ gap P T i γ 0 * root P T i + a.δ 0
  linarith only [hs,ht,(abs_le.mp (a.diff 0 (by omega))).1]

namespace Bounds
variable [NumberField K] {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} (R : S.Run T L) (hs : S.h = 1)
  (b : Bounds P i (S.γ i) u B r₀) (h : Late P i u B T)

include hs in
theorem paid [L.WindowLaws] [Bose] :
    toll L (P.core i).val (b.fit h).strip.column.base ≤ Bracket.excess R i := by
  have hp := portion_bounds h.late
  apply Bracket.pad_toll R i (P.core i) (b.fit h).strip.column hp.1.le hp.2.le
  · change T^2 = Mux.height S.h T
    rw [hs,Mux.height,one_mul]
  · change T^2 - noise P i T 0 = _ * (T^2 - P.level S.h T ⟨i,0,P.core i⟩)
    rw [hs]
    exact prelude_eq P i h.late
  · intro j
    change noise P i T (j.val+1) = P.level S.h T ⟨i,j,P.core i⟩
    rw [hs,level_eq]
  · intro j
    simp only [Mux.Schedule.curve,Mux.curve,hs]
    exact (b.fit h).edge j

variable [Fintype J] [Fintype D] [Finite X] [Nonempty X]
include hs in
theorem slot [L.WindowLaws] [Profiles] (j : Fin N)
    (hc : 0 ≤ S.δ i + (P.win i).slope v κ) :
    ((L.view (P.win i).cut .id 0 ((b.fit h).strip.G (j.val+1))).read
      (Bracket.raw R (.slot i j (P.core i)))).UB (Bracket.cap R)
        (const L.U (S.slotErr T false i j)) := by
  apply Bracket.strip_slot R i j _ ((b.fit h).band_lo j) ((b.fit h).band_hi j) hc
  · rw [hs]
    exact level_eq P i T j.castSucc
  · simp only [Mux.Schedule.port,hs,one_mul]
    exact (b.fit h).room j

omit [Fintype J] [Fintype D] [Finite X] [Nonempty X] in
include hs in
theorem terminal :
    Bracket.supplied R (P.win i).cut ((b.fit h).strip.G (N+1))
      (.terminal ⟨i,Fin.last N,P.core i⟩) := by
  refine ⟨(P.win i).cut.le,fun r hr => ?_⟩
  rw [hs]
  exact ((b.fit h).strip.tap_bound _ (Nat.lt_succ_self (N+1)) hr).trans_eq
    (level_eq P i T (Fin.last N))

end Bounds
end Erdos137.Relative.Multiplex.Prelude
#print axioms Erdos137.Relative.Multiplex.Prelude.Bounds.paid
#print axioms Erdos137.Relative.Multiplex.Prelude.Bounds.slot
#print axioms Erdos137.Relative.Multiplex.Prelude.Bounds.terminal
