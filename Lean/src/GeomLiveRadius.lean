import GeomLivePacket

/- Arbitrary splitting of the first logarithmic radius. It is only
   the sum of the two parts that enters the scheduler. Their
   corrections have zero net cost in the strip. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Prelude
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Cascade
open scoped Classical
variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ}
  {P : Mux K A J D N} {i : D} {γ : Fin (N+1) → ℝ} {T u B r₀ : ℝ}

def shift (a : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => -a
  | _+2 => 0

theorem balanced (a : ℝ) : Bracket.Group.balanced (shift a) :=
  ⟨add_neg_cancel _,fun _ => rfl⟩

def splitRadius (M t : ℝ) (γ : Fin (N+1) → ℝ) :=
  shift (M - t * γ 0)

def radii (M : ℝ) (γ : Fin (N+1) → ℝ) := increment (prepend M γ)

theorem correction (M t : ℝ) (γ : Fin (N+1) → ℝ) (j : Fin (N+2)) :
    increment (split t γ) j + splitRadius M t γ j.val = radii M γ j := by
  cases j using Fin.cases with
  | zero => simp [split,splitRadius,increment,prepend,shift,radii]
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      simp only [split,splitRadius,increment,prepend,shift,radii,Fin.cases_succ,
        Fin.cases_zero,Fin.val_succ,Fin.val_zero,Fin.castSucc_zero]
      ring
    | succ j =>
      simp only [split,splitRadius,increment,prepend,shift,radii,Fin.cases_succ,
        Fin.val_succ,show j.succ.castSucc = j.castSucc.succ by rfl,add_zero]

theorem total_radius (M : ℝ) (γ : Fin (N+1) → ℝ) (j : Fin (N+1)) :
    (∑ k ∈ Iic j.succ, radii M γ k) = γ j := pre_sum M γ j

theorem shift_bound (M t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hM : |M| ≤ B/8*r₀) (hγ : |γ 0| ≤ B/8*r₀) (j : ℕ) :
    |splitRadius M t γ j| ≤ B/2*r₀ := by
  have he : |t*γ 0| ≤ |γ 0| := by
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_of_le_one_left (abs_nonneg _) ht'
  have hh := abs_sub M (t*γ 0)
  unfold splitRadius
  rcases j with _|(_|j)
  · rw [shift]
    linarith only [hM,hγ,he,hh,abs_nonneg M]
  · rw [shift,abs_neg]
    linarith only [hM,hγ,he,hh,abs_nonneg M]
  rw [shift,abs_zero]
  linarith only [hM,abs_nonneg M]

theorem Fit.actual (a : Fit P i γ T u B r₀) {M : ℝ}
    (he : a.δ = splitRadius M (portion T (P.start i)) γ) (j : Fin (N+2)) :
    Cascade.D a.strip.column j.val = (route P).weight T i j + radii M γ j := by
  change gap P T i γ j.val * freq P T i j.val + a.δ j.val = _
  rw [nominal P T i a.late,gap,add_mul,
    div_mul_cancel₀ _ (a.positive.trans_le (a.lower _)).ne',add_assoc,he,inc,
    dite_eq_left j.isLt,correction]

structure Reserve (P : Mux K A J D N) (i : D) (γ : Fin (N+1) → ℝ)
    (M B r₀ : ℝ) (φ : ℕ → ℝ) : Prop where
  positive : 0 < r₀
  budget : 0 < B
  base : 2*r₀ ≤ (P.base i).lo
  amount : ∀ j, |γ j| ≤ B/8*r₀
  pre : |M| ≤ B/8*r₀
  taps : ∀ j, |P.top i j| ≤ B/16
  costs : ∀ j < N+2, 0 ≤ φ j ∧ φ j ≤ B/16*r₀

variable {M : ℝ} {φ : ℕ → ℝ}

def Reserve.bounds (r : Reserve P i γ M B r₀ φ) (hu : 0 < u) (hu' : u ≤ 1)
    (h : Late P i u B T) : Bounds P i γ u B r₀ where
  φ := φ
  δ := splitRadius M (portion T (P.start i)) γ
  positive := r.positive
  budget := r.budget
  base := by linarith only [r.base,r.positive]
  margin := hu
  narrow := hu'
  amount := r.amount
  taps := r.taps
  costs := r.costs
  diff j _ := shift_bound M _ (portion_bounds h.late).1.le (portion_bounds h.late).2.le
    r.pre (r.amount 0) j

theorem Reserve.exact (r : Reserve P i γ M B r₀ φ) (hu : 0 < u) (hu' : u ≤ 1)
    (h : Late P i u B T) (j : Fin (N+2)) :
    Cascade.D ((r.bounds hu hu' h).fit h).strip.column j.val =
      (route P).weight T i j + radii M γ j :=
  ((r.bounds hu hu' h).fit h).actual rfl j

end Erdos137.Relative.Multiplex.Prelude
#print axioms Erdos137.Relative.Multiplex.Prelude.Reserve.exact
#print axioms Erdos137.Relative.Multiplex.Prelude.total_radius
