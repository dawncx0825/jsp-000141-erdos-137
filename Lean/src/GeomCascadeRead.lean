import OAI.NumberTheory.Beal.Profile.Laws
import OAI.NumberTheory.Beal.ProbeCalculus.ReadBridge

/- One reading per input in S §A3. A matrix entry can be expanded as
   a finite sum of scaled terms. Thus cancellation among terms at the
   valuation place requires no nonvanishing hypothesis on the entry. -/
noncomputable section
namespace Erdos137.Relative.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus Profile Filter

variable {I : Type} {D : I → ℝ} {ρ : I → ℕ} {R : ℝ}

theorem edge_score (hr : 0 ≤ R) (hi : Function.Injective ρ)
    (hgap : ∀ i k, ρ i < ρ k → D i + R * ((ρ k : ℝ) - ρ i + 1) ≤ D k)
    (i k : I) {s : ℝ} (hd : i = k → D i ≤ s)
    (hoff : i ≠ k → max (D k) (D i) - R ≤ s) :
    D i + R * ((ρ k : ℝ) - ρ i) ≤ s := by
  rcases lt_trichotomy (ρ i) (ρ k) with h | h | h
  · have h₁ := hoff (fun e => h.ne (congrArg ρ e))
    linarith only [h₁, hgap i k h, le_max_left (D k) (D i)]
  · simpa [h] using hd (hi h)
  · have h₁ := hoff (fun e => h.ne (congrArg ρ e.symm))
    have h₂ : (ρ k : ℝ) + 1 ≤ ρ i := by exact_mod_cast h
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hr, le_max_right (D k) (D i)]

theorem one_input (ρ : I → ℕ) (i k : I) (T R : ℝ) {r s d : ℝ}
    (hr : 0 < r) (hs : d + R * ((ρ k : ℝ) - ρ i) ≤ s) :
    T + R * (ρ k : ℝ) / r - s/r ≤ T + R * (ρ i : ℝ) / r - d/r := by
  field_simp
  linarith only [hs]

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [L.WindowLaws] {W : World L.series} {c : Cut}
  {a : ℝ} {g f : ℝ → ℝ}

theorem hear_term (hg : Radial a g) (hf : Radial a f)
    {x : W.Val L.R} (hx : W.Has (L.view c .id a g) x)
    {u : ∀ j, L.R j} {s : ℝ} (hu : L.Val u s)
    (h : ∀ r, 0 < r → f r - s / r ≤ g r) :
    W.Has (L.view c .id a f) (fun j w => u j * x j w) := by
  exact L.has_view_scale (S := .id) hf hu
    (hx.mono (L.view_mono (hf.tilt hu.nonneg) hg fun r hr => max_le (hg.le hr) (h r hr)))

theorem hear_row [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {G : I → ℝ → ℝ} (hg : ∀ i, Radial a (G i)) (hf : Radial a f)
    (x : I → W.Val L.R) (hx : ∀ i, W.Has (L.view c .id a (G i)) (x i))
    (y : W.Val L.R) (hy : W.Has (L.view c .id a f) y)
    (u : ∀ i, J i → ∀ j, L.R j) (s : ∀ i, J i → ℝ)
    (hu : ∀ i t, L.Val (u i t) (s i t))
    (h : ∀ i t r, 0 < r → f r - s i t / r ≤ G i r) :
    W.Has (L.view c .id a f)
      (y + ∑ i, ∑ t, (fun j w => u i t j * x i j w : W.Val L.R)) := by
  refine hy.add (World.has_sum fun i _ => World.has_sum fun t _ => ?_)
  exact hear_term (hg i) hf (hx i) (hu i t) (h i t)

end Erdos137.Relative.Cascade
#print axioms Erdos137.Relative.Cascade.hear_row
