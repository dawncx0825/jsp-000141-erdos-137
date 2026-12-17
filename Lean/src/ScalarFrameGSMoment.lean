import ScalarFrameByRow

namespace Erdos137.Scalar.Frame.Polar
open Finset NumberField Matrix Erdos137.Price Cold
open scoped Classical BigOperators
noncomputable section

def chargeWidth (k : ℕ) (G r : ℝ) : ℝ :=
  Real.log (2 * (max r (G * k) / k))

theorem chargeWidth_spec {k : ℕ} (hk : 0 < k) {G : ℝ} (hG : 1 ≤ G) (r : ℝ) :
    0 ≤ chargeWidth k G r ∧ 2 * (max r (G * k) / k) = Real.exp (chargeWidth k G r) := by
  have ht : 1 ≤ max r (G * k) / k := hG.trans
    ((le_div_iff₀ (by positivity)).mpr (le_max_right ..))
  have hr : 1 ≤ 2 * (max r (G * k) / k) := by linarith
  exact ⟨Real.log_nonneg hr,(Real.exp_log (zero_lt_one.trans_le hr)).symm⟩

theorem chargeWidth_eq {k : ℕ} (hk : 0 < k) {G r : ℝ} (hr : 0 < r) (h : G * k ≤ r) :
    chargeWidth k G r = Real.log r - Real.log k + Real.log 2 := by
  rw [chargeWidth,max_eq_left h,Real.log_mul (by norm_num) (by positivity),
    Real.log_div hr.ne' (by positivity),add_comm]

variable {K I J Y Z : Type} [Field K] [NumberField K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
  {n : ℕ} (M : I → Coordinates n J → 𝓞 K) (o : Option J → ℕ)
  (Φ : (I ⊕ Coordinates n J → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))

def prefixLog (S : (K →+* ℂ) → I ⊕ Coordinates n J → ℝ)
    (σ : K →+* ℂ) (l : ℕ) :=
  logNorm (Reverse.front (squareRows (byRow M o) (arrange (pureKey I n o)) σ (S σ)) l)

set_option maxHeartbeats 550000 in
theorem gs_moment {k : ℕ} (hk : 0 < k)
    (y : Z → 𝓞 K) {G : ℝ} (hG : 1 ≤ G) (hy : ∀ (σ : K →+* ℂ) z, ‖σ (y z)‖ ≤ G)
    (μ : (K →+* ℂ) → I ⊕ Coordinates n J → ℂ)
    (S : (K →+* ℂ) → I ⊕ Coordinates n J → ℝ) (hS : ∀ σ j, 0 < S σ j)
    (ho : ∀ σ : K →+* ℂ, OrthogonalInputs (fun j x => σ (signal Φ j x) - μ σ j))
    (hm : ∀ (σ : K →+* ℂ) j, (𝔼 x, ‖σ (signal Φ j x) - μ σ j‖ ^ 2) ≤ S σ j ^ 2) :
    ∃ (ν : FeeIndex I n J → (K →+* ℂ) → ℝ)
      (a : FeeIndex I n J → Y → (K →+* ℂ) → ℂ), (∀ i σ, 0 < ν i σ) ∧
      (∀ σ l, prefixLog M o S σ l = ∑ i : Reverse.Before (Fintype.card (I ⊕ Coordinates n J)) l,
        Real.log (ν i.val σ)) ∧ PriorOnly (serial M o Φ) a ∧
      (∀ i (σ : K →+* ℂ), (𝔼 x : Y × Z,
        ‖adjusted k σ (serial M o Φ i x.1 + k • y x.2) (a i x.1 σ)‖^2)
          ≤ Real.exp (chargeWidth k G (ν i σ)) ^ 2) := by
  choose U ν hl hu hp hd hv using fun σ => scaled_gs (byRow M o) (arrange (pureKey I n o))
    σ (S σ) (hS σ) (byRow_unit M o)
  refine ⟨fun i σ => ν σ i,estimate (serial M o Φ) (byRow M o) U μ,fun i σ => hp σ i,hv,
    estimate_prior (serial M o Φ) (byRow M o) U μ hl hu,?_⟩
  intro i σ
  have h := estimate_moment (serial M o Φ) (byRow M o) U μ (signal Φ)
    (serial_expansion M o Φ) i σ (ho σ) (S σ) (hm σ)
  rw [hd] at h
  refine adjusted_bound hk σ (serial M o Φ i)
    (fun x => estimate (serial M o Φ) (byRow M o) U μ i x σ) y
    (h.trans (pow_le_pow_left₀ (hp σ i).le (le_max_left _ (G*k)) 2)) ?_
    (chargeWidth_spec hk hG (ν σ i)).2.le
  exact fun z => (hy σ z).trans ((le_div_iff₀ (by positivity)).mpr (le_max_right ..))

end
end Erdos137.Scalar.Frame.Polar
