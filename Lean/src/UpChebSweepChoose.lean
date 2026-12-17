import UpChebSweepInput
import UpChebPolarSupport
import UpTensorLetterBounds

namespace Erdos137.Calibration.Edge.Half
open NumberField Finset Erdos137.Scalar.Frame Polar Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Erdos137.Scalar.Frame.Cold.Prior.Carry
open scoped Classical
noncomputable section

variable {K σ : Type} [Field K] [NumberField K] [Fintype σ] {n : ℕ}

def noiseCap (v : FinPlace K) (N : ℕ) :=
  max 1 (ModO.repConstant (RingOfIntegers.basis K) * ((v.resPrime.val:ℝ)^(N+1)))

theorem noise_le {v : FinPlace K} {ρ : σ × Fin n → FinPlace K} (N : ℕ)
    (hp : (orbitMod ρ:ℝ) ≤ v.resPrime.val) :
    noise v ρ N ≤ noiseCap v N := by
  unfold noise noiseCap
  rw [Nat.cast_mul,Nat.cast_pow,pow_succ]
  by_cases h : 0 ≤ ModO.repConstant (RingOfIntegers.basis K)
  · exact max_le_max le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hp (by positivity)) h)
  exact max_le (le_max_left ..)
    ((mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (by positivity)).trans
      (zero_le_one.trans (le_max_left ..)))

variable [IsGalois ℚ K] [Profiles]

/-- A single set of split primes works simultaneously at every prefix power.
Their product is smaller than the period prime. -/
theorem select_orbit (T : Finset (FinPlace K)) (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, Split.Wide K n δ (2*y) ∧
      ∀ (σ : Type) [Fintype σ], (Fintype.card σ:ℝ) ≤ y^2 →
      ∀ v : FinPlace K, y^6 < log v.resPrime.val →
        (2*exp (3*(2*y)^3))^(3^(n+n)*Module.finrank ℚ K) < (v.resPrime.val:ℝ) ∧
        ∃ ρ : σ × Fin n → FinPlace K,
          (∀ i, ((ρ i).resPrime.val:ℝ) ∈ Set.Icc (exp ((2*y)^3)) (exp (2*(2*y)^3))) ∧
          (∀ N : ℕ, noise v ρ N ≤ noiseCap v N) ∧
          ∀ L : ℕ, Orbit v ρ (support T ^ L) ∧
            (support T ^ L).Coprime v.resPrime.val ∧ 0 < support T ^ L := by
  have ht : Tendsto (fun z : ℝ => 2*z) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually (Split.wide_eventually (K:=K) (n:=n) hd),
    ht.eventually (PrimeSplit.many_polar_split K (support T)),
    sweep_primes T (n+n),polar_parameters 1 n,
    eventually_ge_atTop (0:ℝ),eventually_ge_atTop (16*(n:ℝ))] with y hy hρ hs hp h₀ hn
  refine ⟨hy,?_⟩
  intro σ _ hσ v hv
  have hi : (Fintype.card (σ × Fin n):ℝ) ≤ y^2*n := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg _)
  obtain ⟨ρ,hinj,hh⟩ := hρ (σ × Fin n) (hi.trans hp.1)
  obtain ⟨hb,hh'⟩ := hs v hv
  have hsize : (orbitMod ρ:ℝ) ≤ (v.resPrime.val:ℝ) := by
    refine (orbit_at_scale (fun i => (ρ i).resPrime.val) h₀ hn hi
      (fun i => (hh i).2.2.2.2.2)).trans ?_
    exact (exp_le_exp.mpr hv.le).trans_eq (exp_log (Nat.cast_pos.mpr v.resPrime.property.pos))
  refine ⟨hb,ρ,fun i => (hh i).2.2.2.2,fun N => noise_le N hsize,fun L => ?_⟩
  obtain ⟨hpos,hcop,ha,hk⟩ := hh' _ ρ
    (fun i => ⟨(hh i).2.2.2.1,(hh i).2.2.2.2.2⟩) L
  exact ⟨⟨hinj,fun i => (hh i).2.1,fun i => (hh i).2.2.1,ha,hk⟩,hcop,hpos⟩

end
end Erdos137.Calibration.Edge.Half
#print axioms Erdos137.Calibration.Edge.Half.select_orbit
