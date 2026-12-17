import ScalarFrameCarryLaunch
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}

namespace Shear
open OAI.NumberTheory.Beal.Width Real
variable {p d m k : ℕ} {B L ε ε₀ ρ u C : ℝ}


/-- Same shear and top vectors for every lower modulus H. -/
structure Box (K : Type) [Field K] [NumberField K] (n d p : ℕ) (hd : d ≤ n)
    (C ε : ℝ) where
  U : Fin d → Fin n → 𝓞 K
  s : (Fin d → ModO K p) → Vec K n
  exposes : Exposes hd U s
  lin_bound : ∀ i j (σ : K →+* ℂ), ‖σ (U i j)‖ ≤ p*C
  arch (H : ℕ) [NeZero H] (x : (Fin n → ModO K H) × (Fin d → ModO K p)) (i : Fin n)
      (σ : K →+* ℂ) :
    ‖σ (merge s x i)‖ ≤ C*exp (log H + unitWidth n d p)
  rms (H : ℕ) [NeZero H] [Fintype (ModO K H)] [Fintype (ModO K p)] :
    (𝔼 x : (Fin n → ModO K H) × (Fin d → ModO K p), ms (merge s x)) ≤
      exp (log H + unitWidth n d p + sphereTerm K + ε)^2

theorem basis_bound (K : Type) [Field K] [NumberField K] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ : K →+* ℂ, (∑ i, ‖σ ((RingOfIntegers.basis K) i)‖) ≤ B := by
  obtain ⟨B,hB⟩ := Finite.exists_le (fun σ : K →+* ℂ => ∑ i, ‖σ ((RingOfIntegers.basis K) i)‖)
  exact ⟨max 0 B,le_max_left .., fun σ => (hB σ).trans (le_max_right ..)⟩

theorem budget (hB : 0 ≤ B) (hC : 0 ≤ C) (hu : u ≤ ρ + ε₀) (hρ : 0 ≤ ρ)
    {H : ℕ} (hH : 0 < H) :
    H*(2*(C*exp u)+B) ≤ (B+2*C*exp ε₀)*exp (log H + ρ) := by
  rw [Real.exp_add (log H),Real.exp_log (by exact_mod_cast hH)]
  have h : exp u ≤ exp ε₀ * exp ρ := by rw [← Real.exp_add,add_comm];exact exp_le_exp.mpr hu
  have hb := le_mul_of_one_le_right hB (one_le_exp_iff.mpr hρ)
  have ha := mul_le_mul_of_nonneg_left h hC
  calc
    _ ≤ (H:ℝ)*(2*(C*(exp ε₀ * exp ρ))+B*exp ρ) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ha two_pos.le) hb)
        (by positivity)
    _ = _ := by ring

theorem total_power (K : Type) [Field K] [NumberField K]
    (hu : u ≤ ρ + ε/3) (hL : 1+3*L⁻¹ ≤ exp (ε/3)^2) {H : ℕ} (hH : 0 < H) :
    (H:ℝ)^2*((1+3*L⁻¹)*(exp u * exp (sphereTerm K+ε/3))^2) ≤
      exp (log H + ρ + sphereTerm K + ε)^2 := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hL (_root_.sq_nonneg _)) (_root_.sq_nonneg _)) ?_
  rw [← mul_pow,← mul_pow,← Real.exp_add,← Real.exp_add]
  apply pow_le_pow_left₀ (by positivity)
  rw [← Real.exp_log (by exact_mod_cast hH : (0:ℝ)<H),← Real.exp_add,Real.log_exp]
  exact exp_le_exp.mpr (by linarith)


theorem build_box (hd : d ≤ n) (hp : Nat.Prime p)
    (hB : 0 ≤ B) (hB' : ∀ σ : K →+* ℂ, (∑ i, ‖σ ((RingOfIntegers.basis K) i)‖) ≤ B)
    (hC : 0 ≤ C) (hu : u ≤ unitWidth n d p + ε/3) (hL : 1+3*L⁻¹ ≤ exp (ε/3)^2)
    [fp : Fintype (ModO K p)]
    (U : Fin d → Fin n → ModO K p) (s : (Fin d → ModO K p) → Vec K n)
    (h₁ : Exposes hd (lift U) s)
    (h₂ : ∀ z j (σ : K →+* ℂ), ‖σ (s z j)‖ ≤ 2*(C*exp u))
    (h₃ : (𝔼 z, Width.power B (s z)) ≤ (1+3*L⁻¹)*(exp u * exp (sphereTerm K+ε/3))^2) :
    Nonempty (Box K n d p hd (B+2*C*exp (ε/3)) ε) := by
  have hρ : 0 ≤ unitWidth n d p :=
    mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
  refine ⟨⟨lift U,s,h₁,?_,?_,?_⟩⟩
  · let _ : NeZero p := ⟨hp.ne_zero⟩
    intro i j σ
    exact (rep_bound (U i j) σ).trans (mul_le_mul_of_nonneg_left
      ((hB' σ).trans (le_add_of_nonneg_right (by positivity))) (by positivity))
  · intro H hH x i σ
    exact (merged_norm s hB' x i σ).trans
      ((mul_le_mul_of_nonneg_left (add_le_add_left (h₂ x.2 i σ) _) (by positivity)).trans
      (budget hB hC hu hρ (NeZero.pos _)))
  · intro H hH hf fq
    have hfq := Subsingleton.elim fq fp
    subst fq
    exact (merged_power s hB').trans
      ((mul_le_mul_of_nonneg_left h₃ (_root_.sq_nonneg _)).trans (total_power K hu hL (NeZero.pos H)))

theorem boxes (K : Type) [Field K] [NumberField K] (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∃ C W : ℝ, 0 < C ∧ ∀ (n d p : ℕ) (hd : d ≤ n),
      Nat.Prime p → k < n → W ≤ unitWidth n d p →
      2*(Module.finrank ℚ K:ℝ)*unitWidth n d p ≤ log p →
      (k:ℝ)*log p ≤ ε/3*((n:ℝ)-k) → Nonempty (Box K n d p hd C ε) := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨B,hB,hB'⟩ := basis_bound K
  obtain ⟨L,hL,hL'⟩ := abundance he
  obtain ⟨k,hk,C,hC,h⟩ := sphere K hB (by linarith : 1 ≤ L) he
  let R := exp (sphereTerm K + ε/3)
  have hr : 0 < R := exp_pos _
  obtain ⟨W,hW⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (log (2*C)+ε/3)).and
      (Real.tendsto_exp_atTop.eventually ((eventually_ge_atTop ((1+B)/R)).and h)))
  refine ⟨k,hk,B+2*C*exp (ε/3),W,by positivity,?_⟩
  intro n d p hd hp hkn hw hρ hδ
  obtain ⟨hm,hb,hb',hu,hu',hr'⟩ := adjust hk hkn hd hp.pos he hδ
  obtain ⟨hc,_,_⟩ := hW _ hw
  obtain ⟨_,ha,hs⟩ := hW _ (hw.trans hu)
  have h₀ : 1+B^2 ≤ (exp (unitWidth (n/k*k) d p)*R)^2 := by
    refine le_trans (b:=(1+B)^2) (by nlinarith) ?_
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hr).mp ha) _
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := Fintype.ofFinite (ModO K p)
  obtain ⟨s⟩ := hs _ hm
  obtain ⟨U,x,h₁,h₂,h₃⟩ := s.assemble hb hp hd hb' hB hC.le (exp_pos _) h₀ hL
    (survives_bound hC hc hu' hρ hp) hr'
  exact build_box hd hp hB hB' hC.le hu' hL' U x h₁ h₂ h₃

end Shear

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
