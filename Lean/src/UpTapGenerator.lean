import UpTapLayers
import UpTapPoint
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut} {D : Band} {t : ℝ}

open NeutralSubstitution (denominators cooling tapped_conj)
variable [Profiles] [IsGalois ℚ K] [L.WindowLaws]
  {a δ : ℝ} {I₀ B : Band} (hk : 0 < κ) {σ τ : Gal(K/ℚ)} {j : ℕ}
  {x : W.Val (fun _ => 𝓞 K)}

theorem raise_one (lower : Jets.Lower K) (hI : B ≤ I₀) (hj : j*δ ≤ 2)
    (hu : v.abv (discr K) = 1) (hp : v.resPrime ∈ denominators B D)
    (hδ : 0 < δ) (ht : 0 ≤ t) (ha : a = cooling I₀ δ v.resPrime)
    (hσ : frob v = σ * τ)
    (hx : 0 < j → Feed W c ⟨τ, B.scale κ hk⟩ j (a*(t + 1)) x)
    (hb : W.HasTapMod c (a*t) 0 x) :
    L.RealizesProfile W c ((D.scale κ hk).lid 0 (a*t) (κ * ((j:ℝ)*log v.resPrime.val)))
      (σ • x) := by
  by_cases hz : j = 0
  · simp only [hz,Nat.cast_zero,zero_mul,mul_zero,Band.lid_zero]
    exact ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ hb) _
  have h := layers lower hI hj hk hu hp hδ ht ha (hx (Nat.pos_of_ne_zero hz)) hb
  rwa [← mul_smul,hσ,mul_inv_cancel_right] at h

theorem generator (lower : Jets.Lower K) (hI : B ≤ I₀)
    (hu : v.abv (discr K) = 1) (hp : v.resPrime ∈ denominators B D)
    (hδ : 0 < δ) (ht : 0 ≤ t) (ha : a = cooling I₀ δ v.resPrime)
    (hσ : frob v = σ * τ)
    (y : I → W.Val (fun _ => 𝓞 K)) (H : Matrix I I (𝓞 K)) (P : Matrix I I K)
    (q : I → ℕ) (hj : ∀ i, q i * δ ≤ 2)
    (hb : ∀ i, W.HasTapMod c (a*t) 0 (y i))
    (hx : ∀ i, 0 < q i → Feed W c ⟨τ,B.scale κ hk⟩ (q i) (a*(t+1)) (applied H y i))
    (he : ∀ i k, v.abv (P i k) ≤ exp ((q k:ℝ)*log v.resPrime.val)) (l : I) :
    realizes W c (D.scale κ hk) (a*t) ((P * conjugate σ H) l) (σ • y) := by
  refine combine (σ • applied H y) (P l)
    (fun i => (D.scale κ hk).lid 0 (a*t) (κ*((q i:ℝ)*log v.resPrime.val)))
    (fun i => Band.window_lid ..) ?_ (expand σ H P l) ?_
  · intro i
    exact raise_one hk lower hI (hj i) hu hp hδ ht ha hσ (hx i)
      (World.hasTapMod_pointwise_sum (fun k _ => (hb k).mul_left _))
  intro i hi r hr
  have hr0 := (D.scale κ hk).pos.trans_le hr.1
  rw [Band.lid_of_mem _ _ _ _ hr]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) hr0.le)
  rw [add_mul,div_mul_cancel₀ _ hr0.ne']
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((log_le_iff_le_exp (v.abv.pos hi)).mpr (he l i)) hk.le)

end
end Erdos137.Taps
#print axioms Erdos137.Taps.raise_one
#print axioms Erdos137.Taps.generator
