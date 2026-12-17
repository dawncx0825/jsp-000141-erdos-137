import UpTapValid
import UpChebSync
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut} {D : Band} {t : ℝ}

open Erdos137.Relative.Joint
variable {X : Type} {A : Env X} {ι : Type} [Fintype ι]

open Erdos137.Relative
open NeutralSubstitution (cooling denominators prime_log_pos)
attribute [local instance] Reading.finite Reading.nonempty
variable [IsGalois ℚ K] [Profiles] [JetAPI K] (P : WindowPrice.System K)
    {f : ℕ → ℝ → ℝ} {R : Reading K} (M : Markers f R)
    (ok : Rows K R.env → Prop)

namespace Family
variable {I' : ι → Type} [∀ i, Fintype (I' i)] [∀ i, DecidableEq (I' i)]
    (Y : ∀ i, Bundle K (I' i) R.env)
    (H : ∀ (_ : FinPlace K) (i : ι), Matrix (I' i) (I' i) (𝓞 K))
    (w : ∀ (_ : FinPlace K) (i : ι), I' i → ℝ)
    (I₀ : Band) (δ : ℝ) (good : FinPlace K → Prop)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)

open Erdos137.PrimeSplit
open NeutralSubstitution (logBand logBand_lo logBand_hi)

theorem offer {η g : ℝ} (hg : 0 < g) (ha : arranged M Y H w)
    (hδ : 0 < δ) (hgood : ∀ᶠ v in cofinite, good v)
    (hdisc : P.C.cost (M.G.test + taps Y d) ≤ R.disc P + η)
    (hc : Covers (Module.finrank ℚ K) (fits Y H w I₀ δ good d) g hg)
    (hd : ∀ i, 0 ≤ d i) :
    Offers P M (fun _ => True) η := by
  obtain ⟨B,hB⟩ := bound Y
  obtain ⟨C,hC,hcov⟩ := hc
  let N := Fintype.card Gal(K/ℚ) * ∑ i, Fintype.card (I' i)
  have hM := Rows.pure_group M.G M.pure
  refine ⟨taps Y 0,I₀,δ,((N:ℝ)+1)*C,(exp g)⁻¹,B,good,accepted Y P,
    ha.1,?_,cheap Y P,hδ,by positivity,hgood,?_⟩
  · rw [ha.1]
    exact (Test.all_add ..).mpr ⟨hM,pure Y⟩
  intro L
  obtain ⟨p,hp,n,hn,hw⟩ := hcov L
  refine ⟨p,hp,fun b => ?_⟩
  obtain ⟨z,hz⟩ := hw (log (max b 1))
  let D' σ j := logBand hg (z σ j)
  choose U hU using fun σ j => ((hz σ).1 j).2
  let V := fun i σ j => U σ j i
  refine ⟨rows Y D' V hd,trivial,
    accept Y D' V hd R.κ_pos P (fun i σ j => (hU σ j).1 i) (fun σ => (hz σ).2),
    hB D' V hd (fun i σ j => (hU σ j).2.1 i),?_,?_,?_,?_,
    warm P M Y H w I₀ δ good hd D' V ha hU,
    extra M Y H w I₀ δ good hd D' V ha hU⟩
  · apply band _ _ _ _ (fun D => D.lo / D.hi = (exp g)⁻¹)
    intro σ j
    unfold D'
    rw [logBand_lo, logBand_hi]
    field_simp
  · apply band _ _ _ _ (fun D => b ≤ D.lo)
    intro σ j
    unfold D'
    rw [logBand_lo]
    exact (le_max_left ..).trans ((log_le_iff_le_exp (by positivity : 0 < max b 1)).mp
      ((hz σ).1 j).1)
  · rw [size,Nat.cast_mul,mul_assoc ((N:ℝ)+1)]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) hn (Nat.cast_nonneg _) (by positivity)
  · refine le_trans ?_ hdisc
    rw [map_add,hM.discount]
    refine P.C_transfer.cost_le fun L => ?_
    rw [Test.read_add,Test.read_add]
    exact sup_le_sup le_rfl (discount Y D' V hd R.κ_pos)

end Family
end
end Erdos137.Taps
#print axioms Erdos137.Taps.Family.offer
