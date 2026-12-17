import UpTapValid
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

open scoped Topology
def less (Δ : ι → ℝ) (ε : ℝ) (i : ι) := if Δ i = 0 then 0 else Δ i - ε

theorem small (Δ : ι → ℝ) (h : ∀ i, 0 ≤ Δ i) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ i, 0 ≤ less Δ ε i := by
  refine eventually_all.mpr fun i => ?_
  by_cases hi : Δ i = 0
  · simp [less,hi]
  filter_upwards [ge_mem_nhds (lt_of_le_of_ne (h i) (Ne.symm hi))] with ε he
  exact by simpa [less,hi] using sub_nonneg.mpr he

theorem approach (Δ : ι → ℝ) (h : R.discounted = M.G.test + taps Y Δ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝 0, P.C.cost (M.G.test + taps Y (less Δ ε)) ≤ R.disc P + η := by
  have hc : Continuous (fun ε => P.C.cost (M.G.test + taps Y (less Δ ε))) := by
    apply P.C_transfer.continuous_cost
    intro x y s _
    refine (Test.Mix.refl M.G.test s).add (Test.Mix.sum fun i _ => Test.Mix.sum fun j _ =>
      .run (le_of_eq ?_))
    unfold less
    split <;> ring
  apply (hc.tendsto 0).eventually_le_const
  have h₀ : less Δ 0 = Δ := by funext i; by_cases hi : Δ i = 0 <;> simp [less,hi]
  simp only [h₀,Reading.disc,h]
  exact lt_add_of_pos_right _ hη

end Family
end
end Erdos137.Taps
#print axioms Erdos137.Taps.Family.small
#print axioms Erdos137.Taps.Family.approach
