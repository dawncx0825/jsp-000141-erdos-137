import UpChebOffer
import UpTapContinuity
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
open scoped Topology

theorem supplies (Δ : ι → ℝ) (hΔ : ∀ i, 0 ≤ Δ i)
    (ha : arranged M Y H w) (hr : R.discounted = M.G.test + taps Y Δ)
    (hδ : 0 < δ) (hgood : ∀ᶠ v in cofinite, good v)
    (hcov : ∀ᶠ ε : ℝ in 𝓝 0, 0 < ε → ∃ g : ℝ, ∃ hg : 0 < g,
      Covers (Module.finrank ℚ K) (fits Y H w I₀ δ good (less Δ ε)) g hg)
    (ht : ∀ V, Target P f M.G V R.κ_pos) :
    R.Supplies P := by
  refine Joint.supplies P M (ok:=fun _ => True) (prepared P M _ ?_) (fun V _ => ht V)
  intro η hη
  have h := (approach P M Y Δ hr hη).and ((small Δ hΔ).and hcov)
  obtain ⟨ε,⟨hdisc,hd,hc⟩,he⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0))).exists
  obtain ⟨g,hg,hg'⟩ := hc he
  exact offer P M Y H w I₀ δ good hg ha hδ hgood hdisc hg' hd

theorem cover_mono {e : ℕ} {P Q : Gal(K/ℚ) → Band → Prop} {g : ℝ} {hg : 0 < g}
    (h : Covers e P g hg) (h' : ∀ σ D, P σ D → Q σ D) :
    Covers e Q g hg := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun R => ?_⟩
  obtain ⟨p,hp,n,hn,h⟩ := h R
  refine ⟨p,hp,n,hn,fun L => ?_⟩
  obtain ⟨z,hz⟩ := h L
  exact ⟨z,fun σ => ⟨fun i => ⟨((hz σ).1 i).1, h' σ _ ((hz σ).1 i).2⟩,(hz σ).2⟩⟩

end Family
end
end Erdos137.Taps
#print axioms Erdos137.Taps.Family.supplies
#print axioms Erdos137.Taps.Family.cover_mono
