import UpChebAdmissible
namespace Erdos137.PrimeSplit
open Erdos137.Relative Erdos364 Erdos364.Stability Erdos364.Quadratic
open NumberField Finset Real Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal Erdos364.Relative Erdos137.Up
open NeutralSubstitution (Row Box logBand logBand_lo logBand_hi)
open scoped Classical Topology
noncomputable section
variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [IsGalois F K] {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  (h : StableBase F a q i)
  [Field E] [NumberField E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
  [IsGalois F E] [IsGalois ℚ E] {r : 𝓞 F} (hr : r^2=3)
  (S : Finset (FinPlace E)) (hs : baseSupport E a ⊆ S) (φ : Gal(E/ℚ))
  {t : ℝ} (m : Mesh t) (A : ↥m.s → ℕ) (hd : Distribution E)

local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "W" => flagMass S fl
local notation "y" => poleMark (F:=F) φ q
local notation "τ" => target (F:=F) φ
local notation "Δ" => halfRate m A E Gal(E/F)

include h hs hd in
theorem short {η : ℝ} (hη : 0 < η) :
    ∀ᶠ g : ℝ in 𝓝 0, ∀ hg : 0 < g, ∃ N : ℕ, ∀ᶠ z in atTop,
      ∃ j : Fin N, spansAt (allowed φ m A y S fl (Δ-η))
        (logBand hg (z+j.val*g+g)) := by
  obtain ⟨R,hR,hb⟩ := bases_uniform h hr S hs φ (allowed φ m A y S fl (Δ-η))
  let ε := min R (η/2)
  have he : 0 < ε := lt_min hR (half_pos hη)
  have hlt : ε < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  have ht : Tendsto (fun g : ℝ => exp (g+g)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun g : ℝ => exp (g+g)) := by fun_prop
    simpa using hc.tendsto 0
  have ht' : Tendsto (fun g : ℝ => exp (g+g)-1) (𝓝 0) (𝓝 0) := by
    simpa using ht.sub_const 1
  have hm : ∀ᶠ g : ℝ in 𝓝 0, (exp (g+g)-1)*W ≤ ε :=
    (ht'.mul_const W).eventually (ge_mem_nhds (by simpa using he))
  have hc : ∀ᶠ g : ℝ in 𝓝 0, (Δ-η)*(exp (g+g)-1) ≤ η-ε :=
    (ht'.const_mul (Δ-η)).eventually (ge_mem_nhds (by simpa using sub_pos.mpr hlt))
  filter_upwards [hm,hc,ht.eventually (balanced_limit m τ A hd (target_inj φ) he)]
    with g hmg hcg hbg
  intro hg
  apply @hb ε Δ g he (min_le_left _ _) hmg hg (allowed_mono φ m A y S fl _)
  have hρ := one_le_exp_iff.mpr (add_pos hg hg).le
  filter_upwards [tendsto_exp_atTop.eventually (hbg hρ),
    tendsto_exp_atTop.eventually (integral_away φ m y S (exp_pos (g+g)))] with z hz hgood
  let ρ := exp (g+g)
  let s := exp z
  refine ⟨chosen m τ ρ s, poleOrder m τ (fun _ => A) ρ s, indexOf m τ ρ s,
    hgood.1,hgood.2,hz,?_⟩
  exact fun x _ => use_box φ m A y S fl (logBand_lo _ z)
    ((logBand_hi _ z).trans (mul_comm _ _)) hρ hgood.2 hlt.le hcg x

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.short
