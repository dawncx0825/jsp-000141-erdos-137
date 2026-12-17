import UpChebHigh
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
  {t : ℝ} (m : Mesh t) (A : ↥m.s → ℕ) (B : Gal(E/ℚ) → ↥m.s → ℕ) (n : ℕ) (hd : Distribution E)

local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "W" => flagMass S fl
local notation "y" => poleMark (F:=F) φ q
local notation "τ" => target (F:=F) φ
local notation "Δ" => halfRate m A E Gal(E/F)


include h hs hd in
theorem symmetric {η : ℝ} (hη : 0 < η) :
    ∀ᶠ g : ℝ in 𝓝 0, ∀ hg : 0 < g, ∃ N : ℕ, ∀ᶠ z : ℝ in atTop,
      ∃ j : Fin N, highBand φ m A B y S fl n (allRate m B E+n*Δ-η)
        (logBand hg (z+j.val*g+g)) := by
  let ε := η/2/((n:ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ((n:ℝ)+1)*ε ≤ η/2 := by
    unfold ε
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]
  filter_upwards [short h hr S hs φ m A hd he,
    scalar_bands m (target (F:=ℚ) φ) B S hd (target_inj φ) he] with g hx hz
  intro hg
  obtain ⟨N,hN⟩ := hx hg
  obtain ⟨z₀,hz₀⟩ := eventually_atTop.1 (hz hg)
  refine ⟨N,?_⟩
  filter_upwards [hN,eventually_ge_atTop z₀,
    (tendsto_exp_atTop.const_mul_atTop (half_pos hη)).eventually (eventually_ge_atTop (n*log 2))]
    with z hbase hlarge hlog
  obtain ⟨j,hj⟩ := hbase
  have ht : z ≤ z + j.val*g + g := by
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.val) hg.le]
  refine ⟨j,high_of_rows φ m A B y S fl n he' hη _ ?_ hj (hz₀ _ (hlarge.trans ht))⟩
  exact hlog.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht) (half_pos hη).le)

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.symmetric
