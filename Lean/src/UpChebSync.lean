import UpChebSymmetric
import NeutralPeriods
import OAI.NumberTheory.Beal.PrimeEstimate.Main
namespace Erdos137.PrimeSplit
open NumberField Finset Real Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal Erdos364.Relative Erdos137.Up
open NeutralSubstitution (logBand)
open scoped Classical Topology
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {t : ℝ} (m : Mesh t) {J : Type} [Fintype J]
    (V : J → Gal(E/ℚ) → ↥m.s → ℕ) (S : Finset (FinPlace E))

def Covers (e : ℕ) (ok : Gal(E/ℚ) → Band → Prop) (g : ℝ) (hg : 0 < g) : Prop :=
  ∃ C > (0:ℝ), ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ log p.val ∧
    ∃ n : ℕ, (n:ℝ) ≤ C * log p.val ∧
      ∀ L : ℝ, ∃ z : Gal(E/ℚ) → Fin n → ℝ,
        ∀ σ, (∀ i, L ≤ z σ i ∧ ok σ (logBand hg (z σ i))) ∧
          Neutral.OrbitCover e p (fun i => logBand hg (z σ i))

theorem cover_from_gaps (ok : Gal(E/ℚ) → Band → Prop) (g : ℝ) (hg : 0 < g)
    (h : ∀ σ, ∃ N : ℕ, ∀ᶠ z : ℝ in atTop, ∃ j : Fin N, ok σ (logBand hg (z+j.val*g+g)))
    {e : ℕ} (he : 0 < e) : Covers e ok g hg := by
  choose N hN using h
  apply Neutral.simultaneous PrimeEstimate.result N (fun σ j => j.val*g+g)
    (g:=fun _ => g) (fun _ => hg) (fun σ z => ok σ (logBand hg z)) _ he
  intro σ
  filter_upwards [hN σ] with z hz
  obtain ⟨j,hj⟩ := hz
  exact ⟨j,by simpa only [add_assoc] using hj⟩

def auxiliary (η : ℝ) (φ : Gal(E/ℚ)) (D : Band) :=
  ∀ j, ∃ z, z ≠ 0 ∧ permitted m (target (F:=ℚ) φ) (V j) S (allRate m (V j) E-η) D z

theorem all_aux (hd : Distribution E) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ g : ℝ in 𝓝 0, ∀ hg : 0 < g, ∀ σ : Gal(E/ℚ), ∀ᶠ z : ℝ in atTop,
      auxiliary m V S η σ (logBand hg z) := by
  have h := eventually_all.mpr fun (σ : Gal(E/ℚ)) => eventually_all.mpr fun j =>
    scalar_bands m (target (F:=ℚ) σ) (V j) S hd (target_inj σ) hη
  filter_upwards [h] with g h'
  intro hg σ
  exact eventually_all.mpr fun j => h' σ j hg

theorem shared_cover {P Q : Gal(E/ℚ) → Band → Prop}
    (g : ℝ) (hg : 0 < g)
    (h : ∀ σ, ∃ N : ℕ, ∀ᶠ z : ℝ in atTop, ∃ j : Fin N, P σ (logBand hg (z+j.val*g+g)))
    (hq : ∀ σ, ∀ᶠ z : ℝ in atTop, Q σ (logBand hg z))
    {e : ℕ} (he : 0 < e) : Covers e (fun σ D => P σ D ∧ Q σ D) g hg := by
  apply cover_from_gaps _ g hg _ he
  intro σ
  obtain ⟨N,hN⟩ := h σ
  obtain ⟨z₀,hz₀⟩ := eventually_atTop.1 (hq σ)
  refine ⟨N,?_⟩
  filter_upwards [hN,eventually_ge_atTop z₀] with z hp hz
  obtain ⟨j,hj⟩ := hp
  exact ⟨j,hj,hz₀ _ (by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.val) hg.le])⟩

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.all_aux
#print axioms Erdos137.PrimeSplit.shared_cover
