import ContactRates

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset Module Scalar
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] {v : FinPlace E} {D : LocalPair F E v.resPrime}
  {z : Fin 2 → 𝓞 E} {f : Flag F} (S : Selected v D z f)
  {r : 𝓞 F} (hr : r^2 = 3) (hF : finrank ℚ F = 2)

/-- The volume contribution after removing the trace mean, including
all cross-frequency charges between lifts of the selected branch. -/
def Selected.net (n : ℕ) :=
  foldedRate n (finrank F E) (deltaLocal F E v.resPrime) v.resPrime.val S.u S.b f.w -
    index n * crossIntegral D.Q ((emb v 1).comp (algebraMap F E))/2

def Selected.pivot := finrank F E * S.volume +
  deltaLocal F E v.resPrime * (∫ t : ℝ, Mixed.profile t ^ 2)

def LocalPair.cut (D : LocalPair F E v.resPrime) (τ : E →+* ℂ_[v.resPrime]) :=
  crossIntegral D.Q (τ.comp (algebraMap F E)) +
    deltaLocal F E v.resPrime * (∫ t : ℝ, Mixed.profile t ^ 2)

theorem Selected.net_eq (n : ℕ) :
    S.net n = index n * (S.pivot - D.cut (emb v 1)/2) := by
  have hp : (2:ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.prop.two_le
  rw [Selected.net,foldedRate_eq _ _ _ hp,Selected.pivot,Selected.volume,LocalPair.cut]
  ring

theorem Selected.pivot_lower (h : pivotVolume f.c f.d f.w ≤ S.volume) :
    finrank F E * pivotVolume f.c f.d f.w +
      deltaLocal F E v.resPrime * (∫ t : ℝ, Mixed.profile t ^ 2) ≤ S.pivot :=
  add_le_add_left (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) _

include hr hF in
theorem LocalPair.cut_le (D : LocalPair F E v.resPrime) (τ : E →+* ℂ_[v.resPrime]) :
    D.cut τ ≤ finrank F E * Mixed.contact v.resPrime.val +
      deltaLocal F E v.resPrime * (∫ t : ℝ, Mixed.profile t ^ 2) :=
  add_le_add_left (cross_integral D.A hF _ hr) _

variable [FiniteDimensional F E] [IsGalois ℚ E]

include hr hF in
theorem Selected.turns [LinearOrder (fiber (algebraMap F E) ((emb v 1).comp (algebraMap F E)))]
    (m : ℕ) (χ : ℂ_[v.resPrime]) (x : ℝ) (hx : 0 ≤ x) (hχ : ‖χ‖ = exp (-x)) :
    ∃ (y : ℂ_[v.resPrime])
      (B : ShiftedJet D.P (m,(emb v 1).comp (algebraMap F E)) f.c f.d x)
      (X : ∀ σ, Turn B D.A σ 0) (Y : ∀ σ, Turn B D.A σ 1),
      0 < ‖y‖ ∧ ‖y‖ ≤ 1 ∧ B.L = -log ‖y‖ + x/2 ∧
      B.U = D.P.teich m y * D.P.teich m χ ∧
      (∀ n, firstRate n (finrank F E) (deltaLocal F E v.resPrime) (S.u m) x ≤
          ∑ σ, (X σ).value n ∧
        bothRate n (finrank F E) (deltaLocal F E v.resPrime) (S.u m) (S.b m) x ≤
          (∑ σ, (X σ).value n) + ∑ σ, (Y σ).value n) ∧
      ∀ τ : E →+* ℂ_[v.resPrime], τ.comp (algebraMap F E) = (emb v 1).comp (algebraMap F E) →
      ∀ a b : 𝓞 E, τ b = τ a * emb v 1 (f.slope (fun j => (z j:E))) →
        D.Q.eta (m,τ)^2 ∣ D.Q.teich m y * D.Q.of b - D.Q.of a * D.A.map
          (B.V + D.P.eta (m,(emb v 1).comp (algebraMap F E)) * B.Z) := by
  obtain ⟨y,B,hy,hy',hL,hU,hB,_,hc⟩ := S.row m χ x hx hχ
  let X := fun σ => Classical.choice (turn_exists B D.A σ 0)
  let Y := fun σ => Classical.choice (turn_exists B D.A σ 1)
  exact ⟨y,B,X,Y,hy,hy',hL,hU,fun n => turns_lower X Y n D.along hr hF hB D.comparable,hc⟩

end
end Erdos137.Relative
#print axioms Erdos137.Relative.Selected.net_eq
#print axioms Erdos137.Relative.LocalPair.cut_le
#print axioms Erdos137.Relative.Selected.turns
