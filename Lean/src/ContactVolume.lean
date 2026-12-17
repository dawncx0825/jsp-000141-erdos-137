import ContactContinuous
import ContactActual
import ContactExtrema
import ContactFontaine

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative
open OAI.NumberTheory.Transcendence.Arith
noncomputable section

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F]
  [Field E] [NumberField E] [Algebra F E]
  {P : Prism p F} {Q : Prism p E} {i : Slot p F} {u b c d x : ℝ}

namespace ShiftedJet
variable (B : ShiftedJet P i c d x)

def Realizes (u b : ℝ) : Prop :=
  IsGreatest {r : ℝ | ∃ a a', r = ‖P.ev i (jetRow P i B.U B.V B.Z a a')‖}
    (exp (-B.L)*rowSize u x) ∧
  IsGreatest {r : ℝ | ∃ a a' q, jetRow P i B.U B.V B.Z a a' = P.eta i*q ∧
    r = rowNorm P i B.U B.V * ‖P.ev i q‖}
    (exp (-B.L)^2*max (rowSize u x^2) b)

theorem realizes (hc : ComparableTeich P) {y : ℝ} (hy : 0 < y)
    (hL : B.L = -log y + x/2)
    (hV : ‖P.ev i B.V‖ = y*u) (hZ : ‖P.ev i B.Z‖ = y*b) :
    B.Realizes u b := by
  have he : y = exp (-B.L) * exp (x/2) := by
    rw [← exp_add,hL,show -(-log y+x/2)+x/2 = log y by ring,exp_log hy]
  have hm : rowNorm P i B.U B.V = exp (-B.L)*rowSize u x := by
    rw [rowNorm,rowSize,B.normU,hV,he,mul_max_of_nonneg _ _ (exp_pos _).le,
      neg_add,exp_add]
    congr 1
    ring
  have hz : ‖P.ev i B.U‖ * ‖P.ev i B.Z‖ = exp (-B.L)^2 * b := by
    rw [B.normU,hZ,← mul_assoc,he,← mul_assoc,← exp_add,← exp_add,
      show -(B.L+x/2)+ -B.L+x/2 = -B.L + -B.L by ring,exp_add,sq]
  unfold Realizes
  rw [← hm,mul_max_of_nonneg _ _ (sq_nonneg _),← mul_pow,← hm,← hz]
  exact ⟨B.first_exact,B.second_exact hc⟩

end ShiftedJet

variable (A : Along (algebraMap F E) P Q)
  (σ : E →+* ℂ_[p]) (f : Flag F) {r : 𝓞 F} {v : FinPlace E}

/-- Continuous extension of the two kernel maxima on the value group, with
the first and second bands integrated against reciprocal frequency. -/
theorem actualVolume (hc : ComparableTeich P)
    (hA : ∀ m x, A.map (P.teich m x) = Q.teich m x)
    (hr : r^2 = 3) (hF : Module.finrank ℚ F = 2)
    (hv : (PPlace.ofHom p σ).val = v)
    (z : Fin 2 → 𝓞 E) (hf : f.Fits r v (fun j => (z j:E)))
    (m : ℕ) :
    ∃ u b : ℝ, pivotVolume f.c f.d f.w ≤ realizedVolume u b f.w ∧
    Continuous (firstValue u) ∧ Continuous (secondValue u b) ∧
    ∀ (χ : ℂ_[p]) (x : ℝ), 0 ≤ x → ‖χ‖ = exp (-x) →
      ∃ (y : ℂ_[p]) (B : ShiftedJet P (m,σ.comp (algebraMap F E)) f.c f.d x),
      0 < ‖y‖ ∧ ‖y‖ ≤ 1 ∧ B.L = -log ‖y‖ + x/2 ∧
      B.U = P.teich m y * P.teich m χ ∧ B.Realizes u b ∧
      Q.eta (m,σ)^2 ∣ Q.teich m y * Q.of (f.coldVal z) -
        Q.of (f.hotVal z) * A.map (B.V + P.eta (m,σ.comp (algebraMap F E)) * B.Z) ∧
      ∀ τ : E →+* ℂ_[p], τ.comp (algebraMap F E) = σ.comp (algebraMap F E) →
      ∀ a b : 𝓞 E, τ b = τ a * σ (f.slope (fun j => (z j:E))) →
        Q.eta (m,τ)^2 ∣ Q.teich m y * Q.of b -
          Q.of a * A.map (B.V + P.eta (m,σ.comp (algebraMap F E)) * B.Z) := by
  obtain ⟨u,b,_,hu,_,hb,h⟩ := actualJet A σ f hA hr hF hv z hf m
  refine ⟨u,b,realizedVolume_ge hu hb _,firstValue_cont _,secondValue_cont _ _,?_⟩
  intro χ x hx hχ
  obtain ⟨y,B,hy,hy1,hL,hU,hV,hZ,hq⟩ := h χ x hx hχ
  exact ⟨y,B,hy,hy1,hL,hU,B.realizes hc hy hL hV hZ,hq⟩

end
end Erdos137.Relative
#print axioms Erdos137.Relative.actualVolume
