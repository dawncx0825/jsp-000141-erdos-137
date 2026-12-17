import ContactVolume
import ScalarPrices

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative
noncomputable section

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {P : Prism p F} {Q : Prism p E} {ι : F →+* E} {φ : F →+* ℂ_[p]} {m : ℕ}
  {c d x : ℝ} (B : ShiftedJet P (m,φ) c d x) (A : Along ι P Q)

namespace ShiftedJet

def liftedRow (a b : Q.R) :=
  A.map B.U * a + (A.map B.V + A.factor m φ * A.map B.Z)*b

/-- A common leading factor, chosen over the base. -/
theorem common (hc : ComparableTeich P) :
    ∃ D : P.R, P.isTeich D ∧ ‖P.ev (m,φ) D‖ = rowNorm P (m,φ) B.U B.V ∧
      D ∣ B.U ∧ D ∣ B.V ∧ (D = B.U ∨ D = B.V) := by
  rcases le_total ‖P.ev (m,φ) B.V‖ ‖P.ev (m,φ) B.U‖ with h|h
  · exact ⟨B.U,B.teichU,(max_eq_left h).symm,dvd_refl _,hc _ _ _ B.teichU B.teichV h,Or.inl rfl⟩
  · exact ⟨B.V,B.teichV,(max_eq_right h).symm,hc _ _ _ B.teichV B.teichU h,dvd_refl _,Or.inr rfl⟩

theorem commonSecond (hc : ComparableTeich P) {D : P.R} (ht : P.isTeich D) :
    ∃ H T : P.R, P.ev (m,φ) T = P.ev (m,φ) B.Z ∧
      ‖P.ev (m,φ) H‖ = max (‖P.ev (m,φ) D‖^2) (‖P.ev (m,φ) B.U‖ * ‖P.ev (m,φ) B.Z‖) ∧
      H ∣ D^2 ∧ H ∣ B.U*T := by
  let T := P.teich m (P.ev (m,φ) B.Z)
  have he : P.ev (m,φ) T = P.ev (m,φ) B.Z := P.ev_teich _ _ _ (P.norm_ev_le_one ..)
  have hU := P.teich_mul B.teichU (show P.isTeich T from P.isTeich_teich ..)
  have hD := P.teich_pow ht 2
  have ha : ‖P.ev (m,φ) (D^2)‖ = ‖P.ev (m,φ) D‖^2 := by rw [map_pow,norm_pow]
  have hb : ‖P.ev (m,φ) (B.U*T)‖ = ‖P.ev (m,φ) B.U‖ * ‖P.ev (m,φ) B.Z‖ := by
    rw [map_mul,he,norm_mul]
  rcases le_total ‖P.ev (m,φ) (B.U*T)‖ ‖P.ev (m,φ) (D^2)‖ with h|h
  · exact ⟨D^2,T,he,by rw [← ha,← hb,max_eq_left h],dvd_refl _,hc _ _ _ hD hU h⟩
  · exact ⟨B.U*T,T,he,by rw [← ha,← hb,max_eq_right h],hc _ _ _ hU hD h,dvd_refl _⟩

theorem first_shared {D : P.R} (hu : D ∣ B.U) (hv : D ∣ B.V) (a b : Q.R) :
    ∃ z : Q.R, ∀ σ : E →+* ℂ_[p], σ.comp ι = φ →
      Q.ev (m,σ) (B.liftedRow A a b) = P.ev (m,φ) D * Q.ev (m,σ) z := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  refine ⟨A.map u*a + A.map v*b,?_⟩
  intro σ hσ
  simp only [liftedRow,hu,hv,map_mul,map_add,A.ev,hσ,A.zero m hσ,zero_mul,add_zero]
  ring

/-- Dividing by the common parameter is legitimate before processing
the second layer because every lift was requested in the first layer. -/
theorem common_quotient (hF : Module.finrank ℚ F = 2) (a b : Q.R)
    (hz : ∀ σ : E →+* ℂ_[p], σ.comp ι = φ → Q.ev (m,σ) (B.liftedRow A a b) = 0) :
    A.factor m φ ∣ B.liftedRow A a b :=
  (A.associated_factor hF m φ).symm.dvd.trans (by
    exact product_dvd (fun σ hσ => hz σ (mem_fiber.mp hσ)))

end ShiftedJet
end
end Erdos137.Relative
#print axioms Erdos137.Relative.ShiftedJet.commonSecond
