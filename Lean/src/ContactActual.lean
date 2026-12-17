import ContactGain
import RelativeInputPrice

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative
open OAI.NumberTheory.Transcendence.Arith
noncomputable section

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F]
  [Field E] [NumberField E] [Algebra F E]
  {P : Prism p F} {Q : Prism p E} (A : Along (algebraMap F E) P Q)
  (σ : E →+* ℂ_[p]) (f : Flag F) {r : 𝓞 F} {v : FinPlace E}

/-- An actual relative row at a single chosen embedding, before unclearing.
Only the comparison with the algebraic line takes place over E. -/
theorem actualJet (hA : ∀ m x, A.map (P.teich m x) = Q.teich m x)
    (hr : r^2 = 3) (hF : Module.finrank ℚ F = 2)
    (hv : (PPlace.ofHom p σ).val = v)
    (z : Fin 2 → 𝓞 E) (hf : f.Fits r v (fun j => (z j:E)))
    (m : ℕ) :
    ∃ u d : ℝ, 0 ≤ u ∧ u ≤ exp (-f.c) ∧ 0 ≤ d ∧ d ≤ exp (-f.d) ∧
    ∀ (χ : ℂ_[p]) (x : ℝ), 0 ≤ x → ‖χ‖ = exp (-x) →
    ∃ (y : ℂ_[p]) (B : ShiftedJet P (m,σ.comp (algebraMap F E)) f.c f.d x),
      0 < ‖y‖ ∧ ‖y‖ ≤ 1 ∧ B.L = -log ‖y‖ + x/2 ∧
      B.U = P.teich m y * P.teich m χ ∧
      ‖P.ev (m,σ.comp (algebraMap F E)) B.V‖ = ‖y‖ * u ∧
      ‖P.ev (m,σ.comp (algebraMap F E)) B.Z‖ = ‖y‖ * d ∧
      Q.eta (m,σ)^2 ∣ Q.teich m y * Q.of (f.coldVal z) -
        Q.of (f.hotVal z) * A.map (B.V + P.eta (m,σ.comp (algebraMap F E)) * B.Z) ∧
      ∀ τ : E →+* ℂ_[p], τ.comp (algebraMap F E) = σ.comp (algebraMap F E) →
      ∀ a b : 𝓞 E, τ b = τ a * σ (f.slope (fun j => (z j:E))) →
        Q.eta (m,τ)^2 ∣ Q.teich m y * Q.of b -
          Q.of a * A.map (B.V + P.eta (m,σ.comp (algebraMap F E)) * B.Z) := by
  let φ := σ.comp (algebraMap F E)
  let t := σ (f.slope (fun j => (z j:E)))
  have ht : ‖t‖ ≤ exp (-f.c) := by
    unfold t
    rw [← PPlace.abv_ofHom p σ, hv]
    exact hf.2.1
  have ht1 := ht.trans (exp_le_one_iff.mpr (neg_nonpos.mpr f.c_nonneg))
  obtain ⟨_,_,J,_,_,_,_,hg,hclear⟩ := A.relative_jet hr hF m φ
  have hd : ‖J.D t‖ ≤ exp (-f.d) := hf.2.2 σ hv J hg
  let M := 1 + ‖Q.D t‖ + ‖J.D t‖
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨y,hy,hy'⟩ := NormedField.exists_norm_lt ℂ_[p] (one_div_pos.mpr hm)
  have hy1 := hy'.le.trans (div_le_self zero_le_one (by unfold M; simp [add_assoc]; positivity))
  have hyM := (le_div_iff₀ hm).mp hy'.le
  have hQ : ‖y * Q.D t‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (by unfold M; linarith [norm_nonneg (J.D t)]) hy.le).trans hyM
  have hJ : ‖y * J.D t‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (by unfold M; linarith [norm_nonneg (Q.D t)]) hy.le).trans hyM
  have he : σ (f.coldVal z) = σ (f.hotVal z) * t := by
    rw [Flag.coe_hot, Flag.coe_cold]
    unfold t Flag.slope
    rw [← map_mul,mul_div_cancel₀ _ hf.1]
  have h := (hclear σ rfl).2 _ _ t y ht1 hy1 hQ he
  refine ⟨‖t‖, ‖J.D t‖, norm_nonneg _, ht, norm_nonneg _, hd, ?_⟩
  intro χ x hx hχ
  have hχ1 := hχ.le.trans (exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  have hb : ∀ (a d : ℝ), a ≤ exp (-d) → ‖y‖ * a ≤ exp (-(-log ‖y‖ + x/2 + d - x/2)) := by
    intro a d ha
    rw [show -(-log ‖y‖ + x/2 + d - x/2) = log ‖y‖ + -d by ring, exp_add,exp_log hy]
    exact mul_le_mul_of_nonneg_left ha hy.le
  refine ⟨y, ⟨P.teich m y * P.teich m χ, P.teich m y * P.teich m t, P.teich m (y * J.D t),
    -log ‖y‖ + x/2, P.teich_mul (P.isTeich_teich ..) (P.isTeich_teich ..),
    P.teich_mul (P.isTeich_teich ..) (P.isTeich_teich ..), ?_, ?_, ?_⟩,hy,hy1,rfl,rfl,?_,?_,?_⟩
  · rw [map_mul,P.ev_teich _ _ _ hy1,P.ev_teich _ _ _ hχ1,norm_mul,hχ,
      show -(-log ‖y‖ + x/2 + x/2) = log ‖y‖ + -x by ring,exp_add,exp_log hy]
  · rw [map_mul,P.ev_teich _ _ _ hy1,P.ev_teich _ _ _ ht1,norm_mul]
    exact hb _ _ ht
  · rw [P.ev_teich _ _ _ hJ,norm_mul]
    exact hb _ _ hd
  · dsimp only
    rw [map_mul,P.ev_teich _ _ _ hy1,P.ev_teich _ _ _ ht1,norm_mul]
  · dsimp only
    rw [P.ev_teich _ _ _ hJ,norm_mul]
  · dsimp only
    rw [map_add,map_mul,map_mul,hA,hA,hA]
    refine ⟨h,?_⟩
    intro τ hτ a b ha
    exact (hclear τ hτ).2 a b t y ht1 hy1 hQ ha

end
end Erdos137.Relative
#print axioms Erdos137.Relative.actualJet
