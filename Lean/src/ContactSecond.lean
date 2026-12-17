import ContactDivide

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative
noncomputable section

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {P : Prism p F} {Q : Prism p E} {ι : F →+* E} {φ : F →+* ℂ_[p]} {m : ℕ}
  {c d x : ℝ} (B : ShiftedJet P (m,φ) c d x) (A : Along ι P Q)

namespace ShiftedJet

theorem second_shared (hF : Module.finrank ℚ F = 2)
    {D H T : P.R} (hn : P.ev (m,φ) D ≠ 0)
    (hu : D ∣ B.U) (hv : D ∣ B.V) (hD : D = B.U ∨ D = B.V)
    (hT : P.ev (m,φ) T = P.ev (m,φ) B.Z) (hH : H ∣ D^2) (hU : H ∣ B.U*T)
    (a b q : Q.R) (he : B.liftedRow A a b = A.factor m φ * q) :
    ∃ z : Q.R, ∀ σ : E →+* ℂ_[p], σ.comp ι = φ →
      P.ev (m,φ) D * Q.ev (m,σ) q = P.ev (m,φ) H * Q.ev (m,σ) z := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  let y := A.map u * a + A.map v * b
  have hy : A.map D * y = A.factor m φ * (q - A.map B.Z * b) := by
    unfold liftedRow at he
    rw [hu,hv,map_mul,map_mul] at he
    unfold y
    linear_combination he
  have hd : A.factor m φ ∣ y := by
    apply (A.associated_factor hF m φ).symm.dvd.trans
    apply product_dvd
    intro σ hσ
    have h := congrArg (Q.ev (m,σ)) hy
    have hφ := mem_fiber.mp hσ
    rw [map_mul,map_mul,A.ev,hφ,A.zero m hφ,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hn
  obtain ⟨k,hk⟩ := hd
  have hr : A.factor m φ ∈ nonZeroDivisors Q.R := by
    obtain ⟨ψ,hn',hpair⟩ := partner hF φ
    have hh := Q.xi_regular m
    rw [A.split m hn' hpair,mul_mem_nonZeroDivisors] at hh
    exact hh.1
  have hq : q = A.map D*k + A.map B.Z*b := by
    apply sub_eq_iff_eq_add.mp
    apply (mul_cancel_left_mem_nonZeroDivisors hr).mp
    rw [← hy,hk]
    ring
  obtain ⟨r,hr⟩ := hH
  obtain ⟨s,hs⟩ := hU
  have hz : ∃ w : Q.R, ∀ σ : E →+* ℂ_[p], σ.comp ι = φ →
      P.ev (m,φ) D * Q.ev (m,σ) b = P.ev (m,φ) B.U * Q.ev (m,σ) w := by
    rcases hD with e|e
    · exact ⟨b,fun _ _ => by rw [e]⟩
    refine ⟨-a,?_⟩
    intro σ hσ
    have h := congrArg (Q.ev (m,σ)) he
    simp only [liftedRow,map_add,map_mul,A.ev,hσ,A.zero m hσ,zero_mul,add_zero] at h
    rw [e,map_neg,mul_neg]
    exact eq_neg_of_add_eq_zero_right h
  obtain ⟨w,hw⟩ := hz
  refine ⟨A.map r*k + A.map s*w,?_⟩
  intro σ hσ
  have h₁ := congrArg (P.ev (m,φ)) hr
  have h₂ := congrArg (P.ev (m,φ)) hs
  rw [map_pow,map_mul] at h₁
  rw [map_mul,map_mul,hT] at h₂
  simp only [hq,map_add,map_mul,A.ev,hσ]
  linear_combination Q.ev (m,σ) k * h₁ + Q.ev (m,σ) w * h₂ +
    P.ev (m,φ) B.Z * hw σ hσ

end ShiftedJet
end
end Erdos137.Relative
#print axioms Erdos137.Relative.ShiftedJet.second_shared
