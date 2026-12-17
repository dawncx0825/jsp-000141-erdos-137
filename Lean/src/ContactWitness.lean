import ContactJoint

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset
open scoped Classical
noncomputable section

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {P : Prism p F} {Q : Prism p E} {ι : F →+* E} {φ : F →+* ℂ_[p]} {m : ℕ}
  {c d x u b : ℝ} (B : ShiftedJet P (m,φ) c d x) (A : Along ι P Q)
  (σ : fiber ι φ) (S : Finset (fiber ι φ))

structure LayerOne where
  a : Q.R
  t : Q.R
  live : Q.ev (m,σ.val) (B.liftedRow A a t) ≠ 0
  old : ∀ τ ∈ S, Q.ev (m,τ.val) (B.liftedRow A a t) = 0

structure LayerTwo where
  a : Q.R
  t : Q.R
  z : Q.R
  eq : B.liftedRow A a t = Q.eta (m,σ.val)*z
  live : Q.ev (m,σ.val) z ≠ 0
  first : ∀ τ : E →+* ℂ_[p], τ.comp ι = φ → Q.ev (m,τ) (B.liftedRow A a t) = 0
  old : ∀ τ ∈ S, Q.eta (m,τ.val)^2 ∣ B.liftedRow A a t

/-- Nonzero witnesses independent of minimization. The multiplier may
incorporate arbitrarily many earlier conditions away from this branch. -/
theorem layers_nonempty (hF : Module.finrank ℚ F = 2) (hs : σ ∉ S)
    (g : Q.R) (hg : Q.ev (m,σ.val) g ≠ 0) :
    ∃ (X : LayerOne B A σ S) (Y : LayerTwo B A σ S),
      g ∣ X.a ∧ g ∣ X.t ∧ g ∣ Y.a ∧ g ∣ Y.t := by
  let z := g * ∏ τ ∈ S, Q.eta (m,τ.val)
  have hz : Q.ev (m,σ.val) z ≠ 0 := by
    unfold z
    rw [map_mul,map_prod]
    refine mul_ne_zero hg (prod_ne_zero_iff.mpr ?_)
    exact fun τ hτ => Q.ev_eta_ne (fun e => hs
      ((Subtype.ext (congrArg Prod.snd e.symm) : τ = σ) ▸ hτ))
  have hd (τ) (hτ : τ ∈ S) : Q.eta (m,τ.val) ∣ z :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem _ hτ) _
  have hu : Q.ev (m,σ.val) (A.map B.U) ≠ 0 := by
    rw [A.ev,mem_fiber.mp σ.property]
    exact norm_pos_iff.mp (B.normU.symm ▸ exp_pos _)
  obtain ⟨r,hr⟩ := (Q.ker ..).mp (A.zero m (mem_fiber.mp σ.property))
  have hn := (parameter_price A hF σ hr).1
  refine ⟨⟨z,0,?_,?_⟩,⟨A.factor m φ*z,0,r*A.map B.U*z,?_,?_,?_,?_⟩,
    dvd_mul_right _ _,dvd_zero _,dvd_mul_of_dvd_right (dvd_mul_right _ _) _,dvd_zero _⟩
  · simpa only [ShiftedJet.liftedRow,mul_zero,add_zero,map_mul] using mul_ne_zero hu hz
  · intro τ hτ
    simp only [ShiftedJet.liftedRow,mul_zero,add_zero,map_mul,(Q.ker ..).mpr (hd τ hτ)]
  · unfold ShiftedJet.liftedRow
    rw [hr]
    ring
  · rw [map_mul,map_mul]
    exact mul_ne_zero (mul_ne_zero hn hu) hz
  · intro τ hτ
    simp only [ShiftedJet.liftedRow,mul_zero,add_zero,map_mul,A.zero m hτ,zero_mul]
  · intro τ hτ
    simp only [ShiftedJet.liftedRow,mul_zero,add_zero,sq]
    exact dvd_mul_of_dvd_right (mul_dvd_mul ((Q.ker ..).mp
      (A.zero m (mem_fiber.mp τ.property))) (hd τ hτ)) _

end
end Erdos137.Relative
#print axioms Erdos137.Relative.layers_nonempty
