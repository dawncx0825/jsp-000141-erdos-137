import JSP300.CoverFieldPointEmbeddings
import JSP300.ArchRootMetric
import JSP300.FrameError

namespace Erdos364.CoverField
open ArchRoot Score
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {r ζ I z : K} {n : ℕ}
variable [Algebra (base r) ℂ]

private lemma opposite {a b w : ℂ} (hw : w^12 ≠ 1) (hw0 : w ≠ 0) :
    Orbit.coord a b w⁻¹ = Orbit.coord a (a-b) w := by
  rw [Orbit.inverse hw hw0]
  unfold Orbit.coord
  have h := Orbit.denom hw
  field_simp
  ring

/-- The two possible lifts of the square root of -1 give the same
descended coordinate upon reversing the split ratio. -/
lemma lift_coordinate (hn : 1 < n) (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hI : I = 2*ζ-r) (g : K →ₐ[base r] ℂ) (τ : Fibre r (Orbit.coord r ζ z)) :
    ∃ w : ℂ, w^12-1=2*(g I)*n*w^6 ∧
      τ (generator r (Orbit.coord r ζ z)) = Orbit.coord (g r) (g ζ) w := by
  obtain ⟨f,hfr,hfq⟩ := extend_fibre τ g
  have hfI : (f I)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  have hgI : (g I)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  have hfζ : f I = 2*f ζ-g r := by rw [hI,map_sub,map_mul,map_ofNat,hfr]
  have hgζ : g I = 2*g ζ-g r := by rw [hI,map_sub,map_mul,map_ofNat]
  have hfz : (f z)^12-1 = 2*f I*n*(f z)^6 := by
    simpa only [map_pow,map_sub,map_mul,map_one,map_ofNat,map_natCast] using congrArg f he
  have hc : f (Orbit.coord r ζ z) = Orbit.coord (g r) (f ζ) (f z) := by
    simp only [Orbit.coord,map_div₀,map_sub,map_add,map_mul,map_one,hfr]
  rw [← hfq,hc]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hfI.trans hgI.symm) with h|h
  · have hh : f ζ = g ζ := by linear_combination (h-hfζ+hgζ)/2
    rw [h] at hfz
    exact ⟨f z,hfz,by rw [hh]⟩
  · have hh : f ζ = g r-g ζ := by linear_combination (h-hfζ-hgζ)/2
    have ht := Orbit.off_target hfI (by omega) hfz
    have h0 := Orbit.nonzero hfz
    rw [h] at hfz
    exact ⟨(f z)⁻¹,Orbit.invert_eq hfz,by rw [opposite ht h0,hh]⟩

lemma fibreRoot_spec (hn : 1 < n) (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hI : I = 2*ζ-r) (g : K →ₐ[base r] ℂ) (τ : Fibre r (Orbit.coord r ζ z)) :
    (fibreRoot g ζ τ)^12-1=2*(g I)*n*(fibreRoot g ζ τ)^6 ∧
      τ (generator r (Orbit.coord r ζ z)) = Orbit.coord (g r) (g ζ) (fibreRoot g ζ τ) := by
  obtain ⟨w,hw,hq⟩ := lift_coordinate hn hi he hI g τ
  have hgI : (g I)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  have hb : (2*g ζ-g r)^2 = -1 := by rw [hI,map_sub,map_mul,map_ofNat] at hgI; exact hgI
  have hroot : fibreRoot g ζ τ = w := by
    unfold fibreRoot
    rw [hq,splitRatio_coord hb (Orbit.off_target hgI (by omega) hw)]
  rw [hroot]
  exact ⟨hw,hq⟩

theorem fibreRoot_equation (hn : 1 < n) (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hI : I = 2*ζ-r) (g : K →ₐ[base r] ℂ) (τ : Fibre r (Orbit.coord r ζ z)) :
    (fibreRoot g ζ τ)^12-1=2*(g I)*n*(fibreRoot g ζ τ)^6 :=
  (fibreRoot_spec hn hi he hI g τ).1

theorem fibreRoot_injective (hn : 1 < n) (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hI : I = 2*ζ-r) (g : K →ₐ[base r] ℂ) :
    Function.Injective (fibreRoot (q:=Orbit.coord r ζ z) g ζ) := by
  intro τ σ h
  apply generator_injective
  change τ (generator _ _) = σ (generator _ _)
  rw [(fibreRoot_spec hn hi he hI g τ).2,(fibreRoot_spec hn hi he hI g σ).2,h]

theorem fibre_diagonal (hn : 1 < n) (hr : r^2 = 3) (hi : I^2 = -1)
    (he : z^12-1=2*I*n*z^6) (hI : I = 2*ζ-r) (g : K →ₐ[base r] ℂ) :
    let q := Orbit.coord r ζ z
    ((2:ℝ)/Module.finrank (base r) (point r q)) * ∑ τ : Fibre r q, top (fibreRoot g ζ τ) = 1 ∧
    ((2:ℝ)/Module.finrank (base r) (point r q)) * ∑ τ : Fibre r q, bottom (fibreRoot g ζ τ) = 1 := by
  let : Nonempty (Fibre r (Orbit.coord r ζ z)) := ⟨IsAlgClosed.lift⟩
  dsimp only
  rw [← fibre_card]
  exact diagonal (fun τ => Orbit.nonzero (fibreRoot_equation hn hi he hI g τ))
    (fibreConjugation hr) (fibreRoot_star hr hi hI g)

theorem fibre_metric (hn : 1 < n) (hr : r^2 = 3) (hi : I^2 = -1)
    (he : z^12-1=2*I*n*z^6) (hI : I = 2*ζ-r) (g : K →ₐ[base r] ℂ) :
    let t := fibreRoot (q:=Orbit.coord r ζ z) g ζ
    (frame t).det.re ≤ 1 ∧
    ∀ x y : ℂ, (1-2*Real.exp (-2*h n))*(‖x‖^2+‖y‖^2) ≤ energy (frame t) x y := by
  let : Nonempty (Fibre r (Orbit.coord r ζ z)) := ⟨IsAlgClosed.lift⟩
  have hgI : (g I)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  exact frame_metric hn hgI (fibreRoot_equation hn hi he hI g)
    (fibreConjugation hr) (fibreRoot_star hr hi hI g)

theorem fibre_full_frame (hn : 1 < n) (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hI : I = 2*ζ-r) (g : K →ₐ[base r] ℂ)
    (hk : Module.finrank (base r) (point r (Orbit.coord r ζ z)) = 12) :
    frame (fibreRoot (q:=Orbit.coord r ζ z) g ζ) = 1 := by
  let : Nonempty (Fibre r (Orbit.coord r ζ z)) := ⟨IsAlgClosed.lift⟩
  have hgI : (g I)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  exact full_frame (fibre_card.trans hk) (fibreRoot_injective hn hi he hI g) hgI
    (fibreRoot_equation hn hi he hI g)

theorem fibre_model (hn : 1 < n) (hr : r^2 = 3) (hi : I^2 = -1)
    (he : z^12-1=2*I*n*z^6) (hI : I = 2*ζ-r) (g : K →ₐ[base r] ℂ) :
    let t := fibreRoot (q:=Orbit.coord r ζ z) g ζ
    frame t = model (frameOff t) := by
  obtain ⟨h₁,h₂⟩ := fibre_diagonal hn hr hi he hI g
  apply frame_eq
  · rw [fibre_card]; exact h₁
  · rw [fibre_card]; exact h₂

theorem fibre_allowance (hn : 1 < n) (hi : I^2 = -1)
    (he : z^12-1=2*I*n*z^6) (hI : I = 2*ζ-r) (g : K →ₐ[base r] ℂ) :
    let q := Orbit.coord r ζ z
    ‖frameOff (fibreRoot (q:=q) g ζ)‖ ≤ allowance n (Module.finrank (base r) (point r q)) := by
  let : Nonempty (Fibre r (Orbit.coord r ζ z)) := ⟨IsAlgClosed.lift⟩
  have hgI : (g I)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  dsimp only
  rw [← fibre_card]
  exact off_le hn hgI (fibreRoot_injective hn hi he hI g) (fibreRoot_equation hn hi he hI g)

theorem fibre_metric_allowance (hn : 1 < n) (hr : r^2 = 3) (hi : I^2 = -1)
    (he : z^12-1=2*I*n*z^6) (hI : I = 2*ζ-r) (g : K →ₐ[base r] ℂ) :
    let q := Orbit.coord r ζ z
    let t := fibreRoot (q:=q) g ζ
    (frame t).det.re ≤ 1 ∧
    ∀ x y : ℂ, (1-allowance n (Module.finrank (base r) (point r q)))*(‖x‖^2+‖y‖^2)
      ≤ energy (frame t) x y := by
  refine ⟨(fibre_metric hn hr hi he hI g).1,?_⟩
  intro x y
  rw [fibre_model hn hr hi he hI g]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (fibre_allowance hn hi he hI g) 1)
    (by positivity : 0 ≤ ‖x‖^2+‖y‖^2)).trans (energy_lower _ _ _)

end
end Erdos364.CoverField
