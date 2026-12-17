import JSP300.PointHeight
import JSP300.CoverFieldPointProjection

namespace Erdos364.CoverField
open NumberField Real Erdos364.Stability Erdos364.Score
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {r ζ z I q : K} {n : ℕ}

def rootAt (r q : K) : point r q :=
  algebraMap (base r) (point r q)
    (⟨r,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩ : base r)

theorem rootAt_sq (q : K) (hr : r^2=3) : (rootAt r q)^2=3 := by
  apply (algebraMap (point r q) K).injective
  rw [map_pow,map_ofNat]
  exact hr

theorem generator_form (hn : 1 < n) (hr : r^2 = 3) (hζ : ζ^2-r*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) :
    let q := Orbit.coord r ζ z
    let u := form (rootAt r q) (generator r q)
    u ≠ 0 ∧ IsIntegral ℤ u⁻¹ := by
  intro q u
  obtain ⟨hu,hint⟩ := form_unit (by omega : 0 < n) hr hζ hi he
  let f := algebraMap (point r q) K
  have hm : f u = form r q := by
    unfold u form
    rw [map_add,map_sub,map_pow,map_mul,map_one]
    rfl
  constructor
  · intro h
    exact hu (hm.symm.trans (by rw [h,map_zero]))
  · apply (isIntegral_algebraMap_iff (B:=K)).mp
    change IsIntegral ℤ (f u⁻¹)
    rw [map_inv₀,hm]
    exact hint

variable [Algebra (base r) ℂ]

theorem rootAt_map (g : K →ₐ[base r] ℂ) (τ : Fibre r q) :
    τ (rootAt r q) = g r := by
  unfold rootAt
  rw [τ.commutes,← g.commutes]
  rfl

def splitLog (x w : ℂ) : ℝ := log ‖x/(w+1)‖ + log (1+‖w‖^2)/2

theorem row_split (hn : 1 < n) (hr : r^2 = 3) (hζ : ζ^2-r*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) (hI : I=2*ζ-r)
    (g : K →ₐ[base r] ℂ) (τ : Fibre r (Orbit.coord r ζ z))
    {x : point r (Orbit.coord r ζ z)} (hx : x ≠ 0) :
    let q := Orbit.coord r ζ z
    rowLog n (rootAt r q) (generator r q) x (InfinitePlace.mk τ.toRingHom) =
      splitLog (τ x) (fibreRoot g ζ τ) := by
  intro q
  let w := fibreRoot g ζ τ
  have hw : w^12-1=2*(g I)*n*w^6 := fibreRoot_equation hn hi he hI g τ
  have hgI : (g I)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  have hgr : (g r)^2 = 3 := by rw [← map_pow,hr,map_ofNat]
  have hgζ : (g ζ)^2-g r*g ζ+1=0 := by
    simpa only [map_pow,map_sub,map_add,map_mul,map_one,map_zero] using congrArg g hζ
  have hq : τ (form (rootAt r q) (generator r q)) = w/(w+1)^2 := by
    rw [← form_eq (by omega : 0 < n) hgr hgζ hgI hw]
    unfold form
    rw [map_add,map_sub,map_pow,map_mul,map_one,rootAt_map g,
      (fibreRoot_spec hn hi he hI g τ).2]
  have hn1 := norm_ne_zero_iff.mpr (Orbit.denom (Orbit.off_target hgI (by omega : 0 < n) hw))
  have hn2 := norm_ne_zero_iff.mpr (Orbit.nonzero hw)
  have hn3 := norm_ne_zero_iff.mpr (show τ x ≠ 0 from (map_ne_zero τ).mpr hx)
  change log ‖τ x‖ + log ‖τ (form (rootAt r q) (generator r q))‖/2 + splitHeight n =
    log ‖τ x/(w+1)‖ + log (1+‖w‖^2)/2
  rw [hq,norm_div,norm_pow,norm_div,log_div hn2 (pow_ne_zero _ hn1),log_pow,
    log_div hn3 hn1,ArchRoot.log_norm hn hgI hw]
  push_cast
  ring

end
end Erdos364.CoverField
