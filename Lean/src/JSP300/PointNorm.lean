import JSP300.Approximation
import JSP300.RelativeJet
import JSP300.Conjugates

namespace Erdos364.Stability
open NumberField Real Finset
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {r ζ I z q a : K}

omit [NumberField K] in
lemma integral_cover (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) : IsIntegral ℤ z := by
  have hI : IsIntegral ℤ I := IsIntegral.of_pow (n:=2) (by decide)
    (by rw [hi]; exact isIntegral_one.neg)
  have h : (z^6-I*n)^2=1-(n:K)^2 := by linear_combination he+(n:K)^2*hi
  have hx : IsIntegral ℤ (z^6-I*n) := IsIntegral.of_pow (n:=2) (by decide)
    (by rw [h]; exact isIntegral_one.sub ((isIntegral_natCast n).pow _))
  apply IsIntegral.of_pow (n:=6) (by decide)
  simpa using hx.add (hI.mul (isIntegral_natCast n))

def form (r q : K) := q^2-r*q+1

lemma form_eq {K : Type*} [Field K] [CharZero K] {r ζ I z : K} (hn : 0 < n) (hr : r^2 = 3) (hζ : ζ^2-r*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) :
    form r (Orbit.coord r ζ z) = z/(z+1)^2 := by
  have hz := Orbit.denom (Orbit.off_target hi hn he)
  unfold form Orbit.coord
  field_simp
  linear_combination (z-1)^2*hζ - z*hr

lemma form_unit (hn : 0 < n) (hr : r^2 = 3) (hζ : ζ^2-r*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) :
    form r (Orbit.coord r ζ z) ≠ 0 ∧ IsIntegral ℤ (form r (Orbit.coord r ζ z))⁻¹ := by
  have hz := Orbit.nonzero he
  have hp := Orbit.denom (Orbit.off_target hi hn he)
  have hinv : IsIntegral ℤ z⁻¹ := integral_cover (I:=-I) (by rw [neg_sq,hi])
    (Orbit.invert_eq (I:=-I) (n:=n) (by rwa [neg_neg]))
  rw [form_eq hn hr hζ hi he]
  refine ⟨div_ne_zero hz (pow_ne_zero _ hp),?_⟩
  rw [show (z/(z+1)^2)⁻¹=z+z⁻¹+2 by field_simp; ring]
  exact ((integral_cover hi he).add hinv).add (by
    simpa using (isIntegral_natCast (R:=ℤ) (B:=K) 2))

lemma finite_integral (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq v x]
  exact FinitePlace.norm_le_one K v.maximalIdeal (⟨x,hx⟩ : 𝓞 K)

lemma finite_form (v : FinitePlace K) (hr : r^2 = 3)
    (hu : form r q ≠ 0) (hint : IsIntegral ℤ (form r q)⁻¹) :
    v (form r q) = (max 1 (v q))^2 := by
  let : NormedField K := v.val.toNormedField
  let : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (FinitePlace.add_le v)
  have h1 : 1 ≤ ‖form r q‖ := by
    have h : ‖(form r q)⁻¹‖ ≤ 1 := finite_integral v hint
    rwa [norm_inv,inv_le_one₀ (norm_pos_iff.mpr hu)] at h
  have h2 : ‖r‖ ≤ 1 := Jet.root_integral hr
  change ‖form r q‖ = (max 1 ‖q‖)^2
  have h3 : ‖1-r*q‖ ≤ max 1 ‖q‖ := by
    rw [sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_one,norm_neg,norm_mul]
    exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) h2)
  unfold form
  rw [show q^2-r*q+1=q^2+(1-r*q) by ring]
  rcases le_or_gt ‖q‖ 1 with h|h
  · rw [max_eq_left h,one_pow]
    rw [max_eq_left h] at h3
    refine le_antisymm ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h) h3)) ?_
    convert h1 using 2
    unfold form; ring
  · rw [max_eq_right h.le] at h3 ⊢
    have h4 : ‖1-r*q‖ < ‖q^2‖ := by rw [norm_pow]; nlinarith
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h4.ne',max_eq_left h4.le,norm_pow]

end
end Erdos364.Stability
