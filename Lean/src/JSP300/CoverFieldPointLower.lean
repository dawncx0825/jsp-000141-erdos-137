import JSP300.CoverFieldPoint
import Mathlib.NumberTheory.Real.Irrational

namespace Erdos364.CoverField
open IntermediateField
open scoped ComplexConjugate

variable {K : Type*} [Field K] [NumberField K] {r ζ I z : K} {n : ℕ}

lemma real_sqrt_three {a : ℂ} (ha : a^2 = 3) : conj a = a := by
  have h3 : (↑(Real.sqrt 3):ℂ)^2 = 3 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ha.trans h3.symm) with h|h <;> rw [h] <;> simp

lemma base_real (f : K →+* ℂ) (hr : r^2 = 3) {q : K} (hq : q ∈ base r) :
    conj (f q) = f q := by
  unfold base at hq
  induction hq using IntermediateField.adjoin_induction with
  | mem x hx =>
    have hx' : x = r := hx
    rw [hx']
    apply real_sqrt_three
    rw [← map_pow,hr,show (3:K)=1+1+1 by ring,map_add,map_add,map_one]; ring
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | inv x _ hx => rw [map_inv₀,map_inv₀,hx]
  | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy]

theorem point_lower (hn : 1 < n) (hr : r^2 = 3) (hζ : ζ^2-r*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6) :
    2 ≤ Module.finrank (base r) (point r ((ζ*z+r-ζ)/(z+1))) := by
  let q := (ζ*z+r-ζ)/(z+1)
  let f : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  have hpos : 0 < Module.finrank (base r) (point r q) := Module.finrank_pos
  by_contra! hc
  change Module.finrank (base r) (point r q) < 2 at hc
  have hk : Module.finrank (base r) (point r q) = 1 := by omega
  unfold point at hk
  obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp (finrank_adjoin_simple_eq_one_iff.mp hk)
  have hq : q ∈ base r := ha ▸ a.property
  have hr' : (f r)^2 = 3 := by
    rw [← map_pow,hr,show (3:K)=1+1+1 by ring,map_add,map_add,map_one]; ring
  apply coord_nonreal (a:=f r) (b:=f ζ) (i:=f I) (w:=f z) (q:=f q)
    hn hr' _ _ _ _ (real_sqrt_three hr') (base_real f hr hq)
  · simpa only [map_add,map_sub,map_pow,map_mul,map_one,map_zero] using congrArg f hζ
  · rw [← map_pow,hi,map_neg,map_one]
  · have h2 : f 2 = 2 := by rw [show (2:K)=1+1 by ring,map_add,map_one]; ring
    simpa only [map_pow,map_sub,map_mul,map_one,map_natCast,h2] using congrArg f he
  · simpa only [map_mul,map_add,map_sub,map_one] using congrArg f (coord_eq hn hi he r ζ)

theorem base_totally_real (hr : r^2 = 3) : NumberField.IsTotallyReal (base r) := by
  change NumberField.IsTotallyReal (base r).toSubfield
  apply NumberField.isTotallyReal_iff_le_maximalRealSubfield.mpr
  intro x hx f
  exact base_real f hr hx

theorem base_degree (hr : r^2 = 3) : Module.finrank ℚ (base r) = 2 := by
  have hpos : 0 < Module.finrank ℚ (base r) := Module.finrank_pos
  have hle : Module.finrank ℚ (base r) ≤ 2 := by
    let p : Polynomial ℚ := Polynomial.X^2 - Polynomial.C 3
    have hdeg : p.natDegree = 2 := by
      unfold p
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp),Polynomial.natDegree_X_pow]
    have hp : p ≠ 0 := by intro h; rw [h,Polynomial.natDegree_zero] at hdeg; contradiction
    have he : Polynomial.aeval r p = 0 := by simp [p,hr]
    unfold base
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral r)]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ r he) hp).trans hdeg.le
  have hne : Module.finrank ℚ (base r) ≠ 1 := by
    intro h
    unfold base at h
    obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp (finrank_adjoin_simple_eq_one_iff.mp h)
    have hq : a^2 = 3 := by
      apply (algebraMap ℚ K).injective
      rw [map_pow,ha,hr,show (3:ℚ)=1+1+1 by norm_num,map_add,map_add,map_one]; ring
    have hsq : (a:ℝ)^2 = 3 := by exact_mod_cast hq
    have hIrr : Irrational (Real.sqrt 3) := by simpa using Nat.prime_three.irrational_sqrt
    apply hIrr
    refine ⟨|a|,?_⟩
    rw [Rat.cast_abs,← hsq,Real.sqrt_sq_eq_abs]
  omega

end Erdos364.CoverField
