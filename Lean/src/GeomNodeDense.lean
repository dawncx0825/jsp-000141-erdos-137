import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import GeomNodeApprox
import OAI.NumberTheory.Transcendence.Arith.Place.Value

noncomputable section
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Transcendence.Arith NumberField
variable {A : Type} [CommRing A] {σ : A →+* ℂ} {s : A} {u : ℝ}

theorem real_dense (hs : σ s = u) (hu : 0 < u) (h1 : u < 1)
    (x : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ a : A, ‖(x:ℂ) - σ a‖ < ε := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε h1
  have hp : 0 < u^n := by positivity
  let k := ⌊x / u^n⌋
  have h₁ : (k:ℝ)*u^n ≤ x := (le_div_iff₀ hp).mp (Int.floor_le _)
  have h₂ : x < ((k:ℝ)+1)*u^n := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  refine ⟨k*s^n, ?_⟩
  rw [map_mul,map_intCast,map_pow,hs,← Complex.ofReal_pow,← Complex.ofReal_intCast,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith

theorem local_dense (hs : σ s = u) (hu : 0 < u) (h1 : u < 1)
    {b : A} (hb : (σ b).im ≠ 0) : DenseRange σ := by
  apply Metric.denseRange_iff.mpr
  intro z ε hε
  let y := z.im / (σ b).im
  let x := z.re - y * (σ b).re
  have he : z = x + (y:ℂ) * σ b := by
    apply Complex.ext <;> simp [x,y,div_mul_cancel₀ _ hb]
  obtain ⟨a, ha⟩ := real_dense hs hu h1 x (half_pos hε)
  have hp : 0 < ‖σ b‖ := norm_pos_iff.mpr (fun h => hb (by rw [h]; rfl))
  obtain ⟨c,hc⟩ := real_dense hs hu h1 y (div_pos (half_pos hε) hp)
  refine ⟨a+c*b, ?_⟩
  rw [dist_eq_norm,he,map_add,map_mul,add_sub_add_comm,← sub_mul]
  exact (norm_add_le _ _).trans_lt (by
    rw [norm_mul]
    linarith only [ha,(lt_div_iff₀ hp).mp hc])

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]

theorem integral_dense (v : FinPlace K) (φ : K →+* ℂ) :
    DenseRange (φ.comp (v.valuation K).integer.subtype) := by
  obtain ⟨b,hb⟩ : ∃ b : 𝓞 K, (φ b).im ≠ 0 := by
    by_contra! h
    apply IsTotallyComplex.complexEmbedding_not_isReal φ
    apply ComplexEmbedding.isReal_iff.mpr
    apply IsFractionRing.ringHom_ext (A := 𝓞 K)
    intro x
    change (starRingEnd ℂ) (φ (x:K)) = φ (x:K)
    apply Complex.ext <;> simp [h]
  let d := v.resPrime.val+1
  have hd : (1 : ℝ) < d := by
    exact_mod_cast Nat.succ_lt_succ v.resPrime.property.pos
  have hv : v.abv (d:K) = 1 := by
    have he := v.abv_eq_one_iff (d:𝓞 K)
    have hne : ¬ v.resPrime.val ∣ d := fun h =>
      v.resPrime.property.not_dvd_one ((Nat.dvd_add_right (dvd_refl _)).mp h)
    simpa using he.mpr (mt (v.natCast_mem d).mp hne)
  let c : (v.valuation K).integer := ⟨(d:K)⁻¹, by
    rw [Valuation.mem_integer_iff, ← v.abv_le_one_iff,map_inv₀,hv,inv_one]⟩
  let w : (v.valuation K).integer := ⟨b, v.valuation_le_one b⟩
  exact local_dense (σ := φ.comp (v.valuation K).integer.subtype) (s := c) (u := (d:ℝ)⁻¹)
    (by simp [c]) (inv_pos.mpr (zero_lt_one.trans hd)) (inv_lt_one_of_one_lt₀ hd)
    (b := w) hb

end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.integral_dense
