import GeomPairs

namespace Erdos137.Relative
open NumberField Real Finset
open Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open scoped Classical
noncomputable section

section selection
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def selected (F : Type) [Field F] [Algebra F E] (g : Gal(E/ℚ)) :=
  ∀ x : F, g (algebraMap F E x) = algebraMap F E x

theorem selected_mul (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [Algebra F E]
    {φ : E →+* ℂ} {c : Gal(E/ℚ)} (hc : ComplexEmbedding.IsConj φ c) (g : Gal(E/ℚ)) :
    selected F (c*g) ↔ selected F g := by
  have hfix (x : F) : c (algebraMap F E x) = algebraMap F E x := by
    apply φ.injective
    rw [hc.eq]
    exact RingHom.congr_fun
      (ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal
        (φ.comp (algebraMap F E)))) x
  constructor
  · intro h x
    exact c.injective ((h x).trans (hfix x).symm)
  · intro h x
    rw [AlgEquiv.mul_apply,h x,hfix]

/-- No clipping correction is needed even when the two pieces have
different orders. Each selected ratio of order to envelope is one. -/
theorem clipping_zero (a b : ℝ) :
    a*b + a*b/2*(a/a-b/b)^2 = a*b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  simp [div_self ha,div_self hb]

theorem selected_average [IsGalois F E] (hF : Module.finrank ℚ F = 2) (x : ℝ) :
    (∑ _g : Gal(E/F), x)/(Module.finrank ℚ E:ℝ) = x/2 := by
  have h : 2*(Fintype.card Gal(E/F):ℝ) = Module.finrank ℚ E := by
    exact_mod_cast selected_count (E:=E) hF
  rw [sum_const,card_univ,nsmul_eq_mul,
    div_eq_iff (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=E)).ne'),← h]
  ring
end selection

variable {K : Type} [Field K] [NumberField K] {r q : K} {n : ℕ}

def mark (τ : Gal((point r q)/(base r))) := τ.symm (generator r q)

theorem mark_eval (τ : Gal((point r q)/(base r))) :
    τ (mark τ) = generator r q := τ.apply_symm_apply _

def markCount (r q x y : K) :=
  (univ.filter (fun τ : Gal((point r q)/(base r)) =>
    x * algebraMap (point r q) K (mark τ) = y)).card

theorem mark_count (h : MarkedStable r q) (x y : K) (hxy : x ≠ 0 ∨ y ≠ 0) :
    2*markCount r q x y ≤ Fintype.card Gal((point r q)/(base r)) := by
  refine le_trans (Nat.mul_le_mul_left 2 (le_of_eq ?_)) (h x y hxy)
  unfold markCount
  refine card_bij' (fun g _ => g.symm) (fun g _ => g.symm) ?_ ?_ ?_ ?_
  · intro g hg
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hg).2⟩
  · intro g hg
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hg).2⟩
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

/-- The full mass condition, combining all positive flags with the
selected marked orbit. Each inverse-image mark has mass R/[E:ℚ]. -/
theorem full_stability (F : Mixed.Frame n) (hr : r^2 = 3)
    (hf : FlagStable F hr) (hm : MarkedStable r q) (x y : K) (hxy : x ≠ 0 ∨ y ≠ 0) :
    (∑ v with incident (embed hr) sq_root x y (F.index v), F.μ v * F.w v) +
      (79/50)*(markCount r q x y:ℝ)/(Module.finrank ℚ (point r q):ℝ) <
      ((∑ v, F.μ v * F.w v) +
        (79/50)*(Fintype.card Gal((point r q)/(base r)):ℝ)/(Module.finrank ℚ (point r q):ℝ))/2 := by
  have hc : 2*(markCount r q x y:ℝ) ≤ (Fintype.card Gal((point r q)/(base r)):ℝ) := by
    exact_mod_cast mark_count hm x y hxy
  have hd := div_le_div_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ)
    (Module.finrank ℚ (point r q)))
  simp only [div_eq_mul_inv] at hd ⊢
  linarith only [hf x y hxy,hd]

end
end Erdos137.Relative
#print axioms Erdos137.Relative.full_stability
