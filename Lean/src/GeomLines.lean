import GeomFrame
import JSP300.PointRank

namespace Erdos137.Relative
open Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open NumberField Real Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {r q ζ : K} {n : ℕ}

/-- Test a line against the actual twelve quadratic flags in the splitting field. -/
def FlagStable (F : Mixed.Frame n) (hr : r^2 = 3) : Prop :=
  ∀ x y : K, x ≠ 0 ∨ y ≠ 0 →
    (∑ v with incident (embed hr) sq_root x y (F.index v), F.μ v * F.w v)
      < (∑ v, F.μ v * F.w v)/2

theorem flag_stable (F : Mixed.Frame n) (hF : F.Stable)
    (hr : r^2 = 3) (hz : ζ^2-r*ζ+1=0) : FlagStable F hr := by
  intro x y hxy
  have hζ := Directions.primitive (by norm_num) (by norm_num) hr hz
  have hζ' : ζ^2-embed hr root*ζ+1=0 := by rw [embed_root]; exact hz
  by_cases hex : ∃ j : Fin 12, incident (embed hr) sq_root x y j
  · obtain ⟨j,hj⟩ := hex
    have he (v : Fin F.count) :
        incident (embed hr) sq_root x y (F.index v) ↔ F.index v = j :=
      ⟨fun hv => unique_direction (embed hr) sq_root hζ hζ' hxy hv hj,
        fun hv => by rw [hv]; exact hj⟩
    have hs : univ.filter (fun v => incident (embed hr) sq_root x y (F.index v)) =
        univ.filter (fun v => F.index v = j) := by ext v; simp [he]
    rw [hs]
    exact hF j
  · have hn (j : Fin 12) : ¬ incident (embed hr) sq_root x y j :=
      fun h => hex ⟨j,h⟩
    simp only [hn,filter_false,sum_empty]
    refine lt_of_le_of_lt ?_ (hF 0)
    apply sum_nonneg
    intro v _
    have hp := Mixed.prime_support n _ (F.supported v)
    have hw : 0 ≤ Mixed.weight (F.below v) (n.factorization (F.below v)) :=
      mul_nonneg ((show (0:ℝ) ≤ 11/50 by norm_num).trans (Mixed.factor_bounds _ _).1)
        (Mixed.proximity_nonneg _ _)
    exact mul_nonneg (F.nonneg v)
      (mul_nonneg hw (log_nonneg (by exact_mod_cast hp.one_lt.le)))

/-- The selected automorphisms give distinct conjugates of the generator. -/
theorem marked_injective (r q : K) :
    Function.Injective (fun τ : Gal((point r q)/(base r)) => τ (generator r q)) := by
  intro σ τ he
  have h : σ.toAlgHom = τ.toAlgHom := by
    apply IntermediateField.adjoin_algHom_ext (base r)
    intro x hx
    have : x = q := hx
    subst x
    exact he
  exact AlgEquiv.ext fun x => DFunLike.congr_fun h x

def MarkedStable (r q : K) : Prop :=
  ∀ x y : K, x ≠ 0 ∨ y ≠ 0 →
    2 * (univ.filter (fun τ : Gal((point r q)/(base r)) =>
      x * algebraMap (point r q) K (τ (generator r q)) = y)).card ≤
        Fintype.card Gal((point r q)/(base r))

theorem marked_stable [IsGalois (base r) (point r q)]
    (hk : 2 ≤ Module.finrank (base r) (point r q)) : MarkedStable r q := by
  intro x y hxy
  have hc : 2 ≤ Fintype.card Gal((point r q)/(base r)) := by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
    exact hk
  refine le_trans (Nat.mul_le_mul_left 2 (show _ ≤ 1 from card_le_one.mpr ?_)) hc
  intro σ hσ τ hτ
  have hs := (mem_filter.mp hσ).2
  have ht := (mem_filter.mp hτ).2
  have hx : x ≠ 0 := by
    intro hx
    rw [hx,zero_mul] at hs
    exact (hxy.resolve_left (not_not.mpr hx)) hs.symm
  exact marked_injective r q ((algebraMap (point r q) K).injective
    (mul_left_cancel₀ hx (hs.trans ht.symm)))

end
end Erdos137.Relative

#print axioms Erdos137.Relative.flag_stable
#print axioms Erdos137.Relative.marked_stable
