import JSP300.PointNorm
import JSP300.CoverFieldPointLower

namespace Erdos364.Quadratic
open NumberField Real Finset Directions Stability
open scoped ComplexConjugate
noncomputable section

theorem flag_form (i : ℕ) :
    let F := flag sq_root i
    F.x^2-root*F.x*F.y+F.y^2 = (2+root)^i := by
  induction i with
  | zero =>
    simp only [flag,Directions.base,pow_zero]
    linear_combination -sq_root
  | succ i ih =>
    change (flag sq_root i).x^2-root*(flag sq_root i).x*(flag sq_root i).y+
      (flag sq_root i).y^2 = _ at ih
    rw [pow_succ,← ih]
    simp only [flag,turn]
    ring

variable {E : Type*} [Field E] [NumberField E] {r : E}

omit [NumberField E] in
theorem plus_unit (hr : r^2=3) : (2+r)*(2-r) = 1 := by linear_combination -hr

theorem plus_finite (hr : r^2=3) (v : FinitePlace E) : v (2+r) = 1 := by
  have h2 : IsIntegral ℤ (2:E) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=E) 2)
  have h3 : IsIntegral ℤ (3:E) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=E) 3)
  have h : IsIntegral ℤ r := IsIntegral.of_pow (n:=2) (by decide) (by rwa [hr])
  have hle := finite_integral v (h2.add h)
  have hle' := finite_integral v (h2.sub h)
  have hx : 0 ≤ v (2+r) := v.val.nonneg _
  refine le_antisymm hle ?_
  calc
    _ = v (2+r)*v (2-r) := by rw [← map_mul,plus_unit hr,map_one]
    _ ≤ _ := mul_le_of_le_one_right hx hle'

theorem plus_arch (hr : r^2=3) : arch (2+r) = 0 := by
  have hne := left_ne_zero_of_mul_eq_one (plus_unit hr)
  rw [← product_log hne ∅]
  · simp
  · exact fun v hv => False.elim (mem_places.mp hv (plus_finite hr v))

def flagLog (r : E) (i : Fin 12) (v : InfinitePlace E) :=
  (log 2 + i.val*log (v (2+r)))/2

theorem mean_flagLog (hr : r^2=3) (i : Fin 12) :
    (∑ v : InfinitePlace E, (v.mult:ℝ)*flagLog r i v)/degree E = log 2/2 := by
  have haux (v : InfinitePlace E) :
      (v.mult:ℝ)*flagLog r i v = (v.mult:ℝ)*(log 2/2)+
        (i.val:ℝ)/2*((v.mult:ℝ)*log (v (2+r))) := by unfold flagLog; ring
  simp_rw [haux]
  rw [sum_add_distrib,← sum_mul,← mul_sum,← Nat.cast_sum,InfinitePlace.sum_mult_eq]
  change (degree E*(log 2/2)+(i.val:ℝ)/2*arch (2+r))/degree E = _
  rw [plus_arch hr,mul_zero,add_zero,mul_div_cancel_left₀ _ deg_pos.ne']

omit [NumberField E] in
lemma real_embed (hr : r^2=3) (σ : E →+* ℂ) (x : O) :
    conj (σ (embed hr x)) = σ (embed hr x) := by
  have hh : (σ r)^2 = 3 := by rw [← map_pow,hr,map_ofNat]
  rw [embed_eq,map_add,map_mul,map_add,map_mul,CoverField.real_sqrt_three hh]
  simp

omit [NumberField E] in
theorem flag_norm (hr : r^2=3) (σ : E →+* ℂ) {ζ : ℂ} (hz : ζ^2-σ r*ζ+1=0)
    (i : Fin 12) :
    let x := σ (embed hr (basis i).x)
    let y := σ (embed hr (basis i).y)
    ‖y-(σ r-ζ)*x‖^2+‖ζ*x-y‖^2 = 2*‖σ (2+r)‖^i.val := by
  intro x y
  have hh : (σ r)^2 = 3 := by rw [← map_pow,hr,map_ofNat]
  have hrot : (2*ζ-σ r)^2 = -1 := by linear_combination hh+4*hz
  have hc : conj ζ = σ r-ζ := by
    have hi : conj (2*ζ-σ r) = -(2*ζ-σ r) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hrot.trans Complex.I_sq.symm) with h|h <;>
        rw [h] <;> simp
    rw [map_sub,map_mul,map_ofNat,CoverField.real_sqrt_three hh] at hi
    linear_combination hi/2
  have hconj : conj (y-ζ*x) = y-(σ r-ζ)*x := by
    rw [map_sub,map_mul,hc]
    unfold x y
    rw [real_embed,real_embed]
  have he : x^2-σ r*x*y+y^2 = (σ (2+r))^i.val := by
    have h := congrArg (σ.comp (embed hr)) (flag_form i.val)
    simp only [RingHom.comp_apply,map_pow,map_add,map_sub,map_mul,map_ofNat,embed_root] at h
    rw [map_add,map_ofNat]
    exact h
  have hf : (y-(σ r-ζ)*x)*(y-ζ*x) = (σ (2+r))^i.val := by
    linear_combination he - x^2*hz
  rw [← hconj] at hf ⊢
  have h := congrArg norm hf
  rw [norm_mul,Complex.norm_conj,norm_pow] at h
  rw [Complex.norm_conj,norm_sub_rev (ζ*x) y]
  nlinarith only [h]

end
end Erdos364.Quadratic
