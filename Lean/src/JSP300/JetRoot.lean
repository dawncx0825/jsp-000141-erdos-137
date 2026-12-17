import JSP300.Jet
import JSP300.Rescale

namespace Erdos364.Jet
open Polynomial Erdos364.Directions
variable {K L : Type*} [NormedField K] [NormedField L]
  [IsUltrametricDist K] [IsUltrametricDist L]
  {J : Jet K L} {x y : K}

theorem tracks_poly (hx : ‖x‖ ≤ 1) (P : (J.integral)[X]) :
    J.Tracks (eval x (P.map J.integral.subtype))
      (J.f (eval x (derivative (P.map J.integral.subtype))) * J.D x) := by
  induction P using Polynomial.induction_on with
  | C a =>
    simp only [map_C,eval_C,derivative_C,eval_zero,map_zero,zero_mul]
    exact a.property
  | add p q hp hq =>
    rw [Polynomial.map_add,derivative_add,eval_add,eval_add,map_add,add_mul]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,Polynomial.map_mul,map_X,derivative_mul,
      derivative_X,eval_mul,eval_X,eval_add,eval_mul,eval_X,mul_one,map_add,map_mul]
    have hy : J.Tracks x (J.D x) := ⟨hx,by simp⟩
    convert ih.mul hy using 1
    ring

/-- A simple integral root of a polynomial over the good subring has
integral first-order coefficient. -/
theorem good_root (hx : ‖x‖ ≤ 1) {Q : K[X]} (hQ : eval x Q = 0)
    (hder : ‖eval x (derivative Q)‖ = 1)
    (P : (J.integral)[X]) (hm : P.map J.integral.subtype = Q) : J.Good x := by
  have h := tracks_poly hx P
  rw [hm,hQ] at h
  have h0 : J.Good 0 := J.integral.zero_mem
  have hd := h.solve h0
  rw [norm_mul,J.iso,hder,one_mul] at hd
  exact ⟨hx,by rwa [sub_zero]⟩

theorem good_scaled {w t h I : K} (ht : J.Good t) (hh : J.Good h) (hi : J.Good I)
    (hw : ‖w‖ ≤ 1) (hroot : eval w (scaled t h I) = 0)
    (hd : ‖eval w (derivative (scaled t h I))‖ = 1) : J.Good w := by
  refine good_root hw hroot hd
    (scaled (⟨t,ht⟩ : J.integral) ⟨h,hh⟩ ⟨I,hi⟩) ?_
  simp [scaled,sixth]

omit [IsUltrametricDist K] in
theorem good_div_unit (hx : J.Good x) (hy : J.Good y) (hy' : ‖y‖ = 1) :
    J.Good (x/y) := by
  have hy0 : y ≠ 0 := by intro h; simp [h] at hy'
  have h1 : ‖x/y‖ ≤ 1 := by rw [norm_div,hy',div_one]; exact hx.1
  have ht : J.Tracks (x/y) (J.D (x/y)) := ⟨h1,by simp⟩
  have h := ht.mul hy
  rw [div_mul_cancel₀ _ hy0,mul_zero,zero_add] at h
  have hd := h.solve hx
  rw [norm_mul,J.iso,hy',one_mul] at hd
  exact ⟨h1,by rwa [sub_zero]⟩

end Erdos364.Jet
