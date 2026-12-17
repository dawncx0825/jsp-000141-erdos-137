import JSP300.PointMetric
import JSP300.CoverFieldPointGalois
import JSP300.CoverFieldWeights

namespace Erdos364.CoverField
open Real NumberField ArchRoot Stability Quadratic Finset Score
noncomputable section

variable {E : Type*} [Field E] [NumberField E]

def avg (f : InfinitePlace E → ℝ) := (∑ v, (v.mult:ℝ)*f v)/degree E

theorem avg_le {f g : InfinitePlace E → ℝ} {t : ℝ} (h : ∀ v, f v ≤ g v + t) :
    avg f ≤ avg g + t := by
  have hc : (∑ v : InfinitePlace E, (v.mult:ℝ)*t) = degree E*t := by
    rw [← sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq]; rfl
  have he : (∑ v, (v.mult:ℝ)*f v) ≤ (∑ v, (v.mult:ℝ)*(g v+t)) :=
    sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (by positivity)
  simp_rw [mul_add] at he
  rw [sum_add_distrib,hc] at he
  unfold avg
  have hh := div_le_div_of_nonneg_right he (deg_pos (K:=E)).le
  rw [add_div,mul_div_cancel_left₀ _ deg_pos.ne'] at hh
  exact hh

variable {K : Type*} [Field K] [NumberField K] {r ζ z I q : K} {n : ℕ}

def jAt (hr : r^2=3) (ζ : K) (x : point r q) : ℝ :=
  avg (fun v => volumeCost (dataAt hr ζ x v).1)

def feeAt (hr : r^2=3) (ζ : K) (i : FinitePlace (point r q) → Fin 12)
    (x : point r q) (w : FinitePlace (point r q)) : ℝ :=
  avg (fun v => let d := dataAt hr ζ x v; flagCost d.1 (d.2 (i w)))

theorem point_metric (h : Triple n) (hl : 27.4 ≤ log n) (hr : r^2=3)
    (hζ : ζ^2-r*ζ+1=0) (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) (hI : I=2*ζ-r)
    (i : FinitePlace (point r (Orbit.coord r ζ z)) → Fin 12) :
    let q := Orbit.coord r ζ z
    let k := Module.finrank (base r) (point r q)
    MetricEstimate h k (rootAt r q) (generator r q) (jAt hr ζ) (feeAt hr ζ i) := by
  intro q k ε hε
  refine ⟨cutoff (shift (point r q)) ε,?_⟩
  intro x L hx hL hb
  have hm := local_metric h.big hl hr hζ hi he hI hε x hx hL hb
  constructor
  · have hh := avg_le (g:=fun _ : InfinitePlace (point r q) => 0)
      (t:=scaleLog k L (shift (point r q)) + 3*ε)
      (f:=fun v => volumeCost (dataAt hr ζ x v).1)
      (fun v => by rw [zero_add]; exact (hm v).1)
    have h0 : avg (fun _ : InfinitePlace (point r q) => 0) = 0 := by simp [avg]
    rw [h0,zero_add] at hh
    exact hh
  · intro w _
    rw [← mean_flagLog (rootAt_sq q hr) (i w)]
    exact avg_le (g:=flagLog (rootAt r q) (i w))
      (f:=fun v => flagCost (dataAt hr ζ x v).1 ((dataAt hr ζ x v).2 (i w)))
      (fun v => (hm v).2 (i w))

end
end Erdos364.CoverField
