import JSP300.QuadraticFlag
import JSP300.PrimeScore

namespace Erdos364.Stability
open NumberField Real Finset Erdos364.Quadratic Erdos364.Directions
noncomputable section

variable {K : Type*} [Field K] [NumberField K]
  {n p : ℕ} {z r ζ I : K} {v : FinitePlace K}

def LocalFit (v : FinitePlace K) (L : Type) [NormedField L] (hr : r^2=3)
    (z ζ : K) (n p : ℕ) (i : Fin 12) : Prop :=
  letI : NormedField K := v.val.toNormedField
  Fit L hr z ζ n p i

def LocalInactive (v : FinitePlace K) (L : Type) [NormedField L]
    (r z ζ : K) (p : ℕ) : Prop :=
  letI : NormedField K := v.val.toNormedField
  let s := Jet.inactiveRatio r ζ z
  ‖s‖ ≤ 1 ∧ ∀ J : Jet K L, J.Good r →
    ‖J.D s‖*(if p=3 then ‖r‖ else 1) ≤ 1

theorem inactive_place (L : Type) [NormedField L] [IsUltrametricDist L]
    (h : Triple n) (hp : p.Prime) (hpn : ¬p ∣ n) (hv : v ∈ above K p)
    (hr : r^2 = 3) (hz : ζ^2-r*ζ+1 = 0) (hi : I^2 = -1)
    (he : z^12-1=2*I*n*z^6) :
    LocalInactive v L r z ζ p := by
  let : NormedField K := v.val.toNormedField
  let : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (FinitePlace.add_le v)
  have hsmall : ‖(p:K)‖ < 1 := at_prime hp hv
  have hunit : ‖z‖ = 1 := (finite_cover v hi he).1
  refine ⟨?_,fun J hg => (Jet.inactive_estimate h hp hsmall hpn hr hg hz hi he).2⟩
  obtain ⟨hx,hy,hu⟩ := Jet.inactive_coords hr hz hunit
  unfold Jet.inactiveRatio
  split
  · rename_i he'; rw [norm_div,he',div_one]; exact hy
  · rename_i he'; rw [norm_div,hu.resolve_left he',div_one]; exact hx

variable (L : FinitePlace K → Type) [∀ v, NormedField (L v)]
  [∀ v, IsUltrametricDist (L v)]

theorem choose_active (h : Triple n)
    (hr : r^2 = 3) (hz : ζ^2-r*ζ+1 = 0) (hi : I^2 = -1)
    (he : z^12-1=2*I*n*z^6) :
    ∃ i : FinitePlace K → Fin 12, Fitted z ζ n i ∧
      ∀ p ∈ n.primeFactors, ∀ v ∈ above K p, LocalFit v (L v) hr z ζ n p (i v) := by
  have hζ := primitive (by norm_num) (by norm_num) hr hz
  obtain ⟨j,hj⟩ := fitted_exists hζ hi he
  have aux (v : FinitePlace K) : ∃ k : Fin 12, v (z-ζ^k.val)*v 6 ≤ v n ∧
      ∀ p ∈ n.primeFactors, v ∈ above K p → LocalFit v (L v) hr z ζ n p k := by
    by_cases hv : v ∈ active K n h.big
    · obtain ⟨p,hp,hvp⟩ := active_above h hv
      obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
      let : NormedField K := v.val.toNormedField
      let : IsUltrametricDist K :=
        IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (FinitePlace.add_le v)
      obtain ⟨k,hk,hfit⟩ := Quadratic.active (L v) hr hz hi h hpr (at_prime hpr hvp) hd he
      refine ⟨k,hk,?_⟩
      intro q hq hvq
      rwa [prime_unique (Nat.mem_primeFactors.mp hq).1 hpr hvq hvp]
    · exact ⟨j v,hj v,fun _ hp hvp => False.elim (hv (above_active h hp hvp))⟩
  choose i hi' hfit using aux
  exact ⟨i,hi',fun p hp v hv => hfit v p hp hv⟩

theorem ready (h : Triple n) (hl : 27.4 ≤ log n)
    (hr : r^2 = 3) (hz : ζ^2-r*ζ+1 = 0) (hi : I^2 = -1)
    (he : z^12-1=2*I*n*z^6) :
    ∃ i : FinitePlace K → Fin 12, Fitted z ζ n i ∧
      (∀ p ∈ n.primeFactors, ∀ v ∈ above K p, LocalFit v (L v) hr z ζ n p (i v)) ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ n → ∀ v ∈ above K p, LocalInactive v (L v) r z ζ p) ∧
      (∑ v ∈ active K n h.big, weight n v) ≤ 2/√3*log n ∧
      9.69 < rho (active K n h.big) (weight n) i ∧
      earnings K n = Score.total n := by
  obtain ⟨i,hfit,hactive⟩ := choose_active L h hr hz hi he
  have hζ := primitive (by norm_num) (by norm_num) hr hz
  have hw := fun v (hv : v ∈ active K n h.big) => stable_weight h hv
  exact ⟨i,hfit,hactive,fun _ hp hpn v hv => inactive_place (L v) h hp hpn hv hr hz hi he,
    (weight_bounds h hw).2,stability h hl hζ hi he hfit hw,earnings_eq K h⟩

end
end Erdos364.Stability
