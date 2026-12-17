import JSP300.CoverFieldDescent

namespace Erdos364.CoverField
open NumberField Quadratic Stability
noncomputable section

variable {E K : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
  {u q : E} {r ζ z I : K} {n p : ℕ}

omit [NumberField K] in
lemma flag_coefficients (hr : r^2 = 3) {a b X Y Q : K} (i : Fin 12) (hc : X*Q = Y)
    (hx : X = a*embed hr (basis i).x + b*embed hr (basis i).u)
    (hy : Y = a*embed hr (basis i).y + b*embed hr (basis i).v) :
    X*flagHot hr Q i = a ∧ X*flagError hr Q i = b := by
  let f := embed hr
  let F := basis i
  have hdet : f F.x*f F.v-f F.y*f F.u = 1 := by
    rw [← map_mul,← map_mul,← map_sub,F.det,map_one]
  constructor
  · unfold flagHot
    rw [mul_sub,← mul_assoc X Q,hc,hx,hy]
    linear_combination a*hdet
  · unfold flagError
    rw [mul_sub,← mul_assoc X Q,hc,hx,hy]
    linear_combination b*hdet

theorem projected_estimate (L : Type) [NormedField L] [IsUltrametricDist L]
    (h : Triple n) (hu : u^2 = 3) (hr : r^2 = 3)
    (hz : ζ^2-r*ζ+1 = 0) (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hur : algebraMap E K u = r) (hq : algebraMap E K q = Orbit.coord r ζ z)
    {w : FinitePlace K} {i : Fin 12} (hpn : p ∈ n.primeFactors) (hw : w ∈ above K p)
    (hfit : projected hu q n (below E w) i) :
    letI : NormedField K := w.val.toNormedField
    let s := algebraMap E K (flagRatio hu q i)
    ‖s‖ ≤ ‖(n:K)/6‖ ∧ ∀ J : Jet K L, J.Good r → ‖J.D s‖*Jet.loss r p ≤ ‖(n:K)/6‖ := by
  let : NormedField K := w.val.toNormedField
  obtain ⟨a,b,hx,hy,_,hb,hj⟩ := projected_fit L h hu hr hz hi he hur hq hpn hw hfit
  have hd := Orbit.denom (Orbit.off_target hi (by have := h.big; omega) he)
  have hc : (z+1)*Orbit.coord r ζ z = ζ*z+(r-ζ) := by
    unfold Orbit.coord
    rw [mul_div_cancel₀ _ hd]
    ring
  obtain ⟨ha',hb'⟩ := flag_coefficients hr i hc hx hy
  have hs : algebraMap E K (flagRatio hu q i) = b/a := by
    rw [flagRatio_map hu hr hur,hq,← ha',← hb',mul_div_mul_left _ _ hd]
    rfl
  dsimp only
  rw [hs]
  exact ⟨hb,hj⟩

theorem projected_inactive (L : Type) [NormedField L] [IsUltrametricDist L]
    (h : Triple n) (hp : p.Prime) (hpn : ¬p ∣ n)
    (hr : r^2 = 3) (hz : ζ^2-r*ζ+1 = 0) (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hq : algebraMap E K q = Orbit.coord r ζ z) {w : FinitePlace K} (hw : w ∈ above K p) :
    letI : NormedField K := w.val.toNormedField
    let s := algebraMap E K (if below E w q ≤ 1 then q else q⁻¹)
    ‖s‖ ≤ 1 ∧ ∀ J : Jet K L, J.Good r → ‖J.D s‖*(if p=3 then ‖r‖ else 1) ≤ 1 := by
  let : NormedField K := w.val.toNormedField
  dsimp only
  rw [← inactive_descends (by have := h.big; omega) hr hz hi he hq w]
  exact inactive_place L h hp hpn hw hr hz hi he

end
end Erdos364.CoverField
