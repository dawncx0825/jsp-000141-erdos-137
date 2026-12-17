import CoverRows
import QuadraticInput

namespace Erdos364.CoverField
open NumberField Quadratic OAI.NumberTheory.Transcendence.Arith Stability Real
open scoped Matrix
noncomputable section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] {n : ℕ} {r : 𝓞 F}

def orderMap (hr : r^2 = 3) : O →+* 𝓞 F :=
  Zsqrtd.lift ⟨r, by rw [← sq,hr]; norm_num⟩

omit [NumberField F] [NumberField E] in
lemma order_sq (hr : r^2 = 3) : (algebraMap F E (r:F))^2 = 3 := by
  change (algebraMap F E (algebraMap (𝓞 F) F r))^2 = 3
  rw [← map_pow,← map_pow,hr,map_ofNat,map_ofNat]

lemma order_map (hr : r^2 = 3) (x : O) :
    algebraMap F E (orderMap hr x : F) = embed (order_sq (E:=E) hr) x := by
  change algebraMap F E (algebraMap (𝓞 F) F ((x.re:𝓞 F)+x.im*r)) = _
  rw [map_add,map_intCast,map_mul,map_intCast,map_add,map_mul,map_intCast,map_intCast]
  rfl

def flagMatrix (hr : r^2 = 3) (j : Fin 12) : Matrix (Fin 2) (Fin 2) (𝓞 F) :=
  !![orderMap hr (basis j).x,orderMap hr (basis j).y;
    orderMap hr (basis j).u,orderMap hr (basis j).v]

omit [NumberField F] in
lemma flagMatrix_det (hr : r^2 = 3) (j : Fin 12) : (flagMatrix hr j).det = 1 := by
  rw [Matrix.det_fin_two]
  change orderMap hr (basis j).x * orderMap hr (basis j).v -
    orderMap hr (basis j).y * orderMap hr (basis j).u = 1
  rw [← map_mul,← map_mul,← map_sub,(basis j).det,map_one]

def localFlag (h : Triple n) (r : 𝓞 F) (hr : r^2 = 3) (q : E)
    (i : FinitePlace E → Fin 12) (v : FinPlace E) : Relative.Flag F where
  mat := if v.resPrime.val ∣ n then flagMatrix hr (i v.mathlib)
    else if v.mathlib q ≤ 1 then 1 else !![0,1;-1,0]
  det := by
    split
    · exact flagMatrix_det _ _
    · split
      · exact Matrix.det_one
      · simp [Matrix.det_fin_two]
  w := localW n v.resPrime
  c := localC n v.resPrime
  d := localD n v.resPrime
  w_nonneg := localW_nonneg h _
  c_nonneg := localC_nonneg h _
  d_le := localD_le n _

variable (h : Triple n) (hr : r^2 = 3) (q : E) (i : FinitePlace E → Fin 12)
  (v : FinPlace E)

omit [Algebra F E] in
theorem localFlag_active (hv : v.mathlib ∈ active E n h.big) :
    (localFlag h r hr q i v).mat = flagMatrix hr (i v.mathlib) :=
  by simp only [localFlag,ite_eq_left ((active_iff_dvd h v).mp hv)]

omit [Algebra F E] in
theorem localFlag_weight (hv : v.mathlib ∈ active E n h.big) :
    v.place.weight * (localFlag h r hr q i v).w = weight n v.mathlib := by
  have hd := (active_iff_dvd h v).mp hv
  have hn : n ≠ 0 := by have := h.big; omega
  rw [weight_eq (Nat.mem_primeFactors.mpr ⟨v.resPrime.prop,hd,hn⟩) (mathlib_above v),ell_mathlib]
  change v.place.weight * localW n v.resPrime = _
  rw [localW,ite_eq_left hd]
  ring

omit [Algebra F E] in
theorem localFlag_inactive (hv : v.mathlib ∉ active E n h.big) :
    (localFlag h r hr q i v).w = 0 ∧ (localFlag h r hr q i v).c = 0 := by
  have hd := mt (active_iff_dvd h v).mpr hv
  simp only [localFlag,localW,localC,ite_eq_right hd,and_self]

omit [Algebra F E] in
theorem localFlag_null (hv : v.mathlib ∉ active E n h.big) (hp : v.resPrime.val ≠ 3) :
    (localFlag h r hr q i v).Null := by
  have hd := mt (active_iff_dvd h v).mpr hv
  exact ⟨(localFlag_inactive h hr q i v hv).1,(localFlag_inactive h hr q i v hv).2,
    by simp only [localFlag,localD,ite_eq_right hd,ite_eq_right hp]⟩

theorem localFlag_alpha (hv : v.mathlib ∈ active E n h.big)
    (hu : (algebraMap F E (r:F))^2 = 3) :
    (localFlag h r hr q i v).α E 0 = embed hu (basis (i v.mathlib)).x ∧
    (localFlag h r hr q i v).α E 1 = embed hu (basis (i v.mathlib)).y := by
  unfold Relative.Flag.α
  rw [localFlag_active h hr q i v hv]
  exact ⟨order_map hr _,order_map hr _⟩

theorem localFlag_beta (hv : v.mathlib ∈ active E n h.big)
    (hu : (algebraMap F E (r:F))^2 = 3) :
    (localFlag h r hr q i v).β E 0 = embed hu (basis (i v.mathlib)).u ∧
    (localFlag h r hr q i v).β E 1 = embed hu (basis (i v.mathlib)).v := by
  unfold Relative.Flag.β
  rw [localFlag_active h hr q i v hv]
  exact ⟨order_map hr _,order_map hr _⟩

omit [Algebra F E] in
theorem localFlag_finite :
    {v : FinPlace E | ¬(localFlag h r hr q i v).Null}.Finite := by
  classical
  let s := active E n h.big ∪ above E 3
  let e : FinitePlace E ≃ FinPlace E := FinitePlace.equivHeightOneSpectrum
  refine ((s.finite_toSet).image e).subset ?_
  intro v hv
  refine ⟨v.mathlib,?_,e.apply_symm_apply v⟩
  change v.mathlib ∈ s
  apply Finset.mem_union.mpr
  by_cases ha : v.mathlib ∈ active E n h.big
  · exact Or.inl ha
  have hp : v.resPrime.val = 3 := by
    by_contra hp
    exact hv (localFlag_null h hr q i v ha hp)
  exact Or.inr (by rw [← hp]; exact mathlib_above v)

end
end Erdos364.CoverField
