import JSP300.CoverFieldPointLower
import JSP300.Conjugates

namespace Erdos364.CoverField
open scoped ComplexConjugate
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {r q ζ I z : K} {n : ℕ}

def generator (r q : K) : point r q :=
  ⟨q,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩

variable [Algebra (base r) ℂ]

/-- The fibre over a fixed embedding of the real quadratic base. -/
abbrev Fibre (r q : K) [Algebra (base r) ℂ] := point r q →ₐ[base r] ℂ

theorem fibre_card : Fintype.card (Fibre r q) = Module.finrank (base r) (point r q) :=
  AlgHom.card _ _ _

theorem generator_injective : Function.Injective (fun τ : Fibre r q => τ (generator r q)) := by
  intro τ σ h
  apply IntermediateField.adjoin_algHom_ext (base r)
  intro x hx
  have : x = q := hx
  subst x
  exact h

def conjugateEmbedding (hr : r^2 = 3) (τ : Fibre r q) : Fibre r q where
  toRingHom := (starRingEnd ℂ).comp τ.toRingHom
  commutes' x := by
    change conj (τ (algebraMap (base r) (point r q) x)) = _
    let g : K →ₐ[base r] ℂ := IsAlgClosed.lift
    rw [τ.commutes,← g.commutes x]
    exact base_real g.toRingHom hr x.property

theorem conjugate_involutive (hr : r^2 = 3) :
    Function.Involutive (conjugateEmbedding (q:=q) hr) := by
  intro τ
  ext x
  exact star_star (τ x)

def fibreConjugation (hr : r^2 = 3) : Equiv.Perm (Fibre r q) where
  toFun := conjugateEmbedding hr
  invFun := conjugateEmbedding hr
  left_inv := conjugate_involutive hr
  right_inv := conjugate_involutive hr

/-- The inverse of the coordinate transformation at a finite point. -/
def splitRatio (a b x : ℂ) : ℂ := (x-a+b)/(b-x)

lemma splitRatio_coord {a b w : ℂ} (hb : (2*b-a)^2 = -1) (hw : w^12 ≠ 1) :
    splitRatio a b (Orbit.coord a b w) = w := by
  have hn : 2*b-a ≠ 0 := by intro h; rw [h] at hb; norm_num at hb
  have hd := Orbit.denom hw
  unfold splitRatio
  rw [Orbit.coord_eq hw,sub_sub_cancel,div_eq_iff (div_ne_zero hn hd)]
  field_simp
  ring

lemma splitRatio_conjugate {a b : ℂ} (ha : a^2 = 3) (hb : (2*b-a)^2 = -1)
    (x : ℂ) : splitRatio a b (conj x) = (star (splitRatio a b x))⁻¹ := by
  have ha' := real_sqrt_three ha
  have h : conj (2*b-a) = -(2*b-a) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hb.trans Complex.I_sq.symm) with h|h <;> rw [h] <;> simp
  rw [map_sub,map_mul,map_ofNat,ha'] at h
  have hb' : conj b = a-b := by linear_combination h/2
  change _ = (conj (splitRatio a b x))⁻¹
  unfold splitRatio
  rw [map_div₀,map_add,map_sub,map_sub,inv_div,ha',hb',
    show a-b-conj x = -(conj x-a+b) by ring,
    show conj x-a+(a-b) = -(b-conj x) by ring,neg_div_neg_eq]

def fibreRoot (g : K →ₐ[base r] ℂ) (ζ : K) (τ : Fibre r q) : ℂ :=
  splitRatio (g r) (g ζ) (τ (generator r q))

lemma fibreRoot_star (hr : r^2 = 3) (hi : I^2 = -1) (hI : I = 2*ζ-r)
    (g : K →ₐ[base r] ℂ) (τ : Fibre r q) :
    fibreRoot g ζ (fibreConjugation hr τ) = (star (fibreRoot g ζ τ))⁻¹ := by
  apply splitRatio_conjugate
  · rw [← map_pow,hr,map_ofNat]
  · rw [← map_ofNat g 2,← map_mul,← map_sub,← hI,← map_pow,hi,map_neg,map_one]

lemma extend_fibre (τ : Fibre r q) (g : K →ₐ[base r] ℂ) :
    ∃ f : K →+* ℂ, f r = g r ∧ f q = τ (generator r q) := by
  let E := point r q
  let : Algebra E ℂ := τ.toRingHom.toAlgebra
  let f : K →ₐ[E] ℂ := IsAlgClosed.lift
  let a : base r := ⟨r,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have h (x : E) : f x = τ x := f.commutes x
  exact ⟨f.toRingHom,(h (algebraMap (base r) E a)).trans
    ((τ.commutes a).trans (g.commutes a).symm),h (generator r q)⟩

end
end Erdos364.CoverField
