import JSP300.Jet
import JSP300.Proximity

namespace Erdos364.Jet
open IsUltrametricDist

variable {K L : Type*} [NormedField K] [NormedField L]
  [IsUltrametricDist K] [IsUltrametricDist L]
  {J : Jet K L} {x y r ζ z : K} {σ : ℝ}

/-- A unit-ball element with a fixed allowed loss in its first derivative. -/
def Controlled (J : Jet K L) (σ : ℝ) (x : K) : Prop :=
  ‖x‖ ≤ 1 ∧ ‖J.D x‖ * σ ≤ 1

omit [IsUltrametricDist K] [IsUltrametricDist L] in
theorem Good.controlled (hx : J.Good x) (hs' : σ ≤ 1) : J.Controlled σ x := by
  have hd := hx.2
  rw [sub_zero] at hd
  exact ⟨hx.1,(mul_le_of_le_one_right (norm_nonneg _) hs').trans hd⟩

omit [IsUltrametricDist K] in
private lemma cap_add {a b : L} (hs : 0 < σ)
    (ha : ‖a‖ * σ ≤ 1) (hb : ‖b‖ * σ ≤ 1) : ‖a+b‖ * σ ≤ 1 := by
  apply (mul_le_mul_of_nonneg_right (norm_add_le_max a b) hs.le).trans
  rw [max_mul_of_nonneg _ _ hs.le]
  exact max_le ha hb

theorem Controlled.add (hx : J.Controlled σ x) (hy : J.Controlled σ y)
    (hs : 0 < σ) (hs' : σ ≤ 1) : J.Controlled σ (x+y) := by
  have he := (J.add x y).trans (max_le hx.1 hy.1)
  have h := (mul_le_of_le_one_right (norm_nonneg _) hs').trans he
  exact ⟨plus hx.1 hy.1,by simpa only [sub_add_cancel] using cap_add hs (cap_add hs h hy.2) hx.2⟩

omit [IsUltrametricDist K] in
theorem Controlled.neg (hx : J.Controlled σ x)
    (hs : 0 < σ) (hs' : σ ≤ 1) : J.Controlled σ (-x) := by
  have hn : ‖-x‖ ≤ 1 := by rw [norm_neg]; exact hx.1
  have he := (J.add (-x) x).trans (max_le hn hx.1)
  rw [neg_add_cancel,J.D_zero] at he
  have h := (mul_le_of_le_one_right (norm_nonneg _) hs').trans he
  exact ⟨hn,by simpa only [sub_add_cancel,zero_sub,norm_neg] using cap_add hs h hx.2⟩

theorem Controlled.sub (hx : J.Controlled σ x) (hy : J.Controlled σ y)
    (hs : 0 < σ) (hs' : σ ≤ 1) : J.Controlled σ (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add (hy.neg hs hs') hs hs'

omit [IsUltrametricDist K] [IsUltrametricDist L] in
private lemma cap_error (J : Jet K L) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hs' : σ ≤ 1) :
    ‖J.D (x*y)-J.f x*J.D y-J.f y*J.D x‖ * σ ≤ 1 := by
  have h := J.mul x y
  rw [← norm_mul] at h
  exact (mul_le_of_le_one_right (norm_nonneg _) hs').trans (h.trans (mul_bound hx hy))

omit [IsUltrametricDist K] [IsUltrametricDist L] in
private lemma cap_term (hx : ‖x‖ ≤ 1) (hy : J.Controlled σ y) :
    ‖J.f x * J.D y‖ * σ ≤ 1 := by
  rw [norm_mul,J.iso,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hy.2 (norm_nonneg _)).trans (by rwa [mul_one])

omit [IsUltrametricDist K] in
theorem Controlled.mul (hx : J.Controlled σ x) (hy : J.Controlled σ y)
    (hs : 0 < σ) (hs' : σ ≤ 1) : J.Controlled σ (x*y) := by
  have h := J.cap_error hx.1 hy.1 hs'
  refine ⟨mul_bound hx.1 hy.1,?_⟩
  simpa only [sub_add_cancel] using
    cap_add hs (cap_add hs h (cap_term hy.1 hx)) (cap_term hx.1 hy)

omit [IsUltrametricDist K] in
theorem Controlled.div_unit (hx : J.Controlled σ x) (hy : J.Controlled σ y)
    (hu : ‖y‖ = 1) (hs : 0 < σ) (hs' : σ ≤ 1) : J.Controlled σ (x/y) := by
  have hy0 : y ≠ 0 := by intro h; simp [h] at hu
  have hn : ‖x/y‖ ≤ 1 := by rw [norm_div,hu,div_one]; exact hx.1
  have he := J.cap_error hn hy.1 hs'
  rw [div_mul_cancel₀ _ hy0] at he
  have h1 := cap_add hs he (cap_term hn hy)
  have h2 := cap_add hs h1 (show ‖-J.D x‖ * σ ≤ 1 by rw [norm_neg]; exact hx.2)
  have h3 : ‖-(J.f y * J.D (x/y))‖ * σ ≤ 1 := by
    convert h2 using 3
    ring
  rw [norm_neg,norm_mul,J.iso,hu,one_mul] at h3
  exact ⟨hn,h3⟩

/-- The split matrix has unit determinant at all finite places. -/
theorem inactive_coords (hr : r^2 = 3) (hq : ζ^2-r*ζ+1 = 0) (hz : ‖z‖ = 1) :
    let X := z+1
    let Y := ζ*z+(r-ζ)
    ‖X‖ ≤ 1 ∧ ‖Y‖ ≤ 1 ∧ (‖X‖ = 1 ∨ ‖Y‖ = 1) := by
  intro X Y
  have h3 : ‖(3:K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 3
  rw [← hr,norm_pow] at h3
  have hroot : ‖r‖ ≤ 1 := by nlinarith
  have h4 : ζ^4-ζ^2+1 = 0 := by
    linear_combination (ζ^2+r*ζ+1)*hq + ζ^2*hr
  have h6 : ζ^6 = -1 := by linear_combination (ζ^2+1)*h4
  have hζ : ‖ζ‖ = 1 :=
    Directions.unit_norm (n:=12) (by decide) (by rw [show 12=6*2 by rfl,pow_mul,h6]; norm_num)
  have hdet : (r-2*ζ)^2 = -1 := by linear_combination hr+4*hq
  have hu : ‖r-2*ζ‖ = 1 :=
    Directions.unit_norm (n:=4) (by decide) (by rw [show 4=2*2 by rfl,pow_mul,hdet]; norm_num)
  have hX : ‖X‖ ≤ 1 := plus hz.le norm_one.le
  have hY : ‖Y‖ ≤ 1 := by
    unfold Y
    rw [sub_eq_add_neg]
    exact plus (mul_bound hζ.le hz.le) (plus hroot (by rw [norm_neg,hζ]))
  have he : Y + -(ζ*X) = r-2*ζ := by unfold X Y; ring
  have hmax := norm_add_le_max Y (-(ζ*X))
  rw [he,hu,norm_neg,norm_mul,hζ,one_mul] at hmax
  refine ⟨hX,hY,?_⟩
  rcases le_max_iff.mp hmax with h|h
  · exact Or.inr (le_antisymm hY h)
  · exact Or.inl (le_antisymm hX h)

/-- The first coordinate wins a tie. This choice only uses the norm. -/
noncomputable def inactiveRatio (r ζ z : K) : K :=
  if ‖z+1‖ = 1 then (ζ*z+(r-ζ))/(z+1) else (z+1)/(ζ*z+(r-ζ))

theorem inactive_ratio (hr : r^2 = 3) (hq : ζ^2-r*ζ+1 = 0) (hz : ‖z‖ = 1)
    (hs : 0 < σ) (hs' : σ ≤ 1) (gr : J.Good r) (gζ : J.Good ζ)
    (hd : ‖J.D z‖*σ ≤ 1) :
    ‖inactiveRatio r ζ z‖ ≤ 1 ∧ ‖J.D (inactiveRatio r ζ z)‖*σ ≤ 1 := by
  have h := inactive_coords hr hq hz
  have hz' : J.Controlled σ z := ⟨hz.le,hd⟩
  have ht := gζ.controlled hs'
  have hX := hz'.add (J.good_one.controlled hs') hs hs'
  have hY := (ht.mul hz' hs hs').add ((gr.controlled hs').sub ht hs hs') hs hs'
  unfold inactiveRatio
  split
  · rename_i h1
    exact hY.div_unit hX h1 hs hs'
  · rename_i h1
    exact hX.div_unit hY (h.2.2.resolve_left h1) hs hs'

end Erdos364.Jet
