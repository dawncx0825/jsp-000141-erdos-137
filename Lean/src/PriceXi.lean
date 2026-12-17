import PriceOrbit
import CoverEmbedding
namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Relative Erdos364.CoverField Erdos364.Relative
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets IsUltrametricDist
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] (v : FinPlace E)

omit [IsGalois ℚ E] in
theorem xi_norm (P : Prism v.resPrime E) (s k : ℕ) (hk : 0 < k)
    (τ : E →+* ℂ_[v.resPrime]) :
    ‖P.ev (s+k,τ) (P.xi s)‖ = (v.resPrime.val:ℝ)⁻¹ := by
  let p := v.resPrime
  have hp := norm_prime_lt p
  rw [P.xi_def,map_sub,map_natCast,
    P.teich_consistent (P.isTeich_teich ..) s k τ τ,P.ev_teich _ _ _ hp.le]
  have ht : ‖-((p.val:ℂ_[p])^(p.val^k))‖ < ‖(p.val:ℂ_[p])‖ := by
    have h0 := norm_pos_iff.mpr (show (p.val:ℂ_[p]) ≠ 0 by exact_mod_cast p.prop.ne_zero)
    simpa only [norm_neg,norm_pow,pow_one] using
      pow_lt_pow_right_of_lt_one₀ h0 hp (one_lt_pow₀ p.prop.one_lt hk.ne')
  rw [sub_eq_add_neg,norm_add_eq_max_of_norm_ne_norm ht.ne',max_eq_left ht.le,norm_prime]

theorem shift_sum (P : Prism v.resPrime E) (s k : ℕ) (hk : 0 < k) (h : Gal(E/ℚ)) :
    ∑ g, exactFee v P s k g h = log v.resPrime.val := by
  have hh (τ : E →+* ℂ_[v.resPrime]) (_ : τ ∈ univ) :
      ‖P.ev (s+k,slotMap v h) (P.eta (s,τ))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (P.ev_eta_ne (fun he => by
      have ht : s+k = s := congrArg Prod.fst he
      omega))
  have h1 := congrArg Real.log (xi_norm v P s k hk (slotMap v h))
  rw [P.xi_eq_prod,map_prod,norm_prod,Real.log_prod hh,Real.log_inv,
    ← Equiv.sum_comp (slotEquiv v)] at h1
  rw [← neg_neg (log (v.resPrime.val:ℝ)),← h1,← sum_neg_distrib]
  rfl

theorem shift_weighted (k : ℕ) (h : Gal(E/ℚ)) (f : Gal(E/ℚ) → ℝ) :
    ∑ g, shiftFee v k g h * f g =
      log v.resPrime.val / v.e * ∑ σ : inertia v.asIdeal, f (((arith v)^k * σ.val)⁻¹ * h) := by
  simp only [shiftFee,ite_mul,zero_mul,← sum_filter,mul_sum]
  symm
  apply sum_bij (fun σ _ => ((arith v)^k * σ.val)⁻¹ * h)
  · intro σ _
    rw [mem_filter,inOrbit,mul_inv_rev _ h,inv_inv]
    rw [mul_inv_cancel_left,inv_mul_cancel_left]
    exact ⟨mem_univ _,σ.property⟩
  · intro σ _ τ _ he
    exact Subtype.ext (mul_left_cancel (inv_injective (mul_right_cancel he)))
  · intro g hg
    refine ⟨⟨_,(mem_filter.mp hg).2⟩,mem_univ _,?_⟩
    simp [mul_inv_rev]
  · exact fun _ _ => rfl

theorem shift_all (k : ℕ) (h : Gal(E/ℚ)) :
    ∑ g, shiftFee v k g h = log v.resPrime.val := by
  have he : (v.e:ℝ) ≠ 0 := by exact_mod_cast v.e_pos.ne'
  simpa only [mul_one,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    inert_card,div_mul_cancel₀ _ he] using shift_weighted v k h (fun _ => 1)

theorem exact_shift (P : Prism v.resPrime E) {w : 𝓞 E} (hw : depth v.asIdeal w = 1)
    (s k : ℕ) (hk : 0 < k) (g h : Gal(E/ℚ)) :
    exactFee v P s k g h = shiftFee v k g h :=
  (sum_eq_sum_iff_of_le (fun i _ => shift_bound v P hw s k hk i h)).mp
    ((shift_sum v P s k hk h).trans (shift_all v k h).symm) g (mem_univ g)

end
end Erdos137.Price
#print axioms Erdos137.Price.exact_shift
