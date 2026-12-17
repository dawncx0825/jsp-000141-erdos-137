import JSP300.StabilityPlaces

namespace Erdos364.Stability
open Real NumberField Finset Erdos364.Score
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {z I t : K} {n : ℕ}

lemma cover_ne (he : z^12-1 = 2*I*n*z^6) : z ≠ 0 := by
  intro hz
  rw [hz] at he
  norm_num at he

lemma wedge_ne (hn : 1 < n) (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6)
    (ht : t^12 = 1) : z-t ≠ 0 := by
  have hI : I ≠ 0 := by intro h; rw [h] at hi; norm_num at hi
  have hz := cover_ne he
  have hn' : (n:K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  intro heq
  have : 2*I*n*z^6 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hI) hn') (pow_ne_zero _ hz)
  apply this
  rw [← he,sub_eq_zero.mp heq,ht,sub_self]

/-- Both moduli and their reciprocals are bounded by M = exp(2h). -/
lemma modulus (v : InfinitePlace K) (hn : 1 < n)
    (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6) :
    exp (-2*h n) ≤ v z ∧ v z ≤ exp (2*h n) := by
  let : NormedField K := v.val.toNormedField
  have hI : ‖I‖ = 1 := Directions.unit_norm (n:=4) (by decide)
    (by rw [show 4=2*2 by rfl,pow_mul,hi]; norm_num)
  have hN : ‖I*n‖ = (n:ℝ) := by rw [norm_mul,hI,one_mul]; exact v.map_natCast n
  have hη : (z^6-I*n)^2 = 1-(n:K)^2 := by linear_combination he + (n:K)^2*hi
  have hn' : 1 ≤ n^2 := by exact Nat.one_le_pow _ _ (by omega)
  have hη' : ‖z^6-I*n‖ = √((n:ℝ)^2-1) := by
    rw [← sqrt_sq (norm_nonneg _),← norm_pow,hη,← neg_sub,norm_neg]
    have hcast : (n:K)^2-1 = ((n^2-1:ℕ):K) := by rw [Nat.cast_sub hn']; push_cast; rfl
    rw [hcast,show ‖((n^2-1:ℕ):K)‖ = ((n^2-1:ℕ):ℝ) from v.map_natCast _,
      Nat.cast_sub hn',Nat.cast_pow,Nat.cast_one]
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hM : exp (2*h n)^6 = (n:ℝ) + √((n:ℝ)^2-1) := by
    rw [← Real.exp_nat_mul]
    unfold h
    rw [show (↑(6:ℕ):ℝ)*(2*(log ((n:ℝ)+√((n:ℝ)^2-1))/12)) = log ((n:ℝ)+√((n:ℝ)^2-1)) by norm_num; ring,
      exp_log (by positivity)]
  have ht : ‖z^6‖ ≤ exp (2*h n)^6 := by
    calc
      _ = ‖(z^6-I*n)+I*n‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by rw [hN,hη',hM,add_comm])
  have ht' : ‖(z⁻¹)^6‖ ≤ exp (2*h n)^6 := by
    have hinv : (z⁻¹)^6 = (z^6-I*n)-I*n := by
      rw [inv_pow]
      apply inv_eq_of_mul_eq_one_right
      linear_combination he
    rw [hinv]
    exact (norm_sub_le _ _).trans (by rw [hN,hη',hM,add_comm])
  rw [norm_pow] at ht
  rw [norm_pow, norm_inv] at ht'
  have hu := (pow_le_pow_iff_left₀ (norm_nonneg _) (exp_pos _).le
    (by decide : (6:ℕ) ≠ 0)).mp ht
  have hl := (pow_le_pow_iff_left₀ (inv_nonneg.mpr (norm_nonneg _)) (exp_pos _).le
    (by decide : (6:ℕ) ≠ 0)).mp ht'
  refine ⟨?_,hu⟩
  rw [neg_mul,exp_neg]
  exact (inv_le_comm₀ (exp_pos _) (norm_pos_iff.mpr (cover_ne he))).mpr hl

end
end Erdos364.Stability
