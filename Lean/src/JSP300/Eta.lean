import JSP300.ActiveEstimate

namespace Erdos364.Jet
open IsUltrametricDist Erdos364.Directions
variable {K L : Type*} [NormedField K] [NormedField L]
  [IsUltrametricDist K] [IsUltrametricDist L]
  {J : Jet K L} {u r : K} {σ : ℝ} {p n : ℕ}

omit [IsUltrametricDist K] in
theorem square_loss (h2 : ‖(2:K)‖ = 1) (hs : 0 ≤ σ) (hs' : σ ≤ 1)
    (hd : ‖J.D (u^2)‖*σ ≤ ‖u^2‖) :
    ‖J.D u‖*σ ≤ ‖u‖ := by
  by_cases h0 : u = 0
  · simp [h0,J.D_zero]
  have he := J.mul u u
  rw [← sq,sub_sub,← two_mul,← sq,← norm_pow] at he
  let v := 2*(J.f u*J.D u)
  have h : ‖v‖*σ ≤ ‖u^2‖ := by
    have h1 : ‖v‖ ≤ max ‖J.D (u^2)‖ ‖J.D (u^2)-v‖ := by
      have hx := norm_add_le_max (J.D (u^2)) (-(J.D (u^2)-v))
      rw [norm_neg,show J.D (u^2) + -(J.D (u^2)-v) = v by ring] at hx
      exact hx
    apply (mul_le_mul_of_nonneg_right h1 hs).trans
    rw [max_mul_of_nonneg _ _ hs]
    exact max_le hd ((mul_le_of_le_one_right (norm_nonneg _) hs').trans he)
  have h2' : ‖(2:L)‖ = 1 := by
    have e : J.f 2 = 2 := by rw [show (2:K) = 1+1 by ring,map_add,map_one]; ring
    rw [← e,J.iso,h2]
  unfold v at h
  rw [norm_mul,h2',one_mul,norm_mul,J.iso,mul_assoc,norm_pow,sq] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.mpr h0)

theorem adjacent_square (h : Triple n) (hp : p.Prime) (hd : p ∣ (n-1)*(n+1)) :
    p^2 ∣ (n-1)*(n+1) := by
  rcases hp.dvd_mul.mp hd with h1|h1
  · exact dvd_mul_of_dvd_left (powerful_iff.mp h.left p hp h1) _
  · exact dvd_mul_of_dvd_right (powerful_iff.mp h.right p hp h1) _

theorem eta_small (h : Triple n) (hp : p.Prime) (hd : p ∣ (n-1)*(n+1))
    (hu : u^2 = (↑((n-1)*(n+1)):K)) : ‖u‖ ≤ ‖(p:K)‖ := by
  obtain ⟨a,ha⟩ := adjacent_square h hp hd
  have h2 : ‖u‖^2 ≤ ‖(p:K)‖^2 := by
    rw [← norm_pow,hu,ha,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow]
    exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one K a)
  nlinarith [norm_nonneg (p:K)]

theorem good_eta (J : Jet K L) (h : Triple n) (hp : p.Prime)
    (hsmall : ‖(p:K)‖ < 1) (h2 : ‖(2:K)‖ = 1)
    (hu : u^2 = (↑((n-1)*(n+1)):K)) : J.Good u := by
  have hunt : ‖u‖ ≤ 1 := by
    have hh : ‖u‖^2 ≤ 1 := by rw [← norm_pow,hu]; exact norm_natCast_le_one _ _
    nlinarith
  have hdp : ‖J.D (p:K)‖ ≤ 1 := by
    have hg : J.Good p := natCast_mem J.integral _
    simpa using hg.2
  refine ⟨hunt,?_⟩
  rw [sub_zero]
  by_cases hd : p ∣ (n-1)*(n+1)
  · have hh := scalar_nat hp hsmall (norm_nonneg _) hsmall.le
      (mul_le_of_le_one_left (norm_nonneg _) hdp) ((n-1)*(n+1))
    rw [← hu] at hh
    have hpos : 0 < ‖(p:K)‖ ∨ ‖(p:K)‖ = 0 :=
      (norm_nonneg (p:K)).lt_or_eq.imp_right Eq.symm
    rcases hpos with hpos|hpos
    · apply le_of_mul_le_mul_right _ hpos
      rw [one_mul]
      exact (square_loss h2 (norm_nonneg _) hsmall.le hh).trans (eta_small h hp hd hu)
    · have hu0 := eta_small h hp hd hu
      rw [hpos] at hu0
      rw [norm_eq_zero.mp (le_antisymm hu0 (norm_nonneg _)),J.D_zero,norm_zero]
      exact zero_le_one
  · have hunit := coprime_unit (hp.coprime_iff_not_dvd.mpr hd).symm hsmall
    have hg : J.Good (u^2) := by rw [hu]; exact natCast_mem J.integral _
    have hh : ‖J.D (u^2)‖*1 ≤ ‖u^2‖ := by
      rw [mul_one,show ‖u^2‖ = 1 by rw [hu,hunit]]
      simpa using hg.2
    simpa using (square_loss h2 zero_le_one le_rfl hh).trans hunt

theorem eta_three [CharZero K] (h : Triple n) (hn : ¬3 ∣ n)
    (hr : r^2 = 3) (hg : J.Good r) (hp : ‖(3:K)‖ < 1)
    (hu : u^2 = (↑((n-1)*(n+1)):K)) :
    ‖u‖ ≤ ‖(3:K)‖ ∧ ‖J.D u‖ ≤ ‖r‖ := by
  have h3 : 3 ∣ (n-1)*(n+1) := by
    have := h.big
    rcases (show 3 ∣ (n-1) ∨ 3 ∣ (n+1) by omega) with hd|hd
    · exact dvd_mul_of_dvd_left hd _
    · exact dvd_mul_of_dvd_right hd _
  have hu3 : ‖u‖ ≤ ‖(3:K)‖ := by simpa using eta_small h Nat.prime_three h3 hu
  have hp' : ‖((3:ℕ):K)‖ < 1 := by simpa using hp
  have h2 : ‖(2:K)‖ = 1 := by
    simpa using coprime_unit (by decide : Nat.Coprime 2 3) hp'
  have hD : ‖J.D r‖*‖r‖ ≤ ‖r‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (by simpa using hg.2)
  have hD3 : ‖J.D ((3:ℕ):K)‖*‖r‖ ≤ ‖((3:ℕ):K)‖ := by
    simpa [← sq,hr] using scalar_product (norm_nonneg _) hg.1 hD hD
  have hsn := scalar_nat Nat.prime_three hp' (norm_nonneg _) hg.1 hD3 ((n-1)*(n+1))
  rw [← hu] at hsn
  have hrp : 0 < ‖r‖ := norm_pos_iff.mpr (by intro he; rw [he] at hr; norm_num at hr)
  refine ⟨hu3,le_of_mul_le_mul_right ?_ hrp⟩
  rw [← sq,← norm_pow,hr]
  exact (square_loss h2 (norm_nonneg _) hg.1 hsn).trans hu3

end Erdos364.Jet
